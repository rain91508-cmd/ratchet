//! Ratchet compiler driver (Route 2, spec §2): a `rustc_private`
//! driver on a pinned nightly that enforces what syntactic checking
//! cannot — type-resolved component storage and MIR-level behavior
//! purity.
//!
//! Used as a `RUSTC_WORKSPACE_WRAPPER`: every crate is compiled
//! normally, with `--cfg ratchet_driver` and the `ratchet` tool
//! attribute registered, so the proc macros emit inert markers
//! (`ratchet_cl::component`, `ratchet_cl::field_state` (etc.),
//! `ratchet_cl::action_once` (etc.), `ratchet_cl::pure`,
//! `ratchet_cl::descriptor`). After analysis, crates containing markers
//! are checked:
//!
//! 1. **Storage**: every marked field's resolved type is walked
//!    transitively (ADT fields, generic arguments, arrays, tuples).
//!    `UnsafeCell` anywhere (the root of RefCell/Cell/Mutex/atomics),
//!    heap-owning alloc types, `dyn`, fn pointers, raw pointers, and
//!    references reject — including alias-hidden and foreign-struct
//!    storage the macro name-scan cannot see. Ratchet runtime types
//!    (`Pending`/`PendingBatch`/`Next`/`Poison`/`Caller`/handles) are
//!    checked by their generic arguments only; `Vec` is allowed only
//!    as the sanctioned frozen shape
//!    `Vec<Pending|PendingBatch|Next|Caller|CompHandle<...>>`.
//! 2. **Behavior**: MIR of every marked action/pure fn is walked,
//!    recursing through the local call graph with trait impls
//!    resolved to concrete instances. Static/thread-local references,
//!    interior-mutability operations, indirect calls, and calls to
//!    unmarked foreign functions reject. `core`/`std`/`alloc` calls
//!    are whitelisted except a banned list (cell/atomic/sync/fs/io/
//!    thread/env/process/net/transmute/raw-pointer writes). Ratchet
//!    runtime operations are whitelisted by crate. Value
//!    constructors (tuple variants, tuple structs) are exempt at
//!    the macro layer by spelling; here the resolved target
//!    decides — constructors lower to MIR aggregates, never calls,
//!    so a call resolving to a capitalized function that is not a
//!    marked `#[cl_pure]` helper rejects: the constructor spelling
//!    cannot launder an unchecked body.
//! 3. **Registration**: a component type appearing in another
//!    component's storage (embedded by value, possibly nested in a
//!    plain struct) rejects — registration is explicit (`Sim::add`),
//!    so an embedded instance would never tick. Elaboration catches
//!    the direct/container forms; this walk catches nesting.
//! 4. **Overflow**: unchecked plain-integer arithmetic (`Add`/`Sub`/
//!    `Mul`/`Shl`/`Shr`/`Neg` MIR ops, as opposed to the
//!    `*WithOverflow` checked forms) in checked code rejects, as do
//!    the overflow-flipping core calls that reach MIR as calls
//!    rather than ops: signed-integer `abs`/`pow`, iterator
//!    `sum`/`product`, and primitive-integer `Add`/`Sub`/`Mul`/
//!    `Shl`/`Shr`/`Neg` (and assign forms) called through the trait.
//!    `compiler/check.sh` runs the release profile, where a missing
//!    `overflow-checks = true` pin (spec §1) shows up as unchecked
//!    ops; wrapping arithmetic spelled `wrapping_*`/`Bits` is a
//!    call and passes, as does float `abs` (IEEE-defined).
//! 5. **Interface-only access** (spec §3): a component reaches
//!    subcomponents only through a `#[caller]` interface
//!    (`call`/`try_call`/`rdy`) in action bodies. Storage rules:
//!    wiring types (`CompHandle`/`Caller`/`MethodRef`, and component
//!    types themselves — including foreign-crate components, found
//!    via their `ClComponent` impls) may live only in plain
//!    hierarchy-link fields (`CompHandle`/`MethodRef`) or `#[caller]`
//!    fields (`Caller` with plain-data argument/return types), never
//!    in state/pending/next payload. Behavior rules: MIR places in
//!    checked bodies may not project through a handle-containing
//!    field (alias-hidden and plain-struct-nested included), hold a
//!    handle/component value, or take/return wiring in a marked
//!    action/pure signature — the macro layer asserts the spelled
//!    forms at compile time and elaboration catches alias-hidden
//!    direct handle fields; this resolved-type walk is the backstop
//!    for the forms neither can classify. Construct/bind/testbench
//!    code is unmarked and unchecked here, as ruled.
//! 6. **Temporaries**: every MIR local declaration type in those same
//!    bodies (compiler-generated temporaries included) is walked with
//!    the storage rules, so temporaries are fixed-size plain data
//!    too. Reference locals are allowed without walking the referent
//!    (a reference is itself fixed-size, and the referent's storage
//!    is checked where it is materialized: field, value local, or
//!    static — the last already rejected by the behavior walk);
//!    `core`/`std`/`alloc` ADTs (iterator adapters, `Option`, ranges)
//!    are checked by generic arguments only, their internals being
//!    std's contract, except named interior-mutability/heap types
//!    which reject outright. User ADTs (local or foreign) are walked
//!    field by field.
//!
//! The stable build is untouched: without `--cfg ratchet_driver` the
//! markers do not exist.

#![feature(rustc_private)]

extern crate rustc_attr_ir;
extern crate rustc_data_structures;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;

use rustc_data_structures::fx::FxHashSet;
use rustc_driver::{Callbacks, Compilation};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_interface::interface::Compiler;
use rustc_middle::mir::visit::{PlaceContext, Visitor};
use rustc_middle::mir::{
    BinOp, Body, Location, Operand, Place, ProjectionElem, Rvalue, StatementKind,
    TerminatorKind, UnOp,
};
use rustc_middle::ty::{self, Ty, TyCtxt};
use rustc_span::Span;

/// Marker attribute on a local def, e.g. `ratchet::field(state)`
/// returns `Some(("field", "state"))`.
fn marker(tcx: TyCtxt<'_>, def: LocalDefId) -> Option<(String, String)> {
    let hir_id = tcx.local_def_id_to_hir_id(def);
    for attr in tcx.hir_attrs(hir_id) {
        if let rustc_attr_ir::Attribute::Tool { item, .. } = attr {
            let segs: Vec<String> =
                item.path.segments.iter().map(|s| s.to_string()).collect();
            if segs.len() == 2 && segs[0] == "ratchet_cl" {
                let name = &segs[1];
                if let Some(class) = name.strip_prefix("field_") {
                    return Some(("field".into(), class.to_string()));
                }
                if let Some(kind) = name.strip_prefix("action_") {
                    return Some(("action".into(), kind.to_string()));
                }
                return Some((name.clone(), String::new()));
            }
        }
    }
    None
}

struct Checker<'tcx> {
    tcx: TyCtxt<'tcx>,
    errors: usize,
    /// Local fns already MIR-checked (by DefId; generic bodies are
    /// checked once in generic form — statics and banned calls are
    /// visible without monomorphization).
    visited_fns: FxHashSet<DefId>,
    /// (ADT, args) pairs already storage-checked.
    visited_tys: FxHashSet<(DefId, String)>,
    /// (ADT, args) pairs already temporary-checked (separate from
    /// storage: the verdicts differ, e.g. references).
    visited_local_tys: FxHashSet<(DefId, String)>,
    /// Dedup for temporary errors: "root|type|what".
    local_err_seen: FxHashSet<String>,
    /// Body owner currently being MIR-checked (for alias
    /// normalization in the temporary walk).
    cur_local: Option<LocalDefId>,
    /// Root description for error messages (component.field / action).
    root: String,
    /// Suppress the embedded-component check while walking a
    /// `CompHandle<T>` generic argument: naming the component type
    /// there is the legitimate hierarchy link, not embedding.
    suppress_embedded: bool,
    /// ADT defs that are components: local `ratchet_cl::component`
    /// markers plus every `ClComponent` impl's self type, so a
    /// foreign-crate component nested in a plain struct is detected
    /// even though its marker attribute is not in this crate's HIR.
    component_adts: FxHashSet<DefId>,
    /// Field class of the storage field currently being checked.
    cur_field_class: Option<String>,
}

impl<'tcx> Checker<'tcx> {
    fn err(&mut self, span: Span, msg: String) {
        self.errors += 1;
        self.tcx.dcx().span_err(span, msg);
    }

    fn crate_name(&self, def: DefId) -> String {
        self.tcx.crate_name(def.krate).to_string()
    }

    fn is_component_adt(&self, def: DefId) -> bool {
        if self.component_adts.contains(&def) {
            return true;
        }
        if let Some(local) = def.as_local() {
            if let Some((kind, _)) = marker(self.tcx, local) {
                return kind == "component";
            }
        }
        false
    }

    /// Wiring kinds present in a resolved type (§3): "CompHandle",
    /// "Caller", "MethodRef", "component". Walks ADT fields and
    /// generic arguments transitively (plain-struct nesting and
    /// aliases resolved by the type system), except: a handle's /
    /// method reference's component argument is the legitimate
    /// hierarchy link, not wiring-in-data, and a component type's
    /// own fields are its business — the embedded instance is the
    /// finding. Generic parameters are the recorded ceiling (checked
    /// where instantiated into a concrete field/place).
    fn wiring_kinds(&self, ty: Ty<'tcx>) -> Vec<&'static str> {
        let mut out: Vec<&'static str> = Vec::new();
        let mut visited: FxHashSet<(DefId, String)> = FxHashSet::default();
        self.wiring_kinds_inner(ty, &mut visited, &mut out);
        out
    }

    fn wiring_kinds_inner(
        &self,
        ty: Ty<'tcx>,
        visited: &mut FxHashSet<(DefId, String)>,
        out: &mut Vec<&'static str>,
    ) {
        let push = |kind: &'static str, out: &mut Vec<&'static str>| {
            if !out.contains(&kind) {
                out.push(kind);
            }
        };
        match ty.kind() {
            ty::Tuple(elems) => {
                for e in elems.iter() {
                    self.wiring_kinds_inner(e, visited, out);
                }
            }
            ty::Array(elem, _) | ty::Slice(elem) => {
                self.wiring_kinds_inner(elem, visited, out)
            }
            ty::Ref(_, inner, _) | ty::RawPtr(inner, _) => {
                self.wiring_kinds_inner(inner, visited, out)
            }
            ty::Adt(adt, args) => {
                let def = adt.did();
                let krate = self.crate_name(def);
                let name = self.tcx.item_name(def).to_string();
                if krate == "ratchet" {
                    match name.as_str() {
                        "CompHandle" => {
                            push("CompHandle", out);
                            return;
                        }
                        "MethodRef" => {
                            push("MethodRef", out);
                            return;
                        }
                        "Caller" | "CallerInner" => push("Caller", out),
                        _ => {}
                    }
                    for arg in args.iter() {
                        if let Some(t) = arg.as_type() {
                            self.wiring_kinds_inner(t, visited, out);
                        }
                    }
                    return;
                }
                if self.is_component_adt(def) {
                    push("component", out);
                    return;
                }
                for arg in args.iter() {
                    if let Some(t) = arg.as_type() {
                        self.wiring_kinds_inner(t, visited, out);
                    }
                }
                if matches!(krate.as_str(), "core" | "std" | "alloc") {
                    return; // internals are std's contract; args walked
                }
                let key = (def, format!("{:?}", args));
                if !visited.insert(key) {
                    return;
                }
                for field in adt.all_fields() {
                    let fty = field.ty(self.tcx, args).skip_norm_wip();
                    self.wiring_kinds_inner(fty, visited, out);
                }
            }
            ty::Alias(_, alias) => {
                let normalized = self.cur_local.and_then(|owner| {
                    self.tcx
                        .try_normalize_erasing_regions(
                            ty::TypingEnv::codegen(self.tcx, owner),
                            ty::Unnormalized::new_wip(ty),
                        )
                        .ok()
                });
                match normalized {
                    Some(nty) if nty != ty => {
                        self.wiring_kinds_inner(nty, visited, out)
                    }
                    _ => {
                        for arg in alias.args.iter() {
                            if let Some(t) = arg.as_type() {
                                self.wiring_kinds_inner(t, visited, out);
                            }
                        }
                    }
                }
            }
            ty::Closure(_, args) => {
                for upvar in args.as_closure().upvar_tys() {
                    self.wiring_kinds_inner(upvar, visited, out);
                }
            }
            _ => {}
        }
    }

    // ---------- storage ----------

    fn check_field(&mut self, def: LocalDefId, class: &str) {
        let ty = self.tcx.type_of(def).skip_binder();
        if std::env::var_os("RATCHET_DRIVER_DEBUG").is_some() {
            eprintln!("ratchet-driver: field {} ty={} kind={:?}", self.tcx.def_path_str(def), ty, ty.kind());
        }
        let span = self.tcx.def_span(def.to_def_id());
        self.root = format!("{} (#[{}] field)", self.tcx.def_path_str(def), class);
        self.cur_local = Some(def);
        self.cur_field_class = Some(class.to_string());
        self.check_ty(ty, span, &mut Vec::new());
        // Interface-only access (§3), storage site, resolved types:
        // wiring lives only where construct/bind can touch it and
        // actions cannot — plain hierarchy-link fields hold
        // CompHandle/MethodRef, #[caller] fields hold Caller with
        // plain-data argument/return types. State/pending/next
        // payload carrying wiring is wiring-as-data. (Embedded
        // component types reject in check_ty above, foreign-crate
        // components included via their ClComponent impls.)
        let wiring = self.wiring_kinds(ty);
        let bad: Vec<&str> = match class {
            "state" | "pending" | "next" => wiring
                .iter()
                .copied()
                .filter(|k| *k != "component")
                .collect(),
            "caller" => wiring
                .iter()
                .copied()
                .filter(|k| matches!(*k, "CompHandle" | "MethodRef" | "component"))
                .collect(),
            // plain: handles/method refs are the hierarchy link;
            // a Caller here is never registered, so it can never be
            // a legal interface.
            _ => wiring
                .iter()
                .copied()
                .filter(|k| *k == "Caller")
                .collect(),
        };
        if !bad.is_empty() {
            self.err(
                span,
                format!(
                    "ratchet driver: {}: interface-only access (spec §3): wiring \
                     type `{}` in {} storage; subcomponent handles live in plain \
                     hierarchy-link fields, caller interfaces in #[caller] fields \
                     with plain-data argument/return types, and neither is state \
                     or message payload — reach the child through a #[caller] \
                     interface (call/try_call/rdy), with a query #[callee] for \
                     observability",
                    self.root,
                    bad.join("/"),
                    class
                ),
            );
        }
        self.cur_field_class = None;
        self.cur_local = None;
    }

    fn check_ty(&mut self, ty: Ty<'tcx>, span: Span, path: &mut Vec<String>) {
        match ty.kind() {
            ty::Bool
            | ty::Char
            | ty::Int(_)
            | ty::Uint(_)
            | ty::Float(_)
            | ty::Str
            | ty::Never
            | ty::Param(_)
            | ty::Bound(..)
            | ty::Placeholder(..)
            | ty::Infer(_) => {}
            ty::Tuple(elems) => {
                for e in elems.iter() {
                    self.check_ty(e, span, path);
                }
            }
            ty::Array(elem, _) => self.check_ty(elem, span, path),
            ty::Slice(elem) => {
                self.err(
                    span,
                    format!(
                        "ratchet driver: {}: unsized slice type `{}` in component storage; \
                         storage is elaboration-time fixed-size (spec §1/§2)",
                        self.root, ty
                    ),
                );
                self.check_ty(elem, span, path);
            }
            ty::Ref(_, inner, _) => {
                self.err(
                    span,
                    format!(
                        "ratchet driver: {}: reference type `{}` in component storage; \
                         a component owns its state outright (spec §2)",
                        self.root, ty
                    ),
                );
                self.check_ty(inner, span, path);
            }
            ty::RawPtr(..) => {
                self.err(
                    span,
                    format!(
                        "ratchet driver: {}: raw pointer type `{}` in component storage (spec §2)",
                        self.root, ty
                    ),
                );
            }
            ty::FnDef(..) | ty::FnPtr(..) => {
                self.err(
                    span,
                    format!(
                        "ratchet driver: {}: function type `{}` in component storage; \
                         function values are unchecked code channels (spec §2)",
                        self.root, ty
                    ),
                );
            }
            ty::Dynamic(..) => {
                self.err(
                    span,
                    format!(
                        "ratchet driver: {}: `dyn` trait object `{}` in component storage; \
                         dispatch is an unchecked code channel (spec §2)",
                        self.root, ty
                    ),
                );
            }
            ty::Closure(_, args) => {
                self.err(
                    span,
                    format!(
                        "ratchet driver: {}: closure type `{}` in component storage (spec §2)",
                        self.root, ty
                    ),
                );
                let _ = args;
            }
            ty::Adt(adt, args) => {
                let def = adt.did();
                let def_path = self.tcx.def_path_str(def);
                let krate = self.crate_name(def);
                let name = self.tcx.item_name(def).to_string();

                // UnsafeCell is the root of every interior-mutability
                // type; catching it transitively catches RefCell,
                // Cell, Mutex, RwLock, atomics, OnceCell, ...
                if name == "UnsafeCell" && matches!(krate.as_str(), "core" | "std") {
                    self.err(
                        span,
                        format!(
                            "ratchet driver: {}: interior-mutability storage via `{}`{}; \
                             component storage is plain fixed-size data (spec §2)",
                            self.root,
                            path.join(" -> "),
                            if path.is_empty() {
                                String::new()
                            } else {
                                " -> UnsafeCell".to_string()
                            }
                        ),
                    );
                    return;
                }

                // Embedded component: a #[cl_component] type in
                // another component's storage. Registration is
                // explicit (Sim::add), so the embedded instance
                // would never tick — elaboration rejects the
                // direct/container forms, this walk also catches
                // nesting inside plain structs. CompHandle<T>'s
                // argument is exempt (suppress_embedded): that is
                // the legitimate hierarchy link.
                if !self.suppress_embedded && self.is_component_adt(def) {
                    {
                        {
                            if true {
                                self.err(
                                    span,
                                    format!(
                                        "ratchet driver: {}: embedded component `{}` in \
                                         component storage{}; registration is explicit \
                                         (Sim::add), so an embedded instance would never \
                                         tick — add it separately and reach it through \
                                         interfaces",
                                        self.root,
                                        def_path,
                                        if path.is_empty() {
                                            String::new()
                                        } else {
                                            format!(" (via {})", path.join(" -> "))
                                        }
                                    ),
                                );
                                return;
                            }
                        }
                    }
                }

                // Ratchet runtime types: check payload arguments only;
                // their internals (Caller holds Rc<dyn Fn>) are the
                // runtime's own machinery, not model storage.
                if krate == "ratchet"
                    && matches!(
                        name.as_str(),
                        "Pending"
                            | "PendingBatch"
                            | "BatchDrain"
                            | "Next"
                            | "Poison"
                            | "Caller"
                            | "CompHandle"
                            | "MethodRef"
                    )
                {
                    let suppress = matches!(name.as_str(), "CompHandle" | "MethodRef");
                    let saved = self.suppress_embedded;
                    if suppress {
                        self.suppress_embedded = true;
                    }
                    for arg in args.iter() {
                        if let Some(t) = arg.as_type() {
                            self.check_ty(t, span, path);
                        }
                    }
                    self.suppress_embedded = saved;
                    return;
                }

                // Vec is sanctioned only as the frozen cfg-sized shape
                // Vec<Pending|PendingBatch|Next|Caller|CompHandle<...>>
                // (§1; a frozen handle array is the hierarchy-link
                // container, touched only in construct/bind); any other
                // heap container rejects.
                if name == "Vec" && matches!(krate.as_str(), "alloc" | "std") {
                    let elem = args.type_at(0);
                    let sanctioned = match elem.kind() {
                        ty::Adt(eadt, _) => {
                            self.crate_name(eadt.did()) == "ratchet"
                                && matches!(
                                    self.tcx.item_name(eadt.did()).to_string().as_str(),
                                    "Pending" | "PendingBatch" | "Next" | "Caller"
                                        | "CompHandle"
                                )
                        }
                        _ => false,
                    };
                    if sanctioned {
                        self.check_ty(elem, span, path);
                    } else {
                        self.err(
                            span,
                            format!(
                                "ratchet driver: {}: heap container `{}` in component storage; \
                                 only the frozen \
                                 Vec<Pending|PendingBatch|Next|Caller|CompHandle<...>> \
                                 shape is sanctioned (spec §1/§2)",
                                self.root, ty
                            ),
                        );
                    }
                    return;
                }

                const HEAP: &[&str] = &[
                    "::string::String",
                    "::boxed::Box",
                    "::rc::Rc",
                    "::rc::Weak",
                    "::sync::Arc",
                    "::sync::Weak",
                    "::borrow::Cow",
                    "::vec_deque::VecDeque",
                    "::linked_list::LinkedList",
                    "::binary_heap::BinaryHeap",
                    "::btree_map::BTreeMap",
                    "::btree_set::BTreeSet",
                    "::hash_map::HashMap",
                    "::hash_set::HashSet",
                ];
                if HEAP.iter().any(|h| def_path.ends_with(h)) {
                    self.err(
                        span,
                        format!(
                            "ratchet driver: {}: heap-owning type `{}` in component storage; \
                             storage is elaboration-time fixed-size (spec §1/§2)",
                            self.root, ty
                        ),
                    );
                    return;
                }

                let key = (def, format!("{:?}", args));
                if !self.visited_tys.insert(key) {
                    return;
                }
                if std::env::var_os("RATCHET_DRIVER_DEBUG").is_some() {
                    eprintln!("ratchet-driver: walk ADT {} fields={}", def_path, adt.all_fields().count());
                }
                path.push(def_path.clone());
                for field in adt.all_fields() {
                    let fty = field.ty(self.tcx, args).skip_norm_wip();
                    self.check_ty(fty, span, path);
                }
                path.pop();
            }
            ty::Alias(_, alias) => {
                // Type alias / projection: check generic arguments;
                // the normalized form is what fields resolve to.
                for arg in alias.args.iter() {
                    if let Some(t) = arg.as_type() {
                        self.check_ty(t, span, path);
                    }
                }
            }
            _ => {}
        }
    }

    // ---------- temporaries (MIR locals) ----------

    fn err_local(&mut self, span: Span, ty: Ty<'tcx>, what: &str, path: &[String]) {
        let key = format!("{}|{}|{}", self.root, ty, what);
        if !self.local_err_seen.insert(key) {
            return;
        }
        self.err(
            span,
            format!(
                "ratchet driver: {}: temporary of type `{}`{}: {}; \
                 temporaries in checked code are fixed-size plain data (spec §2)",
                self.root,
                ty,
                if path.is_empty() {
                    String::new()
                } else {
                    format!(" (via {})", path.join(" -> "))
                },
                what
            ),
        );
    }

    /// Storage walk for MIR local types. Same verdicts as `check_ty`
    /// except: references are allowed (fixed-size themselves; the
    /// referent is checked where materialized — field, value local,
    /// or static, the last rejected by the behavior walk), closure
    /// and fn-item types are allowed (their code is behavior-checked;
    /// captures are walked), `Vec` has no sanctioned temporary shape,
    /// and `core`/`std`/`alloc` ADTs are checked by generic arguments
    /// only (iterator-adapter internals contain raw pointers and are
    /// std's contract) except named interior-mutability/heap types.
    fn check_local_ty(&mut self, ty: Ty<'tcx>, span: Span, path: &mut Vec<String>) {
        match ty.kind() {
            ty::Bool
            | ty::Char
            | ty::Int(_)
            | ty::Uint(_)
            | ty::Float(_)
            | ty::Never
            | ty::Param(_)
            | ty::Bound(..)
            | ty::Placeholder(..)
            | ty::Infer(_) => {}
            // Reference temporary: allowed, referent not walked (see
            // above). `&str` / `&[T]` slice references included.
            ty::Ref(..) => {}
            // Fn-item / fn-pointer temporary: fixed-size; the code
            // channel is the *call*, and indirect calls reject in
            // check_call. (Macro-generated descriptor references
            // materialize as fn-pointer locals in action bodies.)
            ty::FnDef(..) | ty::FnPtr(..) => {}
            ty::Tuple(elems) => {
                for e in elems.iter() {
                    self.check_local_ty(e, span, path);
                }
            }
            ty::Array(elem, _) => self.check_local_ty(elem, span, path),
            ty::Slice(_) | ty::Str => {
                self.err_local(span, ty, "unsized type materialized as a value", path)
            }
            ty::RawPtr(..) => {
                self.err_local(span, ty, "raw pointer temporary", path)
            }
            ty::Dynamic(..) => {
                self.err_local(
                    span,
                    ty,
                    "`dyn` trait object temporary; dispatch is an unchecked code channel",
                    path,
                )
            }
            ty::Closure(_, args) => {
                // Captures are temporaries too: a value capture of a
                // RefCell/Vec must reject; reference captures follow
                // the reference rule.
                for upvar in args.as_closure().upvar_tys() {
                    self.check_local_ty(upvar, span, path);
                }
            }
            ty::Coroutine(..) | ty::CoroutineWitness(..) => {
                self.err_local(
                    span,
                    ty,
                    "coroutine/async state temporary; async is rejected in checked code",
                    path,
                )
            }
            ty::Adt(adt, args) => {
                let def = adt.did();
                let def_path = self.tcx.def_path_str(def);
                let krate = self.crate_name(def);
                let name = self.tcx.item_name(def).to_string();

                // Interior-mutability roots and wrappers, by name:
                // their generic arguments alone would not reveal the
                // UnsafeCell inside (RefCell<u64> args are just u64).
                const INTERIOR: &[&str] = &[
                    "UnsafeCell",
                    "RefCell",
                    "Cell",
                    "OnceCell",
                    "LazyCell",
                    "Mutex",
                    "RwLock",
                    "OnceLock",
                    "LazyLock",
                    "Condvar",
                    "Barrier",
                ];
                if matches!(krate.as_str(), "core" | "std" | "alloc")
                    && (INTERIOR.contains(&name.as_str())
                        || def_path.contains("sync::atomic")
                        || name.starts_with("Atomic"))
                {
                    self.err_local(
                        span,
                        ty,
                        "interior-mutability temporary",
                        path,
                    );
                    return;
                }
                if matches!(krate.as_str(), "core" | "std")
                    && (def_path.ends_with("::ptr::NonNull")
                        || def_path.ends_with("::ptr::Unique"))
                {
                    self.err_local(span, ty, "raw-pointer wrapper temporary", path);
                    return;
                }

                // Ratchet runtime types: payload arguments only, as
                // in storage. The summary-machinery types ride along:
                // generated `__cl_rdy_*` code charges a checked
                // helper descriptor into a scratch `Summary` local to
                // decide the derived-rdy check, and that local (with
                // its `Vec<SlotRef>`/`String` internals) is
                // elaboration machinery, not model data — the same
                // exemption the descriptor fns themselves get in
                // check_call. User temporaries are unaffected: these
                // types cannot be named in a checked body (the macro
                // layer admits no such path), and storage still
                // rejects them as field types.
                if krate == "ratchet"
                    && matches!(
                        name.as_str(),
                        "Pending"
                            | "PendingBatch"
                            | "BatchDrain"
                            | "Next"
                            | "Poison"
                            | "Caller"
                            | "CompHandle"
                            | "MethodRef"
                            | "Summary"
                            | "SlotRef"
                            | "CallSite"
                            | "Elem"
                            | "HelperOp"
                    )
                {
                    for arg in args.iter() {
                        if let Some(t) = arg.as_type() {
                            self.check_local_ty(t, span, path);
                        }
                    }
                    return;
                }

                // No sanctioned heap temporary: Vec/String/Box/...
                // reject even where the frozen field shape allows Vec.
                if name == "Vec" && matches!(krate.as_str(), "alloc" | "std") {
                    self.err_local(
                        span,
                        ty,
                        "heap container temporary; temporaries are fixed-size",
                        path,
                    );
                    return;
                }
                const HEAP: &[&str] = &[
                    "::string::String",
                    "::boxed::Box",
                    "::rc::Rc",
                    "::rc::Weak",
                    "::sync::Arc",
                    "::sync::Weak",
                    "::borrow::Cow",
                    "::vec_deque::VecDeque",
                    "::linked_list::LinkedList",
                    "::binary_heap::BinaryHeap",
                    "::btree_map::BTreeMap",
                    "::btree_set::BTreeSet",
                    "::hash_map::HashMap",
                    "::hash_set::HashSet",
                ];
                if HEAP.iter().any(|h| def_path.ends_with(h)) {
                    self.err_local(
                        span,
                        ty,
                        "heap-owning temporary; temporaries are fixed-size",
                        path,
                    );
                    return;
                }

                // core/std/alloc ADTs (iterator adapters, Option,
                // Result, ranges, ...): generic arguments only.
                // Their internals (raw pointers inside slice::Iter)
                // are std's contract; the arguments are where model
                // types hide (Option<RefCell<_>> still rejects).
                if matches!(krate.as_str(), "core" | "std" | "alloc") {
                    for arg in args.iter() {
                        if let Some(t) = arg.as_type() {
                            self.check_local_ty(t, span, path);
                        }
                    }
                    return;
                }

                // User ADT (local or foreign): walk generic arguments
                // (phantom parameters hide types too) and fields.
                for arg in args.iter() {
                    if let Some(t) = arg.as_type() {
                        self.check_local_ty(t, span, path);
                    }
                }
                let key = (def, format!("{:?}", args));
                if !self.visited_local_tys.insert(key) {
                    return;
                }
                path.push(def_path.clone());
                for field in adt.all_fields() {
                    let fty = field.ty(self.tcx, args).skip_norm_wip();
                    self.check_local_ty(fty, span, path);
                }
                path.pop();
            }
            ty::Alias(_, alias) => {
                // Projection/opaque alias: normalize if possible and
                // walk the result; otherwise walk generic arguments.
                let normalized = self.cur_local.and_then(|owner| {
                    self.tcx
                        .try_normalize_erasing_regions(
                            ty::TypingEnv::codegen(self.tcx, owner),
                            ty::Unnormalized::new_wip(ty),
                        )
                        .ok()
                });
                match normalized {
                    Some(nty) if nty != ty => self.check_local_ty(nty, span, path),
                    _ => {
                        for arg in alias.args.iter() {
                            if let Some(t) = arg.as_type() {
                                self.check_local_ty(t, span, path);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    // ---------- behavior (MIR) ----------

    fn check_fn(&mut self, def: DefId, root_desc: &str, marked: bool) {
        if !self.visited_fns.insert(def) {
            return;
        }
        if !def.is_local() {
            return;
        }
        // Only fns with bodies have MIR; trait declarations etc. are
        // resolved to impls at call sites before recursing.
        if !self.tcx.is_mir_available(def) {
            return;
        }
        let body_guard = self
            .tcx
            .mir_drops_elaborated_and_const_checked(def.as_local().unwrap())
            .borrow();
        let body: &Body<'tcx> = &body_guard;
        let span = self.tcx.def_span(def);
        let saved_root = std::mem::replace(&mut self.root, root_desc.to_string());
        let saved_cur = std::mem::replace(&mut self.cur_local, def.as_local());

        // Interface-only access (§3), signature site: a marked
        // action/guard/pure fn never takes or returns wiring — a
        // helper taking `&CompHandle<..>` / `&Caller<..>` (alias
        // included) is direct access laundered through a parameter,
        // and a callee argument/return carrying a handle is
        // wiring-as-data. The `self` receiver of a component method
        // is exempt; construct/bind/testbench fns are unmarked.
        if marked {
            let sig = self.tcx.fn_sig(def).skip_binder();
            for (i, ty) in sig.inputs().skip_binder().iter().enumerate() {
                if i == 0 {
                    if let ty::Ref(_, inner, _) = ty.kind() {
                        if let ty::Adt(adt, _) = inner.kind() {
                            if self.is_component_adt(adt.did()) {
                                continue;
                            }
                        }
                    }
                }
                let wiring = self.wiring_kinds(*ty);
                if !wiring.is_empty() {
                    self.err(
                        span,
                        format!(
                            "ratchet driver: {}: interface-only access (spec §3): \
                             wiring type `{}` in checked signature argument {}; \
                             helpers and callees take plain values or one own-field \
                             reference — reach children through a #[caller] \
                             interface (call/try_call/rdy), with a query #[callee] \
                             for observability",
                            self.root,
                            wiring.join("/"),
                            i
                        ),
                    );
                }
            }
            let wiring = self.wiring_kinds(sig.output().skip_binder());
            if !wiring.is_empty() {
                self.err(
                    span,
                    format!(
                        "ratchet driver: {}: interface-only access (spec §3): wiring \
                         type `{}` in checked signature return type; wiring is \
                         construct-time only — return plain data, and reach \
                         children through a #[caller] interface",
                        self.root,
                        wiring.join("/")
                    ),
                );
            }
        }

        // Interface-only access (§3), place site: every MIR place in
        // the body (recursed local callees and closures included via
        // check_fn recursion) is checked against the resolved field
        // types it projects through.
        {
            let mut collector = PlaceCollector { places: Vec::new() };
            collector.visit_body(body);
            // Field-projection places first: their error names the
            // field and carries the access span; the whole-place
            // error for the resulting local is the same channel and
            // dedups against it (one interface error per fn + kind).
            collector.places.sort_by_key(|(place, _)| {
                !place
                    .projection
                    .iter()
                    .any(|p| matches!(p, ProjectionElem::Field(..)))
            });
            for (place, location) in collector.places {
                let pspan = body.source_info(location).span;
                let pspan = if pspan.is_dummy() { span } else { pspan };
                self.check_place(body, place, pspan);
            }
        }

        // Closure/fn-item types appearing in locals or operands are
        // reachable code even when passed to whitelisted adapters
        // (e.g. Iterator::map): recurse into them. Every local type
        // is also storage-walked: temporaries (compiler-generated
        // included) are fixed-size plain data (spec §2).
        let mut extra_roots: Vec<DefId> = Vec::new();
        for local in body.local_decls.iter() {
            collect_code_defs(local.ty, &mut extra_roots);
            let lspan = if local.source_info.span.is_dummy() {
                span
            } else {
                local.source_info.span
            };
            self.check_local_ty(local.ty, lspan, &mut Vec::new());
        }

        for block in body.basic_blocks.iter() {
            for stmt in &block.statements {
                if let StatementKind::Assign(boxed) = &stmt.kind {
                    let sspan = if stmt.source_info.span.is_dummy() {
                        span
                    } else {
                        stmt.source_info.span
                    };
                    self.check_rvalue(body, &boxed.1, sspan);
                }
            }
            {
                let term = &block.terminator;
                match &term.kind {
                    TerminatorKind::Call { func, args, .. } => {
                        for arg in args {
                            self.check_operand(&arg.node, span, &mut extra_roots);
                        }
                        self.check_call(&func, span);
                    }
                    TerminatorKind::Drop { place, .. } => {
                        let ty = place.ty(body, self.tcx).ty;
                        self.check_drop_ty(ty, span);
                    }
                    _ => {}
                }
            }
        }
        for d in extra_roots {
            if d.is_local() {
                let desc = format!("{} (closure reachable from {})", self.tcx.def_path_str(d), root_desc);
                self.check_fn(d, &desc, false);
            }
        }
        self.cur_local = saved_cur;
        self.root = saved_root;
    }

    /// Interface-only access (§3) for one MIR place in checked code.
    /// A place may not project through a field whose resolved type
    /// contains wiring (handle/caller/method-ref/component — alias-
    /// hidden and plain-struct-nested included), except the first
    /// projection through a `#[caller]` field itself, whose legal
    /// uses (call/try_call/rdy receiver, caller-array shape) the
    /// macro touch-form assertion and elaboration call resolution
    /// govern; deeper projections (`self.send.inner`) still reject.
    /// A place whose whole type is a handle/method-ref/component
    /// value (a local holding one, a helper parameter deref, a
    /// return place) rejects likewise; a bare reference-argument
    /// copy and the `self` deref are not accesses. A whole `Caller`
    /// place (a cloned caller local) is left to the macro form
    /// check at its source field.
    fn check_place(&mut self, body: &Body<'tcx>, place: Place<'tcx>, span: Span) {
        let mut base_ty = body.local_decls[place.local].ty;
        let mut first_field = true;
        for proj in place.projection.iter() {
            match proj {
                ProjectionElem::Deref => {
                    base_ty = match base_ty.kind() {
                        ty::Ref(_, inner, _) | ty::RawPtr(inner, _) => inner,
                        _ => base_ty,
                    };
                }
                ProjectionElem::Field(field_idx, field_ty) => {
                    let wiring = self.wiring_kinds(field_ty);
                    if !wiring.is_empty() {
                        let (field_name, field_class) = match base_ty.kind() {
                            ty::Adt(adt, _) if !adt.is_enum() => {
                                // Struct/union field naming is exact;
                                // enum payload places fall through to
                                // the index name (the wiring verdict
                                // is type-based either way).
                                match adt.non_enum_variant().fields.get(field_idx) {
                                    Some(f) => {
                                        let class = f.did.as_local().and_then(|local| {
                                            match marker(self.tcx, local) {
                                                Some((kind, class))
                                                    if kind == "field" =>
                                                {
                                                    Some(class)
                                                }
                                                _ => None,
                                            }
                                        });
                                        (f.name.to_string(), class)
                                    }
                                    None => (format!("{}", field_idx.index()), None),
                                }
                            }
                            _ => (format!("{}", field_idx.index()), None),
                        };
                        let caller_exempt = first_field
                            && field_class.as_deref() == Some("caller")
                            && wiring == ["Caller"];
                        if !caller_exempt {
                            let key = format!(
                                "ifc|{}|{}",
                                self.root,
                                wiring.join("/")
                            );
                            if self.local_err_seen.insert(key) {
                                self.err(
                                    span,
                                    format!(
                                        "ratchet driver: {}: interface-only access \
                                         (spec §3): place projects through field \
                                         `{}` of wiring type `{}` in checked code; \
                                         a component reaches subcomponents only \
                                         through a #[caller] interface \
                                         (call/try_call/rdy) — for observability \
                                         add a query #[callee] on the child and \
                                         call it through a caller field, or read \
                                         the child from testbench code via \
                                         borrow(); construct/bind code may touch \
                                         handles",
                                        self.root,
                                        field_name,
                                        wiring.join("/")
                                    ),
                                );
                            }
                            return;
                        }
                    }
                    base_ty = field_ty;
                    first_field = false;
                }
                ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. }
                | ProjectionElem::Subslice { .. } => {
                    base_ty = match base_ty.kind() {
                        ty::Array(elem, _) | ty::Slice(elem) => elem,
                        _ => base_ty,
                    };
                }
                ProjectionElem::Downcast(..)
                | ProjectionElem::OpaqueCast(_)
                | ProjectionElem::UnwrapUnsafeBinder(_)
                | ProjectionElem::PhantomDeref
                | ProjectionElem::Wrap(_)
                | ProjectionElem::View(_) => {}
            }
        }
        // Whole-place wiring value. A reference place is not itself
        // an access (receiver temporaries copy `&self` / `&field`
        // freely in generated code): its source field projection,
        // the marked signature, or the deref place governs it.
        let place_ty = place.ty(body, self.tcx).ty;
        if matches!(place_ty.kind(), ty::Ref(..) | ty::RawPtr(..)) {
            return;
        }
        let wiring: Vec<&str> = self
            .wiring_kinds(place_ty)
            .into_iter()
            .filter(|k| matches!(*k, "CompHandle" | "MethodRef" | "component"))
            .collect();
        if wiring.is_empty() {
            return;
        }
        // Bare argument-local copy of a reference (reborrow) and the
        // self deref are not accesses; the signature check (marked
        // roots) and the source place (recursed callees) govern them.
        let local_idx = place.local.index();
        if place.projection.is_empty()
            && local_idx >= 1
            && local_idx <= body.arg_count
            && matches!(place_ty.kind(), ty::Ref(..))
        {
            return;
        }
        if local_idx == 1
            && place.projection.len() == 1
            && matches!(place.projection[0], ProjectionElem::Deref)
            && wiring == ["component"]
        {
            return;
        }
        let key = format!("ifc|{}|{}", self.root, wiring.join("/"));
        if self.local_err_seen.insert(key) {
            self.err(
                span,
                format!(
                    "ratchet driver: {}: interface-only access (spec §3): place of \
                     wiring type `{}` (`{}`) in checked code; handles and \
                     components are construct-time wiring, not action data — \
                     reach the child through a #[caller] interface \
                     (call/try_call/rdy), with a query #[callee] for \
                     observability, or read it from testbench code via borrow()",
                    self.root,
                    wiring.join("/"),
                    place_ty
                ),
            );
        }
    }

    fn check_rvalue(&mut self, body: &Body<'tcx>, rvalue: &Rvalue<'tcx>, span: Span) {
        // Unchecked plain-integer arithmetic: overflow semantics
        // must not flip with build profile (spec §1). With the
        // overflow-checks pin, MIR carries *WithOverflow ops plus an
        // assert; without it (release default), plain Add/Sub/Mul/
        // Shl/Shr/Neg wrap silently. check.sh runs the release
        // profile so a missing pin is visible here. Float ops are
        // IEEE-defined in every profile and pass; wrapping_* and
        // Bits arithmetic are calls, not MIR ops, and pass.
        let unchecked = match rvalue {
            Rvalue::BinaryOp(op, pair)
                if matches!(
                    op,
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl | BinOp::Shr
                ) =>
            {
                let lhs_ty = pair.0.ty(&body.local_decls, self.tcx);
                matches!(lhs_ty.kind(), ty::Int(_) | ty::Uint(_))
            }
            Rvalue::UnaryOp(UnOp::Neg, op) => {
                let ty = op.ty(&body.local_decls, self.tcx);
                matches!(ty.kind(), ty::Int(_))
            }
            _ => false,
        };
        if unchecked {
            self.err(
                span,
                format!(
                    "ratchet driver: {}: unchecked plain-integer arithmetic in checked \
                     code; overflow semantics are pinned to fault in every profile \
                     (spec §1) — add overflow-checks = true to [profile.dev] and \
                     [profile.release] in the workspace root manifest, or spell \
                     wrapping arithmetic wrapping_*/saturating_*/checked_* or Bits<N>",
                    self.root
                ),
            );
        }
        match rvalue {
            Rvalue::ThreadLocalRef(def) => {
                self.err(
                    span,
                    format!(
                        "ratchet driver: {}: thread-local `{}` accessed in checked code; \
                         pure helpers and actions have no hidden state (spec §2)",
                        self.root,
                        self.tcx.def_path_str(*def)
                    ),
                );
            }
            Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place) => {
                let _ = place;
            }
            _ => {}
        }
        // Static references appear as constant operands holding a
        // pointer into a static allocation, wherever they occur.
        let mut operands: Vec<&Operand<'tcx>> = Vec::new();
        match rvalue {
            Rvalue::Use(op, _) | Rvalue::Repeat(op, _) | Rvalue::Cast(_, op, _) => {
                operands.push(op)
            }
            Rvalue::BinaryOp(_, pair) => {
                operands.push(&pair.0);
                operands.push(&pair.1);
            }
            Rvalue::UnaryOp(_, op) => operands.push(op),
            Rvalue::Aggregate(_, ops) => operands.extend(ops.iter()),
            _ => {}
        }
        let mut sink = Vec::new();
        for op in operands {
            self.check_operand(op, span, &mut sink);
        }
    }

    fn check_operand(&mut self, op: &Operand<'tcx>, span: Span, code_defs: &mut Vec<DefId>) {
        if let Operand::Constant(c) = op {
            collect_code_defs(c.const_.ty(), code_defs);
            if let rustc_middle::mir::Const::Val(val, _) = c.const_ {
                let alloc_id = match val {
                    rustc_middle::mir::ConstValue::Indirect { alloc_id, .. } => Some(alloc_id),
                    rustc_middle::mir::ConstValue::Scalar(
                        rustc_middle::mir::interpret::Scalar::Ptr(ptr, _),
                    ) => Some(ptr.provenance.alloc_id()),
                    _ => None,
                };
                if let Some(alloc_id) = alloc_id {
                    if let rustc_middle::mir::interpret::GlobalAlloc::Static(def) =
                        self.tcx.global_alloc(alloc_id)
                    {
                        self.err(
                            span,
                            format!(
                                "ratchet driver: {}: static `{}` accessed in checked code; \
                                 actions and pure helpers have no hidden state (spec §2)",
                                self.root,
                                self.tcx.def_path_str(def)
                            ),
                        );
                    }
                }
            }
        }
    }

    fn check_drop_ty(&mut self, ty: Ty<'tcx>, span: Span) {
        // Find user Drop impls reachable in the dropped type and
        // check their bodies like any other reachable code.
        let mut seen = FxHashSet::default();
        self.check_drop_ty_inner(ty, span, &mut seen);
    }

    fn check_drop_ty_inner(
        &mut self,
        ty: Ty<'tcx>,
        span: Span,
        seen: &mut FxHashSet<(DefId, String)>,
    ) {
        match ty.kind() {
            ty::Adt(adt, args) => {
                let def = adt.did();
                if let Some(dtor) = self.tcx.adt_destructor(def) {
                    if dtor.did.is_local() {
                        let desc = format!(
                            "Drop impl for {} (reachable from {})",
                            self.tcx.def_path_str(def),
                            self.root
                        );
                        self.check_fn(dtor.did, &desc, false);
                    } else if !matches!(self.crate_name(def).as_str(), "core" | "alloc" | "std" | "ratchet")
                    {
                        self.err(
                            span,
                            format!(
                                "ratchet driver: {}: Drop impl of foreign type `{}` runs in \
                                 checked code and is not marked pure (spec §2)",
                                self.root,
                                self.tcx.def_path_str(def)
                            ),
                        );
                    }
                }
                let key = (def, format!("{:?}", args));
                if !seen.insert(key) {
                    return;
                }
                for field in adt.all_fields() {
                    let fty = field.ty(self.tcx, args).skip_norm_wip();
                    self.check_drop_ty_inner(fty, span, seen);
                }
                for arg in args.iter() {
                    if let Some(t) = arg.as_type() {
                        self.check_drop_ty_inner(t, span, seen);
                    }
                }
            }
            ty::Array(elem, _) | ty::Slice(elem) => self.check_drop_ty_inner(elem, span, seen),
            ty::Tuple(elems) => {
                for e in elems.iter() {
                    self.check_drop_ty_inner(e, span, seen);
                }
            }
            _ => {}
        }
    }

    fn check_call(&mut self, func: &Operand<'tcx>, span: Span) {
        let func_ty = match func {
            Operand::Constant(c) => c.const_.ty(),
            _ => {
                self.err(
                    span,
                    format!(
                        "ratchet driver: {}: indirect call in checked code; \
                         dispatch is an unchecked code channel (spec §2)",
                        self.root
                    ),
                );
                return;
            }
        };
        let (def, args) = match func_ty.kind() {
            ty::FnDef(def, args) => (def, args.skip_binder()),
            _ => {
                self.err(
                    span,
                    format!(
                        "ratchet driver: {}: indirect call through `{}` in checked code; \
                         dispatch is an unchecked code channel (spec §2)",
                        self.root, func_ty
                    ),
                );
                return;
            }
        };
        // Resolve trait methods to the concrete impl where possible
        // (impure Add/Clone/Index impls are local defs after this).
        // The typing env must be the caller body owner's, not the
        // callee def's: args may mention the caller's generic
        // parameters (e.g. `PendingBatch<T, MAX>` in a const-generic
        // component, resolved through `SlotCheck`), and resolving
        // those against the trait method's param-env panics in the
        // trait solver (`cannot find !BoundConst ... in param-env`).
        let env_owner = self.cur_local.map(|d| d.to_def_id()).unwrap_or(def);
        let resolved = ty::Instance::try_resolve(
            self.tcx,
            ty::TypingEnv::codegen(self.tcx, env_owner),
            def,
            args,
        )
        .ok()
        .flatten()
        .map(|inst| inst.def_id())
        .unwrap_or(def);
        let def_path = self.tcx.def_path_str(resolved);
        let krate = self.crate_name(resolved);

        // Constructor spelling backstop (spec §2): the macro layer
        // exempts a capitalized call target as a value constructor
        // (tuple variant `Cursor::At(idx)`, tuple struct
        // `Point(x, y)`), but a capitalized *function* is spelled
        // the same way. Constructors lower to MIR aggregates, never
        // calls — so a call whose resolved target is a capitalized
        // function is not a constructor, whatever it was spelled
        // as, and rejects unless it is a marked `#[cl_pure]` helper
        // (a capitalized sibling/associated helper, whose body is
        // checked and whose summary is charged). A renamed import
        // of a lowercase local function (`use make as Make;`) is
        // not caught by name; its body is recursed into below like
        // any local call, so impurity still rejects.
        if matches!(self.tcx.def_kind(resolved), DefKind::Ctor(..)) {
            return; // a real constructor, if one ever reaches a call
        }
        let callee_name = self.tcx.item_name(resolved).to_string();
        let capitalized = callee_name
            .chars()
            .next()
            .map(|c| c.is_ascii_uppercase())
            .unwrap_or(false)
            && !(callee_name.len() > 1
                && callee_name.chars().any(|c| c.is_ascii_uppercase())
                && !callee_name.chars().any(|c| c.is_ascii_lowercase()));
        if capitalized {
            let marked_pure = resolved
                .as_local()
                .and_then(|local| marker(self.tcx, local))
                .map(|(kind, _)| kind == "pure" || kind == "descriptor")
                .unwrap_or(false);
            if !marked_pure {
                self.err(
                    span,
                    format!(
                        "ratchet driver: {}: call to `{}` in checked code; \
                         a capitalized call target is exempt only as a value \
                         constructor (tuple variant / tuple struct), and this \
                         resolves to a function, not a constructor (spec §2) — \
                         spell a helper `pure::foo(...)` or \
                         `pure::Msg::decode(...)` so its body is checked and \
                         its summary charged",
                        self.root, def_path
                    ),
                );
                return;
            }
        }

        if resolved.is_local() {
            // Marked or not, local code is checked transitively.
            // Descriptors are summary machinery, exempt.
            if let Some(local) = resolved.as_local() {
                if let Some((kind, _)) = marker(self.tcx, local) {
                    if kind == "descriptor" {
                        return;
                    }
                }
            }
            let desc = format!("{} (called from {})", def_path, self.root);
            self.check_fn(resolved, &desc, false);
            return;
        }

        if krate == "ratchet" {
            return; // runtime slot/caller operations
        }

        if matches!(krate.as_str(), "core" | "alloc" | "std") {
            const BANNED: &[&str] = &[
                "::cell::",
                "sync::atomic",
                "std::sync::",
                "std::fs::",
                "std::io::",
                "std::thread::",
                "std::env::",
                "std::process::",
                "std::net::",
                "std::os::",
                "mem::transmute",
                "core::ptr::write",
                "core::ptr::copy",
                "core::ptr::drop_in_place",
                "intrinsics::atomic",
                "UnsafeCell",
            ];
            // Overflow-flipping core calls (spec §1): these reach
            // MIR as calls, not unchecked ops, so the rvalue check
            // cannot see them, and their meaning flips with the
            // caller's overflow-checks setting. The macro whitelist
            // already rejects the spellings in checked bodies; this
            // catches macro-unchecked local code (trait/Drop/Clone
            // impls) the behavior walk recurses into. Float `abs`
            // (`core::f64::<impl f64>::abs`) is IEEE-defined and
            // passes; only the signed-integer form rejects.
            let overflow_call = (def_path.starts_with("core::num::<impl ")
                && (def_path.ends_with(">::abs") || def_path.ends_with(">::pow")))
                || def_path.ends_with("::Iterator::sum")
                || def_path.ends_with("::Iterator::product")
                || is_primitive_int_ops_call(&def_path);
            if overflow_call {
                self.err(
                    span,
                    format!(
                        "ratchet driver: {}: call to `{}` in checked code; \
                         unchecked plain-integer arithmetic whose overflow \
                         semantics flip with build profile (spec §1) — spell \
                         wrapping_*/saturating_*/checked_*/unsigned_abs or \
                         Bits<N>, and fold with a checked closure instead of \
                         sum/product",
                        self.root, def_path
                    ),
                );
            }
            if BANNED.iter().any(|b| def_path.contains(b)) {
                self.err(
                    span,
                    format!(
                        "ratchet driver: {}: call to `{}` in checked code; \
                         interior-mutability / environment access is not pure (spec §2)",
                        self.root, def_path
                    ),
                );
            }
            return;
        }

        self.err(
            span,
            format!(
                "ratchet driver: {}: call to unmarked foreign function `{}` (crate `{}`) \
                 in checked code; only #[cl_pure]-checked helpers, Ratchet runtime \
                 operations, and whitelisted core/std functions may be called (spec §2)",
                self.root, def_path, krate
            ),
        );
    }
}

/// Primitive-integer arithmetic called through the trait, e.g.
/// `<i64 as std::ops::Add>::add`: same overflow-flip as the MIR op
/// form (spec §1). Float trait arithmetic is IEEE-defined and
/// passes; ADT impls are local (recursed) or foreign (rejected).
fn is_primitive_int_ops_call(def_path: &str) -> bool {
    const INTS: &[&str] = &[
        "i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32",
        "u64", "u128", "usize",
    ];
    const OPS: &[&str] = &[
        ">::add", ">::sub", ">::mul", ">::shl", ">::shr", ">::neg",
        ">::add_assign", ">::sub_assign", ">::mul_assign",
        ">::shl_assign", ">::shr_assign",
    ];
    let Some(rest) = def_path.strip_prefix('<') else {
        return false;
    };
    let Some((self_ty, _)) = rest.split_once(" as ") else {
        return false;
    };
    INTS.contains(&self_ty)
        && def_path.contains("::ops::")
        && OPS.iter().any(|op| def_path.ends_with(op))
}

struct PlaceCollector<'tcx> {
    places: Vec<(Place<'tcx>, Location)>,
}

impl<'tcx> Visitor<'tcx> for PlaceCollector<'tcx> {
    fn visit_place(
        &mut self,
        place: &Place<'tcx>,
        _context: PlaceContext,
        location: Location,
    ) {
        self.places.push((*place, location));
        self.super_place(place, _context, location);
    }
}

fn collect_code_defs(ty: Ty<'_>, out: &mut Vec<DefId>) {
    match ty.kind() {
        ty::Closure(def, _) | ty::FnDef(def, _) => out.push(def),
        ty::Adt(_, args) => {
            for arg in args.iter() {
                if let Some(t) = arg.as_type() {
                    collect_code_defs(t, out);
                }
            }
        }
        ty::Array(elem, _) | ty::Slice(elem) | ty::Ref(_, elem, _) | ty::RawPtr(elem, _) => {
            collect_code_defs(elem, out)
        }
        ty::Tuple(elems) => {
            for e in elems.iter() {
                collect_code_defs(e, out);
            }
        }
        _ => {}
    }
}

fn check_crate(tcx: TyCtxt<'_>) {
    let mut checker = Checker {
        tcx,
        errors: 0,
        visited_fns: FxHashSet::default(),
        visited_tys: FxHashSet::default(),
        visited_local_tys: FxHashSet::default(),
        local_err_seen: FxHashSet::default(),
        cur_local: None,
        root: String::new(),
        suppress_embedded: false,
        component_adts: FxHashSet::default(),
        cur_field_class: None,
    };
    // Component ADTs, foreign included: every ClComponent impl's
    // self type. The trait is found among the ratchet crate's root
    // re-exports; impls are enumerated across the crate graph, so a
    // component defined in a dependency crate (whose marker
    // attribute is not in this crate's HIR) is still detected when
    // nested in a plain struct or touched in an action.
    for krate in tcx.crates(()) {
        if tcx.crate_name(*krate).to_string() != "ratchet" {
            continue;
        }
        let root = DefId { krate: *krate, index: rustc_hir::def_id::CRATE_DEF_INDEX };
        for child in tcx.module_children(root) {
            if child.ident.to_string() == "ClComponent" {
                if let Some(trait_def) = child.res.opt_def_id() {
                    for impl_def in tcx.all_impls(trait_def) {
                        let self_ty = tcx.type_of(impl_def).skip_binder();
                        if let ty::Adt(adt, _) = self_ty.kind() {
                            checker.component_adts.insert(adt.did());
                        }
                    }
                }
            }
        }
    }
    let mut fields: Vec<(LocalDefId, String)> = Vec::new();
    let mut roots: Vec<(LocalDefId, String)> = Vec::new();
    for def in tcx.hir_crate_items(()).definitions() {
        match marker(tcx, def) {
            Some((kind, _)) if kind == "component" => {
                // Field defs are not crate items; walk the ADT.
                let adt = tcx.adt_def(def);
                for field in adt.all_fields() {
                    if let Some(fdef) = field.did.as_local() {
                        if let Some((fkind, class)) = marker(tcx, fdef) {
                            if fkind == "field" {
                                fields.push((fdef, class));
                            }
                        }
                    }
                }
            }
            Some((kind, arg)) if kind == "action" => {
                roots.push((def, format!("{} (#[{}] action)", tcx.def_path_str(def), arg)))
            }
            Some((kind, _)) if kind == "pure" => {
                roots.push((def, format!("{} (#[cl_pure] helper)", tcx.def_path_str(def))))
            }
            _ => {}
        }
    }
    if std::env::var_os("RATCHET_DRIVER_DEBUG").is_some() {
        eprintln!(
            "ratchet-driver: crate {} fields={} roots={}",
            tcx.crate_name(rustc_hir::def_id::LOCAL_CRATE),
            fields.len(),
            roots.len()
        );
    }
    if fields.is_empty() && roots.is_empty() {
        return;
    }
    for (def, class) in &fields {
        checker.check_field(*def, class);
    }
    for (def, desc) in &roots {
        checker.check_fn(def.to_def_id(), desc, true);
    }
    if checker.errors > 0 {
        tcx.dcx().abort_if_errors();
    }
}

struct CallbacksImpl;

impl Callbacks for CallbacksImpl {
    fn after_analysis<'tcx>(
        &mut self,
        _compiler: &Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> Compilation {
        check_crate(tcx);
        Compilation::Continue
    }
}

fn main() -> std::process::ExitCode {
    let mut args: Vec<String> = std::env::args().collect();
    // RUSTC_WORKSPACE_WRAPPER invocation: argv[1] is the rustc path.
    if args.len() > 1 && args[1].ends_with("rustc") {
        args.remove(1);
    }
    // Sysroot: the driver binary does not live in the sysroot, so
    // rustc cannot infer it from argv[0]. The check script exports
    // RATCHET_SYSROOT; fall back to the pinned toolchain location
    // relative to RUSTUP_HOME.
    if !args.iter().any(|a| a == "--sysroot") {
        let sysroot = std::env::var("RATCHET_SYSROOT").unwrap_or_else(|_| {
            let home = std::env::var("RUSTUP_HOME")
                .unwrap_or_else(|_| format!("{}/.rustup", std::env::var("HOME").unwrap_or_default()));
            format!(
                "{}/toolchains/nightly-2026-12-22-x86_64-unknown-linux-gnu",
                home
            )
        });
        args.push("--sysroot".into());
        args.push(sysroot);
    }
    // Markers on, tool attribute registered, cfg declared.
    args.push("--cfg".into());
    args.push("ratchet_driver".into());
    args.push("--check-cfg".into());
    args.push("cfg(ratchet_driver)".into());
    args.push("-Zcrate-attr=feature(register_tool)".into());
    args.push("-Zcrate-attr=register_tool(ratchet_cl)".into());

    let exit = rustc_driver::catch_with_exit_code(|| {
        rustc_driver::compiler_entrypoint(&args, &mut CallbacksImpl)
    });
    exit
}
