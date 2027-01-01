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
//!    unmarked foreign functions reject. Const-like paths the macro
//!    layer accepts (`crate::foo::BAR`, `Self::MAX`,
//!    `Foo::<N>::MASK`) are resolved here: a static rejects naming
//!    it, and a const whose initializer references a static or
//!    thread-local rejects as an impure const initializer (concrete
//!    consts by allocation-provenance scan of the evaluated value,
//!    generic-dependent local consts by initializer-MIR walk). `core`/`std`/`alloc` calls
//!    are whitelisted except a banned list (cell/atomic/sync/fs/io/
//!    thread/env/process/net/transmute/raw-pointer writes). Ratchet
//!    runtime operations are whitelisted by crate. Value
//!    constructors (tuple variants, tuple structs) are exempt at
//!    the macro layer by spelling; here the resolved target
//!    decides — constructors lower to MIR aggregates, never calls,
//!    so a call resolving to a capitalized function that is not a
//!    marked `#[cl_pure]` helper rejects: the constructor spelling
//!    cannot launder an unchecked body. A local closure call
//!    (`let f = |x| ..; f(v)`) resolves in MIR to the closure def
//!    itself (or, through a copied/moved closure value, to a
//!    closure-typed place); the driver recurses the closure body
//!    like any local callee, so impurity captured or referenced
//!    inside the closure rejects by name, while fn-pointer and
//!    `dyn Fn` dispatch remain indirect-call rejections (a generic
//!    `Fn`-bound call passes like other generic trait calls; the
//!    concrete closure body is recursed where its type appears in
//!    the caller's locals). `Type::default()` is constructor-like
//!    plain-data construction only when the resolved `Default`
//!    impl is derived (`#[automatically_derived]` on the parent
//!    impl, local or foreign — the attribute survives in crate
//!    metadata) or a plain-data core/ratchet impl (numeric/bool/
//!    char, `Option`, array/tuple elementwise, `PhantomData`,
//!    `Bits`/`Pending`/`PendingBatch`/`Next`, `ProbeVal<T>` with
//!    `T` verified); a hand-written `impl Default` (or inherent
//!    `Type::default()` associated fn) rejects by name, since
//!    SV/formal/frontend lower the derived default value only.
//!    Derived bodies are recursed (field defaults), and the
//!    substituted field types of a derived struct are verified
//!    elementwise, so a generic derived struct instantiated with a
//!    hand-written-Default type rejects at the concrete call site;
//!    a bare generic `T::default()` cannot be verified and rejects
//!    unless it occurs inside a derived `Default` impl itself
//!    (whose concrete instantiation is verified at its call site).
//!    The indirect spellings that construct a default inside core
//!    (`Option`/`Result::unwrap_or_default`,
//!    `Option::get_or_insert_default`, `core::mem::take`, and
//!    `Default::default` passed as a function value) verify the
//!    constructed type the same way. A `#[cl_pure]` helper in a
//!    foreign crate is recognized by its summary descriptor: the
//!    `ratchet_cl::pure` tool attribute is inert and does not
//!    survive into crate metadata, but the macro always emits a
//!    sibling `__cl_summary_<name>(&mut Summary, &str, Elem)`
//!    descriptor beside the helper, which does. Recognition is
//!    therefore descriptor presence with the exact descriptor
//!    signature in the same module/impl; the helper body itself
//!    was macro-checked at its own crate's compile and is
//!    MIR-checked when that crate runs under the driver (the
//!    default `check.sh` over the stdlib, or the downstream
//!    workspace wrapper when the helper crate is a workspace
//!    member).
//! 3. **Registration**: a component type appearing in another
//!    component's storage (embedded by value, possibly nested in a
//!    plain struct) rejects — registration is explicit (`Sim::add`),
//!    so an embedded instance would never tick. Elaboration catches
//!    the direct/container forms; this walk catches nesting.
//! 4. **Const minting** (spec §1 `Const<T>`): a call to the
//!    `Const::__cl_mint` primitive in checked code (including
//!    macro-unchecked local code the behavior walk recurses into,
//!    e.g. trait/Clone impls) rejects unless its argument is a
//!    compile-time constant (`const_lit!(...)`) or a direct read
//!    of a plain (config) component field (the generated
//!    `cfg_<field>()` accessor). A runtime value therefore cannot
//!    be laundered into an elaboration constant.
//! 8. **Probe layers** (spec §1, ruled Q6–Q9; force/release
//!    Q7): `Probe<T>` / `ProbeState<T>` /
//!    `ProbeHandle<T>` are wiring kinds for checked code — a place
//!    projecting through a probe-containing field (alias-hidden
//!    and plain-struct-nested included), a probe value in a place
//!    or marked signature, and any `Probe`/`ProbeState`/
//!    `ProbeHandle` accessor call in checked code reject, so
//!    observation can never feed design logic. The one exempt
//!    projection is the first field projection through a
//!    stateful-probe field itself, which the `probe!(..)` update
//!    expansion needs (`self.acc.__cl_probe_add(..)` plus the
//!    layer gate and current-value read); the accessor ban still
//!    rejects `get`/`sample`/cell reads there, and a whole-place
//!    copy or helper signature carrying the accumulator still
//!    rejects. The generated probe evaluator is marked
//!    `action_probe` and checked as a root (synth subset applies
//!    on synth components); it may read design fields but not
//!    probes, including itself. Storage: `Probe<T>` lives only in
//!    a `#[probe]` field, `ProbeState<T>` only in a
//!    `#[probe(state, ..)]` field (excluded from SV layout facts
//!    like ghost state). Probe payload `ProbeVal<T>` is the
//!    opposite storage shape: ordinary payload/state/next data
//!    (not wiring), zero-width in SV layout facts, write/
//!    transform-only in checked code — a `probe_value()` call
//!    in checked code rejects by name, while construction,
//!    propagation, and `wrapping_add`/`wrapping_sub` pass.
//! 5. **Overflow**: unchecked plain-integer arithmetic (`Add`/`Sub`/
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
//! 7. **Synth subset + layout + cost report** (SV P0,
//!    `docs/SV_EXPLORATION.md` §7, D1–D10): for
//!    `#[cl_component(synth)]` / `#[cl_component(blackbox)]`
//!    components, a resolved-type walk rejects alias-hidden
//!    `usize`/`isize` (D2), floats, and `char` in storage, payload,
//!    config, and callee/caller port types; packed layout facts
//!    (MSB-first structs, enum tag+payload, `Option`, `Bits<N>`,
//!    arrays, pending/batch/next/poison wrappers) are computed from
//!    resolved types in the `ratchet::sv::TypeLayout::describe`
//!    grammar for the P1 emitter; div/mod sites in synth-rooted
//!    actions are censused with operand widths and divisor
//!    constness (D4 mandatory cost report); recursion reachable
//!    from a synth action rejects. Report lines (`ratchet-sv:`)
//!    print whenever the crate contains a marked component.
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

// ---------- SV P0: synth subset, layout, cost report ----------
//
// Driver layer of the synthesizable-subset checker
// (docs/SV_EXPLORATION.md §7, D1–D10): resolved-type subset walk
// for synth/blackbox components (alias-hidden usize/float/char),
// packed-layout computation mirroring `ratchet::sv::TypeLayout`
// (same describe grammar; the driver cannot depend on the runtime
// crate), div/mod MIR census for the mandatory cost report (D4),
// and call-graph cycle check for synth-rooted actions (recursion
// excluded). Report lines are prefixed `ratchet-sv:` and printed
// whenever the crate contains a marked component.

fn markers(tcx: TyCtxt<'_>, def: LocalDefId) -> Vec<(String, String)> {
    let hir_id = tcx.local_def_id_to_hir_id(def);
    let mut out = Vec::new();
    for attr in tcx.hir_attrs(hir_id) {
        if let rustc_attr_ir::Attribute::Tool { item, .. } = attr {
            let segs: Vec<String> =
                item.path.segments.iter().map(|s| s.to_string()).collect();
            if segs.len() == 2 && segs[0] == "ratchet_cl" {
                let name = &segs[1];
                if let Some(class) = name.strip_prefix("field_") {
                    out.push(("field".into(), class.to_string()));
                } else if let Some(kind) = name.strip_prefix("action_") {
                    out.push(("action".into(), kind.to_string()));
                } else {
                    out.push((name.clone(), String::new()));
                }
            }
        }
    }
    out
}

fn tag_width(variants: usize) -> u32 {
    if variants <= 1 {
        0
    } else {
        (usize::BITS - (variants - 1).leading_zeros()) as u32
    }
}

fn int_width(tcx: TyCtxt<'_>, ty: Ty<'_>) -> Option<u32> {
    match ty.kind() {
        ty::Bool => Some(1),
        ty::Int(t) => match t {
            ty::IntTy::I8 => Some(8),
            ty::IntTy::I16 => Some(16),
            ty::IntTy::I32 => Some(32),
            ty::IntTy::I64 => Some(64),
            ty::IntTy::I128 => Some(128),
            ty::IntTy::Isize => None,
        },
        ty::Uint(t) => match t {
            ty::UintTy::U8 => Some(8),
            ty::UintTy::U16 => Some(16),
            ty::UintTy::U32 => Some(32),
            ty::UintTy::U64 => Some(64),
            ty::UintTy::U128 => Some(128),
            ty::UintTy::Usize => None,
        },
        _ => {
            let _ = tcx;
            None
        }
    }
}

struct Checker<'tcx> {
    tcx: TyCtxt<'tcx>,
    errors: usize,
    /// Local fns already MIR-checked (by DefId; generic bodies are
    /// checked once in generic form — statics and banned calls are
    /// visible without monomorphization).
    visited_fns: FxHashSet<(DefId, bool)>,
    /// Const/associated-const initializers already purity-checked
    /// (by def + generic args), across all checked bodies.
    visited_consts: FxHashSet<(DefId, String)>,
    /// Call stack for synth recursion detection.
    fn_stack: Vec<DefId>,
    /// Whether the fn currently being checked is reachable from a
    /// synth action (subset body rules + div/mod census apply).
    cur_synth: bool,
    /// Local component ADTs marked synth / blackbox.
    synth_comps: FxHashSet<DefId>,
    blackbox_comps: FxHashSet<DefId>,
    /// `ratchet-sv:` report lines (layout, then cost at print).
    sv_layout_lines: Vec<String>,
    sv_cost_lines: Vec<String>,
    sv_err_seen: FxHashSet<String>,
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
    /// Fn whose MIR is currently being checked (for the derived-
    /// `Default` generic-parameter exemption: `T::default()`
    /// inside a derived impl body is verified at the concrete
    /// instantiation site, not here).
    cur_fn: Option<DefId>,
    /// Cached `core::default::Default::default` trait method def
    /// (outer `None` = not looked up yet).
    default_fn: Option<Option<DefId>>,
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
                        "MethodRef" | "LatencyMethodRef" => {
                            push("MethodRef", out);
                            return;
                        }
                        "Caller" | "CallerInner" => push("Caller", out),
                        "Probe" | "ProbeState" | "ProbeHandle" => push("Probe", out),
                        "Caller" | "CallerInner" | "ContractCaller" | "LatencyCaller" => push("Caller", out),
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

    /// Component ADT owning a method (impl self type), if any.
    fn parent_comp(&self, def: LocalDefId) -> Option<DefId> {
        let impl_def = self.tcx.impl_of_assoc(def.to_def_id())?;
        let self_ty = self.tcx.type_of(impl_def).skip_binder();
        match self_ty.kind() {
            ty::Adt(adt, _) => Some(adt.did()),
            _ => None,
        }
    }

    fn synth_err(&mut self, span: Span, msg: String) {
        let key = format!("{}|{msg}", self.root);
        if self.sv_err_seen.insert(key) {
            self.err(span, msg);
        }
    }

    /// Resolved-type synth-subset walk (D2 + float/char exclusion):
    /// alias-hidden banned types in storage/payload/config/ports.
    /// Wiring handles are exempt (hierarchy link, not data);
    /// `Caller<A, R>` ports are walked; generic parameters are the
    /// recorded ceiling (checked where a concrete type is spelled
    /// into a marked field/signature).
    fn check_synth_ty(
        &mut self,
        ty: Ty<'tcx>,
        span: Span,
        stack: &mut Vec<(DefId, String)>,
    ) {
        let banned = |what: &str| {
            format!(
                "ratchet driver: {}: synth subset (SV P0): `{what}` in resolved \
                 type `{ty}`; usize/isize have no width truth in \
                 storage/payload/ports (D2 — sized integer or Bits<N>; usize \
                 stays legal in index/cast/const positions and as the family \
                 index), floats have no MVP datapath lowering (Bits<32>/\
                 Bits<64> plus a blackbox FP unit), char is not a hardware type",
                self.root
            )
        };
        match ty.kind() {
            ty::Int(ty::IntTy::Isize) => {
                let m = banned("isize");
                self.synth_err(span, m);
            }
            ty::Uint(ty::UintTy::Usize) => {
                let m = banned("usize");
                self.synth_err(span, m);
            }
            ty::Float(_) => {
                let m = banned("float");
                self.synth_err(span, m);
            }
            ty::Char => {
                let m = banned("char");
                self.synth_err(span, m);
            }
            ty::Tuple(elems) => {
                for e in elems.iter() {
                    self.check_synth_ty(e, span, stack);
                }
            }
            ty::Array(elem, _) | ty::Slice(elem) => {
                self.check_synth_ty(elem, span, stack)
            }
            ty::Ref(_, inner, _) => self.check_synth_ty(inner, span, stack),
            ty::Adt(adt, args) => {
                let def = adt.did();
                let krate = self.crate_name(def);
                let name = self.tcx.item_name(def).to_string();
                if krate == "ratchet"
                    && matches!(name.as_str(), "CompHandle" | "MethodRef")
                {
                    return; // hierarchy link, not data
                }
                if krate == "ratchet" && name == "ProbeVal" {
                    return; // probe payload: zero-width, inner excluded
                }
                if self.is_component_adt(def) {
                    return; // embedded: rejected by the storage walk
                }
                // Wrappers / containers: walk generic type arguments
                // (payload / ports / element), not internals.
                let peel_args = (krate == "ratchet"
                    && matches!(
                        name.as_str(),
                        "Pending" | "PendingBatch" | "Next" | "Poison" | "Caller"
                            | "ContractCaller" | "LatencyCaller" | "Bits" | "Probe"
                            | "ProbeState"
                    ))
                    || matches!(name.as_str(), "Option" | "Result" | "Vec")
                        && matches!(krate.as_str(), "core" | "alloc" | "std");
                if peel_args {
                    for arg in args.iter() {
                        if let Some(t) = arg.as_type() {
                            self.check_synth_ty(t, span, stack);
                        }
                    }
                    return;
                }
                let key = (def, format!("{:?}", args));
                if stack.contains(&key) {
                    let m = format!(
                        "ratchet driver: {}: synth subset (SV P0): recursive type \
                         `{}` has no finite packed layout",
                        self.root,
                        self.tcx.def_path_str(def)
                    );
                    self.synth_err(span, m);
                    return;
                }
                stack.push(key);
                for field in adt.all_fields() {
                    let fty = field.ty(self.tcx, args).skip_norm_wip();
                    self.check_synth_ty(fty, span, stack);
                }
                stack.pop();
            }
            ty::Alias(_, alias) => {
                for arg in alias.args.iter() {
                    if let Some(t) = arg.as_type() {
                        self.check_synth_ty(t, span, stack);
                    }
                }
            }
            _ => {}
        }
    }

    fn contains_float(&self, ty: Ty<'tcx>, stack: &mut Vec<(DefId, String)>) -> bool {
        match ty.kind() {
            ty::Float(_) => true,
            ty::Tuple(elems) => {
                elems.iter().any(|e| self.contains_float(e, stack))
            }
            ty::Array(elem, _) | ty::Slice(elem) | ty::Ref(_, elem, _) => {
                self.contains_float(elem, stack)
            }
            ty::Adt(adt, args) => {
                let def = adt.did();
                let key = (def, format!("{:?}", args));
                if stack.contains(&key) {
                    return false;
                }
                if self.crate_name(def) == "ratchet"
                    && self.tcx.item_name(def).to_string() == "ProbeVal"
                {
                    return false; // probe payload inner is excluded
                }
                // Generic arguments first (Option<f64>, Pending<f64>),
                // then ADT fields for user structs.
                for arg in args.iter() {
                    if let Some(t) = arg.as_type() {
                        if self.contains_float(t, stack) {
                            return true;
                        }
                    }
                }
                if matches!(self.crate_name(def).as_str(), "core" | "alloc" | "std" | "ratchet")
                {
                    return false;
                }
                stack.push(key);
                let found = adt.all_fields().any(|field| {
                    let fty = field.ty(self.tcx, args).skip_norm_wip();
                    self.contains_float(fty, stack)
                });
                stack.pop();
                found
            }
            ty::Alias(_, alias) => alias
                .args
                .iter()
                .filter_map(|a| a.as_type())
                .any(|t| self.contains_float(t, stack)),
            _ => false,
        }
    }

    /// Packed layout of a resolved type, in the
    /// `ratchet::sv::TypeLayout::describe` grammar, with total width
    /// when known (`None` for generic parameters, frozen vecs, and
    /// banned types). Structs pack MSB-first in declaration order;
    /// payload enums are tag + max payload, right-aligned.
    fn layout_of(
        &self,
        ty: Ty<'tcx>,
        stack: &mut Vec<(DefId, String)>,
    ) -> (String, Option<u32>) {
        match ty.kind() {
            ty::Bool => ("bool".into(), Some(1)),
            ty::Int(_) | ty::Uint(_) => match int_width(self.tcx, ty) {
                Some(w) => {
                    let signed = matches!(ty.kind(), ty::Int(_));
                    (format!("{}{w}", if signed { "i" } else { "u" }), Some(w))
                }
                None => (format!("opaque<{ty}>"), None),
            },
            ty::Tuple(elems) => {
                if elems.is_empty() {
                    return ("()".into(), Some(0));
                }
                let parts: Vec<(String, Option<u32>)> =
                    elems.iter().map(|e| self.layout_of(e, stack)).collect();
                let width = parts
                    .iter()
                    .try_fold(0u32, |acc, (_, w)| w.map(|w| acc + w));
                let desc = format!(
                    "({})",
                    parts.iter().map(|(d, _)| d.as_str()).collect::<Vec<_>>().join(",")
                );
                (desc, width)
            }
            ty::Array(elem, len) => {
                let (edesc, ew) = self.layout_of(elem, stack);
                let n = len.try_to_target_usize(self.tcx);
                (
                    format!("[{edesc};{}]", n.map(|n| n.to_string()).unwrap_or("?".into())),
                    match (ew, n) {
                        (Some(w), Some(n)) => Some(w * n as u32),
                        _ => None,
                    },
                )
            }
            ty::Ref(_, inner, _) => self.layout_of(inner, stack),
            ty::Param(p) => (format!("opaque<{}>", p.name), None),
            ty::Adt(adt, args) => {
                let def = adt.did();
                let krate = self.crate_name(def);
                let name = self.tcx.item_name(def).to_string();
                let type_args: Vec<Ty<'tcx>> =
                    args.iter().filter_map(|a| a.as_type()).collect();
                let const_arg = args
                    .iter()
                    .filter_map(|a| a.as_const())
                    .find_map(|c| c.try_to_target_usize(self.tcx));
                if krate == "ratchet" {
                    match name.as_str() {
                        "Bits" => {
                            return match const_arg {
                                Some(n) => (format!("bits<{n}>"), Some(n as u32)),
                                None => ("bits<?>".into(), None),
                            }
                        }
                        "Pending" | "Next" | "Poison" => {
                            let (edesc, ew) = type_args
                                .first()
                                .map(|t| self.layout_of(*t, stack))
                                .unwrap_or(("opaque<?>".into(), None));
                            let kind = name.to_lowercase();
                            let width = ew.map(|w| if name == "Poison" { w } else { w + 1 });
                            return (
                                format!(
                                    "{kind}<{}>({edesc})",
                                    width.map(|w| w.to_string()).unwrap_or("?".into())
                                ),
                                width,
                            );
                        }
                        "PendingBatch" => {
                            let (edesc, ew) = type_args
                                .first()
                                .map(|t| self.layout_of(*t, stack))
                                .unwrap_or(("opaque<?>".into(), None));
                            let width = match (ew, const_arg) {
                                (Some(w), Some(n)) => {
                                    Some(tag_width(n as usize + 1).max(1) + w * n as u32)
                                }
                                _ => None,
                            };
                            return (
                                format!(
                                    "batch<{}>({edesc},{})",
                                    width.map(|w| w.to_string()).unwrap_or("?".into()),
                                    const_arg
                                        .map(|n| n.to_string())
                                        .unwrap_or("?".into())
                                ),
                                width,
                            );
                        }
                        "ProbeVal" => {
                            let (edesc, _) = type_args
                                .first()
                                .map(|t| self.layout_of(*t, stack))
                                .unwrap_or(("opaque<?>".into(), None));
                            return (format!("probe-val<0>({edesc})"), Some(0));
                        }
                        "Probe" | "ProbeState" => {
                            let (edesc, ew) = type_args
                                .first()
                                .map(|t| self.layout_of(*t, stack))
                                .unwrap_or(("opaque<?>".into(), None));
                            let kind = if name == "Probe" { "probe" } else { "probe-state" };
                            return (format!("{kind}<{}>({edesc})", ew.map(|w| w.to_string()).unwrap_or("?".into())), ew);
                        }
                        "Caller" => {
                            let a = type_args
                                .first()
                                .map(|t| self.layout_of(*t, stack).0)
                                .unwrap_or("?".into());
                            let r = type_args
                                .get(1)
                                .map(|t| self.layout_of(*t, stack).0)
                                .unwrap_or("?".into());
                            return (format!("caller<{a},{r}>"), Some(0));
                        }
                        "ContractCaller" => {
                            let m = type_args
                                .first()
                                .map(|t| format!("{t}"))
                                .unwrap_or("?".into());
                            return (format!("contract-caller<{m}>"), Some(0));
                        }
                        "CompHandle" | "MethodRef" => {
                            let inner = type_args
                                .first()
                                .map(|t| format!("{t}"))
                                .unwrap_or("?".into());
                            return (format!("handle<{inner}>"), Some(0));
                        }
                        _ => {}
                    }
                }
                if name == "Option" && krate == "core" {
                    let (edesc, ew) = type_args
                        .first()
                        .map(|t| self.layout_of(*t, stack))
                        .unwrap_or(("opaque<?>".into(), None));
                    let width = ew.map(|w| w + 1);
                    return (
                        format!(
                            "option<{}>({edesc})",
                            width.map(|w| w.to_string()).unwrap_or("?".into())
                        ),
                        width,
                    );
                }
                if name == "Vec" && matches!(krate.as_str(), "alloc" | "std") {
                    // Frozen vec: length is elaboration-known, not
                    // type-known; element layout is the fact.
                    let (edesc, _) = type_args
                        .first()
                        .map(|t| self.layout_of(*t, stack))
                        .unwrap_or(("opaque<?>".into(), None));
                    return (format!("frozen-vec<{edesc}>"), None);
                }
                let key = (def, format!("{:?}", args));
                if stack.contains(&key) {
                    return (format!("opaque<{name}>"), None);
                }
                stack.push(key);
                let result = if adt.is_enum() {
                    let variants: Vec<(String, Option<(String, Option<u32>)>)> = adt
                        .variants()
                        .iter()
                        .map(|v| {
                            let vname = v.name.to_string();
                            let fields: Vec<(String, Option<u32>)> = v
                                .fields
                                .iter()
                                .map(|f| {
                                    let fty =
                                        f.ty(self.tcx, args).skip_norm_wip();
                                    self.layout_of(fty, stack)
                                })
                                .collect();
                            let payload = match fields.len() {
                                0 => None,
                                1 => Some(fields.into_iter().next().unwrap()),
                                _ => {
                                    let w = fields.iter().try_fold(0u32, |acc, (_, w)| {
                                        w.map(|w| acc + w)
                                    });
                                    let d = format!(
                                        "({})",
                                        fields
                                            .iter()
                                            .map(|(d, _)| d.as_str())
                                            .collect::<Vec<_>>()
                                            .join(",")
                                    );
                                    Some((d, w))
                                }
                            };
                            (vname, payload)
                        })
                        .collect();
                    let tag = tag_width(variants.len());
                    let payload_w = variants
                        .iter()
                        .filter_map(|(_, p)| p.as_ref().and_then(|(_, w)| *w))
                        .max();
                    let any_payload =
                        variants.iter().any(|(_, p)| p.is_some());
                    let width = if any_payload {
                        payload_w.map(|w| tag + w)
                    } else {
                        Some(tag)
                    };
                    let inner: Vec<String> = variants
                        .iter()
                        .map(|(vname, p)| match p {
                            Some((d, _)) => format!("{vname}({d})"),
                            None => vname.clone(),
                        })
                        .collect();
                    (
                        format!(
                            "enum {name}<{tag}+{}>{{{}}}",
                            payload_w
                                .map(|w| w.to_string())
                                .unwrap_or_else(|| if any_payload { "?".into() } else { "0".into() }),
                            inner.join(",")
                        ),
                        width,
                    )
                } else {
                    let mut offset = 0u32;
                    let mut width = Some(0u32);
                    let mut parts: Vec<String> = Vec::new();
                    for field in adt.all_fields() {
                        let fty = field.ty(self.tcx, args).skip_norm_wip();
                        let (fdesc, fw) = self.layout_of(fty, stack);
                        parts.push(format!("{}:{fdesc}@{offset}", field.name));
                        match fw {
                            Some(w) => {
                                offset += w;
                                if let Some(total) = width {
                                    width = Some(total + w);
                                }
                            }
                            None => width = None,
                        }
                    }
                    (
                        format!(
                            "struct {name}<{}>{{{}}}",
                            width.map(|w| w.to_string()).unwrap_or("?".into()),
                            parts.join(",")
                        ),
                        width,
                    )
                };
                stack.pop();
                result
            }
            ty::Alias(_, alias) => {
                // Alias/projection: layout of the first type argument
                // is not the alias layout in general; report opaque
                // with the alias name (subset walk still checks args).
                let _ = alias;
                (format!("opaque<{ty}>"), None)
            }
            _ => (format!("opaque<{ty}>"), None),
        }
    }

    fn check_field(&mut self, def: LocalDefId, class: &str, synth: &str) {
        let ty = self.tcx.type_of(def).skip_binder();
        if std::env::var_os("RATCHET_DRIVER_DEBUG").is_some() {
            eprintln!("ratchet-driver: field {} ty={} kind={:?}", self.tcx.def_path_str(def), ty, ty.kind());
        }
        let span = self.tcx.def_span(def.to_def_id());
        self.root = format!("{} (#[{}] field)", self.tcx.def_path_str(def), class);
        self.cur_local = Some(def);
        self.cur_field_class = Some(class.to_string());
        self.check_ty(ty, span, &mut Vec::new());
        if !synth.is_empty() && class != "ghost" && class != "probe_state" {
            // Tier 2 ghost state and stateful probe
            // accumulators are excluded from SV emission:
            // no synth-subset walk, no layout fact.
            // SV P0: resolved-type subset walk + layout fact.
            self.check_synth_ty(ty, span, &mut Vec::new());
            let (desc, width) = self.layout_of(ty, &mut Vec::new());
            self.sv_layout_lines.push(format!(
                "ratchet-sv: layout {} [{}] {} width={}",
                self.tcx.def_path_str(def),
                synth,
                desc,
                width.map(|w| w.to_string()).unwrap_or_else(|| "?".into())
            ));
        }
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
                .filter(|k| matches!(*k, "CompHandle" | "MethodRef" | "component" | "Probe"))
                .collect(),
            // ghost: formal-only history data; any wiring in a
            // ghost field is wiring-as-data (Tier 2 ghost state).
            "ghost" => wiring.iter().copied().collect(),
            // probe / probe_state: exactly the Probe<T> /
            // ProbeState<T> storage itself; any other wiring
            // inside the probed type is wiring-as-data.
            "probe" | "probe_state" => wiring
                .iter()
                .copied()
                .filter(|k| *k != "Probe")
                .collect(),
            // plain: handles/method refs are the hierarchy link;
            // a Caller here is never registered, so it can never be
            // a legal interface.
            _ => wiring
                .iter()
                .copied()
                .filter(|k| matches!(*k, "Caller" | "Probe"))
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
                            | "ContractCaller"
                            | "LatencyCaller"
                            | "LatencyMethodRef"
                            | "CompHandle"
                            | "MethodRef"
                            | "Probe"
                            | "ProbeState"
                            | "ProbeHandle"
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
                                    "Pending" | "PendingBatch" | "Next" | "Caller" | "ContractCaller" | "LatencyCaller"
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
                            | "ContractCaller"
                            | "LatencyCaller"
                            | "LatencyMethodRef"
                            | "CompHandle"
                            | "MethodRef"
                            | "Probe"
                            | "ProbeState"
                            | "ProbeHandle"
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

    fn check_fn(&mut self, def: DefId, root_desc: &str, marked: bool, synth: bool) {
        if self.fn_stack.contains(&def) {
            if synth {
                let span = self.tcx.def_span(def);
                self.synth_err(
                    span,
                    format!(
                        "ratchet driver: {}: synth subset (SV P0): recursion                          reachable from a synth action (call graph cycle through                          `{}`); the subset call graph must be acyclic — express                          iteration as a bounded loop or a state machine + counter",
                        root_desc,
                        self.tcx.def_path_str(def)
                    ),
                );
            }
            return;
        }
        if !self.visited_fns.insert((def, synth)) {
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
        let saved_fn = std::mem::replace(&mut self.cur_fn, Some(def));
        let saved_synth = std::mem::replace(&mut self.cur_synth, synth);
        self.fn_stack.push(def);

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
            if synth && self.contains_float(local.ty, &mut Vec::new()) {
                self.synth_err(
                    lspan,
                    format!(
                        "ratchet driver: {}: synth subset (SV P0): float type                          `{}` in synth-reachable code; floats have no MVP                          datapath lowering (Bits<32>/Bits<64> plus a blackbox                          FP unit)",
                        self.root, local.ty
                    ),
                );
            }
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
                        self.check_call(body, &func, args, span);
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
            // A closure's own type appears among its locals (the
            // capture environment); that self-reference is not a
            // call and must not read as recursion. Genuine
            // recursion through a fn pointer is an indirect call
            // and rejects at the call site.
            if d == def {
                continue;
            }
            if d.is_local() {
                let desc = format!("{} (closure reachable from {})", self.tcx.def_path_str(d), root_desc);
                self.check_fn(d, &desc, false, synth);
            }
        }
        self.fn_stack.pop();
        self.cur_synth = saved_synth;
        self.cur_fn = saved_fn;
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
                        // probe!(..) update expansion projects
                        // through the stateful field itself
                        // (hidden update/layer/current methods);
                        // accessor reads there still reject in
                        // check_call, whole-place copies below.
                        let probe_state_exempt = first_field
                            && field_class.as_deref() == Some("probe_state")
                            && wiring == ["Probe"];
                        if !caller_exempt && !probe_state_exempt {
                            let key = format!(
                                "ifc|{}|{}",
                                self.root,
                                wiring.join("/")
                            );
                            if self.local_err_seen.insert(key) {
                                if wiring.contains(&"Probe") {
                                    self.err(
                                        span,
                                        format!(
                                            "ratchet driver: {}: Probe<T> read in checked \
                                             code (probe layers, spec §1): place projects \
                                             through field `{}` of probe type in checked \
                                             code; probes are observation only and never \
                                             feed design logic — read the sampled value \
                                             from testbench code via Sim::probe::<T>(...) \
                                             ProbeHandle::sample()",
                                            self.root, field_name
                                        ),
                                    );
                                    return;
                                }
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
            .filter(|k| matches!(*k, "CompHandle" | "MethodRef" | "component" | "Probe"))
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
        // The probe!(..) receiver place itself: exactly one
        // field projection, through a stateful-probe field.
        // Reads from it still reject at the accessor call
        // (get/sample/cell), and a value laundered into a
        // local/return/signature rejects at that place.
        if wiring == ["Probe"] {
            let mut base_ty = body.local_decls[place.local].ty;
            let mut field_count = 0usize;
            let mut state_field = false;
            for proj in place.projection.iter() {
                match proj {
                    ProjectionElem::Deref => {
                        base_ty = match base_ty.kind() {
                            ty::Ref(_, inner, _) | ty::RawPtr(inner, _) => inner,
                            _ => base_ty,
                        };
                    }
                    ProjectionElem::Field(field_idx, field_ty) => {
                        field_count += 1;
                        if field_count == 1 {
                            if let ty::Adt(adt, _) = base_ty.kind() {
                                if !adt.is_enum() {
                                    if let Some(f) =
                                        adt.non_enum_variant().fields.get(field_idx)
                                    {
                                        state_field = f
                                            .did
                                            .as_local()
                                            .and_then(|local| {
                                                marker(self.tcx, local)
                                            })
                                            .is_some_and(|(kind, class)| {
                                                kind == "field"
                                                    && class == "probe_state"
                                            });
                                    }
                                }
                            }
                        }
                        base_ty = field_ty;
                    }
                    ProjectionElem::Index(_)
                    | ProjectionElem::ConstantIndex { .. }
                    | ProjectionElem::Subslice { .. } => {
                        base_ty = match base_ty.kind() {
                            ty::Array(elem, _) | ty::Slice(elem) => elem,
                            _ => base_ty,
                        };
                    }
                    _ => {}
                }
            }
            if state_field && field_count == 1 {
                return;
            }
        }
        let key = format!("ifc|{}|{}", self.root, wiring.join("/"));
        if self.local_err_seen.insert(key) {
            if wiring.contains(&"Probe") {
                self.err(
                    span,
                    format!(
                        "ratchet driver: {}: Probe<T> read in checked code \
                         (probe layers, spec §1): place of probe type `{}` in \
                         checked code; probes are observation only and never \
                         feed design logic — read the sampled value from \
                         testbench code via ProbeHandle::sample()",
                        self.root, place_ty
                    ),
                );
                return;
            }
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

    /// Constant shift amount provably below the shifted type's
    /// width, if the RHS operand is such a constant.
    fn const_shift_amount(
        &self,
        pair: &(Operand<'tcx>, Operand<'tcx>),
        lhs_ty: Ty<'tcx>,
    ) -> Option<u128> {
        let width = int_width(self.tcx, lhs_ty)
            .unwrap_or_else(|| self.tcx.data_layout.pointer_size().bits() as u32);
        let Operand::Constant(c) = &pair.1 else {
            return None;
        };
        let amount = c.const_.try_eval_bits(self.tcx, ty::TypingEnv::fully_monomorphized())?;
        (amount < width as u128).then_some(amount)
    }

    /// Exact summary-descriptor signature:
    /// `fn(&mut ratchet::summary::Summary, &str, ratchet::summary::Elem)`.
    fn is_descriptor_sig(&self, def: DefId) -> bool {
        if !matches!(self.tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn) {
            return false;
        }
        let sig = self.tcx.fn_sig(def).skip_binder();
        let inputs = sig.inputs().skip_binder();
        if inputs.len() != 3 || !sig.output().skip_binder().is_unit() {
            return false;
        }
        let summary_ok = match inputs[0].kind() {
            ty::Ref(_, inner, rustc_middle::mir::Mutability::Mut) => match inner.kind() {
                ty::Adt(adt, _) => {
                    matches!(self.tcx.def_path_str(adt.did()).as_str(), "ratchet::summary::Summary" | "ratchet::Summary")
                }
                _ => false,
            },
            _ => false,
        };
        let field_ok = match inputs[1].kind() {
            ty::Ref(_, inner, _) => matches!(inner.kind(), ty::Str),
            _ => false,
        };
        let elem_ok = match inputs[2].kind() {
            ty::Adt(adt, _) => {
                matches!(self.tcx.def_path_str(adt.did()).as_str(), "ratchet::summary::Elem" | "ratchet::Elem")
            }
            _ => false,
        };
        summary_ok && field_ok && elem_ok
    }

    /// Foreign `#[cl_pure]` recognition (see module doc): the
    /// macro-emitted sibling descriptor `__cl_summary_<name>`
    /// with the exact descriptor signature, in the same module
    /// (free helper) or impl (associated helper). A descriptor
    /// itself is summary machinery and is recognized directly.
    fn is_foreign_pure(&self, def: DefId) -> bool {
        let name = self.tcx.item_name(def).to_string();
        if name.starts_with("__cl_summary_") {
            return self.is_descriptor_sig(def);
        }
        let desc_name = format!("__cl_summary_{name}");
        let parent = self.tcx.parent(def);
        match self.tcx.def_kind(parent) {
            DefKind::Mod => self.tcx.module_children(parent).iter().any(|child| {
                child.ident.to_string() == desc_name
                    && child
                        .res
                        .opt_def_id()
                        .is_some_and(|d| self.is_descriptor_sig(d))
            }),
            DefKind::Impl { .. } => self
                .tcx
                .associated_items(parent)
                .in_definition_order()
                .any(|item| {
                    item.name().to_string() == desc_name
                        && self.is_descriptor_sig(item.def_id)
                }),
            _ => false,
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
                if !matches!(lhs_ty.kind(), ty::Int(_) | ty::Uint(_)) {
                    false
                } else if matches!(op, BinOp::Shl | BinOp::Shr)
                    && self.const_shift_amount(pair, lhs_ty).is_some()
                {
                    // A constant shift amount below the operand
                    // width cannot overflow in any profile, so
                    // rustc elides the overflow check and emits
                    // the unchecked op even with the pin present
                    // (`x << 8`); that is not a missing pin.
                    false
                } else {
                    true
                }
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
        // SV P0 div/mod census (D4): sites in synth-reachable code,
        // with operand width and divisor constness from MIR.
        if self.cur_synth {
            if let Rvalue::BinaryOp(op, pair) = rvalue {
                let kind = match op {
                    BinOp::Div => Some("div"),
                    BinOp::Rem => Some("mod"),
                    _ => None,
                };
                if let Some(kind) = kind {
                    let lhs_ty = pair.0.ty(&body.local_decls, self.tcx);
                    let width = int_width(self.tcx, lhs_ty)
                        .map(|w| w.to_string())
                        .unwrap_or_else(|| "?".into());
                    let divisor = if matches!(pair.1, Operand::Constant(_)) {
                        "const-divisor"
                    } else {
                        "variable-divisor"
                    };
                    self.sv_cost_lines.push(format!(
                        "ratchet-sv: cost {}: {kind} width={width} {divisor}",
                        self.root
                    ));
                }
            }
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

    /// Static reachable from a constant allocation, directly or
    /// through provenance pointers inside it (a const holding
    /// `&STATIC`, a const table of references to a static, ...).
    /// Plain constant data (literals, const tables, string data)
    /// has only memory allocations in its provenance and passes.
    fn alloc_static(
        &self,
        alloc_id: rustc_middle::mir::interpret::AllocId,
        visited: &mut FxHashSet<rustc_middle::mir::interpret::AllocId>,
    ) -> Option<DefId> {
        use rustc_middle::mir::interpret::GlobalAlloc;
        match self.tcx.global_alloc(alloc_id) {
            GlobalAlloc::Static(def) => Some(def),
            GlobalAlloc::Memory(alloc) => {
                if !visited.insert(alloc_id) {
                    return None;
                }
                for (_, prov) in alloc.0.provenance().ptrs().iter() {
                    if let Some(def) = self.alloc_static(prov.alloc_id(), visited) {
                        return Some(def);
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn const_value_static(&self, val: rustc_middle::mir::ConstValue) -> Option<DefId> {
        let alloc_id = match val {
            rustc_middle::mir::ConstValue::Indirect { alloc_id, .. } => Some(alloc_id),
            rustc_middle::mir::ConstValue::Scalar(
                rustc_middle::mir::interpret::Scalar::Ptr(ptr, _),
            ) => Some(ptr.provenance.alloc_id()),
            _ => None,
        }?;
        self.alloc_static(alloc_id, &mut FxHashSet::default())
    }

    /// Const/associated-const initializer purity (§2): a const path
    /// (`crate::foo::BAR`, `Self::MAX`, `Foo::<N>::MASK`) is a pure
    /// value read only if its initializer does not reference a
    /// static/thread-local. Concrete consts are evaluated and
    /// their allocation provenance scanned; generic-dependent
    /// consts (evaluation impossible in generic form) have their
    /// initializer MIR walked at the declaration, recursing into
    /// nested consts and const-fn calls. Const evaluation itself
    /// cannot read mutable state, so a static reference in the
    /// initializer is the only laundering channel.
    fn check_const_initializer(
        &mut self,
        uneval: rustc_middle::mir::UnevaluatedConst<'tcx>,
        span: Span,
        visited: &mut FxHashSet<(DefId, String)>,
    ) {
        let def = uneval.def;
        if uneval.promoted.is_none()
            && !matches!(
                self.tcx.def_kind(def),
                DefKind::Const | DefKind::AssocConst | DefKind::AnonConst
            )
        {
            return; // const generic parameter etc.: a plain value
        }
        if !visited.insert((def, format!("{:?}", uneval.args))) {
            return;
        }
        // Concrete form: evaluate and scan the value's provenance.
        // Generic/bound arguments cannot evaluate (and bound const
        // vars panic the evaluator); those take the MIR walk below.
        use rustc_middle::ty::TypeVisitableExt as _;
        if !uneval.args.has_non_region_param()
            && !uneval.args.has_non_region_bound_vars()
            && !uneval.args.has_non_region_infer()
        {
            if let Ok(val) = self.tcx.const_eval_resolve(
                ty::TypingEnv::fully_monomorphized(),
                uneval,
                span,
            ) {
                if let Some(static_def) = self.const_value_static(val) {
                    self.err(
                        span,
                        format!(
                            "ratchet driver: {}: impure const initializer: const `{}` \
                             initializer references static `{}`; a const path in \
                             checked code must be a pure compile-time value, not a \
                             laundered global (spec §2)",
                            self.root,
                            self.tcx.def_path_str(def),
                            self.tcx.def_path_str(static_def)
                        ),
                    );
                }
                return;
            }
        }
        // Promoted constant: walk its promoted body.
        if let Some(index) = uneval.promoted {
            if def.is_local() {
                let body = &self.tcx.promoted_mir(def)[index];
                self.check_initializer_body(def, body, span, visited);
            }
            return;
        }
        // Generic-dependent form: walk the initializer MIR.
        // Foreign generic consts have no walkable initializer
        // here; concrete instantiations are evaluated and
        // scanned above (recorded ceiling, spec §2). A trait
        // associated-const declaration without a default has no
        // initializer body — the impl const it resolves to is
        // the def at concrete use sites, and generic trait-const
        // use is a recorded ceiling, spec §2).
        if matches!(self.tcx.def_kind(self.tcx.parent(def)), DefKind::Trait)
            && !self.tcx.defaultness(def).has_value()
        {
            return;
        }
        if !def.is_local() {
            return;
        }
        let body = self.tcx.mir_for_ctfe(def);
        self.check_initializer_body(def, body, span, visited);
    }

    fn check_initializer_body(
        &mut self,
        owner: DefId,
        body: &Body<'tcx>,
        span: Span,
        visited: &mut FxHashSet<(DefId, String)>,
    ) {
        for block in body.basic_blocks.iter() {
            for stmt in &block.statements {
                if let StatementKind::Assign(boxed) = &stmt.kind {
                    self.check_initializer_rvalue(owner, &boxed.1, span, visited);
                }
            }
            match &block.terminator.kind {
                TerminatorKind::Call { func, args, .. } => {
                    self.check_initializer_operand(owner, func, span, visited);
                    for arg in args {
                        self.check_initializer_operand(owner, &arg.node, span, visited);
                    }
                    // Const-fn call in the initializer: walk its
                    // body too (it can return a static reference).
                    if let Operand::Constant(c) = func {
                        if let ty::FnDef(callee, _) = c.const_.ty().kind() {
                            if callee.is_local() && visited.insert((callee, String::new())) {
                                let body = self.tcx.mir_for_ctfe(callee);
                                self.check_initializer_body(owner, body, span, visited);
                            }
                        }
                    }
                }
                TerminatorKind::SwitchInt { discr, .. } => {
                    self.check_initializer_operand(owner, discr, span, visited);
                }
                _ => {}
            }
        }
    }

    fn check_initializer_rvalue(
        &mut self,
        owner: DefId,
        rvalue: &Rvalue<'tcx>,
        span: Span,
        visited: &mut FxHashSet<(DefId, String)>,
    ) {
        if let Rvalue::ThreadLocalRef(def) = rvalue {
            self.err(
                span,
                format!(
                    "ratchet driver: {}: impure const initializer: const `{}` \
                     initializer references thread-local `{}`; a const path in \
                     checked code must be a pure compile-time value (spec §2)",
                    self.root,
                    self.tcx.def_path_str(owner),
                    self.tcx.def_path_str(*def)
                ),
            );
            return;
        }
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
        for op in operands {
            self.check_initializer_operand(owner, op, span, visited);
        }
    }

    fn check_initializer_operand(
        &mut self,
        owner: DefId,
        op: &Operand<'tcx>,
        span: Span,
        visited: &mut FxHashSet<(DefId, String)>,
    ) {
        let Operand::Constant(c) = op else { return };
        match c.const_ {
            rustc_middle::mir::Const::Val(val, _) => {
                if let Some(static_def) = self.const_value_static(val) {
                    self.err(
                        span,
                        format!(
                            "ratchet driver: {}: impure const initializer: const `{}` \
                             initializer references static `{}`; a const path in \
                             checked code must be a pure compile-time value, not a \
                             laundered global (spec §2)",
                            self.root,
                            self.tcx.def_path_str(owner),
                            self.tcx.def_path_str(static_def)
                        ),
                    );
                }
            }
            rustc_middle::mir::Const::Unevaluated(uneval, _) => {
                self.check_const_initializer(uneval, span, visited);
            }
            _ => {}
        }
    }

    fn check_operand(&mut self, op: &Operand<'tcx>, span: Span, code_defs: &mut Vec<DefId>) {
        if let Operand::Constant(c) = op {
            // `Default::default` passed as a function value
            // (`unwrap_or_else(Default::default)`,
            // `repeat_with(Default::default)`) constructs the
            // same value as the direct call: verify the type.
            if let ty::FnDef(def, args) = c.const_.ty().kind() {
                if let Some(self_ty) =
                    self.default_self_ty(def, args.skip_binder())
                {
                    self.verify_default_ty(self_ty, span, 0);
                }
            }
            collect_code_defs(c.const_.ty(), code_defs);
            match c.const_ {
                rustc_middle::mir::Const::Val(val, _) => {
                    // Direct static reference, or a constant value
                    // whose allocation provenance reaches a static
                    // (const initializer laundering `&STATIC`).
                    if let Some(def) = self.const_value_static(val) {
                        self.err(
                            span,
                            format!(
                                "ratchet driver: {}: static `{}` accessed in checked code \
                                 (directly, or through a const initializer referencing \
                                 it); actions and pure helpers have no hidden state \
                                 (spec §2)",
                                self.root,
                                self.tcx.def_path_str(def)
                            ),
                        );
                    }
                }
                rustc_middle::mir::Const::Unevaluated(uneval, _) => {
                    let mut visited = std::mem::take(&mut self.visited_consts);
                    self.check_const_initializer(uneval, span, &mut visited);
                    self.visited_consts = visited;
                }
                _ => {}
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
                        let synth = self.cur_synth;
                        self.check_fn(dtor.did, &desc, false, synth);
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

    /// Is a `Const::__cl_mint` argument an elaboration constant:
    /// a MIR constant operand (literal / const generic /
    /// `const_lit!(...)` inline const block), or a direct read
    /// whose first field projection is a plain (config) component
    /// field (the generated `cfg_<field>()` accessor body, possibly
    /// indexing/nesting into the frozen config value after it)?
    fn mint_arg_is_const(&self, body: &Body<'tcx>, op: &Operand<'tcx>) -> bool {
        self.mint_arg_is_const_depth(body, op, 0)
    }

    fn mint_arg_is_const_depth(
        &self,
        body: &Body<'tcx>,
        op: &Operand<'tcx>,
        depth: usize,
    ) -> bool {
        if depth > 8 {
            return false;
        }
        let place = match op {
            Operand::Constant(_) => return true,
            Operand::Copy(place) | Operand::Move(place) => place,
            _ => return false,
        };
        // A bare temporary local (the accessor body copies the
        // config field into a temp before the mint call): trace
        // its assignments in this body; every assignment must
        // itself be a constant / plain-field read, and there must
        // be at least one (an argument local has none and
        // rejects, as a runtime parameter should).
        if place.projection.is_empty() {
            let mut seen = false;
            for block in body.basic_blocks.iter() {
                for stmt in &block.statements {
                    if let StatementKind::Assign(boxed) = &stmt.kind {
                        let (lhs, rvalue) = &**boxed;
                        if lhs.local == place.local && lhs.projection.is_empty() {
                            seen = true;
                            let ok = match rvalue {
                                Rvalue::Use(inner, _) => {
                                    self.mint_arg_is_const_depth(body, inner, depth + 1)
                                }
                                _ => false,
                            };
                            if !ok {
                                return false;
                            }
                        }
                    }
                }
            }
            return seen;
        }
        let mut base_ty = body.local_decls[place.local].ty;
        for proj in place.projection.iter() {
            match proj {
                ProjectionElem::Deref => {
                    base_ty = match base_ty.kind() {
                        ty::Ref(_, inner, _) | ty::RawPtr(inner, _) => inner,
                        _ => base_ty,
                    };
                }
                ProjectionElem::Field(field_idx, field_ty) => {
                    // First field projection decides: it must be a
                    // marked plain (config) component field.
                    let class = match base_ty.kind() {
                        ty::Adt(adt, _) if !adt.is_enum() => adt
                            .non_enum_variant()
                            .fields
                            .get(field_idx)
                            .and_then(|f| f.did.as_local())
                            .and_then(|local| match marker(self.tcx, local) {
                                Some((kind, class)) if kind == "field" => Some(class),
                                _ => None,
                            }),
                        _ => None,
                    };
                    let _ = field_ty;
                    return class.as_deref() == Some("plain");
                }
                _ => return false,
            }
        }
        false
    }

    /// The `core::default::Default::default` trait method def,
    /// found through the core crate's `default` module (`Default`
    /// is not a lang item at the pinned nightly). Cached; `None`
    /// if core is not in the crate graph, in which case no
    /// `Default` call can have resolved either.
    fn default_fn_def(&mut self) -> Option<DefId> {
        if let Some(cached) = self.default_fn {
            return cached;
        }
        let mut found = None;
        for krate in self.tcx.crates(()) {
            if !matches!(
                self.tcx.crate_name(*krate).to_string().as_str(),
                "core" | "std"
            ) {
                continue;
            }
            let root = DefId {
                krate: *krate,
                index: rustc_hir::def_id::CRATE_DEF_INDEX,
            };
            for child in self.tcx.module_children(root) {
                if child.ident.to_string() != "default" {
                    continue;
                }
                let Some(module) = child.res.opt_def_id() else {
                    continue;
                };
                for item in self.tcx.module_children(module) {
                    if item.ident.to_string() != "Default" {
                        continue;
                    }
                    let Some(trait_def) = item.res.opt_def_id() else {
                        continue;
                    };
                    if !self.is_default_trait(trait_def) {
                        continue;
                    }
                    for assoc in self
                        .tcx
                        .associated_items(trait_def)
                        .in_definition_order()
                    {
                        if assoc.name().to_string() == "default" {
                            found = Some(assoc.def_id);
                        }
                    }
                }
            }
            if found.is_some() {
                break;
            }
        }
        self.default_fn = Some(found);
        found
    }

    /// Is `def` the `Default` trait? (`def_path_str` spells it
    /// `std::default::Default` when std is in the graph, the
    /// re-export path winning over the defining `core` path.)
    fn is_default_trait(&self, def: DefId) -> bool {
        matches!(self.tcx.def_kind(def), DefKind::Trait)
            && matches!(
                self.tcx.def_path_str(def).as_str(),
                "core::default::Default" | "std::default::Default"
            )
    }

    /// Is `def` the `Default::default` trait method itself (as
    /// opposed to an impl method or an inherent `default`)?
    fn is_default_trait_method(&self, def: DefId) -> bool {
        matches!(self.tcx.def_kind(def), DefKind::AssocFn)
            && self.tcx.item_name(def).to_string() == "default"
            && self.is_default_trait(self.tcx.parent(def))
    }

    /// Self type of a `Default::default` call/function value, in
    /// either MIR form: the trait method (`<T as
    /// Default>::default()`, `Default::default()`, generic
    /// `T::default()` — generic argument 0 is `Self`), or the
    /// impl method directly (`Type::default()` resolves the
    /// `FnDef` to the impl item, whose generic arguments are the
    /// impl's — `Self` is the impl's self type instantiated
    /// with them). `None` if `def` is neither form.
    fn default_self_ty(
        &self,
        def: DefId,
        args: ty::GenericArgs<'tcx>,
    ) -> Option<Ty<'tcx>> {
        if self.is_default_trait_method(def) {
            return args.iter().next().and_then(|a| a.as_type());
        }
        if !matches!(self.tcx.def_kind(def), DefKind::AssocFn)
            || self.tcx.item_name(def).to_string() != "default"
        {
            return None;
        }
        let parent = self.tcx.parent(def);
        if matches!(self.tcx.def_kind(parent), DefKind::Impl { .. })
            && self
                .tcx
                .impl_opt_trait_id(parent)
                .is_some_and(|t| self.is_default_trait(t))
        {
            return Some(
                self.tcx
                    .type_of(parent)
                    .instantiate(self.tcx, args)
                    .skip_norm_wip(),
            );
        }
        None
    }

    /// Is the fn currently being checked a derived `Default`
    /// impl method? Its generic field defaults (`T::default()`
    /// for a type parameter) cannot be verified in generic form;
    /// the concrete instantiation is verified at the call site
    /// that reaches this impl (substituted field types), so the
    /// generic form is exempt here and only here.
    fn cur_is_derived_default(&self) -> bool {
        let Some(def) = self.cur_fn else {
            return false;
        };
        let parent = self.tcx.parent(def);
        matches!(self.tcx.def_kind(parent), DefKind::Impl { .. })
            && self.tcx.is_automatically_derived(parent)
            && self
                .tcx
                .impl_opt_trait_id(parent)
                .is_some_and(|t| self.is_default_trait(t))
    }

    fn err_default(&mut self, span: Span, ty: Ty<'tcx>, why: &str) {
        // One named error per (type, reason): the field-type walk
        // and the derived-body recursion can both reach the same
        // hand-written impl from one call site.
        let key = format!("default|{ty}|{why}");
        if !self.local_err_seen.insert(key) {
            return;
        }
        self.err(
            span,
            format!(
                "ratchet driver: {}: hand-written Default impl for `{}` in \
                 checked code ({why}); `Type::default()` is plain-data \
                 construction only when the resolved Default impl is \
                 derived (#[derive(Default)]) or a core/ratchet \
                 plain-data impl (numeric/bool/Option/array/tuple/\
                 PendingBatch/ProbeVal/Bits), because SV/formal/\
                 frontend lower the derived default value only — \
                 spell a pure:: helper constructing the value \
                 explicitly (pure::zero()) or derive Default (spec §2)",
                self.root, ty
            ),
        );
    }

    fn err_default_via(
        &mut self,
        via: Option<&str>,
        span: Span,
        ty: Ty<'tcx>,
        why: &str,
    ) {
        match via {
            Some(via) => {
                self.err_default(span, ty, &format!("{why}; via {via}"))
            }
            None => self.err_default(span, ty, why),
        }
    }

    /// Verify that constructing `ty` by `Default::default()` is
    /// derived/plain-data construction: the resolved impl must
    /// be `#[automatically_derived]` (parent impl checked via
    /// `tcx.is_automatically_derived`, which reads the attribute
    /// from HIR locally and from crate metadata for foreign
    /// impls) or a whitelisted plain-data core/ratchet impl.
    /// Derived struct field types are verified elementwise with
    /// the call site's substitution, and a local derived body is
    /// recursed like any local callee (field defaults).
    fn verify_default_ty(&mut self, ty: Ty<'tcx>, span: Span, depth: usize) {
        self.verify_default_ty_via(ty, span, depth, None)
    }

    fn verify_default_ty_via(
        &mut self,
        ty: Ty<'tcx>,
        span: Span,
        depth: usize,
        via: Option<&str>,
    ) {
        if depth > 32 {
            return;
        }
        // Resolve a projection/opaque alias to the type whose
        // impl actually runs, where possible.
        let ty = match ty.kind() {
            ty::Alias(..) => self
                .cur_local
                .and_then(|owner| {
                    self.tcx
                        .try_normalize_erasing_regions(
                            ty::TypingEnv::codegen(self.tcx, owner),
                            ty::Unnormalized::new_wip(ty),
                        )
                        .ok()
                })
                .unwrap_or(ty),
            _ => ty,
        };
        match ty.kind() {
            ty::Bool
            | ty::Char
            | ty::Int(_)
            | ty::Uint(_)
            | ty::Float(_) => {}
            ty::Tuple(elems) => {
                for elem in elems.iter() {
                    self.verify_default_ty_via(elem, span, depth + 1, via);
                }
            }
            ty::Array(elem, _) => {
                self.verify_default_ty_via(elem, span, depth + 1, via)
            }
            // `&str` / `&[T]` default to the empty slice; the
            // element type is never constructed.
            ty::Ref(_, inner, _)
                if matches!(inner.kind(), ty::Str | ty::Slice(_)) => {}
            ty::Param(_) => {
                if !self.cur_is_derived_default() {
                    self.err_default_via(
                        via,
                        span,
                        ty,
                        "generic parameter: the concrete Default impl \
                         cannot be verified in generic form",
                    );
                }
            }
            ty::Adt(adt, args) => {
                let def = adt.did();
                let krate = self.crate_name(def);
                let name = self.tcx.item_name(def).to_string();
                // Plain-data impls hand-written in core/ratchet by
                // design. `Option` defaults to `None` (the payload
                // type is never constructed); `ProbeVal<T>`
                // constructs `T::default()`, so `T` is verified;
                // the slot/batch/next defaults are the empty
                // occupancy state and construct no payload.
                match (krate.as_str(), name.as_str()) {
                    ("core" | "std" | "alloc", "Option")
                    | ("core" | "std" | "alloc", "PhantomData")
                    | ("core" | "std" | "alloc", "PhantomPinned")
                    | ("ratchet", "Bits")
                    | ("ratchet", "Pending")
                    | ("ratchet", "PendingBatch")
                    | ("ratchet", "Next") => return,
                    ("ratchet", "ProbeVal") => {
                        if let Some(inner) =
                            args.iter().find_map(|a| a.as_type())
                        {
                            self.verify_default_ty_via(
                                inner,
                                span,
                                depth + 1,
                                via,
                            );
                        }
                        return;
                    }
                    _ => {}
                }
                let Some(default_fn) = self.default_fn_def() else {
                    self.err_default_via(
                        via,
                        span,
                        ty,
                        "the Default trait could not be located to \
                         verify the impl",
                    );
                    return;
                };
                let env_owner =
                    self.cur_local.map(|d| d.to_def_id()).unwrap_or(def);
                let resolved = ty::Instance::try_resolve(
                    self.tcx,
                    ty::TypingEnv::codegen(self.tcx, env_owner),
                    default_fn,
                    self.tcx.mk_args(&[ty.into()]),
                )
                .ok()
                .flatten()
                .map(|inst| inst.def_id());
                let Some(resolved) = resolved.filter(|r| *r != default_fn)
                else {
                    // No concrete impl: `ty` mentions a generic
                    // parameter of the enclosing fn (or an
                    // unresolvable projection). Inside a derived
                    // Default impl this is the generic field form,
                    // verified at the concrete call site; anywhere
                    // else it is unverifiable and rejects.
                    if !self.cur_is_derived_default() {
                        self.err_default_via(
                        via,
                            span,
                            ty,
                            "generic type: the concrete Default impl \
                             cannot be verified in generic form",
                        );
                    }
                    return;
                };
                let impl_def = self.tcx.parent(resolved);
                let is_default_impl = matches!(
                    self.tcx.def_kind(impl_def),
                    DefKind::Impl { .. }
                ) && self
                    .tcx
                    .impl_opt_trait_id(impl_def)
                    .is_some_and(|t| self.is_default_trait(t));
                if !is_default_impl {
                    self.err_default_via(
                        via,
                        span,
                        ty,
                        "the resolved default constructor is not a \
                         Default trait impl",
                    );
                    return;
                }
                if self.tcx.is_automatically_derived(impl_def) {
                    // Derived struct: every field default runs, so
                    // verify the substituted field types (this is
                    // what rejects a generic derived struct
                    // instantiated with a hand-written-Default
                    // field type, whose generic body alone cannot
                    // see it). A derived enum's default variant is
                    // a unit variant by construction: no field
                    // defaults run.
                    if adt.is_struct() {
                        for field in adt.all_fields() {
                            let fty = field
                                .ty(self.tcx, args)
                                .skip_norm_wip();
                            self.verify_default_ty_via(
                                fty,
                                span,
                                depth + 1,
                                Some(&format!(
                                    "field of derived `{ty}`"
                                )),
                            );
                        }
                    }
                    if resolved.is_local() {
                        let desc = format!(
                            "{} (derived Default reachable from {})",
                            self.tcx.def_path_str(resolved),
                            self.root
                        );
                        let synth = self.cur_synth;
                        self.check_fn(resolved, &desc, false, synth);
                    }
                    return;
                }
                let impl_path = self.tcx.def_path_str(impl_def);
                self.err_default_via(
                        via,
                    span,
                    ty,
                    &format!("impl `{impl_path}` is not derived"),
                );
            }
            _ => {
                if !self.cur_is_derived_default() {
                    self.err_default_via(
                        via,
                        span,
                        ty,
                        "the concrete Default impl cannot be verified \
                         for this type form",
                    );
                }
            }
        }
    }

    fn check_call(
        &mut self,
        body: &Body<'tcx>,
        func: &Operand<'tcx>,
        call_args: &[rustc_span::Spanned<Operand<'tcx>>],
        span: Span,
    ) {
        let func_ty = match func {
            Operand::Constant(c) => c.const_.ty(),
            // A copied/moved closure value (`let g = f; g(v)`, a
            // closure returned from a helper): the place type
            // names the exact local closure def, so recurse its
            // body like the direct-call form below. Fn-pointer,
            // `dyn Fn`, and fn-item places stay indirect.
            Operand::Copy(place) | Operand::Move(place) => {
                let place_ty = place.ty(body, self.tcx).ty;
                if let ty::Closure(def, _) = place_ty.kind() {
                    if def.is_local() {
                        let desc = format!(
                            "{} (closure called from {})",
                            self.tcx.def_path_str(def),
                            self.root
                        );
                        let synth = self.cur_synth;
                        self.check_fn(def, &desc, false, synth);
                    } else {
                        self.err(
                            span,
                            format!(
                                "ratchet driver: {}: call to a closure \
                                 defined in a foreign crate in checked \
                                 code; its body is not checked here \
                                 (spec §2) — spell a pure:: helper",
                                self.root
                            ),
                        );
                    }
                    return;
                }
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
        // Local closure call: MIR spells `f(v)` for a local
        // closure `f` as a direct call to the closure def (the
        // `Fn::call` sugar resolved by the type system), so the
        // resolved target is the closure itself. Recurse its
        // body like any local callee — captures and referenced
        // statics inside it are checked there. (A closure def
        // has no item name; this must precede every
        // `item_name(resolved)` below.)
        if matches!(self.tcx.def_kind(resolved), DefKind::Closure) {
            if resolved.is_local() {
                let desc = format!(
                    "{} (closure called from {})",
                    def_path, self.root
                );
                let synth = self.cur_synth;
                self.check_fn(resolved, &desc, false, synth);
            } else {
                self.err(
                    span,
                    format!(
                        "ratchet driver: {}: call to a closure defined \
                         in a foreign crate in checked code; its body \
                         is not checked here (spec §2) — spell a \
                         pure:: helper",
                        self.root
                    ),
                );
            }
            return;
        }
        // `Type::default()` / `Default::default()` /
        // `<T as Default>::default()`: verify the resolved impl
        // is derived or plain-data (see verify_default_ty).
        if let Some(self_ty) = self.default_self_ty(def, args) {
            self.verify_default_ty(self_ty, span, 0);
            return;
        }
        // Inherent `Type::default()` associated fn: the same
        // constructor-like spelling with a hand-written body
        // behind it. Marked `#[cl_pure]` helpers named `default`
        // and core/ratchet plain-data constructors are exempt;
        // anything else rejects like a hand-written impl.
        {
            let parent = self.tcx.parent(resolved);
            if self.tcx.item_name(resolved).to_string() == "default"
                && matches!(
                    self.tcx.def_kind(parent),
                    DefKind::Impl { .. }
                )
                && self.tcx.impl_opt_trait_id(parent).is_none()
                && !matches!(krate.as_str(), "core" | "alloc" | "std" | "ratchet")
            {
                let marked_pure = resolved
                    .as_local()
                    .and_then(|local| marker(self.tcx, local))
                    .map(|(kind, _)| {
                        kind == "pure" || kind == "descriptor"
                    })
                    .unwrap_or(false)
                    || (!resolved.is_local()
                        && self.is_foreign_pure(resolved));
                if !marked_pure {
                    let self_ty = self
                        .tcx
                        .type_of(parent)
                        .instantiate(self.tcx, args)
                        .skip_norm_wip();
                    self.err_default(
                        span,
                        self_ty,
                        "inherent `default()` associated function, \
                         not a derived Default impl",
                    );
                    return;
                }
            }
        }
        // Indirect default construction inside core:
        // `Option`/`Result::unwrap_or_default`,
        // `Option::get_or_insert_default`, and `core::mem::take`
        // construct `T::default()` in unchecked core code, so
        // verify `T` here.
        if krate == "core" {
            let callee = self.tcx.item_name(resolved).to_string();
            if matches!(
                callee.as_str(),
                "unwrap_or_default" | "get_or_insert_default"
            ) {
                {
                    // Inherent impl method: generic arguments are
                    // the impl's (`Option<T>` args are `[T]`), so
                    // `Self` is the impl self type instantiated.
                    let self_ty = self
                        .tcx
                        .type_of(self.tcx.parent(resolved))
                        .instantiate(self.tcx, args)
                        .skip_norm_wip();
                    if let ty::Adt(adt, sargs) = self_ty.kind() {
                        let self_name =
                            self.tcx.item_name(adt.did()).to_string();
                        if matches!(self_name.as_str(), "Option" | "Result")
                        {
                            if let Some(inner) =
                                sargs.iter().find_map(|a| a.as_type())
                            {
                                self.verify_default_ty(inner, span, 0);
                            }
                            return;
                        }
                    }
                }
            }
            if callee == "take"
                && matches!(
                    def_path.as_str(),
                    "core::mem::take" | "std::mem::take"
                )
            {
                if let Some(inner) =
                    args.iter().next().and_then(|a| a.as_type())
                {
                    self.verify_default_ty(inner, span, 0);
                }
                return;
            }
        }
        // SV P0 div/mod census (D4), call form: wrapping_/checked_/
        // saturating_ div/rem and primitive trait Div/Rem.
        if self.cur_synth {
            let callee = self.tcx.item_name(resolved).to_string();
            let kind = if matches!(
                callee.as_str(),
                "wrapping_div" | "checked_div" | "saturating_div" | "div_euclid"
                    | "wrapping_div_euclid" | "div" | "div_assign"
            ) {
                Some("div")
            } else if matches!(
                callee.as_str(),
                "wrapping_rem" | "checked_rem" | "saturating_rem" | "rem_euclid"
                    | "wrapping_rem_euclid" | "rem" | "rem_assign"
            ) {
                Some("mod")
            } else {
                None
            };
            // Trait div/rem only counts for primitive ints (an ADT
            // Div impl is local code, censused at its own ops).
            let primitive_trait = !matches!(callee.as_str(), "div" | "rem" | "div_assign" | "rem_assign")
                || is_primitive_div_rem_call(&def_path);
            if let Some(kind) = kind.filter(|_| primitive_trait) {
                let width = call_args
                    .first()
                    .map(|a| a.node.ty(&body.local_decls, self.tcx))
                    .and_then(|t| int_width(self.tcx, t))
                    .map(|w| w.to_string())
                    .unwrap_or_else(|| "?".into());
                let divisor = match call_args.get(1) {
                    Some(a) if matches!(a.node, Operand::Constant(_)) => {
                        "const-divisor"
                    }
                    Some(_) => "variable-divisor",
                    None => "divisor-constness-unknown",
                };
                self.sv_cost_lines.push(format!(
                    "ratchet-sv: cost {}: {kind} width={width} {divisor} via {callee}",
                    self.root
                ));
            }
        }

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
                .unwrap_or(false)
                || (!resolved.is_local() && self.is_foreign_pure(resolved));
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
            let synth = self.cur_synth;
            self.check_fn(resolved, &desc, false, synth);
            return;
        }

        if krate == "ratchet" {
            // Const<T> minting (spec §1): the runtime whitelist
            // does not cover the mint primitive. Its argument
            // must be a compile-time constant (const_lit!(...))
            // or a direct plain (config) field read (the
            // generated cfg_<field>() accessor); anything else is
            // a runtime value being forged into an elaboration
            // constant through code the macro layer cannot see
            // (trait/Clone/Drop impls recursed into here).
            if def_path.contains("::Const") && def_path.ends_with("::__cl_mint") {
                let ok = call_args
                    .first()
                    .map(|a| self.mint_arg_is_const(body, &a.node))
                    .unwrap_or(false);
                if !ok {
                    self.err(
                        span,
                        format!(
                            "ratchet driver: {}: Const<T> mint from a runtime \
                             value in checked code; Const<T> is minted only \
                             from a plain (config) field (self.cfg_<field>()), \
                             a literal/const generic (const_lit!(...)), or \
                             operations on other Const values (spec §1) — \
                             there is no public constructor from a plain value",
                            self.root
                        ),
                    );
                }
            }
            // Probe layers (spec §1): the runtime whitelist does
            // not cover probe accessors. A Probe/ProbeHandle value
            // obtained without a field projection (helper return,
            // trait impl) still cannot be sampled in checked code.
            if (def_path.contains("::ProbeVal")
                && def_path.ends_with("::probe_value"))
                || ((def_path.contains("::Probe") || def_path.contains("::ProbeHandle"))
                && (def_path.ends_with("::sample")
                    || def_path.ends_with("::get")
                    || def_path.ends_with("::__cl_layer_cell")
                    || def_path.ends_with("::__cl_reset_to")
                    || def_path.ends_with("::force")
                    || def_path.ends_with("::release")
                    || def_path.ends_with("::forced")
                    || def_path.ends_with("::__cl_store")
                    || def_path.ends_with("::__cl_store_opt")
                    || def_path.ends_with("::__cl_cell")
                    || def_path.ends_with("::__cl_forced_cell")
                    || def_path.ends_with("::__cl_new")))
            {
                self.err(
                    span,
                    format!(
                        "ratchet driver: {}: Probe<T> read in checked code \
                         (probe layers, spec §1): probe accessor call in \
                         checked code; probes never feed design logic and \
                         force/release are testbench actions between ticks \
                         (probe force/release Q7) — sample/force from \
                         testbench code via ProbeHandle",
                        self.root
                    ),
                );
            }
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

        if self.is_foreign_pure(resolved) {
            return; // #[cl_pure] helper from a dependency crate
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

fn is_primitive_div_rem_call(def_path: &str) -> bool {
    const INTS: &[&str] = &[
        "i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32",
        "u64", "u128", "usize",
    ];
    let Some(rest) = def_path.strip_prefix('<') else {
        return false;
    };
    let Some((self_ty, _)) = rest.split_once(" as ") else {
        return false;
    };
    INTS.contains(&self_ty)
        && def_path.contains("::ops::")
        && [">::div", ">::rem", ">::div_assign", ">::rem_assign"]
            .iter()
            .any(|op| def_path.ends_with(op))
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
        visited_consts: FxHashSet::default(),
        visited_tys: FxHashSet::default(),
        visited_local_tys: FxHashSet::default(),
        local_err_seen: FxHashSet::default(),
        cur_local: None,
        root: String::new(),
        suppress_embedded: false,
        component_adts: FxHashSet::default(),
        cur_field_class: None,
        cur_fn: None,
        default_fn: None,
        fn_stack: Vec::new(),
        cur_synth: false,
        synth_comps: FxHashSet::default(),
        blackbox_comps: FxHashSet::default(),
        sv_layout_lines: Vec::new(),
        sv_cost_lines: Vec::new(),
        sv_err_seen: FxHashSet::default(),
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
    // (field def, field class, synth class of owning component)
    let mut fields: Vec<(LocalDefId, String, String)> = Vec::new();
    // (fn def, description, action kind or "pure")
    let mut roots: Vec<(LocalDefId, String, String)> = Vec::new();
    for def in tcx.hir_crate_items(()).definitions() {
        let ms = markers(tcx, def);
        if ms.iter().any(|(kind, _)| kind == "component") {
            let synth = if ms.iter().any(|(kind, _)| kind == "synth") {
                checker.synth_comps.insert(def.to_def_id());
                "synth"
            } else if ms.iter().any(|(kind, _)| kind == "blackbox") {
                checker.blackbox_comps.insert(def.to_def_id());
                "blackbox"
            } else {
                ""
            };
            // Field defs are not crate items; walk the ADT.
            let adt = tcx.adt_def(def);
            for field in adt.all_fields() {
                if let Some(fdef) = field.did.as_local() {
                    if let Some((fkind, class)) = marker(tcx, fdef) {
                        if fkind == "field" {
                            fields.push((fdef, class, synth.to_string()));
                        }
                    }
                }
            }
        }
        for (kind, arg) in &ms {
            match kind.as_str() {
                "action" => roots.push((
                    def,
                    format!("{} (#[{}] action)", tcx.def_path_str(def), arg),
                    arg.clone(),
                )),
                "pure" => roots.push((
                    def,
                    format!("{} (#[cl_pure] helper)", tcx.def_path_str(def)),
                    "pure".to_string(),
                )),
                _ => {}
            }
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
    for (def, class, synth) in &fields {
        checker.check_field(*def, class, synth);
    }
    for (def, desc, kind) in &roots {
        let parent = checker.parent_comp(*def);
        let synth_root = parent
            .map(|p| checker.synth_comps.contains(&p))
            .unwrap_or(false)
            && kind != "pure";
        // Callee port subset + layout for marked components
        // (family index exempt: port identity, not data).
        let marked_parent = parent
            .map(|p| {
                checker.synth_comps.contains(&p)
                    || checker.blackbox_comps.contains(&p)
            })
            .unwrap_or(false);
        if marked_parent && (kind == "callee" || kind == "callee_family") {
            let span = tcx.def_span(def.to_def_id());
            let saved_root = std::mem::replace(&mut checker.root, desc.clone());
            let sig = tcx.fn_sig(def.to_def_id()).skip_binder();
            let skip = if kind == "callee_family" { 2 } else { 1 };
            for (i, ty) in sig.inputs().skip_binder().iter().enumerate().skip(skip) {
                checker.check_synth_ty(*ty, span, &mut Vec::new());
                let (ldesc, width) = checker.layout_of(*ty, &mut Vec::new());
                checker.sv_layout_lines.push(format!(
                    "ratchet-sv: port {} arg{} {} width={}",
                    tcx.def_path_str(*def),
                    i - skip,
                    ldesc,
                    width.map(|w| w.to_string()).unwrap_or_else(|| "?".into())
                ));
            }
            let ret = sig.output().skip_binder();
            checker.check_synth_ty(ret, span, &mut Vec::new());
            let (ldesc, width) = checker.layout_of(ret, &mut Vec::new());
            checker.sv_layout_lines.push(format!(
                "ratchet-sv: port {} ret {} width={}",
                tcx.def_path_str(*def),
                ldesc,
                width.map(|w| w.to_string()).unwrap_or_else(|| "?".into())
            ));
            checker.root = saved_root;
        }
        checker.check_fn(def.to_def_id(), desc, true, synth_root);
    }
    // Mandatory SV report when a marked component is present (D4):
    // layout facts + div/mod cost census.
    if !checker.synth_comps.is_empty() || !checker.blackbox_comps.is_empty() {
        eprintln!(
            "ratchet-sv: report for crate {} ({} synth, {} blackbox component(s))",
            tcx.crate_name(rustc_hir::def_id::LOCAL_CRATE),
            checker.synth_comps.len(),
            checker.blackbox_comps.len()
        );
        let mut layout = checker.sv_layout_lines.clone();
        layout.sort();
        layout.dedup();
        for line in &layout {
            eprintln!("{line}");
        }
        let mut cost = checker.sv_cost_lines.clone();
        cost.sort();
        // Sites are per textual occurrence in MIR; identical lines
        // from one fn are distinct sites, so no dedup here.
        eprintln!("ratchet-sv: div/mod cost report: {} site(s)", cost.len());
        for line in &cost {
            eprintln!("{line}");
        }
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
