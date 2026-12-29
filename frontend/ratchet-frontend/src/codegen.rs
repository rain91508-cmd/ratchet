#![allow(dead_code)]

use crate::layouts::{rust_type, LayoutPlan};
use crate::model::{rewrite_ty_struct_insts, subst_ty, ActionDef, ActionKind, ComponentDef, FieldClass, FieldDef, HelperDef, HelperInstance, Model, PlainMethodDef, SelfKind, StructDef};
use serde::{Deserialize, Serialize};
use crate::types::{align_up, eval_const_int, resolve_const_arg, resolve_type, resolve_type_with_generics, ArrayLen, IntTy, Ty};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    types, AbiParam, Block, BlockArg, InstBuilder, MemFlagsData, Signature, StackSlotData,
    StackSlotKind,
    Type, Value,
};
use cranelift_codegen::isa::CallConv;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{default_libcall_names, DataDescription, FuncId, Linkage, Module};
use cranelift_object::{ObjectBuilder, ObjectModule};
use crate::hash::{FastMap, FastSet};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use syn::visit::Visit;

pub(crate) const LOCAL_STRIDE: usize = 256;
pub(crate) const STACK_SIZE: usize = 65536;
// Per-thread: parallel codegen workers retry individual
// jobs at larger stack-frame sizes.
thread_local! {
    static STACK_SIZE_CUR: std::cell::Cell<usize> = std::cell::Cell::new(STACK_SIZE);
}
fn stack_size() -> usize {
    STACK_SIZE_CUR.with(|c| c.get())
}
fn set_stack_size(n: usize) {
    STACK_SIZE_CUR.with(|c| c.set(n));
}

const FAULT_SET_VALID: i32 = 1;
const FAULT_CONSUME_INVALID: i32 = 2;
const FAULT_CONSUME_TWICE: i32 = 3;
const FAULT_POISON_UNINIT: i32 = 6;
const FAULT_PEEK_INVALID: i32 = 7;
const FAULT_NEXT_PEEK_INVALID: i32 = 8;
const FAULT_NEXT_TAKE_INVALID: i32 = 9;
const FAULT_CALLER_RDY_UNBOUND: i32 = 10;
const FAULT_CALLER_CALL_NOT_RDY: i32 = 11;
const FAULT_TRY_CONSUME_TWICE: i32 = 12;
const FAULT_PEEK_MUT_INVALID: i32 = 13;
const FAULT_PEEK_MUT_CONSUMED: i32 = 14;
const FAULT_NON_EXHAUSTIVE: i32 = 99;
const FAULT_BATCH_FULL: i32 = 6001;
const FAULT_ADD_OVERFLOW: i32 = 3001;
const FAULT_SUB_OVERFLOW: i32 = 3002;
const FAULT_MUL_OVERFLOW: i32 = 3003;
const FAULT_DIV_ZERO: i32 = 3004;
const FAULT_DIV_OVERFLOW: i32 = 3005;

fn const_lookup<'a>(shared: &'a Shared, name: &str) -> Option<&'a crate::model::ConstDef> {
    let key = crate::types::resolve_name(name);
    shared
        .model
        .consts
        .get(&key)
        .or_else(|| shared.model.consts.get(name))
}

/// Resolve a qualified const path (`crate::cl::types::AMO_OP_ADD`,
/// `super::types::X`, relative `lsq_v2::store_unit::X`).
/// Duplicate const names are keyed by module path in the
/// model; taking only the last segment conflates definitions
/// with different values (Nova AMO_OP_* encodings differ
/// between cl::types and cl::lsq_v2::store_unit).
fn const_lookup_path<'a>(
    shared: &'a Shared,
    state: &State,
    segs: &[String],
) -> Option<&'a crate::model::ConstDef> {
    if segs.is_empty() {
        return None;
    }
    let mut candidates: Vec<String> = Vec::new();
    match segs[0].as_str() {
        "crate" => candidates.push(segs[1..].join("::")),
        "self" => {
            let mut p = state.module_path.clone();
            p.extend(segs[1..].iter().cloned());
            candidates.push(p.join("::"));
        }
        "super" => {
            let mut p = state.module_path.clone();
            let mut i = 0;
            while i < segs.len() && segs[i] == "super" {
                p.pop();
                i += 1;
            }
            p.extend(segs[i..].iter().cloned());
            candidates.push(p.join("::"));
        }
        _ => {
            let mut p = state.module_path.clone();
            p.extend(segs.iter().cloned());
            candidates.push(p.join("::"));
            candidates.push(segs.join("::"));
        }
    }
    for cand in &candidates {
        if let Some(c) = shared.model.consts.get(cand) {
            return Some(c);
        }
    }
    // Unique suffix match for relative paths through
    // re-exporting modules.
    let key = segs.join("::");
    let suffix = format!("::{key}");
    let mut found: Option<&crate::model::ConstDef> = None;
    for (k, c) in &shared.model.consts {
        if k.ends_with(&suffix) {
            if found.is_some() {
                return None;
            }
            found = Some(c);
        }
    }
    if found.is_some() {
        return found;
    }
    const_lookup(shared, segs.last().unwrap())
}

/// Consts brought into scope by `use` items that the module
/// name map does not already resolve (relative-path imports,
/// globs, external imports). Pattern idents are resolved
/// against this plus the module map and block consts: a name
/// that denotes an in-scope const is a const pattern at any
/// casing, and a name that might denote one we cannot
/// resolve (external glob, unresolved import) is an honest
/// fallback, never a guessed binding.
#[derive(Clone, Default)]
struct ConstScope {
    /// Leaf name -> const value, or why it cannot be matched
    /// against (non-scalar / unevaluated / ambiguous).
    imports: FastMap<String, Result<i128, String>>,
    /// Leaf names imported from somewhere we cannot resolve
    /// to a known const/type/fn: a pattern with this name
    /// might be an external const pattern.
    unresolved: FastSet<String>,
    /// Glob-import target modules (anchored paths).
    globs: Vec<Vec<String>>,
    /// A glob import whose target is not a known module or
    /// type: it could bring any const name into scope.
    external_glob: bool,
}

/// Anchor a use/pattern path at `current` module:
/// returns (module, leaf name). Relative paths anchor at
/// the current module (2018 uniform paths).
fn anchor_const_path(current: &[String], segs: &[String]) -> Option<(Vec<String>, String)> {
    if segs.is_empty() {
        return None;
    }
    let (mut module, rest): (Vec<String>, &[String]) = match segs[0].as_str() {
        "crate" => (Vec::new(), &segs[1..]),
        "self" => (current.to_vec(), &segs[1..]),
        "super" => {
            let mut m = current.to_vec();
            let mut i = 0;
            while segs.get(i).map(|x| x.as_str()) == Some("super") {
                m.pop();
                i += 1;
            }
            (m, &segs[i..])
        }
        _ => (current.to_vec(), segs),
    };
    let (name, mid) = rest.split_last()?;
    module.extend(mid.iter().cloned());
    Some((module, name.clone()))
}

/// Anchor a glob prefix at `current`: the target module
/// (or type) path.
fn anchor_glob_path(current: &[String], segs: &[String]) -> Vec<String> {
    match segs.first().map(|x| x.as_str()) {
        Some("crate") => segs[1..].to_vec(),
        Some("self") => {
            let mut m = current.to_vec();
            m.extend(segs[1..].iter().cloned());
            m
        }
        Some("super") => {
            let mut m = current.to_vec();
            let mut i = 0;
            while segs.get(i).map(|x| x.as_str()) == Some("super") {
                m.pop();
                i += 1;
            }
            m.extend(segs[i..].iter().cloned());
            m
        }
        _ => {
            let mut m = current.to_vec();
            m.extend(segs.iter().cloned());
            m
        }
    }
}

/// Const definition visible as `name` in `module`: its own
/// definition, or a re-export recorded in the module map
/// (pure submodules also see the parent map, matching
/// merged_name_map).
fn const_def_in_module(
    shared: &Shared,
    module: &[String],
    name: &str,
) -> Option<crate::model::ConstDef> {
    if let Some(cd) = shared
        .model
        .consts_by_module
        .get(&(module.to_vec(), name.to_string()))
    {
        return Some(cd.clone());
    }
    let mut maps: Vec<&FastMap<String, String>> = Vec::new();
    if module.last().map(|x| x.as_str()) == Some("pure") && module.len() > 1 {
        if let Some(m) = shared.model.module_maps.get(&module[..module.len() - 1]) {
            maps.push(m);
        }
    }
    if let Some(m) = shared.model.module_maps.get(module) {
        maps.push(m);
    }
    // Own-module map wins over the parent map.
    for map in maps.iter().rev() {
        if let Some(key) = map.get(name) {
            if let Some(cd) = shared.model.consts.get(key) {
                return Some(cd.clone());
            }
        }
    }
    None
}

/// Strict qualified const resolution for pattern/import
/// paths: anchored exact module, then a unique suffix
/// match through re-exporting modules. No bare-name
/// fallback: that conflates same-name consts in other
/// modules (and bindings that shadow them).
fn const_def_for_path(
    shared: &Shared,
    current: &[String],
    segs: &[String],
) -> Option<crate::model::ConstDef> {
    let (module, name) = anchor_const_path(current, segs)?;
    if let Some(cd) = const_def_in_module(shared, &module, &name) {
        return Some(cd);
    }
    // Unique suffix match: `lsq_v2::store_unit::X` written
    // from a module where the anchored path does not exist
    // but exactly one definition ends with that path.
    let key = segs
        .iter()
        .skip_while(|x| matches!(x.as_str(), "crate" | "self" | "super"))
        .cloned()
        .collect::<Vec<_>>()
        .join("::");
    if !key.contains("::") {
        return None;
    }
    let suffix = format!("::{key}");
    let mut found: Option<crate::model::ConstDef> = None;
    for ((path, n), cd) in &shared.model.consts_by_module {
        let qualified = if path.is_empty() {
            n.clone()
        } else {
            format!("{}::{n}", path.join("::"))
        };
        if qualified.ends_with(&suffix) {
            if let Some(prev) = &found {
                if prev.value != cd.value || prev.ty != cd.ty {
                    return None;
                }
            } else {
                found = Some(cd.clone());
            }
        }
    }
    found
}

/// Value of a const definition as a match pattern, or why
/// it cannot be matched against in compiled code.
fn const_def_pat_value(cd: &crate::model::ConstDef, name: &str) -> Result<i128, String> {
    if !cd.ty.is_scalar() {
        return Err(format!(
            "const pattern `{name}` has non-scalar type {}; \
             matching against it is not supported in compiled code",
            cd.ty.key()
        ));
    }
    if !cd.value_known {
        return Err(format!(
            "const pattern `{name}`: initializer does not evaluate \
             in the frontend const evaluator"
        ));
    }
    Ok(cd.value)
}

/// Associated const `Type::name` (last two segments) as a
/// pattern value, evaluated in the current const context.
fn assoc_const_pat_value(
    shared: &Shared,
    state: &State,
    segs: &[String],
) -> Option<Result<i128, String>> {
    if segs.len() < 2 {
        return None;
    }
    let tname = &segs[segs.len() - 2];
    let cname = &segs[segs.len() - 1];
    let mut keys = vec![tname.clone()];
    if tname == "Self" {
        if !state.comp_name.is_empty() {
            keys.push(state.comp_name.clone());
        }
        if let Some(it) = &state.impl_type {
            keys.push(it.clone());
        }
    }
    let resolved = crate::types::resolve_name(tname);
    if resolved != *tname {
        keys.push(resolved);
    }
    if let Some(key) = state.name_map.get(tname.as_str()) {
        if !keys.contains(key) {
            keys.push(key.clone());
        }
    }
    for key in keys {
        if let Some((ty, expr)) = shared
            .model
            .assoc_consts
            .get(&(key, cname.clone()))
            .cloned()
        {
            if !ty.is_scalar() {
                return Some(Err(format!(
                    "const pattern `{tname}::{cname}` has non-scalar type {}",
                    ty.key()
                )));
            }
            let consts = state_const_vals(shared, state);
            let mut types: FastMap<String, Ty> = FastMap::default();
            for (n, cd) in &shared.model.consts {
                types.insert(n.clone(), cd.ty.clone());
            }
            for (n, t) in &state.const_types {
                types.insert(n.clone(), t.clone());
            }
            return Some(
                eval_const_expr(&expr, &consts, &types, Some(&ty))
                    .map(|(v, _)| v)
                    .map_err(|e| format!("const pattern `{tname}::{cname}`: {e}")),
            );
        }
    }
    None
}

/// Record one `use` tree into a const scope. `current` is
/// the module the use item lives in.
fn record_use_tree(
    shared: &Shared,
    state: &State,
    scope: &mut ConstScope,
    tree: &syn::UseTree,
    prefix: &[String],
    current: &[String],
) {
    match tree {
        syn::UseTree::Path(p) => {
            let mut next = prefix.to_vec();
            next.push(p.ident.to_string());
            record_use_tree(shared, state, scope, &p.tree, &next, current);
        }
        syn::UseTree::Group(g) => {
            for t in &g.items {
                record_use_tree(shared, state, scope, t, prefix, current);
            }
        }
        syn::UseTree::Name(n) => {
            let mut full = prefix.to_vec();
            full.push(n.ident.to_string());
            record_import(shared, state, scope, &full, &n.ident.to_string(), current);
        }
        syn::UseTree::Rename(r) => {
            let mut full = prefix.to_vec();
            full.push(r.ident.to_string());
            record_import(shared, state, scope, &full, &r.rename.to_string(), current);
        }
        syn::UseTree::Glob(_) => {
            let target = anchor_glob_path(current, prefix);
            let known_module = shared.model.module_maps.contains_key(&target)
                || shared
                    .model
                    .module_maps
                    .keys()
                    .any(|k| k.len() > target.len() && k[..target.len()] == target[..])
                || shared
                    .model
                    .consts_by_module
                    .keys()
                    .any(|(path, _)| path == &target);
            // Glob of a known type (`use Op::*`): variants
            // are handled by the enum-variant pattern paths.
            let known_type = target.last().map(|last| {
                shared.model.enums.contains_key(last)
                    || shared.model.structs.contains_key(last)
                    || state.name_map.contains_key(last.as_str())
            }) == Some(true);
            if known_module || known_type {
                if !scope.globs.contains(&target) {
                    scope.globs.push(target);
                }
            } else {
                scope.external_glob = true;
            }
        }
    }
}

fn record_import(
    shared: &Shared,
    state: &State,
    scope: &mut ConstScope,
    full: &[String],
    leaf: &str,
    current: &[String],
) {
    let resolved = const_def_for_path(shared, current, full)
        .map(|cd| const_def_pat_value(&cd, leaf))
        .or_else(|| assoc_const_pat_value(shared, state, full));
    match resolved {
        Some(v) => {
            match scope.imports.get(leaf) {
                Some(prev) if *prev != v => {
                    scope.imports.insert(
                        leaf.to_string(),
                        Err(format!("ambiguous const import `{leaf}`")),
                    );
                }
                _ => {
                    scope.imports.insert(leaf.to_string(), v);
                }
            }
            scope.unresolved.remove(leaf);
        }
        None => {
            // Known non-const items (types, fns) do not make
            // a pattern ident a const pattern; anything else
            // might be an external const.
            let key_is_leaf = |k: &String| k == leaf || k.rsplit("::").next() == Some(leaf);
            let known_non_const = shared.model.structs.keys().any(key_is_leaf)
                || shared.model.enums.keys().any(key_is_leaf)
                || shared.model.helper_fns.contains_key(leaf)
                || shared.model.helper_overloads.contains_key(leaf)
                || shared.model.type_aliases.keys().any(key_is_leaf)
                || shared.model.plain_fns.iter().any(|f| f == leaf)
                || state.name_map.contains_key(leaf);
            if !known_non_const && !scope.imports.contains_key(leaf) {
                scope.unresolved.insert(leaf.to_string());
            }
        }
    }
}

/// Module-level const scope for the current function,
/// memoized per model (module set is finite; a model-key
/// change resets, like merged_name_map).
fn module_const_scope(shared: &Shared, state: &State) -> std::rc::Rc<ConstScope> {
    thread_local! {
        static MEMO: std::cell::RefCell<
            Option<((u64, u64), FastMap<Vec<String>, std::rc::Rc<ConstScope>>)>,
        > = const { std::cell::RefCell::new(None) };
    }
    let model_key = (shared.model.header_hash, shared.model.foreign_hash);
    let hit = MEMO.with(|m| {
        let mut m = m.borrow_mut();
        match m.as_mut() {
            Some((k, map)) if *k == model_key => map.get(&state.const_module_path).cloned(),
            _ => {
                *m = Some((model_key, FastMap::default()));
                None
            }
        }
    });
    if let Some(v) = hit {
        return v;
    }
    let mut scope = ConstScope::default();
    let mut paths = vec![state.const_module_path.clone()];
    if state.const_module_path.last().map(|x| x.as_str()) == Some("pure")
        && state.const_module_path.len() > 1
    {
        paths.push(state.const_module_path[..state.const_module_path.len() - 1].to_vec());
    }
    for (path, item) in &shared.model.module_items {
        if !paths.contains(path) {
            continue;
        }
        if let syn::Item::Use(u) = item {
            record_use_tree(shared, state, &mut scope, &u.tree, &[], path);
        }
    }
    let scope = std::rc::Rc::new(scope);
    MEMO.with(|m| {
        if let Some((k, map)) = m.borrow_mut().as_mut() {
            if *k == model_key {
                map.insert(state.const_module_path.clone(), scope.clone());
            }
        }
    });
    scope
}

const FAULT_REM_ZERO: i32 = 3006;
const FAULT_REM_OVERFLOW: i32 = 3007;
const FAULT_NEG_OVERFLOW: i32 = 3008;

/// Stub shim for an associated function on a generic composite
/// struct at one exact instantiation, e.g.
/// `O3Core::<1, 32, 16, 16>::build`. The body stays in rustc;
/// the shim only bridges the plain-method ABI with the exact
/// generic arguments validated at the call site.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PlainCallShim {
    pub call_expr: String,
    pub args: Vec<Ty>,
    pub ret: Ty,
    /// Instantiation identity for frontend compilation of
    /// the body (batch 6): generic base, method, mangled
    /// instantiation, and exact generic arguments. Empty
    /// in cache entries from before batch 6 (cache version
    /// bump invalidates those).
    #[serde(default)]
    pub base: String,
    #[serde(default)]
    pub method: String,
    #[serde(default)]
    pub mangled: String,
    #[serde(default)]
    pub type_args: Vec<Ty>,
    #[serde(default)]
    pub const_args: Vec<i128>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CodegenOutput {
    pub faults: Vec<(i32, String)>,
    pub bits_widths: BTreeSet<usize>,
    pub bits_slices: BTreeSet<(usize, usize)>,
    pub bits_exts: BTreeSet<(usize, usize, bool)>,
    pub bits_concat: BTreeSet<(usize, usize, usize)>,
    pub struct_binops: BTreeSet<(String, String)>,
    pub enum_makes: BTreeMap<String, (Ty, String, Vec<Ty>)>,
    pub enum_fields: BTreeMap<String, (Ty, String, Vec<Ty>)>,
    pub helper_instances: Vec<HelperInstance>,
    pub compiled_helpers: BTreeMap<String, usize>,
    #[serde(default)]
    pub std_shims: BTreeMap<String, Ty>,
    #[serde(default)]
    pub option_helpers: BTreeMap<String, Ty>,
    #[serde(default)]
    pub result_helpers: BTreeMap<String, Ty>,
    #[serde(default)]
    pub format_shims: BTreeMap<String, (String, Vec<Ty>)>,
    #[serde(default)]
    pub sim_add_named: BTreeSet<String>,
    #[serde(default)]
    pub bind_shims: BTreeMap<String, (Ty, String, String, usize, String)>,
    #[serde(default)]
    pub fallback_plain_methods: BTreeSet<String>,
    #[serde(default)]
    pub fallback_actions: BTreeSet<String>,
    #[serde(default)]
    pub cl_new_comps: BTreeSet<String>,
    #[serde(default)]
    pub plain_call_shims: BTreeMap<String, PlainCallShim>,
    /// Frontend-emitted pure functions this entry calls
    /// (`__cl_bits_*`, `__cl_i128/u128_*`): emit_object /
    /// capture_model compile one synthetic definition per
    /// name after all model entries (batch 2,
    /// docs/FRONTEND_RUNTIME_EMIT.md).
    #[serde(default)]
    pub pure_ops: BTreeSet<String>,
    /// Derived-`rdy` functions compiled (batch 5b),
    /// `Comp::action` names.
    #[serde(default)]
    pub rdy_compiled: BTreeSet<String>,
    /// Derived-`rdy` synthesis/compilation failures by
    /// `Comp::action` (honest: the typed rdy still serves
    /// caller dispatch until the arena batch).
    #[serde(default)]
    pub rdy_fallbacks: BTreeMap<String, String>,
    /// Dispatch trampolines compiled (batch 9b),
    /// `Comp::action` names: `__cl_tramp_<Comp>_<action>`
    /// + `__cl_rdytramp_<Comp>_<action>`.
    #[serde(default)]
    pub tramp_compiled: BTreeSet<String>,
    /// Trampoline synthesis failures by `Comp::action`
    /// (honest: bind keeps the typed adapter trampolines).
    #[serde(default)]
    pub tramp_fallbacks: BTreeMap<String, String>,
    /// Exec trampolines compiled (batch 9c),
    /// `Comp::action` names for once/commit actions:
    /// `__cl_exectramp_<Comp>_<action>`.
    #[serde(default)]
    pub exec_compiled: BTreeSet<String>,
    /// Exec-trampoline failures by `Comp::action`
    /// (honest: descriptor exec word stays null).
    #[serde(default)]
    pub exec_fallbacks: BTreeMap<String, String>,
    /// `__cl_const_*` keys referenced by compiled entries
    /// (batch 6): emit compiles one synthetic definition
    /// per key from the const initializer.
    #[serde(default)]
    pub const_used: BTreeSet<String>,
    /// Const keys whose synthetic definition compiled;
    /// the stub emits no shim for these.
    #[serde(default)]
    pub const_compiled: BTreeSet<String>,
    /// Const initializer lowering failures by key
    /// (honest: the stub shim still serves these).
    #[serde(default)]
    pub const_fallbacks: BTreeMap<String, String>,
    /// Components whose `__cl_cl_new_*` definition the
    /// frontend compiled (batch 6); the stub emits no
    /// cl_new shim for these.
    #[serde(default)]
    pub cl_new_compiled: BTreeSet<String>,
    /// cl_new synthesis/compilation failures by component
    /// (honest: the stub shim still serves these).
    #[serde(default)]
    pub cl_new_fallbacks: BTreeMap<String, String>,
    /// Plaincall instantiations whose body the frontend
    /// compiled (batch 6); the stub emits no shim for
    /// these. Keyed by `__cl_plaincall_*` symbol.
    #[serde(default)]
    pub plaincall_compiled: BTreeSet<String>,
    /// Plaincall body compilation failures by symbol
    /// (honest: the stub shim still serves these).
    #[serde(default)]
    pub plaincall_fallbacks: BTreeMap<String, String>,
}

struct Shared<'a> {
    model: &'a Model,
    layouts: &'a LayoutPlan,
    externs: FastMap<String, FuncId>,
    faults: Vec<(i32, String)>,
    /// Stable fault-code identity of the entry being
    /// compiled (action/plain method/helper instance).
    /// Dynamic fault codes hash this plus kind and the
    /// ordinal within the entry, so adding/removing other
    /// entries never renumbers this entry's faults.
    fault_identity: String,
    /// Collision salt (0 = unsalted, the historical codes).
    /// Nonzero only when emit_object re-compiles this entry
    /// to resolve a fault-code collision; see alloc_fault.
    fault_salt: u32,
    assert_ordinal: u32,
    oob_codes: FastMap<usize, i32>,
    oob_ordinal: u32,
    bits_widths: BTreeSet<usize>,
    bits_slices: BTreeSet<(usize, usize)>,
    bits_exts: BTreeSet<(usize, usize, bool)>,
    bits_concat: BTreeSet<(usize, usize, usize)>,
    struct_binops: BTreeSet<(String, String)>,
    enum_makes: BTreeMap<String, (Ty, String, Vec<Ty>)>,
    enum_fields: BTreeMap<String, (Ty, String, Vec<Ty>)>,
    helper_instances: Vec<HelperInstance>,
    std_shims: BTreeMap<String, Ty>,
    option_helpers: BTreeMap<String, Ty>,
    result_helpers: BTreeMap<String, Ty>,
    format_shims: BTreeMap<String, (String, Vec<Ty>)>,
    sim_add_named: BTreeSet<String>,
    bind_shims: BTreeMap<String, (Ty, String, String, usize, String)>,
    cl_new_comps: BTreeSet<String>,
    plain_call_shims: BTreeMap<String, PlainCallShim>,
    pure_ops: BTreeSet<String>,
    const_used: BTreeSet<String>,
    closure_counter: usize,
    str_lit_counter: usize,
    /// Wasm capture bookkeeping (also harmless natively):
    /// extern name -> (params, returns), local FuncId ->
    /// name, local DataId -> (name, bytes). The CLIF only
    /// carries numeric ids; the wasm translator resolves
    /// them through these maps.
    extern_sigs: FastMap<String, (Vec<Type>, Vec<Type>)>,
    local_decls: Vec<(u32, String)>,
    data_decls: Vec<(u32, String, Vec<u8>)>,
}

#[derive(Clone)]
struct Local {
    ty: Ty,
    addr: Value,
}

#[derive(Clone)]
enum ValKind {
    Scalar(Value),
    Addr(Value),
    EnumConst { enum_key: String, variant: String },
    Unit,
}

#[derive(Clone)]
struct Val {
    ty: Ty,
    kind: ValKind,
}

#[derive(Clone, Copy)]
enum ArithOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

#[derive(Clone, Copy)]
struct LoopCtx {
    break_block: Block,
    continue_block: Block,
}

#[derive(Clone)]
struct DrainIter {
    arr_addr: Value,
    idx_addr: Value,
    end_addr: Value,
    elem_ty: Ty,
}

#[derive(Clone)]
struct InnerFn {
    fid: FuncId,
    arg_tys: Vec<Ty>,
    ret_ty: Ty,
}

struct State {
    comp_name: String,
    module_path: Vec<String>,
    action_name: String,
    self_ptr: Value,
    out_ptr: Value,
    desc: Value,
    ret_ty: Ty,
    local_addrs: Vec<Value>,
    next_local_idx: usize,
    peak_local_idx: usize,
    /// Destination slot for the value of the expression
    /// currently being lowered, set by a caller that will
    /// store that value into a known slot (let binding,
    /// match/if result, function out_ptr). Transparent
    /// forms (block/paren/group/match/if) consume or pass
    /// it to their value-producing child; every other
    /// expression clears it, so it can never leak into a
    /// subexpression whose value is not the caller's.
    /// Invariant at every setting site: the slot is below
    /// the current bump pointer (or external, out_ptr), so
    /// temps allocated while evaluating the expression
    /// never overwrite it. This lets a nested match/if
    /// chain (sail encdec: hundreds of levels) share one
    /// result slot instead of allocating one per level.
    dest_hint: Option<(Ty, Value)>,
    scopes: Vec<FastMap<String, Local>>,
    blocks: Vec<Block>,
    terminated: bool,
    const_values: FastMap<String, i128>,
    const_types: FastMap<String, Ty>,
    /// Block-scoped `const` items currently in scope: these
    /// (unlike const generic parameters, also in
    /// const_values) may be used as match patterns.
    pattern_consts: FastSet<String>,
    /// Block-scoped `use` imports (see ConstScope).
    const_scope: ConstScope,
    /// Module name map for this function (definitions +
    /// imports of its module), for const-pattern resolution.
    name_map: std::rc::Rc<FastMap<String, String>>,
    /// Defining module for const-pattern scope. Differs from
    /// module_path for pure helpers, whose name resolution
    /// falls back to the parent module but whose own consts
    /// are defined in the `pure` submodule.
    const_module_path: Vec<String>,
    type_subst: FastMap<String, Ty>,
    /// Block-local generic type items (`type FeT<const N: usize> = ...`)
    /// in scope, for wiring-body lowering. Scoped like type_subst:
    /// snapshot/restore per block in lower_block.
    local_aliases: FastMap<String, syn::ItemType>,
    impl_type: Option<String>,
    drain_iters: Vec<FastMap<String, DrainIter>>,
    inner_fns: Vec<FastMap<String, InnerFn>>,
    loops: Vec<LoopCtx>,
    temp_guards: Vec<Value>,
    scope_guards: Vec<Vec<Value>>,
}

impl State {
    fn lookup(&self, name: &str) -> Option<Local> {
        for s in self.scopes.iter().rev() {
            if let Some(l) = s.get(name) {
                return Some(l.clone());
            }
        }
        None
    }
    fn bind(&mut self, name: String, local: Local) {
        self.scopes.last_mut().unwrap().insert(name, local);
    }
    fn push_scope(&mut self) {
        self.scopes.push(FastMap::default());
        self.drain_iters.push(FastMap::default());
        self.inner_fns.push(FastMap::default());
        self.scope_guards.push(Vec::new());
    }
    fn pop_scope(&mut self) {
        self.scopes.pop();
        self.drain_iters.pop();
        self.inner_fns.pop();
        self.scope_guards.pop();
    }
    fn lookup_drain_iter(&self, name: &str) -> Option<DrainIter> {
        for s in self.drain_iters.iter().rev() {
            if let Some(d) = s.get(name) {
                return Some(d.clone());
            }
        }
        None
    }
    fn bind_drain_iter(&mut self, name: String, d: DrainIter) {
        self.drain_iters.last_mut().unwrap().insert(name, d);
    }
    fn lookup_inner_fn(&self, name: &str) -> Option<InnerFn> {
        for s in self.inner_fns.iter().rev() {
            if let Some(f) = s.get(name) {
                return Some(f.clone());
            }
        }
        None
    }
    fn bind_inner_fn(&mut self, name: String, f: InnerFn) {
        self.inner_fns.last_mut().unwrap().insert(name, f);
    }
}

/// Memoized model const values and struct/enum name sets.
/// resolve_state_ty runs per cast/annotated let (thousands
/// of times in sail encdec bodies); rebuilding these maps
/// and sets from the whole model on every call dominated
/// lowering time (~8 s of encdec's ~9.5 s). Keyed like
/// approx_memo: model header/foreign hashes plus def
/// counts (specialization adds specialized defs).
fn model_consts_names(
    model: &Model,
) -> (
    std::rc::Rc<FastMap<String, i128>>,
    std::rc::Rc<FastSet<String>>,
    std::rc::Rc<FastSet<String>>,
) {
    type Memo = (
        std::rc::Rc<FastMap<String, i128>>,
        std::rc::Rc<FastSet<String>>,
        std::rc::Rc<FastSet<String>>,
    );
    thread_local! {
        static MEMO: std::cell::RefCell<Option<((u64, u64, usize, usize, usize), Memo)>> =
            const { std::cell::RefCell::new(None) };
    }
    let key = (
        model.header_hash,
        model.foreign_hash,
        model.structs.len(),
        model.enums.len(),
        model.consts.len(),
    );
    MEMO.with(|m| {
        let mut m = m.borrow_mut();
        match m.as_ref() {
            Some((k, v)) if *k == key => v.clone(),
            _ => {
                let v: Memo = (
                    std::rc::Rc::new(model.const_vals()),
                    std::rc::Rc::new(model.struct_names()),
                    std::rc::Rc::new(model.enum_names()),
                );
                *m = Some((key, v.clone()));
                v
            }
        }
    })
}

fn state_const_vals(shared: &Shared, state: &State) -> std::rc::Rc<FastMap<String, i128>> {
    let (base, _, _) = model_consts_names(shared.model);
    if state.const_values.is_empty() {
        return base;
    }
    let mut m = (*base).clone();
    for (k, v) in &state.const_values {
        m.insert(k.clone(), *v);
    }
    std::rc::Rc::new(m)
}

fn sanitize_ident(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect()
}

fn bits_prefix(n: usize) -> String {
    format!("__cl_bits_{n}")
}

fn bits_width_from_seg(
    seg: &syn::PathSegment,
    shared: &Shared,
    state: &State,
    expected: Option<&Ty>,
) -> Result<usize, String> {
    match &seg.arguments {
        syn::PathArguments::AngleBracketed(ab) => {
            let first = ab.args.first().ok_or("Bits needs a width argument")?;
            let consts = state_const_vals(shared, state);
            let cp: FastSet<String> = state.const_values.keys().cloned().collect();
            let len = match first {
                syn::GenericArgument::Const(e) => resolve_const_arg(e, &consts, &cp)?,
                syn::GenericArgument::Type(t) => {
                    if let syn::Type::Path(tp) = t {
                        if tp.qself.is_none() && tp.path.segments.len() == 1 {
                            let id = tp.path.segments[0].ident.to_string();
                            if let Some(v) = state.const_values.get(&id) {
                                ArrayLen::Const(*v as usize)
                            } else if let Some(c) = const_lookup(shared, &id).filter(|c| c.value_known) {
                                ArrayLen::Const(c.value as usize)
                            } else {
                                return Err(format!("unknown Bits width `{id}`"));
                            }
                        } else {
                            return Err("unsupported Bits width type".to_string());
                        }
                    } else {
                        return Err("unsupported Bits width argument".to_string());
                    }
                }
                _ => return Err("unsupported Bits width argument".to_string()),
            };
            len.const_val().ok_or_else(|| "Bits width must be concrete".to_string())
        }
        syn::PathArguments::None => match expected {
            Some(Ty::Bits(ArrayLen::Const(n))) => Ok(*n),
            _ => Err("cannot infer Bits width".to_string()),
        },
        _ => Err("unsupported Bits path arguments".to_string()),
    }
}

fn method_turbofish_const(
    m: &syn::ExprMethodCall,
    shared: &Shared,
    state: &State,
) -> Result<Option<usize>, String> {
    let Some(tf) = &m.turbofish else {
        return Ok(None);
    };
    let first = tf.args.first().ok_or("empty method turbofish")?;
    let consts = state_const_vals(shared, state);
    let cp: FastSet<String> = state.const_values.keys().cloned().collect();
    let len = match first {
        syn::GenericArgument::Const(e) => resolve_const_arg(e, &consts, &cp)?,
        syn::GenericArgument::Type(t) => {
            if let syn::Type::Path(tp) = t {
                if tp.qself.is_none() && tp.path.segments.len() == 1 {
                    let id = tp.path.segments[0].ident.to_string();
                    if let Some(v) = state.const_values.get(&id) {
                        ArrayLen::Const(*v as usize)
                    } else if let Some(c) = const_lookup(shared, &id).filter(|c| c.value_known) {
                        ArrayLen::Const(c.value as usize)
                    } else {
                        return Err(format!("unknown const `{id}` in method turbofish"));
                    }
                } else {
                    return Err("unsupported method turbofish type".to_string());
                }
            } else {
                return Err("unsupported method turbofish argument".to_string());
            }
        }
        _ => return Err("unsupported method turbofish argument".to_string()),
    };
    Ok(Some(
        len.const_val()
            .ok_or_else(|| "method turbofish const must be concrete".to_string())?,
    ))
}

fn resolve_state_ty(
    ty: &syn::Type,
    shared: &Shared,
    state: &State,
) -> Result<Ty, String> {
    // Block-local generic alias at the head: expand at the
    // exact generic arguments, then resolve the target
    // (which may itself head with another local alias).
    if let syn::Type::Path(tp) = ty {
        if tp.qself.is_none() {
            if let Some(seg) = tp.path.segments.last() {
                if let Some(alias) = state.local_aliases.get(&seg.ident.to_string()) {
                    let expanded = crate::types::expand_alias_item(alias, seg, 0);
                    return resolve_state_ty(&expanded, shared, state);
                }
            }
        }
    }
    let tp: FastSet<String> = state.type_subst.keys().cloned().collect();
    let cp: FastSet<String> = state.const_values.keys().cloned().collect();
    let consts = state_const_vals(shared, state);
    let (_, struct_names, enum_names) = model_consts_names(shared.model);
    let resolved = resolve_type_with_generics(
        ty,
        &consts,
        &struct_names,
        &enum_names,
        Some(&state.comp_name),
        &tp,
        &cp,
        &shared.model.generic_structs,
    )?;
    let substituted = subst_ty(&resolved, &state.type_subst, &state.const_values);
    Ok(rewrite_ty_struct_insts(&substituted, &shared.model.structs))
}

fn sysv_sig(params: &[Type], returns: &[Type]) -> Signature {
    let mut sig = Signature::new(CallConv::SystemV);
    for p in params {
        sig.params.push(AbiParam::new(*p));
    }
    for r in returns {
        sig.returns.push(AbiParam::new(*r));
    }
    sig
}

fn cl_type(ty: &Ty) -> Result<Type, String> {
    match ty {
        Ty::Bool => Ok(types::I8),
        Ty::Int(i) => match i.bits {
            8 => Ok(types::I8),
            16 => Ok(types::I16),
            32 => Ok(types::I32),
            64 => Ok(types::I64),
            128 => Ok(types::I128),
            _ => Err(format!("unsupported integer width {}", i.bits)),
        },
        Ty::Float(32) => Ok(types::F32),
        Ty::Float(64) => Ok(types::F64),
        Ty::Float(b) => Err(format!("unsupported float width {b}")),
        _ => Err(format!("type {} is not a scalar", ty.key())),
    }
}

fn emit_iconst(builder: &mut FunctionBuilder, ty: &Ty, value: i128) -> Result<Value, String> {
    let cty = cl_type(ty)?;
    if let Some(it) = ty.int() {
        if it.bits == 128 {
            let bits = value as u128;
            let lo = builder
                .ins()
                .iconst(types::I64, (bits & 0xffff_ffff_ffff_ffff) as i64);
            let hi = builder.ins().iconst(types::I64, (bits >> 64) as i64);
            return Ok(builder.ins().iconcat(lo, hi));
        }
    }
    Ok(builder.ins().iconst(cty, value as i64))
}

/// Memo for approx_size/approx_align enum/struct arms:
/// a payload enum's size walks every variant field, and
/// size_of_ty falls back to it per copy, so a helper
/// copying Option<Instruction> (hundreds of variants)
/// recomputed it thousands of times. Keyed by the model
/// header/foreign hashes (struct/enum defs are header
/// items; specialized defs are keyed by mangled name,
/// which encodes their args) plus def counts; a key
/// change resets the single-entry memo. Thread-local:
/// each codegen worker has its own model.
fn approx_memo(model: &Model, kind: u8, name: &str, compute: impl FnOnce() -> usize) -> usize {
    thread_local! {
        static MEMO: std::cell::RefCell<
            Option<((u64, u64, usize, usize), FastMap<String, [Option<usize>; 4]>)>,
        > = const { std::cell::RefCell::new(None) };
    }
    let model_key = (
        model.header_hash,
        model.foreign_hash,
        model.structs.len(),
        model.enums.len(),
    );
    let hit = MEMO.with(|m| {
        let mut m = m.borrow_mut();
        match m.as_mut() {
            Some((k, map)) if *k == model_key => {
                map.get(name).and_then(|slots| slots[kind as usize])
            }
            _ => {
                *m = Some((model_key, FastMap::default()));
                None
            }
        }
    });
    if let Some(v) = hit {
        return v;
    }
    let v = compute();
    MEMO.with(|m| {
        if let Some((k, map)) = m.borrow_mut().as_mut() {
            if *k == model_key {
                map.entry(name.to_string()).or_insert([None; 4])[kind as usize] = Some(v);
            }
        }
    });
    v
}

/// Canonical tagged-union size (batch 4): u32 tag at 0,
/// payload at align_up(4, payload_align).
fn tagged_size(payload_size: usize, payload_align: usize) -> usize {
    let align = payload_align.max(4);
    align_up(align_up(4, payload_align) + payload_size, align)
}

fn approx_size(ty: &Ty, model: &Model) -> usize {
    match ty {
        Ty::Unit => 0,
        Ty::Bool => 1,
        Ty::Int(i) => (i.bits / 8) as usize,
        Ty::Float(b) => (*b / 8) as usize,
        Ty::Enum(name) | Ty::EnumInst(name, _) => {
            // Tag + largest variant payload; a flat 8 underestimates
            // payload enums and lets locals overwrite neighbours.
            approx_memo(model, 0, name, || {
                model
                    .enums
                    .get(name)
                    .map(|ed| {
                        // Canonical: variant payload is a
                        // declaration-order tuple; tag u32 at 0.
                        let mut payload_size = 0usize;
                        let mut payload_align = 1usize;
                        for fs in ed.variant_fields.values() {
                            let mut off = 0usize;
                            for f in fs {
                                let al = approx_align(f, model);
                                payload_align = payload_align.max(al);
                                off = align_up(off, al) + approx_size(f, model);
                            }
                            payload_size = payload_size.max(off);
                        }
                        tagged_size(payload_size, payload_align)
                    })
                    .unwrap_or(64)
            })
        }
        // Composite structs (e.g. O3Core<..> of CompHandles) can
        // far exceed one local slot; sum the specialized def's
        // fields (keyed by mangled name) instead of guessing.
        Ty::StructInst(_, _, _) | Ty::Struct(_) => {
            let key = ty.key();
            let mangled = key.strip_prefix("s_").unwrap_or(&key).to_string();
            approx_memo(model, 1, &mangled, || {
                model
                    .structs
                    .get(&mangled)
                    .map(|sd| {
                        let mut off = 0usize;
                        let mut maxa = 1usize;
                        for f in &sd.fields {
                            let sz = approx_size(&f.ty, model);
                            let al = approx_align(&f.ty, model);
                            off = align_up(off, al);
                            off += sz;
                            maxa = maxa.max(al);
                        }
                        align_up(off, maxa)
                    })
                    .unwrap_or(64)
            })
        }
        Ty::Array(e, n) => approx_size(e, model) * n.const_val().unwrap_or(64),
        Ty::Slice(_) => 16,
        Ty::Vec(_) => 24,
        Ty::PendingBatch(e, n) => {
            let n = n.const_val().unwrap_or(8);
            align_up(
                align_up(approx_size(e, model) * n, 8) + 16,
                approx_align(e, model).max(8),
            )
        }
        Ty::Bits(_) => 64,
        Ty::Param(_) => 64,
        Ty::Tuple(es) => {
            let mut off = 0usize;
            let mut maxa = 1usize;
            for e in es {
                let sz = approx_size(e, model);
                let al = approx_align(e, model);
                off = align_up(off, al);
                off += sz;
                maxa = maxa.max(al);
            }
            align_up(off, maxa)
        }
        Ty::Option(e) => tagged_size(approx_size(e, model), approx_align(e, model)),
        // Canonical slots: payload at 0, flag bytes after it.
        Ty::Pending(e) => align_up(approx_size(e, model) + 2, approx_align(e, model)),
        Ty::Next(e) | Ty::Poison(e) => {
            align_up(approx_size(e, model) + 1, approx_align(e, model))
        }
        Ty::Probe(_) => 16,
        // Exact canonical/transition sizes (copy length when
        // no layout entry): Caller/LatencyCaller are the
        // 16-byte handle, CompHandle the 24-byte transition
        // blob {sim, id, rc}.
        Ty::Caller(_, _) | Ty::LatencyCaller(_, _) => 16,
        Ty::CompHandle(_) => 24,
        Ty::String => 24,
        Ty::Box(_) => 8,
        Ty::HashMap(_, _) => 32,
        Ty::VecDeque(_) => 32,
        Ty::Result(a, b) => tagged_size(
            approx_size(a, model).max(approx_size(b, model)),
            approx_align(a, model).max(approx_align(b, model)),
        ),
        // Opaque Sim storage in compiled wiring bodies;
        // ratchet unit test pins size_of::<Sim>() <= 2048.
        Ty::Opaque(n) if n == "Sim" => 2048,
        Ty::Str => 16,
        Ty::Ref(inner) | Ty::RefMut(inner)
            if matches!(inner.as_ref(), Ty::Slice(_) | Ty::Str) =>
        {
            16
        }
        Ty::Opaque(_) | Ty::Ref(_) | Ty::RefMut(_) | Ty::Unknown => 8,
    }
}

fn approx_align(ty: &Ty, model: &Model) -> usize {
    match ty {
        Ty::Unit | Ty::Bool => 1,
        Ty::Int(i) => ((i.bits / 8) as usize).max(1),
        Ty::Float(b) => ((*b / 8) as usize).max(1),
        Ty::Enum(name) | Ty::EnumInst(name, _) => approx_memo(model, 2, name, || {
            model
                .enums
                .get(name)
                .map(|ed| {
                    ed.variant_fields
                        .values()
                        .flat_map(|fs| fs.iter())
                        .map(|f| approx_align(f, model))
                        .max()
                        .unwrap_or(1)
                        .max(4)
                })
                .unwrap_or(8)
        }),
        Ty::StructInst(_, _, _) | Ty::Struct(_) => {
            let key = ty.key();
            let mangled = key.strip_prefix("s_").unwrap_or(&key).to_string();
            approx_memo(model, 3, &mangled, || {
                model
                    .structs
                    .get(&mangled)
                    .map(|sd| {
                        sd.fields
                            .iter()
                            .map(|f| approx_align(&f.ty, model))
                            .max()
                            .unwrap_or(1)
                    })
                    .unwrap_or(8)
            })
        }
        Ty::Array(e, _) => approx_align(e, model),
        Ty::Slice(_) => 8,
        Ty::Vec(_) => 8,
        Ty::PendingBatch(e, _) => approx_align(e, model).max(8),
        Ty::Bits(_) => 8,
        Ty::Param(_) => 8,
        Ty::Tuple(es) => es.iter().map(|e| approx_align(e, model)).max().unwrap_or(1),
        Ty::Option(e) => approx_align(e, model).max(4),
        Ty::Pending(e) | Ty::Next(e) | Ty::Poison(e) => approx_align(e, model),
        Ty::Probe(_) => 8,
        Ty::Caller(_, _) | Ty::LatencyCaller(_, _) => 8,
        Ty::CompHandle(_) => 8,
        Ty::Result(a, b) => approx_align(a, model).max(approx_align(b, model)).max(4),
        Ty::String | Ty::Box(_) | Ty::HashMap(_, _) | Ty::VecDeque(_) => 8,
        Ty::Str | Ty::Opaque(_) | Ty::Ref(_) | Ty::RefMut(_) | Ty::Unknown => 8,
    }
}

fn new_block(builder: &mut FunctionBuilder, state: &mut State) -> Block {
    let b = builder.create_block();
    state.blocks.push(b);
    b
}

fn switch_block(builder: &mut FunctionBuilder, state: &mut State, b: Block) {
    builder.switch_to_block(b);
    state.terminated = false;
}

fn alloc_local(_builder: &mut FunctionBuilder, state: &mut State, ty: &Ty, model: &Model) -> Result<Value, String> {
    let need = approx_size(ty, model).max(1);
    let bytes = align_up(need.max(LOCAL_STRIDE), LOCAL_STRIDE);
    let slots = (bytes / LOCAL_STRIDE).max(1);
    let idx = state.next_local_idx;
    if idx + slots > state.local_addrs.len() {
        return Err(format!(
            "stack frame overflow in {}.{} (need {} slots, have {})",
            state.comp_name,
            state.action_name,
            idx + slots,
            state.local_addrs.len()
        ));
    }
    state.next_local_idx += slots;
    state.peak_local_idx = state.peak_local_idx.max(state.next_local_idx);
    Ok(state.local_addrs[idx])
}

/// Slots alloc_local would take for `ty`.
fn slots_for_ty(ty: &Ty, model: &Model) -> usize {
    let need = approx_size(ty, model).max(1);
    (align_up(need.max(LOCAL_STRIDE), LOCAL_STRIDE) / LOCAL_STRIDE).max(1)
}

/// Self-contained value: copying its bytes copies the whole
/// value, with no pointer into a temp slot that slot reuse
/// could later overwrite. Only plain data may be compacted
/// (match scrutinee) or have its producing block's slots
/// reclaimed after storing to a destination.
fn ty_is_plain_data(ty: &Ty, model: &Model, depth: usize) -> bool {
    if depth > 32 {
        return false;
    }
    match ty {
        Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::Float(_) | Ty::Bits(_) => true,
        Ty::Tuple(es) => es.iter().all(|e| ty_is_plain_data(e, model, depth + 1)),
        Ty::Array(e, _) | Ty::Option(e) => ty_is_plain_data(e, model, depth + 1),
        Ty::Result(a, b) => {
            ty_is_plain_data(a, model, depth + 1) && ty_is_plain_data(b, model, depth + 1)
        }
        Ty::Enum(name) | Ty::EnumInst(name, _) => model
            .enums
            .get(name)
            .map(|ed| {
                ed.variant_fields
                    .values()
                    .flat_map(|fs| fs.iter())
                    .all(|f| ty_is_plain_data(f, model, depth + 1))
            })
            .unwrap_or(false),
        Ty::Struct(_) | Ty::StructInst(_, _, _) => {
            let key = ty.key();
            let mangled = key.strip_prefix("s_").unwrap_or(&key);
            model
                .structs
                .get(mangled)
                .map(|sd| {
                    sd.fields
                        .iter()
                        .all(|f| ty_is_plain_data(&f.ty, model, depth + 1))
                })
                .unwrap_or(false)
        }
        _ => false,
    }
}

/// Value bytes contain no pointer into a frame temp slot:
/// copying the bytes to the temp-region checkpoint and
/// reusing the temps afterwards is sound. Heap-owning
/// handles/containers qualify (their pointers are heap,
/// not frame); references/slices/opaque do not (a ref may
/// point into an initializer temp). Used by let compaction
/// in lower_let, which wiring bodies need: each
/// `let h = sim.add_named(.., Comp::construct())` otherwise
/// keeps the whole-component construct temp allocated for
/// the rest of the function.
fn ty_temp_free(ty: &Ty, model: &Model, depth: usize) -> bool {
    if depth > 32 {
        return false;
    }
    match ty {
        Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::Float(_) | Ty::Bits(_) => true,
        Ty::CompHandle(_)
        | Ty::Caller(_, _)
        | Ty::LatencyCaller(_, _)
        | Ty::String
        | Ty::Vec(_)
        | Ty::VecDeque(_)
        | Ty::HashMap(_, _)
        | Ty::Box(_) => true,
        Ty::Tuple(es) => es.iter().all(|e| ty_temp_free(e, model, depth + 1)),
        Ty::Array(e, _)
        | Ty::Option(e)
        | Ty::Pending(e)
        | Ty::Next(e)
        | Ty::Poison(e)
        | Ty::PendingBatch(e, _) => ty_temp_free(e, model, depth + 1),
        Ty::Result(a, b) => {
            ty_temp_free(a, model, depth + 1) && ty_temp_free(b, model, depth + 1)
        }
        Ty::Enum(name) | Ty::EnumInst(name, _) => model
            .enums
            .get(name)
            .map(|ed| {
                ed.variant_fields
                    .values()
                    .flat_map(|fs| fs.iter())
                    .all(|f| ty_temp_free(f, model, depth + 1))
            })
            .unwrap_or(false),
        Ty::Struct(_) | Ty::StructInst(_, _, _) => {
            let key = ty.key();
            let mangled = key.strip_prefix("s_").unwrap_or(&key);
            model
                .structs
                .get(mangled)
                .map(|sd| {
                    sd.fields
                        .iter()
                        .all(|f| ty_temp_free(&f.ty, model, depth + 1))
                })
                .unwrap_or(false)
        }
        _ => false,
    }
}

/// Pattern that binds no names (wildcard, literal, variant/
/// const path, `None`, or a destructuring of those): the
/// scrutinee value is dead in the arm body once the
/// condition and guard have been evaluated. Conservative:
/// a bare ident other than `None` is treated as a binding
/// even when it might be a const pattern.
fn pat_binds_nothing(pat: &syn::Pat) -> bool {
    match pat {
        syn::Pat::Wild(_) | syn::Pat::Lit(_) | syn::Pat::Range(_) | syn::Pat::Path(_) => true,
        syn::Pat::Ident(pi) => pi.ident == "None" && pi.subpat.is_none(),
        syn::Pat::Tuple(tp) => tp.elems.iter().all(pat_binds_nothing),
        syn::Pat::TupleStruct(ts) => ts.elems.iter().all(pat_binds_nothing),
        syn::Pat::Struct(ps) => ps.fields.iter().all(|f| pat_binds_nothing(&f.pat)),
        syn::Pat::Or(po) => po.cases.iter().all(pat_binds_nothing),
        syn::Pat::Reference(pr) => pat_binds_nothing(&pr.pat),
        syn::Pat::Type(pt) => pat_binds_nothing(&pt.pat),
        _ => false,
    }
}

/// Any `ref`/`ref mut` binding in the pattern: such a
/// binding points into the scrutinee place, so the
/// scrutinee must not be copied to a compacted slot.
fn pat_has_ref_binding(pat: &syn::Pat) -> bool {
    match pat {
        syn::Pat::Ident(pi) => {
            pi.by_ref.is_some()
                || pi
                    .subpat
                    .as_ref()
                    .map(|(_, sub)| pat_has_ref_binding(sub))
                    .unwrap_or(false)
        }
        syn::Pat::Tuple(tp) => tp.elems.iter().any(pat_has_ref_binding),
        syn::Pat::TupleStruct(ts) => ts.elems.iter().any(pat_has_ref_binding),
        syn::Pat::Struct(ps) => ps.fields.iter().any(|f| pat_has_ref_binding(&f.pat)),
        syn::Pat::Or(po) => po.cases.iter().any(pat_has_ref_binding),
        syn::Pat::Reference(pr) => pat_has_ref_binding(&pr.pat),
        syn::Pat::Type(pt) => pat_has_ref_binding(&pt.pat),
        _ => false,
    }
}

/// Destination slot usable as a match/if result slot:
/// exact type match, and not a reference (whose Val
/// convention is Addr(pointee), not Addr(slot)).
fn dest_for_result(dest: &Option<(Ty, Value)>, result_ty: &Ty) -> Option<Value> {
    match dest {
        Some((t, addr))
            if t == result_ty && !matches!(t, Ty::Ref(_) | Ty::RefMut(_) | Ty::Str) =>
        {
            Some(*addr)
        }
        _ => None,
    }
}

/// Bind entry parameters by value: copy each argument into a
/// fresh local slot. Aliasing the caller's arg pointer lets a
/// `mut` parameter (or field assignment through it) write back
/// into the caller's storage — e.g. `log2_pow2(mut n)` called
/// with a const-generic slot mutated that slot 64 -> 1 for
/// every later cycle. Ref params copy the pointer itself.
fn place_root_name(e: &syn::Expr) -> Option<String> {
    match e {
        syn::Expr::Path(p) if p.path.segments.len() == 1 => {
            Some(p.path.segments[0].ident.to_string())
        }
        syn::Expr::Field(f) => place_root_name(&f.base),
        syn::Expr::Index(i) => place_root_name(&i.expr),
        syn::Expr::Paren(p) => place_root_name(&p.expr),
        syn::Expr::Group(g) => place_root_name(&g.expr),
        syn::Expr::Reference(r) => place_root_name(&r.expr),
        syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => {
            place_root_name(&u.expr)
        }
        _ => None,
    }
}

/// Does the body mutate the named parameter (assign through
/// it, take `&mut` of it, or call a method on it)? Only then
/// must entry copy it; copying every param is both slow and
/// unsafe for types whose exact size exceeds the approx slot.
fn param_mutated(body: &syn::Block, name: &str) -> bool {
    struct Scan<'a> {
        name: &'a str,
        found: bool,
    }
    impl<'ast> syn::visit::Visit<'ast> for Scan<'_> {
        fn visit_expr_assign(&mut self, node: &'ast syn::ExprAssign) {
            if place_root_name(&node.left).as_deref() == Some(self.name) {
                self.found = true;
            }
            syn::visit::visit_expr_assign(self, node);
        }
        fn visit_expr_binary(&mut self, node: &'ast syn::ExprBinary) {
            use syn::BinOp::*;
            if matches!(
                node.op,
                AddAssign(_)
                    | SubAssign(_)
                    | MulAssign(_)
                    | DivAssign(_)
                    | RemAssign(_)
                    | BitAndAssign(_)
                    | BitOrAssign(_)
                    | BitXorAssign(_)
                    | ShlAssign(_)
                    | ShrAssign(_)
            ) && place_root_name(&node.left).as_deref() == Some(self.name)
            {
                self.found = true;
            }
            syn::visit::visit_expr_binary(self, node);
        }
        fn visit_expr_reference(&mut self, node: &'ast syn::ExprReference) {
            if node.mutability.is_some()
                && place_root_name(&node.expr).as_deref() == Some(self.name)
            {
                self.found = true;
            }
            syn::visit::visit_expr_reference(self, node);
        }
        // Method calls on the param are not counted: most are
        // &self, and copying every receiver segfaulted on
        // large/opaque param types. &mut method receivers
        // still leak (pre-existing), assign/&mut do not.
        // Closures capturing the param by &mut are handled by
        // capture lowering; inner fns cannot see it.
        fn visit_item_fn(&mut self, _node: &'ast syn::ItemFn) {}
    }
    let mut scan = Scan { name, found: false };
    scan.visit_block(body);
    scan.found
}

fn bind_params_copy(
    builder: &mut FunctionBuilder,
    _module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    args: &[(String, Ty)],
    arg_ptrs: &[Value],
    body: &syn::Block,
) -> Result<(), String> {
    for ((aname, aty), aptr) in args.iter().zip(arg_ptrs.iter()) {
        // Ref params always copy the pointer (assigning to the
        // param itself must not write the caller's temp);
        // by-value params copy only when the body mutates them.
        // Composite params (e.g. sail SysState, ~10KB) stay
        // aliased: exact size can exceed the approx slot and
        // the copy smashes the frame (Nova tick-0 segfault);
        // callers pass temps for those in practice.
        // Ref params: arg ptr points at the referent, so the
        // local slot must hold that pointer value (aliasing
        // the arg ptr would deref the referent as a pointer).
        if matches!(aty, Ty::Ref(_) | Ty::RefMut(_)) && !is_fat_ref(aty) {
            let slot = alloc_local(builder, state, aty, shared.model)?;
            builder.ins().store(MemFlagsData::trusted(), *aptr, slot, 0);
            state.bind(aname.clone(), Local { ty: aty.clone(), addr: slot });
            continue;
        }
        let small = matches!(aty, Ty::Int(_) | Ty::Bool | Ty::Float(_));
        let copy = small && param_mutated(body, aname);
        if copy {
            let slot = alloc_local(builder, state, aty, shared.model)?;
            // Exact layout size when known: approx_size
            // truncates types it only guesses at
            // (Unknown/Opaque), corrupting pointer params.
            let len = size_of_ty(builder, shared, state, aty)?;
            emit_copy(builder, state, slot, *aptr, len)?;
            state.bind(aname.clone(), Local { ty: aty.clone(), addr: slot });
        } else {
            state.bind(aname.clone(), Local { ty: aty.clone(), addr: *aptr });
        }
    }
    Ok(())
}

fn load_layout(builder: &mut FunctionBuilder, shared: &Shared, state: &State, key: &str) -> Result<Value, String> {
    let idx = shared
        .layouts
        .get(key)
        .ok_or_else(|| format!("missing layout key `{key}`"))?;
    let off = (idx * 8) as i32;
    Ok(builder
        .ins()
        .load(types::I64, MemFlagsData::trusted(), state.desc, off))
}

fn size_of_ty(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &State,
    ty: &Ty,
) -> Result<Value, String> {
    if matches!(ty, Ty::Bits(_)) {
        return Ok(builder.ins().iconst(types::I64, 64));
    }
    if let Some((sz, _)) = ty.size_align_const() {
        Ok(builder.ins().iconst(types::I64, sz as i64))
    } else {
        let key = format!("ty.{}.size", ty.key());
        if shared.layouts.get(&key).is_some() {
            load_layout(builder, shared, state, &key)
        } else {
            Ok(builder.ins().iconst(types::I64, approx_size(ty, &shared.model) as i64))
        }
    }
}

fn align_of_ty(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &State,
    ty: &Ty,
) -> Result<Value, String> {
    if let Some((_, al)) = ty.size_align_const() {
        Ok(builder.ins().iconst(types::I64, al as i64))
    } else if matches!(ty, Ty::Bits(_)) {
        Ok(builder.ins().iconst(types::I64, 8))
    } else {
        let key = format!("ty.{}.align", ty.key());
        if shared.layouts.get(&key).is_some() {
            load_layout(builder, shared, state, &key)
        } else {
            Ok(builder.ins().iconst(types::I64, approx_align(ty, &shared.model) as i64))
        }
    }
}

fn tuple_offsets_dynamic(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &State,
    tys: &[Ty],
) -> Result<Vec<Value>, String> {
    // Prefer rustc's real tuple layout (fields may be reordered,
    // e.g. (u64, &[u8], usize) puts the slice first); fall back to
    // declaration order for synthetic tuples not in the plan.
    let tuple_ty = Ty::Tuple(tys.to_vec());
    let first_key = format!("ty.{}.f0.off", tuple_ty.key());
    if shared.layouts.get(&first_key).is_some() {
        let mut out = Vec::with_capacity(tys.len());
        for i in 0..tys.len() {
            let key = format!("ty.{}.f{i}.off", tuple_ty.key());
            out.push(load_layout(builder, shared, state, &key)?);
        }
        return Ok(out);
    }
    let mut off = builder.ins().iconst(types::I64, 0);
    let mut out = Vec::with_capacity(tys.len());
    for ty in tys {
        let al = align_of_ty(builder, shared, state, ty)?;
        let one = builder.ins().iconst(types::I64, 1);
        let al_minus_1 = builder.ins().isub(al, one);
        let sum = builder.ins().iadd(off, al_minus_1);
        let neg = builder.ins().ineg(al);
        let aligned = builder.ins().band(sum, neg);
        out.push(aligned);
        let sz = size_of_ty(builder, shared, state, ty)?;
        off = builder.ins().iadd(aligned, sz);
    }
    Ok(out)
}

fn declare_extern(
    module: &mut ObjectModule,
    shared: &mut Shared,
    name: &str,
    params: &[Type],
    returns: &[Type],
) -> Result<FuncId, String> {
    if let Some(id) = shared.externs.get(name) {
        return Ok(*id);
    }
    let sig = sysv_sig(params, returns);
    let id = module
        .declare_function(name, Linkage::Import, &sig)
        .map_err(|e| format!("declare {name}: {e}"))?;
    shared.externs.insert(name.to_string(), id);
    shared
        .extern_sigs
        .insert(name.to_string(), (params.to_vec(), returns.to_vec()));
    Ok(id)
}

fn call_extern(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    name: &str,
    params: &[Type],
    returns: &[Type],
    args: &[Value],
) -> Result<Vec<Value>, String> {
    // Pure-family functions are frontend-emitted synthetic
    // definitions, not stub shims: record the use so the
    // emit compiles the definition once (see
    // compile_one_pure). The call itself is an ordinary
    // cross-object call, like a helper call.
    if name.starts_with("__cl_bits_")
        || name.starts_with("__cl_i128_")
        || name.starts_with("__cl_u128_")
    {
        shared.pure_ops.insert(name.to_string());
    }
    let fid = declare_extern(module, shared, name, params, returns)?;
    let fref = module.declare_func_in_func(fid, builder.func);
    let call = builder.ins().call(fref, args);
    Ok(builder.inst_results(call).to_vec())
}

fn emit_cond_fault(
    builder: &mut FunctionBuilder,
    state: &mut State,
    cond_is_fault: Value,
    code: i32,
) {
    let fault_block = new_block(builder, state);
    let ok_block = new_block(builder, state);
    builder
        .ins()
        .brif(cond_is_fault, fault_block, &[], ok_block, &[]);
    switch_block(builder, state, fault_block);
    let c = builder.ins().iconst(types::I32, code as i64);
    builder.ins().return_(&[c]);
    state.terminated = true;
    switch_block(builder, state, ok_block);
}

fn emit_dynamic_fault(
    builder: &mut FunctionBuilder,
    state: &mut State,
    code: Value,
) {
    let zero = builder.ins().iconst(types::I32, 0);
    let is_err = builder.ins().icmp(IntCC::NotEqual, code, zero);
    let fault_block = new_block(builder, state);
    let ok_block = new_block(builder, state);
    builder
        .ins()
        .brif(is_err, fault_block, &[], ok_block, &[]);
    switch_block(builder, state, fault_block);
    builder.ins().return_(&[code]);
    state.terminated = true;
    switch_block(builder, state, ok_block);
}

thread_local! {
    /// Salt for the entry currently compiling on this
    /// thread (set by run_job_once from Job::fault_salt).
    static FAULT_SALT: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

fn current_fault_salt() -> u32 {
    FAULT_SALT.with(|c| c.get())
}

/// Test knob: force every unsalted dynamic fault code to
/// 1_000_000 so emit_object's collision auto-salt path is
/// exercised deterministically. Salted retries hash
/// normally. Cache keys and the stub manifest version
/// include this flag, so toggling it never reuses objects
/// compiled under the other mode.
pub(crate) fn fault_collision_test() -> bool {
    std::env::var_os("RATCHET_FRONTEND_FAULT_COLLISION_TEST").is_some()
}

fn cache_version_tag() -> String {
    if fault_collision_test() {
        format!("{CACHE_VERSION}-faulttest")
    } else {
        CACHE_VERSION.to_string()
    }
}

/// Allocate a dynamic fault code for `msg` in the entry
/// being compiled. The code is a pure function of the
/// entry identity, fault kind, and ordinal within the
/// entry: it does not depend on which other entries exist
/// or on compile order, so cached objects stay valid and
/// the fault table only gains/loses the edited entry's
/// arms. Codes live in [1_000_000, 2_000_000_000), clear
/// of the fixed standard codes. Distinct faults collide
/// only on a ~31-bit hash collision; emit_object detects
/// a same-code/different-message collision and fails
/// loudly instead of silently mapping to the wrong
/// message. emit_object auto-resolves a collision by
/// re-compiling only the colliding entries (all but the
/// lexicographically first fault identity) with a
/// deterministic nonzero salt mixed into this hash; every
/// other entry keeps its unsalted codes, so the fault
/// table stays exact and no other object changes.
fn alloc_fault(shared: &mut Shared, kind: &str, msg: String) -> i32 {
    let ordinal = if kind == "oob" {
        let o = shared.oob_ordinal;
        shared.oob_ordinal += 1;
        o
    } else {
        let o = shared.assert_ordinal;
        shared.assert_ordinal += 1;
        o
    };
    if shared.fault_salt == 0 && fault_collision_test() {
        shared.faults.push((1_000_000, msg));
        return 1_000_000;
    }
    let mut h = crate::hash::FastHasher::new();
    h.write_str("fault-v1");
    h.write_str(&shared.fault_identity);
    h.write_str(kind);
    h.write_u64(ordinal as u64);
    if shared.fault_salt != 0 {
        h.write_str("salt");
        h.write_u64(shared.fault_salt as u64);
    }
    let code = 1_000_000 + (h.finish() % 1_999_000_000) as i32;
    shared.faults.push((code, msg));
    code
}

fn free_guard(builder: &mut FunctionBuilder, module: &mut ObjectModule, shared: &mut Shared, guard: Value) -> Result<(), String> {
    let _ = call_extern(
        builder,
        module,
        shared,
        "ratchet_guard_free",
        &[types::I64],
        &[],
        &[guard],
    )?;
    Ok(())
}

fn free_temp_guards(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
) -> Result<(), String> {
    let guards: Vec<Value> = state.temp_guards.drain(..).collect();
    for g in guards {
        free_guard(builder, module, shared, g)?;
    }
    Ok(())
}

/// Inline memmove lowering (batch 2: no `__cl_copy` shim).
/// Constant lengths up to 256 bytes load every chunk into
/// SSA values before storing any of them, which is exact
/// memmove semantics at any overlap and keeps the common
/// small-aggregate copy loop-free. Dynamic lengths use one
/// directional word loop plus a byte tail: forward unless
/// `dst` lies strictly inside `(src, src + len)`, i.e.
/// forward iff `dst - src` (wrapping) >= `len` unsigned.
/// Chunked copies in the chosen direction are overlap-safe
/// at any gap: a chunk store never overwrites a chunk not
/// yet loaded.
fn emit_copy(
    builder: &mut FunctionBuilder,
    state: &mut State,
    dst: Value,
    src: Value,
    len: Value,
) -> Result<(), String> {
    use cranelift_codegen::ir::{InstructionData, Opcode, ValueDef};
    if let ValueDef::Result(inst, _) = builder.func.dfg.value_def(len) {
        if builder.func.dfg.insts[inst].opcode() == Opcode::Iconst {
            if let InstructionData::UnaryImm { imm, .. } = builder.func.dfg.insts[inst] {
                let n = i64::from(imm);
                if (0..=256).contains(&n) {
                    let n = n as usize;
                    let mut words = Vec::new();
                    let mut off = 0usize;
                    while off + 8 <= n {
                        words.push(builder.ins().load(
                            types::I64,
                            MemFlagsData::trusted(),
                            src,
                            off as i32,
                        ));
                        off += 8;
                    }
                    let mut tail = Vec::new();
                    while off < n {
                        tail.push(builder.ins().load(
                            types::I8,
                            MemFlagsData::trusted(),
                            src,
                            off as i32,
                        ));
                        off += 1;
                    }
                    for (i, w) in words.iter().enumerate() {
                        builder
                            .ins()
                            .store(MemFlagsData::trusted(), *w, dst, (i * 8) as i32);
                    }
                    let tail_start = n - tail.len();
                    for (i, b) in tail.iter().enumerate() {
                        builder.ins().store(
                            MemFlagsData::trusted(),
                            *b,
                            dst,
                            (tail_start + i) as i32,
                        );
                    }
                    return Ok(());
                }
            }
        }
    }
    let zero = builder.ins().iconst(types::I64, 0);
    let eight = builder.ins().iconst(types::I64, 8);
    let neg_eight = builder.ins().iconst(types::I64, -8);
    let one = builder.ins().iconst(types::I64, 1);
    let neg_one = builder.ins().iconst(types::I64, -1);
    let diff = builder.ins().isub(dst, src);
    let fwd = builder.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, diff, len);
    let step = builder.ins().select(fwd, eight, neg_eight);
    let step1 = builder.ins().select(fwd, one, neg_one);
    let pos0 = builder.ins().select(fwd, zero, len);
    let word_head = new_block(builder, state);
    builder.append_block_param(word_head, types::I64);
    builder.append_block_param(word_head, types::I64);
    let word_body = new_block(builder, state);
    let tail_head = new_block(builder, state);
    builder.append_block_param(tail_head, types::I64);
    builder.append_block_param(tail_head, types::I64);
    let tail_body = new_block(builder, state);
    let merge_block = new_block(builder, state);
    builder.ins().jump(
        word_head,
        &[BlockArg::Value(pos0), BlockArg::Value(len)],
    );
    state.terminated = true;

    switch_block(builder, state, word_head);
    let pos = builder.block_params(word_head)[0];
    let rem = builder.block_params(word_head)[1];
    let word_ok = builder.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, rem, eight);
    builder.ins().brif(
        word_ok,
        word_body,
        &[],
        tail_head,
        &[BlockArg::Value(pos), BlockArg::Value(rem)],
    );
    state.terminated = true;
    switch_block(builder, state, word_body);
    let pos2 = builder.ins().iadd(pos, step);
    let off = builder.ins().select(fwd, pos, pos2);
    let saddr = builder.ins().iadd(src, off);
    let daddr = builder.ins().iadd(dst, off);
    let w = builder.ins().load(types::I64, MemFlagsData::trusted(), saddr, 0);
    builder.ins().store(MemFlagsData::trusted(), w, daddr, 0);
    let rem2 = builder.ins().isub(rem, eight);
    builder.ins().jump(
        word_head,
        &[BlockArg::Value(pos2), BlockArg::Value(rem2)],
    );
    state.terminated = true;

    switch_block(builder, state, tail_head);
    let pos = builder.block_params(tail_head)[0];
    let rem = builder.block_params(tail_head)[1];
    let tail_ok = builder.ins().icmp(IntCC::NotEqual, rem, zero);
    builder.ins().brif(tail_ok, tail_body, &[], merge_block, &[]);
    state.terminated = true;
    switch_block(builder, state, tail_body);
    let pos2 = builder.ins().iadd(pos, step1);
    let off = builder.ins().select(fwd, pos, pos2);
    let saddr = builder.ins().iadd(src, off);
    let daddr = builder.ins().iadd(dst, off);
    let b = builder.ins().load(types::I8, MemFlagsData::trusted(), saddr, 0);
    builder.ins().store(MemFlagsData::trusted(), b, daddr, 0);
    let rem2 = builder.ins().isub(rem, one);
    builder.ins().jump(
        tail_head,
        &[BlockArg::Value(pos2), BlockArg::Value(rem2)],
    );
    state.terminated = true;

    switch_block(builder, state, merge_block);
    Ok(())
}


/// Inline zero fill (batch 4): constant lengths unroll,
/// dynamic lengths use a word loop + byte tail.
fn emit_zero(
    builder: &mut FunctionBuilder,
    state: &mut State,
    dst: Value,
    len: Value,
) -> Result<(), String> {
    use cranelift_codegen::ir::{InstructionData, Opcode, ValueDef};
    if let ValueDef::Result(inst, _) = builder.func.dfg.value_def(len) {
        if builder.func.dfg.insts[inst].opcode() == Opcode::Iconst {
            if let InstructionData::UnaryImm { imm, .. } = builder.func.dfg.insts[inst] {
                let n = i64::from(imm);
                if (0..=512).contains(&n) {
                    let n = n as usize;
                    let zero64 = builder.ins().iconst(types::I64, 0);
                    let mut off = 0usize;
                    while off + 8 <= n {
                        builder
                            .ins()
                            .store(MemFlagsData::trusted(), zero64, dst, off as i32);
                        off += 8;
                    }
                    if off < n {
                        let zero8 = builder.ins().iconst(types::I8, 0);
                        while off < n {
                            builder
                                .ins()
                                .store(MemFlagsData::trusted(), zero8, dst, off as i32);
                            off += 1;
                        }
                    }
                    return Ok(());
                }
            }
        }
    }
    let zero = builder.ins().iconst(types::I64, 0);
    let eight = builder.ins().iconst(types::I64, 8);
    let one = builder.ins().iconst(types::I64, 1);
    let word_head = new_block(builder, state);
    builder.append_block_param(word_head, types::I64);
    let word_body = new_block(builder, state);
    let tail_head = new_block(builder, state);
    builder.append_block_param(tail_head, types::I64);
    let tail_body = new_block(builder, state);
    let merge_block = new_block(builder, state);
    builder.ins().jump(word_head, &[BlockArg::Value(zero)]);
    state.terminated = true;
    switch_block(builder, state, word_head);
    let pos = builder.block_params(word_head)[0];
    let rem = builder.ins().isub(len, pos);
    let word_ok = builder.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, rem, eight);
    builder.ins().brif(word_ok, word_body, &[], tail_head, &[BlockArg::Value(pos)]);
    state.terminated = true;
    switch_block(builder, state, word_body);
    let daddr = builder.ins().iadd(dst, pos);
    builder.ins().store(MemFlagsData::trusted(), zero, daddr, 0);
    let pos2 = builder.ins().iadd(pos, eight);
    builder.ins().jump(word_head, &[BlockArg::Value(pos2)]);
    state.terminated = true;
    switch_block(builder, state, tail_head);
    let pos = builder.block_params(tail_head)[0];
    let tail_ok = builder.ins().icmp(IntCC::UnsignedLessThan, pos, len);
    builder.ins().brif(tail_ok, tail_body, &[], merge_block, &[]);
    state.terminated = true;
    switch_block(builder, state, tail_body);
    let daddr = builder.ins().iadd(dst, pos);
    let zero8 = builder.ins().iconst(types::I8, 0);
    builder.ins().store(MemFlagsData::trusted(), zero8, daddr, 0);
    let pos2 = builder.ins().iadd(pos, one);
    builder.ins().jump(tail_head, &[BlockArg::Value(pos2)]);
    state.terminated = true;
    switch_block(builder, state, merge_block);
    Ok(())
}

/// Canonical tagged-union tag load: u32 at offset 0,
/// zero-extended to i64.
fn load_tag(builder: &mut FunctionBuilder, addr: Value) -> Value {
    let t = builder.ins().load(types::I32, MemFlagsData::trusted(), addr, 0);
    builder.ins().uextend(types::I64, t)
}

/// Discriminant load: tag sign-extended from i32.
fn load_disc(builder: &mut FunctionBuilder, addr: Value) -> Value {
    let t = builder.ins().load(types::I32, MemFlagsData::trusted(), addr, 0);
    builder.ins().sextend(types::I64, t)
}

fn store_tag(builder: &mut FunctionBuilder, dst: Value, tag: Value) {
    let t = builder.ins().ireduce(types::I32, tag);
    builder.ins().store(MemFlagsData::trusted(), t, dst, 0);
}

/// Canonical variant layout (tag, field offsets) if covered.
fn enum_variant_layout(shared: &Shared, ety: &Ty, vname: &str) -> Option<(u64, Vec<u64>)> {
    let cl = shared.layouts.canonical.get(&ety.key())?;
    let v = cl.variants.iter().find(|v| v.name == vname)?;
    Some((v.tag, v.field_offsets.clone()))
}

/// Payload offset for an uncovered tagged union:
/// align_up(4, max field align across variants), computed
/// from descriptor aligns.
fn tagged_payload_off_dynamic(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &State,
    variant_field_tys: &[Vec<Ty>],
) -> Result<Value, String> {
    let mut max_al = builder.ins().iconst(types::I64, 4);
    for fields in variant_field_tys {
        for fty in fields {
            let al = align_of_ty(builder, shared, state, fty)?;
            let gt = builder.ins().icmp(IntCC::UnsignedGreaterThan, al, max_al);
            max_al = builder.ins().select(gt, al, max_al);
        }
    }
    let four = builder.ins().iconst(types::I64, 4);
    let one = builder.ins().iconst(types::I64, 1);
    let al_m1 = builder.ins().isub(max_al, one);
    let sum = builder.ins().iadd(four, al_m1);
    let neg = builder.ins().ineg(max_al);
    Ok(builder.ins().band(sum, neg))
}

/// All variants' field types for an enum type (substituted).
fn enum_all_variant_fields(shared: &Shared, ety: &Ty) -> Vec<(String, Vec<Ty>)> {
    let (ename, args) = match ety {
        Ty::Enum(n) => (n.clone(), Vec::new()),
        Ty::EnumInst(n, ts) => (n.clone(), ts.clone()),
        _ => return Vec::new(),
    };
    let Some(ed) = shared.model.enums.get(&ename) else {
        return Vec::new();
    };
    let mut map = FastMap::default();
    for (tp, arg) in ed.type_params.iter().zip(args.iter()) {
        map.insert(tp.clone(), arg.clone());
    }
    ed.variants
        .iter()
        .map(|v| {
            let fields = ed
                .variant_fields
                .get(v)
                .cloned()
                .unwrap_or_default()
                .iter()
                .map(|t| subst_ty_simple(t, &map))
                .collect();
            (v.clone(), fields)
        })
        .collect()
}

/// Inline enum construction (batch 4d): zero the value,
/// store the discriminant tag, copy fields to canonical
/// offsets. No layout shim import.
fn enum_make_inline(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &mut State,
    ety: &Ty,
    vname: &str,
    fields: &[Ty],
    ptrs: &[Value],
    out_addr: Value,
) -> Result<(), String> {
    let size = size_of_ty(builder, shared, state, ety)?;
    emit_zero(builder, state, out_addr, size)?;
    let tag_key = format!("ty.{}.v.{vname}.tag", ety.key());
    let tag = load_layout(builder, shared, state, &tag_key)?;
    store_tag(builder, out_addr, tag);
    if let Some((_, offsets)) = enum_variant_layout(shared, ety, vname) {
        for (i, fty) in fields.iter().enumerate() {
            let off = builder.ins().iconst(types::I64, offsets[i] as i64);
            let dst = builder.ins().iadd(out_addr, off);
            let len = size_of_ty(builder, shared, state, fty)?;
            emit_copy(builder, state, dst, ptrs[i], len)?;
        }
    } else {
        let all: Vec<Vec<Ty>> = enum_all_variant_fields(shared, ety)
            .into_iter()
            .map(|(_, f)| f)
            .collect();
        let payload_off = tagged_payload_off_dynamic(builder, shared, state, &all)?;
        let offsets = tuple_offsets_dynamic(builder, shared, state, fields)?;
        for (i, fty) in fields.iter().enumerate() {
            let off = builder.ins().iadd(payload_off, offsets[i]);
            let dst = builder.ins().iadd(out_addr, off);
            let len = size_of_ty(builder, shared, state, fty)?;
            emit_copy(builder, state, dst, ptrs[i], len)?;
        }
    }
    Ok(())
}


/// Variant field types of an Option/Result tagged union.
fn tagged_variant_tys(ty: &Ty) -> Vec<Vec<Ty>> {
    match ty {
        Ty::Option(e) => vec![Vec::new(), vec![(**e).clone()]],
        Ty::Result(ok, err) => vec![vec![(**ok).clone()], vec![(**err).clone()]],
        _ => Vec::new(),
    }
}

/// Canonical payload offset of an Option/Result: immediate
/// when covered, descriptor-align formula otherwise.
fn tagged_payload_off(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &State,
    ty: &Ty,
) -> Result<Value, String> {
    if let Some(cl) = shared.layouts.canonical.get(&ty.key()) {
        if let Some(v) = cl.variants.first() {
            return Ok(builder.ins().iconst(types::I64, v.payload_off as i64));
        }
    }
    tagged_payload_off_dynamic(builder, shared, state, &tagged_variant_tys(ty))
}

fn opt_is_some(builder: &mut FunctionBuilder, addr: Value) -> Value {
    let tag = load_tag(builder, addr);
    builder.ins().icmp_imm_s(IntCC::NotEqual, tag, 0)
}

fn res_is_ok(builder: &mut FunctionBuilder, addr: Value) -> Value {
    let tag = load_tag(builder, addr);
    builder.ins().icmp_imm_s(IntCC::Equal, tag, 0)
}

/// Inline Option/Result construction (batch 4e): zero the
/// value, store the tag (None/Ok = 0, Some/Err = 1), copy
/// the payload to the canonical offset.
fn tagged_make(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &mut State,
    ty: &Ty,
    tag: i64,
    payload: Option<(&Ty, Value)>,
    out: Value,
) -> Result<(), String> {
    let size = size_of_ty(builder, shared, state, ty)?;
    emit_zero(builder, state, out, size)?;
    let tag_v = builder.ins().iconst(types::I64, tag);
    store_tag(builder, out, tag_v);
    if let Some((pty, ptr)) = payload {
        if !matches!(pty, Ty::Unit) {
            let off = tagged_payload_off(builder, shared, state, ty)?;
            let dst = builder.ins().iadd(out, off);
            let len = size_of_ty(builder, shared, state, pty)?;
            emit_copy(builder, state, dst, ptr, len)?;
        }
    }
    Ok(())
}

/// Copy an Option/Result payload to `dst` only when the tag
/// matches `expected_tag`, preserving the old helper
/// semantics (output left untouched otherwise; callers read
/// it only under the matching condition).
fn tagged_payload_copy(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &mut State,
    ty: &Ty,
    src: Value,
    dst: Value,
    payload_ty: &Ty,
    expected_tag: i64,
) -> Result<(), String> {
    if matches!(payload_ty, Ty::Unit) {
        return Ok(());
    }
    let tag = load_tag(builder, src);
    let matches = builder.ins().icmp_imm_s(IntCC::Equal, tag, expected_tag);
    let copy_block = new_block(builder, state);
    let merge_block = new_block(builder, state);
    builder.ins().brif(matches, copy_block, &[], merge_block, &[]);
    state.terminated = true;
    switch_block(builder, state, copy_block);
    let off = tagged_payload_off(builder, shared, state, ty)?;
    let psrc = builder.ins().iadd(src, off);
    let len = size_of_ty(builder, shared, state, payload_ty)?;
    emit_copy(builder, state, dst, psrc, len)?;
    if !state.terminated {
        builder.ins().jump(merge_block, &[]);
        state.terminated = true;
    }
    switch_block(builder, state, merge_block);
    Ok(())
}

/// Inline `Option::or` / `Option::and`: whole-value copy of
/// the selected side.
fn opt_or_and(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &mut State,
    ty: &Ty,
    method: &str,
    a: Value,
    b: Value,
    out: Value,
) -> Result<(), String> {
    let is_some = opt_is_some(builder, a);
    let (some_src, none_src) = if method == "or" { (a, b) } else { (b, a) };
    let size = size_of_ty(builder, shared, state, ty)?;
    let some_block = new_block(builder, state);
    let none_block = new_block(builder, state);
    let merge_block = new_block(builder, state);
    builder.ins().brif(is_some, some_block, &[], none_block, &[]);
    state.terminated = true;
    switch_block(builder, state, some_block);
    emit_copy(builder, state, out, some_src, size)?;
    if !state.terminated {
        builder.ins().jump(merge_block, &[]);
        state.terminated = true;
    }
    switch_block(builder, state, none_block);
    emit_copy(builder, state, out, none_src, size)?;
    if !state.terminated {
        builder.ins().jump(merge_block, &[]);
        state.terminated = true;
    }
    switch_block(builder, state, merge_block);
    Ok(())
}

/// Inline `Option::unwrap_or`.
fn opt_unwrap_or_inline(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &mut State,
    ty: &Ty,
    elem: &Ty,
    opt: Value,
    default_ptr: Value,
    out: Value,
) -> Result<(), String> {
    if matches!(elem, Ty::Unit) {
        return Ok(());
    }
    let is_some = opt_is_some(builder, opt);
    let len = size_of_ty(builder, shared, state, elem)?;
    let some_block = new_block(builder, state);
    let none_block = new_block(builder, state);
    let merge_block = new_block(builder, state);
    builder.ins().brif(is_some, some_block, &[], none_block, &[]);
    state.terminated = true;
    switch_block(builder, state, some_block);
    let off = tagged_payload_off(builder, shared, state, ty)?;
    let psrc = builder.ins().iadd(opt, off);
    emit_copy(builder, state, out, psrc, len)?;
    if !state.terminated {
        builder.ins().jump(merge_block, &[]);
        state.terminated = true;
    }
    switch_block(builder, state, none_block);
    emit_copy(builder, state, out, default_ptr, len)?;
    if !state.terminated {
        builder.ins().jump(merge_block, &[]);
        state.terminated = true;
    }
    switch_block(builder, state, merge_block);
    Ok(())
}

/// Canonical slot flag address (batch 5a): payload at 0,
/// flag bytes at size(elem), size(elem)+1 (Pending valid/
/// consumed, Next valid, Poison init). The valid byte is
/// 1 = valid, 0 = invalid with stale payload retained,
/// 2 = invalid with no payload to trace (fresh/reset).
fn slot_flag_addr(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &State,
    elem: &Ty,
    addr: Value,
    idx: i64,
) -> Result<Value, String> {
    let size = size_of_ty(builder, shared, state, elem)?;
    let base = builder.ins().iadd(addr, size);
    Ok(if idx == 0 {
        base
    } else {
        builder.ins().iadd_imm_s(base, idx)
    })
}

fn load_flag_byte(builder: &mut FunctionBuilder, addr: Value) -> Value {
    builder.ins().load(types::I8, MemFlagsData::trusted(), addr, 0)
}

fn store_flag_byte(builder: &mut FunctionBuilder, addr: Value, v: i64) {
    let b = builder.ins().iconst(types::I8, v);
    builder.ins().store(MemFlagsData::trusted(), b, addr, 0);
}

/// Slot valid test: flag byte == 1 (0 stale-invalid and
/// 2 no-payload-invalid are both invalid).
fn slot_is_valid(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &State,
    elem: &Ty,
    addr: Value,
) -> Result<Value, String> {
    let fa = slot_flag_addr(builder, shared, state, elem, addr, 0)?;
    let b = load_flag_byte(builder, fa);
    Ok(builder.ins().icmp_imm_s(IntCC::Equal, b, 1))
}

/// Fresh slot/batch construction inline: zero the value
/// (payload/entry bytes are uninit in the typed value and
/// trace as x via the flag/written state, so zeroing is
/// unobservable), then set the valid byte to 2 for
/// Pending/Next. Poison init and batch len/written are
/// the zero already stored.
fn slot_new_inline(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &mut State,
    ty: &Ty,
    addr: Value,
) -> Result<(), String> {
    let size = size_of_ty(builder, shared, state, ty)?;
    emit_zero(builder, state, addr, size)?;
    let elem = match ty {
        Ty::Pending(e) | Ty::Next(e) => Some((**e).clone()),
        _ => None,
    };
    if let Some(elem) = elem {
        let fa = slot_flag_addr(builder, shared, state, &elem, addr, 0)?;
        store_flag_byte(builder, fa, 2);
    }
    Ok(())
}

fn batch_cap_value(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &State,
    ty: &Ty,
    len: &ArrayLen,
) -> Result<Value, String> {
    match len {
        ArrayLen::Const(n) => Ok(builder.ins().iconst(types::I64, *n as i64)),
        ArrayLen::Param(_) => {
            let key = format!("ty.{}.len", ty.key());
            load_layout(builder, shared, state, &key)
        }
    }
}

/// Canonical PendingBatch len offset:
/// align_up(cap * size(elem), 8); written follows at +8,
/// entries at 0.
fn batch_len_addr(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &State,
    ty: &Ty,
    elem: &Ty,
    len: &ArrayLen,
    addr: Value,
) -> Result<Value, String> {
    let cap = batch_cap_value(builder, shared, state, ty, len)?;
    let esize = size_of_ty(builder, shared, state, elem)?;
    let entries = builder.ins().imul(cap, esize);
    let seven = builder.ins().iconst(types::I64, 7);
    let sum = builder.ins().iadd(entries, seven);
    let neg8 = builder.ins().iconst(types::I64, -8);
    let off = builder.ins().band(sum, neg8);
    Ok(builder.ins().iadd(addr, off))
}

fn batch_len_value(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &State,
    ty: &Ty,
    elem: &Ty,
    len: &ArrayLen,
    addr: Value,
) -> Result<Value, String> {
    let la = batch_len_addr(builder, shared, state, ty, elem, len, addr)?;
    Ok(builder.ins().load(types::I64, MemFlagsData::trusted(), la, 0))
}

fn batch_entry_addr(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &State,
    elem: &Ty,
    addr: Value,
    idx: Value,
) -> Result<Value, String> {
    let esize = size_of_ty(builder, shared, state, elem)?;
    let off = builder.ins().imul(idx, esize);
    Ok(builder.ins().iadd(addr, off))
}

fn batch_clear_inline(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &State,
    ty: &Ty,
    elem: &Ty,
    len: &ArrayLen,
    addr: Value,
) -> Result<(), String> {
    // Entries retained stale for tracing; written unchanged.
    let la = batch_len_addr(builder, shared, state, ty, elem, len, addr)?;
    let zero = builder.ins().iconst(types::I64, 0);
    builder.ins().store(MemFlagsData::trusted(), zero, la, 0);
    Ok(())
}

fn batch_push_inline(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &mut State,
    ty: &Ty,
    elem: &Ty,
    len: &ArrayLen,
    addr: Value,
    payload: Value,
) -> Result<(), String> {
    let la = batch_len_addr(builder, shared, state, ty, elem, len, addr)?;
    let n = builder.ins().load(types::I64, MemFlagsData::trusted(), la, 0);
    let cap = batch_cap_value(builder, shared, state, ty, len)?;
    let full = builder.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, n, cap);
    emit_cond_fault(builder, state, full, FAULT_BATCH_FULL);
    let dst = batch_entry_addr(builder, shared, state, elem, addr, n)?;
    let esize = size_of_ty(builder, shared, state, elem)?;
    emit_copy(builder, state, dst, payload, esize)?;
    let n1 = builder.ins().iadd_imm_s(n, 1);
    builder.ins().store(MemFlagsData::trusted(), n1, la, 0);
    let wa = builder.ins().iadd_imm_s(la, 8);
    let written = builder.ins().load(types::I64, MemFlagsData::trusted(), wa, 0);
    let gt = builder.ins().icmp(IntCC::UnsignedGreaterThan, n1, written);
    let new_written = builder.ins().select(gt, n1, written);
    builder
        .ins()
        .store(MemFlagsData::trusted(), new_written, wa, 0);
    Ok(())
}

/// Drain inline: copy the live entries to `out`, zero len
/// (entries/written retained stale), return the count.
fn batch_drain_inline(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &mut State,
    ty: &Ty,
    elem: &Ty,
    len: &ArrayLen,
    addr: Value,
    out: Value,
) -> Result<Value, String> {
    let la = batch_len_addr(builder, shared, state, ty, elem, len, addr)?;
    let n = builder.ins().load(types::I64, MemFlagsData::trusted(), la, 0);
    let esize = size_of_ty(builder, shared, state, elem)?;
    let bytes = builder.ins().imul(n, esize);
    emit_copy(builder, state, out, addr, bytes)?;
    let zero = builder.ins().iconst(types::I64, 0);
    builder.ins().store(MemFlagsData::trusted(), zero, la, 0);
    Ok(n)
}

// ---- alloc family inline (batch 8a) ----
//
// Vec/String headers are the std layout {cap, ptr, len}
// (24/8, words at +0/+8/+16; verified against rustc) so compiled code interops
// with typed stub/driver values of the same type; the
// canonical descriptor records exactly these offsets.
// Growth/allocation goes through the fixed host import
// set `__cl_alloc(size, align) -> ptr`,
// `__cl_realloc(ptr, old_size, new_size, align) -> ptr`,
// `__cl_free(ptr, size, align)` (docs/FRONTEND_RUNTIME_EMIT.md
// import naming): native stub defines them over the std
// allocator, wasm hosts provide them over linear memory.
// Element drop glue is not run by clear/remove/clone
// paths: CL values are plain data (heap containers are
// leaked into the arena as today); a Vec whose element
// type is not plain data keeps the stub shim for clear.

fn heap_alloc(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    size: Value,
    align: Value,
) -> Result<Value, String> {
    let res = call_extern(
        builder,
        module,
        shared,
        "__cl_alloc",
        &[types::I64, types::I64],
        &[types::I64],
        &[size, align],
    )?;
    Ok(res[0])
}

fn heap_realloc(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    ptr: Value,
    old_size: Value,
    new_size: Value,
    align: Value,
) -> Result<Value, String> {
    let res = call_extern(
        builder,
        module,
        shared,
        "__cl_realloc",
        &[types::I64, types::I64, types::I64, types::I64],
        &[types::I64],
        &[ptr, old_size, new_size, align],
    )?;
    Ok(res[0])
}

fn load_word(builder: &mut FunctionBuilder, addr: Value, off: i32) -> Value {
    builder.ins().load(types::I64, MemFlagsData::trusted(), addr, off)
}

fn store_word(builder: &mut FunctionBuilder, v: Value, addr: Value, off: i32) {
    builder.ins().store(MemFlagsData::trusted(), v, addr, off);
}

/// Vec/String header words: cap +0, ptr +8, len +16.
fn vec_len_value(builder: &mut FunctionBuilder, addr: Value) -> Value {
    load_word(builder, addr, 16)
}

fn vec_data_value(builder: &mut FunctionBuilder, addr: Value) -> Value {
    load_word(builder, addr, 8)
}

fn vec_new_inline(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &State,
    elem: &Ty,
    out: Value,
) -> Result<(), String> {
    // Dangling non-null ptr = elem align (std NonNull::dangling);
    // cap 0, or usize::MAX for a ZST element (std reports
    // that capacity and push never grows).
    let align = align_of_ty(builder, shared, state, elem)?;
    let esize = size_of_ty(builder, shared, state, elem)?;
    let zero = builder.ins().iconst(types::I64, 0);
    let is_zst = builder.ins().icmp(IntCC::Equal, esize, zero);
    let max = builder.ins().iconst(types::I64, -1);
    let cap = builder.ins().select(is_zst, max, zero);
    store_word(builder, cap, out, 0);
    store_word(builder, align, out, 8);
    store_word(builder, zero, out, 16);
    Ok(())
}

/// Grow the buffer when len == cap: new cap is 4 elements
/// from empty (8 for 1-byte elements, matching std's
/// minimum allocation), else double. ZST vecs never reach
/// here (cap is usize::MAX).
fn vec_grow_if_full(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    elem: &Ty,
    addr: Value,
) -> Result<(), String> {
    let len = vec_len_value(builder, addr);
    let cap = load_word(builder, addr, 0);
    let full = builder.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, len, cap);
    let grow_block = new_block(builder, state);
    let done_block = new_block(builder, state);
    builder.ins().brif(full, grow_block, &[], done_block, &[]);
    state.terminated = true;
    switch_block(builder, state, grow_block);
    let esize = size_of_ty(builder, shared, state, elem)?;
    let ealign = align_of_ty(builder, shared, state, elem)?;
    let zero = builder.ins().iconst(types::I64, 0);
    let one = builder.ins().iconst(types::I64, 1);
    let four = builder.ins().iconst(types::I64, 4);
    let eight = builder.ins().iconst(types::I64, 8);
    let cap_zero = builder.ins().icmp(IntCC::Equal, cap, zero);
    let byte_elem = builder.ins().icmp(IntCC::Equal, esize, one);
    let min_cap = builder.ins().select(byte_elem, eight, four);
    let doubled = builder.ins().iadd(cap, cap);
    let new_cap = builder.ins().select(cap_zero, min_cap, doubled);
    let old_bytes = builder.ins().imul(cap, esize);
    let new_bytes = builder.ins().imul(new_cap, esize);
    let old_ptr = vec_data_value(builder, addr);
    let new_ptr = heap_realloc(builder, module, shared, old_ptr, old_bytes, new_bytes, ealign)?;
    store_word(builder, new_cap, addr, 0);
    store_word(builder, new_ptr, addr, 8);
    builder.ins().jump(done_block, &[]);
    state.terminated = true;
    switch_block(builder, state, done_block);
    Ok(())
}

fn vec_push_inline(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    elem: &Ty,
    addr: Value,
    payload: Value,
) -> Result<(), String> {
    vec_grow_if_full(builder, module, shared, state, elem, addr)?;
    let len = vec_len_value(builder, addr);
    let esize = size_of_ty(builder, shared, state, elem)?;
    let off = builder.ins().imul(len, esize);
    let data = vec_data_value(builder, addr);
    let dst = builder.ins().iadd(data, off);
    emit_copy(builder, state, dst, payload, esize)?;
    let len1 = builder.ins().iadd_imm_s(len, 1);
    store_word(builder, len1, addr, 16);
    Ok(())
}

fn vec_remove_inline(
    builder: &mut FunctionBuilder,
    shared: &mut Shared,
    state: &mut State,
    elem: &Ty,
    addr: Value,
    idx: Value,
    out: Value,
) -> Result<(), String> {
    let len = vec_len_value(builder, addr);
    let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
    let code = alloc_fault(
        shared,
        "vec_remove",
        "removal index (is out of bounds) should be < len".to_string(),
    );
    let not_in_bounds = builder.ins().icmp_imm_s(IntCC::Equal, in_bounds, 0);
    emit_cond_fault(builder, state, not_in_bounds, code);
    let esize = size_of_ty(builder, shared, state, elem)?;
    let data = vec_data_value(builder, addr);
    let off = builder.ins().imul(idx, esize);
    let src = builder.ins().iadd(data, off);
    emit_copy(builder, state, out, src, esize)?;
    // Shift the tail down by one element (memmove).
    let one = builder.ins().iconst(types::I64, 1);
    let tail_n = builder.ins().isub(len, idx);
    let tail_n = builder.ins().isub(tail_n, one);
    let tail_bytes = builder.ins().imul(tail_n, esize);
    let tail_src = builder.ins().iadd(src, esize);
    emit_copy(builder, state, src, tail_src, tail_bytes)?;
    let len1 = builder.ins().isub(len, one);
    store_word(builder, len1, addr, 16);
    Ok(())
}

/// `&Vec<T>`/`&String` -> fat pair {ptr, len} at `out`.
fn heap_as_slice_inline(builder: &mut FunctionBuilder, addr: Value, out: Value) {
    let ptr = vec_data_value(builder, addr);
    let len = vec_len_value(builder, addr);
    store_word(builder, ptr, out, 0);
    store_word(builder, len, out, 8);
}

fn string_from_str_inline(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    fat: Value,
    out: Value,
) -> Result<(), String> {
    let src = load_word(builder, fat, 0);
    let len = load_word(builder, fat, 8);
    let zero = builder.ins().iconst(types::I64, 0);
    let one = builder.ins().iconst(types::I64, 1);
    let is_empty = builder.ins().icmp(IntCC::Equal, len, zero);
    let alloc_size = builder.ins().select(is_empty, one, len);
    let ptr = heap_alloc(builder, module, shared, alloc_size, one)?;
    emit_copy(builder, state, ptr, src, len)?;
    store_word(builder, len, out, 0);
    store_word(builder, ptr, out, 8);
    store_word(builder, len, out, 16);
    Ok(())
}

fn box_new_inline(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    inner: &Ty,
    out: Value,
    payload: Value,
) -> Result<(), String> {
    let size = size_of_ty(builder, shared, state, inner)?;
    let align = align_of_ty(builder, shared, state, inner)?;
    let zero = builder.ins().iconst(types::I64, 0);
    let is_zst = builder.ins().icmp(IntCC::Equal, size, zero);
    let alloc_size = builder.ins().select(is_zst, align, size);
    let ptr = heap_alloc(builder, module, shared, alloc_size, align)?;
    emit_copy(builder, state, ptr, payload, size)?;
    store_word(builder, ptr, out, 0);
    Ok(())
}

/// Clone inline for the types codegen clones: Caller /
/// LatencyCaller / CompHandle copy the handle bytes and
/// bump the shared cell's strong count (RcInner strong
/// word at the cell pointer; a null cell — the invented
/// unbound handle in the wasm differential — is copied
/// without a bump). Vec/String deep-copy the buffer
/// (cap = len; element clone glue is not run, plain-data
/// elements only — the caller keeps the shim otherwise).
/// Returns false when the type keeps the stub shim.
fn clone_inline(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    ty: &Ty,
    src: Value,
    out: Value,
) -> Result<bool, String> {
    match ty {
        Ty::Caller(_, _) | Ty::LatencyCaller(_, _) => {
            let n = builder.ins().iconst(types::I64, 16);
            emit_copy(builder, state, out, src, n)?;
            let cell = load_word(builder, src, 0);
            refcount_bump(builder, state, cell);
            Ok(true)
        }
        Ty::CompHandle(_) => {
            let n = builder.ins().iconst(types::I64, 24);
            emit_copy(builder, state, out, src, n)?;
            let cell = load_word(builder, src, 16);
            refcount_bump(builder, state, cell);
            Ok(true)
        }
        Ty::Vec(elem) => {
            if !ty_is_plain_data(elem, &shared.model, 0) {
                return Ok(false);
            }
            let len = vec_len_value(builder, src);
            let esize = size_of_ty(builder, shared, state, elem)?;
            let ealign = align_of_ty(builder, shared, state, elem)?;
            let bytes = builder.ins().imul(len, esize);
            let zero = builder.ins().iconst(types::I64, 0);
            let is_empty = builder.ins().icmp(IntCC::Equal, bytes, zero);
            let alloc_size = builder.ins().select(is_empty, ealign, bytes);
            let ptr = heap_alloc(builder, module, shared, alloc_size, ealign)?;
            let data = vec_data_value(builder, src);
            emit_copy(builder, state, ptr, data, bytes)?;
            store_word(builder, len, out, 0);
            store_word(builder, ptr, out, 8);
            store_word(builder, len, out, 16);
            Ok(true)
        }
        Ty::String => {
            let len = vec_len_value(builder, src);
            let zero = builder.ins().iconst(types::I64, 0);
            let one = builder.ins().iconst(types::I64, 1);
            let is_empty = builder.ins().icmp(IntCC::Equal, len, zero);
            let alloc_size = builder.ins().select(is_empty, one, len);
            let ptr = heap_alloc(builder, module, shared, alloc_size, one)?;
            let data = vec_data_value(builder, src);
            emit_copy(builder, state, ptr, data, len)?;
            store_word(builder, len, out, 0);
            store_word(builder, ptr, out, 8);
            store_word(builder, len, out, 16);
            Ok(true)
        }
        Ty::VecDeque(elem) => {
            if !ty_is_plain_data(elem, &shared.model, 0) {
                return Ok(false);
            }
            // Clone through push_back growth (cap sequence
            // matches the typed Clone, which pushes in order).
            container_new_inline(builder, shared, state, elem, out)?;
            let len = load_word(builder, src, 16);
            let idx_ty = Ty::Int(IntTy::usize());
            let idx_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
            let zero = builder.ins().iconst(types::I64, 0);
            store_word(builder, zero, idx_addr, 0);
            let loop_b = new_block(builder, state);
            let body_b = new_block(builder, state);
            let done_b = new_block(builder, state);
            builder.ins().jump(loop_b, &[]);
            state.terminated = true;
            switch_block(builder, state, loop_b);
            let idx = load_word(builder, idx_addr, 0);
            let cond = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
            builder.ins().brif(cond, body_b, &[], done_b, &[]);
            state.terminated = true;
            switch_block(builder, state, body_b);
            let cap = load_word(builder, src, 0);
            let ptr = load_word(builder, src, 8);
            let head = load_word(builder, src, 24);
            let mask = builder.ins().iadd_imm_s(cap, -1);
            let ring = builder.ins().iadd(head, idx);
            let ring = builder.ins().band(ring, mask);
            let esize = size_of_ty(builder, shared, state, elem)?;
            let off = builder.ins().imul(ring, esize);
            let elem_ptr = builder.ins().iadd(ptr, off);
            vd_push_inline(builder, module, shared, state, elem, out, elem_ptr, false)?;
            let idx1 = builder.ins().iadd_imm_s(idx, 1);
            store_word(builder, idx1, idx_addr, 0);
            builder.ins().jump(loop_b, &[]);
            state.terminated = true;
            switch_block(builder, state, done_b);
            Ok(true)
        }
        Ty::HashMap(k, v) => {
            if !ty_is_plain_data(k, &shared.model, 0) || !ty_is_plain_data(v, &shared.model, 0) {
                return Ok(false);
            }
            // Verbatim table copy (typed Clone preserves
            // cap/tomb/slot order).
            let cap = load_word(builder, src, 0);
            let lay = hm_layout(builder, shared, state, k, v)?;
            let bytes = builder.ins().imul(cap, lay.stride);
            let zero = builder.ins().iconst(types::I64, 0);
            let is_empty = builder.ins().icmp(IntCC::Equal, bytes, zero);
            let alloc_size = builder.ins().select(is_empty, lay.align, bytes);
            let ptr = heap_alloc(builder, module, shared, alloc_size, lay.align)?;
            let data = load_word(builder, src, 8);
            emit_copy(builder, state, ptr, data, bytes)?;
            let n = builder.ins().iconst(types::I64, 32);
            emit_copy(builder, state, out, src, n)?;
            store_word(builder, ptr, out, 8);
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn refcount_bump(builder: &mut FunctionBuilder, state: &mut State, cell: Value) {
    let zero = builder.ins().iconst(types::I64, 0);
    let non_null = builder.ins().icmp(IntCC::NotEqual, cell, zero);
    let bump_block = new_block(builder, state);
    let done_block = new_block(builder, state);
    builder.ins().brif(non_null, bump_block, &[], done_block, &[]);
    state.terminated = true;
    switch_block(builder, state, bump_block);
    let strong = load_word(builder, cell, 0);
    let strong1 = builder.ins().iadd_imm_s(strong, 1);
    store_word(builder, strong1, cell, 0);
    builder.ins().jump(done_block, &[]);
    state.terminated = true;
    switch_block(builder, state, done_block);
}


// ---- canonical containers inline (batch 8b) ----
//
// ClVecDeque<T> / ClHashMap<K, V> (crates/ratchet/src/
// canon.rs) repr(C) headers {cap, ptr, len, head|tomb}
// (32/8). Ring/table algorithms mirror the typed types
// exactly: power-of-two cap, head index ring, linear
// probing from (hash | 2) & (cap - 1), stored hash word
// 0 = empty, 1 = tombstone, else hash | 2, FxHash-style
// ClHasher. Compiled hash/probe inline only for scalar
// keys (int/bool/char, replicating the Hash write_*
// sequence); other key types keep the stub shim, which
// now operates on the canonical table through the typed
// API, so tables stay interchangeable.

fn heap_free(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    ptr: Value,
    size: Value,
    align: Value,
) -> Result<(), String> {
    let _ = call_extern(
        builder,
        module,
        shared,
        "__cl_free",
        &[types::I64, types::I64, types::I64],
        &[],
        &[ptr, size, align],
    )?;
    Ok(())
}

/// Zeroed 32-byte container header with dangling ptr word.
fn container_new_inline(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &State,
    elem: &Ty,
    out: Value,
) -> Result<(), String> {
    let align = align_of_ty(builder, shared, state, elem)?;
    let zero = builder.ins().iconst(types::I64, 0);
    store_word(builder, zero, out, 0);
    store_word(builder, align, out, 8);
    store_word(builder, zero, out, 16);
    store_word(builder, zero, out, 24);
    Ok(())
}

fn vd_grow_if_full(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    elem: &Ty,
    addr: Value,
) -> Result<(), String> {
    let len = load_word(builder, addr, 16);
    let cap = load_word(builder, addr, 0);
    let full = builder.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, len, cap);
    let grow_block = new_block(builder, state);
    let done_block = new_block(builder, state);
    builder.ins().brif(full, grow_block, &[], done_block, &[]);
    state.terminated = true;
    switch_block(builder, state, grow_block);
    let esize = size_of_ty(builder, shared, state, elem)?;
    let ealign = align_of_ty(builder, shared, state, elem)?;
    let zero = builder.ins().iconst(types::I64, 0);
    let four = builder.ins().iconst(types::I64, 4);
    let cap_zero = builder.ins().icmp(IntCC::Equal, cap, zero);
    let doubled = builder.ins().iadd(cap, cap);
    let new_cap = builder.ins().select(cap_zero, four, doubled);
    let new_bytes = builder.ins().imul(new_cap, esize);
    let one = builder.ins().iconst(types::I64, 1);
    let bytes_zero = builder.ins().icmp(IntCC::Equal, new_bytes, zero);
    let alloc_bytes = builder.ins().select(bytes_zero, one, new_bytes);
    let new_ptr = heap_alloc(builder, module, shared, alloc_bytes, ealign)?;
    // Copy live elements in ring order to the new buffer.
    let old_ptr = load_word(builder, addr, 8);
    let head = load_word(builder, addr, 24);
    let mask = builder.ins().iadd_imm_s(cap, -1);
    let idx_ty = Ty::Int(IntTy::usize());
    let idx_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    store_word(builder, zero, idx_addr, 0);
    let loop_b = new_block(builder, state);
    let body_b = new_block(builder, state);
    let after_b = new_block(builder, state);
    builder.ins().jump(loop_b, &[]);
    state.terminated = true;
    switch_block(builder, state, loop_b);
    let idx = load_word(builder, idx_addr, 0);
    let cond = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
    builder.ins().brif(cond, body_b, &[], after_b, &[]);
    state.terminated = true;
    switch_block(builder, state, body_b);
    let ring = builder.ins().iadd(head, idx);
    let ring = builder.ins().band(ring, mask);
    let src_off = builder.ins().imul(ring, esize);
    let src = builder.ins().iadd(old_ptr, src_off);
    let dst_off = builder.ins().imul(idx, esize);
    let dst = builder.ins().iadd(new_ptr, dst_off);
    emit_copy(builder, state, dst, src, esize)?;
    let idx1 = builder.ins().iadd_imm_s(idx, 1);
    store_word(builder, idx1, idx_addr, 0);
    builder.ins().jump(loop_b, &[]);
    state.terminated = true;
    switch_block(builder, state, after_b);
    // Free the old buffer when there was one.
    let has_old = builder.ins().icmp(IntCC::NotEqual, cap, zero);
    let free_b = new_block(builder, state);
    let store_b = new_block(builder, state);
    builder.ins().brif(has_old, free_b, &[], store_b, &[]);
    state.terminated = true;
    switch_block(builder, state, free_b);
    let old_bytes = builder.ins().imul(cap, esize);
    heap_free(builder, module, shared, old_ptr, old_bytes, ealign)?;
    builder.ins().jump(store_b, &[]);
    state.terminated = true;
    switch_block(builder, state, store_b);
    store_word(builder, new_cap, addr, 0);
    store_word(builder, new_ptr, addr, 8);
    store_word(builder, zero, addr, 24);
    builder.ins().jump(done_block, &[]);
    state.terminated = true;
    switch_block(builder, state, done_block);
    Ok(())
}

fn vd_push_inline(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    elem: &Ty,
    addr: Value,
    payload: Value,
    front: bool,
) -> Result<(), String> {
    vd_grow_if_full(builder, module, shared, state, elem, addr)?;
    let cap = load_word(builder, addr, 0);
    let ptr = load_word(builder, addr, 8);
    let len = load_word(builder, addr, 16);
    let head = load_word(builder, addr, 24);
    let mask = builder.ins().iadd_imm_s(cap, -1);
    let esize = size_of_ty(builder, shared, state, elem)?;
    let ring = if front {
        let h = builder.ins().iadd_imm_s(head, -1);
        let h = builder.ins().band(h, mask);
        store_word(builder, h, addr, 24);
        h
    } else {
        let r = builder.ins().iadd(head, len);
        builder.ins().band(r, mask)
    };
    let off = builder.ins().imul(ring, esize);
    let dst = builder.ins().iadd(ptr, off);
    emit_copy(builder, state, dst, payload, esize)?;
    let len1 = builder.ins().iadd_imm_s(len, 1);
    store_word(builder, len1, addr, 16);
    Ok(())
}

/// Option<T> out: tag u32 at +0, payload at
/// align_up(4, elem_align) (canonical ClOpt layout).
fn opt_payload_off(builder: &mut FunctionBuilder, shared: &Shared, state: &State, elem: &Ty) -> Result<Value, String> {
    let ealign = align_of_ty(builder, shared, state, elem)?;
    let four = builder.ins().iconst(types::I64, 4);
    let gt = builder.ins().icmp(IntCC::UnsignedGreaterThan, ealign, four);
    Ok(builder.ins().select(gt, ealign, four))
}

fn vd_pop_front_inline(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &mut State,
    elem: &Ty,
    addr: Value,
    out: Value,
) -> Result<(), String> {
    let len = load_word(builder, addr, 16);
    let zero = builder.ins().iconst(types::I64, 0);
    let empty = builder.ins().icmp(IntCC::Equal, len, zero);
    let none_b = new_block(builder, state);
    let some_b = new_block(builder, state);
    let done_b = new_block(builder, state);
    builder.ins().brif(empty, none_b, &[], some_b, &[]);
    state.terminated = true;
    switch_block(builder, state, none_b);
    let tag0 = builder.ins().iconst(types::I32, 0);
    builder.ins().store(MemFlagsData::trusted(), tag0, out, 0);
    builder.ins().jump(done_b, &[]);
    state.terminated = true;
    switch_block(builder, state, some_b);
    let cap = load_word(builder, addr, 0);
    let ptr = load_word(builder, addr, 8);
    let head = load_word(builder, addr, 24);
    let esize = size_of_ty(builder, shared, state, elem)?;
    let off = builder.ins().imul(head, esize);
    let src = builder.ins().iadd(ptr, off);
    let poff = opt_payload_off(builder, shared, state, elem)?;
    let dst = builder.ins().iadd(out, poff);
    emit_copy(builder, state, dst, src, esize)?;
    let tag1 = builder.ins().iconst(types::I32, 1);
    builder.ins().store(MemFlagsData::trusted(), tag1, out, 0);
    let mask = builder.ins().iadd_imm_s(cap, -1);
    let head1 = builder.ins().iadd_imm_s(head, 1);
    let head1 = builder.ins().band(head1, mask);
    store_word(builder, head1, addr, 24);
    let len1 = builder.ins().iadd_imm_s(len, -1);
    store_word(builder, len1, addr, 16);
    builder.ins().jump(done_b, &[]);
    state.terminated = true;
    switch_block(builder, state, done_b);
    Ok(())
}

/// Option<&T> out (front): payload is the element pointer.
fn vd_front_inline(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &mut State,
    elem: &Ty,
    addr: Value,
    out: Value,
) -> Result<(), String> {
    let len = load_word(builder, addr, 16);
    let zero = builder.ins().iconst(types::I64, 0);
    let empty = builder.ins().icmp(IntCC::Equal, len, zero);
    let none_b = new_block(builder, state);
    let some_b = new_block(builder, state);
    let done_b = new_block(builder, state);
    builder.ins().brif(empty, none_b, &[], some_b, &[]);
    state.terminated = true;
    switch_block(builder, state, none_b);
    let tag0 = builder.ins().iconst(types::I32, 0);
    builder.ins().store(MemFlagsData::trusted(), tag0, out, 0);
    builder.ins().jump(done_b, &[]);
    state.terminated = true;
    switch_block(builder, state, some_b);
    let ptr = load_word(builder, addr, 8);
    let head = load_word(builder, addr, 24);
    let esize = size_of_ty(builder, shared, state, elem)?;
    let off = builder.ins().imul(head, esize);
    let elem_ptr = builder.ins().iadd(ptr, off);
    store_word(builder, elem_ptr, out, 8);
    let tag1 = builder.ins().iconst(types::I32, 1);
    builder.ins().store(MemFlagsData::trusted(), tag1, out, 0);
    let _ = shared;
    let _ = state;
    builder.ins().jump(done_b, &[]);
    state.terminated = true;
    switch_block(builder, state, done_b);
    Ok(())
}

/// Scalar key hash replicating ClHasher + the std Hash
/// write_* sequence for int/bool/char keys. None for
/// other key types (shim fallback).
fn scalar_key_hash(builder: &mut FunctionBuilder, key_ty: &Ty, key_ptr: Value) -> Option<Value> {
    let word = match key_ty {
        Ty::Bool => {
            let v = builder.ins().load(types::I8, MemFlagsData::trusted(), key_ptr, 0);
            builder.ins().uextend(types::I64, v)
        }
        Ty::Int(i) => {
            let bits = i.bits;
            if bits >= 64 {
                builder.ins().load(types::I64, MemFlagsData::trusted(), key_ptr, 0)
            } else {
                let ty = match bits {
                    8 => types::I8,
                    16 => types::I16,
                    _ => types::I32,
                };
                let v = builder.ins().load(ty, MemFlagsData::trusted(), key_ptr, 0);
                if i.signed {
                    builder.ins().sextend(types::I64, v)
                } else {
                    builder.ins().uextend(types::I64, v)
                }
            }
        }
        _ => return None,
    };
    // h = (0.rotate_left(5) ^ word) * SEED
    let seed = builder.ins().iconst(types::I64, 0x517c_c1b7_2722_0a95u64 as i64);
    Some(builder.ins().imul(word, seed))
}

fn scalar_key_eq(builder: &mut FunctionBuilder, key_ty: &Ty, a: Value, b: Value) -> Option<Value> {
    let (ty, _bits) = match key_ty {
        Ty::Bool => (types::I8, 8),
        Ty::Int(i) => (
            match i.bits {
                8 => types::I8,
                16 => types::I16,
                32 => types::I32,
                _ => types::I64,
            },
            i.bits,
        ),
        _ => return None,
    };
    let va = builder.ins().load(ty, MemFlagsData::trusted(), a, 0);
    let vb = builder.ins().load(ty, MemFlagsData::trusted(), b, 0);
    Some(builder.ins().icmp(IntCC::Equal, va, vb))
}

struct HmLayout {
    stride: Value,
    koff: Value,
    voff: Value,
    align: Value,
}

fn align_up_val(builder: &mut FunctionBuilder, x: Value, a: Value) -> Value {
    let one = builder.ins().iconst(types::I64, 1);
    let am1 = builder.ins().isub(a, one);
    let y = builder.ins().iadd(x, am1);
    let not_am1 = builder.ins().bnot(am1);
    builder.ins().band(y, not_am1)
}

/// Entry slot layout: {hash u64, key, val} repr(C).
fn hm_layout(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &State,
    key_ty: &Ty,
    val_ty: &Ty,
) -> Result<HmLayout, String> {
    let ksize = size_of_ty(builder, shared, state, key_ty)?;
    let kalign = align_of_ty(builder, shared, state, key_ty)?;
    let vsize = size_of_ty(builder, shared, state, val_ty)?;
    let valign = align_of_ty(builder, shared, state, val_ty)?;
    let eight = builder.ins().iconst(types::I64, 8);
    let koff = align_up_val(builder, eight, kalign);
    let kend = builder.ins().iadd(koff, ksize);
    let voff = align_up_val(builder, kend, valign);
    let vend = builder.ins().iadd(voff, vsize);
    let ka_gt = builder.ins().icmp(IntCC::UnsignedGreaterThan, kalign, eight);
    let align1 = builder.ins().select(ka_gt, kalign, eight);
    let va_gt = builder.ins().icmp(IntCC::UnsignedGreaterThan, valign, align1);
    let align = builder.ins().select(va_gt, valign, align1);
    let stride = align_up_val(builder, vend, align);
    Ok(HmLayout { stride, koff, voff, align })
}

/// Probe the table at `addr` (cap > 0) for a scalar key.
/// Returns (found 0/1, slot address): the matching slot,
/// or the first reusable (tombstone/empty) slot.
fn hm_probe_inline(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &mut State,
    key_ty: &Ty,
    val_ty: &Ty,
    addr: Value,
    key_ptr: Value,
    stored: Value,
) -> Result<(Value, Value), String> {
    let lay = hm_layout(builder, shared, state, key_ty, val_ty)?;
    let cap = load_word(builder, addr, 0);
    let ptr = load_word(builder, addr, 8);
    let mask = builder.ins().iadd_imm_s(cap, -1);
    let start = builder.ins().band(stored, mask);
    let idx_ty = Ty::Int(IntTy::usize());
    let i_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let reuse_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let found_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let slot_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let zero = builder.ins().iconst(types::I64, 0);
    let neg1 = builder.ins().iconst(types::I64, -1);
    store_word(builder, start, i_addr, 0);
    store_word(builder, neg1, reuse_addr, 0);
    store_word(builder, zero, found_addr, 0);
    let loop_b = new_block(builder, state);
    let check_b = new_block(builder, state);
    let tomb_b = new_block(builder, state);
    let match_b = new_block(builder, state);
    let next_b = new_block(builder, state);
    let done_b = new_block(builder, state);
    builder.ins().jump(loop_b, &[]);
    state.terminated = true;
    switch_block(builder, state, loop_b);
    let i = load_word(builder, i_addr, 0);
    let off = builder.ins().imul(i, lay.stride);
    let slot = builder.ins().iadd(ptr, off);
    store_word(builder, slot, slot_addr, 0);
    let h = load_word(builder, slot, 0);
    let is_empty = builder.ins().icmp(IntCC::Equal, h, zero);
    builder.ins().brif(is_empty, done_b, &[], check_b, &[]);
    state.terminated = true;
    switch_block(builder, state, check_b);
    let one = builder.ins().iconst(types::I64, 1);
    let is_tomb = builder.ins().icmp(IntCC::Equal, h, one);
    builder.ins().brif(is_tomb, tomb_b, &[], match_b, &[]);
    state.terminated = true;
    switch_block(builder, state, tomb_b);
    let reuse = load_word(builder, reuse_addr, 0);
    let no_reuse = builder.ins().icmp(IntCC::Equal, reuse, neg1);
    let reuse_slot = builder.ins().select(no_reuse, slot, reuse);
    store_word(builder, reuse_slot, reuse_addr, 0);
    builder.ins().jump(next_b, &[]);
    state.terminated = true;
    switch_block(builder, state, match_b);
    let same_hash = builder.ins().icmp(IntCC::Equal, h, stored);
    let key_at = builder.ins().iadd(slot, lay.koff);
    let same_key = scalar_key_eq(builder, key_ty, key_at, key_ptr)
        .ok_or("hashmap probe: non-scalar key")?;
    let hit = builder.ins().band(same_hash, same_key);
    let hit_b = new_block(builder, state);
    builder.ins().brif(hit, hit_b, &[], next_b, &[]);
    state.terminated = true;
    switch_block(builder, state, hit_b);
    store_word(builder, one, found_addr, 0);
    builder.ins().jump(done_b, &[]);
    state.terminated = true;
    switch_block(builder, state, next_b);
    let i1 = builder.ins().iadd_imm_s(i, 1);
    let i1 = builder.ins().band(i1, mask);
    store_word(builder, i1, i_addr, 0);
    builder.ins().jump(loop_b, &[]);
    state.terminated = true;
    switch_block(builder, state, done_b);
    let found = load_word(builder, found_addr, 0);
    let slot = load_word(builder, slot_addr, 0);
    let reuse = load_word(builder, reuse_addr, 0);
    let has_reuse = builder.ins().icmp(IntCC::NotEqual, reuse, neg1);
    let not_found = builder.ins().icmp(IntCC::Equal, found, zero);
    let use_reuse = builder.ins().band(has_reuse, not_found);
    let result_slot = builder.ins().select(use_reuse, reuse, slot);
    Ok((found, result_slot))
}

/// Grow/rehash when (len + tomb + 1) * 2 > cap, mirroring
/// ClHashMap::grow_for_insert.
fn hm_grow_for_insert(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    key_ty: &Ty,
    val_ty: &Ty,
    addr: Value,
) -> Result<(), String> {
    let cap = load_word(builder, addr, 0);
    let len = load_word(builder, addr, 16);
    let tomb = load_word(builder, addr, 24);
    let used1 = builder.ins().iadd(len, tomb);
    let used1 = builder.ins().iadd_imm_s(used1, 1);
    let used2 = builder.ins().iadd(used1, used1);
    let need = builder.ins().icmp(IntCC::UnsignedGreaterThan, used2, cap);
    let grow_b = new_block(builder, state);
    let done_b = new_block(builder, state);
    builder.ins().brif(need, grow_b, &[], done_b, &[]);
    state.terminated = true;
    switch_block(builder, state, grow_b);
    let zero = builder.ins().iconst(types::I64, 0);
    let eight = builder.ins().iconst(types::I64, 8);
    let len1 = builder.ins().iadd_imm_s(len, 1);
    let len2 = builder.ins().iadd(len1, len1);
    let must_double = builder.ins().icmp(IntCC::UnsignedGreaterThan, len2, cap);
    let cap_zero = builder.ins().icmp(IntCC::Equal, cap, zero);
    let doubled = builder.ins().iadd(cap, cap);
    let grown = builder.ins().select(cap_zero, eight, doubled);
    let new_cap = builder.ins().select(must_double, grown, cap);
    let lay = hm_layout(builder, shared, state, key_ty, val_ty)?;
    let new_bytes = builder.ins().imul(new_cap, lay.stride);
    let new_ptr = heap_alloc(builder, module, shared, new_bytes, lay.align)?;
    emit_zero(builder, state, new_ptr, new_bytes)?;
    let old_ptr = load_word(builder, addr, 8);
    // Install the new table first (len unchanged), then
    // move live entries by probing it.
    store_word(builder, new_cap, addr, 0);
    store_word(builder, new_ptr, addr, 8);
    store_word(builder, zero, addr, 24);
    let idx_ty = Ty::Int(IntTy::usize());
    let i_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    store_word(builder, zero, i_addr, 0);
    let loop_b = new_block(builder, state);
    let body_b = new_block(builder, state);
    let next_b = new_block(builder, state);
    let after_b = new_block(builder, state);
    builder.ins().jump(loop_b, &[]);
    state.terminated = true;
    switch_block(builder, state, loop_b);
    let i = load_word(builder, i_addr, 0);
    let cond = builder.ins().icmp(IntCC::UnsignedLessThan, i, cap);
    builder.ins().brif(cond, body_b, &[], after_b, &[]);
    state.terminated = true;
    switch_block(builder, state, body_b);
    let off = builder.ins().imul(i, lay.stride);
    let slot = builder.ins().iadd(old_ptr, off);
    let h = load_word(builder, slot, 0);
    let one = builder.ins().iconst(types::I64, 1);
    let live = builder.ins().icmp(IntCC::UnsignedGreaterThan, h, one);
    let move_b = new_block(builder, state);
    builder.ins().brif(live, move_b, &[], next_b, &[]);
    state.terminated = true;
    switch_block(builder, state, move_b);
    let key_at = builder.ins().iadd(slot, lay.koff);
    let (_found, dst) = hm_probe_inline(builder, shared, state, key_ty, val_ty, addr, key_at, h)?;
    emit_copy(builder, state, dst, slot, lay.stride)?;
    builder.ins().jump(next_b, &[]);
    state.terminated = true;
    switch_block(builder, state, next_b);
    let i = load_word(builder, i_addr, 0);
    let i1 = builder.ins().iadd_imm_s(i, 1);
    store_word(builder, i1, i_addr, 0);
    builder.ins().jump(loop_b, &[]);
    state.terminated = true;
    switch_block(builder, state, after_b);
    let has_old = builder.ins().icmp(IntCC::NotEqual, cap, zero);
    let free_b = new_block(builder, state);
    builder.ins().brif(has_old, free_b, &[], done_b, &[]);
    state.terminated = true;
    switch_block(builder, state, free_b);
    let old_bytes = builder.ins().imul(cap, lay.stride);
    heap_free(builder, module, shared, old_ptr, old_bytes, lay.align)?;
    builder.ins().jump(done_b, &[]);
    state.terminated = true;
    switch_block(builder, state, done_b);
    Ok(())
}

/// Insert into a probed vacant slot: writes hash/key/val,
/// fixes len/tomb. `slot` from hm_probe_inline after grow.
fn hm_write_slot(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &mut State,
    key_ty: &Ty,
    val_ty: &Ty,
    addr: Value,
    slot: Value,
    stored: Value,
    key_ptr: Value,
    val_ptr: Value,
) -> Result<(), String> {
    let lay = hm_layout(builder, shared, state, key_ty, val_ty)?;
    let h = load_word(builder, slot, 0);
    let one = builder.ins().iconst(types::I64, 1);
    let was_tomb = builder.ins().icmp(IntCC::Equal, h, one);
    let tomb = load_word(builder, addr, 24);
    let tomb1 = builder.ins().isub(tomb, one);
    let new_tomb = builder.ins().select(was_tomb, tomb1, tomb);
    store_word(builder, new_tomb, addr, 24);
    store_word(builder, stored, slot, 0);
    let ksize = size_of_ty(builder, shared, state, key_ty)?;
    let key_at = builder.ins().iadd(slot, lay.koff);
    emit_copy(builder, state, key_at, key_ptr, ksize)?;
    let vsize = size_of_ty(builder, shared, state, val_ty)?;
    let val_at = builder.ins().iadd(slot, lay.voff);
    emit_copy(builder, state, val_at, val_ptr, vsize)?;
    let len = load_word(builder, addr, 16);
    let len1 = builder.ins().iadd_imm_s(len, 1);
    store_word(builder, len1, addr, 16);
    Ok(())
}

/// Materialize a `&'static str` fat pair {ptr, len} for a
/// literal text (bytes in a local data object), returning
/// the fat slot address. Same representation as the
/// string-literal lowering in `lower_lit`.
fn str_lit_fat(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    text: &str,
) -> Result<Value, String> {
    let bytes = text.as_bytes();
    let name = format!(
        "__cl_strlit_{:016x}_{}",
        crate::hash::fast_hash_str(text),
        shared.str_lit_counter
    );
    shared.str_lit_counter += 1;
    let data_id = module
        .declare_data(&name, Linkage::Local, false, false)
        .map_err(|e| format!("declare str literal data: {e}"))?;
    let mut desc = DataDescription::new();
    let mut init = bytes.to_vec();
    if init.is_empty() {
        init.push(0);
    }
    desc.define(init.into_boxed_slice());
    desc.set_align(1);
    module
        .define_data(data_id, &desc)
        .map_err(|e| format!("define str literal data: {e}"))?;
    shared.data_decls.push((
        data_id.as_u32(),
        name.clone(),
        if bytes.is_empty() { vec![0] } else { bytes.to_vec() },
    ));
    let gv = module.declare_data_in_func(data_id, builder.func);
    let data_ptr = builder.ins().symbol_value(types::I64, gv);
    let fat = alloc_local(builder, state, &Ty::Str, shared.model)?;
    store_word(builder, data_ptr, fat, 0);
    let len = builder.ins().iconst(types::I64, bytes.len() as i64);
    store_word(builder, len, fat, 8);
    Ok(fat)
}

fn load_scalar(builder: &mut FunctionBuilder, val: &Val) -> Result<Value, String> {
    match &val.kind {
        ValKind::Scalar(v) => Ok(*v),
        ValKind::Addr(addr) => {
            let ty = cl_type(&val.ty)?;
            Ok(builder
                .ins()
                .load(ty, MemFlagsData::trusted(), *addr, 0))
        }
        _ => Err(format!("expected scalar value, got {}", val.ty.key())),
    }
}

fn store_scalar(builder: &mut FunctionBuilder, val: &Val, addr: Value) -> Result<(), String> {
    let v = load_scalar(builder, val)?;
    let ty = cl_type(&val.ty)?;
    builder.ins().store(MemFlagsData::trusted(), v, addr, 0);
    let _ = ty;
    Ok(())
}

fn coerce_val(builder: &mut FunctionBuilder, val: &Val, target: &Ty) -> Result<Val, String> {
    if val.ty == *target {
        return Ok(val.clone());
    }
    match (&val.ty, target) {
        (Ty::Bool, Ty::Int(dst)) => {
            let s = load_scalar(builder, val)?;
            let r = if dst.bits > 8 {
                builder.ins().uextend(cl_type(target)?, s)
            } else {
                s
            };
            Ok(Val { ty: target.clone(), kind: ValKind::Scalar(r) })
        }
        (Ty::Int(src), Ty::Int(dst)) => {
            let s = load_scalar(builder, val)?;
            let r = if dst.bits < src.bits {
                builder.ins().ireduce(cl_type(target)?, s)
            } else if dst.bits > src.bits {
                if src.signed {
                    builder.ins().sextend(cl_type(target)?, s)
                } else {
                    builder.ins().uextend(cl_type(target)?, s)
                }
            } else {
                s
            };
            Ok(Val { ty: target.clone(), kind: ValKind::Scalar(r) })
        }
        (Ty::Int(src), Ty::Float(_)) => {
            let s = load_scalar(builder, val)?;
            let r = if src.signed {
                builder.ins().fcvt_from_sint(cl_type(target)?, s)
            } else {
                builder.ins().fcvt_from_uint(cl_type(target)?, s)
            };
            Ok(Val { ty: target.clone(), kind: ValKind::Scalar(r) })
        }
        (Ty::Float(_), Ty::Int(dst)) => {
            let s = load_scalar(builder, val)?;
            let r = if dst.signed {
                builder.ins().fcvt_to_sint(cl_type(target)?, s)
            } else {
                builder.ins().fcvt_to_uint(cl_type(target)?, s)
            };
            Ok(Val { ty: target.clone(), kind: ValKind::Scalar(r) })
        }
        (Ty::Float(src), Ty::Float(dst)) => {
            let s = load_scalar(builder, val)?;
            let r = if dst < src {
                builder.ins().fdemote(cl_type(target)?, s)
            } else {
                builder.ins().fpromote(cl_type(target)?, s)
            };
            Ok(Val { ty: target.clone(), kind: ValKind::Scalar(r) })
        }
        _ => Ok(val.clone()),
    }
}

/// True for fat-pointer reference types (`&[T]`, `&str`, and
/// their `&mut` forms). A fat reference value is represented
/// as `ValKind::Addr(fat_slot)` where the slot holds the
/// (data_ptr, len) pair -- the same layout rustc uses -- so
/// every consumer (frontend callee, rustc shim, store) reads
/// the pair from the slot. Thin references are instead
/// `Addr(pointee)`.
fn is_fat_ref(ty: &Ty) -> bool {
    // Ty::Str is the canonical &str type (see types.rs).
    matches!(ty, Ty::Str)
        || matches!(ty, Ty::Ref(inner) | Ty::RefMut(inner)
            if matches!(inner.as_ref(), Ty::Slice(_) | Ty::Str))
}

/// coerce_val plus reference coercions that change the
/// representation and must materialize a fat pointer:
/// - `&[T; N]` / `[T; N]` where `&[T]` is expected
///   ({data, N}; without this the callee reads the array's
///   first words as (ptr, len) -- silent corruption).
/// - `&String` / `&mut String` where `&str` / `&mut str` is
///   expected, and `&Vec<T>` / `&mut Vec<T>` where `&[T]` /
///   `&mut [T]` is expected (deref coercion via std shim;
///   the heap layout is rustc's, not ours to guess).
/// - `&&str` / `&&[T]` where `&str` / `&[T]` is expected
///   (the value already points at the fat slot; retype).
/// - `&mut str` / `&mut [T]` where the shared form is
///   expected (retype; same slot).
fn coerce_val_state(
    builder: &mut FunctionBuilder,
    _module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    val: &Val,
    target: &Ty,
) -> Result<Val, String> {
    let (tinner_owned, target_mut) = match target {
        Ty::Str => (Ty::Str, false),
        Ty::Ref(i) => ((**i).clone(), false),
        Ty::RefMut(i) => ((**i).clone(), true),
        _ => return coerce_val(builder, val, target),
    };
    let tinner = &tinner_owned;
    if !matches!(tinner, Ty::Slice(_) | Ty::Str) {
        return coerce_val(builder, val, target);
    }
    // Already the target fat type, or &mut -> & reborrow.
    if is_fat_ref(&val.ty) {
        let vinner = match &val.ty {
            Ty::Str => &Ty::Str,
            Ty::Ref(i) | Ty::RefMut(i) => i.as_ref(),
            _ => unreachable!(),
        };
        if vinner == tinner && (!target_mut || matches!(val.ty, Ty::RefMut(_))) {
            return Ok(Val { ty: target.clone(), kind: val.kind.clone() });
        }
        return Err(format!(
            "cannot coerce {} to {}",
            val.ty.key(),
            target.key()
        ));
    }
    // &&str / &&[T]: Addr points at the fat slot already.
    if let Ty::Ref(inner) | Ty::RefMut(inner) = &val.ty {
        if is_fat_ref(inner) {
            let iinner = match inner.as_ref() {
                Ty::Ref(i) | Ty::RefMut(i) => i.as_ref(),
                _ => unreachable!(),
            };
            if iinner == tinner && !target_mut {
                return Ok(Val { ty: target.clone(), kind: val.kind.clone() });
            }
        }
    }
    // &String -> &str, &mut String -> &mut str,
    // &Vec<T> -> &[T], &mut Vec<T> -> &mut [T].
    let shim: Option<(&str, Ty)> = match (&val.ty, tinner) {
        (Ty::Ref(inner), Ty::Str) if matches!(inner.as_ref(), Ty::String) && !target_mut => {
            Some(("string_as_str", Ty::String))
        }
        (Ty::RefMut(inner), Ty::Str) if matches!(inner.as_ref(), Ty::String) => {
            Some((if target_mut { "string_as_mut_str" } else { "string_as_str" }, Ty::String))
        }
        (Ty::Ref(inner), Ty::Slice(elem))
            if matches!(inner.as_ref(), Ty::Vec(e) if e.as_ref() == elem.as_ref())
                && !target_mut =>
        {
            Some(("vec_as_slice", (**inner).clone()))
        }
        (Ty::RefMut(inner), Ty::Slice(elem))
            if matches!(inner.as_ref(), Ty::Vec(e) if e.as_ref() == elem.as_ref()) =>
        {
            Some((
                if target_mut { "vec_as_mut_slice" } else { "vec_as_slice" },
                (**inner).clone(),
            ))
        }
        _ => None,
    };
    if let Some((kind, shim_ty)) = shim {
        let src = match &val.kind {
            ValKind::Addr(a) => *a,
            _ => return Err("reference coercion source must be an address".to_string()),
        };
        let fat = alloc_local(builder, state, target, shared.model)?;
        let _ = (kind, shim_ty);
        heap_as_slice_inline(builder, src, fat);
        return Ok(Val { ty: target.clone(), kind: ValKind::Addr(fat) });
    }
    // Array -> slice.
    let Ty::Slice(elem) = tinner else {
        return Err(format!(
            "cannot coerce {} to {}",
            val.ty.key(),
            target.key()
        ));
    };
    let (ae, len) = match &val.ty {
        Ty::Array(ae, len) => (ae, len),
        Ty::Ref(inner) | Ty::RefMut(inner) => match inner.as_ref() {
            Ty::Array(ae, len) => (ae, len),
            _ => {
                return Err(format!(
                    "cannot coerce {} to {}",
                    val.ty.key(),
                    target.key()
                ))
            }
        },
        _ => {
            return Err(format!(
                "cannot coerce {} to {}",
                val.ty.key(),
                target.key()
            ))
        }
    };
    if ae.as_ref() != elem.as_ref() {
        return Err(format!(
            "cannot coerce {} to {}",
            val.ty.key(),
            target.key()
        ));
    }
    let data_ptr = match &val.kind {
        ValKind::Addr(a) => *a,
        _ => return Err("slice argument must be an address".to_string()),
    };
    let count = match len {
        ArrayLen::Const(n) => builder.ins().iconst(types::I64, *n as i64),
        ArrayLen::Param(_) => {
            let arr_ty = Ty::Array(ae.clone(), len.clone());
            let key = format!("ty.{}.len", arr_ty.key());
            load_layout(builder, shared, state, &key)?
        }
    };
    let fat = alloc_local(builder, state, target, shared.model)?;
    builder.ins().store(MemFlagsData::trusted(), data_ptr, fat, 0);
    builder.ins().store(MemFlagsData::trusted(), count, fat, 8);
    Ok(Val { ty: target.clone(), kind: ValKind::Addr(fat) })
}

fn enum_tag_with_state(
    builder: &mut FunctionBuilder,
    _module: &mut ObjectModule,
    shared: &mut Shared,
    state: &State,
    enum_key: &str,
    val: &Val,
) -> Result<Value, String> {
    match &val.kind {
        ValKind::EnumConst { variant, .. } => {
            let key = format!("ty.{enum_key}.v.{variant}.tag");
            load_layout(builder, shared, state, &key)
        }
        ValKind::Addr(addr) => Ok(load_tag(builder, *addr)),
        _ => Err(format!("expected enum value, got {}", val.ty.key())),
    }
}

fn store_value_state(
    builder: &mut FunctionBuilder,
    _module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    val: &Val,
    dst: Value,
) -> Result<(), String> {
    match &val.kind {
        ValKind::Unit => Ok(()),
        ValKind::Scalar(_) => store_scalar(builder, val, dst),
        ValKind::EnumConst { enum_key, variant } => {
            let size = size_of_ty(builder, shared, state, &val.ty)?;
            emit_zero(builder, state, dst, size)?;
            let tag_key = format!("ty.{enum_key}.v.{variant}.tag");
            let tag = load_layout(builder, shared, state, &tag_key)?;
            store_tag(builder, dst, tag);
            Ok(())
        }
        ValKind::Addr(src) => {
            // Self-copy (destination-hint result already in
            // place): emit_copy is memmove, but skip the
            // call entirely. Thin references are excluded:
            // there Addr is the pointee and the store must
            // write the pointer itself.
            if *src == dst
                && (!matches!(val.ty, Ty::Ref(_) | Ty::RefMut(_)) || is_fat_ref(&val.ty))
            {
                return Ok(());
            }
            if is_fat_ref(&val.ty) {
                let len = builder.ins().iconst(types::I64, 16);
                return emit_copy(builder, state, dst, *src, len);
            }
            if matches!(val.ty, Ty::Ref(_) | Ty::RefMut(_)) {
                builder.ins().store(MemFlagsData::trusted(), *src, dst, 0);
                return Ok(());
            }
            let len = size_of_ty(builder, shared, state, &val.ty)?;
            emit_copy(builder, state, dst, *src, len)
        }
    }
}

fn coerce_ref_deref(
    builder: &mut FunctionBuilder,
    val: &Val,
    expected: &Ty,
) -> Result<Val, String> {
    let (exp_inner, exp_mut) = match expected {
        Ty::Ref(i) => (i.as_ref(), false),
        Ty::RefMut(i) => (i.as_ref(), true),
        _ => return Ok(val.clone()),
    };
    let (val_inner, val_mut) = match &val.ty {
        Ty::Ref(i) => (i.as_ref(), false),
        Ty::RefMut(i) => (i.as_ref(), true),
        _ => return Ok(val.clone()),
    };
    if exp_mut != val_mut {
        return Ok(val.clone());
    }
    let Ty::Box(box_inner) = val_inner else {
        return Ok(val.clone());
    };
    if box_inner.as_ref() != exp_inner {
        return Ok(val.clone());
    }
    let ValKind::Addr(ptr_to_box) = val.kind else {
        return Ok(val.clone());
    };
    let inner_ptr = builder
        .ins()
        .load(types::I64, MemFlagsData::trusted(), ptr_to_box, 0);
    Ok(Val {
        ty: expected.clone(),
        kind: ValKind::Addr(inner_ptr),
    })
}

// Pre-scan a block for `let mut v = Vec::new(); ... v.push(x)`
// element-type inference. Bindings discovered along the way
// (let / if-let / for patterns) are temporarily bound in a
// scratch scope so infer_expr_ty can type push arguments;
// only push element types that all agree are kept.
fn bind_pat_ty_scan(state: &mut State, pat: &syn::Pat, ty: &Ty) {
    match pat {
        syn::Pat::Ident(pi) => {
            let name = pi.ident.to_string();
            if name != "None" {
                state.bind(name, Local { ty: ty.clone(), addr: state.self_ptr });
            }
        }
        syn::Pat::Tuple(tp) => {
            if let Some(elems) = ty.tuple_elems() {
                for (ep, et) in tp.elems.iter().zip(elems.iter()) {
                    bind_pat_ty_scan(state, ep, et);
                }
            }
        }
        syn::Pat::TupleStruct(ts) => {
            let vname = ts.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default();
            if vname == "Some" {
                if let Some(elem) = ty.option_elem() {
                    if let Some(ep) = ts.elems.first() {
                        bind_pat_ty_scan(state, ep, elem);
                    }
                }
            }
        }
        syn::Pat::Reference(pr) => {
            let inner = match ty {
                Ty::Ref(i) | Ty::RefMut(i) => (**i).clone(),
                t => t.clone(),
            };
            bind_pat_ty_scan(state, &pr.pat, &inner);
        }
        syn::Pat::Type(pt) => bind_pat_ty_scan(state, &pt.pat, ty),
        _ => {}
    }
}

fn scan_vec_pushes(
    shared: &Shared,
    state: &mut State,
    block: &syn::Block,
) -> FastMap<String, Ty> {
    // The result is only consulted for a direct
    // unannotated `let x = Vec::new()` / `VecDeque::new()`
    // in this block (see lower_let); without one the
    // subtree walk is pure waste. Nested blocks re-scanned
    // their whole subtree, which is quadratic on deep
    // sail if/match nests (encdec: ~500k walk nodes).
    let has_candidate = block.stmts.iter().any(|stmt| {
        let syn::Stmt::Local(local) = stmt else { return false };
        if !matches!(&local.pat, syn::Pat::Ident(_)) {
            return false;
        }
        let Some(init) = &local.init else { return false };
        matches!(&*init.expr, syn::Expr::Call(c)
            if matches!(&*c.func, syn::Expr::Path(p)
                if p.path.segments.len() == 2
                    && p.path.segments[1].ident == "new"
                    && (p.path.segments[0].ident == "Vec"
                        || p.path.segments[0].ident == "VecDeque")))
    });
    if !has_candidate {
        return FastMap::default();
    }
    // Manual recursive walk in source order, maintaining scratch
    // bindings in state (caller pushes/pops the scope).
    fn walk_expr(
        shared: &Shared,
        state: &mut State,
        expr: &syn::Expr,
        pushes: &mut FastMap<String, Option<Ty>>,
    ) {
        match expr {
            syn::Expr::MethodCall(m) => {
                if (m.method == "push" || m.method == "push_back") && m.args.len() == 1 {
                    if let syn::Expr::Path(p) = &*m.receiver {
                        if p.path.segments.len() == 1 {
                            let name = p.path.segments[0].ident.to_string();
                            if let Some(t) = infer_expr_ty(shared, state, &m.args[0]) {
                                let t = match &t {
                                    Ty::Ref(i) | Ty::RefMut(i) => (**i).clone(),
                                    t => t.clone(),
                                };
                                match pushes.get(&name) {
                                    None => {
                                        pushes.insert(name, Some(t));
                                    }
                                    Some(Some(prev)) if *prev != t => {
                                        pushes.insert(name, None);
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                }
                walk_expr(shared, state, &m.receiver, pushes);
                for a in &m.args {
                    walk_expr(shared, state, a, pushes);
                }
            }
            syn::Expr::If(i) => {
                if let syn::Expr::Let(le) = &*i.cond {
                    if let Some(t) = infer_expr_ty(shared, state, &le.expr) {
                        bind_pat_ty_scan(state, &le.pat, &t);
                    }
                    walk_expr(shared, state, &le.expr, pushes);
                } else {
                    walk_expr(shared, state, &i.cond, pushes);
                }
                walk_block(shared, state, &i.then_branch, pushes);
                if let Some((_, e)) = &i.else_branch {
                    walk_expr(shared, state, e, pushes);
                }
            }
            syn::Expr::While(w) => {
                if let syn::Expr::Let(le) = &*w.cond {
                    if let Some(t) = infer_expr_ty(shared, state, &le.expr) {
                        bind_pat_ty_scan(state, &le.pat, &t);
                    }
                } else {
                    walk_expr(shared, state, &w.cond, pushes);
                }
                walk_block(shared, state, &w.body, pushes);
            }
            syn::Expr::ForLoop(f) => {
                // Element type from sequence base.
                let mut e: &syn::Expr = &f.expr;
                let mut enumerate = false;
                loop {
                    match e {
                        syn::Expr::MethodCall(mc) if mc.args.is_empty() => {
                            if mc.method == "enumerate" {
                                enumerate = true;
                            }
                            e = &mc.receiver;
                        }
                        syn::Expr::Reference(r) => e = &r.expr,
                        syn::Expr::Paren(p) => e = &p.expr,
                        _ => break,
                    }
                }
                if let Some(bt) = infer_expr_ty(shared, state, e) {
                    let inner = match &bt {
                        Ty::Ref(i) | Ty::RefMut(i) => (**i).clone(),
                        t => t.clone(),
                    };
                    let elem = match &inner {
                        Ty::Vec(el) | Ty::Slice(el) | Ty::Array(el, _) => Some((**el).clone()),
                        _ => None,
                    };
                    if let Some(elem) = elem {
                        let pat_ty = if enumerate {
                            Ty::Tuple(vec![Ty::Int(IntTy::usize()), elem])
                        } else {
                            elem
                        };
                        bind_pat_ty_scan(state, &f.pat, &pat_ty);
                    }
                }
                walk_block(shared, state, &f.body, pushes);
            }
            syn::Expr::Block(b) => walk_block(shared, state, &b.block, pushes),
            syn::Expr::Match(m) => {
                let scrut_ty = infer_expr_ty(shared, state, &m.expr);
                walk_expr(shared, state, &m.expr, pushes);
                for arm in &m.arms {
                    if let Some(t) = &scrut_ty {
                        bind_pat_ty_scan(state, &arm.pat, t);
                    }
                    walk_expr(shared, state, &arm.body, pushes);
                }
            }
            syn::Expr::Closure(c) => walk_expr(shared, state, &c.body, pushes),
            syn::Expr::Call(c) => {
                for a in &c.args {
                    walk_expr(shared, state, a, pushes);
                }
            }
            syn::Expr::Tuple(t) => {
                for e in &t.elems {
                    walk_expr(shared, state, e, pushes);
                }
            }
            syn::Expr::Binary(b) => {
                walk_expr(shared, state, &b.left, pushes);
                walk_expr(shared, state, &b.right, pushes);
            }
            syn::Expr::Unary(u) => walk_expr(shared, state, &u.expr, pushes),
            syn::Expr::Reference(r) => walk_expr(shared, state, &r.expr, pushes),
            syn::Expr::Paren(p) => walk_expr(shared, state, &p.expr, pushes),
            syn::Expr::Group(g) => walk_expr(shared, state, &g.expr, pushes),
            syn::Expr::Assign(a) => {
                walk_expr(shared, state, &a.right, pushes);
            }
            syn::Expr::Field(fl) => walk_expr(shared, state, &fl.base, pushes),
            syn::Expr::Index(ix) => walk_expr(shared, state, &ix.expr, pushes),
            syn::Expr::Struct(s) => {
                for fv in &s.fields {
                    walk_expr(shared, state, &fv.expr, pushes);
                }
            }
            syn::Expr::Loop(l) => walk_block(shared, state, &l.body, pushes),
            _ => {}
        }
    }
    fn walk_block(
        shared: &Shared,
        state: &mut State,
        block: &syn::Block,
        pushes: &mut FastMap<String, Option<Ty>>,
    ) {
        for stmt in &block.stmts {
            match stmt {
                syn::Stmt::Local(local) => {
                    if let Some(init) = &local.init {
                        walk_expr(shared, state, &init.expr, pushes);
                        if let Some(t) = infer_expr_ty(shared, state, &init.expr) {
                            let pat = match &local.pat {
                                syn::Pat::Type(pt) => &*pt.pat,
                                p => p,
                            };
                            bind_pat_ty_scan(state, pat, &t);
                        }
                        if let Some((_, diverge)) = &init.diverge {
                            walk_expr(shared, state, diverge, pushes);
                        }
                    }
                }
                syn::Stmt::Expr(e, _) => walk_expr(shared, state, e, pushes),
                _ => {}
            }
        }
    }
    let mut pushes: FastMap<String, Option<Ty>> = FastMap::default();
    walk_block(shared, state, block, &mut pushes);
    pushes.into_iter().filter_map(|(k, v)| v.map(|t| (k, t))).collect()
}

/// Register a block-scoped `const NAME: T = expr;` item.
/// Only scalar consts are supported (the value is inlined at
/// each use via `state.const_values`); anything else is an
/// honest fallback.
fn register_item_const(
    shared: &Shared,
    state: &mut State,
    c: &syn::ItemConst,
) -> Result<(), String> {
    if !c.generics.params.is_empty() {
        return Err(format!(
            "generic const item `{}` is not supported in CL bodies",
            c.ident
        ));
    }
    let ty = resolve_state_ty(&c.ty, shared, state)?;
    if !ty.is_scalar() {
        return Err(format!(
            "non-scalar const item `{}` ({}) is not supported in CL bodies",
            c.ident,
            ty.key()
        ));
    }
    let values = state_const_vals(shared, state);
    let mut types: FastMap<String, Ty> = FastMap::default();
    for (name, def) in &shared.model.consts {
        types.insert(name.clone(), def.ty.clone());
    }
    for (name, t) in &state.const_types {
        types.insert(name.clone(), t.clone());
    }
    let (value, _) = eval_const_expr(&c.expr, &values, &types, Some(&ty))
        .map_err(|e| format!("const item `{}`: {e}", c.ident))?;
    state.const_values.insert(c.ident.to_string(), value);
    state.const_types.insert(c.ident.to_string(), ty);
    state.pattern_consts.insert(c.ident.to_string());
    Ok(())
}

/// Register `use`/`fn` items declared in a block so the
/// block's statements can use them (items are order-independent
/// within their block in Rust). Block `const`/`type` items are
/// registered by `lower_block` itself, before this runs, so
/// inner-fn signatures and bodies can use them. Inner fns live
/// in the scope stack and need no restore.
fn register_inner_items(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    block: &syn::Block,
) -> Result<(), String> {
    let mut inner_fns: Vec<&syn::ItemFn> = Vec::new();
    for stmt in &block.stmts {
        let syn::Stmt::Item(item) = stmt else { continue };
        match item {
            syn::Item::Const(_) | syn::Item::Type(_) => {}
            syn::Item::Fn(f) => inner_fns.push(f),
            syn::Item::Use(u) => {
                // Record imports for const-pattern resolution
                // (a lowercase const imported here is a const
                // pattern, not a binding). Renames would change
                // what a name means for expression resolution,
                // so they fall back honestly.
                fn check_tree(tree: &syn::UseTree) -> Result<(), String> {
                    match tree {
                        syn::UseTree::Rename(_) => {
                            Err("renamed use item in CL body".to_string())
                        }
                        syn::UseTree::Group(g) => {
                            for t in &g.items {
                                check_tree(t)?;
                            }
                            Ok(())
                        }
                        _ => Ok(()),
                    }
                }
                check_tree(&u.tree)?;
                let current = state.module_path.clone();
                // record_use_tree borrows state immutably while
                // mutating the scope: work on a clone, then swap.
                let mut scope = state.const_scope.clone();
                record_use_tree(shared, state, &mut scope, &u.tree, &[], &current);
                state.const_scope = scope;
            }
            syn::Item::Static(_) => {
                return Err("static item in CL body".to_string());
            }
            other => {
                return Err(format!(
                    "unsupported item in CL body: {}",
                    quote::quote!(#other).to_string().chars().take(60).collect::<String>()
                ));
            }
        }
    }
    // Inner fns: declare all first (mutual/self recursion),
    // register, then compile bodies capture-free.
    let mut declared: Vec<(&syn::ItemFn, InnerFn, String, Vec<syn::Pat>, syn::ReturnType)> =
        Vec::new();
    for f in &inner_fns {
        if !f.sig.generics.params.is_empty()
            || f.sig.asyncness.is_some()
            || f.sig.unsafety.is_some()
            || f.sig.abi.is_some()
            || f.sig.variadic.is_some()
        {
            return Err(format!("unsupported inner fn signature for {}", f.sig.ident));
        }
        let mut arg_tys = Vec::new();
        let mut pats = Vec::new();
        for input in &f.sig.inputs {
            match input {
                syn::FnArg::Typed(pt) => {
                    arg_tys.push(resolve_state_ty(&pt.ty, shared, state)?);
                    pats.push((*pt.pat).clone());
                }
                syn::FnArg::Receiver(_) => {
                    return Err(format!("inner fn {} takes self", f.sig.ident));
                }
            }
        }
        let ret_ty = match &f.sig.output {
            syn::ReturnType::Default => Ty::Unit,
            syn::ReturnType::Type(_, ty) => resolve_state_ty(ty, shared, state)?,
        };
        let name = format!("__cl_inner_{}_{}", f.sig.ident, shared.closure_counter);
        shared.closure_counter += 1;
        let mut params: Vec<Type> = vec![types::I64]; // ctx
        params.extend(vec![types::I64; arg_tys.len()]);
        params.push(types::I64); // out_ptr
        let sig = sysv_sig(&params, &[types::I32]);
        let fid = module
            .declare_function(&name, Linkage::Local, &sig)
            .map_err(|e| format!("declare {name}: {e}"))?;
        shared.local_decls.push((fid.as_u32(), name.clone()));
        let inner = InnerFn { fid, arg_tys, ret_ty };
        state.bind_inner_fn(f.sig.ident.to_string(), inner.clone());
        declared.push((f, inner, name, pats, f.sig.output.clone()));
    }
    for (f, inner, name, pats, output) in declared {
        let block = &f.block;
        let closure: syn::ExprClosure = syn::parse_quote! {
            |#(#pats),*| #output #block
        };
        let cap_meta: Vec<(String, Ty, usize)> =
            vec![("__cl_desc".to_string(), Ty::Unknown, 0)];
        compile_closure_fn_predeclared(
            builder,
            module,
            shared,
            state,
            &closure,
            &inner.arg_tys,
            &inner.ret_ty,
            &cap_meta,
            Some((inner.fid, name)),
        )?;
    }
    Ok(())
}

/// Types for unannotated `let` bindings that the initializer
/// alone cannot determine:
/// - sail-style `let __ret = { ... Ok(x) ... }; (__ret, __ctx)`
///   where the block's expected tuple type fixes `__ret`
///   (Ok/Err otherwise have no expected Result type);
/// - `let opc;` assigned on all paths before use, typed by
///   the (agreeing) assignment right-hand sides.
fn scan_inferred_lets(
    shared: &Shared,
    state: &State,
    block: &syn::Block,
    expected: Option<&Ty>,
) -> FastMap<String, Ty> {
    // Only consulted for a direct unannotated ident let
    // in this block (see lower_let); without one, skip
    // the subtree return/assign scans (quadratic on deep
    // sail nests, like scan_vec_pushes).
    let has_candidate = block.stmts.iter().any(|stmt| {
        matches!(stmt, syn::Stmt::Local(local)
            if matches!(&local.pat, syn::Pat::Ident(_)))
    });
    if !has_candidate {
        return FastMap::default();
    }
    let mut out: FastMap<String, Ty> = FastMap::default();
    fn path_name(e: &syn::Expr) -> Option<String> {
        match e {
            syn::Expr::Path(p) if p.path.segments.len() == 1 => {
                Some(p.path.segments[0].ident.to_string())
            }
            syn::Expr::Paren(p) => path_name(&p.expr),
            syn::Expr::Group(g) => path_name(&g.expr),
            _ => None,
        }
    }
    if let (Some(exp), Some(syn::Stmt::Expr(tail, None))) = (expected, block.stmts.last()) {
        match (exp, tail) {
            (Ty::Tuple(elems), syn::Expr::Tuple(t)) if t.elems.len() == elems.len() => {
                for (e, ty) in t.elems.iter().zip(elems.iter()) {
                    if let Some(name) = path_name(e) {
                        out.insert(name, ty.clone());
                    }
                }
            }
            _ => {
                if let Some(name) = path_name(tail) {
                    out.insert(name, exp.clone());
                }
            }
        }
    }
    // Sail scattered clauses: `let __ret = { ... Ok(x) ... };
    // return (__ret, __ctx);` inside a nested block whose own
    // expected type is unknown; the function return type fixes it.
    // The subtree return scan is quadratic on deep sail nests
    // when run for every block with an unannotated let
    // (encdec `let __scrut = head_exp_;` at every candidate
    // level), so only run it when a candidate let actually
    // needs it: its initializer type is not cheaply
    // inferable and it is not already typed by the tail.
    let tail_path: Option<String> = match block.stmts.last() {
        Some(syn::Stmt::Expr(tail, None)) => path_name(tail),
        _ => None,
    };
    let need_return_scan = block.stmts.iter().any(|stmt| {
        let syn::Stmt::Local(local) = stmt else { return false };
        let syn::Pat::Ident(pi) = &local.pat else { return false };
        if tail_path.as_deref() == Some(pi.ident.to_string().as_str()) {
            return false;
        }
        match &local.init {
            None => false,
            Some(init) => match &*init.expr {
                // Cheaply inferable initializer forms: the
                // let needs no return-derived type.
                syn::Expr::Path(_)
                | syn::Expr::Field(_)
                | syn::Expr::Index(_)
                | syn::Expr::Cast(_)
                | syn::Expr::Lit(_)
                | syn::Expr::Reference(_) => {
                    infer_expr_ty(shared, state, &init.expr).is_none()
                }
                _ => true,
            },
        }
    });
    if need_return_scan {
        struct ReturnScan {
            found: Vec<syn::Expr>,
        }
        impl<'ast> syn::visit::Visit<'ast> for ReturnScan {
            fn visit_expr_return(&mut self, node: &'ast syn::ExprReturn) {
                if let Some(e) = &node.expr {
                    self.found.push((**e).clone());
                }
                syn::visit::visit_expr_return(self, node);
            }
            // Do not descend into closures/inner fns: their
            // returns are not this function's.
            fn visit_expr_closure(&mut self, _node: &'ast syn::ExprClosure) {}
            fn visit_item_fn(&mut self, _node: &'ast syn::ItemFn) {}
        }
        let mut scan = ReturnScan { found: Vec::new() };
        scan.visit_block(block);
        for e in &scan.found {
            match (&state.ret_ty, e) {
                (Ty::Tuple(elems), syn::Expr::Tuple(t)) if t.elems.len() == elems.len() => {
                    for (elem, ty) in t.elems.iter().zip(elems.iter()) {
                        if let Some(name) = path_name(elem) {
                            match out.get(&name) {
                                Some(prev) if prev != ty => {
                                    out.remove(&name);
                                }
                                _ => {
                                    out.insert(name, ty.clone());
                                }
                            }
                        }
                    }
                }
                _ => {
                    if let Some(name) = path_name(e) {
                        out.entry(name).or_insert_with(|| state.ret_ty.clone());
                    }
                }
            }
        }
    }
    // `let x;` with no annotation: collect assignment RHS types.
    let mut no_init: Vec<String> = Vec::new();
    for stmt in &block.stmts {
        if let syn::Stmt::Local(local) = stmt {
            if local.init.is_none() {
                if let syn::Pat::Ident(pi) = &local.pat {
                    no_init.push(pi.ident.to_string());
                }
            }
        }
    }
    if !no_init.is_empty() {
        struct AssignScan<'a> {
            names: &'a [String],
            found: Vec<(String, syn::Expr)>,
        }
        impl<'ast> syn::visit::Visit<'ast> for AssignScan<'_> {
            fn visit_expr_assign(&mut self, node: &'ast syn::ExprAssign) {
                if let syn::Expr::Path(p) = &*node.left {
                    if p.path.segments.len() == 1 {
                        let name = p.path.segments[0].ident.to_string();
                        if self.names.contains(&name) {
                            self.found.push((name, (*node.right).clone()));
                        }
                    }
                }
                syn::visit::visit_expr_assign(self, node);
            }
        }
        let mut scan = AssignScan { names: &no_init, found: Vec::new() };
        scan.visit_block(block);
        for name in &no_init {
            let mut agreed: Option<Ty> = None;
            let mut conflict = false;
            for (n, rhs) in &scan.found {
                if n != name {
                    continue;
                }
                if let Some(t) = infer_expr_ty(shared, state, rhs) {
                    match &agreed {
                        None => agreed = Some(t),
                        Some(prev) if *prev == t => {}
                        Some(_) => conflict = true,
                    }
                }
            }
            if !conflict {
                if let Some(t) = agreed {
                    out.entry(name.clone()).or_insert(t);
                }
            }
        }
    }
    // Shadowing guard: an inferred type is only sound for the
    // single binding of that name in this block.
    let mut let_counts: FastMap<String, usize> = FastMap::default();
    for stmt in &block.stmts {
        if let syn::Stmt::Local(local) = stmt {
            let pat = match &local.pat {
                syn::Pat::Type(pt) => &*pt.pat,
                p => p,
            };
            if let syn::Pat::Ident(pi) = pat {
                *let_counts.entry(pi.ident.to_string()).or_insert(0) += 1;
            }
        }
    }
    out.retain(|name, _| let_counts.get(name).copied().unwrap_or(0) == 1);
    out
}

fn lower_block(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    block: &syn::Block,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    let dest = state.dest_hint.take();
    let block_checkpoint = state.next_local_idx;
    state.push_scope();
    // Item consts/types are scoped to this block; snapshot the
    // (small) const/type maps and restore on exit so a sibling
    // block cannot observe them.
    let saved_const_values = state.const_values.clone();
    let saved_const_types = state.const_types.clone();
    let saved_pattern_consts = state.pattern_consts.clone();
    let saved_const_scope = state.const_scope.clone();
    let saved_type_subst = state.type_subst.clone();
    let saved_local_aliases = state.local_aliases.clone();
    // Rust items are usable before their declaration point in
    // the block, so register them up front. Consts may refer
    // to earlier (or later) sibling consts: retry until no
    // progress, then report the first failure honestly.
    let mut pending_consts: Vec<&syn::ItemConst> = Vec::new();
    for stmt in &block.stmts {
        if let syn::Stmt::Item(syn::Item::Const(c)) = stmt {
            pending_consts.push(c);
        }
    }
    let mut const_err: Option<String> = None;
    while !pending_consts.is_empty() {
        let mut progressed = false;
        let mut rest = Vec::new();
        for c in pending_consts {
            match register_item_const(shared, state, c) {
                Ok(()) => progressed = true,
                Err(e) => {
                    if const_err.is_none() {
                        const_err = Some(e);
                    }
                    rest.push(c);
                }
            }
        }
        pending_consts = rest;
        if !progressed {
            break;
        }
        const_err = None;
    }
    if let Some(e) = const_err {
        return Err(e);
    }
    for stmt in &block.stmts {
        if let syn::Stmt::Item(syn::Item::Type(t)) = stmt {
            // Register every local alias for expansion at
            // use sites (type position via resolve_state_ty,
            // associated-call position via
            // lower_generic_assoc_call, e.g. `BtbT::construct`
            // for a non-generic alias). A generic alias's
            // target is not resolved here: its parameters
            // are only bound at a use site.
            state
                .local_aliases
                .insert(t.ident.to_string(), t.clone());
            if !t.generics.params.is_empty() {
                continue;
            }
            let ty = resolve_state_ty(&t.ty, shared, state)?;
            state.type_subst.insert(t.ident.to_string(), ty);
        }
    }
    register_inner_items(builder, module, shared, state, block)?;
    let inferred_vecs = {
        state.push_scope();
        let m = scan_vec_pushes(shared, state, block);
        state.pop_scope();
        m
    };
    let inferred_lets = scan_inferred_lets(shared, state, block, expected);
    let mut tail: Option<Val> = None;
    let n = block.stmts.len();
    for (i, stmt) in block.stmts.iter().enumerate() {
        if state.terminated {
            break;
        }
        match stmt {
            syn::Stmt::Local(local) => {
                state.dest_hint = None;
                lower_let(builder, module, shared, state, local, &inferred_vecs, &inferred_lets)?;
                free_temp_guards(builder, module, shared, state)?;
            }
            syn::Stmt::Expr(expr, semi) => {
                if semi.is_none() && i + 1 == n {
                    state.dest_hint = dest.clone();
                    tail = Some(lower_expr(builder, module, shared, state, expr, expected)?);
                    state.dest_hint = None;
                } else {
                    // Discarded-value statement: every temp it
                    // allocated is dead at the semicolon (bindings
                    // only escape via `let`, handled above), so
                    // restore the bump pointer and let the next
                    // statement reuse the slots. Without this,
                    // sail bodies with hundreds of sequential
                    // statements exhaust the 256-slot frame.
                    let checkpoint = state.next_local_idx;
                    state.dest_hint = None;
                    let _ = lower_expr(builder, module, shared, state, expr, None)?;
                    free_temp_guards(builder, module, shared, state)?;
                    state.next_local_idx = checkpoint;
                    continue;
                }
                free_temp_guards(builder, module, shared, state)?;
            }
            syn::Stmt::Item(_) => {
                // Registered up front (const/type by lower_block,
                // use/fn by register_inner_items).
            }
            syn::Stmt::Macro(m) => {
                let checkpoint = state.next_local_idx;
                let _ = lower_macro(builder, module, shared, state, &m.mac)?;
                free_temp_guards(builder, module, shared, state)?;
                state.next_local_idx = checkpoint;
            }
        }
    }
    if let (Some(t), Some(v)) = (expected, tail.as_mut()) {
        *v = coerce_ref_deref(builder, v, t)?;
        *v = coerce_val_state(builder, module, shared, state, v, t)?;
    }
    let scope_guards = state.scope_guards.last().cloned().unwrap_or_default();
    for g in scope_guards {
        free_guard(builder, module, shared, g)?;
    }
    // Destination block: once a plain-data tail value is
    // stored into the caller's slot (below this block's
    // checkpoint, or external), every slot this block
    // allocated -- its lets and temps -- is dead, so the
    // caller reuses them. Without this, lets along a deep
    // else/match nest accumulate for the whole nest even
    // when the result slot is shared. A scalar/unit tail
    // is in a register, so the same holds. Non-plain
    // values may point into block temps and keep the
    // conservative behavior.
    let mut tail = tail;
    if !state.terminated {
        if let Some((dty, daddr)) = &dest {
            let reclaim = match &tail {
                Some(v) if v.ty == *dty && ty_is_plain_data(&v.ty, shared.model, 0) => {
                    match &v.kind {
                        ValKind::Addr(a) if *a != *daddr => {
                            store_value_state(builder, module, shared, state, v, *daddr)?;
                            tail = Some(Val {
                                ty: dty.clone(),
                                kind: ValKind::Addr(*daddr),
                            });
                        }
                        ValKind::EnumConst { .. } => {
                            store_value_state(builder, module, shared, state, v, *daddr)?;
                            tail = Some(Val {
                                ty: dty.clone(),
                                kind: ValKind::Addr(*daddr),
                            });
                        }
                        _ => {}
                    }
                    true
                }
                Some(v) => matches!(v.kind, ValKind::Scalar(_) | ValKind::Unit),
                None => true,
            };
            if reclaim {
                state.next_local_idx = block_checkpoint;
            }
        }
    }
    state.const_values = saved_const_values;
    state.const_types = saved_const_types;
    state.pattern_consts = saved_pattern_consts;
    state.const_scope = saved_const_scope;
    state.type_subst = saved_type_subst;
    state.local_aliases = saved_local_aliases;
    state.pop_scope();
    Ok(tail.unwrap_or(Val {
        ty: Ty::Unit,
        kind: ValKind::Unit,
    }))
}

fn lower_let(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    local: &syn::Local,
    inferred_vecs: &FastMap<String, Ty>,
    inferred_lets: &FastMap<String, Ty>,
) -> Result<(), String> {
    let (pat, mut ann_ty) = match &local.pat {
        syn::Pat::Type(pt) => {
            let ty = resolve_state_ty(&pt.ty, shared, state)?;
            (&*pt.pat, Some(ty))
        }
        p => (p, None),
    };
    if ann_ty.is_none() {
        if let syn::Pat::Ident(pi) = pat {
            if let Some(t) = inferred_lets.get(&pi.ident.to_string()) {
                ann_ty = Some(t.clone());
            }
        }
    }
    if local.init.is_none() {
        // `let ops: u64;` assigned on all paths before use.
        let ty = ann_ty.ok_or_else(|| {
            "let without initializer needs a type annotation".to_string()
        })?;
        return match pat {
            syn::Pat::Ident(pi) => {
                let addr = alloc_local(builder, state, &ty, shared.model)?;
                state.bind(pi.ident.to_string(), Local { ty, addr });
                Ok(())
            }
            _ => Err("let without initializer needs an identifier pattern".to_string()),
        };
    }
    let init = local.init.as_ref().unwrap();
    if ann_ty.is_none() {
        if let syn::Pat::Ident(pi) = pat {
            if let Some(elem) = inferred_vecs.get(&pi.ident.to_string()) {
                let is_vec_new = matches!(&*init.expr, syn::Expr::Call(c) if matches!(&*c.func, syn::Expr::Path(p) if p.path.segments.len() == 2 && p.path.segments[1].ident == "new" && (p.path.segments[0].ident == "Vec" || p.path.segments[0].ident == "VecDeque")));
                if is_vec_new {
                    let is_deque = matches!(&*init.expr, syn::Expr::Call(c) if matches!(&*c.func, syn::Expr::Path(p) if p.path.segments[0].ident == "VecDeque"));
                    ann_ty = Some(if is_deque {
                        Ty::VecDeque(Box::new(elem.clone()))
                    } else {
                        Ty::Vec(Box::new(elem.clone()))
                    });
                }
            }
        }
    }
    if let syn::Pat::Ident(pi) = pat {
        if let syn::Expr::MethodCall(mc) = &*init.expr {
            if mc.method == "drain" && mc.args.is_empty() {
                let di = lower_drain_iter_expr(builder, module, shared, state, &mc.receiver)?;
                state.bind_drain_iter(pi.ident.to_string(), di);
                return Ok(());
            }
        }
    }
    // Reserve-first slot reuse: with a known annotation type,
    // allocate the binding slot(s) before lowering the
    // initializer, then restore the bump pointer so initializer
    // temps are reused by later statements. Sail bodies are
    // deep nests of annotated lets whose initializer temps
    // otherwise accumulate for the whole function. Excluded:
    // reference-typed bindings and `&...` initializers, whose
    // value may point into an initializer temp.
    if init.diverge.is_none()
        && !matches!(&*init.expr, syn::Expr::Reference(_))
        && ann_ty
            .as_ref()
            .map(|t| !matches!(t, Ty::Ref(_) | Ty::RefMut(_) | Ty::Str))
            .unwrap_or(false)
    {
        let ty = ann_ty.clone().unwrap();
        match pat {
            syn::Pat::Ident(pi) if pi.subpat.is_none() => {
                let addr = alloc_local(builder, state, &ty, shared.model)?;
                let checkpoint = state.next_local_idx;
                state.dest_hint = Some((ty.clone(), addr));
                let val = lower_expr(builder, module, shared, state, &init.expr, Some(&ty))?;
                state.dest_hint = None;
                let val = coerce_val_state(builder, module, shared, state, &val, &ty)?;
                store_value_state(builder, module, shared, state, &val, addr)?;
                state.next_local_idx = checkpoint;
                state.bind(pi.ident.to_string(), Local { ty, addr });
                return Ok(());
            }
            syn::Pat::Tuple(tp) => {
                if let Some(elems) = ty.tuple_elems().map(|e| e.to_vec()) {
                    if elems.len() == tp.elems.len() {
                        let mut laddrs = Vec::new();
                        for ety in &elems {
                            laddrs.push(alloc_local(builder, state, ety, shared.model)?);
                        }
                        let checkpoint = state.next_local_idx;
                        let val =
                            lower_expr(builder, module, shared, state, &init.expr, Some(&ty))?;
                        let val = coerce_val_state(builder, module, shared, state, &val, &ty)?;
                        let src = match &val.kind {
                            ValKind::Addr(a) => *a,
                            _ => {
                                return Err(
                                    "tuple pattern initializer must be an aggregate".to_string()
                                )
                            }
                        };
                        let offsets = tuple_offsets_dynamic(builder, shared, state, &elems)?;
                        for (i, ety) in elems.iter().enumerate() {
                            let eaddr = builder.ins().iadd(src, offsets[i]);
                            let len = size_of_ty(builder, shared, state, ety)?;
                            emit_copy(builder, state, laddrs[i], eaddr, len)?;
                        }
                        state.next_local_idx = checkpoint;
                        for (i, ep) in tp.elems.iter().enumerate() {
                            bind_pat_at(builder, module, shared, state, ep, &elems[i], laddrs[i])?;
                        }
                        return Ok(());
                    }
                }
            }
            syn::Pat::Struct(_) | syn::Pat::TupleStruct(_) | syn::Pat::Reference(_) => {
                let copy_addr = alloc_local(builder, state, &ty, shared.model)?;
                let checkpoint = state.next_local_idx;
                state.dest_hint = Some((ty.clone(), copy_addr));
                let val = lower_expr(builder, module, shared, state, &init.expr, Some(&ty))?;
                state.dest_hint = None;
                let val = coerce_val_state(builder, module, shared, state, &val, &ty)?;
                store_value_state(builder, module, shared, state, &val, copy_addr)?;
                state.next_local_idx = checkpoint;
                return bind_pat_at(builder, module, shared, state, pat, &ty, copy_addr);
            }
            _ => {}
        }
    }
    let let_checkpoint = state.next_local_idx;
    let val = lower_expr(
        builder,
        module,
        shared,
        state,
        &init.expr,
        ann_ty.as_ref(),
    )?;
    let val = match &ann_ty {
        Some(t) => coerce_val_state(builder, module, shared, state, &val, t)?,
        None => val,
    };
    let ty = ann_ty.unwrap_or_else(|| val.ty.clone());
    if matches!(ty, Ty::Ref(_) | Ty::RefMut(_)) {
        if let Some(guard) = state.temp_guards.pop() {
            if let Some(scope) = state.scope_guards.last_mut() {
                scope.push(guard);
            }
        }
    }
    // let-else: `let Some(x) = opt else { diverge };` and the
    // Result/enum/struct equivalents, via pat_cond.
    if let Some(diverge) = &init.diverge {
        // Copy first: bindings alias the copy, not the source
        // place (copy semantics for destructured bindings).
        let copy_addr = alloc_local(builder, state, &ty, shared.model)?;
        store_value_state(builder, module, shared, state, &val, copy_addr)?;
        let cond = pat_cond(builder, module, shared, state, pat, &ty, copy_addr)?;
        match cond {
            None => {
                bind_pat_at(builder, module, shared, state, pat, &ty, copy_addr)?;
                return Ok(());
            }
            Some(c) => {
                let then_block = new_block(builder, state);
                let else_block = new_block(builder, state);
                let merge_block = new_block(builder, state);
                builder.ins().brif(c, then_block, &[], else_block, &[]);
                state.terminated = true;
                switch_block(builder, state, else_block);
                let _ = lower_expr(builder, module, shared, state, &diverge.1, None)?;
                if !state.terminated {
                    // Source guarantees divergence; unreachable in valid Rust.
                    builder.ins().jump(merge_block, &[]);
                    state.terminated = true;
                }
                switch_block(builder, state, then_block);
                bind_pat_at(builder, module, shared, state, pat, &ty, copy_addr)?;
                builder.ins().jump(merge_block, &[]);
                state.terminated = true;
                switch_block(builder, state, merge_block);
                return Ok(());
            }
        }
    }
    match pat {
        syn::Pat::Ident(pi) if pi.subpat.is_none() => {
            let name = pi.ident.to_string();
            // Let compaction, restricted to large
            // initializer temp regions: a temp-free value is
            // copied (memmove) to the checkpoint slot and
            // the initializer temps are reused by later
            // statements, instead of accumulating for the
            // whole function. Wiring bodies construct whole
            // components by value per let (FUPool: ~2,075
            // slots), so without reclamation IEW::build
            // needs ~65k slots. The restriction matters:
            // compacting ordinary small lets miscompiled
            // Nova (core stalls after 2 commits; bisected to
            // single-slot plain-data lets, mechanism not yet
            // isolated -- some temp slot stays referenced
            // past the let, cf. the condition-temp note in
            // lower_if), while large-region compaction
            // (construction temps) is differential-clean.
            if init.diverge.is_none()
                && ty_temp_free(&ty, shared.model, 0)
                && state.next_local_idx > let_checkpoint + 64
            {
                let slots = slots_for_ty(&ty, shared.model);
                if let_checkpoint + slots > state.local_addrs.len() {
                    return Err(format!(
                        "stack frame overflow in {}.{} (need {} slots, have {})",
                        state.comp_name,
                        state.action_name,
                        let_checkpoint + slots,
                        state.local_addrs.len()
                    ));
                }
                let addr = state.local_addrs[let_checkpoint];
                store_value_state(builder, module, shared, state, &val, addr)?;
                state.next_local_idx = let_checkpoint + slots;
                state.peak_local_idx = state.peak_local_idx.max(state.next_local_idx);
                state.bind(name, Local { ty, addr });
                return Ok(());
            }
            let addr = alloc_local(builder, state, &ty, shared.model)?;
            store_value_state(builder, module, shared, state, &val, addr)?;
            state.bind(name, Local { ty, addr });
            Ok(())
        }
        syn::Pat::Wild(_) => {
            if init.diverge.is_none() {
                state.next_local_idx = let_checkpoint;
            }
            Ok(())
        }
        syn::Pat::Tuple(tp) => {
            let elems = ty
                .tuple_elems()
                .ok_or_else(|| "tuple pattern on non-tuple".to_string())?
                .to_vec();
            let offsets = tuple_offsets_dynamic(builder, shared, state, &elems)?;
            let src = match &val.kind {
                ValKind::Addr(a) => *a,
                _ => return Err("tuple pattern initializer must be an aggregate".to_string()),
            };
            for (i, ep) in tp.elems.iter().enumerate() {
                let ety = elems[i].clone();
                let eaddr = builder.ins().iadd(src, offsets[i]);
                let laddr = alloc_local(builder, state, &ety, shared.model)?;
                let len = size_of_ty(builder, shared, state, &ety)?;
                emit_copy(builder, state, laddr, eaddr, len)?;
                bind_pat_at(builder, module, shared, state, ep, &ety, laddr)?;
            }
            Ok(())
        }
        syn::Pat::Struct(_)
        | syn::Pat::TupleStruct(_)
        | syn::Pat::Reference(_)
        | syn::Pat::Ident(_) => {
            // Irrefutable destructuring (plain struct, tuple
            // struct, reference, `x @ pat`): copy, then bind.
            let copy_addr = alloc_local(builder, state, &ty, shared.model)?;
            store_value_state(builder, module, shared, state, &val, copy_addr)?;
            bind_pat_at(builder, module, shared, state, pat, &ty, copy_addr)
        }
        _ => Err("unsupported let pattern".to_string()),
    }
}

fn index_i64(builder: &mut FunctionBuilder, v: &Val) -> Result<Value, String> {
    let raw = load_scalar(builder, v)?;
    if let Some(it) = v.ty.int() {
        if it.bits == 64 {
            return Ok(raw);
        }
        if it.bits < 64 {
            return Ok(if it.signed {
                builder.ins().sextend(types::I64, raw)
            } else {
                builder.ins().uextend(types::I64, raw)
            });
        }
        return Ok(builder.ins().ireduce(types::I64, raw));
    }
    Ok(raw)
}

/// True when `expr` denotes storage `lower_place` can address
/// directly (path/field/index/deref, through parens/groups).
/// Anything else (call, struct/tuple literal, block, if/match)
/// is a value: field/index bases of that form materialize into
/// a temp first, e.g. `(Mk_Foo(x)).bits`, `(__a0, __a1).0`,
/// `({ let (__r, __c) = f(); __ctx = __c; __r }).bits`.
fn is_place_expr(expr: &syn::Expr) -> bool {
    match expr {
        syn::Expr::Path(_) | syn::Expr::Field(_) | syn::Expr::Index(_) => true,
        syn::Expr::Unary(u) => matches!(u.op, syn::UnOp::Deref(_)),
        syn::Expr::Paren(p) => is_place_expr(&p.expr),
        syn::Expr::Group(g) => is_place_expr(&g.expr),
        _ => false,
    }
}

fn lower_base_place(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    expr: &syn::Expr,
) -> Result<(Value, Ty), String> {
    if is_place_expr(expr) {
        lower_place(builder, module, shared, state, expr)
    } else {
        let v = lower_expr(builder, module, shared, state, expr, None)?;
        match v.kind {
            ValKind::Addr(a) => Ok((a, v.ty)),
            _ => Err("field/index base is not an aggregate value".to_string()),
        }
    }
}

fn lower_place(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    expr: &syn::Expr,
) -> Result<(Value, Ty), String> {
    match expr {
        syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => {
            let v = lower_expr(builder, module, shared, state, &u.expr, None)?;
            let inner = match &v.ty {
                Ty::Ref(i) | Ty::RefMut(i) => (**i).clone(),
                // Iterator over `&[T]`/`as_slice()` binds the element
                // place directly (ty T, addr = element), so `*b`
                // where b: &T is already the dereferenced place.
                t if matches!(v.kind, ValKind::Addr(_)) && !t.is_scalar() => t.clone(),
                _ => return Err(format!("deref of non-reference {}", v.ty.key())),
            };
            match v.kind {
                ValKind::Addr(a) => Ok((a, inner)),
                _ => Err(format!("deref of non-address {}", v.ty.key())),
            }
        }
        syn::Expr::Path(p) if p.path.segments.len() == 1 => {
            let name = p.path.segments[0].ident.to_string();
            if name == "self" {
                return Ok((state.self_ptr, Ty::Struct(state.comp_name.clone())));
            }
            let l = state
                .lookup(&name)
                .ok_or_else(|| format!("unknown local `{name}`"))?;
            if matches!(l.ty, Ty::Ref(_) | Ty::RefMut(_)) {
                if is_fat_ref(&l.ty) {
                    return Ok((l.addr, l.ty));
                }
                let ptr = builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), l.addr, 0);
                return Ok((ptr, l.ty));
            }
            Ok((l.addr, l.ty))
        }
        syn::Expr::Field(f) => {
            let (base_addr, mut base_ty) =
                lower_base_place(builder, module, shared, state, &f.base)?;
            if let Ty::Ref(inner) | Ty::RefMut(inner) = &base_ty {
                base_ty = (**inner).clone();
            }
            let fname = match &f.member {
                syn::Member::Named(id) => id.to_string(),
                syn::Member::Unnamed(idx) => idx.index.to_string(),
            };
            if let Ty::Tuple(elems) = &base_ty {
                let idx = match &f.member {
                    syn::Member::Unnamed(i) => i.index as usize,
                    _ => return Err("named field on tuple".to_string()),
                };
                let offsets = tuple_offsets_dynamic(builder, shared, state, elems)?;
                let off = *offsets
                    .get(idx)
                    .ok_or_else(|| format!("tuple index {idx} out of range"))?;
                let addr = builder.ins().iadd(base_addr, off);
                return Ok((addr, elems[idx].clone()));
            }
            let sname = match &base_ty {
                Ty::Struct(n) => {
                    if shared.model.structs.contains_key(n) {
                        n.clone()
                    } else if let Some(last) = n.rsplit("::").next() {
                        // Module-qualified name from a type alias /
                        // re-export path; model key is the bare name.
                        if shared.model.structs.contains_key(last) {
                            last.to_string()
                        } else {
                            n.clone()
                        }
                    } else {
                        n.clone()
                    }
                }
                // Specialized generic struct that rewrite_ty_struct_insts
                // did not rewrite (e.g. helper arg type): the def is
                // keyed by the mangled instantiation name.
                Ty::StructInst(_, _, _) => {
                    let key = base_ty.key();
                    key.strip_prefix("s_").unwrap_or(&key).to_string()
                }
                _ => return Err(format!("field access on non-struct {}", base_ty.key())),
            };
            let sd = shared
                .model
                .structs
                .get(&sname)
                .ok_or_else(|| format!("unknown struct {sname}"))?;
            let fd = sd
                .fields
                .iter()
                .find(|x| x.name == fname)
                .ok_or_else(|| format!("unknown field {sname}.{fname}"))?;
            let key = format!("ty.{}.f.{fname}.off", Ty::Struct(sname.clone()).key());
            let off = load_layout(builder, shared, state, &key)?;
            let addr = builder.ins().iadd(base_addr, off);
            Ok((addr, fd.ty.clone()))
        }
        syn::Expr::Index(ix) => {
            if let syn::Expr::MethodCall(mc) = &*ix.expr {
                if mc.method == "as_slice" && mc.args.is_empty() {
                    let recv = lower_expr(builder, module, shared, state, &mc.receiver, None)?;
                    let recv_ty = match &recv.ty {
                        Ty::Ref(inner) | Ty::RefMut(inner) => (**inner).clone(),
                        t => t.clone(),
                    };
                    if let Ty::PendingBatch(elem_ty, batch_len) = &recv_ty {
                        let recv_addr = match &recv.kind {
                            ValKind::Addr(a) => *a,
                            _ => return Err("as_slice receiver must be an address".to_string()),
                        };
                        let idx_val = lower_expr(
                            builder,
                            module,
                            shared,
                            state,
                            &ix.index,
                            Some(&Ty::Int(IntTy::usize())),
                        )?;
                        let idx = index_i64(builder, &idx_val)?;
                        let len = batch_len_value(
                            builder, shared, state, &recv_ty, elem_ty, batch_len, recv_addr,
                        )?;
                        let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                        let oob_code = get_oob_code(shared, &recv_ty);
                        let not_in_bounds = builder.ins().icmp_imm_s(IntCC::Equal, in_bounds, 0);
                        emit_cond_fault(builder, state, not_in_bounds, oob_code);
                        let entry =
                            batch_entry_addr(builder, shared, state, elem_ty, recv_addr, idx)?;
                        return Ok((entry, (**elem_ty).clone()));
                    }
                }
            }
            // e.g. `self.pending.peek()[tid]`: peek returns the
            // array by value into a temp; index into that temp.
            let (mut base_addr, mut base_ty) =
                lower_base_place(builder, module, shared, state, &ix.expr)?;
            if let Ty::Ref(inner) | Ty::RefMut(inner) = &base_ty {
                base_ty = (**inner).clone();
            }
            if let Ty::Box(inner) = &base_ty {
                base_addr = builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), base_addr, 0);
                base_ty = (**inner).clone();
            }
            let idx_val = lower_expr(
                builder,
                module,
                shared,
                state,
                &ix.index,
                Some(&Ty::Int(IntTy::usize())),
            )?;
            let idx = index_i64(builder, &idx_val)?;
            if let Ty::Slice(elem_ty) = &base_ty {
                let elem_ty = (**elem_ty).clone();
                let data_ptr = builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), base_addr, 0);
                let len = builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), base_addr, 8);
                let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                let oob_code = get_oob_code(shared, &base_ty);
                let not_in_bounds = builder.ins().icmp_imm_s(IntCC::Equal, in_bounds, 0);
                emit_cond_fault(builder, state, not_in_bounds, oob_code);
                let esize = size_of_ty(builder, shared, state, &elem_ty)?;
                let off = builder.ins().imul(idx, esize);
                let addr = builder.ins().iadd(data_ptr, off);
                return Ok((addr, elem_ty));
            }
            if let Ty::PendingBatch(elem_ty, batch_len) = &base_ty {
                let elem_ty = (**elem_ty).clone();
                let len = batch_len_value(
                    builder, shared, state, &base_ty, &elem_ty, batch_len, base_addr,
                )?;
                let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                let oob_code = get_oob_code(shared, &base_ty);
                let not_in_bounds = builder.ins().icmp_imm_s(IntCC::Equal, in_bounds, 0);
                emit_cond_fault(builder, state, not_in_bounds, oob_code);
                let entry = batch_entry_addr(builder, shared, state, &elem_ty, base_addr, idx)?;
                return Ok((entry, elem_ty));
            }
            if let Ty::Vec(elem_ty) = &base_ty {
                let elem_ty = (**elem_ty).clone();
                let len = vec_len_value(builder, base_addr);
                let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                let oob_code = get_oob_code(shared, &base_ty);
                let not_in_bounds = builder.ins().icmp_imm_s(IntCC::Equal, in_bounds, 0);
                emit_cond_fault(builder, state, not_in_bounds, oob_code);
                let data = vec_data_value(builder, base_addr);
                let esize = size_of_ty(builder, shared, state, &elem_ty)?;
                let off = builder.ins().imul(idx, esize);
                let addr = builder.ins().iadd(data, off);
                return Ok((addr, elem_ty));
            }
            let (elem_ty, _len) = base_ty
                .array_elem()
                .ok_or_else(|| format!("index on non-array {}", base_ty.key()))?;
            let elem_ty = elem_ty.clone();
            let len = match &_len {
                ArrayLen::Const(n) => builder.ins().iconst(types::I64, *n as i64),
                ArrayLen::Param(_) => builder.ins().iconst(types::I64, i64::MAX),
            };
            let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
            let oob_code = get_oob_code(shared, &base_ty);
            let not_in_bounds = builder.ins().icmp_imm_s(IntCC::Equal, in_bounds, 0);
            emit_cond_fault(builder, state, not_in_bounds, oob_code);
            let esize = size_of_ty(builder, shared, state, &elem_ty)?;
            let off = builder.ins().imul(idx, esize);
            let addr = builder.ins().iadd(base_addr, off);
            Ok((addr, elem_ty))
        }
        syn::Expr::Paren(p) => lower_place(builder, module, shared, state, &p.expr),
        syn::Expr::Group(g) => lower_place(builder, module, shared, state, &g.expr),
        _ => Err(format!(
            "unsupported assignment place: {}",
            quote::quote!(#expr)
        )),
    }
}

fn get_oob_code(shared: &mut Shared, ty: &Ty) -> i32 {
    let len = ty.array_elem().and_then(|(_, n)| n.const_val()).unwrap_or(0);
    if let Some(c) = shared.oob_codes.get(&len) {
        return *c;
    }
    let msg = if matches!(ty, Ty::Vec(_) | Ty::PendingBatch(_, _) | Ty::Slice(_)) {
        "index out of bounds: the len is dynamic but the index is out of range".to_string()
    } else {
        format!("index out of bounds: the len is {len} but the index is out of range")
    };
    let code = alloc_fault(shared, "oob", msg);
    shared.oob_codes.insert(len, code);
    code
}

fn lower_expr(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    expr: &syn::Expr,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    // Destination hint: only transparent forms may consume
    // or forward it (see State::dest_hint).
    if !matches!(
        expr,
        syn::Expr::Block(_)
            | syn::Expr::Paren(_)
            | syn::Expr::Group(_)
            | syn::Expr::Match(_)
            | syn::Expr::If(_)
    ) {
        state.dest_hint = None;
    }
    match expr {
        syn::Expr::Lit(l) => lower_lit(builder, module, shared, state, l, expected),
        syn::Expr::Path(p) => lower_path(builder, module, shared, state, p, expected),
        syn::Expr::Unary(u) => lower_unary(builder, module, shared, state, u, expected),
        syn::Expr::Binary(b) => lower_binary(builder, module, shared, state, b, expected),
        syn::Expr::Cast(c) => lower_cast(builder, module, shared, state, c),
        syn::Expr::Field(f) => {
            let (addr, ty) = lower_place(builder, module, shared, state, &syn::Expr::Field(f.clone()))?;
            load_from_addr(builder, &ty, addr)
        }
        syn::Expr::Index(ix) => {
            // Slice-range place value (`bytes[a..b]`, e.g.
            // under try_into): represented as the fat
            // reference, like `&bytes[a..b]`.
            if matches!(&*ix.index, syn::Expr::Range(_)) {
                let ref_expr = syn::Expr::Reference(syn::ExprReference {
                    attrs: Vec::new(),
                    and_token: Default::default(),
                    mutability: None,
                    expr: Box::new(syn::Expr::Index(ix.clone())),
                });
                return lower_expr(builder, module, shared, state, &ref_expr, expected);
            }
            let (addr, ty) = lower_place(builder, module, shared, state, &syn::Expr::Index(ix.clone()))?;
            load_from_addr(builder, &ty, addr)
        }
        syn::Expr::Struct(s) => lower_struct_lit(builder, module, shared, state, s, expected),
        syn::Expr::Tuple(t) => lower_tuple_lit(builder, module, shared, state, t, expected),
        syn::Expr::Array(a) => lower_array_lit(builder, module, shared, state, a, expected),
        syn::Expr::Repeat(r) => lower_repeat_lit(builder, module, shared, state, r, expected),
        syn::Expr::Call(c) => lower_call(builder, module, shared, state, c, expected),
        syn::Expr::MethodCall(m) => lower_method_call(builder, module, shared, state, m, expected),
        syn::Expr::Macro(m) => lower_macro(builder, module, shared, state, &m.mac),
        syn::Expr::If(i) => lower_if(builder, module, shared, state, i, expected),
        syn::Expr::Match(m) => lower_match(builder, module, shared, state, m, expected),
        syn::Expr::While(w) => lower_while(builder, module, shared, state, w),
        syn::Expr::Loop(l) => lower_loop(builder, module, shared, state, l),
        syn::Expr::ForLoop(f) => lower_for(builder, module, shared, state, f),
        syn::Expr::Break(b) => lower_break(builder, state, b),
        syn::Expr::Continue(c) => lower_continue(builder, state, c),
        syn::Expr::Assign(a) => {
            let (addr, ty) = lower_place(builder, module, shared, state, &a.left)?;
            let val = lower_expr(builder, module, shared, state, &a.right, Some(&ty))?;
            let val = coerce_val_state(builder, module, shared, state, &val, &ty)?;
            if let (Ty::Option(pe), Ty::Option(ve)) = (&ty, &val.ty) {
                if approx_size(pe, shared.model) != approx_size(ve, shared.model) {
                    return Err(format!(
                        "Option elem type mismatch in assignment: place {} vs value {}",
                        ty.key(),
                        val.ty.key()
                    ));
                }
            }
            store_value_state(builder, module, shared, state, &val, addr)?;
            Ok(Val {
                ty: Ty::Unit,
                kind: ValKind::Unit,
            })
        }
        syn::Expr::Reference(r) => {
            if let syn::Expr::Index(ix) = &*r.expr {
                if let syn::Expr::Range(range) = &*ix.index {
                    let (base_addr, mut base_ty) =
                        lower_place(builder, module, shared, state, &ix.expr)?;
                    if let Ty::Ref(inner) | Ty::RefMut(inner) = &base_ty {
                        base_ty = (**inner).clone();
                    }
                    // Array base: data at base_addr. Slice
                    // base (`&bytes[a..b]` with bytes: &[u8]):
                    // base_addr is the fat pair slot.
                    let (elem_ty, arr_len, data_base, slice_len) = match &base_ty {
                        Ty::Array(e, l) => ((**e).clone(), Some(l.clone()), base_addr, None),
                        Ty::Slice(e) => {
                            let data = builder.ins().load(
                                types::I64,
                                MemFlagsData::trusted(),
                                base_addr,
                                0,
                            );
                            let len = builder.ins().load(
                                types::I64,
                                MemFlagsData::trusted(),
                                base_addr,
                                8,
                            );
                            ((**e).clone(), None, data, Some(len))
                        }
                        _ => {
                            return Err(format!(
                                "slice range on non-array {}",
                                base_ty.key()
                            ))
                        }
                    };
                    let start_val = match &range.start {
                        Some(e) => lower_expr(
                            builder,
                            module,
                            shared,
                            state,
                            e,
                            Some(&Ty::Int(IntTy::usize())),
                        )?,
                        None => Val {
                            ty: Ty::Int(IntTy::usize()),
                            kind: ValKind::Scalar(builder.ins().iconst(types::I64, 0)),
                        },
                    };
                    let start = index_i64(builder, &start_val)?;
                    let end = match &range.end {
                        Some(e) => {
                            let v = lower_expr(
                                builder,
                                module,
                                shared,
                                state,
                                e,
                                Some(&Ty::Int(IntTy::usize())),
                            )?;
                            index_i64(builder, &v)?
                        }
                        None => match (&arr_len, slice_len) {
                            (_, Some(len)) => len,
                            (Some(ArrayLen::Const(n)), _) => {
                                builder.ins().iconst(types::I64, *n as i64)
                            }
                            (Some(ArrayLen::Param(_)), _) => {
                                let key = format!("ty.{}.len", base_ty.key());
                                load_layout(builder, shared, state, &key)?
                            }
                            (None, None) => {
                                return Err("slice range end unknown".to_string())
                            }
                        },
                    };
                    let esize = size_of_ty(builder, shared, state, &elem_ty)?;
                    let off = builder.ins().imul(start, esize);
                    let data_ptr = builder.ins().iadd(data_base, off);
                    let count = builder.ins().isub(end, start);
                    let fat_ty = Ty::Array(
                        Box::new(Ty::Int(IntTy::usize())),
                        ArrayLen::Const(2),
                    );
                    let fat = alloc_local(builder, state, &fat_ty, shared.model)?;
                    builder.ins().store(MemFlagsData::trusted(), data_ptr, fat, 0);
                    builder.ins().store(MemFlagsData::trusted(), count, fat, 8);
                    let ty = Ty::Ref(Box::new(Ty::Slice(Box::new(elem_ty))));
                    return Ok(Val { ty, kind: ValKind::Addr(fat) });
                }
            }
            // `&(bi >> 12)`: a reference to a temporary value,
            // not a place. Materialize it in a local slot
            // (which outlives the function body, so temporary
            // lifetime extension is covered). Place
            // expressions keep the exact place address.
            let is_place = match &*r.expr {
                syn::Expr::Path(_)
                | syn::Expr::Field(_)
                | syn::Expr::Index(_) => true,
                syn::Expr::Unary(u) => matches!(u.op, syn::UnOp::Deref(_)),
                syn::Expr::Paren(p) => matches!(
                    &*p.expr,
                    syn::Expr::Path(_) | syn::Expr::Field(_) | syn::Expr::Index(_)
                ),
                syn::Expr::Group(g) => matches!(
                    &*g.expr,
                    syn::Expr::Path(_) | syn::Expr::Field(_) | syn::Expr::Index(_)
                ),
                _ => false,
            };
            if !is_place {
                let inner_expected = match expected {
                    Some(Ty::Ref(inner) | Ty::RefMut(inner)) => {
                        Some((**inner).clone())
                    }
                    _ => None,
                };
                let val = lower_expr(
                    builder,
                    module,
                    shared,
                    state,
                    &r.expr,
                    inner_expected.as_ref(),
                )?;
                if matches!(val.ty, Ty::Ref(_) | Ty::RefMut(_)) {
                    return Err(
                        "reference to a reference temporary is not supported"
                            .to_string(),
                    );
                }
                let addr = alloc_local(builder, state, &val.ty, shared.model)?;
                store_value_state(builder, module, shared, state, &val, addr)?;
                let ty = if r.mutability.is_some() {
                    Ty::RefMut(Box::new(val.ty))
                } else {
                    Ty::Ref(Box::new(val.ty))
                };
                return Ok(Val { ty, kind: ValKind::Addr(addr) });
            }
            let (addr, inner_ty) = lower_place(builder, module, shared, state, &r.expr)?;
            let ty = if r.mutability.is_some() {
                Ty::RefMut(Box::new(inner_ty))
            } else {
                Ty::Ref(Box::new(inner_ty))
            };
            Ok(Val { ty, kind: ValKind::Addr(addr) })
        }
        syn::Expr::Paren(p) => lower_expr(builder, module, shared, state, &p.expr, expected),
        syn::Expr::Group(g) => lower_expr(builder, module, shared, state, &g.expr, expected),
        syn::Expr::Block(b) => lower_block(builder, module, shared, state, &b.block, expected),
        syn::Expr::Try(t) => {
            let val = lower_expr(builder, module, shared, state, &t.expr, None)?;
            if val.ty.is_option() {
                if !state.ret_ty.is_option() {
                    return Err("`?` on Option in non-Option-returning function".to_string());
                }
                let elem = val.ty.option_elem().cloned().unwrap();
                let opt_addr = val_ptr(builder, module, shared, state, &val)?;
                let is_some = opt_is_some(builder, opt_addr);
                let some_block = new_block(builder, state);
                let none_block = new_block(builder, state);
                builder.ins().brif(is_some, some_block, &[], none_block, &[]);
                state.terminated = true;
                switch_block(builder, state, none_block);
                let ret_ty = state.ret_ty.clone();
                let none_addr = alloc_local(builder, state, &ret_ty, shared.model)?;
                tagged_make(builder, shared, state, &ret_ty, 0, None, none_addr)?;
                let none_val = Val { ty: ret_ty, kind: ValKind::Addr(none_addr) };
                store_value_state(builder, module, shared, state, &none_val, state.out_ptr)?;
                let zero = builder.ins().iconst(types::I32, 0);
                builder.ins().return_(&[zero]);
                state.terminated = true;
                switch_block(builder, state, some_block);
                let tmp = alloc_local(builder, state, &elem, shared.model)?;
                tagged_payload_copy(
                    builder, shared, state, &val.ty.clone(), opt_addr, tmp, &elem, 1,
                )?;
                load_from_addr(builder, &elem, tmp)
            } else if let Ty::Result(ok, err) = &val.ty {
                let (ok, err) = ((**ok).clone(), (**err).clone());
                let res_ty = val.ty.clone();
                let res_addr = val_ptr(builder, module, shared, state, &val)?;
                let is_ok = res_is_ok(builder, res_addr);
                let ok_block = new_block(builder, state);
                let err_block = new_block(builder, state);
                let merge_block = new_block(builder, state);
                builder.ins().brif(is_ok, ok_block, &[], err_block, &[]);
                state.terminated = true;
                switch_block(builder, state, err_block);
                let ret_ty = state.ret_ty.clone();
                let Ty::Result(_, ret_err) = &ret_ty else {
                    return Err("`?` on Result in function not returning Result".to_string());
                };
                if **ret_err != err {
                    return Err(format!("`?` error type mismatch: {} vs {}", err.key(), ret_err.key()));
                }
                let err_addr = alloc_local(builder, state, &ret_ty, shared.model)?;
                if matches!(err, Ty::Unit) {
                    tagged_make(builder, shared, state, &ret_ty, 1, None, err_addr)?;
                } else {
                    let tmp = alloc_local(builder, state, &err, shared.model)?;
                    tagged_payload_copy(
                        builder, shared, state, &res_ty, res_addr, tmp, &err, 1,
                    )?;
                    tagged_make(
                        builder, shared, state, &ret_ty, 1, Some((&err, tmp)), err_addr,
                    )?;
                }
                let err_val = Val { ty: ret_ty, kind: ValKind::Addr(err_addr) };
                store_value_state(builder, module, shared, state, &err_val, state.out_ptr)?;
                let zero = builder.ins().iconst(types::I32, 0);
                builder.ins().return_(&[zero]);
                state.terminated = true;
                switch_block(builder, state, ok_block);
                if matches!(ok, Ty::Unit) {
                    builder.ins().jump(merge_block, &[]);
                    state.terminated = true;
                    switch_block(builder, state, merge_block);
                    Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
                } else {
                    let tmp = alloc_local(builder, state, &ok, shared.model)?;
                    tagged_payload_copy(
                        builder, shared, state, &res_ty, res_addr, tmp, &ok, 0,
                    )?;
                    let out = load_from_addr(builder, &ok, tmp)?;
                    builder.ins().jump(merge_block, &[]);
                    state.terminated = true;
                    switch_block(builder, state, merge_block);
                    Ok(out)
                }
            } else {
                Err(format!("unsupported `?` on {}", val.ty.key()))
            }
        }
        syn::Expr::Return(r) => {
            let val = match &r.expr {
                Some(e) => {
                    // out_ptr is external storage, never a
                    // local slot the value expression reads.
                    if !state.ret_ty.is_unit() {
                        state.dest_hint = Some((state.ret_ty.clone(), state.out_ptr));
                    }
                    let v = lower_expr(builder, module, shared, state, e, Some(&state.ret_ty.clone()));
                    state.dest_hint = None;
                    Some(v?)
                }
                None => None,
            };
            if !state.ret_ty.is_unit() {
                if let Some(v) = val {
                    let ret_ty = state.ret_ty.clone();
                    let v = coerce_val_state(builder, module, shared, state, &v, &ret_ty)?;
                    store_value_state(builder, module, shared, state, &v, state.out_ptr)?;
                }
            }
            let zero = builder.ins().iconst(types::I32, 0);
            builder.ins().return_(&[zero]);
            state.terminated = true;
            Ok(Val {
                ty: Ty::Unit,
                kind: ValKind::Unit,
            })
        }
        _ => Err(format!(
            "unsupported expression: {}",
            quote::quote!(#expr)
        )),
    }
}

fn lower_lit(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    l: &syn::ExprLit,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    match &l.lit {
        syn::Lit::Int(i) => {
            let ty = if let Some(t) = int_ty_from_suffix(i.suffix()) {
                t
            } else {
                match expected {
                    Some(Ty::Int(it)) => Ty::Int(*it),
                    _ => Ty::Int(IntTy::new(true, 32)),
                }
            };
            // Parse as u128 and keep the bit pattern: the
            // u128 mask literal 0xffff...ffff (sail-generated
            // bitfield code) does not fit i128, and rejecting
            // it failed ~300 isa helpers into rustc fallback.
            let v = i
                .base10_parse::<u128>()
                .map_err(|e| format!("bad int literal: {e}"))? as i128;
            let val = emit_iconst(builder, &ty, v)?;
            Ok(Val {
                ty,
                kind: ValKind::Scalar(val),
            })
        }
        syn::Lit::Bool(b) => {
            let val = builder.ins().iconst(types::I8, if b.value { 1 } else { 0 });
            Ok(Val {
                ty: Ty::Bool,
                kind: ValKind::Scalar(val),
            })
        }
        syn::Lit::Float(f) => {
            let ty = if f.suffix() == "f32" { Ty::Float(32) } else { Ty::Float(64) };
            let v: f64 = f
                .base10_parse()
                .map_err(|e| format!("bad float literal: {e}"))?;
            let val = if ty == Ty::Float(32) {
                builder.ins().f32const(v as f32)
            } else {
                builder.ins().f64const(v)
            };
            Ok(Val { ty, kind: ValKind::Scalar(val) })
        }
        syn::Lit::Str(s) => {
            // Materialize the &'static str fat pointer: bytes
            // in a local data object, (ptr, len) in a fat
            // slot. Dropping the contents here (the old
            // Ty::Str/Unit value) silently turned every
            // literal argument into an empty/garbage string
            // at shim and plain-method boundaries.
            let text = s.value();
            let bytes = text.as_bytes();
            let name = format!(
                "__cl_strlit_{:016x}_{}",
                crate::hash::fast_hash_str(&text),
                shared.str_lit_counter
            );
            shared.str_lit_counter += 1;
            let data_id = module
                .declare_data(&name, Linkage::Local, false, false)
                .map_err(|e| format!("declare str literal data: {e}"))?;
            let mut desc = DataDescription::new();
            // Keep a non-empty object even for "" so the data
            // pointer is a valid, aligned address.
            let mut init = bytes.to_vec();
            if init.is_empty() {
                init.push(0);
            }
            desc.define(init.into_boxed_slice());
            desc.set_align(1);
            module
                .define_data(data_id, &desc)
                .map_err(|e| format!("define str literal data: {e}"))?;
            shared.data_decls.push((
                data_id.as_u32(),
                name.clone(),
                if bytes.is_empty() { vec![0] } else { bytes.to_vec() },
            ));
            let gv = module.declare_data_in_func(data_id, builder.func);
            let data_ptr = builder.ins().symbol_value(types::I64, gv);
            let ty = Ty::Str;
            let fat = alloc_local(builder, state, &ty, shared.model)?;
            builder.ins().store(MemFlagsData::trusted(), data_ptr, fat, 0);
            let len = builder.ins().iconst(types::I64, bytes.len() as i64);
            builder.ins().store(MemFlagsData::trusted(), len, fat, 8);
            Ok(Val { ty, kind: ValKind::Addr(fat) })
        }
        syn::Lit::ByteStr(s) => {
            // b"..." as &'static [u8]: same fat-pair
            // materialization as a str literal.
            let bytes = s.value();
            let name = format!(
                "__cl_bytelit_{:016x}_{}",
                crate::hash::fast_hash_str(&String::from_utf8_lossy(&bytes)),
                shared.str_lit_counter
            );
            shared.str_lit_counter += 1;
            let data_id = module
                .declare_data(&name, Linkage::Local, false, false)
                .map_err(|e| format!("declare byte literal data: {e}"))?;
            let mut desc = DataDescription::new();
            let mut init = bytes.clone();
            if init.is_empty() {
                init.push(0);
            }
            desc.define(init.into_boxed_slice());
            desc.set_align(1);
            module
                .define_data(data_id, &desc)
                .map_err(|e| format!("define byte literal data: {e}"))?;
            shared.data_decls.push((
                data_id.as_u32(),
                name.clone(),
                if bytes.is_empty() { vec![0] } else { bytes.clone() },
            ));
            let gv = module.declare_data_in_func(data_id, builder.func);
            let data_ptr = builder.ins().symbol_value(types::I64, gv);
            let ty = Ty::Ref(Box::new(Ty::Slice(Box::new(Ty::Int(IntTy::new(false, 8))))));
            let fat_ty = Ty::Array(Box::new(Ty::Int(IntTy::usize())), ArrayLen::Const(2));
            let fat = alloc_local(builder, state, &fat_ty, shared.model)?;
            builder.ins().store(MemFlagsData::trusted(), data_ptr, fat, 0);
            let len = builder.ins().iconst(types::I64, bytes.len() as i64);
            builder.ins().store(MemFlagsData::trusted(), len, fat, 8);
            Ok(Val { ty, kind: ValKind::Addr(fat) })
        }
        _ => Err(format!("unsupported literal: {}", quote::quote!(#l))),
    }
}

fn resolve_enum_variant(
    shared: &Shared,
    state: &State,
    p: &syn::ExprPath,
    expected: Option<&Ty>,
) -> Option<(Ty, String, Vec<Ty>)> {
    let segs: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
    for i in 0..segs.len().saturating_sub(1) {
        let mut ename = segs[i].clone();
        if ename == "Self" {
            if let Some(t) = &state.impl_type {
                ename = t.clone();
            }
        }
        if let Some(target) = shared.model.type_aliases.get(&ename) {
            ename = target.clone();
        }
        let Some(ed) = shared.model.enums.get(&ename) else {
            continue;
        };
        let vname = segs[i + 1].clone();
        if !ed.variants.iter().any(|v| v == &vname) {
            continue;
        }
        let raw_fields = ed.variant_fields.get(&vname).cloned().unwrap_or_default();
        if ed.is_generic {
            let args = match expected {
                Some(Ty::EnumInst(n, ts)) if n == &ename => ts.clone(),
                _ => return None,
            };
            let mut map = FastMap::default();
            for (tp, arg) in ed.type_params.iter().zip(args.iter()) {
                map.insert(tp.clone(), arg.clone());
            }
            let fields = raw_fields
                .iter()
                .map(|t| subst_ty_simple(t, &map))
                .collect();
            return Some((Ty::EnumInst(ename, args), vname, fields));
        }
        return Some((Ty::Enum(ename), vname, raw_fields));
    }
    None
}

fn subst_ty_simple(ty: &Ty, map: &FastMap<String, Ty>) -> Ty {
    match ty {
        Ty::Param(n) => map.get(n).cloned().unwrap_or_else(|| ty.clone()),
        Ty::Array(e, l) => Ty::Array(Box::new(subst_ty_simple(e, map)), l.clone()),
        Ty::Vec(e) => Ty::Vec(Box::new(subst_ty_simple(e, map))),
        Ty::PendingBatch(e, l) => Ty::PendingBatch(Box::new(subst_ty_simple(e, map)), l.clone()),
        Ty::Bits(l) => Ty::Bits(l.clone()),
        Ty::Tuple(es) => Ty::Tuple(es.iter().map(|e| subst_ty_simple(e, map)).collect()),
        Ty::Option(e) => Ty::Option(Box::new(subst_ty_simple(e, map))),
        Ty::Pending(e) => Ty::Pending(Box::new(subst_ty_simple(e, map))),
        Ty::Next(e) => Ty::Next(Box::new(subst_ty_simple(e, map))),
        Ty::Poison(e) => Ty::Poison(Box::new(subst_ty_simple(e, map))),
        Ty::Probe(e) => Ty::Probe(Box::new(subst_ty_simple(e, map))),
        Ty::Caller(a, r) => Ty::Caller(
            Box::new(subst_ty_simple(a, map)),
            Box::new(subst_ty_simple(r, map)),
        ),
        Ty::LatencyCaller(a, r) => Ty::LatencyCaller(
            Box::new(subst_ty_simple(a, map)),
            Box::new(subst_ty_simple(r, map)),
        ),
        Ty::Ref(e) => Ty::Ref(Box::new(subst_ty_simple(e, map))),
        Ty::RefMut(e) => Ty::RefMut(Box::new(subst_ty_simple(e, map))),
        Ty::StructInst(n, ts, cs) => Ty::StructInst(
            n.clone(),
            ts.iter().map(|t| subst_ty_simple(t, map)).collect(),
            cs.clone(),
        ),
        Ty::EnumInst(n, ts) => Ty::EnumInst(
            n.clone(),
            ts.iter().map(|t| subst_ty_simple(t, map)).collect(),
        ),
        _ => ty.clone(),
    }
}

/// Lower a module const reference. Scalar consts the
/// frontend evaluator resolved are immediates; non-scalar
/// consts and scalar consts whose initializer did not
/// evaluate (e.g. `privileged_isa_version_ge(..)` const-fn
/// calls, whose placeholder value is 0) are materialized
/// by a frontend-emitted `__cl_const_*` definition that
/// lowers the initializer (batch 6), on the plain-call ABI
/// `(0, out, desc) -> i32`. A const whose initializer does
/// not lower keeps the stub shim under the same name/ABI
/// (recorded in `const_fallbacks`).
fn lower_const_value(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    c: &crate::model::ConstDef,
) -> Result<Val, String> {
    let ty = rewrite_ty_struct_insts(&c.ty, &shared.model.structs);
    if ty.is_scalar() && c.value_known {
        let v = emit_iconst(builder, &ty, c.value)?;
        return Ok(Val {
            ty,
            kind: ValKind::Scalar(v),
        });
    }
    let addr = alloc_local(builder, state, &ty, shared.model)?;
    shared.const_used.insert(c.name.clone());
    let fname = format!("__cl_const_{}", crate::layouts::sanitize(&c.name));
    let zero = builder.ins().iconst(types::I64, 0);
    let _ = call_extern(
        builder,
        module,
        shared,
        &fname,
        &[types::I64, types::I64, types::I64],
        &[types::I32],
        &[zero, addr, state.desc],
    )?;
    if ty.is_scalar() {
        let v = load_scalar(
            builder,
            &Val {
                ty: ty.clone(),
                kind: ValKind::Addr(addr),
            },
        )?;
        return Ok(Val {
            ty,
            kind: ValKind::Scalar(v),
        });
    }
    Ok(Val {
        ty,
        kind: ValKind::Addr(addr),
    })
}

fn lower_path(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    p: &syn::ExprPath,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    if p.path.segments.len() == 2 && p.path.segments[0].ident == "Bits" {
        let vname = p.path.segments[1].ident.to_string();
        if vname == "ZERO" || vname == "ONES" {
            let n = bits_width_from_seg(&p.path.segments[0], shared, state, expected)?;
            shared.bits_widths.insert(n);
            let ty = Ty::Bits(ArrayLen::Const(n));
            let addr = alloc_local(builder, state, &ty, shared.model)?;
            let fname = format!("{}_zero", bits_prefix(n));
            let fname = if vname == "ONES" {
                format!("{}_ones", bits_prefix(n))
            } else {
                fname
            };
            let _ = call_extern(
                builder,
                module,
                shared,
                &fname,
                &[types::I64],
                &[],
                &[addr],
            )?;
            return Ok(Val { ty, kind: ValKind::Addr(addr) });
        }
    }
    if p.path.segments.len() == 1 {
        let name = p.path.segments[0].ident.to_string();
        if name == "self" {
            return Ok(Val {
                ty: Ty::Struct(state.comp_name.clone()),
                kind: ValKind::Addr(state.self_ptr),
            });
        }
        if let Some(l) = state.lookup(&name) {
            if matches!(l.ty, Ty::Ref(_) | Ty::RefMut(_)) {
                if is_fat_ref(&l.ty) {
                    return Ok(Val {
                        ty: l.ty,
                        kind: ValKind::Addr(l.addr),
                    });
                }
                let ptr = builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), l.addr, 0);
                return Ok(Val {
                    ty: l.ty,
                    kind: ValKind::Addr(ptr),
                });
            }
            if l.ty.is_scalar() {
                let v = builder
                    .ins()
                    .load(cl_type(&l.ty)?, MemFlagsData::trusted(), l.addr, 0);
                return Ok(Val {
                    ty: l.ty,
                    kind: ValKind::Scalar(v),
                });
            }
            return Ok(Val {
                ty: l.ty,
                kind: ValKind::Addr(l.addr),
            });
        }
        if let Some(v) = state.const_values.get(&name).copied() {
            let ty = state
                .const_types
                .get(&name)
                .cloned()
                .unwrap_or(Ty::Int(IntTy::usize()));
            let val = emit_iconst(builder, &ty, v)?;
            return Ok(Val {
                ty,
                kind: ValKind::Scalar(val),
            });
        }
        if let Some(c) = const_lookup(shared, &name).cloned() {
            return lower_const_value(builder, module, shared, state, &c);
        }
        if name == "None" {
            // No expected type (e.g. `let mut x = None; x = Some(..)`):
            // default to Option<usize>; assignment lowering validates
            // that later stores have a layout-compatible elem type,
            // otherwise the function falls back honestly.
            let ty = expected
                .cloned()
                .unwrap_or_else(|| Ty::Option(Box::new(Ty::Int(IntTy::usize()))));
            if !ty.is_option() {
                return Err("None used with non-Option expected type".to_string());
            }
            let addr = alloc_local(builder, state, &ty, shared.model)?;
            tagged_make(builder, shared, state, &ty, 0, None, addr)?;
            return Ok(Val {
                ty,
                kind: ValKind::Addr(addr),
            });
        }
        return Err(format!("unknown path `{name}`"));
    }
    if p.path.segments.len() == 2 {
        let tname = p.path.segments[0].ident.to_string();
        let cname = p.path.segments[1].ident.to_string();
        if let Some(ty) = int_ty_from_suffix(&tname) {
            let it = ty.int().unwrap();
            let v: Option<i128> = match cname.as_str() {
                "BITS" => Some(it.bits as i128),
                "MAX" => Some(if it.signed {
                    if it.bits >= 128 { i128::MAX } else { (1i128 << (it.bits - 1)) - 1 }
                } else if it.bits >= 128 {
                    u128::MAX as i128
                } else {
                    (1i128 << it.bits) - 1
                }),
                "MIN" => Some(if it.signed {
                    if it.bits >= 128 { i128::MIN } else { -(1i128 << (it.bits - 1)) }
                } else {
                    0
                }),
                _ => None,
            };
            if let Some(v) = v {
                // BITS is u32 in Rust; MAX/MIN have the int type itself.
                let out_ty = if cname == "BITS" {
                    Ty::Int(IntTy::new(false, 32))
                } else {
                    ty
                };
                let val = emit_iconst(builder, &out_ty, v)?;
                return Ok(Val { ty: out_ty, kind: ValKind::Scalar(val) });
            }
        }
        if let Some((ty, expr)) = shared
            .model
            .assoc_consts
            .get(&(tname, cname))
            .cloned()
        {
            return lower_expr(builder, module, shared, state, &expr, Some(&ty));
        }
    }
    if let Some((ety, vname, fields)) = resolve_enum_variant(shared, state, p, expected) {
        if fields.is_empty() {
            return Ok(Val {
                ty: ety.clone(),
                kind: ValKind::EnumConst {
                    enum_key: ety.key(),
                    variant: vname,
                },
            });
        }
    }
    // Qualified const path: crate::cl::params::CLUSTER_VECTOR etc.
    if p.path.segments.len() > 1 {
        let segs: Vec<String> = p
            .path
            .segments
            .iter()
            .map(|x| x.ident.to_string())
            .collect();
        if let Some(c) = const_lookup_path(shared, state, &segs).cloned() {
            return lower_const_value(builder, module, shared, state, &c);
        }
    }
    Err(format!("unsupported path {}", quote::quote!(#p)))
}

fn lower_unary(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    u: &syn::ExprUnary,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    match u.op {
        syn::UnOp::Deref(_) => {
            let (addr, ty) = lower_place(builder, module, shared, state, &syn::Expr::Unary(u.clone()))?;
            if ty.is_scalar() {
                let v = builder.ins().load(cl_type(&ty)?, MemFlagsData::trusted(), addr, 0);
                Ok(Val { ty, kind: ValKind::Scalar(v) })
            } else {
                Ok(Val { ty, kind: ValKind::Addr(addr) })
            }
        }
        syn::UnOp::Not(_) => {
            // `!0x600` in a u64 context is bitwise-not of a u64
            // literal, not bool-not: propagate an integer/Bits
            // expected type instead of forcing Bool (which
            // defaulted the literal to i32 and produced a
            // verifier type mismatch downstream).
            let exp = match expected {
                Some(t) if t.is_int() || matches!(t, Ty::Bits(_)) => Some(t),
                _ => None,
            };
            let bool_ty = Ty::Bool;
            let v = lower_expr(
                builder,
                module,
                shared,
                state,
                &u.expr,
                exp.or(Some(&bool_ty)),
            )?;
            if let Ty::Bits(ArrayLen::Const(n)) = &v.ty {
                let n = *n;
                shared.bits_widths.insert(n);
                let vp = val_ptr(builder, module, shared, state, &v)?;
                let out_ty = Ty::Bits(ArrayLen::Const(n));
                let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                let fname = format!("{}_not", bits_prefix(n));
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64, types::I64],
                    &[],
                    &[vp, out_addr],
                )?;
                return Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) });
            }
            let s = load_scalar(builder, &v)?;
            if let Some(it) = v.ty.int() {
                let r = builder.ins().bnot(s);
                let _ = it;
                return Ok(Val {
                    ty: v.ty.clone(),
                    kind: ValKind::Scalar(r),
                });
            }
            let zero = builder.ins().iconst(types::I8, 0);
            let r = builder.ins().icmp(IntCC::Equal, s, zero);
            Ok(Val {
                ty: Ty::Bool,
                kind: ValKind::Scalar(r),
            })
        }
        syn::UnOp::Neg(_) => {
            let v = lower_expr(builder, module, shared, state, &u.expr, expected)?;
            if let Ty::Bits(ArrayLen::Const(n)) = &v.ty {
                let n = *n;
                shared.bits_widths.insert(n);
                let vp = val_ptr(builder, module, shared, state, &v)?;
                let out_ty = Ty::Bits(ArrayLen::Const(n));
                let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                let fname = format!("{}_neg", bits_prefix(n));
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64, types::I64],
                    &[],
                    &[vp, out_addr],
                )?;
                return Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) });
            }
            let ty = v.ty.clone();
            let it = ty.int().ok_or("negation on non-integer")?;
            let s = load_scalar(builder, &v)?;
            if it.signed {
                let min = if it.bits == 128 {
                    emit_iconst(builder, &ty, i128::MIN)?
                } else {
                    let m = if it.bits == 64 {
                        i64::MIN
                    } else {
                        -(1i64 << (it.bits - 1))
                    };
                    emit_iconst(builder, &ty, m as i128)?
                };
                let is_min = builder.ins().icmp(IntCC::Equal, s, min);
                emit_cond_fault(builder, state, is_min, FAULT_NEG_OVERFLOW);
            }
            let r = builder.ins().ineg(s);
            Ok(Val {
                ty,
                kind: ValKind::Scalar(r),
            })
        }
        _ => Err("unsupported unary op".to_string()),
    }
}

/// Equality of two values of the same aggregate type at the
/// given addresses. Structs go through a stub shim running
/// the real `==` (exact for derived and manual `PartialEq`,
/// padding, and non-scalar fields); tuples/arrays/references
/// recurse elementwise. Anything else is an honest error.
fn lower_eq_at(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    ty: &Ty,
    laddr: Value,
    raddr: Value,
) -> Result<Value, String> {
    match ty {
        Ty::Bool | Ty::Int(_) => {
            let lv = builder
                .ins()
                .load(cl_type(ty)?, MemFlagsData::trusted(), laddr, 0);
            let rv = builder
                .ins()
                .load(cl_type(ty)?, MemFlagsData::trusted(), raddr, 0);
            Ok(builder.ins().icmp(IntCC::Equal, lv, rv))
        }
        Ty::Float(_) => {
            let lv = builder
                .ins()
                .load(cl_type(ty)?, MemFlagsData::trusted(), laddr, 0);
            let rv = builder
                .ins()
                .load(cl_type(ty)?, MemFlagsData::trusted(), raddr, 0);
            Ok(builder.ins().fcmp(
                cranelift_codegen::ir::condcodes::FloatCC::Equal,
                lv,
                rv,
            ))
        }
        Ty::Unit => Ok(builder.ins().iconst(types::I8, 1)),
        Ty::Struct(name) => {
            // Fieldwise equality at canonical offsets
            // (batch 4d). Derived PartialEq semantics; a
            // manual PartialEq impl would diverge (none in
            // Nova/stdlib; documented caveat).
            let sd = shared
                .model
                .structs
                .get(name)
                .cloned()
                .ok_or_else(|| format!("comparison on unknown struct {name}"))?;
            let mut acc = builder.ins().iconst(types::I8, 1);
            for fd in &sd.fields {
                let key = format!("ty.{}.f.{}.off", ty.key(), fd.name);
                let off = load_layout(builder, shared, state, &key)?;
                let la = builder.ins().iadd(laddr, off);
                let ra = builder.ins().iadd(raddr, off);
                let c = lower_eq_at(builder, module, shared, state, &fd.ty, la, ra)?;
                acc = builder.ins().band(acc, c);
            }
            Ok(acc)
        }
        Ty::Tuple(elems) => {
            let elems = elems.clone();
            let offsets = tuple_offsets_dynamic(builder, shared, state, &elems)?;
            let mut acc = builder.ins().iconst(types::I8, 1);
            for (i, ety) in elems.iter().enumerate() {
                let la = builder.ins().iadd(laddr, offsets[i]);
                let ra = builder.ins().iadd(raddr, offsets[i]);
                let c = lower_eq_at(builder, module, shared, state, ety, la, ra)?;
                acc = builder.ins().band(acc, c);
            }
            Ok(acc)
        }
        Ty::Array(elem, len) => {
            let n = len
                .const_val()
                .ok_or_else(|| "comparison on array with parametric length".to_string())?;
            let elem = (**elem).clone();
            let esize = size_of_ty(builder, shared, state, &elem)?;
            let mut acc = builder.ins().iconst(types::I8, 1);
            for i in 0..n {
                let off = builder.ins().imul_imm_s(esize, i as i64);
                let la = builder.ins().iadd(laddr, off);
                let ra = builder.ins().iadd(raddr, off);
                let c = lower_eq_at(builder, module, shared, state, &elem, la, ra)?;
                acc = builder.ins().band(acc, c);
            }
            Ok(acc)
        }
        Ty::Option(elem) => {
            // Both-None, or both-Some with equal payloads. The
            // payload compare runs only in the both-Some branch:
            // comparing an uninitialized None payload (e.g.
            // dereferencing a garbage Box) would be unsound.
            let ltag = load_tag(builder, laddr);
            let rtag = load_tag(builder, raddr);
            let same_disc = builder.ins().icmp(IntCC::Equal, ltag, rtag);
            let res_addr = alloc_local(builder, state, &Ty::Bool, shared.model)?;
            builder.ins().store(MemFlagsData::trusted(), same_disc, res_addr, 0);
            let l_some = builder.ins().icmp_imm_s(IntCC::NotEqual, ltag, 0);
            let r_some = builder.ins().icmp_imm_s(IntCC::NotEqual, rtag, 0);
            let both_some = builder.ins().band(l_some, r_some);
            let some_block = new_block(builder, state);
            let merge_block = new_block(builder, state);
            builder.ins().brif(both_some, some_block, &[], merge_block, &[]);
            state.terminated = true;
            switch_block(builder, state, some_block);
            let ltmp = alloc_local(builder, state, elem, shared.model)?;
            let rtmp = alloc_local(builder, state, elem, shared.model)?;
            tagged_payload_copy(builder, shared, state, ty, laddr, ltmp, elem, 1)?;
            tagged_payload_copy(builder, shared, state, ty, raddr, rtmp, elem, 1)?;
            let payload_eq = lower_eq_at(builder, module, shared, state, elem, ltmp, rtmp)?;
            if !state.terminated {
                builder.ins().store(MemFlagsData::trusted(), payload_eq, res_addr, 0);
                builder.ins().jump(merge_block, &[]);
                state.terminated = true;
            }
            switch_block(builder, state, merge_block);
            Ok(builder.ins().load(types::I8, MemFlagsData::trusted(), res_addr, 0))
        }
        Ty::Bits(ArrayLen::Const(n)) => {
            let n = *n;
            shared.bits_widths.insert(n);
            let fname = format!("{}_cmp", bits_prefix(n));
            let res = call_extern(
                builder,
                module,
                shared,
                &fname,
                &[types::I64, types::I64],
                &[types::I32],
                &[laddr, raddr],
            )?;
            Ok(builder.ins().icmp_imm_s(IntCC::Equal, res[0], 0))
        }
        Ty::Slice(_) | Ty::Str => {
            // Fat pairs at laddr/raddr: equal lengths and
            // elementwise equality (bytewise for str).
            let elem = match ty {
                Ty::Slice(e) => (**e).clone(),
                _ => Ty::Int(IntTy::new(false, 8)),
            };
            let lptr = builder.ins().load(types::I64, MemFlagsData::trusted(), laddr, 0);
            let llen = builder.ins().load(types::I64, MemFlagsData::trusted(), laddr, 8);
            let rptr = builder.ins().load(types::I64, MemFlagsData::trusted(), raddr, 0);
            let rlen = builder.ins().load(types::I64, MemFlagsData::trusted(), raddr, 8);
            let same_len = builder.ins().icmp(IntCC::Equal, llen, rlen);
            let res_addr = alloc_local(builder, state, &Ty::Bool, shared.model)?;
            builder.ins().store(MemFlagsData::trusted(), same_len, res_addr, 0);
            let idx_addr = alloc_local(builder, state, &Ty::Int(IntTy::usize()), shared.model)?;
            let zero = builder.ins().iconst(types::I64, 0);
            builder.ins().store(MemFlagsData::trusted(), zero, idx_addr, 0);
            let esize = size_of_ty(builder, shared, state, &elem)?;
            let loop_block = new_block(builder, state);
            let body_block = new_block(builder, state);
            let merge_block = new_block(builder, state);
            builder.ins().brif(same_len, loop_block, &[], merge_block, &[]);
            state.terminated = true;
            switch_block(builder, state, loop_block);
            let idx = builder.ins().load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
            let more = builder.ins().icmp(IntCC::UnsignedLessThan, idx, llen);
            builder.ins().brif(more, body_block, &[], merge_block, &[]);
            state.terminated = true;
            switch_block(builder, state, body_block);
            let idx = builder.ins().load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
            let off = builder.ins().imul(idx, esize);
            let la = builder.ins().iadd(lptr, off);
            let ra = builder.ins().iadd(rptr, off);
            let c = lower_eq_at(builder, module, shared, state, &elem, la, ra)?;
            let one = builder.ins().iconst(types::I64, 1);
            let next = builder.ins().iadd(idx, one);
            builder.ins().store(MemFlagsData::trusted(), next, idx_addr, 0);
            if !state.terminated {
                builder.ins().store(MemFlagsData::trusted(), c, res_addr, 0);
                builder.ins().brif(c, loop_block, &[], merge_block, &[]);
                state.terminated = true;
            }
            switch_block(builder, state, merge_block);
            Ok(builder.ins().load(types::I8, MemFlagsData::trusted(), res_addr, 0))
        }
        Ty::Box(inner) => {
            let inner = (**inner).clone();
            let lp = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), laddr, 0);
            let rp = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), raddr, 0);
            lower_eq_at(builder, module, shared, state, &inner, lp, rp)
        }
        Ty::Ref(inner) | Ty::RefMut(inner) => {
            // `&x == &y` compares pointees; the stored value
            // at each address is the pointee pointer.
            let inner = (**inner).clone();
            if matches!(inner, Ty::Slice(_) | Ty::Str) {
                // Stored fat pair inline at each address.
                return lower_eq_at(builder, module, shared, state, &inner, laddr, raddr);
            }
            let lp = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), laddr, 0);
            let rp = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), raddr, 0);
            lower_eq_at(builder, module, shared, state, &inner, lp, rp)
        }
        Ty::Enum(name) | Ty::EnumInst(name, _) => {
            // Tag equality plus per-variant field equality
            // (batch 4d), guarded by the tag so payload
            // fields of other variants are never compared.
            // Inline expansion at a comparison site recurses
            // into field enums; Nova's eq types are small
            // (ExceptionType/PeekCursor/Regidx), and the
            // branch chain only covers payload variants.
            let ed = shared
                .model
                .enums
                .get(name)
                .cloned()
                .ok_or_else(|| format!("comparison on unknown enum {}", ty.key()))?;
            let lt = load_tag(builder, laddr);
            let rt = load_tag(builder, raddr);
            let same_tag = builder.ins().icmp(IntCC::Equal, lt, rt);
            if ed.variant_fields.values().all(|fs| fs.is_empty()) {
                return Ok(same_tag);
            }
            let res_addr = alloc_local(builder, state, &Ty::Bool, shared.model)?;
            builder
                .ins()
                .store(MemFlagsData::trusted(), same_tag, res_addr, 0);
            let merge_block = new_block(builder, state);
            let variants = enum_all_variant_fields(shared, ty);
            for (vname, fields) in &variants {
                if fields.is_empty() {
                    continue;
                }
                let tag_key = format!("ty.{}.v.{vname}.tag", ty.key());
                let tag = load_layout(builder, shared, state, &tag_key)?;
                let is_variant = builder.ins().icmp(IntCC::Equal, lt, tag);
                let both = builder.ins().band(same_tag, is_variant);
                let variant_block = new_block(builder, state);
                let next_block = new_block(builder, state);
                builder.ins().brif(both, variant_block, &[], next_block, &[]);
                state.terminated = true;
                switch_block(builder, state, variant_block);
                let mut acc = builder.ins().iconst(types::I8, 1);
                for (i, fty) in fields.iter().enumerate() {
                    let la = enum_field_addr(
                        builder, module, shared, state, &ty.key(), vname, i, laddr,
                    )?;
                    let ra = enum_field_addr(
                        builder, module, shared, state, &ty.key(), vname, i, raddr,
                    )?;
                    let c = lower_eq_at(builder, module, shared, state, fty, la, ra)?;
                    acc = builder.ins().band(acc, c);
                }
                if !state.terminated {
                    builder
                        .ins()
                        .store(MemFlagsData::trusted(), acc, res_addr, 0);
                    builder.ins().jump(merge_block, &[]);
                    state.terminated = true;
                }
                switch_block(builder, state, next_block);
            }
            if !state.terminated {
                builder.ins().jump(merge_block, &[]);
                state.terminated = true;
            }
            switch_block(builder, state, merge_block);
            Ok(builder
                .ins()
                .load(types::I8, MemFlagsData::trusted(), res_addr, 0))
        }
        _ => Err(format!("comparison on unsupported type {}", ty.key())),
    }
}

fn lower_binary(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    b: &syn::ExprBinary,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    match b.op {
        syn::BinOp::And(_) => {
            let l = lower_expr(builder, module, shared, state, &b.left, Some(&Ty::Bool))?;
            let lv = load_scalar(builder, &l)?;
            let res_addr = alloc_local(builder, state, &Ty::Bool, shared.model)?;
            let rhs_block = new_block(builder, state);
            let done_block = new_block(builder, state);
            let zero = builder.ins().iconst(types::I8, 0);
            builder.ins().store(MemFlagsData::trusted(), zero, res_addr, 0);
            let l_false = builder.ins().icmp(IntCC::Equal, lv, zero);
            builder
                .ins()
                .brif(l_false, done_block, &[], rhs_block, &[]);
            switch_block(builder, state, rhs_block);
            let r = lower_expr(builder, module, shared, state, &b.right, Some(&Ty::Bool))?;
            let rv = load_scalar(builder, &r)?;
            builder.ins().store(MemFlagsData::trusted(), rv, res_addr, 0);
            builder.ins().jump(done_block, &[]);
            state.terminated = true;
            switch_block(builder, state, done_block);
            let out = builder
                .ins()
                .load(types::I8, MemFlagsData::trusted(), res_addr, 0);
            Ok(Val {
                ty: Ty::Bool,
                kind: ValKind::Scalar(out),
            })
        }
        syn::BinOp::Or(_) => {
            let l = lower_expr(builder, module, shared, state, &b.left, Some(&Ty::Bool))?;
            let lv = load_scalar(builder, &l)?;
            let res_addr = alloc_local(builder, state, &Ty::Bool, shared.model)?;
            let rhs_block = new_block(builder, state);
            let done_block = new_block(builder, state);
            let zero = builder.ins().iconst(types::I8, 0);
            let one = builder.ins().iconst(types::I8, 1);
            builder.ins().store(MemFlagsData::trusted(), one, res_addr, 0);
            let l_true = builder.ins().icmp(IntCC::NotEqual, lv, zero);
            builder
                .ins()
                .brif(l_true, done_block, &[], rhs_block, &[]);
            switch_block(builder, state, rhs_block);
            let r = lower_expr(builder, module, shared, state, &b.right, Some(&Ty::Bool))?;
            let rv = load_scalar(builder, &r)?;
            builder.ins().store(MemFlagsData::trusted(), rv, res_addr, 0);
            builder.ins().jump(done_block, &[]);
            state.terminated = true;
            switch_block(builder, state, done_block);
            let out = builder
                .ins()
                .load(types::I8, MemFlagsData::trusted(), res_addr, 0);
            Ok(Val {
                ty: Ty::Bool,
                kind: ValKind::Scalar(out),
            })
        }
        syn::BinOp::AddAssign(_)
        | syn::BinOp::SubAssign(_)
        | syn::BinOp::MulAssign(_)
        | syn::BinOp::DivAssign(_)
        | syn::BinOp::RemAssign(_)
        | syn::BinOp::BitAndAssign(_)
        | syn::BinOp::BitOrAssign(_)
        | syn::BinOp::BitXorAssign(_)
        | syn::BinOp::ShlAssign(_)
        | syn::BinOp::ShrAssign(_) => {
            let (addr, ty) = lower_place(builder, module, shared, state, &b.left)?;
            if let Ty::Bits(ArrayLen::Const(n)) = &ty {
                let n = *n;
                shared.bits_widths.insert(n);
                let bits_ty = Ty::Bits(ArrayLen::Const(n));
                let is_shift = matches!(b.op, syn::BinOp::ShlAssign(_) | syn::BinOp::ShrAssign(_));
                let rhs_ptr = if is_shift {
                    // Bits shift shims take the amount as an i64 value.
                    let rhs = lower_expr(
                        builder,
                        module,
                        shared,
                        state,
                        &b.right,
                        Some(&Ty::Int(IntTy::usize())),
                    )?;
                    index_i64(builder, &rhs)?
                } else {
                    let rhs = lower_expr(builder, module, shared, state, &b.right, Some(&bits_ty))?;
                    val_ptr(builder, module, shared, state, &rhs)?
                };
                let out_addr = alloc_local(builder, state, &bits_ty, shared.model)?;
                let op = match b.op {
                    syn::BinOp::AddAssign(_) => "add",
                    syn::BinOp::SubAssign(_) => "sub",
                    syn::BinOp::BitAndAssign(_) => "and",
                    syn::BinOp::BitOrAssign(_) => "or",
                    syn::BinOp::BitXorAssign(_) => "xor",
                    syn::BinOp::ShlAssign(_) => "shl",
                    syn::BinOp::ShrAssign(_) => "shr",
                    _ => return Err("unsupported Bits assign op".to_string()),
                };
                let fname = format!("{}_{op}", bits_prefix(n));
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64, types::I64, types::I64],
                    &[],
                    &[addr, rhs_ptr, out_addr],
                )?;
                let len64 = builder.ins().iconst(types::I64, 64);
                emit_copy(builder, state, addr, out_addr, len64)?;
                return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
            }
            let cur = builder
                .ins()
                .load(cl_type(&ty)?, MemFlagsData::trusted(), addr, 0);
            let cur_val = Val {
                ty: ty.clone(),
                kind: ValKind::Scalar(cur),
            };
            let rhs = lower_expr(builder, module, shared, state, &b.right, Some(&ty))?;
            let res = match b.op {
                syn::BinOp::AddAssign(_)
                | syn::BinOp::SubAssign(_)
                | syn::BinOp::MulAssign(_)
                | syn::BinOp::DivAssign(_)
                | syn::BinOp::RemAssign(_) => {
                    let op = match b.op {
                        syn::BinOp::AddAssign(_) => ArithOp::Add,
                        syn::BinOp::SubAssign(_) => ArithOp::Sub,
                        syn::BinOp::MulAssign(_) => ArithOp::Mul,
                        syn::BinOp::DivAssign(_) => ArithOp::Div,
                        syn::BinOp::RemAssign(_) => ArithOp::Rem,
                        _ => unreachable!(),
                    };
                    emit_arith(builder, module, shared, state, op, &cur_val, &rhs)?
                }
                syn::BinOp::BitAndAssign(_)
                | syn::BinOp::BitOrAssign(_)
                | syn::BinOp::BitXorAssign(_)
                | syn::BinOp::ShlAssign(_)
                | syn::BinOp::ShrAssign(_) => {
                    // Coerce rhs to the place width: a narrower
                    // mask/shift amount would otherwise reach
                    // band/ishl at the wrong Cranelift type.
                    let rhs = coerce_val(builder, &rhs, &ty)?;
                    let rv = load_scalar(builder, &rhs)?;
                    let signed = ty.int().map(|i| i.signed).unwrap_or(false);
                    let v = match b.op {
                        syn::BinOp::BitAndAssign(_) => builder.ins().band(cur, rv),
                        syn::BinOp::BitOrAssign(_) => builder.ins().bor(cur, rv),
                        syn::BinOp::BitXorAssign(_) => builder.ins().bxor(cur, rv),
                        syn::BinOp::ShlAssign(_) => builder.ins().ishl(cur, rv),
                        syn::BinOp::ShrAssign(_) => {
                            if signed {
                                builder.ins().sshr(cur, rv)
                            } else {
                                builder.ins().ushr(cur, rv)
                            }
                        }
                        _ => unreachable!(),
                    };
                    Val { ty: ty.clone(), kind: ValKind::Scalar(v) }
                }
                _ => unreachable!(),
            };
            store_scalar(builder, &res, addr)?;
            Ok(Val {
                ty: Ty::Unit,
                kind: ValKind::Unit,
            })
        }
        syn::BinOp::Add(_)
        | syn::BinOp::Sub(_)
        | syn::BinOp::Mul(_)
        | syn::BinOp::Div(_)
        | syn::BinOp::Rem(_) => {
            let l = lower_expr(builder, module, shared, state, &b.left, expected)?;
            if let Ty::Bits(ArrayLen::Const(n)) = &l.ty {
                let n = *n;
                shared.bits_widths.insert(n);
                let bits_ty = Ty::Bits(ArrayLen::Const(n));
                let r = lower_expr(builder, module, shared, state, &b.right, Some(&bits_ty))?;
                let lp = val_ptr(builder, module, shared, state, &l)?;
                let rp = val_ptr(builder, module, shared, state, &r)?;
                let out_addr = alloc_local(builder, state, &bits_ty, shared.model)?;
                let op = match b.op {
                    syn::BinOp::Add(_) => "add",
                    syn::BinOp::Sub(_) => "sub",
                    syn::BinOp::Mul(_) => "mul",
                    _ => return Err("Bits division/remainder is not supported".to_string()),
                };
                let fname = format!("{}_{op}", bits_prefix(n));
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64, types::I64, types::I64],
                    &[],
                    &[lp, rp, out_addr],
                )?;
                return Ok(Val { ty: bits_ty, kind: ValKind::Addr(out_addr) });
            }
            if let Ty::Struct(_) = &l.ty {
                let op = match b.op {
                    syn::BinOp::Add(_) => "add",
                    syn::BinOp::Sub(_) => "sub",
                    syn::BinOp::Mul(_) => "mul",
                    syn::BinOp::Div(_) => "div",
                    syn::BinOp::Rem(_) => "rem",
                    _ => unreachable!(),
                };
                let r = lower_expr(builder, module, shared, state, &b.right, Some(&l.ty))?;
                let lp = val_ptr(builder, module, shared, state, &l)?;
                let rp = val_ptr(builder, module, shared, state, &r)?;
                let out_addr = alloc_local(builder, state, &l.ty, shared.model)?;
                let tykey = l.ty.key();
                shared.struct_binops.insert((tykey.clone(), op.to_string()));
                let fname = format!("__cl_op_{op}_{tykey}");
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64, types::I64, types::I64],
                    &[],
                    &[lp, rp, out_addr],
                )?;
                return Ok(Val { ty: l.ty.clone(), kind: ValKind::Addr(out_addr) });
            }
            if let Ty::Float(_) = &l.ty {
                let r = lower_expr(builder, module, shared, state, &b.right, Some(&l.ty))?;
                let lv = load_scalar(builder, &l)?;
                let rv = load_scalar(builder, &r)?;
                let v = match b.op {
                    syn::BinOp::Add(_) => builder.ins().fadd(lv, rv),
                    syn::BinOp::Sub(_) => builder.ins().fsub(lv, rv),
                    syn::BinOp::Mul(_) => builder.ins().fmul(lv, rv),
                    syn::BinOp::Div(_) => builder.ins().fdiv(lv, rv),
                    _ => return Err("unsupported float arithmetic op".to_string()),
                };
                return Ok(Val { ty: l.ty.clone(), kind: ValKind::Scalar(v) });
            }
            let rty = if l.ty.is_int() {
                l.ty.clone()
            } else if let Some(Ty::Int(it)) = expected {
                Ty::Int(*it)
            } else {
                return Err("arithmetic on non-integer".to_string());
            };
            let r = lower_expr(builder, module, shared, state, &b.right, Some(&rty))?;
            let (l, r) = if l.ty.is_int() && r.ty.is_int() && l.ty != r.ty {
                let target = match (&l.ty, &r.ty) {
                    (Ty::Int(a), Ty::Int(b)) => {
                        if a.bits < b.bits { r.ty.clone() } else { l.ty.clone() }
                    }
                    _ => l.ty.clone(),
                };
                let l2 = coerce_val(builder, &l, &target)?;
                let r2 = coerce_val(builder, &r, &target)?;
                (l2, r2)
            } else {
                (l, r)
            };
            let op = match b.op {
                syn::BinOp::Add(_) => ArithOp::Add,
                syn::BinOp::Sub(_) => ArithOp::Sub,
                syn::BinOp::Mul(_) => ArithOp::Mul,
                syn::BinOp::Div(_) => ArithOp::Div,
                syn::BinOp::Rem(_) => ArithOp::Rem,
                _ => unreachable!(),
            };
            emit_arith(builder, module, shared, state, op, &l, &r)
        }
        syn::BinOp::BitAnd(_)
        | syn::BinOp::BitOr(_)
        | syn::BinOp::BitXor(_)
        | syn::BinOp::Shl(_)
        | syn::BinOp::Shr(_) => {
            let l = lower_expr(builder, module, shared, state, &b.left, expected)?;
            if let Ty::Bits(ArrayLen::Const(n)) = &l.ty {
                let n = *n;
                shared.bits_widths.insert(n);
                let bits_ty = Ty::Bits(ArrayLen::Const(n));
                let lp = val_ptr(builder, module, shared, state, &l)?;
                let out_addr = alloc_local(builder, state, &bits_ty, shared.model)?;
                let fname = match b.op {
                    syn::BinOp::BitAnd(_) => format!("{}_and", bits_prefix(n)),
                    syn::BinOp::BitOr(_) => format!("{}_or", bits_prefix(n)),
                    syn::BinOp::BitXor(_) => format!("{}_xor", bits_prefix(n)),
                    syn::BinOp::Shl(_) | syn::BinOp::Shr(_) => {
                        let r = lower_expr(
                            builder,
                            module,
                            shared,
                            state,
                            &b.right,
                            Some(&Ty::Int(IntTy::usize())),
                        )?;
                        let sh = load_scalar(builder, &r)?;
                        let op = if matches!(b.op, syn::BinOp::Shl(_)) { "shl" } else { "shr" };
                        let fname = format!("{}_{op}", bits_prefix(n));
                        let _ = call_extern(
                            builder,
                            module,
                            shared,
                            &fname,
                            &[types::I64, types::I64, types::I64],
                            &[],
                            &[lp, sh, out_addr],
                        )?;
                        return Ok(Val { ty: bits_ty, kind: ValKind::Addr(out_addr) });
                    }
                    _ => unreachable!(),
                };
                let r = lower_expr(builder, module, shared, state, &b.right, Some(&bits_ty))?;
                let rp = val_ptr(builder, module, shared, state, &r)?;
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64, types::I64, types::I64],
                    &[],
                    &[lp, rp, out_addr],
                )?;
                return Ok(Val { ty: bits_ty, kind: ValKind::Addr(out_addr) });
            }
            if matches!(l.ty, Ty::Bool) {
                let lv = load_scalar(builder, &l)?;
                let r = lower_expr(builder, module, shared, state, &b.right, Some(&Ty::Bool))?;
                let rv = load_scalar(builder, &r)?;
                let v = match b.op {
                    syn::BinOp::BitAnd(_) => builder.ins().band(lv, rv),
                    syn::BinOp::BitOr(_) => builder.ins().bor(lv, rv),
                    syn::BinOp::BitXor(_) => builder.ins().bxor(lv, rv),
                    _ => return Err("unsupported bool bitwise op".to_string()),
                };
                return Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(v) });
            }
            if l.ty.is_int() {
                // Bitwise operands share a type in Rust: propagate
                // the left type so an unsuffixed literal mask
                // (0xFFFF_FFFF) is not defaulted to i32 and then
                // sign-extended. Shift amounts are independent.
                let is_shift = matches!(b.op, syn::BinOp::Shl(_) | syn::BinOp::Shr(_));
                let r_expected = if is_shift { None } else { Some(&l.ty) };
                let r = lower_expr(builder, module, shared, state, &b.right, r_expected)?;
                let lty = l.ty.int().unwrap();
                let rty = r.ty.int().ok_or("bitwise shift amount must be integer")?;
                let (l, r) = if !is_shift && l.ty != r.ty {
                    let target = if lty.bits < rty.bits { r.ty.clone() } else { l.ty.clone() };
                    (coerce_val(builder, &l, &target)?, coerce_val(builder, &r, &target)?)
                } else {
                    (l, r)
                };
                let lv = load_scalar(builder, &l)?;
                let rv_raw = load_scalar(builder, &r)?;
                let lty = l.ty.int().unwrap();
                let rty = r.ty.int().unwrap();
                let rv = if rty.bits < lty.bits {
                    if rty.signed {
                        builder.ins().sextend(cl_type(&l.ty)?, rv_raw)
                    } else {
                        builder.ins().uextend(cl_type(&l.ty)?, rv_raw)
                    }
                } else if rty.bits > lty.bits {
                    builder.ins().ireduce(cl_type(&l.ty)?, rv_raw)
                } else {
                    rv_raw
                };
                let v = match b.op {
                    syn::BinOp::BitAnd(_) => builder.ins().band(lv, rv),
                    syn::BinOp::BitOr(_) => builder.ins().bor(lv, rv),
                    syn::BinOp::BitXor(_) => builder.ins().bxor(lv, rv),
                    syn::BinOp::Shl(_) => builder.ins().ishl(lv, rv),
                    syn::BinOp::Shr(_) => {
                        if lty.signed {
                            builder.ins().sshr(lv, rv)
                        } else {
                            builder.ins().ushr(lv, rv)
                        }
                    }
                    _ => unreachable!(),
                };
                return Ok(Val { ty: l.ty.clone(), kind: ValKind::Scalar(v) });
            }
            Err(format!("unsupported binary op: {}", quote::quote!(#b.op)))
        }
        syn::BinOp::Eq(_)
        | syn::BinOp::Ne(_)
        | syn::BinOp::Lt(_)
        | syn::BinOp::Le(_)
        | syn::BinOp::Gt(_)
        | syn::BinOp::Ge(_) => {
            let l = lower_expr(builder, module, shared, state, &b.left, None)?;
            if let Ty::Bits(ArrayLen::Const(n)) = &l.ty {
                let n = *n;
                shared.bits_widths.insert(n);
                let bits_ty = Ty::Bits(ArrayLen::Const(n));
                let r = lower_expr(builder, module, shared, state, &b.right, Some(&bits_ty))?;
                let lp = val_ptr(builder, module, shared, state, &l)?;
                let rp = val_ptr(builder, module, shared, state, &r)?;
                let fname = format!("{}_cmp", bits_prefix(n));
                let res = call_extern(
                    builder,
                    module,
                    shared,
                    &fname,
                    &[types::I64, types::I64],
                    &[types::I32],
                    &[lp, rp],
                )?;
                let zero = builder.ins().iconst(types::I32, 0);
                let cc = match b.op {
                    syn::BinOp::Eq(_) => IntCC::Equal,
                    syn::BinOp::Ne(_) => IntCC::NotEqual,
                    syn::BinOp::Lt(_) => IntCC::SignedLessThan,
                    syn::BinOp::Le(_) => IntCC::SignedLessThanOrEqual,
                    syn::BinOp::Gt(_) => IntCC::SignedGreaterThan,
                    syn::BinOp::Ge(_) => IntCC::SignedGreaterThanOrEqual,
                    _ => unreachable!(),
                };
                let v = builder.ins().icmp(cc, res[0], zero);
                return Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(v) });
            }
            if matches!(b.op, syn::BinOp::Eq(_) | syn::BinOp::Ne(_))
                && !l.ty.is_scalar()
                && !matches!(l.ty, Ty::Bits(_))
            {
                // Aggregate equality: struct (stub shim),
                // tuple/array/reference (elementwise). A
                // top-level reference value's address is the
                // pointee, so strip it before recursing.
                let r = lower_expr(builder, module, shared, state, &b.right, Some(&l.ty))?;
                let (cmp_ty, lp, rp) = match (&l.ty, &r.ty) {
                    (Ty::Ref(li) | Ty::RefMut(li), Ty::Ref(ri) | Ty::RefMut(ri)) => {
                        if li != ri {
                            return Err(format!(
                                "comparison type mismatch {} vs {}",
                                l.ty.key(),
                                r.ty.key()
                            ));
                        }
                        let lp = val_ptr(builder, module, shared, state, &l)?;
                        let rp = val_ptr(builder, module, shared, state, &r)?;
                        ((**li).clone(), lp, rp)
                    }
                    _ => {
                        if l.ty != r.ty {
                            return Err(format!(
                                "comparison type mismatch {} vs {}",
                                l.ty.key(),
                                r.ty.key()
                            ));
                        }
                        let lp = val_ptr(builder, module, shared, state, &l)?;
                        let rp = val_ptr(builder, module, shared, state, &r)?;
                        (l.ty.clone(), lp, rp)
                    }
                };
                let eq = lower_eq_at(builder, module, shared, state, &cmp_ty, lp, rp)?;
                let v = if matches!(b.op, syn::BinOp::Eq(_)) {
                    eq
                } else {
                    let one = builder.ins().iconst(types::I8, 1);
                    builder.ins().bxor(eq, one)
                };
                return Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(v) });
            }
            let mut l = l;
            let mut r = lower_expr(builder, module, shared, state, &b.right, Some(&l.ty))?;
            if let (Some(li), Some(ri)) = (l.ty.int(), r.ty.int()) {
                if l.ty != r.ty {
                    let bits = li.bits.max(ri.bits);
                    let signed = li.signed && ri.signed;
                    let target = Ty::Int(IntTy::new(signed, bits));
                    l = coerce_val(builder, &l, &target)?;
                    r = coerce_val(builder, &r, &target)?;
                }
            }
            if l.ty.is_enum() {
                let ekey = l.ty.key();
                let lt = enum_tag_with_state(builder, module, shared, state, &ekey, &l)?;
                let rt = enum_tag_with_state(builder, module, shared, state, &ekey, &r)?;
                let cc = match b.op {
                    syn::BinOp::Eq(_) => IntCC::Equal,
                    syn::BinOp::Ne(_) => IntCC::NotEqual,
                    _ => return Err("ordering comparison on enum".to_string()),
                };
                let v = builder.ins().icmp(cc, lt, rt);
                return Ok(Val {
                    ty: Ty::Bool,
                    kind: ValKind::Scalar(v),
                });
            }
            if l.ty.is_scalar() {
                let lv = load_scalar(builder, &l)?;
                let rv = load_scalar(builder, &r)?;
                if matches!(l.ty, Ty::Float(_)) {
                    use cranelift_codegen::ir::condcodes::FloatCC;
                    let cc = match b.op {
                        syn::BinOp::Eq(_) => FloatCC::Equal,
                        syn::BinOp::Ne(_) => FloatCC::NotEqual,
                        syn::BinOp::Lt(_) => FloatCC::LessThan,
                        syn::BinOp::Le(_) => FloatCC::LessThanOrEqual,
                        syn::BinOp::Gt(_) => FloatCC::GreaterThan,
                        syn::BinOp::Ge(_) => FloatCC::GreaterThanOrEqual,
                        _ => return Err("unsupported float comparison".to_string()),
                    };
                    let v = builder.ins().fcmp(cc, lv, rv);
                    return Ok(Val {
                        ty: Ty::Bool,
                        kind: ValKind::Scalar(v),
                    });
                }
                let cc = match (&l.ty, &b.op) {
                    (Ty::Bool, syn::BinOp::Eq(_)) => IntCC::Equal,
                    (Ty::Bool, syn::BinOp::Ne(_)) => IntCC::NotEqual,
                    (Ty::Int(_), syn::BinOp::Eq(_)) => IntCC::Equal,
                    (Ty::Int(_), syn::BinOp::Ne(_)) => IntCC::NotEqual,
                    (Ty::Int(it), syn::BinOp::Lt(_)) => {
                        if it.signed { IntCC::SignedLessThan } else { IntCC::UnsignedLessThan }
                    }
                    (Ty::Int(it), syn::BinOp::Le(_)) => {
                        if it.signed { IntCC::SignedLessThanOrEqual } else { IntCC::UnsignedLessThanOrEqual }
                    }
                    (Ty::Int(it), syn::BinOp::Gt(_)) => {
                        if it.signed { IntCC::SignedGreaterThan } else { IntCC::UnsignedGreaterThan }
                    }
                    (Ty::Int(it), syn::BinOp::Ge(_)) => {
                        if it.signed { IntCC::SignedGreaterThanOrEqual } else { IntCC::UnsignedGreaterThanOrEqual }
                    }
                    _ => return Err("unsupported comparison".to_string()),
                };
                let v = builder.ins().icmp(cc, lv, rv);
                return Ok(Val {
                    ty: Ty::Bool,
                    kind: ValKind::Scalar(v),
                });
            }
            Err(format!("comparison on unsupported type {}", l.ty.key()))
        }
        _ => Err(format!("unsupported binary op: {}", quote::quote!(#b.op))),
    }
}

fn emit_int_add_overflow(
    builder: &mut FunctionBuilder,
    ty: &Ty,
    it: &IntTy,
    lv: Value,
    rv: Value,
) -> Result<(Value, Value), String> {
    if it.bits == 128 {
        let zero = emit_iconst(builder, ty, 0)?;
        let res = builder.ins().iadd(lv, rv);
        let ov = if it.signed {
            let a = builder.ins().bxor(lv, res);
            let b = builder.ins().bxor(rv, res);
            let t = builder.ins().band(a, b);
            builder.ins().icmp(IntCC::SignedLessThan, t, zero)
        } else {
            builder.ins().icmp(IntCC::UnsignedLessThan, res, lv)
        };
        return Ok((res, ov));
    }
    Ok(if it.signed {
        builder.ins().sadd_overflow(lv, rv)
    } else {
        builder.ins().uadd_overflow(lv, rv)
    })
}

fn emit_int_sub_overflow(
    builder: &mut FunctionBuilder,
    ty: &Ty,
    it: &IntTy,
    lv: Value,
    rv: Value,
) -> Result<(Value, Value), String> {
    if it.bits == 128 {
        let zero = emit_iconst(builder, ty, 0)?;
        let res = builder.ins().isub(lv, rv);
        let ov = if it.signed {
            let a = builder.ins().bxor(lv, rv);
            let b = builder.ins().bxor(lv, res);
            let t = builder.ins().band(a, b);
            builder.ins().icmp(IntCC::SignedLessThan, t, zero)
        } else {
            builder.ins().icmp(IntCC::UnsignedLessThan, lv, rv)
        };
        return Ok((res, ov));
    }
    Ok(if it.signed {
        builder.ins().ssub_overflow(lv, rv)
    } else {
        builder.ins().usub_overflow(lv, rv)
    })
}

fn emit_int_mul_overflow(
    builder: &mut FunctionBuilder,
    ty: &Ty,
    it: &IntTy,
    lv: Value,
    rv: Value,
) -> Result<(Value, Value), String> {
    if it.bits == 128 {
        let zero = emit_iconst(builder, ty, 0)?;
        if it.signed {
            let sign_a = builder.ins().icmp(IntCC::SignedLessThan, lv, zero);
            let sign_b = builder.ins().icmp(IntCC::SignedLessThan, rv, zero);
            let neg_a = builder.ins().ineg(lv);
            let neg_b = builder.ins().ineg(rv);
            let abs_a = builder.ins().select(sign_a, neg_a, lv);
            let abs_b = builder.ins().select(sign_b, neg_b, rv);
            let (low, h_lo, h_hi) = emit_umul128_limbs(builder, abs_a, abs_b);
            let z64 = builder.ins().iconst(types::I64, 0);
            let h_lo_nz = builder.ins().icmp(IntCC::NotEqual, h_lo, z64);
            let h_hi_nz = builder.ins().icmp(IntCC::NotEqual, h_hi, z64);
            let h_nz = builder.ins().bor(h_lo_nz, h_hi_nz);
            let sign_diff = builder.ins().icmp(IntCC::NotEqual, sign_a, sign_b);
            let max_lo = builder.ins().iconst(types::I64, -1);
            let max_hi = builder.ins().iconst(types::I64, i64::MAX);
            let max_signed = builder.ins().iconcat(max_lo, max_hi);
            let min_lo = builder.ins().iconst(types::I64, 0);
            let min_hi = builder.ins().iconst(types::I64, i64::MIN);
            let min_mag = builder.ins().iconcat(min_lo, min_hi);
            let limit = builder.ins().select(sign_diff, min_mag, max_signed);
            let too_big = builder.ins().icmp(IntCC::UnsignedGreaterThan, low, limit);
            let ov = builder.ins().bor(h_nz, too_big);
            let neg_low = builder.ins().ineg(low);
            let res = builder.ins().select(sign_diff, neg_low, low);
            return Ok((res, ov));
        }
        let (low, h_lo, h_hi) = emit_umul128_limbs(builder, lv, rv);
        let z64 = builder.ins().iconst(types::I64, 0);
        let h_lo_nz = builder.ins().icmp(IntCC::NotEqual, h_lo, z64);
        let h_hi_nz = builder.ins().icmp(IntCC::NotEqual, h_hi, z64);
        let h_nz = builder.ins().bor(h_lo_nz, h_hi_nz);
        return Ok((low, h_nz));
    }
    Ok(if it.signed {
        builder.ins().smul_overflow(lv, rv)
    } else {
        builder.ins().umul_overflow(lv, rv)
    })
}

fn emit_umul128_limbs(
    builder: &mut FunctionBuilder,
    a: Value,
    b: Value,
) -> (Value, Value, Value) {
    let (a0, a1) = builder.ins().isplit(a);
    let (b0, b1) = builder.ins().isplit(b);
    let p00_lo = builder.ins().imul(a0, b0);
    let p00_hi = builder.ins().umulhi(a0, b0);
    let p01_lo = builder.ins().imul(a0, b1);
    let p01_hi = builder.ins().umulhi(a0, b1);
    let p10_lo = builder.ins().imul(a1, b0);
    let p10_hi = builder.ins().umulhi(a1, b0);
    let p11_lo = builder.ins().imul(a1, b1);
    let p11_hi = builder.ins().umulhi(a1, b1);
    let (m1, c1) = builder.ins().uadd_overflow(p00_hi, p01_lo);
    let (m2, c2) = builder.ins().uadd_overflow(m1, p10_lo);
    let c1 = builder.ins().uextend(types::I64, c1);
    let c2 = builder.ins().uextend(types::I64, c2);
    let (h1, hc1) = builder.ins().uadd_overflow(p11_lo, p01_hi);
    let (h2, hc2) = builder.ins().uadd_overflow(h1, p10_hi);
    let (h3, hc3) = builder.ins().uadd_overflow(h2, c1);
    let (h4, hc4) = builder.ins().uadd_overflow(h3, c2);
    let hc1 = builder.ins().uextend(types::I64, hc1);
    let hc2 = builder.ins().uextend(types::I64, hc2);
    let hc3 = builder.ins().uextend(types::I64, hc3);
    let hc4 = builder.ins().uextend(types::I64, hc4);
    let (hh1, _) = builder.ins().uadd_overflow(p11_hi, hc1);
    let (hh2, _) = builder.ins().uadd_overflow(hh1, hc2);
    let (hh3, _) = builder.ins().uadd_overflow(hh2, hc3);
    let (hh4, _) = builder.ins().uadd_overflow(hh3, hc4);
    let low = builder.ins().iconcat(p00_lo, m2);
    (low, h4, hh4)
}

fn emit_arith(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    op: ArithOp,
    l: &Val,
    r: &Val,
) -> Result<Val, String> {
    let ty = l.ty.clone();
    let it = ty.int().ok_or("arithmetic on non-integer")?;
    let lv = load_scalar(builder, l)?;
    // RHS may be narrower (e.g. `usize_field += i32_local` after
    // inference); coerce to the LHS width before emitting.
    let r_coerced = coerce_val(builder, r, &ty)?;
    let rv = load_scalar(builder, &r_coerced)?;
    if it.bits == 128 {
        let (res, fault) = match op {
            ArithOp::Add => {
                let (res, ov) = emit_int_add_overflow(builder, &ty, &it, lv, rv)?;
                (res, Some((ov, FAULT_ADD_OVERFLOW)))
            }
            ArithOp::Sub => {
                let (res, ov) = emit_int_sub_overflow(builder, &ty, &it, lv, rv)?;
                (res, Some((ov, FAULT_SUB_OVERFLOW)))
            }
            ArithOp::Mul => {
                let (res, ov) = emit_int_mul_overflow(builder, &ty, &it, lv, rv)?;
                (res, Some((ov, FAULT_MUL_OVERFLOW)))
            }
            ArithOp::Div | ArithOp::Rem => {
                let zero = emit_iconst(builder, &ty, 0)?;
                let is_zero = builder.ins().icmp(IntCC::Equal, rv, zero);
                let zero_fault = if matches!(op, ArithOp::Div) {
                    FAULT_DIV_ZERO
                } else {
                    FAULT_REM_ZERO
                };
                emit_cond_fault(builder, state, is_zero, zero_fault);
                if it.signed {
                    let min = emit_iconst(builder, &ty, i128::MIN)?;
                    let neg1 = emit_iconst(builder, &ty, -1)?;
                    let is_min = builder.ins().icmp(IntCC::Equal, lv, min);
                    let is_neg1 = builder.ins().icmp(IntCC::Equal, rv, neg1);
                    let both = builder.ins().band(is_min, is_neg1);
                    let ovf_fault = if matches!(op, ArithOp::Div) {
                        FAULT_DIV_OVERFLOW
                    } else {
                        FAULT_REM_OVERFLOW
                    };
                    emit_cond_fault(builder, state, both, ovf_fault);
                }
                let out_addr = alloc_local(builder, state, &ty, shared.model)?;
                let (l_lo, l_hi) = builder.ins().isplit(lv);
                let (r_lo, r_hi) = builder.ins().isplit(rv);
                let fname = match (op, it.signed) {
                    (ArithOp::Div, true) => "__cl_i128_div",
                    (ArithOp::Div, false) => "__cl_u128_div",
                    (ArithOp::Rem, true) => "__cl_i128_rem",
                    (ArithOp::Rem, false) => "__cl_u128_rem",
                    _ => unreachable!(),
                };
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    fname,
                    &[types::I64, types::I64, types::I64, types::I64, types::I64],
                    &[],
                    &[l_lo, l_hi, r_lo, r_hi, out_addr],
                )?;
                let res = builder
                    .ins()
                    .load(types::I128, MemFlagsData::trusted(), out_addr, 0);
                return Ok(Val {
                    ty,
                    kind: ValKind::Scalar(res),
                });
            }
        };
        if let Some((ov, code)) = fault {
            emit_cond_fault(builder, state, ov, code);
        }
        return Ok(Val {
            ty,
            kind: ValKind::Scalar(res),
        });
    }
    let cty = cl_type(&ty)?;
    let (res, fault) = match op {
        ArithOp::Add => {
            let (res, ov) = if it.signed {
                builder.ins().sadd_overflow(lv, rv)
            } else {
                builder.ins().uadd_overflow(lv, rv)
            };
            (res, Some((ov, FAULT_ADD_OVERFLOW)))
        }
        ArithOp::Sub => {
            let (res, ov) = if it.signed {
                builder.ins().ssub_overflow(lv, rv)
            } else {
                builder.ins().usub_overflow(lv, rv)
            };
            (res, Some((ov, FAULT_SUB_OVERFLOW)))
        }
        ArithOp::Mul => {
            let (res, ov) = if it.signed {
                builder.ins().smul_overflow(lv, rv)
            } else {
                builder.ins().umul_overflow(lv, rv)
            };
            (res, Some((ov, FAULT_MUL_OVERFLOW)))
        }
        ArithOp::Div => {
            let zero = builder.ins().iconst(cty, 0);
            let is_zero = builder.ins().icmp(IntCC::Equal, rv, zero);
            emit_cond_fault(builder, state, is_zero, FAULT_DIV_ZERO);
            if it.signed {
                let min = if it.bits == 64 {
                    i64::MIN
                } else {
                    -(1i64 << (it.bits - 1))
                };
                let is_min = builder.ins().icmp_imm_s(IntCC::Equal, lv, min);
                let neg1 = builder.ins().iconst(cty, -1);
                let is_neg1 = builder.ins().icmp(IntCC::Equal, rv, neg1);
                let both = builder.ins().band(is_min, is_neg1);
                emit_cond_fault(builder, state, both, FAULT_DIV_OVERFLOW);
                let res = builder.ins().sdiv(lv, rv);
                (res, None)
            } else {
                let res = builder.ins().udiv(lv, rv);
                (res, None)
            }
        }
        ArithOp::Rem => {
            let zero = builder.ins().iconst(cty, 0);
            let is_zero = builder.ins().icmp(IntCC::Equal, rv, zero);
            emit_cond_fault(builder, state, is_zero, FAULT_REM_ZERO);
            if it.signed {
                let min = if it.bits == 64 {
                    i64::MIN
                } else {
                    -(1i64 << (it.bits - 1))
                };
                let is_min = builder.ins().icmp_imm_s(IntCC::Equal, lv, min);
                let neg1 = builder.ins().iconst(cty, -1);
                let is_neg1 = builder.ins().icmp(IntCC::Equal, rv, neg1);
                let both = builder.ins().band(is_min, is_neg1);
                emit_cond_fault(builder, state, both, FAULT_REM_OVERFLOW);
                let res = builder.ins().srem(lv, rv);
                (res, None)
            } else {
                let res = builder.ins().urem(lv, rv);
                (res, None)
            }
        }
    };
    if let Some((ov, code)) = fault {
        emit_cond_fault(builder, state, ov, code);
    }
    Ok(Val {
        ty,
        kind: ValKind::Scalar(res),
    })
}

fn lower_cast(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    c: &syn::ExprCast,
) -> Result<Val, String> {
    let v = lower_expr(builder, module, shared, state, &c.expr, None)?;
    let target = resolve_state_ty(&c.ty, shared, state)?;
    // Fieldless enum -> int cast is the discriminant: the
    // canonical tag sign-extended from i32 (batch 4b/4d).
    if matches!(v.ty, Ty::Enum(_) | Ty::EnumInst(_, _)) && target.is_int() {
        let disc = match &v.kind {
            ValKind::Addr(addr) => load_disc(builder, *addr),
            ValKind::EnumConst { enum_key, variant } => {
                let tag_key = format!("ty.{enum_key}.v.{variant}.tag");
                let tag = load_layout(builder, shared, state, &tag_key)?;
                let t = builder.ins().ireduce(types::I32, tag);
                builder.ins().sextend(types::I64, t)
            }
            _ => return Err(format!("cast of non-enum value {}", v.ty.key())),
        };
        let dv = Val {
            ty: Ty::Int(IntTy::new(true, 64)),
            kind: ValKind::Scalar(disc),
        };
        return coerce_val(builder, &dv, &target);
    }
    coerce_val(builder, &v, &target)
}

fn lower_struct_lit(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    s: &syn::ExprStruct,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    let mut name = match s.path.segments.last() {
        Some(seg) => seg.ident.to_string(),
        None => return Err("empty struct path".to_string()),
    };
    if name == "Self" {
        name = state
            .impl_type
            .clone()
            .unwrap_or_else(|| state.comp_name.clone());
    }
    if let Some(Ty::Struct(n)) = expected {
        if let Some(sd) = shared.model.structs.get(n) {
            if sd.rust_name.starts_with(&format!("{name}<")) {
                name = n.clone();
            }
        }
        // Duplicate struct names are module-qualified in
        // the model (`cl::types::TranslateReq`); the
        // expected type names the exact definition.
        if !shared.model.structs.contains_key(&name)
            && n.rsplit("::").next() == Some(name.as_str())
            && shared.model.structs.contains_key(n)
        {
            name = n.clone();
        }
    }
    if !shared.model.structs.contains_key(&name) {
        let resolved = crate::types::resolve_name(&name);
        if shared.model.structs.contains_key(&resolved) {
            name = resolved;
        }
    }
    // Enum struct-variant literal: PeekCursor::At { idx }
    if !shared.model.structs.contains_key(&name) {
        let path_expr = syn::ExprPath {
            attrs: Vec::new(),
            qself: None,
            path: s.path.clone(),
        };
        if let Some((ety, vname, fields)) =
            resolve_enum_variant(shared, state, &path_expr, expected)
        {
            let ename = match &ety {
                Ty::Enum(n) | Ty::EnumInst(n, _) => n.clone(),
                _ => unreachable!(),
            };
            let field_names = shared
                .model
                .enums
                .get(&ename)
                .and_then(|ed| ed.variant_field_names.get(&vname).cloned())
                .unwrap_or_default();
            let mut ptrs: Vec<Option<Value>> = vec![None; fields.len()];
            for fv in &s.fields {
                let fname = match &fv.member {
                    syn::Member::Named(id) => id.to_string(),
                    syn::Member::Unnamed(_) => {
                        return Err("tuple struct literal not supported".to_string())
                    }
                };
                let i = field_names
                    .iter()
                    .position(|n| n == &fname)
                    .ok_or_else(|| format!("unknown field {vname}.{fname}"))?;
                let val =
                    lower_expr(builder, module, shared, state, &fv.expr, Some(&fields[i]))?;
                let val = coerce_val_state(builder, module, shared, state, &val, &fields[i])?;
                ptrs[i] = Some(val_ptr(builder, module, shared, state, &val)?);
            }
            if s.rest.is_some() {
                return Err("struct literal with ..rest is not supported".to_string());
            }
            let ptrs: Vec<Value> = ptrs
                .into_iter()
                .collect::<Option<Vec<_>>>()
                .ok_or_else(|| format!("missing field in {vname} literal"))?;
            let out_addr = alloc_local(builder, state, &ety, shared.model)?;
            enum_make_inline(builder, shared, state, &ety, &vname, &fields, &ptrs, out_addr)?;
            return Ok(Val { ty: ety, kind: ValKind::Addr(out_addr) });
        }
    }
    // Generic struct literal without turbofish/expected type
    // (`let mut buf = PendingAlloc { valid: [false; W], .. }`):
    // pick the specialized def whose field array lengths match
    // the literal's repeat/array lengths. Unique match only;
    // ambiguous stays unspecialized and falls back honestly.
    if shared.model.structs.get(&name).map(|sd| sd.is_generic).unwrap_or(false) {
        let consts = state_const_vals(shared, state);
        let lit_len = |e: &syn::Expr| -> Option<usize> {
            match e {
                syn::Expr::Repeat(r) => eval_const_int(&r.len, &consts).ok().map(|v| v as usize),
                syn::Expr::Array(a) => Some(a.elems.len()),
                _ => None,
            }
        };
        let mut cands: Vec<String> = Vec::new();
        for sd in shared.model.structs.values() {
            if sd.is_generic || !sd.rust_name.starts_with(&format!("{name}<")) {
                continue;
            }
            let mut ok = true;
            for fv in &s.fields {
                let syn::Member::Named(id) = &fv.member else { continue };
                let Some(fd) = sd.fields.iter().find(|f| f.name == id.to_string()) else {
                    ok = false;
                    break;
                };
                if let (Ty::Array(_, ArrayLen::Const(n)), Some(m)) = (&fd.ty, lit_len(&fv.expr)) {
                    if *n != m {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                cands.push(sd.name.clone());
            }
        }
        if cands.len() == 1 {
            name = cands.pop().unwrap();
        }
    }
    // Type-alias struct literal (`VecExtractOperands { .. }`
    // where `type VecExtractOperands = VecComputeOperands;`):
    // resolve through the alias map, verified by field names
    // so an ambiguous alias cannot silently pick a wrong def.
    if !shared.model.structs.contains_key(&name) {
        let mut cur = name.clone();
        for _ in 0..8 {
            match shared.model.type_aliases.get(&cur) {
                Some(target) if target != &cur => cur = target.clone(),
                _ => break,
            }
            if shared.model.structs.contains_key(&cur) {
                break;
            }
        }
        if let Some(sd) = shared.model.structs.get(&cur) {
            let fields_ok = s.fields.iter().all(|fv| match &fv.member {
                syn::Member::Named(id) => {
                    sd.fields.iter().any(|f| f.name == id.to_string())
                }
                syn::Member::Unnamed(_) => false,
            });
            if fields_ok {
                name = cur;
            }
        }
    }
    let ty = Ty::Struct(name.clone());
    let sd = shared
        .model
        .structs
        .get(&name)
        .ok_or_else(|| format!("unknown struct {name}"))?
        .clone();
    let addr = alloc_local(builder, state, &ty, shared.model)?;
    for fv in &s.fields {
        let fname = match &fv.member {
            syn::Member::Named(id) => id.to_string(),
            syn::Member::Unnamed(_) => return Err("tuple struct literal not supported".to_string()),
        };
        let fd = sd
            .fields
            .iter()
            .find(|f| f.name == fname)
            .ok_or_else(|| format!("unknown field {name}.{fname}"))?;
        let val = lower_expr(builder, module, shared, state, &fv.expr, Some(&fd.ty))?;
        let val = coerce_val_state(builder, module, shared, state, &val, &fd.ty)?;
        let key = format!("ty.{}.f.{fname}.off", Ty::Struct(name.clone()).key());
        let off = load_layout(builder, shared, state, &key)?;
        let faddr = builder.ins().iadd(addr, off);
        store_value_state(builder, module, shared, state, &val, faddr)?;
    }
    let _ = expected;
    Ok(Val {
        ty,
        kind: ValKind::Addr(addr),
    })
}

fn lower_tuple_lit(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    t: &syn::ExprTuple,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    if t.elems.is_empty() {
        return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
    }
    let exp_elems = expected.and_then(|e| e.tuple_elems()).map(|s| s.to_vec());
    let mut vals = Vec::new();
    let mut tys = Vec::new();
    for (i, e) in t.elems.iter().enumerate() {
        let exp = exp_elems.as_ref().and_then(|v| v.get(i));
        let v = lower_expr(builder, module, shared, state, e, exp)?;
        let v = match exp {
            Some(t) => coerce_val_state(builder, module, shared, state, &v, t)?,
            None => v,
        };
        tys.push(v.ty.clone());
        vals.push(v);
    }
    let ty = Ty::Tuple(tys.clone());
    let offsets = tuple_offsets_dynamic(builder, shared, state, &tys)?;
    let addr = alloc_local(builder, state, &ty, shared.model)?;
    for (i, v) in vals.iter().enumerate() {
        let faddr = builder.ins().iadd(addr, offsets[i]);
        store_value_state(builder, module, shared, state, v, faddr)?;
    }
    Ok(Val {
        ty,
        kind: ValKind::Addr(addr),
    })
}

fn lower_repeat_lit(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    rep: &syn::ExprRepeat,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    let exp_elem = expected.and_then(|e| e.array_elem().map(|(t, _)| t.clone()));
    let v = lower_expr(builder, module, shared, state, &rep.expr, exp_elem.as_ref())?;
    let consts = state_const_vals(shared, state);
    let len = eval_const_int(&rep.len, &consts)? as usize;
    let ty = Ty::Array(Box::new(v.ty.clone()), ArrayLen::Const(len));
    let addr = alloc_local(builder, state, &ty, shared.model)?;
    let esize = size_of_ty(builder, shared, state, &v.ty)?;
    for i in 0..len {
        let off = builder.ins().imul_imm_s(esize, i as i64);
        let eaddr = builder.ins().iadd(addr, off);
        store_value_state(builder, module, shared, state, &v, eaddr)?;
    }
    Ok(Val { ty, kind: ValKind::Addr(addr) })
}

fn lower_array_lit(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    a: &syn::ExprArray,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    let exp_elem = expected.and_then(|e| e.array_elem().map(|(t, _)| t.clone()));
    if a.elems.len() == 1 {
        if let syn::Expr::Repeat(rep) = &a.elems[0] {
            let v = lower_expr(builder, module, shared, state, &rep.expr, exp_elem.as_ref())?;
            let consts = state_const_vals(shared, state);
            let len = eval_const_int(&rep.len, &consts)? as usize;
            let ty = Ty::Array(Box::new(v.ty.clone()), ArrayLen::Const(len));
            let addr = alloc_local(builder, state, &ty, shared.model)?;
            let esize = size_of_ty(builder, shared, state, &v.ty)?;
            for i in 0..len {
                let off = builder.ins().imul_imm_s(esize, i as i64);
                let eaddr = builder.ins().iadd(addr, off);
                store_value_state(builder, module, shared, state, &v, eaddr)?;
            }
            return Ok(Val {
                ty,
                kind: ValKind::Addr(addr),
            });
        }
    }
    let mut vals = Vec::new();
    let mut elem_ty: Option<Ty> = exp_elem;
    for e in &a.elems {
        let v = lower_expr(builder, module, shared, state, e, elem_ty.as_ref())?;
        if elem_ty.is_none() {
            elem_ty = Some(v.ty.clone());
        }
        vals.push(v);
    }
    let elem_ty = elem_ty.ok_or("empty array literal")?;
    let ty = Ty::Array(Box::new(elem_ty.clone()), ArrayLen::Const(vals.len()));
    let addr = alloc_local(builder, state, &ty, shared.model)?;
    let esize = size_of_ty(builder, shared, state, &elem_ty)?;
    for (i, v) in vals.iter().enumerate() {
        let off = builder.ins().imul_imm_s(esize, i as i64);
        let eaddr = builder.ins().iadd(addr, off);
        let v = coerce_val_state(builder, module, shared, state, v, &elem_ty)?;
        store_value_state(builder, module, shared, state, &v, eaddr)?;
    }
    Ok(Val {
        ty,
        kind: ValKind::Addr(addr),
    })
}


/// Join the types of two branches of an if/match used as a
/// value. Rust unifies branch types, with integer literals
/// adapting to the other branch; our per-branch inference
/// defaults an unsuffixed literal to i32, so taking the first
/// branch's type truncates a wider other branch
/// (`if n == 0 { 0 } else { val_u64 }` lowered the result as
/// i32 and stored only the low 4 bytes — Nova sign_extend
/// broke every 8-byte load). Wider int/float wins; equal
/// width prefers unsigned (literal vs u32) and usize/isize
/// over u64/i64. None when the branches cannot be joined
/// statically (caller keeps the old first-branch behavior).
fn join_result_ty(a: &Ty, b: &Ty) -> Option<Ty> {
    if a == b {
        return Some(a.clone());
    }
    match (a, b) {
        (Ty::Int(x), Ty::Int(y)) => {
            if x.bits != y.bits {
                return Some(if x.bits > y.bits { a.clone() } else { b.clone() });
            }
            if x.signed != y.signed {
                return Some(if x.signed { b.clone() } else { a.clone() });
            }
            Some(if x.size { a.clone() } else { b.clone() })
        }
        (Ty::Float(x), Ty::Float(y)) => Some(Ty::Float((*x).max(*y))),
        (Ty::Option(x), Ty::Option(y)) => {
            Some(Ty::Option(Box::new(join_result_ty(x, y)?)))
        }
        (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => {
            let mut out = Vec::new();
            for (x, y) in xs.iter().zip(ys.iter()) {
                out.push(join_result_ty(x, y)?);
            }
            Some(Ty::Tuple(out))
        }
        (Ty::Ref(x), Ty::Ref(y)) => Some(Ty::Ref(Box::new(join_result_ty(x, y)?))),
        (Ty::RefMut(x), Ty::RefMut(y)) => {
            Some(Ty::RefMut(Box::new(join_result_ty(x, y)?)))
        }
        (Ty::Array(x, n), Ty::Array(y, m)) if n == m => {
            Some(Ty::Array(Box::new(join_result_ty(x, y)?), n.clone()))
        }
        _ => None,
    }
}

/// Type of a branch/arm body for result-type joining.
fn infer_branch_ty(shared: &Shared, state: &State, expr: &syn::Expr) -> Option<Ty> {
    match expr {
        syn::Expr::Binary(b)
            if matches!(
                b.op,
                syn::BinOp::Eq(_)
                    | syn::BinOp::Ne(_)
                    | syn::BinOp::Lt(_)
                    | syn::BinOp::Le(_)
                    | syn::BinOp::Gt(_)
                    | syn::BinOp::Ge(_)
                    | syn::BinOp::And(_)
                    | syn::BinOp::Or(_)
            ) =>
        {
            Some(Ty::Bool)
        }
        syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Not(_)) => {
            match infer_expr_ty(shared, state, &u.expr) {
                Some(Ty::Bool) => Some(Ty::Bool),
                other => other,
            }
        }
        _ => infer_expr_ty(shared, state, expr),
    }
}

fn infer_block_ty(shared: &Shared, state: &State, block: &syn::Block) -> Option<Ty> {
    match block.stmts.last() {
        Some(syn::Stmt::Expr(e, None)) => infer_branch_ty(shared, state, e),
        _ => Some(Ty::Unit),
    }
}

/// Bind pattern names to types in the current scope for type
/// inference only (addresses are dummies; nothing is emitted).
fn bind_pat_ty_for_infer(state: &mut State, pat: &syn::Pat, ty: &Ty) {
    match pat {
        syn::Pat::Ident(pi) => {
            let dummy = state.self_ptr;
            state.bind(pi.ident.to_string(), Local { ty: ty.clone(), addr: dummy });
            if let Some((_, sub)) = &pi.subpat {
                bind_pat_ty_for_infer(state, sub, ty);
            }
        }
        syn::Pat::Reference(pr) => {
            let inner = match ty {
                Ty::Ref(i) | Ty::RefMut(i) => (**i).clone(),
                t => t.clone(),
            };
            bind_pat_ty_for_infer(state, &pr.pat, &inner);
        }
        syn::Pat::Tuple(tp) => {
            if let Some(elems) = ty.tuple_elems() {
                let elems = elems.to_vec();
                for (ep, et) in tp.elems.iter().zip(elems.iter()) {
                    bind_pat_ty_for_infer(state, ep, et);
                }
            }
        }
        syn::Pat::Type(pt) => bind_pat_ty_for_infer(state, &pt.pat, ty),
        syn::Pat::TupleStruct(ts) => {
            // Some(x) / Ok(x) / Err(x) payload binding.
            let vname = ts
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default();
            let payload = match (ty, vname.as_str()) {
                (Ty::Option(e), "Some") => Some((**e).clone()),
                (Ty::Result(ok, _), "Ok") => Some((**ok).clone()),
                (Ty::Result(_, err), "Err") => Some((**err).clone()),
                _ => None,
            };
            if let (Some(payload), Some(ep)) = (payload, ts.elems.first()) {
                bind_pat_ty_for_infer(state, ep, &payload);
            }
        }
        _ => {}
    }
}

/// Infer a one-argument closure's return type from its body,
/// with the parameter bound to `arg_ty`. Used where the
/// expected type does not determine the output (e.g.
/// `opt.map(|pg| pg[i]).unwrap_or(0)` with no annotation).
fn infer_closure_ret_ty(
    shared: &Shared,
    state: &mut State,
    closure: &syn::ExprClosure,
    arg_ty: &Ty,
) -> Option<Ty> {
    if closure.inputs.len() != 1 {
        return None;
    }
    state.push_scope();
    bind_pat_ty_for_infer(state, &closure.inputs[0], arg_ty);
    let out = infer_expr_ty(shared, state, &closure.body);
    state.pop_scope();
    out
}

fn infer_expr_ty(
    shared: &Shared,
    state: &State,
    expr: &syn::Expr,
) -> Option<Ty> {
    match expr {
        syn::Expr::Path(p) => {
            if p.path.segments.len() == 2 {
                let tname = p.path.segments[0].ident.to_string();
                let cname = p.path.segments[1].ident.to_string();
                if let Some((ty, _)) = shared.model.assoc_consts.get(&(tname, cname)) {
                    return Some(ty.clone());
                }
            }
            if p.path.segments.len() == 1 {
                let name = p.path.segments[0].ident.to_string();
                if name == "self" {
                    return Some(Ty::Struct(state.comp_name.clone()));
                }
                if let Some(l) = state.lookup(&name) {
                    return Some(l.ty.clone());
                }
                if let Some(v) = state.const_values.get(&name) {
                    let ty = state
                        .const_types
                        .get(&name)
                        .cloned()
                        .unwrap_or(Ty::Int(IntTy::usize()));
                    let _ = v;
                    return Some(ty);
                }
                if let Some(c) = const_lookup(shared, &name) {
                    return Some(c.ty.clone());
                }
            }
            None
        }
        syn::Expr::Reference(r) => {
            // `&bytes[a..b]`: the index-range inference
            // already yields the fat reference type.
            if matches!(&*r.expr, syn::Expr::Index(ix) if matches!(&*ix.index, syn::Expr::Range(_)))
            {
                return infer_expr_ty(shared, state, &r.expr);
            }
            let inner = infer_expr_ty(shared, state, &r.expr)?;
            if r.mutability.is_some() {
                Some(Ty::RefMut(Box::new(inner)))
            } else {
                Some(Ty::Ref(Box::new(inner)))
            }
        }
        syn::Expr::Paren(p) => infer_expr_ty(shared, state, &p.expr),
        syn::Expr::Cast(c) => resolve_state_ty(&c.ty, shared, state).ok(),
        syn::Expr::Field(f) => {
            let base = infer_expr_ty(shared, state, &f.base)?;
            let mut base = base;
            loop {
                match base {
                    Ty::Ref(inner) | Ty::RefMut(inner) | Ty::Box(inner) => base = *inner,
                    t => {
                        base = t;
                        break;
                    }
                }
            }
            if let Ty::Tuple(elems) = &base {
                if let syn::Member::Unnamed(i) = &f.member {
                    return elems.get(i.index as usize).cloned();
                }
                return None;
            }
            let Ty::Struct(sname) = base else { return None };
            let fname = match &f.member {
                syn::Member::Named(id) => id.to_string(),
                syn::Member::Unnamed(i) => i.index.to_string(),
            };
            shared
                .model
                .structs
                .get(&sname)?
                .fields
                .iter()
                .find(|x| x.name == fname)
                .map(|x| x.ty.clone())
        }
        syn::Expr::Index(ix) => {
            let base = infer_expr_ty(shared, state, &ix.expr)?;
            if matches!(&*ix.index, syn::Expr::Range(_)) {
                let inner = match &base {
                    Ty::Ref(i) | Ty::RefMut(i) => (**i).clone(),
                    t => t.clone(),
                };
                let elem = match inner {
                    Ty::Array(e, _) | Ty::Slice(e) | Ty::Vec(e) => e,
                    _ => return None,
                };
                return Some(Ty::Ref(Box::new(Ty::Slice(elem))));
            }
            let mut base = base;
            loop {
                match base {
                    Ty::Ref(inner) | Ty::RefMut(inner) | Ty::Box(inner) => base = *inner,
                    t => {
                        base = t;
                        break;
                    }
                }
            }
            match base {
                Ty::Array(e, _) | Ty::Slice(e) | Ty::Vec(e) | Ty::PendingBatch(e, _) => Some(*e),
                _ => None,
            }
        }
        syn::Expr::MethodCall(m) => {
            // Range contains: receiver is a range expression,
            // which has no Ty of its own here.
            if m.method == "contains" {
                let mut recv: &syn::Expr = &m.receiver;
                loop {
                    match recv {
                        syn::Expr::Paren(p) => recv = &p.expr,
                        syn::Expr::Group(g) => recv = &g.expr,
                        _ => break,
                    }
                }
                if matches!(recv, syn::Expr::Range(_)) {
                    return Some(Ty::Bool);
                }
            }
            let recv = infer_expr_ty(shared, state, &m.receiver)?;
            let recv = match recv {
                Ty::Ref(inner) | Ty::RefMut(inner) => *inner,
                t => t,
            };
            let method = m.method.to_string();
            match recv {
                Ty::Bits(_) => match method.as_str() {
                    "slice" | "zext" | "sext" | "sign_extend" => {
                        let n = method_turbofish_const(m, shared, state).ok()??;
                        Some(Ty::Bits(ArrayLen::Const(n)))
                    }
                    "to_u64" => Some(Ty::Int(IntTy::new(false, 64))),
                    "to_bool" | "is_zero" | "get" => Some(Ty::Bool),
                    "width" => Some(Ty::Int(IntTy::usize())),
                    _ => Some(Ty::Bits(ArrayLen::Const(0))),
                },
                Ty::Int(it) => match method.as_str() {
                    m if m.starts_with("checked_") => {
                        Some(Ty::Option(Box::new(Ty::Int(it))))
                    }
                    "count_ones" | "count_zeros" | "leading_zeros" | "trailing_zeros"
                    | "leading_ones" | "trailing_ones" => {
                        Some(Ty::Int(IntTy::new(false, 32)))
                    }
                    "is_power_of_two" | "is_multiple_of" | "is_positive" | "is_negative" => {
                        Some(Ty::Bool)
                    }
                    "unsigned_abs" => Some(Ty::Int(IntTy::new(false, it.bits))),
                    "min" | "max" | "clamp" => Some(Ty::Int(it)),
                    _ => Some(Ty::Int(it)),
                },
                Ty::Array(_, _) | Ty::Slice(_) => match method.as_str() {
                    "len" => Some(Ty::Int(IntTy::usize())),
                    "is_empty" => Some(Ty::Bool),
                    _ => None,
                },
                Ty::PendingBatch(_, _) => match method.as_str() {
                    "len" | "capacity" => Some(Ty::Int(IntTy::usize())),
                    "is_empty" | "is_full" => Some(Ty::Bool),
                    _ => None,
                },
                Ty::VecDeque(elem) => match method.as_str() {
                    "pop_front" | "pop_back" => Some(Ty::Option(elem.clone())),
                    "front" | "back" => Some(Ty::Option(Box::new(Ty::Ref(elem.clone())))),
                    "len" => Some(Ty::Int(IntTy::usize())),
                    "is_empty" => Some(Ty::Bool),
                    _ => None,
                },
                Ty::Vec(elem) => match method.as_str() {
                    "pop" => Some(Ty::Option(elem.clone())),
                    "len" => Some(Ty::Int(IntTy::usize())),
                    "is_empty" => Some(Ty::Bool),
                    _ => None,
                },
                Ty::Option(elem) => match method.as_str() {
                    "unwrap" | "unwrap_or" => Some((*elem).clone()),
                    "is_some" | "is_none" => Some(Ty::Bool),
                    "copied" | "cloned" => match &*elem {
                        Ty::Ref(inner) | Ty::RefMut(inner) => {
                            Some(Ty::Option(inner.clone()))
                        }
                        _ => None,
                    },
                    "or" | "and" => Some(Ty::Option(elem.clone())),
                    _ => None,
                },
                Ty::HashMap(_, v) => match method.as_str() {
                    "get" => Some(Ty::Option(Box::new(Ty::Ref(v.clone())))),
                    "get_mut" => Some(Ty::Option(Box::new(Ty::RefMut(v.clone())))),
                    "insert" | "remove" => Some(Ty::Option(v.clone())),
                    "contains_key" | "is_empty" => Some(Ty::Bool),
                    "len" => Some(Ty::Int(IntTy::usize())),
                    "clear" => Some(Ty::Unit),
                    _ => None,
                },
                Ty::Result(ok, err) => match method.as_str() {
                    "unwrap" | "unwrap_or" => Some((*ok).clone()),
                    "unwrap_err" => Some((*err).clone()),
                    "is_ok" | "is_err" => Some(Ty::Bool),
                    _ => None,
                },
                t if method == "clone" => Some(t.clone()),
                _ => None,
            }
        }
        syn::Expr::Binary(b) => match b.op {
            syn::BinOp::Eq(_)
            | syn::BinOp::Ne(_)
            | syn::BinOp::Lt(_)
            | syn::BinOp::Le(_)
            | syn::BinOp::Gt(_)
            | syn::BinOp::Ge(_)
            | syn::BinOp::And(_)
            | syn::BinOp::Or(_) => Some(Ty::Bool),
            _ => infer_expr_ty(shared, state, &b.left),
        },
        syn::Expr::Unary(u) => {
            let inner = infer_expr_ty(shared, state, &u.expr)?;
            match u.op {
                syn::UnOp::Deref(_) => match inner {
                    Ty::Ref(i) | Ty::RefMut(i) | Ty::Box(i) => Some(*i),
                    t => Some(t),
                },
                syn::UnOp::Not(_) if inner == Ty::Bool => Some(Ty::Bool),
                _ => Some(inner),
            }
        }
        syn::Expr::Struct(s) => {
            // `ExceptionType::E_Breakpoint { .. }` is an enum
            // variant, not a struct named E_Breakpoint; only
            // claim a struct type the model actually has.
            let segs: Vec<String> = s
                .path
                .segments
                .iter()
                .map(|x| x.ident.to_string())
                .collect();
            if segs.len() >= 2 && shared.model.enums.contains_key(&segs[segs.len() - 2]) {
                return Some(Ty::Enum(segs[segs.len() - 2].clone()));
            }
            let name = segs.last()?.clone();
            if shared.model.structs.contains_key(&name) {
                Some(Ty::Struct(name))
            } else if shared.model.enums.contains_key(&name) {
                Some(Ty::Enum(name))
            } else {
                None
            }
        }
        syn::Expr::Array(a) => {
            let first = a.elems.first()?;
            let et = infer_expr_ty(shared, state, first)?;
            Some(Ty::Array(Box::new(et), ArrayLen::Const(a.elems.len())))
        }
        syn::Expr::Tuple(t) => {
            let mut ts = Vec::new();
            for e in &t.elems {
                ts.push(infer_expr_ty(shared, state, e)?);
            }
            Some(Ty::Tuple(ts))
        }
        syn::Expr::Call(c) => {
            let syn::Expr::Path(p) = &*c.func else { return None };
            let name = p.path.segments.last()?.ident.to_string();
            match name.as_str() {
                "Some" if c.args.len() == 1 => {
                    let inner = infer_expr_ty(shared, state, &c.args[0])?;
                    Some(Ty::Option(Box::new(inner)))
                }
                "from_le_bytes" | "from_be_bytes" if p.path.segments.len() == 2 => {
                    int_ty_from_suffix(&p.path.segments[0].ident.to_string())
                }
                _ => None,
            }
        }
        syn::Expr::Repeat(r) => {
            let et = infer_expr_ty(shared, state, &r.expr)?;
            let consts = state_const_vals(shared, state);
            let n = eval_const_int(&r.len, &consts).ok()?;
            Some(Ty::Array(Box::new(et), ArrayLen::Const(n as usize)))
        }
        syn::Expr::Lit(l) => match &l.lit {
            syn::Lit::Int(i) => Some(
                int_ty_from_suffix(i.suffix())
                    .unwrap_or(Ty::Int(IntTy::new(true, 32))),
            ),
            syn::Lit::Float(f) => Some(Ty::Float(if f.suffix() == "f32" { 32 } else { 64 })),
            syn::Lit::Bool(_) => Some(Ty::Bool),
            syn::Lit::Char(_) => Some(Ty::Int(IntTy::new(false, 32))),
            _ => None,
        },
        syn::Expr::If(i) => {
            let then_ty = infer_block_ty(shared, state, &i.then_branch)?;
            match &i.else_branch {
                Some((_, e)) => {
                    let else_ty = infer_branch_ty(shared, state, e)?;
                    join_result_ty(&then_ty, &else_ty)
                }
                None => Some(Ty::Unit),
            }
        }
        syn::Expr::Block(b) => infer_block_ty(shared, state, &b.block),
        syn::Expr::Match(m) => {
            let mut acc: Option<Ty> = None;
            for arm in &m.arms {
                let t = infer_branch_ty(shared, state, &arm.body)?;
                acc = Some(match acc {
                    None => t,
                    Some(prev) => join_result_ty(&prev, &t)?,
                });
            }
            acc
        }
        _ => None,
    }
}

fn unify_ty_infer(
    param: &Ty,
    actual: &Ty,
    type_map: &mut FastMap<String, Ty>,
    const_map: &mut FastMap<String, i128>,
) {
    match (param, actual) {
        (Ty::Param(p), a) => {
            type_map.entry(p.clone()).or_insert_with(|| a.clone());
        }
        (Ty::Bits(ArrayLen::Param(p)), Ty::Bits(ArrayLen::Const(n))) => {
            const_map.entry(p.clone()).or_insert(*n as i128);
        }
        (Ty::Array(pe, pl), Ty::Array(ae, al)) => {
            unify_ty_infer(pe, ae, type_map, const_map);
            if let (ArrayLen::Param(p), ArrayLen::Const(n)) = (pl, al) {
                const_map.entry(p.clone()).or_insert(*n as i128);
            }
        }
        (Ty::PendingBatch(pe, pl), Ty::PendingBatch(ae, al)) => {
            unify_ty_infer(pe, ae, type_map, const_map);
            if let (ArrayLen::Param(p), ArrayLen::Const(n)) = (pl, al) {
                const_map.entry(p.clone()).or_insert(*n as i128);
            }
        }
        (Ty::Option(pe), Ty::Option(ae))
        | (Ty::Pending(pe), Ty::Pending(ae))
        | (Ty::Next(pe), Ty::Next(ae))
        | (Ty::Poison(pe), Ty::Poison(ae))
        | (Ty::Probe(pe), Ty::Probe(ae))
        | (Ty::Vec(pe), Ty::Vec(ae)) => unify_ty_infer(pe, ae, type_map, const_map),
        (Ty::Ref(pe), Ty::Ref(ae)) | (Ty::RefMut(pe), Ty::RefMut(ae)) => {
            unify_ty_infer(pe, ae, type_map, const_map)
        }
        (Ty::Tuple(ps), Ty::Tuple(as_)) if ps.len() == as_.len() => {
            for (p, a) in ps.iter().zip(as_.iter()) {
                unify_ty_infer(p, a, type_map, const_map);
            }
        }
        (Ty::StructInst(pn, pts, pcs), Ty::StructInst(an, ats, acs)) if pn == an => {
            for (p, a) in pts.iter().zip(ats.iter()) {
                unify_ty_infer(p, a, type_map, const_map);
            }
            for (p, a) in pcs.iter().zip(acs.iter()) {
                if let (ArrayLen::Param(pp), ArrayLen::Const(n)) = (p, a) {
                    const_map.entry(pp.clone()).or_insert(*n as i128);
                }
            }
        }
        (Ty::StructInst(pn, pts, pcs), Ty::Struct(an)) => {
            // Actual is the specialized/mangled name, e.g.
            // param CommitOutputBus<NT> vs actual
            // CommitOutputBus__1: trailing __<n> parts are the
            // const args (type args would be non-numeric and
            // cannot be recovered this way).
            if pts.is_empty() {
                if let Some(rest) = an.strip_prefix(&format!("{pn}__")) {
                    let parts: Vec<&str> = rest.split("__").collect();
                    if parts.len() == pcs.len() {
                        for (p, part) in pcs.iter().zip(parts.iter()) {
                            if let (ArrayLen::Param(pp), Ok(n)) =
                                (p, part.parse::<i128>())
                            {
                                const_map.entry(pp.clone()).or_insert(n);
                            }
                        }
                    }
                }
            }
        }
        _ => {}
    }
}


/// Evaluate the generic arguments of an associated-call type
/// segment exactly: provided turbofish arguments, else the
/// declared defaults, else an error (never guess). Const
/// arguments evaluate against model consts plus the enclosing
/// specialized body's const parameters (e.g. NT=1 in IQCL__1).
fn eval_assoc_generic_args(
    shared: &Shared,
    state: &State,
    seg: &syn::PathSegment,
    generics: &syn::Generics,
) -> Result<(Vec<Ty>, Vec<i128>), String> {
    let provided: Vec<&syn::GenericArgument> = match &seg.arguments {
        syn::PathArguments::None => Vec::new(),
        syn::PathArguments::AngleBracketed(ab) => ab.args.iter().collect(),
        _ => return Err("unsupported generic arguments".to_string()),
    };
    let params: Vec<&syn::GenericParam> = generics.params.iter().collect();
    if provided.len() > params.len() {
        return Err("too many generic arguments".to_string());
    }
    let consts = state_const_vals(shared, state);
    let mut type_args = Vec::new();
    let mut const_args = Vec::new();
    for (i, param) in params.iter().enumerate() {
        match param {
            syn::GenericParam::Type(tp) => {
                let ty = match provided.get(i) {
                    Some(syn::GenericArgument::Type(t)) => resolve_state_ty(t, shared, state)?,
                    Some(_) => return Err("generic argument kind mismatch".to_string()),
                    None => match &tp.default {
                        Some(d) => resolve_state_ty(d, shared, state)?,
                        None => {
                            return Err(format!(
                                "missing type argument for `{}` and no default",
                                tp.ident
                            ))
                        }
                    },
                };
                if crate::model::ty_has_param(&ty) {
                    return Err(format!("type argument for `{}` is not concrete", tp.ident));
                }
                type_args.push(ty);
            }
            syn::GenericParam::Const(cp) => {
                let v = match provided.get(i) {
                    Some(syn::GenericArgument::Const(e)) => eval_const_int(e, &consts)
                        .map_err(|e| format!("const argument {}: {e}", cp.ident))?,
                    Some(syn::GenericArgument::Type(syn::Type::Path(tp)))
                        if tp.qself.is_none() && tp.path.segments.len() == 1 =>
                    {
                        let name = tp.path.segments[0].ident.to_string();
                        *consts
                            .get(&name)
                            .ok_or_else(|| format!("unknown const `{name}`"))?
                    }
                    Some(_) => return Err("generic argument kind mismatch".to_string()),
                    None => match &cp.default {
                        Some(d) => eval_const_int(d, &consts)
                            .map_err(|e| format!("const default {}: {e}", cp.ident))?,
                        None => {
                            return Err(format!(
                                "missing const argument for `{}` and no default",
                                cp.ident
                            ))
                        }
                    },
                };
                const_args.push(v);
            }
            _ => return Err("unsupported generic parameter".to_string()),
        }
    }
    Ok((type_args, const_args))
}

/// Resolve an associated call `T::<args>::m(...)` where T is a
/// type alias, a generic component, or a generic composite
/// struct. Returns Some(val) on exact resolution, None when the
/// call is not of this form, and Err (honest fallback) when it
/// is of this form but cannot be resolved exactly.
///
/// - Alias / generic component: expand the alias, evaluate the
///   generic arguments exactly, require a matching collected
///   instantiation, and call its specialized plain method
///   (frontend-compiled body).
/// - Generic composite struct: require the exact instantiation
///   (turbofish, or the expected type) and bridge to a stub shim
///   that calls `Base::<exact args>::m` in rustc. The build-tree
///   body is not frontend-compiled; specializing it would
///   cascade through local type aliases and sub-builders.
#[allow(clippy::too_many_arguments)]
fn lower_generic_assoc_call(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    seg: &syn::PathSegment,
    mname: &str,
    c: &syn::ExprCall,
    expected: Option<&Ty>,
) -> Result<Option<Val>, String> {
    let raw_name = seg.ident.to_string();
    // Expand alias segment to its target type segment.
    // Block-local generic aliases shadow module aliases.
    let target_seg: syn::PathSegment = if let Some(alias) = state.local_aliases.get(&raw_name) {
        let mut expanded = crate::types::expand_alias_item(alias, seg, 0);
        // The target may itself head with another local alias.
        for _ in 0..32 {
            let next = match &expanded {
                syn::Type::Path(tp) if tp.qself.is_none() => tp
                    .path
                    .segments
                    .last()
                    .and_then(|s| {
                        state
                            .local_aliases
                            .get(&s.ident.to_string())
                            .map(|a| crate::types::expand_alias_item(a, s, 0))
                    }),
                _ => None,
            };
            match next {
                Some(t) => expanded = t,
                None => break,
            }
        }
        match expanded {
            syn::Type::Path(tp) => tp
                .path
                .segments
                .last()
                .cloned()
                .ok_or_else(|| format!("local alias `{raw_name}` expands to non-path type"))?,
            _ => return Err(format!("local alias `{raw_name}` expands to non-path type")),
        }
    } else if let Some(ad) = shared.model.alias_defs.get(&raw_name) {
        if ad.ambiguous {
            return Err(format!("type alias `{raw_name}` is ambiguous"));
        }
        let ty = syn::Type::Path(syn::TypePath {
            qself: None,
            path: syn::Path {
                leading_colon: None,
                segments: std::iter::once(seg.clone()).collect(),
            },
        });
        let expanded = crate::types::expand_alias_type(&ty, 0)
            .ok_or_else(|| format!("cannot expand type alias `{raw_name}`"))?;
        match expanded {
            syn::Type::Path(tp) => tp
                .path
                .segments
                .last()
                .cloned()
                .ok_or_else(|| format!("alias `{raw_name}` expands to non-path type"))?,
            _ => return Err(format!("alias `{raw_name}` expands to non-path type")),
        }
    } else {
        seg.clone()
    };
    let tname = crate::types::resolve_name(&target_seg.ident.to_string());
    let tname = if shared.model.components.contains_key(&tname)
        || shared.model.structs.contains_key(&tname)
    {
        tname
    } else {
        target_seg.ident.to_string()
    };

    // Generic component (possibly via alias): specialized plain method.
    if let Some(comp) = shared.model.components.get(&tname).cloned() {
        if !comp.is_generic {
            return Ok(None);
        }
        let (type_args, const_args) =
            eval_assoc_generic_args(shared, state, &target_seg, &comp.generics)?;
        let matches: Vec<&crate::model::Instantiation> = shared
            .model
            .instantiations
            .iter()
            .filter(|inst| {
                inst.comp_name == tname
                    && inst.type_args == type_args
                    && inst.const_args.iter().map(|(_, _, v)| *v).collect::<Vec<_>>()
                        == const_args
            })
            .collect();
        let inst = match matches.as_slice() {
            [one] => *one,
            [] => {
                return Err(format!(
                    "no collected instantiation of {tname} with exact generic arguments {const_args:?}"
                ))
            }
            _ => return Err(format!("ambiguous instantiation of {tname}")),
        };
        let pm = shared
            .model
            .plain_methods
            .get(&(inst.mangled.clone(), mname.to_string()))
            .cloned()
            .ok_or_else(|| {
                format!("no specialized plain method {}::{mname}", inst.mangled)
            })?;
        if !matches!(pm.self_kind, SelfKind::None) {
            return Err(format!("{}::{mname} is not an associated function", inst.mangled));
        }
        if c.args.len() != pm.args.len() {
            return Err(format!("method {}::{mname} arity mismatch", inst.mangled));
        }
        let mut ptrs = vec![builder.ins().iconst(types::I64, 0)];
        for (i, (_, aty)) in pm.args.iter().enumerate() {
            let av = lower_expr(builder, module, shared, state, &c.args[i], Some(aty))?;
            let av = coerce_val_state(builder, module, shared, state, &av, aty)?;
            ptrs.push(arg_ptr(builder, module, shared, state, &av)?);
        }
        let is_unit = matches!(pm.ret, Ty::Unit);
        let out_addr = if is_unit {
            None
        } else {
            Some(alloc_local(builder, state, &pm.ret, shared.model)?)
        };
        if let Some(o) = out_addr {
            ptrs.push(o);
        }
        ptrs.push(state.desc);
        let fname = format!("__cl_method_{}_{mname}", inst.mangled);
        let params = vec![types::I64; ptrs.len()];
        let _ = call_extern(builder, module, shared, &fname, &params, &[], &ptrs)?;
        if is_unit {
            return Ok(Some(Val { ty: Ty::Unit, kind: ValKind::Unit }));
        }
        let out = out_addr.unwrap();
        if pm.ret.is_scalar() {
            let v = builder.ins().load(cl_type(&pm.ret)?, MemFlagsData::trusted(), out, 0);
            return Ok(Some(Val { ty: pm.ret, kind: ValKind::Scalar(v) }));
        }
        if matches!(pm.ret, Ty::Ref(_) | Ty::RefMut(_)) && !is_fat_ref(&pm.ret) {
            let ptr = builder.ins().load(types::I64, MemFlagsData::trusted(), out, 0);
            return Ok(Some(Val { ty: pm.ret, kind: ValKind::Addr(ptr) }));
        }
        return Ok(Some(Val { ty: pm.ret, kind: ValKind::Addr(out) }));
    }

    // Generic composite struct: exact-instantiation stub shim.
    if let Some(sd) = shared.model.structs.get(&tname).cloned() {
        if !sd.is_generic {
            return Ok(None);
        }
        let pm = match shared
            .model
            .generic_plain_methods
            .get(&(tname.clone(), mname.to_string()))
            .cloned()
        {
            Some(pm) => pm,
            None => return Ok(None),
        };
        if !matches!(pm.self_kind, SelfKind::None) {
            return Err(format!("{tname}::{mname} is not an associated function"));
        }
        if c.args.len() != pm.args.len() {
            return Err(format!("method {tname}::{mname} arity mismatch"));
        }
        // Exact instantiation: turbofish if given, else expected type.
        let has_turbofish = matches!(
            target_seg.arguments,
            syn::PathArguments::AngleBracketed(ref ab) if !ab.args.is_empty()
        );
        let (type_args, const_args, mangled) = if has_turbofish {
            let (ta, ca) = eval_assoc_generic_args(shared, state, &target_seg, &sd.generics)?;
            let m: Vec<&crate::model::StructInstantiation> = shared
                .model
                .struct_instantiations
                .iter()
                .filter(|si| si.base == tname && si.type_args == ta && si.const_args == ca)
                .collect();
            match m.as_slice() {
                [one] => (ta, ca, one.mangled.clone()),
                [] => {
                    return Err(format!(
                        "no collected instantiation of {tname} with exact generic arguments {ca:?}"
                    ))
                }
                _ => return Err(format!("ambiguous instantiation of {tname}")),
            }
        } else {
            // No turbofish: the expected type must name the exact
            // instantiation; defaults are never assumed.
            let exp = expected.ok_or_else(|| {
                format!("{tname}::{mname} needs turbofish or an expected type")
            })?;
            match exp {
                Ty::Struct(mangled) => {
                    let m: Vec<&crate::model::StructInstantiation> = shared
                        .model
                        .struct_instantiations
                        .iter()
                        .filter(|si| si.base == tname && &si.mangled == mangled)
                        .collect();
                    match m.as_slice() {
                        [one] => (
                            one.type_args.clone(),
                            one.const_args.clone(),
                            one.mangled.clone(),
                        ),
                        _ => {
                            return Err(format!(
                                "expected type {mangled} is not a collected instantiation of {tname}"
                            ))
                        }
                    }
                }
                Ty::StructInst(base, ts, cs) if base == &tname => {
                    let ca: Vec<i128> = cs
                        .iter()
                        .map(|c| match c {
                            ArrayLen::Const(v) => Ok(*v as i128),
                            ArrayLen::Param(p) => {
                                Err(format!("expected type const argument `{p}` is not concrete"))
                            }
                        })
                        .collect::<Result<_, _>>()?;
                    let m: Vec<&crate::model::StructInstantiation> = shared
                        .model
                        .struct_instantiations
                        .iter()
                        .filter(|si| si.base == tname && &si.type_args == ts && si.const_args == ca)
                        .collect();
                    match m.as_slice() {
                        [one] => (ts.clone(), ca, one.mangled.clone()),
                        _ => {
                            return Err(format!(
                                "expected type is not a collected instantiation of {tname}"
                            ))
                        }
                    }
                }
                other => {
                    return Err(format!(
                        "{tname}::{mname} expected type {} does not name an instantiation",
                        other.key()
                    ))
                }
            }
        };
        let type_map: FastMap<String, Ty> = sd
            .type_params
            .iter()
            .cloned()
            .zip(type_args.iter().cloned())
            .collect();
        let const_map: FastMap<String, i128> = sd
            .const_params
            .iter()
            .cloned()
            .zip(const_args.iter().copied())
            .collect();
        let subst = |ty: &Ty| -> Ty {
            let t = subst_ty(ty, &type_map, &const_map);
            let t = match &t {
                Ty::Struct(n) if n == &tname || n == "Self" => Ty::Struct(mangled.clone()),
                other => other.clone(),
            };
            rewrite_ty_struct_insts(&t, &shared.model.structs)
        };
        let arg_tys: Vec<Ty> = pm.args.iter().map(|(_, t)| subst(t)).collect();
        let ret_ty = subst(&pm.ret);
        if arg_tys.iter().any(crate::model::ty_has_param)
            || crate::model::ty_has_param(&ret_ty)
        {
            return Err(format!("{tname}::{mname} signature is not concrete"));
        }
        if let Some(exp) = expected {
            if !matches!(ret_ty, Ty::Unit) && &ret_ty != exp {
                return Err(format!(
                    "{tname}::{mname} return {} does not match expected {}",
                    ret_ty.key(),
                    exp.key()
                ));
            }
        }
        // Exact rust call expression with validated generic args.
        let mut generic_strs: Vec<String> = Vec::new();
        let mut ti = 0;
        let mut ci = 0;
        for param in &sd.generics.params {
            match param {
                syn::GenericParam::Type(_) => {
                    generic_strs.push(rust_type(&type_args[ti], &shared.model.structs));
                    ti += 1;
                }
                syn::GenericParam::Const(cp) => {
                    let is_bool = matches!(&cp.ty, syn::Type::Path(tp) if tp.path.is_ident("bool"));
                    generic_strs.push(if is_bool {
                        if const_args[ci] != 0 { "true".to_string() } else { "false".to_string() }
                    } else {
                        const_args[ci].to_string()
                    });
                    ci += 1;
                }
                _ => return Err("unsupported generic parameter".to_string()),
            }
        }
        let base_path = sd.rust_path.clone();
        let call_expr = if generic_strs.is_empty() {
            format!("{base_path}::{mname}")
        } else {
            format!("{base_path}::<{}>::{mname}", generic_strs.join(", "))
        };
        let fname = format!("__cl_plaincall_{mangled}_{mname}");
        shared.plain_call_shims.entry(fname.clone()).or_insert(PlainCallShim {
            call_expr,
            args: arg_tys.clone(),
            ret: ret_ty.clone(),
            base: tname.clone(),
            method: mname.to_string(),
            mangled: mangled.clone(),
            type_args: type_args.clone(),
            const_args: const_args.clone(),
        });
        let mut ptrs = vec![builder.ins().iconst(types::I64, 0)];
        for (i, aty) in arg_tys.iter().enumerate() {
            let av = lower_expr(builder, module, shared, state, &c.args[i], Some(aty))?;
            let av = coerce_val_state(builder, module, shared, state, &av, aty)?;
            // arg_ptr, not val_ptr: a frontend-compiled
            // plaincall body binds each argument as a pointer
            // to the argument value (thin ref = pointer to
            // pointer); the fallback stub shim matches.
            // Wiring bodies pass `&mut Sim` this way.
            ptrs.push(arg_ptr(builder, module, shared, state, &av)?);
        }
        let is_unit = matches!(ret_ty, Ty::Unit);
        let out_addr = if is_unit {
            None
        } else {
            Some(alloc_local(builder, state, &ret_ty, shared.model)?)
        };
        if let Some(o) = out_addr {
            ptrs.push(o);
        }
        ptrs.push(state.desc);
        let params = vec![types::I64; ptrs.len()];
        let _ = call_extern(builder, module, shared, &fname, &params, &[types::I32], &ptrs)?;
        if is_unit {
            return Ok(Some(Val { ty: Ty::Unit, kind: ValKind::Unit }));
        }
        let out = out_addr.unwrap();
        if ret_ty.is_scalar() {
            let v = builder.ins().load(cl_type(&ret_ty)?, MemFlagsData::trusted(), out, 0);
            return Ok(Some(Val { ty: ret_ty, kind: ValKind::Scalar(v) }));
        }
        if matches!(ret_ty, Ty::Ref(_) | Ty::RefMut(_)) && !is_fat_ref(&ret_ty) {
            let ptr = builder.ins().load(types::I64, MemFlagsData::trusted(), out, 0);
            return Ok(Some(Val { ty: ret_ty, kind: ValKind::Addr(ptr) }));
        }
        return Ok(Some(Val { ty: ret_ty, kind: ValKind::Addr(out) }));
    }
    Ok(None)
}

fn lower_call(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    c: &syn::ExprCall,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    // Inner `fn` item call: compiled like a capture-free closure
    // (ctx carries only the layout descriptor).
    if let syn::Expr::Path(p) = &*c.func {
        if p.path.segments.len() == 1 && p.path.segments[0].arguments.is_none() {
            let name = p.path.segments[0].ident.to_string();
            if state.lookup(&name).is_none() {
                if let Some(inner) = state.lookup_inner_fn(&name) {
                    if c.args.len() != inner.arg_tys.len() {
                        return Err(format!("inner fn {name} arity mismatch"));
                    }
                    let ctx_ty = Ty::Array(
                        Box::new(Ty::Int(IntTy::new(false, 64))),
                        ArrayLen::Const(1),
                    );
                    let ctx_addr = alloc_local(builder, state, &ctx_ty, shared.model)?;
                    builder.ins().store(MemFlagsData::trusted(), state.desc, ctx_addr, 0);
                    let mut ptrs = vec![ctx_addr];
                    for (i, aty) in inner.arg_tys.iter().enumerate() {
                        let av = lower_expr(builder, module, shared, state, &c.args[i], Some(aty))?;
                        let av = coerce_val_state(builder, module, shared, state, &av, aty)?;
                        ptrs.push(arg_ptr(builder, module, shared, state, &av)?);
                    }
                    let out_addr = alloc_local(builder, state, &inner.ret_ty, shared.model)?;
                    ptrs.push(out_addr);
                    let local = module.declare_func_in_func(inner.fid, builder.func);
                    let call = builder.ins().call(local, &ptrs);
                    let status = builder.inst_results(call)[0];
                    emit_dynamic_fault(builder, state, status);
                    if inner.ret_ty.is_unit() {
                        return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
                    }
                    return load_from_addr(builder, &inner.ret_ty, out_addr);
                }
            }
        }
    }
    if let syn::Expr::Path(p) = &*c.func {
        if p.path.segments.len() == 2 && p.path.segments[0].ident == "Bits" {
            let method = p.path.segments[1].ident.to_string();
            let n = bits_width_from_seg(&p.path.segments[0], shared, state, expected)?;
            shared.bits_widths.insert(n);
            let ty = Ty::Bits(ArrayLen::Const(n));
            let addr = alloc_local(builder, state, &ty, shared.model)?;
            match method.as_str() {
                "from_u64" => {
                    if c.args.len() != 1 {
                        return Err("Bits::from_u64 expects one arg".to_string());
                    }
                    let u64ty = Ty::Int(IntTy::new(false, 64));
                    let v = lower_expr(
                        builder,
                        module,
                        shared,
                        state,
                        &c.args[0],
                        Some(&u64ty),
                    )?;
                    let v = coerce_val(builder, &v, &u64ty)?;
                    let sv = load_scalar(builder, &v)?;
                    let fname = format!("{}_from_u64", bits_prefix(n));
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[],
                        &[sv, addr],
                    )?;
                    return Ok(Val { ty, kind: ValKind::Addr(addr) });
                }
                "from_u128" => {
                    if c.args.len() != 1 {
                        return Err("Bits::from_u128 expects one arg".to_string());
                    }
                    let u128ty = Ty::Int(IntTy::new(false, 128));
                    let v = lower_expr(
                        builder,
                        module,
                        shared,
                        state,
                        &c.args[0],
                        Some(&u128ty),
                    )?;
                    let v = coerce_val(builder, &v, &u128ty)?;
                    let sv = load_scalar(builder, &v)?;
                    let (lo, hi) = builder.ins().isplit(sv);
                    let fname = format!("{}_from_u128", bits_prefix(n));
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64, types::I64],
                        &[],
                        &[lo, hi, addr],
                    )?;
                    return Ok(Val { ty, kind: ValKind::Addr(addr) });
                }
                "from_bool" => {
                    if c.args.len() != 1 {
                        return Err("Bits::from_bool expects one arg".to_string());
                    }
                    let v = lower_expr(builder, module, shared, state, &c.args[0], Some(&Ty::Bool))?;
                    let sv = load_scalar(builder, &v)?;
                    let fname = format!("{}_from_bool", bits_prefix(n));
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I32, types::I64],
                        &[],
                        &[sv, addr],
                    )?;
                    return Ok(Val { ty, kind: ValKind::Addr(addr) });
                }
                _ => return Err(format!("unsupported Bits constructor `{method}`")),
            }
        }
    }
    if let syn::Expr::Path(p) = &*c.func {
        if p.path.segments.len() == 1 {
            let name = p.path.segments[0].ident.to_string();
            if name == "bind" && c.args.len() == 3 {
                // bind(&mut caller, &handle, Comp::action_ref(..))
                let caller_expr = match &c.args[0] {
                    syn::Expr::Reference(r) => &*r.expr,
                    e => e,
                };
                let (caller_addr, caller_ty) = lower_place(builder, module, shared, state, caller_expr)?;
                let caller_ty = match &caller_ty {
                    Ty::Ref(i) | Ty::RefMut(i) => (**i).clone(),
                    t => t.clone(),
                };
                let handle_expr = match &c.args[1] {
                    syn::Expr::Reference(r) => &*r.expr,
                    e => e,
                };
                let (handle_addr, handle_ty) = lower_place(builder, module, shared, state, handle_expr)?;
                let comp_name = match &handle_ty {
                    Ty::CompHandle(n) => resolve_comp_name(shared, n)
                        .ok_or_else(|| format!("bind handle {n} not uniquely specialized"))?,
                    Ty::Ref(i) | Ty::RefMut(i) => match &**i {
                        Ty::CompHandle(n) => resolve_comp_name(shared, n)
                            .ok_or_else(|| format!("bind handle {n} not uniquely specialized"))?,
                        t => return Err(format!("bind handle type {} unsupported", t.key())),
                    },
                    t => return Err(format!("bind handle type {} unsupported", t.key())),
                };
                // Method ref expression: Comp::action_ref(const..)
                let syn::Expr::Call(ref_call) = &c.args[2] else {
                    return Err("bind third arg must be a method ref call".to_string());
                };
                let syn::Expr::Path(ref_path) = &*ref_call.func else {
                    return Err("bind method ref must be a path".to_string());
                };
                let ref_name = ref_path.path.segments.last().map(|seg| seg.ident.to_string()).unwrap_or_default();
                // Family-index arguments: constants bake into
                // the shim name/expr as before; a runtime index
                // (wiring loops binding `arr[i]` callers to
                // `X::action_ref(i)`) becomes an extra shim
                // parameter `__cl_arg{n}: usize`.
                let mut ref_args = Vec::new();
                let mut dyn_args: Vec<Value> = Vec::new();
                for a in &ref_call.args {
                    let consts = state_const_vals(shared, state);
                    match eval_const_int(a, &consts) {
                        Ok(v) => ref_args.push(v.to_string()),
                        Err(_) => {
                            let usize_ty = Ty::Int(IntTy::usize());
                            let av = lower_expr(builder, module, shared, state, a, Some(&usize_ty))?;
                            let av = coerce_val_state(builder, module, shared, state, &av, &usize_ty)?;
                            dyn_args.push(load_scalar(builder, &av)?);
                            ref_args.push(format!("__cl_arg{}", dyn_args.len() - 1));
                        }
                    }
                }
                let comp = shared.model.components.get(&comp_name).cloned()
                    .ok_or_else(|| format!("bind component {comp_name} unknown"))?;
                // Generic components need turbofish in expression
                // position: Comp::<args>::action_ref(..).
                let comp_expr = match comp.rust_path.find('<') {
                    Some(pos) => format!("{}::{}", &comp.rust_path[..pos], &comp.rust_path[pos..]),
                    None => comp.rust_path.clone(),
                };
                let ref_expr = format!("{}::{}({})", comp_expr, ref_name, ref_args.join(", "));
                let shim_name = format!("__cl_bind_{}_{}_{}", caller_ty.key(), comp_name, ref_name);
                // Family index distinguishes shims with same name.
                let shim_name = if ref_args.is_empty() {
                    shim_name
                } else {
                    let suffix: Vec<String> = ref_args
                        .iter()
                        .map(|a| {
                            if a.starts_with("__cl_arg") {
                                "dyn".to_string()
                            } else {
                                a.clone()
                            }
                        })
                        .collect();
                    format!("{shim_name}_{}", suffix.join("_"))
                };
                let ndyn = dyn_args.len();
                shared
                    .bind_shims
                    .entry(shim_name.clone())
                    .or_insert((
                        caller_ty,
                        comp_name,
                        ref_expr,
                        ndyn,
                        ref_name
                            .strip_suffix("_ref")
                            .unwrap_or(&ref_name)
                            .to_string(),
                    ));
                let mut ptrs = vec![caller_addr, handle_addr];
                ptrs.extend(dyn_args);
                let params = vec![types::I64; ptrs.len()];
                let _ = call_extern(builder, module, shared, &shim_name, &params, &[], &ptrs)?;
                return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
            }
            if name == "Ok" || name == "Err" {
                if c.args.len() != 1 {
                    return Err("Ok/Err expects one argument".to_string());
                }
                let Some(Ty::Result(ok, err)) = expected.cloned() else {
                    return Err("Ok/Err needs an expected Result type".to_string());
                };
                let payload_ty = if name == "Ok" { (*ok).clone() } else { (*err).clone() };
                let v = lower_expr(builder, module, shared, state, &c.args[0], Some(&payload_ty))?;
                let v = coerce_val(builder, &v, &payload_ty)?;
                let ty = Ty::Result(ok, err);
                let addr = alloc_local(builder, state, &ty, shared.model)?;
                // arg_ptr, not val_ptr: a thin-ref payload's
                // Val Addr is the pointee, but the helper
                // ptr::reads the payload value (the pointer).
                let payload = arg_ptr(builder, module, shared, state, &v)?;
                let tag = if name == "Ok" { 0 } else { 1 };
                tagged_make(
                    builder, shared, state, &ty, tag, Some((&payload_ty, payload)), addr,
                )?;
                return Ok(Val { ty, kind: ValKind::Addr(addr) });
            }
            if name == "Some" {
                if c.args.len() != 1 {
                    return Err("Some expects one argument".to_string());
                }
                let exp_elem = expected.and_then(|e| e.option_elem().cloned());
                let v = lower_expr(
                    builder,
                    module,
                    shared,
                    state,
                    &c.args[0],
                    exp_elem.as_ref(),
                )?;
                let elem = exp_elem.unwrap_or_else(|| v.ty.clone());
                let v = coerce_val_state(builder, module, shared, state, &v, &elem)?;
                let ty = Ty::Option(Box::new(elem.clone()));
                let addr = alloc_local(builder, state, &ty, shared.model)?;
                // arg_ptr, not val_ptr: see Ok/Err above
                // (Some(&x) must store the pointer, not x).
                let payload = arg_ptr(builder, module, shared, state, &v)?;
                tagged_make(
                    builder, shared, state, &ty, 1, Some((&elem, payload)), addr,
                )?;
                return Ok(Val {
                    ty,
                    kind: ValKind::Addr(addr),
                });
            }
        }
    }
    if let syn::Expr::Path(p) = &*c.func {
        if p.path.segments.len() == 2 {
            let mut tname = p.path.segments[0].ident.to_string();
            let mname = p.path.segments[1].ident.to_string();
            if tname == "Self" {
                tname = state
                    .impl_type
                    .clone()
                    .unwrap_or_else(|| state.comp_name.clone());
            }
            if mname == "new" {
                match tname.as_str() {
                    "Box" => {
                        let inner = match expected {
                            Some(Ty::Box(inner)) => (**inner).clone(),
                            _ => {
                                let av = lower_expr(builder, module, shared, state, &c.args[0], None)?;
                                av.ty.clone()
                            }
                        };
                        let box_ty = Ty::Box(Box::new(inner.clone()));
                        let av = lower_expr(builder, module, shared, state, &c.args[0], Some(&inner))?;
                        let ap = val_ptr(builder, module, shared, state, &av)?;
                        let out_addr = alloc_local(builder, state, &box_ty, shared.model)?;
                        box_new_inline(builder, module, shared, state, &inner, out_addr, ap)?;
                        return Ok(Val { ty: box_ty, kind: ValKind::Addr(out_addr) });
                    }
                    "HashMap" => {
                        let Some(Ty::HashMap(k, _)) = expected else {
                            return Err("HashMap::new needs an expected HashMap type".to_string());
                        };
                        let k = (**k).clone();
                        let ty = expected.unwrap().clone();
                        let out_addr = alloc_local(builder, state, &ty, shared.model)?;
                        container_new_inline(builder, shared, state, &k, out_addr)?;
                        return Ok(Val { ty, kind: ValKind::Addr(out_addr) });
                    }
                    "Vec" => {
                        let Some(Ty::Vec(elem)) = expected else {
                            return Err("Vec::new needs an expected Vec type".to_string());
                        };
                        let elem = (**elem).clone();
                        let ty = expected.unwrap().clone();
                        let out_addr = alloc_local(builder, state, &ty, shared.model)?;
                        vec_new_inline(builder, shared, state, &elem, out_addr)?;
                        return Ok(Val { ty, kind: ValKind::Addr(out_addr) });
                    }
                    "VecDeque" => {
                        let Some(Ty::VecDeque(elem)) = expected else {
                            return Err("VecDeque::new needs an expected VecDeque type".to_string());
                        };
                        let elem = (**elem).clone();
                        let ty = expected.unwrap().clone();
                        let out_addr = alloc_local(builder, state, &ty, shared.model)?;
                        container_new_inline(builder, shared, state, &elem, out_addr)?;
                        return Ok(Val { ty, kind: ValKind::Addr(out_addr) });
                    }
                    "Sim" => {
                        let ty = expected.cloned().unwrap_or_else(|| Ty::Opaque("Sim".to_string()));
                        let out_addr = alloc_local(builder, state, &ty, shared.model)?;
                        let _ = call_extern(builder, module, shared, "ratchet_sim_new_into", &[types::I64], &[], &[out_addr])?;
                        return Ok(Val { ty, kind: ValKind::Addr(out_addr) });
                    }
                    _ => {}
                }
            }
            if matches!(tname.as_str(), "Caller" | "LatencyCaller" | "ContractCaller")
                && mname == "unbound"
            {
                // One type-erased facade constructor for
                // every caller type (batch 6): all caller
                // handles are 16/8 and CallerInner size is
                // independent of A/R, so the per-type
                // `__cl_caller_unbound_*` shims are gone.
                let Some(ty) = expected.cloned() else {
                    return Err("Caller::unbound needs an expected Caller type".to_string());
                };
                if !matches!(ty, Ty::Caller(_, _) | Ty::LatencyCaller(_, _))
                    && tname != "ContractCaller"
                {
                    return Err("Caller::unbound needs an expected Caller type".to_string());
                }
                let out_addr = alloc_local(builder, state, &ty, shared.model)?;
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    "ratchet_caller_unbound_into",
                    &[types::I64],
                    &[],
                    &[out_addr],
                )?;
                return Ok(Val { ty, kind: ValKind::Addr(out_addr) });
            }
            if mname == "cl_new" {
                if let Some(comp) = shared.model.components.get(&tname).cloned() {
                    if !comp.is_generic {
                        let plain: Vec<FieldDef> = comp
                            .fields
                            .iter()
                            .filter(|f| f.class == FieldClass::Plain)
                            .cloned()
                            .collect();
                        if c.args.len() != plain.len() {
                            return Err(format!(
                                "cl_new arity mismatch for {tname}: {} args, {} plain fields",
                                c.args.len(),
                                plain.len()
                            ));
                        }
                        // ABI `(out, plain..., desc) -> i32`
                        // (batch 6): the frontend-emitted
                        // definition writes fields through
                        // `self` = out, so no whole-component
                        // local is needed; the honest-fallback
                        // stub shim matches.
                        let ty = Ty::Struct(tname.clone());
                        let out_addr = alloc_local(builder, state, &ty, shared.model)?;
                        let mut ptrs = vec![out_addr];
                        for (i, fd) in plain.iter().enumerate() {
                            let av = lower_expr(builder, module, shared, state, &c.args[i], Some(&fd.ty))?;
                            let ap = val_ptr(builder, module, shared, state, &av)?;
                            ptrs.push(ap);
                        }
                        ptrs.push(state.desc);
                        shared.cl_new_comps.insert(tname.clone());
                        let fname = format!("__cl_cl_new_{tname}");
                        let params = vec![types::I64; ptrs.len()];
                        let _ = call_extern(builder, module, shared, &fname, &params, &[types::I32], &ptrs)?;
                        return Ok(Val { ty, kind: ValKind::Addr(out_addr) });
                    }
                }
            }
            if (mname == "from_le_bytes" || mname == "from_be_bytes") && c.args.len() == 1 {
                if let Some(Ty::Int(ity)) = int_ty_from_suffix(&tname) {
                    // `T::from_le_bytes(bytes[a..b].try_into().unwrap())`
                    // or an array value: load the integer from
                    // the byte pointer (native little-endian;
                    // bswap for big-endian).
                    let nbytes = (ity.bits / 8) as usize;
                    let arr_ty = Ty::Array(
                        Box::new(Ty::Int(IntTy::new(false, 8))),
                        ArrayLen::Const(nbytes),
                    );
                    let arg = &c.args[0];
                    let bytes_ptr = match arg {
                        syn::Expr::MethodCall(mc)
                            if mc.method == "unwrap" && mc.args.is_empty() =>
                        {
                            match &*mc.receiver {
                                syn::Expr::MethodCall(tc)
                                    if tc.method == "try_into" && tc.args.is_empty() =>
                                {
                                    let v = lower_expr(
                                        builder,
                                        module,
                                        shared,
                                        state,
                                        &tc.receiver,
                                        None,
                                    )?;
                                    match &v.kind {
                                        ValKind::Addr(a) => {
                                            if is_fat_ref(&v.ty) {
                                                builder.ins().load(
                                                    types::I64,
                                                    MemFlagsData::trusted(),
                                                    *a,
                                                    0,
                                                )
                                            } else {
                                                *a
                                            }
                                        }
                                        _ => {
                                            return Err(
                                                "from_le_bytes slice must be an address"
                                                    .to_string(),
                                            )
                                        }
                                    }
                                }
                                _ => {
                                    let v = lower_expr(
                                        builder, module, shared, state, arg, Some(&arr_ty),
                                    )?;
                                    val_ptr(builder, module, shared, state, &v)?
                                }
                            }
                        }
                        _ => {
                            let v = lower_expr(
                                builder, module, shared, state, arg, Some(&arr_ty),
                            )?;
                            val_ptr(builder, module, shared, state, &v)?
                        }
                    };
                    let ty = Ty::Int(ity);
                    let v = builder.ins().load(
                        cl_type(&ty)?,
                        MemFlagsData::trusted(),
                        bytes_ptr,
                        0,
                    );
                    let v = if mname == "from_be_bytes" && ity.bits > 8 {
                        builder.ins().bswap(v)
                    } else {
                        v
                    };
                    return Ok(Val { ty, kind: ValKind::Scalar(v) });
                }
            }
            // A generic component's base plain method has an
            // unspecialized signature (ret `Self` is the
            // generic struct, whose approx size is wildly
            // overestimated); associated calls on it resolve
            // through lower_generic_assoc_call to the exact
            // instantiation instead (e.g. `FUPoolCL::construct()`
            // at default generic arguments in wiring bodies).
            let generic_comp = shared
                .model
                .components
                .get(&tname)
                .map(|c| c.is_generic)
                .unwrap_or(false);
            if let Some(pm) = if generic_comp {
                None
            } else {
                shared
                    .model
                    .plain_methods
                    .get(&(tname.clone(), mname.clone()))
                    .cloned()
            } {
                if matches!(pm.self_kind, SelfKind::None) {
                    if c.args.len() != pm.args.len() {
                        return Err(format!("method {tname}::{mname} arity mismatch"));
                    }
                    let mut ptrs = vec![builder.ins().iconst(types::I64, 0)];
                    for (i, (_, aty)) in pm.args.iter().enumerate() {
                        let av = lower_expr(builder, module, shared, state, &c.args[i], Some(aty))?;
                        let av = coerce_val_state(builder, module, shared, state, &av, aty)?;
                        let ap = arg_ptr(builder, module, shared, state, &av)?;
                        ptrs.push(ap);
                    }
                    let is_unit = matches!(pm.ret, Ty::Unit);
                    let out_addr = if is_unit {
                        None
                    } else {
                        Some(alloc_local(builder, state, &pm.ret, shared.model)?)
                    };
                    if let Some(o) = out_addr {
                        ptrs.push(o);
                    }
                    ptrs.push(state.desc);
                    let fname = format!("__cl_method_{tname}_{mname}");
                    let params = vec![types::I64; ptrs.len()];
                    let _ = call_extern(builder, module, shared, &fname, &params, &[], &ptrs)?;
                    if is_unit {
                        return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
                    }
                    let out = out_addr.unwrap();
                    if pm.ret.is_scalar() {
                        let v = builder
                            .ins()
                            .load(cl_type(&pm.ret)?, MemFlagsData::trusted(), out, 0);
                        return Ok(Val { ty: pm.ret, kind: ValKind::Scalar(v) });
                    }
                    if matches!(pm.ret, Ty::Ref(_) | Ty::RefMut(_)) && !is_fat_ref(&pm.ret) {
                        let ptr = builder
                            .ins()
                            .load(types::I64, MemFlagsData::trusted(), out, 0);
                        return Ok(Val { ty: pm.ret, kind: ValKind::Addr(ptr) });
                    }
                    return Ok(Val { ty: pm.ret, kind: ValKind::Addr(out) });
                }
            }
            // Alias / generic associated call, e.g.
            // IntCluster::<NT>::construct() or O3Core::build(..).
            if let Some(v) = lower_generic_assoc_call(
                builder,
                module,
                shared,
                state,
                &p.path.segments[0],
                &mname,
                c,
                expected,
            )? {
                return Ok(v);
            }
        }
    }
    if let syn::Expr::Path(p) = &*c.func {
        if p.path.segments.len() == 2 {
        let tname = p.path.segments[0].ident.to_string();
        let cname = p.path.segments[1].ident.to_string();
        if let Some((ty, expr)) = shared
            .model
            .assoc_consts
            .get(&(tname, cname))
            .cloned()
        {
            return lower_expr(builder, module, shared, state, &expr, Some(&ty));
        }
    }
    if let Some((ety, vname, fields)) = resolve_enum_variant(shared, state, p, expected) {
            if c.args.len() != fields.len() {
                return Err(format!("enum variant {vname} arity mismatch"));
            }
            let mut ptrs = Vec::new();
            for (i, fty) in fields.iter().enumerate() {
                let av = lower_expr(builder, module, shared, state, &c.args[i], Some(fty))?;
                let ap = val_ptr(builder, module, shared, state, &av)?;
                ptrs.push(ap);
            }
            let out_addr = alloc_local(builder, state, &ety, shared.model)?;
            enum_make_inline(builder, shared, state, &ety, &vname, &fields, &ptrs, out_addr)?;
            return Ok(Val { ty: ety, kind: ValKind::Addr(out_addr) });
        }
        // Tuple struct construction.
        if let Some(last_seg) = p.path.segments.last() {
            let mut sname = last_seg.ident.to_string();
            if sname == "Self" {
                sname = state
                    .impl_type
                    .clone()
                    .unwrap_or_else(|| state.comp_name.clone());
            }
            if let Some(sd) = shared.model.structs.get(&sname).cloned() {
                if !sd.is_component
                    && !sd.fields.is_empty()
                    && sd.fields.iter().all(|f| f.name.chars().all(|c| c.is_ascii_digit()))
                    && c.args.len() == sd.fields.len()
                {
                    let ty = Ty::Struct(sname.clone());
                    let addr = alloc_local(builder, state, &ty, shared.model)?;
                    for (i, fd) in sd.fields.iter().enumerate() {
                        let av = lower_expr(builder, module, shared, state, &c.args[i], Some(&fd.ty))?;
                        let key = format!("ty.{}.f.{}.off", Ty::Struct(sname.clone()).key(), fd.name);
                        let off = load_layout(builder, shared, state, &key)?;
                        let faddr = builder.ins().iadd(addr, off);
                        store_value_state(builder, module, shared, state, &av, faddr)?;
                    }
                    return Ok(Val { ty, kind: ValKind::Addr(addr) });
                }
            }
        }
        let segs: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
        let last = segs.last().cloned().unwrap_or_default();
        if last == "new" || last == "default" || last == "uninit" {
            let mut target_ty: Option<Ty> = expected.cloned();
            for seg in p.path.segments.iter() {
                if seg.ident == "PendingBatch" {
                    if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                        let mut ts: Vec<Ty> = Vec::new();
                        let mut cs: Vec<ArrayLen> = Vec::new();
                        for a in &ab.args {
                            match a {
                                syn::GenericArgument::Type(t) => {
                                    ts.push(resolve_state_ty(t, shared, state)?);
                                }
                                syn::GenericArgument::Const(e) => {
                                    let consts = state_const_vals(shared, state);
                                    let cp: FastSet<String> = state.const_values.keys().cloned().collect();
                                    cs.push(resolve_const_arg(e, &consts, &cp)?);
                                }
                                _ => {}
                            }
                        }
                        if let (Some(t), Some(n)) = (ts.first(), cs.first()) {
                            target_ty = Some(Ty::PendingBatch(Box::new(t.clone()), n.clone()));
                        }
                    }
                } else if seg.ident == "Pending" || seg.ident == "Next" {
                    if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                        for a in &ab.args {
                            if let syn::GenericArgument::Type(t) = a {
                                let ty = resolve_state_ty(t, shared, state)?;
                                target_ty = Some(if seg.ident == "Pending" {
                                    Ty::Pending(Box::new(ty))
                                } else {
                                    Ty::Next(Box::new(ty))
                                });
                                break;
                            }
                        }
                    }
                } else if seg.ident == "Poison" {
                    if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                        for a in &ab.args {
                            if let syn::GenericArgument::Type(t) = a {
                                let ty = resolve_state_ty(t, shared, state)?;
                                target_ty = Some(Ty::Poison(Box::new(ty)));
                                break;
                            }
                        }
                    }
                }
            }
            if let Some(ty) = target_ty {
                match &ty {
                    Ty::PendingBatch(_, _) if last == "new" || last == "default" => {
                        let addr = alloc_local(builder, state, &ty, shared.model)?;
                        slot_new_inline(builder, shared, state, &ty, addr)?;
                        return Ok(Val { ty, kind: ValKind::Addr(addr) });
                    }
                    Ty::Poison(_) if last == "uninit" => {
                        let addr = alloc_local(builder, state, &ty, shared.model)?;
                        slot_new_inline(builder, shared, state, &ty, addr)?;
                        return Ok(Val { ty, kind: ValKind::Addr(addr) });
                    }
                    // Slot constructors inline (batch 6):
                    // zeroed payload + valid byte 2, exactly
                    // `Pending::new` / `Next::new`.
                    Ty::Pending(_) | Ty::Next(_)
                        if last == "new" || last == "default" =>
                    {
                        let addr = alloc_local(builder, state, &ty, shared.model)?;
                        slot_new_inline(builder, shared, state, &ty, addr)?;
                        return Ok(Val { ty, kind: ValKind::Addr(addr) });
                    }
                    _ => {}
                }
            }
        }
        if let Some(seg) = p.path.segments.last() {
            let name = seg.ident.to_string();
            let expected_module = if state.module_path.is_empty() {
                "crate::pure".to_string()
            } else if state.module_path.last().map(|x| x.as_str()) == Some("pure") {
                // Already inside the pure submodule (helper
                // compilation keeps the full module path).
                format!("crate::{}", state.module_path.join("::"))
            } else {
                format!("crate::{}::pure", state.module_path.join("::"))
            };
            let qualifier = if p.path.segments.len() > 1 {
                let segs: Vec<String> = p
                    .path
                    .segments
                    .iter()
                    .take(p.path.segments.len() - 1)
                    .map(|s| s.ident.to_string())
                    .collect();
                Some(segs.join("::"))
            } else {
                None
            };
            let chosen_helper = shared
                .model
                .helper_overloads
                .get(&name)
                .and_then(|v| {
                    let arity: Vec<&crate::model::HelperDef> = v
                        .iter()
                        .filter(|h| h.args.len() == c.args.len())
                        .collect();
                    let found = if let Some(q) = &qualifier {
                        let q_resolved = if q == "Self" {
                            state.impl_type.clone().unwrap_or_else(|| q.clone())
                        } else {
                            q.clone()
                        };
                        let q_norm = q_resolved.trim_start_matches("crate::");
                        arity.iter().find(|h| {
                            h.module.as_deref().is_some_and(|m| {
                                if let Some(impl_ty) = m.strip_prefix("impl::") {
                                    return impl_ty == q_norm
                                        || q_norm.ends_with(&format!("::{impl_ty}"));
                                }
                                let m_norm = m.trim_start_matches("crate::");
                                m_norm == q_norm
                                    || m_norm.ends_with(&format!("::{q_norm}"))
                                    || q_norm.ends_with(&format!("::{m_norm}"))
                            })
                        })
                    } else {
                        arity
                            .iter()
                            .find(|h| h.module.as_deref() == Some(expected_module.as_str()))
                            .or_else(|| arity.first())
                    };
                    found.map(|h| (*h).clone())
                })
                .or_else(|| shared.model.helper_fns.get(&name).cloned());
            if let Some(h) = chosen_helper {
                let mut concrete_args = h.args.clone();
                let mut concrete_ret = h.ret.clone();
                let module_prefix = match &h.module {
                    Some(m) => format!("{}_", m.trim_start_matches("crate::").replace("::", "_")),
                    None => String::new(),
                };
                let mut wrapper_name = format!(
                    "__cl_helper_{module_prefix}{name}_{}",
                    h.args.len()
                );
                if h.is_generic {
                    let mut type_map: FastMap<String, Ty> = FastMap::default();
                    let mut const_map: FastMap<String, i128> = FastMap::default();
                    let mut turbofish: Vec<String> = Vec::new();
                    let mut mangled_parts: Vec<String> = Vec::new();
                    if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                        if ab.args.len() != h.generic_order.len() {
                            return Err(format!(
                                "helper `{name}` expects {} generic args, got {}",
                                h.generic_order.len(),
                                ab.args.len()
                            ));
                        }
                        for ((is_const, pname), garg) in h.generic_order.iter().zip(ab.args.iter()) {
                            if *is_const {
                                let consts = state_const_vals(shared, state);
                                let cp: FastSet<String> = state.const_values.keys().cloned().collect();
                                let v = match garg {
                                    syn::GenericArgument::Const(e) => {
                                        eval_const_int(e, &consts).map_err(|e| {
                                            format!("helper `{name}` const arg `{pname}`: {e}")
                                        })?
                                    }
                                    syn::GenericArgument::Type(t) => {
                                        if let syn::Type::Path(tp) = t {
                                            if tp.qself.is_none() && tp.path.segments.len() == 1 {
                                                let id = tp.path.segments[0].ident.to_string();
                                                if let Some(v) = state.const_values.get(&id) {
                                                    *v
                                                } else if let Some(c) = const_lookup(shared, &id).filter(|c| c.value_known) {
                                                    c.value
                                                } else {
                                                    return Err(format!(
                                                        "unknown const `{id}` for helper `{name}`"
                                                    ));
                                                }
                                            } else {
                                                return Err(format!(
                                                    "unsupported const arg for helper `{name}`"
                                                ));
                                            }
                                        } else {
                                            return Err(format!(
                                                "unsupported const arg for helper `{name}`"
                                            ));
                                        }
                                    }
                                    _ => {
                                        return Err(format!(
                                            "unsupported const arg for helper `{name}`"
                                        ))
                                    }
                                };
                                let _ = cp;
                                const_map.insert(pname.clone(), v);
                            } else {
                                let syn::GenericArgument::Type(t) = garg else {
                                    return Err(format!(
                                        "helper `{name}` type arg `{pname}` must be a type"
                                    ));
                                };
                                let ty = resolve_state_ty(t, shared, state)?;
                                type_map.insert(pname.clone(), ty);
                            }
                        }
                    } else {
                        for (arg_expr, (_, pty)) in c.args.iter().zip(h.args.iter()) {
                            if let Some(actual) = infer_expr_ty(shared, state, arg_expr) {
                                unify_ty_infer(pty, &actual, &mut type_map, &mut const_map);
                            }
                        }
                    }
                    for (is_const, pname) in h.generic_order.iter() {
                        if *is_const {
                            let v = *const_map.get(pname).ok_or_else(|| {
                                format!("cannot infer const generic `{pname}` for helper `{name}`")
                            })?;
                            let is_bool = h
                                .const_param_types
                                .iter()
                                .find(|(n, _)| n == pname)
                                .map(|(_, t)| matches!(t, Ty::Bool))
                                .unwrap_or(false);
                            if is_bool {
                                turbofish.push(if v != 0 { "true".to_string() } else { "false".to_string() });
                                mangled_parts.push(if v != 0 { "true".to_string() } else { "false".to_string() });
                            } else {
                                turbofish.push(v.to_string());
                                mangled_parts.push(v.to_string());
                            }
                        } else {
                            let ty = type_map.get(pname).cloned().ok_or_else(|| {
                                format!("cannot infer type generic `{pname}` for helper `{name}`")
                            })?;
                            let rt = rust_type(&ty, &shared.model.structs);
                            turbofish.push(rt);
                            mangled_parts.push(ty.key());
                        }
                    }
                    concrete_args = h
                        .args
                        .iter()
                        .map(|(n, t)| {
                            (
                                n.clone(),
                                rewrite_ty_struct_insts(
                                    &subst_ty(t, &type_map, &const_map),
                                    &shared.model.structs,
                                ),
                            )
                        })
                        .collect();
                    concrete_ret = rewrite_ty_struct_insts(
                        &subst_ty(&h.ret, &type_map, &const_map),
                        &shared.model.structs,
                    );
                    let mangled: String = mangled_parts
                        .iter()
                        .map(|p| sanitize_ident(p))
                        .collect::<Vec<_>>()
                        .join("__");
                    wrapper_name = format!("__cl_helper_{module_prefix}{name}__{mangled}");
                    if !shared.helper_instances.iter().any(|i| i.wrapper_name == wrapper_name) {
                        let mut type_args: Vec<(String, Ty)> = type_map
                            .iter()
                            .map(|(k, v)| (k.clone(), v.clone()))
                            .collect();
                        type_args.sort_by(|a, b| a.0.cmp(&b.0));
                        let mut const_args: Vec<(String, Ty, i128)> = const_map
                            .iter()
                            .map(|(k, v)| {
                                let ty = h
                                    .const_param_types
                                    .iter()
                                    .find(|(n, _)| n == k)
                                    .map(|(_, t)| t.clone())
                                    .unwrap_or(Ty::Int(IntTy::usize()));
                                (k.clone(), ty, *v)
                            })
                            .collect();
                        const_args.sort_by(|a, b| a.0.cmp(&b.0));
                        shared.helper_instances.push(HelperInstance {
                            wrapper_name: wrapper_name.clone(),
                            module: h.module.clone(),
                            name: h.name.clone(),
                            turbofish,
                            args: concrete_args.clone(),
                            ret: concrete_ret.clone(),
                            type_args,
                            const_args,
                        });
                    }
                }
                if !h.is_generic {
                    concrete_args = concrete_args
                        .iter()
                        .map(|(n, t)| {
                            (
                                n.clone(),
                                rewrite_ty_struct_insts(t, &shared.model.structs),
                            )
                        })
                        .collect();
                    concrete_ret = rewrite_ty_struct_insts(&concrete_ret, &shared.model.structs);
                    // Non-pure helpers are not in the
                    // all-helpers sweep; record the instance
                    // so the instance loop compiles the body
                    // (honest shim fallback on failure).
                    if !h.is_pure
                        && !shared
                            .helper_instances
                            .iter()
                            .any(|i| i.wrapper_name == wrapper_name)
                    {
                        shared.helper_instances.push(HelperInstance {
                            wrapper_name: wrapper_name.clone(),
                            module: h.module.clone(),
                            name: h.name.clone(),
                            turbofish: Vec::new(),
                            args: concrete_args.clone(),
                            ret: concrete_ret.clone(),
                            type_args: Vec::new(),
                            const_args: Vec::new(),
                        });
                    }
                }
                if c.args.len() != concrete_args.len() {
                    return Err(format!(
                        "helper `{name}` expects {} args, got {}",
                        concrete_args.len(),
                        c.args.len()
                    ));
                }
                let mut arg_ptrs = Vec::new();
                for (arg_expr, (_, aty)) in c.args.iter().zip(concrete_args.iter()) {
                    let v = lower_expr(builder, module, shared, state, arg_expr, Some(aty))?;
                    let v = coerce_val_state(builder, module, shared, state, &v, aty)?;
                    arg_ptrs.push(val_ptr(builder, module, shared, state, &v)?);
                }
                let out_ptr = if concrete_ret.is_unit() {
                    builder.ins().iconst(types::I64, 0)
                } else {
                    alloc_local(builder, state, &concrete_ret, shared.model)?
                };
                // Call the compiled pure function directly,
                // passing desc (batch 2): no stub forwarder.
                // A helper the frontend did not compile is
                // defined by the stub under this same pure
                // name/signature (rustc body, desc ignored),
                // so the call site is uniform.
                let pure_name = pure_fn_name(&wrapper_name);
                let params = vec![types::I64; arg_ptrs.len() + 2];
                let mut call_args = arg_ptrs;
                call_args.push(out_ptr);
                call_args.push(state.desc);
                let res = call_extern(
                    builder,
                    module,
                    shared,
                    &pure_name,
                    &params,
                    &[types::I32],
                    &call_args,
                )?;
                emit_dynamic_fault(builder, state, res[0]);
                if concrete_ret.is_unit() {
                    return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
                }
                return load_from_addr(builder, &concrete_ret, out_ptr);
            }
        }
    }
    if let syn::Expr::Path(p) = &*c.func {
        if p.path.segments.last().map(|seg| seg.ident == "type_name").unwrap_or(false) {
            return Ok(Val { ty: Ty::Str, kind: ValKind::Unit });
        }
    }
    Err(format!(
        "unsupported call: {}",
        quote::quote!(#c)
    ))
}

fn lower_drain_iter_method(
    builder: &mut FunctionBuilder,
    _module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    di: &DrainIter,
    m: &syn::ExprMethodCall,
    method: &str,
) -> Result<Val, String> {
    match method {
        "next" => {
            if !m.args.is_empty() {
                return Err("drain iterator next expects no args".to_string());
            }
            let opt_ty = Ty::Option(Box::new(di.elem_ty.clone()));
            let opt_addr = alloc_local(builder, state, &opt_ty, shared.model)?;
            tagged_make(builder, shared, state, &opt_ty, 0, None, opt_addr)?;
            let idx_v = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), di.idx_addr, 0);
            let end_v = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), di.end_addr, 0);
            let cond = builder.ins().icmp(IntCC::UnsignedLessThan, idx_v, end_v);
            let some_block = new_block(builder, state);
            let done_block = new_block(builder, state);
            builder.ins().brif(cond, some_block, &[], done_block, &[]);
            state.terminated = true;
            switch_block(builder, state, some_block);
            let esize = size_of_ty(builder, shared, state, &di.elem_ty)?;
            let off = builder.ins().imul(idx_v, esize);
            let eaddr = builder.ins().iadd(di.arr_addr, off);
            tagged_make(
                builder, shared, state, &opt_ty, 1, Some((&di.elem_ty, eaddr)), opt_addr,
            )?;
            let next_idx = builder.ins().iadd_imm_s(idx_v, 1);
            builder.ins().store(MemFlagsData::trusted(), next_idx, di.idx_addr, 0);
            builder.ins().jump(done_block, &[]);
            state.terminated = true;
            switch_block(builder, state, done_block);
            Ok(Val {
                ty: opt_ty,
                kind: ValKind::Addr(opt_addr),
            })
        }
        "count" => {
            if !m.args.is_empty() {
                return Err("drain iterator count expects no args".to_string());
            }
            let idx_v = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), di.idx_addr, 0);
            let end_v = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), di.end_addr, 0);
            let rem = builder.ins().isub(end_v, idx_v);
            builder.ins().store(MemFlagsData::trusted(), end_v, di.idx_addr, 0);
            Ok(Val {
                ty: Ty::Int(IntTy::usize()),
                kind: ValKind::Scalar(rem),
            })
        }
        _ => Err(format!("unsupported drain iterator method `{method}`")),
    }
}

fn lower_collect_seq(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    m: &syn::ExprMethodCall,
    expected: Option<&Ty>,
) -> Result<Option<Val>, String> {
    // `seq.iter().enumerate().filter_map(|..| ..).collect()` and
    // `seq.iter().map(|..| ..).collect()` into an expected Vec.
    let Some(Ty::Vec(out_elem)) = expected.cloned() else {
        return Ok(None);
    };
    let out_elem = (*out_elem).clone();
    let mut ops: Vec<&syn::ExprMethodCall> = Vec::new();
    let mut expr: &syn::Expr = &m.receiver;
    loop {
        match expr {
            syn::Expr::MethodCall(mc) => {
                match mc.method.to_string().as_str() {
                    "iter" | "into_iter" | "enumerate" | "filter_map" | "map" | "copied" | "cloned" => {
                        ops.push(mc);
                        expr = &mc.receiver;
                    }
                    _ => break,
                }
            }
            syn::Expr::Reference(r) => expr = &r.expr,
            syn::Expr::Paren(p) => expr = &p.expr,
            _ => break,
        }
    }
    if ops.is_empty() {
        return Ok(None);
    }
    ops.reverse();
    let Some(base_ty) = infer_expr_ty(shared, state, expr) else {
        return Ok(None);
    };
    let inner_ty = match &base_ty {
        Ty::Ref(i) | Ty::RefMut(i) => (**i).clone(),
        t => t.clone(),
    };
    let elem = match &inner_ty {
        Ty::Vec(e) | Ty::Slice(e) | Ty::Array(e, _) => (**e).clone(),
        // `batch.iter()...collect()`: live entries only, no
        // drain. (into_iter would move entries out; that stays
        // unsupported here.)
        Ty::PendingBatch(e, _)
            if ops.iter().any(|op| op.method == "iter")
                && !ops.iter().any(|op| op.method == "into_iter") =>
        {
            (**e).clone()
        }
        _ => return Ok(None),
    };
    let base = lower_expr(builder, module, shared, state, expr, None)?;
    let base_addr = match &base.kind {
        ValKind::Addr(a) => *a,
        _ => return Ok(None),
    };
    let (data_ptr, len_v) = match &inner_ty {
        Ty::Slice(_) => {
            let data = builder.ins().load(types::I64, MemFlagsData::trusted(), base_addr, 0);
            let len = builder.ins().load(types::I64, MemFlagsData::trusted(), base_addr, 8);
            (data, len)
        }
        Ty::Vec(_) => {
            let len = vec_len_value(builder, base_addr);
            let data = vec_data_value(builder, base_addr);
            (data, len)
        }
        Ty::Array(_, len) => {
            let len_v = match len {
                ArrayLen::Const(n) => builder.ins().iconst(types::I64, *n as i64),
                ArrayLen::Param(_) => {
                    let key = format!("ty.{}.len", inner_ty.key());
                    load_layout(builder, shared, state, &key)?
                }
            };
            (base_addr, len_v)
        }
        Ty::PendingBatch(elem, batch_len) => {
            let len = batch_len_value(
                builder, shared, state, &inner_ty, elem, batch_len, base_addr,
            )?;
            (base_addr, len)
        }
        _ => unreachable!(),
    };
    let vec_ty = Ty::Vec(Box::new(out_elem.clone()));
    let vec_addr = alloc_local(builder, state, &vec_ty, shared.model)?;
    vec_new_inline(builder, shared, state, &out_elem, vec_addr)?;
    let idx_ty = Ty::Int(IntTy::usize());
    let idx_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let end_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let data_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let zero = builder.ins().iconst(types::I64, 0);
    builder.ins().store(MemFlagsData::trusted(), zero, idx_addr, 0);
    builder.ins().store(MemFlagsData::trusted(), len_v, end_addr, 0);
    builder.ins().store(MemFlagsData::trusted(), data_ptr, data_addr, 0);
    let header = new_block(builder, state);
    let body = new_block(builder, state);
    let step = new_block(builder, state);
    let exit = new_block(builder, state);
    builder.ins().jump(header, &[]);
    state.terminated = true;
    switch_block(builder, state, header);
    let idx_v = builder.ins().load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
    let end_cur = builder.ins().load(types::I64, MemFlagsData::trusted(), end_addr, 0);
    let cond = builder.ins().icmp(IntCC::UnsignedLessThan, idx_v, end_cur);
    builder.ins().brif(cond, body, &[], exit, &[]);
    state.terminated = true;
    switch_block(builder, state, body);
    state.loops.push(LoopCtx { break_block: exit, continue_block: step });
    let data_cur = builder.ins().load(types::I64, MemFlagsData::trusted(), data_addr, 0);
    let esize = size_of_ty(builder, shared, state, &elem)?;
    let off = builder.ins().imul(idx_v, esize);
    let eaddr = builder.ins().iadd(data_cur, off);
    let mut cur_val = Val { ty: elem.clone(), kind: ValKind::Addr(eaddr) };
    let mut cur_ty = elem.clone();
    let mut skip_block: Option<Block> = None;
    for op in &ops {
        match op.method.to_string().as_str() {
            "iter" | "into_iter" | "copied" | "cloned" => {}
            "enumerate" => {
                let tuple_ty = Ty::Tuple(vec![idx_ty.clone(), cur_ty.clone()]);
                let tuple_addr = alloc_local(builder, state, &tuple_ty, shared.model)?;
                let offsets = tuple_offsets_dynamic(builder, shared, state, &[idx_ty.clone(), cur_ty.clone()])?;
                let iaddr = builder.ins().iadd(tuple_addr, offsets[0]);
                builder.ins().store(MemFlagsData::trusted(), idx_v, iaddr, 0);
                let elen = size_of_ty(builder, shared, state, &cur_ty)?;
                let edst = builder.ins().iadd(tuple_addr, offsets[1]);
                let esrc = val_ptr(builder, module, shared, state, &cur_val)?;
                emit_copy(builder, state, edst, esrc, elen)?;
                cur_val = Val { ty: tuple_ty.clone(), kind: ValKind::Addr(tuple_addr) };
                cur_ty = tuple_ty;
            }
            "map" => {
                let syn::Expr::Closure(closure) = &op.args[0] else {
                    return Err("map expects a closure".to_string());
                };
                // Closure arg may be &(..) pattern; pass value.
                cur_val = apply_closure(builder, module, shared, state, closure, &[cur_val], Some(&out_elem))?;
                cur_ty = out_elem.clone();
            }
            "filter_map" => {
                let syn::Expr::Closure(closure) = &op.args[0] else {
                    return Err("filter_map expects a closure".to_string());
                };
                let opt_ty = Ty::Option(Box::new(out_elem.clone()));
                let res = apply_closure(builder, module, shared, state, closure, &[cur_val], Some(&opt_ty))?;
                let res_addr = val_ptr(builder, module, shared, state, &res)?;
                let is_some = opt_is_some(builder, res_addr);
                let some_block = new_block(builder, state);
                let none_block = new_block(builder, state);
                builder.ins().brif(is_some, some_block, &[], none_block, &[]);
                state.terminated = true;
                switch_block(builder, state, none_block);
                builder.ins().jump(step, &[]);
                state.terminated = true;
                switch_block(builder, state, some_block);
                let tmp = alloc_local(builder, state, &out_elem, shared.model)?;
                tagged_payload_copy(
                    builder, shared, state, &opt_ty, res_addr, tmp, &out_elem, 1,
                )?;
                cur_val = Val { ty: out_elem.clone(), kind: ValKind::Addr(tmp) };
                cur_ty = out_elem.clone();
                skip_block = Some(none_block);
            }
            _ => unreachable!(),
        }
    }
    let _ = skip_block;
    if cur_ty != out_elem {
        return Err(format!("collect element type mismatch: {} vs {}", cur_ty.key(), out_elem.key()));
    }
    let elem_ptr = val_ptr(builder, module, shared, state, &cur_val)?;
    vec_push_inline(builder, module, shared, state, &out_elem, vec_addr, elem_ptr)?;
    state.loops.pop();
    if !state.terminated {
        builder.ins().jump(step, &[]);
        state.terminated = true;
    }
    switch_block(builder, state, step);
    let cur = builder.ins().load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
    let next = builder.ins().iadd_imm_s(cur, 1);
    builder.ins().store(MemFlagsData::trusted(), next, idx_addr, 0);
    builder.ins().jump(header, &[]);
    state.terminated = true;
    switch_block(builder, state, exit);
    Ok(Some(Val { ty: vec_ty, kind: ValKind::Addr(vec_addr) }))
}

fn lower_name_string(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    expr: &syn::Expr,
) -> Result<Value, String> {
    match expr {
        syn::Expr::Reference(r) => lower_name_string(builder, module, shared, state, &r.expr),
        syn::Expr::Paren(p) => lower_name_string(builder, module, shared, state, &p.expr),
        syn::Expr::Lit(l) => {
            let syn::Lit::Str(s) = &l.lit else {
                return Err("add_named name must be a string".to_string());
            };
            let fat = str_lit_fat(builder, module, shared, state, &s.value())?;
            let out_addr = alloc_local(builder, state, &Ty::String, shared.model)?;
            string_from_str_inline(builder, module, shared, state, fat, out_addr)?;
            Ok(out_addr)
        }
        _ => {
            let v = lower_expr(builder, module, shared, state, expr, None)?;
            match &v.ty {
                Ty::String => val_ptr(builder, module, shared, state, &v),
                Ty::Ref(inner) | Ty::RefMut(inner) if matches!(inner.as_ref(), Ty::Str) => {
                    let fat = val_ptr(builder, module, shared, state, &v)?;
                    let out_addr = alloc_local(builder, state, &Ty::String, shared.model)?;
                    string_from_str_inline(builder, module, shared, state, fat, out_addr)?;
                    Ok(out_addr)
                }
                Ty::Str => {
                    // &str local stored as fat pointer.
                    let fat = val_ptr(builder, module, shared, state, &v)?;
                    let out_addr = alloc_local(builder, state, &Ty::String, shared.model)?;
                    string_from_str_inline(builder, module, shared, state, fat, out_addr)?;
                    Ok(out_addr)
                }
                t => Err(format!("add_named name type {} unsupported", t.key())),
            }
        }
    }
}

fn resolve_comp_name(shared: &Shared, name: &str) -> Option<String> {
    if shared.model.components.get(name).map(|c| !c.is_generic).unwrap_or(false) {
        return Some(name.to_string());
    }
    let mut cands: Vec<String> = shared
        .model
        .components
        .values()
        .filter(|c| !c.is_generic && c.name.starts_with(&format!("{name}__")))
        .map(|c| c.name.clone())
        .collect();
    if cands.len() == 1 {
        cands.pop()
    } else {
        None
    }
}

fn lower_method_call(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    m: &syn::ExprMethodCall,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    let method = m.method.to_string();
    if (method == "into" || method == "to_string" || method == "to_owned")
        && m.args.is_empty()
        && (method != "into" || matches!(expected, Some(Ty::String)))
    {
        // `&str` -> String via the from_str facade
        // (parse_elf64 error strings).
        let v = lower_expr(builder, module, shared, state, &m.receiver, None)?;
        match &v.ty {
            Ty::String => return Ok(v),
            Ty::Str => {
                let fat = val_ptr(builder, module, shared, state, &v)?;
                let out_addr = alloc_local(builder, state, &Ty::String, shared.model)?;
                string_from_str_inline(builder, module, shared, state, fat, out_addr)?;
                return Ok(Val { ty: Ty::String, kind: ValKind::Addr(out_addr) });
            }
            Ty::Ref(inner) | Ty::RefMut(inner) if matches!(inner.as_ref(), Ty::Str) => {
                let fat = val_ptr(builder, module, shared, state, &v)?;
                let out_addr = alloc_local(builder, state, &Ty::String, shared.model)?;
                string_from_str_inline(builder, module, shared, state, fat, out_addr)?;
                return Ok(Val { ty: Ty::String, kind: ValKind::Addr(out_addr) });
            }
            _ => {}
        }
    }
    if method == "or_insert_with" && m.args.len() == 1 {
        if let syn::Expr::MethodCall(entry_call) = &*m.receiver {
            if entry_call.method == "entry" && entry_call.args.len() == 1 {
                let map_val = lower_expr(builder, module, shared, state, &entry_call.receiver, None)?;
                let map_addr = match map_val.kind {
                    ValKind::Addr(a) => a,
                    _ => return Err("HashMap::entry receiver must be an address".to_string()),
                };
                let Ty::HashMap(k, v) = map_val.ty.clone() else {
                    return Err("entry() on non-HashMap".to_string());
                };
                let key_val = lower_expr(builder, module, shared, state, &entry_call.args[0], Some(&k))?;
                let key_ptr = val_ptr(builder, module, shared, state, &key_val)?;
                let syn::Expr::Closure(closure) = &m.args[0] else {
                    return Err("or_insert_with expects a closure".to_string());
                };
                let (fid, ctx_addr) = compile_closure_with_captures(builder, module, shared, state, closure, &[], &v)?;
                let local = module.declare_func_in_func(fid, builder.func);
                let faddr = builder.ins().func_addr(types::I64, local);
                let out_ty = Ty::RefMut(Box::new((*v).clone()));
                let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                if let Some(hash) = scalar_key_hash(builder, &k, key_ptr) {
                    // Inline entry (batch 8b): probe, grow +
                    // probe + init closure on vacant.
                    let stored = builder.ins().bor_imm_s(hash, 2);
                    let cap = load_word(builder, map_addr, 0);
                    let zero = builder.ins().iconst(types::I64, 0);
                    let cap_zero = builder.ins().icmp(IntCC::Equal, cap, zero);
                    let idx_ty = Ty::Int(IntTy::usize());
                    let found_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
                    let slot_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
                    store_word(builder, zero, found_addr, 0);
                    store_word(builder, zero, slot_addr, 0);
                    let probe_b = new_block(builder, state);
                    let have_b = new_block(builder, state);
                    builder.ins().brif(cap_zero, have_b, &[], probe_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, probe_b);
                    let (found, slot) = hm_probe_inline(
                        builder, shared, state, &k, &v, map_addr, key_ptr, stored,
                    )?;
                    store_word(builder, found, found_addr, 0);
                    store_word(builder, slot, slot_addr, 0);
                    builder.ins().jump(have_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, have_b);
                    let found = load_word(builder, found_addr, 0);
                    let is_found = builder.ins().icmp(IntCC::NotEqual, found, zero);
                    let occupied_b = new_block(builder, state);
                    let vacant_b = new_block(builder, state);
                    let done_b = new_block(builder, state);
                    builder.ins().brif(is_found, occupied_b, &[], vacant_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, occupied_b);
                    let slot = load_word(builder, slot_addr, 0);
                    let lay = hm_layout(builder, shared, state, &k, &v)?;
                    let val_at = builder.ins().iadd(slot, lay.voff);
                    store_word(builder, val_at, out_addr, 0);
                    builder.ins().jump(done_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, vacant_b);
                    hm_grow_for_insert(builder, module, shared, state, &k, &v, map_addr)?;
                    let (_f, slot) = hm_probe_inline(
                        builder, shared, state, &k, &v, map_addr, key_ptr, stored,
                    )?;
                    let tmp_addr = alloc_local(builder, state, &v, shared.model)?;
                    let sig = sysv_sig(&[types::I64, types::I64], &[types::I32]);
                    let sig_ref = builder.import_signature(sig);
                    let call = builder.ins().call_indirect(sig_ref, faddr, &[ctx_addr, tmp_addr]);
                    let fault = builder.inst_results(call)[0];
                    emit_dynamic_fault(builder, state, fault);
                    hm_write_slot(
                        builder, shared, state, &k, &v, map_addr, slot, stored, key_ptr, tmp_addr,
                    )?;
                    let lay = hm_layout(builder, shared, state, &k, &v)?;
                    let val_at = builder.ins().iadd(slot, lay.voff);
                    store_word(builder, val_at, out_addr, 0);
                    builder.ins().jump(done_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, done_b);
                } else {
                    request_std_shim(shared, "hashmap_entry_or_insert_with", &map_val.ty);
                    let fname = format!("__cl_hashmap_entry_or_insert_with_{}", map_val.ty.key());
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64, types::I64, types::I64, types::I64],
                        &[],
                        &[map_addr, key_ptr, faddr, ctx_addr, out_addr],
                    )?;
                }
                let ptr = builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), out_addr, 0);
                return Ok(Val { ty: out_ty, kind: ValKind::Addr(ptr) });
            }
        }
    }
    if method == "any" && m.args.len() == 1 {
        if let syn::Expr::MethodCall(iter_call) = &*m.receiver {
            if iter_call.method == "iter" && iter_call.args.is_empty() {
                let vec_val = lower_expr(builder, module, shared, state, &iter_call.receiver, None)?;
                let vec_addr = match vec_val.kind {
                    ValKind::Addr(a) => a,
                    _ => return Err("Vec::iter receiver must be an address".to_string()),
                };
                let Ty::Vec(elem) = vec_val.ty.clone() else {
                    return Err("iter() on non-Vec".to_string());
                };
                let len = vec_len_value(builder, vec_addr);
                let data = vec_data_value(builder, vec_addr);
                let syn::Expr::Closure(closure) = &m.args[0] else {
                    return Err("any expects a closure".to_string());
                };
                let (fid, ctx_addr) = compile_closure_with_captures(
                    builder,
                    module,
                    shared,
                    state,
                    closure,
                    &[(*elem).clone()],
                    &Ty::Bool,
                )?;
                let local = module.declare_func_in_func(fid, builder.func);
                let faddr = builder.ins().func_addr(types::I64, local);
                let idx_ty = Ty::Int(IntTy::usize());
                let idx_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
                let zero = builder.ins().iconst(types::I64, 0);
                builder.ins().store(MemFlagsData::trusted(), zero, idx_addr, 0);
                let res_addr = alloc_local(builder, state, &Ty::Bool, shared.model)?;
                let f8 = builder.ins().iconst(types::I8, 0);
                builder.ins().store(MemFlagsData::trusted(), f8, res_addr, 0);
                let loop_b = new_block(builder, state);
                let body_b = new_block(builder, state);
                let set_b = new_block(builder, state);
                let next_b = new_block(builder, state);
                let done_b = new_block(builder, state);
                builder.ins().jump(loop_b, &[]);
                switch_block(builder, state, loop_b);
                let idx = builder.ins().load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
                let cond = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                builder.ins().brif(cond, body_b, &[], done_b, &[]);
                switch_block(builder, state, body_b);
                let esize = size_of_ty(builder, shared, state, &elem)?;
                let off = builder.ins().imul(idx, esize);
                let elem_ptr = builder.ins().iadd(data, off);
                let out_b = alloc_local(builder, state, &Ty::Bool, shared.model)?;
                let sig = sysv_sig(&[types::I64, types::I64, types::I64], &[types::I32]);
                let sig_ref = builder.import_signature(sig);
                let call = builder.ins().call_indirect(sig_ref, faddr, &[ctx_addr, elem_ptr, out_b]);
                let _ = builder.inst_results(call);
                let bval = builder.ins().load(types::I8, MemFlagsData::trusted(), out_b, 0);
                let is_true = builder.ins().icmp_imm_s(IntCC::NotEqual, bval, 0);
                builder.ins().brif(is_true, set_b, &[], next_b, &[]);
                switch_block(builder, state, set_b);
                let one8 = builder.ins().iconst(types::I8, 1);
                builder.ins().store(MemFlagsData::trusted(), one8, res_addr, 0);
                builder.ins().jump(done_b, &[]);
                switch_block(builder, state, next_b);
                let one = builder.ins().iconst(types::I64, 1);
                let next_idx = builder.ins().iadd(idx, one);
                builder.ins().store(MemFlagsData::trusted(), next_idx, idx_addr, 0);
                builder.ins().jump(loop_b, &[]);
                switch_block(builder, state, done_b);
                let res = builder.ins().load(types::I8, MemFlagsData::trusted(), res_addr, 0);
                return Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(res) });
            }
        }
    }
    if let syn::Expr::Path(p) = &*m.receiver {
        if p.path.segments.len() == 1 {
            let rname = p.path.segments[0].ident.to_string();
            if let Some(di) = state.lookup_drain_iter(&rname) {
                return lower_drain_iter_method(builder, module, shared, state, &di, m, &method);
            }
        }
    }
    if method == "collect" && m.args.is_empty() {
        if let Some(v) = lower_collect_seq(builder, module, shared, state, m, expected)? {
            return Ok(v);
        }
        // `(0..n).map(|_| expr).collect()` -> Vec with expected elem.
        if let syn::Expr::MethodCall(map_call) = &*m.receiver {
            if map_call.method == "map" && map_call.args.len() == 1 {
                let range_expr = match &*map_call.receiver {
                    syn::Expr::Paren(p) => &*p.expr,
                    syn::Expr::Group(g) => &*g.expr,
                    e => e,
                };
                if let syn::Expr::Range(range) = range_expr {
                    let Some(Ty::Vec(elem)) = expected.cloned() else {
                        return Err("collect needs an expected Vec type".to_string());
                    };
                    let syn::Expr::Closure(closure) = &map_call.args[0] else {
                        return Err("collect map expects a closure".to_string());
                    };
                    let from = range.start.as_ref().ok_or("collect range needs start")?;
                    let to = range.end.as_ref().ok_or("collect range needs end")?;
                    let idx_ty = Ty::Int(IntTy::usize());
                    let start_v = lower_expr(builder, module, shared, state, from, Some(&idx_ty))?;
                    let end_v = lower_expr(builder, module, shared, state, to, Some(&idx_ty))?;
                    let vec_ty = Ty::Vec(elem.clone());
                    let vec_addr = alloc_local(builder, state, &vec_ty, shared.model)?;
                    vec_new_inline(builder, shared, state, &elem, vec_addr)?;
                    let idx_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
                    let end_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
                    store_value_state(builder, module, shared, state, &start_v, idx_addr)?;
                    store_value_state(builder, module, shared, state, &end_v, end_addr)?;
                    let header = new_block(builder, state);
                    let body = new_block(builder, state);
                    let step = new_block(builder, state);
                    let exit = new_block(builder, state);
                    builder.ins().jump(header, &[]);
                    state.terminated = true;
                    switch_block(builder, state, header);
                    let idx_v = builder.ins().load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
                    let end_cur = builder.ins().load(types::I64, MemFlagsData::trusted(), end_addr, 0);
                    let cond = builder.ins().icmp(IntCC::UnsignedLessThan, idx_v, end_cur);
                    builder.ins().brif(cond, body, &[], exit, &[]);
                    state.terminated = true;
                    switch_block(builder, state, body);
                    state.loops.push(LoopCtx { break_block: exit, continue_block: step });
                    let idx_val = Val { ty: idx_ty.clone(), kind: ValKind::Scalar(idx_v) };
                    let elem_val = apply_closure(builder, module, shared, state, closure, &[idx_val], Some(&elem))?;
                    let elem_ptr = val_ptr(builder, module, shared, state, &elem_val)?;
                    vec_push_inline(builder, module, shared, state, &elem, vec_addr, elem_ptr)?;
                    state.loops.pop();
                    if !state.terminated {
                        builder.ins().jump(step, &[]);
                        state.terminated = true;
                    }
                    switch_block(builder, state, step);
                    let cur = builder.ins().load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
                    let next = builder.ins().iadd_imm_s(cur, 1);
                    builder.ins().store(MemFlagsData::trusted(), next, idx_addr, 0);
                    builder.ins().jump(header, &[]);
                    state.terminated = true;
                    switch_block(builder, state, exit);
                    return Ok(Val { ty: vec_ty, kind: ValKind::Addr(vec_addr) });
                }
            }
        }
    }
    if method == "fold" || method == "count" {
        return lower_iter_fold(builder, module, shared, state, m, &method);
    }
    if method == "contains" && m.args.len() == 1 {
        // `(3..=6).contains(&x)` / `(a..b).contains(&x)`.
        let mut recv_expr: &syn::Expr = &m.receiver;
        loop {
            match recv_expr {
                syn::Expr::Paren(p) => recv_expr = &p.expr,
                syn::Expr::Group(g) => recv_expr = &g.expr,
                e => {
                    recv_expr = e;
                    break;
                }
            }
        }
        if let syn::Expr::Range(range) = recv_expr {
            let arg = lower_expr(builder, module, shared, state, &m.args[0], None)?;
            let (inner_ty, arg_addr) = match (&arg.ty, &arg.kind) {
                (Ty::Ref(inner) | Ty::RefMut(inner), ValKind::Addr(a)) => {
                    ((**inner).clone(), *a)
                }
                _ => {
                    return Err(
                        "range contains argument must be a reference".to_string()
                    )
                }
            };
            if !inner_ty.is_scalar() {
                return Err(format!(
                    "range contains on unsupported type {}",
                    inner_ty.key()
                ));
            }
            let it = inner_ty.int();
            let xv = builder
                .ins()
                .load(cl_type(&inner_ty)?, MemFlagsData::trusted(), arg_addr, 0);
            let mut acc = builder.ins().iconst(types::I8, 1);
            if let Some(start) = &range.start {
                let sv = lower_expr(builder, module, shared, state, start, Some(&inner_ty))?;
                let sv = coerce_val(builder, &sv, &inner_ty)?;
                let sv = load_scalar(builder, &sv)?;
                let c = if matches!(inner_ty, Ty::Float(_)) {
                    builder.ins().fcmp(
                        cranelift_codegen::ir::condcodes::FloatCC::GreaterThanOrEqual,
                        xv,
                        sv,
                    )
                } else {
                    let cc = if it.map(|i| i.signed).unwrap_or(false) {
                        IntCC::SignedGreaterThanOrEqual
                    } else {
                        IntCC::UnsignedGreaterThanOrEqual
                    };
                    builder.ins().icmp(cc, xv, sv)
                };
                acc = builder.ins().band(acc, c);
            }
            if let Some(end) = &range.end {
                let ev = lower_expr(builder, module, shared, state, end, Some(&inner_ty))?;
                let ev = coerce_val(builder, &ev, &inner_ty)?;
                let ev = load_scalar(builder, &ev)?;
                let inclusive = matches!(range.limits, syn::RangeLimits::Closed(_));
                let c = if matches!(inner_ty, Ty::Float(_)) {
                    use cranelift_codegen::ir::condcodes::FloatCC;
                    let cc = if inclusive {
                        FloatCC::LessThanOrEqual
                    } else {
                        FloatCC::LessThan
                    };
                    builder.ins().fcmp(cc, xv, ev)
                } else {
                    let cc = match (it.map(|i| i.signed).unwrap_or(false), inclusive) {
                        (true, true) => IntCC::SignedLessThanOrEqual,
                        (true, false) => IntCC::SignedLessThan,
                        (false, true) => IntCC::UnsignedLessThanOrEqual,
                        (false, false) => IntCC::UnsignedLessThan,
                    };
                    builder.ins().icmp(cc, xv, ev)
                };
                acc = builder.ins().band(acc, c);
            }
            return Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(acc) });
        }
    }
    // Propagate the expected result type into an Option
    // receiver: `req.sre_id.map(|v| v as i8).unwrap_or(-1)`
    // in an i8 struct field needs Option<i8> expected at the
    // map call. Without a context type, an unwrap_or default
    // whose type is statically known gives the same hint
    // (unsuffixed literals do not: Rust infers them from the
    // Option, not the other way round).
    let recv_expected: Option<Ty> = if matches!(
        method.as_str(),
        "unwrap_or" | "unwrap_or_else" | "unwrap" | "expect"
    ) {
        let hint = expected.cloned().or_else(|| {
            if method == "unwrap_or" && m.args.len() == 1 {
                infer_expr_ty(shared, state, &m.args[0])
            } else {
                None
            }
        });
        match hint {
            Some(h)
                if !matches!(
                    infer_expr_ty(shared, state, &m.receiver),
                    Some(Ty::Result(_, _))
                ) =>
            {
                Some(Ty::Option(Box::new(h)))
            }
            _ => None,
        }
    } else if matches!(method.as_str(), "or" | "and") {
        // `a.or(b)` / `a.and(b)` keep the receiver's Option
        // type, which the expected type determines when the
        // receiver itself needs it (e.g. `None.or(x)`).
        match expected {
            Some(t @ Ty::Option(_)) => Some(t.clone()),
            _ => None,
        }
    } else {
        None
    };
    let recv = lower_expr(
        builder,
        module,
        shared,
        state,
        &m.receiver,
        recv_expected.as_ref(),
    )?;
    let recv_ty = match &recv.ty {
        Ty::Ref(inner) | Ty::RefMut(inner) => (**inner).clone(),
        t => t.clone(),
    };
    let recv_val = Val {
        ty: recv_ty.clone(),
        kind: recv.kind.clone(),
    };
    if recv_ty.is_int() {
        return lower_int_method(builder, module, shared, state, &recv_val, m, &method);
    }
    if let Ty::Float(_) = &recv_ty {
        if method == "sqrt" {
            let v = load_scalar(builder, &recv_val)?;
            let out = builder.ins().sqrt(v);
            return Ok(Val { ty: recv_ty.clone(), kind: ValKind::Scalar(out) });
        }
        return Err(format!("unsupported float method `{method}`"));
    }
    let recv_addr = match &recv.kind {
        ValKind::Addr(a) => *a,
        _ => return Err(format!("method call on non-address value {}", recv_ty.key())),
    };
    if method == "fold" || method == "count" {
        return lower_iter_fold(builder, module, shared, state, m, &method);
    }
    if method == "expect" && m.args.len() == 1 {
        let msg = match &m.args[0] {
            syn::Expr::Lit(l) => match &l.lit {
                syn::Lit::Str(s) => s.value(),
                _ => "expect failed".to_string(),
            },
            _ => "expect failed".to_string(),
        };
        let code = alloc_fault(shared, "assert", msg);
        match &recv_ty {
            Ty::Result(ok, _) => {
                let ok = (**ok).clone();
                let is_err = opt_is_some(builder, recv_addr);
                emit_cond_fault(builder, state, is_err, code);
                if matches!(ok, Ty::Unit) {
                    return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
                }
                let tmp = alloc_local(builder, state, &ok, shared.model)?;
                tagged_payload_copy(
                    builder, shared, state, &recv_ty, recv_addr, tmp, &ok, 0,
                )?;
                return load_from_addr(builder, &ok, tmp);
            }
            Ty::Option(elem) => {
                let elem = (**elem).clone();
                let is_none = res_is_ok(builder, recv_addr);
                emit_cond_fault(builder, state, is_none, code);
                let tmp = alloc_local(builder, state, &elem, shared.model)?;
                tagged_payload_copy(
                    builder, shared, state, &recv_ty, recv_addr, tmp, &elem, 1,
                )?;
                return load_from_addr(builder, &elem, tmp);
            }
            _ => {}
        }
    }
    if method == "map_err" && m.args.len() == 1 {
        if let Ty::Result(ok, err) = &recv_ty {
            let (ok, err) = ((**ok).clone(), (**err).clone());
            let syn::Expr::Closure(closure) = &m.args[0] else {
                return Err("map_err expects a closure".to_string());
            };
            let new_err = match expected {
                Some(Ty::Result(_, e)) => (**e).clone(),
                _ => Ty::String,
            };
            let out_ty = Ty::Result(Box::new(ok.clone()), Box::new(new_err.clone()));
            let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
            let is_ok = res_is_ok(builder, recv_addr);
            let ok_block = new_block(builder, state);
            let err_block = new_block(builder, state);
            let merge_block = new_block(builder, state);
            builder.ins().brif(is_ok, ok_block, &[], err_block, &[]);
            state.terminated = true;
            switch_block(builder, state, ok_block);
            if matches!(ok, Ty::Unit) {
                tagged_make(builder, shared, state, &out_ty, 0, None, out_addr)?;
            } else {
                let tmp = alloc_local(builder, state, &ok, shared.model)?;
                tagged_payload_copy(
                    builder, shared, state, &recv_ty, recv_addr, tmp, &ok, 0,
                )?;
                tagged_make(
                    builder, shared, state, &out_ty, 0, Some((&ok, tmp)), out_addr,
                )?;
            }
            builder.ins().jump(merge_block, &[]);
            state.terminated = true;
            switch_block(builder, state, err_block);
            let err_tmp = alloc_local(builder, state, &err, shared.model)?;
            tagged_payload_copy(
                builder, shared, state, &recv_ty, recv_addr, err_tmp, &err, 1,
            )?;
            let err_val = Val { ty: err.clone(), kind: ValKind::Addr(err_tmp) };
            let mapped = apply_closure(builder, module, shared, state, closure, &[err_val], Some(&new_err))?;
            let mapped_ptr = val_ptr(builder, module, shared, state, &mapped)?;
            tagged_make(
                builder, shared, state, &out_ty, 1, Some((&new_err, mapped_ptr)), out_addr,
            )?;
            if !state.terminated {
                builder.ins().jump(merge_block, &[]);
                state.terminated = true;
            }
            switch_block(builder, state, merge_block);
            return Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) });
        }
    }
    if method == "clone" && m.args.is_empty() {
        match &recv_ty {
            Ty::Caller(_, _) | Ty::LatencyCaller(_, _) | Ty::CompHandle(_) | Ty::Vec(_) | Ty::VecDeque(_) | Ty::String | Ty::HashMap(_, _) => {
                let out_addr = alloc_local(builder, state, &recv_ty, shared.model)?;
                if !clone_inline(builder, module, shared, state, &recv_ty, recv_addr, out_addr)? {
                    request_std_shim(shared, "clone", &recv_ty);
                    let fname = format!("__cl_clone_{}", recv_ty.key());
                    let _ = call_extern(builder, module, shared, &fname, &[types::I64, types::I64], &[], &[recv_addr, out_addr])?;
                }
                return Ok(Val { ty: recv_ty.clone(), kind: ValKind::Addr(out_addr) });
            }
            _ => {}
        }
    }
    if let Ty::CompHandle(cname) = &recv_ty {
        match method.as_str() {
            "borrow" | "borrow_mut" => {
                // Inline borrow (batch 5b prep): the
                // transition CompHandle is {sim, id, rc}
                // (24/8), so the Rc<RefCell<T>> pointer is
                // at +16 and the value sits at
                // align_up(16, align(T)) + max(8, align(T))
                // inside the Rc allocation -- exactly what
                // ratchet_comp_borrow_typed_aligned computed,
                // minus the boxed guard (Guard::Raw carried
                // no RefCell borrow check to preserve).
                // When CompHandle flips to the 16-byte
                // {id, epoch} arena handle this becomes an
                // arena lookup instead.
                let align = align_of_ty(builder, shared, state, &Ty::Struct(cname.clone()))?;
                let rc_ptr = builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), recv_addr, 16);
                let one = builder.ins().iconst(types::I64, 1);
                let gt1 = builder.ins().icmp(IntCC::UnsignedGreaterThan, align, one);
                let a = builder.ins().select(gt1, align, one);
                let a_m1 = builder.ins().isub(a, one);
                let sixteen = builder.ins().iconst(types::I64, 16);
                let sum = builder.ins().iadd(sixteen, a_m1);
                let neg_a = builder.ins().ineg(a);
                let aligned16 = builder.ins().band(sum, neg_a);
                let eight = builder.ins().iconst(types::I64, 8);
                let gt8 = builder.ins().icmp(IntCC::UnsignedGreaterThan, a, eight);
                let cell = builder.ins().select(gt8, a, eight);
                let off = builder.ins().iadd(aligned16, cell);
                let data = builder.ins().iadd(rc_ptr, off);
                let inner = Ty::Struct(cname.clone());
                let ty = if method == "borrow" {
                    Ty::Ref(Box::new(inner))
                } else {
                    Ty::RefMut(Box::new(inner))
                };
                return Ok(Val { ty, kind: ValKind::Addr(data) });
            }
            _ => return Err(format!("unsupported CompHandle method `{method}`")),
        }
    }
    if let Ty::Opaque(name) = &recv_ty {
        if name == "Sim" {
            match method.as_str() {
                "set_sched_seed" => {
                    if m.args.len() != 1 {
                        return Err("Sim::set_sched_seed expects one arg".to_string());
                    }
                    let av = lower_expr(builder, module, shared, state, &m.args[0], Some(&Ty::Int(IntTy::new(false, 64))))?;
                    let sv = load_scalar(builder, &av)?;
                    let _ = call_extern(builder, module, shared, "ratchet_sim_set_sched_seed", &[types::I64, types::I64], &[], &[recv_addr, sv])?;
                    return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
                }
                "add_named" => {
                    if m.args.len() != 2 {
                        return Err("Sim::add_named expects name and component".to_string());
                    }
                    let name_addr = lower_name_string(builder, module, shared, state, &m.args[0])?;
                    let comp_val = lower_expr(builder, module, shared, state, &m.args[1], None)?;
                    let comp_name = match &comp_val.ty {
                        Ty::Struct(n) => resolve_comp_name(shared, n)
                            .ok_or_else(|| format!("add_named component {n} not uniquely specialized"))?,
                        t => return Err(format!("add_named component type {} unsupported", t.key())),
                    };
                    let comp_addr = val_ptr(builder, module, shared, state, &comp_val)?;
                    let out_ty = Ty::CompHandle(comp_name.clone());
                    let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                    shared.sim_add_named.insert(comp_name.clone());
                    let fname = format!("__cl_sim_add_named_{comp_name}");
                    let _ = call_extern(builder, module, shared, &fname, &[types::I64, types::I64, types::I64, types::I64], &[], &[recv_addr, name_addr, comp_addr, out_addr])?;
                    return Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) });
                }
                "declare_external" => {
                    if m.args.len() != 1 {
                        return Err("Sim::declare_external expects one arg".to_string());
                    }
                    let (caller_addr, caller_ty) = lower_place(builder, module, shared, state, match &m.args[0] {
                        syn::Expr::Reference(r) => &r.expr,
                        e => e,
                    })?;
                    let caller_ty = match &caller_ty {
                        Ty::Ref(i) | Ty::RefMut(i) => (**i).clone(),
                        t => t.clone(),
                    };
                    request_std_shim(shared, "sim_declare_external", &caller_ty);
                    let fname = format!("__cl_sim_declare_external_{}", caller_ty.key());
                    let _ = call_extern(builder, module, shared, &fname, &[types::I64, types::I64], &[], &[recv_addr, caller_addr])?;
                    return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
                }
                "elaborate" => {
                    let ty = Ty::Result(Box::new(Ty::Unit), Box::new(Ty::String));
                    let out_addr = alloc_local(builder, state, &ty, shared.model)?;
                    request_std_shim(shared, "sim_elaborate", &ty);
                    let fname = format!("__cl_sim_elaborate_{}", ty.key());
                    let _ = call_extern(builder, module, shared, &fname, &[types::I64, types::I64], &[], &[recv_addr, out_addr])?;
                    return Ok(Val { ty, kind: ValKind::Addr(out_addr) });
                }
                "trace_finish" => {
                    let ty = Ty::Result(Box::new(Ty::Unit), Box::new(Ty::Opaque("::std::io::Error".to_string())));
                    let out_addr = alloc_local(builder, state, &ty, shared.model)?;
                    request_std_shim(shared, "sim_trace_finish", &ty);
                    let fname = format!("__cl_sim_trace_finish_{}", ty.key());
                    let _ = call_extern(builder, module, shared, &fname, &[types::I64, types::I64], &[], &[recv_addr, out_addr])?;
                    return Ok(Val { ty, kind: ValKind::Addr(out_addr) });
                }
                "tick_reset" => {
                    let _ = call_extern(builder, module, shared, "ratchet_sim_tick_reset", &[types::I64], &[], &[recv_addr])?;
                    return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
                }
                "tick_with" => {
                    if m.args.len() != 1 {
                        return Err("Sim::tick_with expects one closure".to_string());
                    }
                    let syn::Expr::Closure(closure) = &m.args[0] else {
                        return Err("Sim::tick_with expects a closure".to_string());
                    };
                    let (fid, ctx_addr) = compile_closure_with_captures(
                        builder,
                        module,
                        shared,
                        state,
                        closure,
                        &[],
                        &Ty::Unit,
                    )?;
                    let local = module.declare_func_in_func(fid, builder.func);
                    let faddr = builder.ins().func_addr(types::I64, local);
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        "ratchet_sim_tick_with_ctx",
                        &[types::I64, types::I64, types::I64],
                        &[types::I32],
                        &[recv_addr, ctx_addr, faddr],
                    )?;
                    return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
                }
                _ => {}
            }
        }
    }
    if let Ty::Struct(cname) = &recv_ty {
        if let Some(pm) = shared.model.plain_methods.get(&(cname.clone(), method.clone())).cloned() {
            if m.args.len() != pm.args.len() {
                return Err(format!("method {cname}::{method} arity mismatch"));
            }
            let mut ptrs = vec![recv_addr];
            for (i, (_, aty)) in pm.args.iter().enumerate() {
                let av = lower_expr(builder, module, shared, state, &m.args[i], Some(aty))?;
                let av = coerce_val_state(builder, module, shared, state, &av, aty)?;
                let ap = arg_ptr(builder, module, shared, state, &av)?;
                ptrs.push(ap);
            }
            let is_unit = matches!(pm.ret, Ty::Unit);
            let out_addr = if is_unit {
                None
            } else {
                Some(alloc_local(builder, state, &pm.ret, shared.model)?)
            };
            if let Some(o) = out_addr {
                ptrs.push(o);
            }
            let fname = format!("__cl_method_{cname}_{method}");
            let mut params = vec![types::I64; ptrs.len()];
            ptrs.push(state.desc);
            params.push(types::I64);
            let _ = call_extern(builder, module, shared, &fname, &params, &[], &ptrs)?;
            if is_unit {
                return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
            }
            let out = out_addr.unwrap();
            if pm.ret.is_scalar() {
                let v = builder
                    .ins()
                    .load(cl_type(&pm.ret)?, MemFlagsData::trusted(), out, 0);
                return Ok(Val { ty: pm.ret, kind: ValKind::Scalar(v) });
            }
            if matches!(pm.ret, Ty::Ref(_) | Ty::RefMut(_)) && !is_fat_ref(&pm.ret) {
                let ptr = builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), out, 0);
                return Ok(Val { ty: pm.ret, kind: ValKind::Addr(ptr) });
            }
            return Ok(Val { ty: pm.ret, kind: ValKind::Addr(out) });
        }
        // Direct action call on a borrowed component, e.g.
        // `self.core.iew.prf.borrow().read_reg(0, phys)` where
        // read_reg is a #[callee] action. Receiver type may be
        // the unspecialized name; resolve to the unique
        // specialized component with that action/arity.
        let mut cands: Vec<(String, crate::model::ActionDef)> = Vec::new();
        for comp in shared.model.components.values() {
            if comp.is_generic {
                continue;
            }
            if comp.name != *cname && !comp.name.starts_with(&format!("{cname}__")) {
                continue;
            }
            for a in &comp.actions {
                if a.name == method && a.args.len() == m.args.len() {
                    cands.push((comp.name.clone(), a.clone()));
                }
            }
        }
        if cands.len() == 1 {
            let (comp_name, action) = cands.pop().unwrap();
            let mut ptrs = vec![recv_addr];
            for (i, (_, aty)) in action.args.iter().enumerate() {
                let av = lower_expr(builder, module, shared, state, &m.args[i], Some(aty))?;
                let av = coerce_val_state(builder, module, shared, state, &av, aty)?;
                ptrs.push(arg_ptr(builder, module, shared, state, &av)?);
            }
            let out_addr = alloc_local(builder, state, &action.ret, shared.model)?;
            ptrs.push(out_addr);
            ptrs.push(state.desc);
            let fname = format!("__cl_{comp_name}_{method}");
            let params = vec![types::I64; ptrs.len()];
            let res = call_extern(builder, module, shared, &fname, &params, &[types::I32], &ptrs)?;
            emit_dynamic_fault(builder, state, res[0]);
            if action.ret.is_unit() {
                return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
            }
            return load_from_addr(builder, &action.ret, out_addr);
        }
    }
    match &recv_ty {
        Ty::Pending(elem) => {
            // Inline against canonical slot layout (batch 5a):
            // payload at 0, valid byte at size(elem) (1 valid,
            // 0 stale-invalid, 2 no-payload-invalid), consumed
            // byte after it. Fault codes unchanged.
            match method.as_str() {
                "set" => {
                    if m.args.len() != 1 {
                        return Err("Pending::set expects one arg".to_string());
                    }
                    let v = lower_expr(builder, module, shared, state, &m.args[0], Some(elem))?;
                    let arg_ptr = val_ptr(builder, module, shared, state, &v)?;
                    let valid = slot_is_valid(builder, shared, state, elem, recv_addr)?;
                    let ca = slot_flag_addr(builder, shared, state, elem, recv_addr, 1)?;
                    let consumed_b = load_flag_byte(builder, ca);
                    let not_consumed =
                        builder.ins().icmp_imm_s(IntCC::Equal, consumed_b, 0);
                    let bad = builder.ins().band(valid, not_consumed);
                    emit_cond_fault(builder, state, bad, FAULT_SET_VALID);
                    let size = size_of_ty(builder, shared, state, elem)?;
                    emit_copy(builder, state, recv_addr, arg_ptr, size)?;
                    let va = slot_flag_addr(builder, shared, state, elem, recv_addr, 0)?;
                    store_flag_byte(builder, va, 1);
                    store_flag_byte(builder, ca, 0);
                    Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
                }
                "valid" => {
                    let b = slot_is_valid(builder, shared, state, elem, recv_addr)?;
                    Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                }
                "consume" => {
                    let valid = slot_is_valid(builder, shared, state, elem, recv_addr)?;
                    let invalid = builder.ins().icmp_imm_s(IntCC::Equal, valid, 0);
                    emit_cond_fault(builder, state, invalid, FAULT_CONSUME_INVALID);
                    let ca = slot_flag_addr(builder, shared, state, elem, recv_addr, 1)?;
                    let consumed_b = load_flag_byte(builder, ca);
                    let consumed =
                        builder.ins().icmp_imm_s(IntCC::NotEqual, consumed_b, 0);
                    emit_cond_fault(builder, state, consumed, FAULT_CONSUME_TWICE);
                    store_flag_byte(builder, ca, 1);
                    let tmp = alloc_local(builder, state, elem, shared.model)?;
                    let size = size_of_ty(builder, shared, state, elem)?;
                    emit_copy(builder, state, tmp, recv_addr, size)?;
                    Ok(load_from_addr(builder, elem, tmp)?)
                }
                "peek" => {
                    let valid = slot_is_valid(builder, shared, state, elem, recv_addr)?;
                    let invalid = builder.ins().icmp_imm_s(IntCC::Equal, valid, 0);
                    emit_cond_fault(builder, state, invalid, FAULT_PEEK_INVALID);
                    let tmp = alloc_local(builder, state, elem, shared.model)?;
                    let size = size_of_ty(builder, shared, state, elem)?;
                    emit_copy(builder, state, tmp, recv_addr, size)?;
                    Ok(load_from_addr(builder, elem, tmp)?)
                }
                "consumed" => {
                    let ca = slot_flag_addr(builder, shared, state, elem, recv_addr, 1)?;
                    let consumed_b = load_flag_byte(builder, ca);
                    let b = builder.ins().icmp_imm_s(IntCC::NotEqual, consumed_b, 0);
                    Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                }
                "try_consume" => {
                    let opt_ty = Ty::Option(Box::new((**elem).clone()));
                    let opt_addr = alloc_local(builder, state, &opt_ty, shared.model)?;
                    let valid = slot_is_valid(builder, shared, state, elem, recv_addr)?;
                    let some_b = new_block(builder, state);
                    let none_b = new_block(builder, state);
                    let merge_b = new_block(builder, state);
                    builder.ins().brif(valid, some_b, &[], none_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, some_b);
                    let ca = slot_flag_addr(builder, shared, state, elem, recv_addr, 1)?;
                    let consumed_b = load_flag_byte(builder, ca);
                    let consumed =
                        builder.ins().icmp_imm_s(IntCC::NotEqual, consumed_b, 0);
                    emit_cond_fault(builder, state, consumed, FAULT_TRY_CONSUME_TWICE);
                    store_flag_byte(builder, ca, 1);
                    tagged_make(
                        builder, shared, state, &opt_ty, 1, Some((elem, recv_addr)), opt_addr,
                    )?;
                    builder.ins().jump(merge_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, none_b);
                    tagged_make(builder, shared, state, &opt_ty, 0, None, opt_addr)?;
                    builder.ins().jump(merge_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, merge_b);
                    Ok(Val { ty: opt_ty, kind: ValKind::Addr(opt_addr) })
                }
                _ => Err(format!("unsupported Pending method `{method}`")),
            }
        }
        Ty::Next(elem) => {
            match method.as_str() {
                "set" => {
                    if m.args.len() != 1 {
                        return Err("Next::set expects one arg".to_string());
                    }
                    let v = lower_expr(builder, module, shared, state, &m.args[0], Some(elem))?;
                    let arg_ptr = val_ptr(builder, module, shared, state, &v)?;
                    let size = size_of_ty(builder, shared, state, elem)?;
                    emit_copy(builder, state, recv_addr, arg_ptr, size)?;
                    let va = slot_flag_addr(builder, shared, state, elem, recv_addr, 0)?;
                    store_flag_byte(builder, va, 1);
                    Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
                }
                "valid" => {
                    let b = slot_is_valid(builder, shared, state, elem, recv_addr)?;
                    Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                }
                "peek" => {
                    let valid = slot_is_valid(builder, shared, state, elem, recv_addr)?;
                    let invalid = builder.ins().icmp_imm_s(IntCC::Equal, valid, 0);
                    emit_cond_fault(builder, state, invalid, FAULT_NEXT_PEEK_INVALID);
                    let tmp = alloc_local(builder, state, elem, shared.model)?;
                    let size = size_of_ty(builder, shared, state, elem)?;
                    emit_copy(builder, state, tmp, recv_addr, size)?;
                    Ok(load_from_addr(builder, elem, tmp)?)
                }
                "take" => {
                    let valid = slot_is_valid(builder, shared, state, elem, recv_addr)?;
                    let invalid = builder.ins().icmp_imm_s(IntCC::Equal, valid, 0);
                    emit_cond_fault(builder, state, invalid, FAULT_NEXT_TAKE_INVALID);
                    let va = slot_flag_addr(builder, shared, state, elem, recv_addr, 0)?;
                    store_flag_byte(builder, va, 0);
                    let tmp = alloc_local(builder, state, elem, shared.model)?;
                    let size = size_of_ty(builder, shared, state, elem)?;
                    emit_copy(builder, state, tmp, recv_addr, size)?;
                    Ok(load_from_addr(builder, elem, tmp)?)
                }
                _ => Err(format!("unsupported Next method `{method}`")),
            }
        }
        Ty::Poison(elem) => {
            match method.as_str() {
                "set" => {
                    if m.args.len() != 1 {
                        return Err("Poison::set expects one arg".to_string());
                    }
                    let v = lower_expr(builder, module, shared, state, &m.args[0], Some(elem))?;
                    let arg_ptr = val_ptr(builder, module, shared, state, &v)?;
                    let size = size_of_ty(builder, shared, state, elem)?;
                    emit_copy(builder, state, recv_addr, arg_ptr, size)?;
                    let ia = slot_flag_addr(builder, shared, state, elem, recv_addr, 0)?;
                    store_flag_byte(builder, ia, 1);
                    Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
                }
                "get" => {
                    let ia = slot_flag_addr(builder, shared, state, elem, recv_addr, 0)?;
                    let init_b = load_flag_byte(builder, ia);
                    let uninit = builder.ins().icmp_imm_s(IntCC::Equal, init_b, 0);
                    emit_cond_fault(builder, state, uninit, FAULT_POISON_UNINIT);
                    let tmp = alloc_local(builder, state, elem, shared.model)?;
                    let size = size_of_ty(builder, shared, state, elem)?;
                    emit_copy(builder, state, tmp, recv_addr, size)?;
                    Ok(load_from_addr(builder, elem, tmp)?)
                }
                "is_init" => {
                    let ia = slot_flag_addr(builder, shared, state, elem, recv_addr, 0)?;
                    let init_b = load_flag_byte(builder, ia);
                    let b = builder.ins().icmp_imm_s(IntCC::NotEqual, init_b, 0);
                    Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                }
                _ => Err(format!("unsupported Poison method `{method}`")),
            }
        }
        Ty::LatencyCaller(arg_ty, ret_ty) => {
            let key = recv_ty.key();
            match method.as_str() {
                "rdy" => {
                    let fname = format!("__cl_latcaller_{key}_rdy");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64],
                        &[types::I32],
                        &[recv_addr],
                    )?;
                    let zero = builder.ins().iconst(types::I32, 0);
                    let b = builder.ins().icmp(IntCC::NotEqual, res[0], zero);
                    Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                }
                "call" => {
                    if m.args.len() != 1 {
                        return Err("LatencyCaller::call expects one arg".to_string());
                    }
                    let v = lower_expr(builder, module, shared, state, &m.args[0], Some(arg_ty))?;
                    let v = coerce_val_state(builder, module, shared, state, &v, arg_ty)?;
                    let ap = val_ptr(builder, module, shared, state, &v)?;
                    let fname = format!("__cl_latcaller_{key}_call");
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[],
                        &[recv_addr, ap],
                    )?;
                    Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
                }
                "resp_valid" => {
                    let fname = format!("__cl_latcaller_{key}_resp_valid");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64],
                        &[types::I32],
                        &[recv_addr],
                    )?;
                    let zero = builder.ins().iconst(types::I32, 0);
                    let b = builder.ins().icmp(IntCC::NotEqual, res[0], zero);
                    Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                }
                "resp" => {
                    let out_addr = alloc_local(builder, state, ret_ty, shared.model)?;
                    let fname = format!("__cl_latcaller_{key}_resp");
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[],
                        &[recv_addr, out_addr],
                    )?;
                    if ret_ty.is_scalar() {
                        let v = builder
                            .ins()
                            .load(cl_type(ret_ty)?, MemFlagsData::trusted(), out_addr, 0);
                        Ok(Val { ty: (**ret_ty).clone(), kind: ValKind::Scalar(v) })
                    } else {
                        Ok(Val { ty: (**ret_ty).clone(), kind: ValKind::Addr(out_addr) })
                    }
                }
                _ => Err(format!("unsupported LatencyCaller method `{method}`")),
            }
        }
        Ty::Caller(arg_ty, ret_ty) => {
            let key = recv_ty.key();
            match method.as_str() {
                "try_call" => {
                    if m.args.len() != 1 {
                        return Err("Caller::try_call expects one arg".to_string());
                    }
                    let arg = lower_expr(builder, module, shared, state, &m.args[0], Some(arg_ty))?;
                    let arg = coerce_val_state(builder, module, shared, state, &arg, arg_ty)?;
                    let arg_ptr = val_ptr(builder, module, shared, state, &arg)?;
                    let ret_tmp = if ret_ty.is_unit() {
                        builder.ins().iconst(types::I64, 0)
                    } else {
                        alloc_local(builder, state, ret_ty, shared.model)?
                    };
                    let fname = format!("__cl_caller_{key}_try_call");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64, types::I64],
                        &[types::I32],
                        &[recv_addr, arg_ptr, ret_tmp],
                    )?;
                    let opt_ty = Ty::Option(ret_ty.clone());
                    let opt_addr = alloc_local(builder, state, &opt_ty, shared.model)?;
                    let called = res[0];
                    let is_unbound = builder.ins().icmp_imm_s(IntCC::SignedLessThan, called, 0);
                    emit_cond_fault(builder, state, is_unbound, FAULT_CALLER_RDY_UNBOUND);
                    let is_some = builder.ins().icmp_imm_s(IntCC::NotEqual, called, 0);
                    let some_b = new_block(builder, state);
                    let none_b = new_block(builder, state);
                    let merge_b = new_block(builder, state);
                    builder.ins().brif(is_some, some_b, &[], none_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, some_b);
                    tagged_make(
                        builder, shared, state, &opt_ty, 1, Some((ret_ty, ret_tmp)), opt_addr,
                    )?;
                    builder.ins().jump(merge_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, none_b);
                    tagged_make(builder, shared, state, &opt_ty, 0, None, opt_addr)?;
                    builder.ins().jump(merge_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, merge_b);
                    Ok(Val { ty: opt_ty, kind: ValKind::Addr(opt_addr) })
                }
                "call" => {
                    if m.args.len() != 1 {
                        return Err("Caller::call expects one arg".to_string());
                    }
                    let arg = lower_expr(builder, module, shared, state, &m.args[0], Some(arg_ty))?;
                    let arg = coerce_val_state(builder, module, shared, state, &arg, arg_ty)?;
                    let arg_ptr = val_ptr(builder, module, shared, state, &arg)?;
                    let ret_tmp = if ret_ty.is_unit() {
                        builder.ins().iconst(types::I64, 0)
                    } else {
                        alloc_local(builder, state, ret_ty, shared.model)?
                    };
                    let fname = format!("__cl_caller_{key}_call");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64, types::I64],
                        &[types::I32],
                        &[recv_addr, arg_ptr, ret_tmp],
                    )?;
                    emit_dynamic_fault(builder, state, res[0]);
                    if ret_ty.is_unit() {
                        Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
                    } else {
                        load_from_addr(builder, ret_ty, ret_tmp)
                    }
                }
                "rdy" => {
                    let fname = format!("__cl_caller_{key}_rdy");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64],
                        &[types::I32],
                        &[recv_addr],
                    )?;
                    let is_unbound = builder.ins().icmp_imm_s(IntCC::SignedLessThan, res[0], 0);
                    emit_cond_fault(builder, state, is_unbound, FAULT_CALLER_RDY_UNBOUND);
                    let zero = builder.ins().iconst(types::I32, 0);
                    let b = builder.ins().icmp(IntCC::NotEqual, res[0], zero);
                    Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                }
                _ => Err(format!("unsupported Caller method `{method}`")),
            }
        }
        Ty::Slice(_) => match method.as_str() {
            "len" => {
                let v = builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), recv_addr, 8);
                Ok(Val { ty: Ty::Int(IntTy::usize()), kind: ValKind::Scalar(v) })
            }
            "is_empty" => {
                let v = builder
                    .ins()
                    .load(types::I64, MemFlagsData::trusted(), recv_addr, 8);
                let zero = builder.ins().iconst(types::I64, 0);
                let b = builder.ins().icmp(IntCC::Equal, v, zero);
                Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
            }
            _ => Err(format!("unsupported slice method `{method}`")),
        },
        Ty::Array(_, len) => match method.as_str() {
            "len" => {
                let v = match len {
                    ArrayLen::Const(n) => builder.ins().iconst(types::I64, *n as i64),
                    ArrayLen::Param(_) => {
                        let key = format!("ty.{}.len", recv_ty.key());
                        load_layout(builder, shared, state, &key)?
                    }
                };
                Ok(Val { ty: Ty::Int(IntTy::usize()), kind: ValKind::Scalar(v) })
            }
            "is_empty" => {
                let v = match len {
                    ArrayLen::Const(n) => builder.ins().iconst(types::I64, *n as i64),
                    ArrayLen::Param(_) => {
                        let key = format!("ty.{}.len", recv_ty.key());
                        load_layout(builder, shared, state, &key)?
                    }
                };
                let zero = builder.ins().iconst(types::I64, 0);
                let b = builder.ins().icmp(IntCC::Equal, v, zero);
                Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
            }
            _ => Err(format!("unsupported array method `{method}`")),
        },
        Ty::Bits(width) => {
            let n = match width {
                ArrayLen::Const(n) => *n,
                ArrayLen::Param(_) => {
                    return Err("Bits width must be concrete in specialized component".to_string())
                }
            };
            shared.bits_widths.insert(n);
            let pfx = bits_prefix(n);
            match method.as_str() {
                "to_u64" => {
                    let fname = format!("{pfx}_to_u64");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64],
                        &[types::I64],
                        &[recv_addr],
                    )?;
                    Ok(Val { ty: Ty::Int(IntTy::new(false, 64)), kind: ValKind::Scalar(res[0]) })
                }
                "is_zero" => {
                    let fname = format!("{pfx}_is_zero");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64],
                        &[types::I32],
                        &[recv_addr],
                    )?;
                    let zero = builder.ins().iconst(types::I32, 0);
                    let b = builder.ins().icmp(IntCC::NotEqual, res[0], zero);
                    Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                }
                "width" => {
                    let v = builder.ins().iconst(types::I64, n as i64);
                    Ok(Val { ty: Ty::Int(IntTy::usize()), kind: ValKind::Scalar(v) })
                }
                "to_bool" => {
                    let fname = format!("{pfx}_to_bool");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64],
                        &[types::I32],
                        &[recv_addr],
                    )?;
                    let zero = builder.ins().iconst(types::I32, 0);
                    let b = builder.ins().icmp(IntCC::NotEqual, res[0], zero);
                    Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                }
                "get" => {
                    if m.args.len() != 1 {
                        return Err("Bits::get expects one arg".to_string());
                    }
                    let idx_v = lower_expr(
                        builder,
                        module,
                        shared,
                        state,
                        &m.args[0],
                        Some(&Ty::Int(IntTy::usize())),
                    )?;
                    let idx = load_scalar(builder, &idx_v)?;
                    let fname = format!("{pfx}_get");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[types::I32],
                        &[recv_addr, idx],
                    )?;
                    let bad = builder.ins().icmp_imm_s(IntCC::SignedLessThan, res[0], 0);
                    emit_cond_fault(builder, state, bad, 7001);
                    let zero = builder.ins().iconst(types::I32, 0);
                    let b = builder.ins().icmp(IntCC::NotEqual, res[0], zero);
                    Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                }
                "set" => {
                    if m.args.len() != 2 {
                        return Err("Bits::set expects two args".to_string());
                    }
                    let idx_v = lower_expr(
                        builder,
                        module,
                        shared,
                        state,
                        &m.args[0],
                        Some(&Ty::Int(IntTy::usize())),
                    )?;
                    let idx = load_scalar(builder, &idx_v)?;
                    let val_v = lower_expr(builder, module, shared, state, &m.args[1], Some(&Ty::Bool))?;
                    let val = load_scalar(builder, &val_v)?;
                    let val_i32 = builder.ins().uextend(types::I32, val);
                    let fname = format!("{pfx}_set");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64, types::I32],
                        &[types::I32],
                        &[recv_addr, idx, val_i32],
                    )?;
                    emit_dynamic_fault(builder, state, res[0]);
                    Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
                }
                "slice" => {
                    if m.args.len() != 1 {
                        return Err("Bits::slice expects one arg".to_string());
                    }
                    let target = method_turbofish_const(m, shared, state)?
                        .ok_or("Bits::slice requires a target width turbofish")?;
                    shared.bits_slices.insert((n, target));
                    shared.bits_widths.insert(target);
                    let lo_v = lower_expr(
                        builder,
                        module,
                        shared,
                        state,
                        &m.args[0],
                        Some(&Ty::Int(IntTy::usize())),
                    )?;
                    let lo = load_scalar(builder, &lo_v)?;
                    let out_ty = Ty::Bits(ArrayLen::Const(target));
                    let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                    let fname = format!("{pfx}_slice_{target}");
                    let res = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64, types::I64],
                        &[types::I32],
                        &[recv_addr, lo, out_addr],
                    )?;
                    emit_dynamic_fault(builder, state, res[0]);
                    Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) })
                }
                "zext" | "sext" | "sign_extend" => {
                    let target = method_turbofish_const(m, shared, state)?
                        .ok_or("Bits extension requires a target width turbofish")?;
                    let is_sext = method != "zext";
                    shared.bits_exts.insert((n, target, is_sext));
                    shared.bits_widths.insert(target);
                    let out_ty = Ty::Bits(ArrayLen::Const(target));
                    let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                    let op = if is_sext { "sext" } else { "zext" };
                    let fname = format!("{pfx}_{op}_{target}");
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[],
                        &[recv_addr, out_addr],
                    )?;
                    Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) })
                }
                "wrapping_add" | "wrapping_sub" | "wrapping_mul" => {
                    if m.args.len() != 1 {
                        return Err(format!("Bits::{method} expects one arg"));
                    }
                    let bits_ty = Ty::Bits(ArrayLen::Const(n));
                    let rhs = lower_expr(builder, module, shared, state, &m.args[0], Some(&bits_ty))?;
                    let rhs_ptr = val_ptr(builder, module, shared, state, &rhs)?;
                    let out_addr = alloc_local(builder, state, &bits_ty, shared.model)?;
                    let op = match method.as_str() {
                        "wrapping_add" => "add",
                        "wrapping_sub" => "sub",
                        _ => "mul",
                    };
                    let fname = format!("{pfx}_{op}");
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64, types::I64],
                        &[],
                        &[recv_addr, rhs_ptr, out_addr],
                    )?;
                    Ok(Val { ty: bits_ty, kind: ValKind::Addr(out_addr) })
                }
                "concat" => {
                    if m.args.len() != 1 {
                        return Err("Bits::concat expects one arg".to_string());
                    }
                    let rhs = lower_expr(builder, module, shared, state, &m.args[0], None)?;
                    let mw = match &rhs.ty {
                        Ty::Bits(ArrayLen::Const(m)) => *m,
                        _ => return Err("Bits::concat argument must be Bits<M>".to_string()),
                    };
                    let rw = match expected {
                        Some(Ty::Bits(ArrayLen::Const(r))) => *r,
                        _ => return Err("Bits::concat requires expected result width".to_string()),
                    };
                    shared.bits_concat.insert((n, mw, rw));
                    shared.bits_widths.insert(rw);
                    let rhs_ptr = val_ptr(builder, module, shared, state, &rhs)?;
                    let out_ty = Ty::Bits(ArrayLen::Const(rw));
                    let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                    let fname = format!("{pfx}_concat_{mw}_{rw}");
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64, types::I64],
                        &[],
                        &[recv_addr, rhs_ptr, out_addr],
                    )?;
                    Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) })
                }
                "wrapping_neg" => {
                    let bits_ty = Ty::Bits(ArrayLen::Const(n));
                    let out_addr = alloc_local(builder, state, &bits_ty, shared.model)?;
                    let fname = format!("{pfx}_neg");
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64, types::I64],
                        &[],
                        &[recv_addr, out_addr],
                    )?;
                    Ok(Val { ty: bits_ty, kind: ValKind::Addr(out_addr) })
                }
                _ => Err(format!("unsupported Bits method `{method}`")),
            }
        }
        Ty::PendingBatch(elem, len) => match method.as_str() {
            // Inline against canonical batch layout (batch
            // 5a): entries at 0, len/written u64s after them.
            "as_slice" => {
                // Real slice: fat pointer (entry data, batch
                // len), not the full-capacity array.
                let len_v =
                    batch_len_value(builder, shared, state, &recv_ty, elem, len, recv_addr)?;
                let slice_ty = Ty::Ref(Box::new(Ty::Slice(elem.clone())));
                let fat = alloc_local(builder, state, &slice_ty, shared.model)?;
                builder.ins().store(MemFlagsData::trusted(), recv_addr, fat, 0);
                builder.ins().store(MemFlagsData::trusted(), len_v, fat, 8);
                Ok(Val { ty: slice_ty, kind: ValKind::Addr(fat) })
            }
            "push" => {
                if m.args.len() != 1 {
                    return Err("PendingBatch::push expects one arg".to_string());
                }
                let v = lower_expr(builder, module, shared, state, &m.args[0], Some(elem))?;
                let arg_ptr = val_ptr(builder, module, shared, state, &v)?;
                batch_push_inline(
                    builder, shared, state, &recv_ty, elem, len, recv_addr, arg_ptr,
                )?;
                Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
            }
            "len" => {
                let len_v =
                    batch_len_value(builder, shared, state, &recv_ty, elem, len, recv_addr)?;
                Ok(Val { ty: Ty::Int(IntTy::usize()), kind: ValKind::Scalar(len_v) })
            }
            "is_empty" => {
                let len_v =
                    batch_len_value(builder, shared, state, &recv_ty, elem, len, recv_addr)?;
                let zero = builder.ins().iconst(types::I64, 0);
                let b = builder.ins().icmp(IntCC::Equal, len_v, zero);
                Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
            }
            "is_full" => {
                let len_v =
                    batch_len_value(builder, shared, state, &recv_ty, elem, len, recv_addr)?;
                let cap = batch_cap_value(builder, shared, state, &recv_ty, len)?;
                let b = builder
                    .ins()
                    .icmp(IntCC::UnsignedGreaterThanOrEqual, len_v, cap);
                Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
            }
            "capacity" => {
                let cap = batch_cap_value(builder, shared, state, &recv_ty, len)?;
                Ok(Val { ty: Ty::Int(IntTy::usize()), kind: ValKind::Scalar(cap) })
            }
            "clear" => {
                batch_clear_inline(builder, shared, state, &recv_ty, elem, len, recv_addr)?;
                Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
            }
            _ => Err(format!("unsupported PendingBatch method `{method}`")),
        },
        Ty::Vec(elem) => match method.as_str() {
            "push" => {
                if m.args.len() != 1 {
                    return Err("Vec::push expects one arg".to_string());
                }
                let av = lower_expr(builder, module, shared, state, &m.args[0], Some(elem))?;
                let ap = val_ptr(builder, module, shared, state, &av)?;
                vec_push_inline(builder, module, shared, state, elem, recv_addr, ap)?;
                Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
            }
            "len" => {
                let len = vec_len_value(builder, recv_addr);
                Ok(Val { ty: Ty::Int(IntTy::usize()), kind: ValKind::Scalar(len) })
            }
            "is_empty" => {
                let len = vec_len_value(builder, recv_addr);
                let zero = builder.ins().iconst(types::I64, 0);
                let b = builder.ins().icmp(IntCC::Equal, len, zero);
                Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
            }
            "remove" => {
                if m.args.len() != 1 {
                    return Err("Vec::remove expects one arg".to_string());
                }
                let idx_ty = Ty::Int(IntTy::usize());
                let av = lower_expr(builder, module, shared, state, &m.args[0], Some(&idx_ty))?;
                let idx = index_i64(builder, &av)?;
                let out_addr = alloc_local(builder, state, elem, shared.model)?;
                vec_remove_inline(builder, shared, state, elem, recv_addr, idx, out_addr)?;
                load_from_addr(builder, elem, out_addr)
            }
            "clear" => {
                if ty_is_plain_data(elem, shared.model, 0) {
                    // Element drop glue is not run (plain
                    // data); entries retained stale.
                    let zero = builder.ins().iconst(types::I64, 0);
                    store_word(builder, zero, recv_addr, 16);
                } else {
                    request_std_shim(shared, "vec_len_data", &recv_ty);
                    let key = recv_ty.key();
                    let fname = format!("__cl_vec_{key}_clear");
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64],
                        &[],
                        &[recv_addr],
                    )?;
                }
                Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
            }
            _ => Err(format!("unsupported Vec method `{method}`")),
        },
        Ty::VecDeque(elem) => match method.as_str() {
            "clear" => {
                if ty_is_plain_data(elem, &shared.model, 0) {
                    let zero = builder.ins().iconst(types::I64, 0);
                    store_word(builder, zero, recv_addr, 16);
                    store_word(builder, zero, recv_addr, 24);
                } else {
                    let key = recv_ty.key();
                    request_std_shim(shared, "vecdeque_clear", &recv_ty);
                    let fname = format!("__cl_vecdeque_clear_{key}");
                    let _ = call_extern(builder, module, shared, &fname, &[types::I64], &[], &[recv_addr])?;
                }
                Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
            }
            "len" => {
                let len = load_word(builder, recv_addr, 16);
                Ok(Val { ty: Ty::Int(IntTy::usize()), kind: ValKind::Scalar(len) })
            }
            "is_empty" => {
                let len = load_word(builder, recv_addr, 16);
                let zero = builder.ins().iconst(types::I64, 0);
                let b = builder.ins().icmp(IntCC::Equal, len, zero);
                Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
            }
            "push_back" | "push_front" => {
                if m.args.len() != 1 {
                    return Err(format!("VecDeque::{method} expects one arg"));
                }
                let av = lower_expr(builder, module, shared, state, &m.args[0], Some(elem))?;
                let ap = val_ptr(builder, module, shared, state, &av)?;
                vd_push_inline(builder, module, shared, state, elem, recv_addr, ap, method == "push_front")?;
                Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
            }
            "pop_front" => {
                let out_ty = Ty::Option(elem.clone());
                let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                vd_pop_front_inline(builder, shared, state, elem, recv_addr, out_addr)?;
                Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) })
            }
            "front" => {
                let out_ty = Ty::Option(Box::new(Ty::Ref(elem.clone())));
                let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                vd_front_inline(builder, shared, state, elem, recv_addr, out_addr)?;
                Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) })
            }
            _ => Err(format!("unsupported VecDeque method `{method}`")),
        },
        Ty::HashMap(key_ty, val_ty) => match method.as_str() {
            "get" | "get_mut" | "contains_key" | "remove" => {
                if m.args.len() != 1 {
                    return Err(format!("HashMap::{method} expects one arg"));
                }
                let arg = lower_expr(builder, module, shared, state, &m.args[0], None)?;
                // `get(&k)`: the reference value's address is
                // the key address. A bare key value is
                // materialized instead (arg_ptr, so a
                // reference-typed key is stored as a pointer,
                // not read through).
                let key_ptr = match (&arg.ty, &arg.kind) {
                    (Ty::Ref(_) | Ty::RefMut(_), ValKind::Addr(a))
                        if matches!(&m.args[0], syn::Expr::Reference(_)) =>
                    {
                        *a
                    }
                    _ => arg_ptr(builder, module, shared, state, &arg)?,
                };
                if let Some(hash) = scalar_key_hash(builder, key_ty, key_ptr) {
                    // Inline probe (batch 8b); cap 0 = absent.
                    let stored = builder.ins().bor_imm_s(hash, 2);
                    let cap = load_word(builder, recv_addr, 0);
                    let zero = builder.ins().iconst(types::I64, 0);
                    let cap_zero = builder.ins().icmp(IntCC::Equal, cap, zero);
                    let idx_ty = Ty::Int(IntTy::usize());
                    let found_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
                    let slot_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
                    store_word(builder, zero, found_addr, 0);
                    store_word(builder, zero, slot_addr, 0);
                    let probe_b = new_block(builder, state);
                    let have_b = new_block(builder, state);
                    builder.ins().brif(cap_zero, have_b, &[], probe_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, probe_b);
                    let (found, slot) = hm_probe_inline(
                        builder, shared, state, key_ty, val_ty, recv_addr, key_ptr, stored,
                    )?;
                    store_word(builder, found, found_addr, 0);
                    store_word(builder, slot, slot_addr, 0);
                    builder.ins().jump(have_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, have_b);
                    let found = load_word(builder, found_addr, 0);
                    let slot = load_word(builder, slot_addr, 0);
                    let lay = hm_layout(builder, shared, state, key_ty, val_ty)?;
                    match method.as_str() {
                        "contains_key" => {
                            let b = builder.ins().icmp(IntCC::NotEqual, found, zero);
                            Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                        }
                        "get" | "get_mut" => {
                            let out_ty = Ty::Option(Box::new(if method == "get" {
                                Ty::Ref(val_ty.clone())
                            } else {
                                Ty::RefMut(val_ty.clone())
                            }));
                            let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                            let val_at = builder.ins().iadd(slot, lay.voff);
                            store_word(builder, val_at, out_addr, 8);
                            let tag = builder.ins().ireduce(types::I32, found);
                            builder.ins().store(MemFlagsData::trusted(), tag, out_addr, 0);
                            Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) })
                        }
                        _ => {
                            // remove -> Option<V>; tombstone the
                            // slot when present. Key drop glue
                            // not run (scalar key).
                            let out_ty = Ty::Option(val_ty.clone());
                            let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                            let val_at = builder.ins().iadd(slot, lay.voff);
                            let poff = opt_payload_off(builder, shared, state, val_ty)?;
                            let dst = builder.ins().iadd(out_addr, poff);
                            let vsize = size_of_ty(builder, shared, state, val_ty)?;
                            let is_found = builder.ins().icmp(IntCC::NotEqual, found, zero);
                            let copy_b = new_block(builder, state);
                            let done_b = new_block(builder, state);
                            builder.ins().brif(is_found, copy_b, &[], done_b, &[]);
                            state.terminated = true;
                            switch_block(builder, state, copy_b);
                            emit_copy(builder, state, dst, val_at, vsize)?;
                            let one = builder.ins().iconst(types::I64, 1);
                            store_word(builder, one, slot, 0);
                            let len = load_word(builder, recv_addr, 16);
                            let len1 = builder.ins().iadd_imm_s(len, -1);
                            store_word(builder, len1, recv_addr, 16);
                            let tomb = load_word(builder, recv_addr, 24);
                            let tomb1 = builder.ins().iadd_imm_s(tomb, 1);
                            store_word(builder, tomb1, recv_addr, 24);
                            builder.ins().jump(done_b, &[]);
                            state.terminated = true;
                            switch_block(builder, state, done_b);
                            let tag = builder.ins().ireduce(types::I32, found);
                            builder.ins().store(MemFlagsData::trusted(), tag, out_addr, 0);
                            Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) })
                        }
                    }
                } else {
                    request_std_shim(shared, &format!("hashmap_{method}"), &recv_ty);
                    let fname = format!("__cl_hashmap_{method}_{}", recv_ty.key());
                    match method.as_str() {
                        "contains_key" => {
                            let res = call_extern(
                                builder,
                                module,
                                shared,
                                &fname,
                                &[types::I64, types::I64],
                                &[types::I32],
                                &[recv_addr, key_ptr],
                            )?;
                            let b = builder.ins().icmp_imm_s(IntCC::NotEqual, res[0], 0);
                            Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                        }
                        "get" | "get_mut" => {
                            let out_ty = Ty::Option(Box::new(if method == "get" {
                                Ty::Ref(val_ty.clone())
                            } else {
                                Ty::RefMut(val_ty.clone())
                            }));
                            let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                            let _ = call_extern(
                                builder,
                                module,
                                shared,
                                &fname,
                                &[types::I64, types::I64, types::I64],
                                &[],
                                &[recv_addr, key_ptr, out_addr],
                            )?;
                            Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) })
                        }
                        _ => {
                            let out_ty = Ty::Option(val_ty.clone());
                            let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                            let _ = call_extern(
                                builder,
                                module,
                                shared,
                                &fname,
                                &[types::I64, types::I64, types::I64],
                                &[],
                                &[recv_addr, key_ptr, out_addr],
                            )?;
                            Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) })
                        }
                    }
                }
            }
            "insert" => {
                if m.args.len() != 2 {
                    return Err("HashMap::insert expects two args".to_string());
                }
                let kv = lower_expr(builder, module, shared, state, &m.args[0], Some(key_ty))?;
                let kv = coerce_val_state(builder, module, shared, state, &kv, key_ty)?;
                let kptr = arg_ptr(builder, module, shared, state, &kv)?;
                let vv = lower_expr(builder, module, shared, state, &m.args[1], Some(val_ty))?;
                let vv = coerce_val_state(builder, module, shared, state, &vv, val_ty)?;
                let vptr = arg_ptr(builder, module, shared, state, &vv)?;
                let out_ty = Ty::Option(val_ty.clone());
                let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                if let Some(hash) = scalar_key_hash(builder, key_ty, kptr) {
                    let stored = builder.ins().bor_imm_s(hash, 2);
                    let cap = load_word(builder, recv_addr, 0);
                    let zero = builder.ins().iconst(types::I64, 0);
                    let cap_zero = builder.ins().icmp(IntCC::Equal, cap, zero);
                    let idx_ty = Ty::Int(IntTy::usize());
                    let found_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
                    let slot_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
                    store_word(builder, zero, found_addr, 0);
                    store_word(builder, zero, slot_addr, 0);
                    let probe_b = new_block(builder, state);
                    let have_b = new_block(builder, state);
                    builder.ins().brif(cap_zero, have_b, &[], probe_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, probe_b);
                    let (found, slot) = hm_probe_inline(
                        builder, shared, state, key_ty, val_ty, recv_addr, kptr, stored,
                    )?;
                    store_word(builder, found, found_addr, 0);
                    store_word(builder, slot, slot_addr, 0);
                    builder.ins().jump(have_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, have_b);
                    let found = load_word(builder, found_addr, 0);
                    let is_found = builder.ins().icmp(IntCC::NotEqual, found, zero);
                    let replace_b = new_block(builder, state);
                    let insert_b = new_block(builder, state);
                    let done_b = new_block(builder, state);
                    builder.ins().brif(is_found, replace_b, &[], insert_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, replace_b);
                    let slot = load_word(builder, slot_addr, 0);
                    let lay = hm_layout(builder, shared, state, key_ty, val_ty)?;
                    let val_at = builder.ins().iadd(slot, lay.voff);
                    let poff = opt_payload_off(builder, shared, state, val_ty)?;
                    let dst = builder.ins().iadd(out_addr, poff);
                    let vsize = size_of_ty(builder, shared, state, val_ty)?;
                    emit_copy(builder, state, dst, val_at, vsize)?;
                    emit_copy(builder, state, val_at, vptr, vsize)?;
                    let tag1 = builder.ins().iconst(types::I32, 1);
                    builder.ins().store(MemFlagsData::trusted(), tag1, out_addr, 0);
                    builder.ins().jump(done_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, insert_b);
                    hm_grow_for_insert(builder, module, shared, state, key_ty, val_ty, recv_addr)?;
                    let (_f, slot) = hm_probe_inline(
                        builder, shared, state, key_ty, val_ty, recv_addr, kptr, stored,
                    )?;
                    hm_write_slot(
                        builder, shared, state, key_ty, val_ty, recv_addr, slot, stored, kptr, vptr,
                    )?;
                    let tag0 = builder.ins().iconst(types::I32, 0);
                    builder.ins().store(MemFlagsData::trusted(), tag0, out_addr, 0);
                    builder.ins().jump(done_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, done_b);
                } else {
                    request_std_shim(shared, "hashmap_insert", &recv_ty);
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &format!("__cl_hashmap_insert_{}", recv_ty.key()),
                        &[types::I64, types::I64, types::I64, types::I64],
                        &[],
                        &[recv_addr, kptr, vptr, out_addr],
                    )?;
                }
                Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) })
            }
            "len" | "is_empty" => {
                let len = load_word(builder, recv_addr, 16);
                if method == "len" {
                    Ok(Val {
                        ty: Ty::Int(IntTy::usize()),
                        kind: ValKind::Scalar(len),
                    })
                } else {
                    let zero = builder.ins().iconst(types::I64, 0);
                    let b = builder.ins().icmp(IntCC::Equal, len, zero);
                    Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
                }
            }
            "clear" => {
                if ty_is_plain_data(key_ty, &shared.model, 0)
                    && ty_is_plain_data(val_ty, &shared.model, 0)
                {
                    // Zero every slot hash word (typed clear
                    // keeps cap); drop glue not run.
                    let cap = load_word(builder, recv_addr, 0);
                    let ptr = load_word(builder, recv_addr, 8);
                    let lay = hm_layout(builder, shared, state, key_ty, val_ty)?;
                    let idx_ty = Ty::Int(IntTy::usize());
                    let idx_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
                    let zero = builder.ins().iconst(types::I64, 0);
                    store_word(builder, zero, idx_addr, 0);
                    let loop_b = new_block(builder, state);
                    let body_b = new_block(builder, state);
                    let done_b = new_block(builder, state);
                    builder.ins().jump(loop_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, loop_b);
                    let idx = load_word(builder, idx_addr, 0);
                    let cond = builder.ins().icmp(IntCC::UnsignedLessThan, idx, cap);
                    builder.ins().brif(cond, body_b, &[], done_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, body_b);
                    let off = builder.ins().imul(idx, lay.stride);
                    let slot = builder.ins().iadd(ptr, off);
                    store_word(builder, zero, slot, 0);
                    let idx1 = builder.ins().iadd_imm_s(idx, 1);
                    store_word(builder, idx1, idx_addr, 0);
                    builder.ins().jump(loop_b, &[]);
                    state.terminated = true;
                    switch_block(builder, state, done_b);
                    store_word(builder, zero, recv_addr, 16);
                    store_word(builder, zero, recv_addr, 24);
                } else {
                    request_std_shim(shared, "hashmap_clear", &recv_ty);
                    let fname = format!("__cl_hashmap_clear_{}", recv_ty.key());
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        &fname,
                        &[types::I64],
                        &[],
                        &[recv_addr],
                    )?;
                }
                Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
            }
            _ => Err(format!("unsupported HashMap method `{method}`")),
        },
        Ty::Option(elem) => match method.as_str() {
            "map" => {
                if m.args.len() != 1 {
                    return Err("Option::map expects one closure".to_string());
                }
                let syn::Expr::Closure(closure) = &m.args[0] else {
                    return Err("Option::map expects a closure".to_string());
                };
                let out_elem = match expected {
                    Some(Ty::Option(e)) => (**e).clone(),
                    _ => infer_closure_ret_ty(shared, state, closure, elem)
                        .ok_or_else(|| "Option::map needs an expected Option type".to_string())?,
                };
                let out_ty = Ty::Option(Box::new(out_elem.clone()));
                let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
                let is_some = opt_is_some(builder, recv_addr);
                let some_block = new_block(builder, state);
                let none_block = new_block(builder, state);
                let merge_block = new_block(builder, state);
                builder.ins().brif(is_some, some_block, &[], none_block, &[]);
                state.terminated = true;
                switch_block(builder, state, none_block);
                tagged_make(builder, shared, state, &out_ty, 0, None, out_addr)?;
                builder.ins().jump(merge_block, &[]);
                state.terminated = true;
                switch_block(builder, state, some_block);
                let tmp = alloc_local(builder, state, elem, shared.model)?;
                tagged_payload_copy(
                    builder, shared, state, &recv_ty, recv_addr, tmp, elem, 1,
                )?;
                // Reference convention: Val{Ref, Addr(a)} means
                // `a` is the pointee address. The payload slot
                // holds the reference value itself, so load it
                // (e.g. Option<&Box<[u8; N]>> from HashMap::get:
                // without the load, indexing reads the Box
                // pointer bytes instead of the array).
                let elem_addr = if matches!(&**elem, Ty::Ref(inner) | Ty::RefMut(inner) if !matches!(inner.as_ref(), Ty::Slice(_))) {
                    builder
                        .ins()
                        .load(types::I64, MemFlagsData::trusted(), tmp, 0)
                } else {
                    tmp
                };
                let elem_val = Val { ty: (**elem).clone(), kind: ValKind::Addr(elem_addr) };
                let mapped = apply_closure(builder, module, shared, state, closure, &[elem_val], Some(&out_elem))?;
                let mapped_ptr = val_ptr(builder, module, shared, state, &mapped)?;
                tagged_make(
                    builder, shared, state, &out_ty, 1, Some((&out_elem, mapped_ptr)), out_addr,
                )?;
                if !state.terminated {
                    builder.ins().jump(merge_block, &[]);
                    state.terminated = true;
                }
                switch_block(builder, state, merge_block);
                Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) })
            }
            "copied" | "cloned" => {
                // Option<&T> -> Option<T>. `copied` requires
                // T: Copy, so a byte copy of the pointee is the
                // value; `cloned` is only byte-copy-correct for
                // scalar T, anything else falls back honestly.
                let inner = match &**elem {
                    Ty::Ref(i) | Ty::RefMut(i) => (**i).clone(),
                    _ => return Err(format!("Option::{method} on non-reference elem {}", elem.key())),
                };
                if matches!(inner, Ty::Slice(_) | Ty::Str) {
                    return Err(format!("Option::{method} on fat-reference elem {}", elem.key()));
                }
                if method == "cloned" && !inner.is_scalar() {
                    return Err("Option::cloned on non-scalar elem".to_string());
                }
                let is_some = opt_is_some(builder, recv_addr);
                let tmp = alloc_local(builder, state, elem, shared.model)?;
                tagged_payload_copy(
                    builder, shared, state, &recv_ty, recv_addr, tmp, elem, 1,
                )?;
                // tmp holds the reference value; the pointee is
                // the payload to copy. (For None, tmp is
                // uninitialized and the loaded pointer is garbage,
                // but it is only read in the Some branch.)
                let pointee = builder.ins().load(types::I64, MemFlagsData::trusted(), tmp, 0);
                let payload = Val { ty: inner.clone(), kind: ValKind::Addr(pointee) };
                emit_option_from_cond(builder, module, shared, state, &inner, is_some, &payload)
            }
            "or" | "and" => {
                if m.args.len() != 1 {
                    return Err(format!("Option::{method} expects one arg"));
                }
                let arg = lower_expr(builder, module, shared, state, &m.args[0], Some(&recv_ty))?;
                let arg_addr = val_ptr(builder, module, shared, state, &arg)?;
                let res_addr = alloc_local(builder, state, &recv_ty, shared.model)?;
                opt_or_and(
                    builder, shared, state, &recv_ty, &method, recv_addr, arg_addr, res_addr,
                )?;
                Ok(Val { ty: recv_ty.clone(), kind: ValKind::Addr(res_addr) })
            }
            "is_some" | "is_none" => {
                let b = if method == "is_some" {
                    opt_is_some(builder, recv_addr)
                } else {
                    res_is_ok(builder, recv_addr)
                };
                Ok(Val { ty: Ty::Bool, kind: ValKind::Scalar(b) })
            }
            "unwrap" => {
                let is_none = res_is_ok(builder, recv_addr);
                emit_cond_fault(builder, state, is_none, 5001);
                let tmp = alloc_local(builder, state, elem, shared.model)?;
                tagged_payload_copy(
                    builder, shared, state, &recv_ty, recv_addr, tmp, elem, 1,
                )?;
                load_from_addr(builder, elem, tmp)
            }
            "unwrap_or" => {
                if m.args.len() != 1 {
                    return Err("Option::unwrap_or expects one arg".to_string());
                }
                let default = lower_expr(builder, module, shared, state, &m.args[0], Some(elem))?;
                let default_ptr = val_ptr(builder, module, shared, state, &default)?;
                let res_addr = alloc_local(builder, state, elem, shared.model)?;
                opt_unwrap_or_inline(
                    builder, shared, state, &recv_ty, elem, recv_addr, default_ptr, res_addr,
                )?;
                load_from_addr(builder, elem, res_addr)
            }
            _ => Err(format!("unsupported Option method `{method}`")),
        },
        _ => Err(format!(
            "unsupported method `{method}` on {}",
            recv.ty.key()
        )),
    }
}


/// Build `Option<elem>` in a fresh local: `Some(payload)` when
/// `is_some` (i8 boolean) holds, else `None`.
fn emit_option_from_cond(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    elem: &Ty,
    is_some: Value,
    payload: &Val,
) -> Result<Val, String> {
    let out_ty = Ty::Option(Box::new(elem.clone()));
    let out_addr = alloc_local(builder, state, &out_ty, shared.model)?;
    let payload_ptr = arg_ptr(builder, module, shared, state, payload)?;
    let some_block = new_block(builder, state);
    let none_block = new_block(builder, state);
    let merge_block = new_block(builder, state);
    builder.ins().brif(is_some, some_block, &[], none_block, &[]);
    state.terminated = true;
    switch_block(builder, state, some_block);
    tagged_make(
        builder, shared, state, &out_ty, 1, Some((elem, payload_ptr)), out_addr,
    )?;
    builder.ins().jump(merge_block, &[]);
    state.terminated = true;
    switch_block(builder, state, none_block);
    tagged_make(builder, shared, state, &out_ty, 0, None, out_addr)?;
    builder.ins().jump(merge_block, &[]);
    state.terminated = true;
    switch_block(builder, state, merge_block);
    Ok(Val { ty: out_ty, kind: ValKind::Addr(out_addr) })
}

fn lower_int_method(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    recv: &Val,
    m: &syn::ExprMethodCall,
    method: &str,
) -> Result<Val, String> {
    let ty = recv.ty.clone();
    let it = ty.int().ok_or("integer method on non-integer")?;
    let lv = load_scalar(builder, recv)?;
    let cty = cl_type(&ty)?;
    let lower_rhs = |builder: &mut FunctionBuilder,
                     module: &mut ObjectModule,
                     shared: &mut Shared,
                     state: &mut State|
     -> Result<Value, String> {
        if m.args.len() != 1 {
            return Err(format!("integer method `{method}` expects one arg"));
        }
        let r = lower_expr(builder, module, shared, state, &m.args[0], Some(&ty))?;
        let rv_raw = load_scalar(builder, &r)?;
        let rty = r.ty.int().ok_or("integer method arg must be integer")?;
        let rv = if rty.bits < it.bits {
            if rty.signed {
                builder.ins().sextend(cty, rv_raw)
            } else {
                builder.ins().uextend(cty, rv_raw)
            }
        } else if rty.bits > it.bits {
            builder.ins().ireduce(cty, rv_raw)
        } else {
            rv_raw
        };
        Ok(rv)
    };
    if matches!(
        method,
        "checked_add"
            | "checked_sub"
            | "checked_mul"
            | "checked_neg"
            | "checked_div"
            | "checked_rem"
            | "checked_shl"
            | "checked_shr"
    ) {
        // checked_* -> Option<Self>: None exactly on overflow
        // (or div/rem by zero, MIN / -1, shift >= bit width),
        // matching core semantics.
        let (res, ov) = match method {
            "checked_add" => {
                let rv = lower_rhs(builder, module, shared, state)?;
                emit_int_add_overflow(builder, &ty, &it, lv, rv)?
            }
            "checked_sub" => {
                let rv = lower_rhs(builder, module, shared, state)?;
                emit_int_sub_overflow(builder, &ty, &it, lv, rv)?
            }
            "checked_mul" => {
                let rv = lower_rhs(builder, module, shared, state)?;
                emit_int_mul_overflow(builder, &ty, &it, lv, rv)?
            }
            "checked_div" | "checked_rem" => {
                let rv = lower_rhs(builder, module, shared, state)?;
                let zero = emit_iconst(builder, &ty, 0)?;
                let one = emit_iconst(builder, &ty, 1)?;
                let rhs_zero = builder.ins().icmp(IntCC::Equal, rv, zero);
                // MIN / -1 (and MIN % -1) overflow; use a safe
                // divisor so the hardware op cannot trap.
                let min_neg_one = if it.signed {
                    let min = emit_iconst(
                        builder,
                        &ty,
                        if it.bits >= 128 { i128::MIN } else { -(1i128 << (it.bits - 1)) },
                    )?;
                    let neg_one = emit_iconst(builder, &ty, -1)?;
                    let is_min = builder.ins().icmp(IntCC::Equal, lv, min);
                    let is_neg_one = builder.ins().icmp(IntCC::Equal, rv, neg_one);
                    builder.ins().band(is_min, is_neg_one)
                } else {
                    builder.ins().iconst(types::I8, 0)
                };
                let ov = builder.ins().bor(rhs_zero, min_neg_one);
                let safe_rv = builder.ins().select(ov, one, rv);
                let res = if it.bits == 128 {
                    let out_addr = alloc_local(builder, state, &ty, shared.model)?;
                    let (l_lo, l_hi) = builder.ins().isplit(lv);
                    let (r_lo, r_hi) = builder.ins().isplit(safe_rv);
                    let fname = match (method == "checked_div", it.signed) {
                        (true, true) => "__cl_i128_div",
                        (true, false) => "__cl_u128_div",
                        (false, true) => "__cl_i128_rem",
                        (false, false) => "__cl_u128_rem",
                    };
                    let _ = call_extern(
                        builder,
                        module,
                        shared,
                        fname,
                        &[types::I64, types::I64, types::I64, types::I64, types::I64],
                        &[],
                        &[l_lo, l_hi, r_lo, r_hi, out_addr],
                    )?;
                    builder.ins().load(types::I128, MemFlagsData::trusted(), out_addr, 0)
                } else if it.signed {
                    if method == "checked_div" {
                        builder.ins().sdiv(lv, safe_rv)
                    } else {
                        builder.ins().srem(lv, safe_rv)
                    }
                } else if method == "checked_div" {
                    builder.ins().udiv(lv, safe_rv)
                } else {
                    builder.ins().urem(lv, safe_rv)
                };
                (res, ov)
            }
            "checked_shl" | "checked_shr" => {
                // Shift amount is u32 regardless of Self; compare
                // before narrowing so e.g. (1u8).checked_shl(256)
                // is None, not Some(1).
                if m.args.len() != 1 {
                    return Err(format!("integer method `{method}` expects one arg"));
                }
                let u32ty = Ty::Int(IntTy::new(false, 32));
                let r = lower_expr(builder, module, shared, state, &m.args[0], Some(&u32ty))?;
                let rv_raw = load_scalar(builder, &r)?;
                let rty = r.ty.int().ok_or("shift amount must be integer")?;
                let rv32 = if rty.bits < 32 {
                    if rty.signed {
                        builder.ins().sextend(types::I32, rv_raw)
                    } else {
                        builder.ins().uextend(types::I32, rv_raw)
                    }
                } else if rty.bits > 32 {
                    builder.ins().ireduce(types::I32, rv_raw)
                } else {
                    rv_raw
                };
                let bits_v = builder.ins().iconst(types::I32, it.bits as i64);
                let ov = builder.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, rv32, bits_v);
                let rv = if it.bits < 32 {
                    builder.ins().ireduce(cty, rv32)
                } else if it.bits > 32 {
                    builder.ins().uextend(cty, rv32)
                } else {
                    rv32
                };
                let res = if method == "checked_shl" {
                    builder.ins().ishl(lv, rv)
                } else if it.signed {
                    builder.ins().sshr(lv, rv)
                } else {
                    builder.ins().ushr(lv, rv)
                };
                (res, ov)
            }
            _ => {
                if !m.args.is_empty() {
                    return Err("checked_neg expects no args".to_string());
                }
                let zero = emit_iconst(builder, &ty, 0)?;
                let res = builder.ins().isub(zero, lv);
                let ov = if it.signed {
                    let min = emit_iconst(
                        builder,
                        &ty,
                        if it.bits >= 128 {
                            i128::MIN
                        } else {
                            -(1i128 << (it.bits - 1))
                        },
                    )?;
                    builder.ins().icmp(IntCC::Equal, lv, min)
                } else {
                    builder.ins().icmp(IntCC::NotEqual, lv, zero)
                };
                (res, ov)
            }
        };
        let payload = Val { ty: ty.clone(), kind: ValKind::Scalar(res) };
        let is_some = builder.ins().icmp_imm_s(IntCC::Equal, ov, 0);
        return emit_option_from_cond(builder, module, shared, state, &ty, is_some, &payload);
    }
    let mut out_ty = ty.clone();
    let v = match method {
        "unsigned_abs" => {
            if it.signed {
                out_ty = Ty::Int(IntTy::new(false, it.bits));
                let zero = emit_iconst(builder, &ty, 0)?;
                let neg = builder.ins().isub(zero, lv);
                let is_neg = builder.ins().icmp(IntCC::SignedLessThan, lv, zero);
                builder.ins().select(is_neg, neg, lv)
            } else {
                lv
            }
        }
        "saturating_neg" => {
            if it.signed {
                let zero = emit_iconst(builder, &ty, 0)?;
                let max = emit_iconst(
                    builder,
                    &ty,
                    if it.bits >= 128 {
                        i128::MAX
                    } else {
                        (1i128 << (it.bits - 1)) - 1
                    },
                )?;
                let min = emit_iconst(
                    builder,
                    &ty,
                    if it.bits >= 128 {
                        i128::MIN
                    } else {
                        -(1i128 << (it.bits - 1))
                    },
                )?;
                let neg = builder.ins().isub(zero, lv);
                let is_min = builder.ins().icmp(IntCC::Equal, lv, min);
                builder.ins().select(is_min, max, neg)
            } else {
                emit_iconst(builder, &ty, 0)?
            }
        }
        "saturating_add" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            let (res, ov) = emit_int_add_overflow(builder, &ty, &it, lv, rv)?;
            if it.signed {
                let zero = emit_iconst(builder, &ty, 0)?;
                let max = emit_iconst(
                    builder,
                    &ty,
                    if it.bits >= 128 {
                        i128::MAX
                    } else {
                        (1i128 << (it.bits - 1)) - 1
                    },
                )?;
                let min = emit_iconst(
                    builder,
                    &ty,
                    if it.bits >= 128 {
                        i128::MIN
                    } else {
                        -(1i128 << (it.bits - 1))
                    },
                )?;
                let is_neg = builder.ins().icmp(IntCC::SignedLessThan, lv, zero);
                let sat = builder.ins().select(is_neg, min, max);
                builder.ins().select(ov, sat, res)
            } else {
                let max = emit_iconst(builder, &ty, -1)?;
                builder.ins().select(ov, max, res)
            }
        }
        "saturating_sub" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            let (res, ov) = emit_int_sub_overflow(builder, &ty, &it, lv, rv)?;
            if it.signed {
                let zero = emit_iconst(builder, &ty, 0)?;
                let max = emit_iconst(
                    builder,
                    &ty,
                    if it.bits >= 128 {
                        i128::MAX
                    } else {
                        (1i128 << (it.bits - 1)) - 1
                    },
                )?;
                let min = emit_iconst(
                    builder,
                    &ty,
                    if it.bits >= 128 {
                        i128::MIN
                    } else {
                        -(1i128 << (it.bits - 1))
                    },
                )?;
                let is_neg = builder.ins().icmp(IntCC::SignedLessThan, lv, zero);
                let sat = builder.ins().select(is_neg, min, max);
                builder.ins().select(ov, sat, res)
            } else {
                let zero = emit_iconst(builder, &ty, 0)?;
                builder.ins().select(ov, zero, res)
            }
        }
        "saturating_mul" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            let (res, ov) = emit_int_mul_overflow(builder, &ty, &it, lv, rv)?;
            if it.signed {
                let zero = emit_iconst(builder, &ty, 0)?;
                let max = emit_iconst(
                    builder,
                    &ty,
                    if it.bits >= 128 {
                        i128::MAX
                    } else {
                        (1i128 << (it.bits - 1)) - 1
                    },
                )?;
                let min = emit_iconst(
                    builder,
                    &ty,
                    if it.bits >= 128 {
                        i128::MIN
                    } else {
                        -(1i128 << (it.bits - 1))
                    },
                )?;
                let sa = builder.ins().icmp(IntCC::SignedLessThan, lv, zero);
                let sb = builder.ins().icmp(IntCC::SignedLessThan, rv, zero);
                let diff = builder.ins().icmp(IntCC::NotEqual, sa, sb);
                let sat = builder.ins().select(diff, min, max);
                builder.ins().select(ov, sat, res)
            } else {
                let max = emit_iconst(builder, &ty, -1)?;
                builder.ins().select(ov, max, res)
            }
        }
        "min" | "max" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            let cc = match (method, it.signed) {
                ("min", true) => IntCC::SignedLessThan,
                ("min", false) => IntCC::UnsignedLessThan,
                ("max", true) => IntCC::SignedGreaterThan,
                _ => IntCC::UnsignedGreaterThan,
            };
            let cmp = builder.ins().icmp(cc, lv, rv);
            builder.ins().select(cmp, lv, rv)
        }
        "wrapping_add" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            builder.ins().iadd(lv, rv)
        }
        "wrapping_sub" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            builder.ins().isub(lv, rv)
        }
        "wrapping_mul" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            builder.ins().imul(lv, rv)
        }
        "wrapping_div" | "wrapping_rem" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            if it.bits == 128 {
                let out_addr = alloc_local(builder, state, &ty, shared.model)?;
                let (l_lo, l_hi) = builder.ins().isplit(lv);
                let (r_lo, r_hi) = builder.ins().isplit(rv);
                let is_div = method == "wrapping_div";
                let fname = match (is_div, it.signed) {
                    (true, true) => "__cl_i128_div",
                    (true, false) => "__cl_u128_div",
                    (false, true) => "__cl_i128_rem",
                    (false, false) => "__cl_u128_rem",
                };
                let _ = call_extern(
                    builder,
                    module,
                    shared,
                    fname,
                    &[types::I64, types::I64, types::I64, types::I64, types::I64],
                    &[],
                    &[l_lo, l_hi, r_lo, r_hi, out_addr],
                )?;
                builder
                    .ins()
                    .load(types::I128, MemFlagsData::trusted(), out_addr, 0)
            } else if it.signed {
                if method == "wrapping_div" {
                    builder.ins().sdiv(lv, rv)
                } else {
                    builder.ins().srem(lv, rv)
                }
            } else if method == "wrapping_div" {
                builder.ins().udiv(lv, rv)
            } else {
                builder.ins().urem(lv, rv)
            }
        }
        "wrapping_neg" => builder.ins().ineg(lv),
        "wrapping_shl" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            builder.ins().ishl(lv, rv)
        }
        "wrapping_shr" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            if it.signed { builder.ins().sshr(lv, rv) } else { builder.ins().ushr(lv, rv) }
        }
        "rotate_left" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            builder.ins().rotl(lv, rv)
        }
        "rotate_right" => {
            let rv = lower_rhs(builder, module, shared, state)?;
            builder.ins().rotr(lv, rv)
        }
        "is_power_of_two" => {
            out_ty = Ty::Bool;
            let zero = emit_iconst(builder, &ty, 0)?;
            let one = emit_iconst(builder, &ty, 1)?;
            let m1 = builder.ins().isub(lv, one);
            let masked = builder.ins().band(lv, m1);
            let is_pow = builder.ins().icmp(IntCC::Equal, masked, zero);
            let positive = if it.signed {
                builder.ins().icmp(IntCC::SignedGreaterThan, lv, zero)
            } else {
                builder.ins().icmp(IntCC::NotEqual, lv, zero)
            };
            builder.ins().band(is_pow, positive)
        }
        "is_multiple_of" => {
            out_ty = Ty::Bool;
            let rv = lower_rhs(builder, module, shared, state)?;
            let zero = emit_iconst(builder, &ty, 0)?;
            // Rust: x.is_multiple_of(0) == (x == 0); avoid div-by-zero trap.
            let rhs_zero = builder.ins().icmp(IntCC::Equal, rv, zero);
            let lhs_zero = builder.ins().icmp(IntCC::Equal, lv, zero);
            let one = emit_iconst(builder, &ty, 1)?;
            let safe_rv = builder.ins().select(rhs_zero, one, rv);
            let rem = if it.signed {
                // MIN % -1 traps in hardware; Rust defines the result as 0.
                let neg_one = emit_iconst(builder, &ty, -1)?;
                let rhs_neg_one = builder.ins().icmp(IntCC::Equal, safe_rv, neg_one);
                let safe2 = builder.ins().select(rhs_neg_one, one, safe_rv);
                builder.ins().srem(lv, safe2)
            } else {
                builder.ins().urem(lv, safe_rv)
            };
            let rem_zero = builder.ins().icmp(IntCC::Equal, rem, zero);
            builder.ins().select(rhs_zero, lhs_zero, rem_zero)
        }
        "count_ones" => builder.ins().popcnt(lv),
        "leading_zeros" => builder.ins().clz(lv),
        "trailing_zeros" => builder.ins().ctz(lv),
        "swap_bytes" => builder.ins().bswap(lv),
        "reverse_bits" => builder.ins().bitrev(lv),
        _ => return Err(format!("unsupported integer method `{method}` on {}", ty.key())),
    };
    Ok(Val { ty: out_ty, kind: ValKind::Scalar(v) })
}

fn load_from_addr(
    builder: &mut FunctionBuilder,
    ty: &Ty,
    addr: Value,
) -> Result<Val, String> {
    if ty.is_scalar() {
        let v = builder
            .ins()
            .load(cl_type(ty)?, MemFlagsData::trusted(), addr, 0);
        Ok(Val {
            ty: ty.clone(),
            kind: ValKind::Scalar(v),
        })
    } else if matches!(ty, Ty::Ref(inner) | Ty::RefMut(inner) if !matches!(inner.as_ref(), Ty::Slice(_) | Ty::Str)) {
        // Thin reference value in storage at `addr`: the Val
        // convention is Addr(pointee), so load the pointer.
        // (Fat slice/str references keep Addr(fat storage).)
        let ptr = builder.ins().load(types::I64, MemFlagsData::trusted(), addr, 0);
        Ok(Val {
            ty: ty.clone(),
            kind: ValKind::Addr(ptr),
        })
    } else {
        Ok(Val {
            ty: ty.clone(),
            kind: ValKind::Addr(addr),
        })
    }
}

fn val_ptr(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    v: &Val,
) -> Result<Value, String> {
    match &v.kind {
        ValKind::Addr(a) => Ok(*a),
        ValKind::Scalar(_) => {
            let tmp = alloc_local(builder, state, &v.ty, shared.model)?;
            // Zero first: a narrower scalar stored into a wider
            // slot must not leave garbage upper bytes for a
            // callee reading the declared width.
            let zero = builder.ins().iconst(types::I64, 0);
            builder.ins().store(MemFlagsData::trusted(), zero, tmp, 0);
            store_scalar(builder, v, tmp)?;
            Ok(tmp)
        }
        ValKind::EnumConst { .. } => {
            let tmp = alloc_local(builder, state, &v.ty, shared.model)?;
            store_value_state(builder, module, shared, state, v, tmp)?;
            Ok(tmp)
        }
        ValKind::Unit => {
            let tmp = alloc_local(builder, state, &Ty::Unit, shared.model)?;
            Ok(tmp)
        }
    }
}


/// Argument pointer for a frontend-compiled callee, which binds
/// each argument as a pointer to the argument value. A thin
/// reference value is represented by the pointee address, so
/// materialize pointer-to-pointer storage for it. (Rustc shims
/// use the opposite convention for references -- pointee address
/// directly -- and keep using val_ptr.)
fn arg_ptr(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    v: &Val,
) -> Result<Value, String> {
    if let (Ty::Ref(_) | Ty::RefMut(_), ValKind::Addr(a)) = (&v.ty, &v.kind) {
        if !is_fat_ref(&v.ty) {
            let tmp = alloc_local(builder, state, &v.ty, shared.model)?;
            builder.ins().store(MemFlagsData::trusted(), *a, tmp, 0);
            return Ok(tmp);
        }
    }
    val_ptr(builder, module, shared, state, v)
}

fn int_ty_from_suffix(suffix: &str) -> Option<Ty> {
    let t = match suffix {
        "u8" => IntTy::new(false, 8),
        "u16" => IntTy::new(false, 16),
        "u32" => IntTy::new(false, 32),
        "u64" => IntTy::new(false, 64),
        "u128" => IntTy::new(false, 128),
        "usize" => IntTy::usize(),
        "i8" => IntTy::new(true, 8),
        "i16" => IntTy::new(true, 16),
        "i32" => IntTy::new(true, 32),
        "i64" => IntTy::new(true, 64),
        "i128" => IntTy::new(true, 128),
        "isize" => IntTy::isize(),
        _ => return None,
    };
    Some(Ty::Int(t))
}

fn eval_const_expr(
    expr: &syn::Expr,
    consts: &FastMap<String, i128>,
    const_types: &FastMap<String, Ty>,
    expected: Option<&Ty>,
) -> Result<(i128, Ty), String> {
    match expr {
        syn::Expr::Lit(l) => match &l.lit {
            syn::Lit::Int(i) => {
                let ty = int_ty_from_suffix(i.suffix())
                    .or_else(|| expected.cloned().filter(|t| t.is_int()))
                    .unwrap_or(Ty::Int(IntTy::new(true, 32)));
                let v = i
                    .base10_parse::<u128>()
                    .map_err(|e| format!("bad const int literal: {e}"))?
                    as i128;
                Ok((v, ty))
            }
            syn::Lit::Bool(b) => Ok((if b.value { 1 } else { 0 }, Ty::Bool)),
            _ => Err("unsupported const_lit literal".to_string()),
        },
        syn::Expr::Path(p) => {
            if p.path.segments.len() == 1 {
                let name = p.path.segments[0].ident.to_string();
                if let Some(v) = consts.get(&name) {
                    let ty = const_types
                        .get(&name)
                        .cloned()
                        .unwrap_or(Ty::Int(IntTy::usize()));
                    return Ok((*v, ty));
                }
                return Err(format!("unknown const `{name}` in const_lit!"));
            }
            if p.path.segments.len() == 2 {
                let tname = p.path.segments[0].ident.to_string();
                let assoc = p.path.segments[1].ident.to_string();
                let ty = int_ty_from_suffix(&tname)
                    .ok_or_else(|| format!("unknown const type `{tname}`"))?;
                let it = ty.int().unwrap();
                let v = match assoc.as_str() {
                    "MAX" => {
                        if it.signed {
                            if it.bits >= 128 { i128::MAX } else { (1i128 << (it.bits - 1)) - 1 }
                        } else if it.bits >= 128 {
                            u128::MAX as i128
                        } else {
                            (1i128 << it.bits) - 1
                        }
                    }
                    "MIN" => {
                        if it.signed {
                            if it.bits >= 128 { i128::MIN } else { -(1i128 << (it.bits - 1)) }
                        } else {
                            0
                        }
                    }
                    "BITS" => it.bits as i128,
                    _ => return Err(format!("unsupported const path `{tname}::{assoc}`")),
                };
                return Ok((v, ty));
            }
            Err("unsupported const_lit path".to_string())
        }
        syn::Expr::Unary(u) => {
            let (v, ty) = eval_const_expr(&u.expr, consts, const_types, expected)?;
            match u.op {
                syn::UnOp::Neg(_) => Ok((-v, ty)),
                syn::UnOp::Not(_) => {
                    if ty == Ty::Bool {
                        Ok((if v == 0 { 1 } else { 0 }, Ty::Bool))
                    } else {
                        Ok((!v, ty))
                    }
                }
                _ => Err("unsupported unary op in const_lit!".to_string()),
            }
        }
        syn::Expr::Cast(c) => {
            let (v, _) = eval_const_expr(&c.expr, consts, const_types, None)?;
            let target = resolve_type(
                &c.ty,
                consts,
                &FastSet::default(),
                &FastSet::default(),
                None,
                &FastSet::default(),
                &FastSet::default(),
            )?;
            let it = target.int().ok_or("const_lit cast target must be integer")?;
            let mask = if it.bits >= 128 {
                u128::MAX
            } else {
                (1u128 << it.bits) - 1
            };
            let mut r = (v as u128) & mask;
            if it.signed && it.bits < 128 && (r & (1u128 << (it.bits - 1))) != 0 {
                r |= !mask;
            }
            Ok((r as i128, target))
        }
        syn::Expr::Binary(b) => {
            let (lv, lty) = eval_const_expr(&b.left, consts, const_types, expected)?;
            let (rv, rty) = eval_const_expr(&b.right, consts, const_types, Some(&lty))?;
            let ty = if lty.is_int() { lty } else { rty };
            let v = match b.op {
                syn::BinOp::Add(_) => lv.wrapping_add(rv),
                syn::BinOp::Sub(_) => lv.wrapping_sub(rv),
                syn::BinOp::Mul(_) => lv.wrapping_mul(rv),
                syn::BinOp::Div(_) => {
                    if rv == 0 { return Err("const_lit! divide by zero".to_string()); }
                    lv / rv
                }
                syn::BinOp::Rem(_) => {
                    if rv == 0 { return Err("const_lit! remainder by zero".to_string()); }
                    lv % rv
                }
                syn::BinOp::BitAnd(_) => lv & rv,
                syn::BinOp::BitOr(_) => lv | rv,
                syn::BinOp::BitXor(_) => lv ^ rv,
                syn::BinOp::Shl(_) => lv.wrapping_shl(rv as u32),
                syn::BinOp::Shr(_) => lv.wrapping_shr(rv as u32),
                syn::BinOp::Eq(_) => return Ok((if lv == rv { 1 } else { 0 }, Ty::Bool)),
                syn::BinOp::Ne(_) => return Ok((if lv != rv { 1 } else { 0 }, Ty::Bool)),
                syn::BinOp::Lt(_) => return Ok((if lv < rv { 1 } else { 0 }, Ty::Bool)),
                syn::BinOp::Le(_) => return Ok((if lv <= rv { 1 } else { 0 }, Ty::Bool)),
                syn::BinOp::Gt(_) => return Ok((if lv > rv { 1 } else { 0 }, Ty::Bool)),
                syn::BinOp::Ge(_) => return Ok((if lv >= rv { 1 } else { 0 }, Ty::Bool)),
                syn::BinOp::And(_) => return Ok((if lv != 0 && rv != 0 { 1 } else { 0 }, Ty::Bool)),
                syn::BinOp::Or(_) => return Ok((if lv != 0 || rv != 0 { 1 } else { 0 }, Ty::Bool)),
                _ => return Err("unsupported binary op in const_lit!".to_string()),
            };
            Ok((v, ty))
        }
        syn::Expr::Paren(p) => eval_const_expr(&p.expr, consts, const_types, expected),
        syn::Expr::Group(g) => eval_const_expr(&g.expr, consts, const_types, expected),
        _ => Err(format!(
            "unsupported const_lit! expression: {}",
            quote::quote!(#expr)
        )),
    }
}


// ---- format! inline (batch 8c) ----
//
// Supported: literal text ({{ }} escapes), positional
// {} / {n} with specs [[fill]align][+][#][0][width][type],
// type in Display (empty), x/X/o/b, ? (Debug for
// str/String/int/bool). Args: &str, String, &String, int
// (<=64-bit), bool. Anything else (Debug of io::Error,
// floats, precision, named args already rejected above)
// keeps the format shim — the precise remainder.
// The result String is built by appends through the host
// allocator; capacity growth is doubling from the needed
// size, so cap may differ from std format! (observable
// only through capacity()).

#[derive(Clone, Default)]
struct FmtSpec {
    fill: Option<char>,
    align: Option<char>,
    plus: bool,
    alt: bool,
    zero: bool,
    width: usize,
    ty: char, // '\0' Display, 'x','X','o','b','?'
}

enum FmtPiece {
    Lit(String),
    Arg(usize, FmtSpec),
}

fn parse_format(fmt: &str, nargs: usize) -> Option<Vec<FmtPiece>> {
    let mut pieces = Vec::new();
    let mut lit = String::new();
    let chars: Vec<char> = fmt.chars().collect();
    let mut i = 0;
    let mut next_arg = 0usize;
    while i < chars.len() {
        match chars[i] {
            '{' => {
                if i + 1 < chars.len() && chars[i + 1] == '{' {
                    lit.push('{');
                    i += 2;
                    continue;
                }
                let mut j = i + 1;
                let mut inner = String::new();
                while j < chars.len() && chars[j] != '}' {
                    inner.push(chars[j]);
                    j += 1;
                }
                if j >= chars.len() {
                    return None;
                }
                i = j + 1;
                let (idx_part, spec_part) = match inner.split_once(':') {
                    Some((a, b)) => (a, b),
                    None => (inner.as_str(), ""),
                };
                let idx = if idx_part.is_empty() {
                    let v = next_arg;
                    next_arg += 1;
                    v
                } else if idx_part.chars().all(|c| c.is_ascii_digit()) {
                    idx_part.parse().ok()?
                } else {
                    return None;
                };
                if idx >= nargs {
                    return None;
                }
                let spec = parse_fmt_spec(spec_part)?;
                if !lit.is_empty() {
                    pieces.push(FmtPiece::Lit(std::mem::take(&mut lit)));
                }
                pieces.push(FmtPiece::Arg(idx, spec));
            }
            '}' => {
                if i + 1 < chars.len() && chars[i + 1] == '}' {
                    lit.push('}');
                    i += 2;
                } else {
                    return None;
                }
            }
            c => {
                lit.push(c);
                i += 1;
            }
        }
    }
    if !lit.is_empty() {
        pieces.push(FmtPiece::Lit(lit));
    }
    Some(pieces)
}

fn parse_fmt_spec(s: &str) -> Option<FmtSpec> {
    let chars: Vec<char> = s.chars().collect();
    let mut i = 0;
    let mut spec = FmtSpec::default();
    // [[fill]align]
    if chars.len() >= 2 && matches!(chars[1], '<' | '>' | '^') {
        spec.fill = Some(chars[0]);
        spec.align = Some(chars[1]);
        i = 2;
    } else if !chars.is_empty() && matches!(chars[0], '<' | '>' | '^') {
        spec.align = Some(chars[0]);
        i = 1;
    }
    if i < chars.len() && chars[i] == '+' {
        spec.plus = true;
        i += 1;
    }
    if i < chars.len() && chars[i] == '#' {
        spec.alt = true;
        i += 1;
    }
    if i < chars.len() && chars[i] == '0' {
        spec.zero = true;
        i += 1;
    }
    let mut width = String::new();
    while i < chars.len() && chars[i].is_ascii_digit() {
        width.push(chars[i]);
        i += 1;
    }
    if !width.is_empty() {
        spec.width = width.parse().ok()?;
    }
    if i < chars.len() {
        spec.ty = chars[i];
        i += 1;
        if !matches!(spec.ty, 'x' | 'X' | 'o' | 'b' | '?') {
            return None;
        }
    }
    if i != chars.len() {
        return None;
    }
    Some(spec)
}

/// Append `len` bytes at `src` to the String header at `out`.
fn str_append(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    out: Value,
    src: Value,
    len: Value,
) -> Result<(), String> {
    let cap = load_word(builder, out, 0);
    let cur_len = load_word(builder, out, 16);
    let need = builder.ins().iadd(cur_len, len);
    let fits = builder.ins().icmp(IntCC::UnsignedLessThanOrEqual, need, cap);
    let grow_b = new_block(builder, state);
    let copy_b = new_block(builder, state);
    builder.ins().brif(fits, copy_b, &[], grow_b, &[]);
    state.terminated = true;
    switch_block(builder, state, grow_b);
    let doubled = builder.ins().iadd(cap, cap);
    let eight = builder.ins().iconst(types::I64, 8);
    let cap2 = builder.ins().icmp(IntCC::UnsignedGreaterThan, doubled, need);
    let new_cap = builder.ins().select(cap2, doubled, need);
    let small = builder.ins().icmp(IntCC::UnsignedLessThan, new_cap, eight);
    let new_cap = builder.ins().select(small, eight, new_cap);
    let old_ptr = load_word(builder, out, 8);
    let one = builder.ins().iconst(types::I64, 1);
    let new_ptr = heap_realloc(builder, module, shared, old_ptr, cap, new_cap, one)?;
    store_word(builder, new_cap, out, 0);
    store_word(builder, new_ptr, out, 8);
    builder.ins().jump(copy_b, &[]);
    state.terminated = true;
    switch_block(builder, state, copy_b);
    let ptr = load_word(builder, out, 8);
    let dst = builder.ins().iadd(ptr, cur_len);
    emit_copy(builder, state, dst, src, len)?;
    store_word(builder, need, out, 16);
    Ok(())
}

fn str_append_lit(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    out: Value,
    text: &str,
) -> Result<(), String> {
    if text.is_empty() {
        return Ok(());
    }
    let fat = str_lit_fat(builder, module, shared, state, text)?;
    let src = load_word(builder, fat, 0);
    let len = load_word(builder, fat, 8);
    str_append(builder, module, shared, state, out, src, len)
}

/// Append `count` copies of byte `ch` (padding).
fn str_append_pad(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    out: Value,
    ch: u8,
    count: Value,
) -> Result<(), String> {
    let idx_ty = Ty::Int(IntTy::usize());
    let idx_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let zero = builder.ins().iconst(types::I64, 0);
    store_word(builder, zero, idx_addr, 0);
    let byte_addr = alloc_local(builder, state, &Ty::Int(IntTy::new(false, 8)), shared.model)?;
    let b = builder.ins().iconst(types::I8, ch as i64);
    builder.ins().store(MemFlagsData::trusted(), b, byte_addr, 0);
    let one = builder.ins().iconst(types::I64, 1);
    let loop_b = new_block(builder, state);
    let body_b = new_block(builder, state);
    let done_b = new_block(builder, state);
    builder.ins().jump(loop_b, &[]);
    state.terminated = true;
    switch_block(builder, state, loop_b);
    let idx = load_word(builder, idx_addr, 0);
    let cond = builder.ins().icmp(IntCC::UnsignedLessThan, idx, count);
    builder.ins().brif(cond, body_b, &[], done_b, &[]);
    state.terminated = true;
    switch_block(builder, state, body_b);
    str_append(builder, module, shared, state, out, byte_addr, one)?;
    let idx1 = builder.ins().iadd_imm_s(idx, 1);
    store_word(builder, idx1, idx_addr, 0);
    builder.ins().jump(loop_b, &[]);
    state.terminated = true;
    switch_block(builder, state, done_b);
    Ok(())
}

/// Render an unsigned magnitude in `base` into a scratch
/// buffer (digits only, lowercase unless `upper`), return
/// (ptr, len). Scratch is 72 bytes (binary u64 + slack).
fn render_digits(
    builder: &mut FunctionBuilder,
    shared: &Shared,
    state: &mut State,
    mag: Value,
    base: u64,
    upper: bool,
) -> Result<(Value, Value), String> {
    let scratch_ty = Ty::Array(Box::new(Ty::Int(IntTy::new(false, 8))), crate::types::ArrayLen::Const(72));
    let scratch = alloc_local(builder, state, &scratch_ty, shared.model)?;
    let end = builder.ins().iadd_imm_s(scratch, 72);
    let idx_ty = Ty::Int(IntTy::usize());
    let pos_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let val_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    store_word(builder, end, pos_addr, 0);
    store_word(builder, mag, val_addr, 0);
    let loop_b = new_block(builder, state);
    let body_b = new_block(builder, state);
    let done_b = new_block(builder, state);
    builder.ins().jump(loop_b, &[]);
    state.terminated = true;
    switch_block(builder, state, loop_b);
    let val = load_word(builder, val_addr, 0);
    let zero = builder.ins().iconst(types::I64, 0);
    let pos = load_word(builder, pos_addr, 0);
    let at_end = builder.ins().icmp(IntCC::Equal, pos, end);
    let nonzero = builder.ins().icmp(IntCC::NotEqual, val, zero);
    let cont = builder.ins().bor(at_end, nonzero);
    builder.ins().brif(cont, body_b, &[], done_b, &[]);
    state.terminated = true;
    switch_block(builder, state, body_b);
    let base_v = builder.ins().iconst(types::I64, base as i64);
    let digit = builder.ins().urem(val, base_v);
    let next = builder.ins().udiv(val, base_v);
    store_word(builder, next, val_addr, 0);
    let ten = builder.ins().iconst(types::I64, 10);
    let is_alpha = builder.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, digit, ten);
    let digit_lo = builder.ins().iadd_imm_s(digit, b'0' as i64);
    let alpha_base = if upper { b'A' as i64 - 10 } else { b'a' as i64 - 10 };
    let digit_hi = builder.ins().iadd_imm_s(digit, alpha_base);
    let ch = builder.ins().select(is_alpha, digit_hi, digit_lo);
    let pos1 = builder.ins().iadd_imm_s(pos, -1);
    store_word(builder, pos1, pos_addr, 0);
    let ch8 = builder.ins().ireduce(types::I8, ch);
    builder.ins().store(MemFlagsData::trusted(), ch8, pos1, 0);
    builder.ins().jump(loop_b, &[]);
    state.terminated = true;
    switch_block(builder, state, done_b);
    let pos = load_word(builder, pos_addr, 0);
    let len = builder.ins().isub(end, pos);
    let _ = shared;
    Ok((pos, len))
}

/// Width/align padding around a rendered body: `body_len`
/// known, prefix (sign/0x) already counted in `prefix_len`
/// and appended separately by caller between pad phases.
/// Returns (left_pad, right_pad) counts as values.
fn fmt_pads(
    builder: &mut FunctionBuilder,
    spec: &FmtSpec,
    total_len: Value,
    numeric: bool,
) -> (Value, Value, u8) {
    let zero = builder.ins().iconst(types::I64, 0);
    if spec.width == 0 {
        return (zero, zero, b' ');
    }
    let width = builder.ins().iconst(types::I64, spec.width as i64);
    let short = builder.ins().icmp(IntCC::UnsignedLessThan, total_len, width);
    let pad = builder.ins().isub(width, total_len);
    let pad = builder.ins().select(short, pad, zero);
    let align = spec.align.unwrap_or(if numeric { '>' } else { '<' });
    let fill = spec.fill.map(|c| c as u8).unwrap_or(b' ');
    match align {
        '<' => (zero, pad, fill),
        '^' => {
            let half = builder.ins().ushr_imm_s(pad, 1);
            let right = builder.ins().isub(pad, half);
            (half, right, fill)
        }
        _ => (pad, zero, fill),
    }
}

fn format_arg_supported(ty: &Ty, spec: &FmtSpec) -> bool {
    match ty {
        Ty::Str | Ty::String => matches!(spec.ty, '\0' | '?'),
        Ty::Ref(inner) | Ty::RefMut(inner) => match &**inner {
            Ty::Str | Ty::String => matches!(spec.ty, '\0' | '?'),
            Ty::Int(i) => i.bits <= 64,
            Ty::Bool => matches!(spec.ty, '\0' | '?'),
            _ => false,
        },
        Ty::Int(i) => i.bits <= 64,
        Ty::Bool => matches!(spec.ty, '\0' | '?'),
        _ => false,
    }
}

/// Inline format! into String at `out`. Returns false
/// (emitting nothing) when any piece/arg is unsupported.
fn lower_format_inline(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    fmt: &str,
    arg_tys: &[Ty],
    arg_ptrs: &[Value],
    out: Value,
) -> Result<bool, String> {
    let Some(pieces) = parse_format(fmt, arg_tys.len()) else {
        return Ok(false);
    };
    for piece in &pieces {
        if let FmtPiece::Arg(idx, spec) = piece {
            if !format_arg_supported(&arg_tys[*idx], spec) {
                return Ok(false);
            }
        }
    }
    // Empty String header {cap 0, ptr 1, len 0}.
    let zero = builder.ins().iconst(types::I64, 0);
    let one = builder.ins().iconst(types::I64, 1);
    store_word(builder, zero, out, 0);
    store_word(builder, one, out, 8);
    store_word(builder, zero, out, 16);
    for piece in &pieces {
        match piece {
            FmtPiece::Lit(text) => {
                str_append_lit(builder, module, shared, state, out, text)?;
            }
            FmtPiece::Arg(idx, spec) => {
                format_arg_inline(
                    builder, module, shared, state, out, &arg_tys[*idx], arg_ptrs[*idx], spec,
                )?;
            }
        }
    }
    Ok(true)
}

fn format_arg_inline(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    out: Value,
    ty: &Ty,
    ptr: Value,
    spec: &FmtSpec,
) -> Result<(), String> {
    // Unwrap one reference level for value types; Str/String
    // keep their header/fat representation.
    let (ty, ptr) = match ty {
        Ty::Ref(inner) | Ty::RefMut(inner) if matches!(&**inner, Ty::Int(_) | Ty::Bool) => {
            // ptr is the pointee address for thin refs.
            ((**inner).clone(), ptr)
        }
        t => (t.clone(), ptr),
    };
    match &ty {
        Ty::Str | Ty::Ref(_) | Ty::RefMut(_) | Ty::String => {
            // (ptr, len) of the text.
            let (src, len) = match &ty {
                Ty::String => (load_word(builder, ptr, 8), load_word(builder, ptr, 16)),
                Ty::Ref(inner) | Ty::RefMut(inner) if matches!(&**inner, Ty::String) => {
                    (load_word(builder, ptr, 8), load_word(builder, ptr, 16))
                }
                _ => (load_word(builder, ptr, 0), load_word(builder, ptr, 8)),
            };
            if spec.ty == '?' {
                // Debug: quoted with basic escapes. Escaping
                // is bytewise; non-ASCII/control beyond the
                // common escapes pass through (documented
                // divergence from std Debug for exotic text).
                str_append_lit(builder, module, shared, state, out, "\"")?;
                let idx_ty = Ty::Int(IntTy::usize());
                let idx_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
                let zero = builder.ins().iconst(types::I64, 0);
                store_word(builder, zero, idx_addr, 0);
                let loop_b = new_block(builder, state);
                let body_b = new_block(builder, state);
                let esc_b = new_block(builder, state);
                let plain_b = new_block(builder, state);
                let next_b = new_block(builder, state);
                let done_b = new_block(builder, state);
                builder.ins().jump(loop_b, &[]);
                state.terminated = true;
                switch_block(builder, state, loop_b);
                let idx = load_word(builder, idx_addr, 0);
                let cond = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                builder.ins().brif(cond, body_b, &[], done_b, &[]);
                state.terminated = true;
                switch_block(builder, state, body_b);
                let at = builder.ins().iadd(src, idx);
                let byte = builder.ins().load(types::I8, MemFlagsData::trusted(), at, 0);
                let byte64 = builder.ins().uextend(types::I64, byte);
                let is_quote = builder.ins().icmp_imm_s(IntCC::Equal, byte64, b'"' as i64);
                let is_back = builder.ins().icmp_imm_s(IntCC::Equal, byte64, b'\\' as i64);
                let is_nl = builder.ins().icmp_imm_s(IntCC::Equal, byte64, b'\n' as i64);
                let is_cr = builder.ins().icmp_imm_s(IntCC::Equal, byte64, b'\r' as i64);
                let is_tab = builder.ins().icmp_imm_s(IntCC::Equal, byte64, b'\t' as i64);
                let needs = builder.ins().bor(is_quote, is_back);
                let needs = builder.ins().bor(needs, is_nl);
                let needs = builder.ins().bor(needs, is_cr);
                let needs = builder.ins().bor(needs, is_tab);
                builder.ins().brif(needs, esc_b, &[], plain_b, &[]);
                state.terminated = true;
                switch_block(builder, state, esc_b);
                str_append_lit(builder, module, shared, state, out, "\\")?;
                let ch_n = builder.ins().iconst(types::I64, b'n' as i64);
                let ch_r = builder.ins().iconst(types::I64, b'r' as i64);
                let ch_t = builder.ins().iconst(types::I64, b't' as i64);
                let esc_ch = builder.ins().select(is_nl, ch_n, byte64);
                let esc_ch = builder.ins().select(is_cr, ch_r, esc_ch);
                let esc_ch = builder.ins().select(is_tab, ch_t, esc_ch);
                let esc_addr = alloc_local(builder, state, &Ty::Int(IntTy::new(false, 8)), shared.model)?;
                let esc8 = builder.ins().ireduce(types::I8, esc_ch);
                builder.ins().store(MemFlagsData::trusted(), esc8, esc_addr, 0);
                let one = builder.ins().iconst(types::I64, 1);
                str_append(builder, module, shared, state, out, esc_addr, one)?;
                builder.ins().jump(next_b, &[]);
                state.terminated = true;
                switch_block(builder, state, plain_b);
                let one = builder.ins().iconst(types::I64, 1);
                str_append(builder, module, shared, state, out, at, one)?;
                builder.ins().jump(next_b, &[]);
                state.terminated = true;
                switch_block(builder, state, next_b);
                let idx = load_word(builder, idx_addr, 0);
                let idx1 = builder.ins().iadd_imm_s(idx, 1);
                store_word(builder, idx1, idx_addr, 0);
                builder.ins().jump(loop_b, &[]);
                state.terminated = true;
                switch_block(builder, state, done_b);
                str_append_lit(builder, module, shared, state, out, "\"")?;
            } else {
                let (left, right, fill) = fmt_pads(builder, spec, len, false);
                str_append_pad(builder, module, shared, state, out, fill, left)?;
                str_append(builder, module, shared, state, out, src, len)?;
                str_append_pad(builder, module, shared, state, out, fill, right)?;
            }
            Ok(())
        }
        Ty::Bool => {
            let v = builder.ins().load(types::I8, MemFlagsData::trusted(), ptr, 0);
            let is_true = builder.ins().icmp_imm_s(IntCC::NotEqual, v, 0);
            let true_b = new_block(builder, state);
            let false_b = new_block(builder, state);
            let done_b = new_block(builder, state);
            builder.ins().brif(is_true, true_b, &[], false_b, &[]);
            state.terminated = true;
            switch_block(builder, state, true_b);
            str_append_lit(builder, module, shared, state, out, "true")?;
            builder.ins().jump(done_b, &[]);
            state.terminated = true;
            switch_block(builder, state, false_b);
            str_append_lit(builder, module, shared, state, out, "false")?;
            builder.ins().jump(done_b, &[]);
            state.terminated = true;
            switch_block(builder, state, done_b);
            Ok(())
        }
        Ty::Int(it) => {
            // Load and normalize to (negative, magnitude).
            let raw = if it.bits >= 64 {
                builder.ins().load(types::I64, MemFlagsData::trusted(), ptr, 0)
            } else {
                let lty = match it.bits {
                    8 => types::I8,
                    16 => types::I16,
                    _ => types::I32,
                };
                let v = builder.ins().load(lty, MemFlagsData::trusted(), ptr, 0);
                if it.signed {
                    builder.ins().sextend(types::I64, v)
                } else {
                    builder.ins().uextend(types::I64, v)
                }
            };
            let zero = builder.ins().iconst(types::I64, 0);
            let (negative, mag) = if it.signed && matches!(spec.ty, '\0' | '?') {
                let neg = builder.ins().icmp(IntCC::SignedLessThan, raw, zero);
                let negated = builder.ins().ineg(raw);
                let mag = builder.ins().select(neg, negated, raw);
                (neg, mag)
            } else if it.signed {
                // Hex/oct/bin of signed: std renders the
                // two's-complement bit pattern at the type
                // width. Mask raw to width.
                let mag = if it.bits >= 64 {
                    raw
                } else {
                    let mask = builder.ins().iconst(types::I64, (1i64 << it.bits) - 1);
                    builder.ins().band(raw, mask)
                };
                let one = builder.ins().iconst(types::I64, 1);
                let neg = builder.ins().icmp(IntCC::Equal, zero, one);
                (neg, mag)
            } else {
                let one = builder.ins().iconst(types::I64, 1);
                let neg = builder.ins().icmp(IntCC::Equal, zero, one);
                (neg, raw)
            };
            let (base, upper, prefix) = match spec.ty {
                'x' => (16, false, if spec.alt { "0x" } else { "" }),
                'X' => (16, true, if spec.alt { "0X" } else { "" }),
                'o' => (8, false, if spec.alt { "0o" } else { "" }),
                'b' => (2, false, if spec.alt { "0b" } else { "" }),
                _ => (10, false, ""),
            };
            let (digits, dlen) = render_digits(builder, shared, state, mag, base, upper)?;
            // Sign: '-' when negative, '+' when requested.
            let sign_len = {
                let one = builder.ins().iconst(types::I64, 1);
                if spec.plus {
                    one
                } else {
                    builder.ins().select(negative, one, zero)
                }
            };
            let prefix_len = builder.ins().iconst(types::I64, prefix.len() as i64);
            let total = builder.ins().iadd(dlen, sign_len);
            let total = builder.ins().iadd(total, prefix_len);
            let (left, right, fill) = fmt_pads(builder, spec, total, true);
            if spec.zero && spec.align.is_none() {
                // Zero pad goes after sign/prefix.
                str_append_sign(builder, module, shared, state, out, spec, negative)?;
                if !prefix.is_empty() {
                    str_append_lit(builder, module, shared, state, out, prefix)?;
                }
                str_append_pad(builder, module, shared, state, out, b'0', left)?;
                str_append(builder, module, shared, state, out, digits, dlen)?;
            } else {
                str_append_pad(builder, module, shared, state, out, fill, left)?;
                str_append_sign(builder, module, shared, state, out, spec, negative)?;
                if !prefix.is_empty() {
                    str_append_lit(builder, module, shared, state, out, prefix)?;
                }
                str_append(builder, module, shared, state, out, digits, dlen)?;
                str_append_pad(builder, module, shared, state, out, fill, right)?;
            }
            Ok(())
        }
        _ => Err("format_arg_inline: unsupported arg".to_string()),
    }
}

fn str_append_sign(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    out: Value,
    spec: &FmtSpec,
    negative: Value,
) -> Result<(), String> {
    if spec.plus {
        let neg_b = new_block(builder, state);
        let pos_b = new_block(builder, state);
        let done_b = new_block(builder, state);
        builder.ins().brif(negative, neg_b, &[], pos_b, &[]);
        state.terminated = true;
        switch_block(builder, state, neg_b);
        str_append_lit(builder, module, shared, state, out, "-")?;
        builder.ins().jump(done_b, &[]);
        state.terminated = true;
        switch_block(builder, state, pos_b);
        str_append_lit(builder, module, shared, state, out, "+")?;
        builder.ins().jump(done_b, &[]);
        state.terminated = true;
        switch_block(builder, state, done_b);
    } else {
        let neg_b = new_block(builder, state);
        let done_b = new_block(builder, state);
        builder.ins().brif(negative, neg_b, &[], done_b, &[]);
        state.terminated = true;
        switch_block(builder, state, neg_b);
        str_append_lit(builder, module, shared, state, out, "-")?;
        builder.ins().jump(done_b, &[]);
        state.terminated = true;
        switch_block(builder, state, done_b);
    }
    Ok(())
}

fn lower_macro(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    mac: &syn::Macro,
) -> Result<Val, String> {
    let name = mac
        .path
        .segments
        .last()
        .map(|s| s.ident.to_string())
        .unwrap_or_default();
    match name.as_str() {
        "format" => {
            let args: syn::punctuated::Punctuated<syn::Expr, syn::Token![,]> =
                syn::parse::Parser::parse2(
                    syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated,
                    mac.tokens.clone(),
                )
                .map_err(|e| format!("parse format!: {e}"))?;
            let mut it = args.into_iter();
            let fmt_expr = it.next().ok_or("format! needs a format string")?;
            let syn::Expr::Lit(lit) = &fmt_expr else {
                return Err("format! needs a literal format string".to_string());
            };
            let syn::Lit::Str(fmt) = &lit.lit else {
                return Err("format! needs a literal format string".to_string());
            };
            let mut fmt = fmt.value();
            let mut arg_tys = Vec::new();
            let mut arg_ptrs = Vec::new();
            // Captured identifiers: format!("{e:?}") -> positional.
            {
                let mut rewritten = String::new();
                let mut chars = fmt.chars().peekable();
                let mut captured: Vec<String> = Vec::new();
                while let Some(ch) = chars.next() {
                    if ch == '{' {
                        if chars.peek() == Some(&'{') {
                            rewritten.push_str("{{");
                            chars.next();
                            continue;
                        }
                        let mut inner = String::new();
                        for c in chars.by_ref() {
                            if c == '}' {
                                break;
                            }
                            inner.push(c);
                        }
                        let (name, spec) = match inner.split_once(':') {
                            Some((n, sp)) => (n.trim().to_string(), Some(sp.to_string())),
                            None => (inner.trim().to_string(), None),
                        };
                        if !name.is_empty()
                            && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                            && !name.chars().next().unwrap().is_ascii_digit()
                        {
                            captured.push(name);
                            match spec {
                                Some(sp) => rewritten.push_str(&format!("{{:{sp}}}")),
                                None => rewritten.push_str("{}"),
                            }
                        } else {
                            rewritten.push('{');
                            rewritten.push_str(&inner);
                            rewritten.push('}');
                        }
                    } else {
                        rewritten.push(ch);
                    }
                }
                fmt = rewritten;
                if !captured.is_empty() && it.len() > 0 {
                    return Err("format! mixing captured and positional args unsupported".to_string());
                }
                for name in captured {
                    let expr: syn::Expr = syn::parse_str(&name)
                        .map_err(|e| format!("format capture {name}: {e}"))?;
                    let v = lower_expr(builder, module, shared, state, &expr, None)?;
                    arg_tys.push(v.ty.clone());
                    arg_ptrs.push(val_ptr(builder, module, shared, state, &v)?);
                }
            }
            for a in it {
                if matches!(a, syn::Expr::Assign(_)) {
                    return Err("format! named args unsupported".to_string());
                }
                let v = lower_expr(builder, module, shared, state, &a, None)?;
                arg_tys.push(v.ty.clone());
                arg_ptrs.push(val_ptr(builder, module, shared, state, &v)?);
            }
            // Inline format emission (batch 8c) when every
            // piece/arg is supported; else the shim below.
            {
                let out_addr = alloc_local(builder, state, &Ty::String, shared.model)?;
                if lower_format_inline(
                    builder, module, shared, state, &fmt, &arg_tys, &arg_ptrs, out_addr,
                )? {
                    return Ok(Val { ty: Ty::String, kind: ValKind::Addr(out_addr) });
                }
            }
            // Deterministic shim name from fmt + arg types.
            let mut hasher = crate::hash::FastHasher::new();
            hasher.write_str(&fmt);
            for t in &arg_tys {
                hasher.write_str(&t.key());
            }
            let h = hasher.finish();
            let fname = format!("__cl_format_{h:016x}");
            shared.format_shims.entry(fname.clone()).or_insert((fmt, arg_tys));
            let out_addr = alloc_local(builder, state, &Ty::String, shared.model)?;
            arg_ptrs.push(out_addr);
            let params = vec![types::I64; arg_ptrs.len()];
            let _ = call_extern(builder, module, shared, &fname, &params, &[], &arg_ptrs)?;
            Ok(Val { ty: Ty::String, kind: ValKind::Addr(out_addr) })
        }
        "assert" => {
            let args: syn::punctuated::Punctuated<syn::Expr, syn::Token![,]> =
                syn::parse::Parser::parse2(
                    syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated,
                    mac.tokens.clone(),
                )
                .map_err(|e| format!("parse assert!: {e}"))?;
            let mut it = args.into_iter();
            let cond_expr = it.next().ok_or("assert! needs a condition")?;
            let msg_expr = it.next();
            let cond = lower_expr(builder, module, shared, state, &cond_expr, Some(&Ty::Bool))?;
            let cv = load_scalar(builder, &cond)?;
            let msg = match msg_expr {
                Some(syn::Expr::Lit(l)) => match &l.lit {
                    syn::Lit::Str(s) => s.value(),
                    _ => "assertion failed".to_string(),
                },
                Some(_) => "assertion failed".to_string(),
                None => format!("assertion failed: {}", quote::quote!(#cond_expr)),
            };
            let code = alloc_fault(shared, "assert", msg);
            let is_false = builder.ins().icmp_imm_s(IntCC::Equal, cv, 0);
            emit_cond_fault(builder, state, is_false, code);
            Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
        }
        "assert_eq" | "assert_ne" => {
            let args: syn::punctuated::Punctuated<syn::Expr, syn::Token![,]> =
                syn::parse::Parser::parse2(
                    syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated,
                    mac.tokens.clone(),
                )
                .map_err(|e| format!("parse {name}!: {e}"))?;
            let mut it = args.into_iter();
            let left = it.next().ok_or("assert_eq! needs two operands")?;
            let right = it.next().ok_or("assert_eq! needs two operands")?;
            let msg_expr = it.next();
            let eq_expr = syn::Expr::Binary(syn::ExprBinary {
                attrs: Vec::new(),
                left: Box::new(left.clone()),
                op: if name == "assert_eq" {
                    syn::BinOp::Eq(Default::default())
                } else {
                    syn::BinOp::Ne(Default::default())
                },
                right: Box::new(right.clone()),
            });
            let cond = lower_expr(builder, module, shared, state, &eq_expr, Some(&Ty::Bool))?;
            let cv = load_scalar(builder, &cond)?;
            let msg = match msg_expr {
                Some(syn::Expr::Lit(l)) => match &l.lit {
                    syn::Lit::Str(s) => s.value(),
                    _ => format!("assertion failed: {name}!"),
                },
                Some(_) => format!("assertion failed: {name}!"),
                None => format!(
                    "assertion failed: {} {} {}",
                    quote::quote!(#left),
                    if name == "assert_eq" { "==" } else { "!=" },
                    quote::quote!(#right)
                ),
            };
            let code = alloc_fault(shared, "assert", msg);
            let is_false = builder.ins().icmp_imm_s(IntCC::Equal, cv, 0);
            emit_cond_fault(builder, state, is_false, code);
            Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
        }
        "panic" => {
            let msg = match syn::parse2::<syn::LitStr>(mac.tokens.clone()) {
                Ok(s) => s.value(),
                Err(_) => "explicit panic".to_string(),
            };
            let code = alloc_fault(shared, "assert", msg);
            let fault_block = new_block(builder, state);
            let after_block = new_block(builder, state);
            builder.ins().jump(fault_block, &[]);
            state.terminated = true;
            switch_block(builder, state, fault_block);
            let c = builder.ins().iconst(types::I32, code as i64);
            builder.ins().return_(&[c]);
            state.terminated = true;
            switch_block(builder, state, after_block);
            Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
        }
        "const_lit" => {
            let expr: syn::Expr = syn::parse2(mac.tokens.clone())
                .map_err(|e| format!("parse const_lit!: {e}"))?;
            let (v, ty) = eval_const_expr(&expr, &state.const_values, &state.const_types, None)?;
            let cty = cl_type(&ty)?;
            let val = builder.ins().iconst(cty, v as i64);
            Ok(Val { ty, kind: ValKind::Scalar(val) })
        }
        "ghost" => {
            // ghost!(self.hist += 1): compile the inner statement/expression.
            let expr: syn::Expr = syn::parse2(mac.tokens.clone())
                .map_err(|e| format!("parse ghost!: {e}"))?;
            lower_expr(builder, module, shared, state, &expr, None)
        }
        _ => Err(format!("unsupported macro `{name}!`")),
    }
}

fn collect_iter_chain<'a>(
    expr: &'a syn::Expr,
    ops: &mut Vec<&'a syn::ExprMethodCall>,
) -> Result<&'a syn::Expr, String> {
    if let syn::Expr::MethodCall(mc) = expr {
        let name = mc.method.to_string();
        if matches!(name.as_str(), "iter" | "copied" | "map" | "drain") {
            let base = collect_iter_chain(&mc.receiver, ops)?;
            ops.push(mc);
            return Ok(base);
        }
    }
    Ok(expr)
}

fn collect_pat_names(pat: &syn::Pat, out: &mut FastSet<String>) {
    match pat {
        syn::Pat::Ident(pi) => {
            out.insert(pi.ident.to_string());
            if let Some((_, sub)) = &pi.subpat {
                collect_pat_names(sub, out);
            }
        }
        syn::Pat::Reference(pr) => collect_pat_names(&pr.pat, out),
        syn::Pat::Tuple(tp) => {
            for e in &tp.elems {
                collect_pat_names(e, out);
            }
        }
        syn::Pat::Type(pt) => collect_pat_names(&pt.pat, out),
        syn::Pat::TupleStruct(ts) => {
            for e in &ts.elems {
                collect_pat_names(e, out);
            }
        }
        syn::Pat::Struct(ps) => {
            for f in &ps.fields {
                collect_pat_names(&f.pat, out);
            }
        }
        syn::Pat::Or(po) => {
            for c in &po.cases {
                collect_pat_names(c, out);
            }
        }
        _ => {}
    }
}

struct FreeVarCollector {
    names: Vec<String>,
    bound: FastSet<String>,
}

impl<'ast> Visit<'ast> for FreeVarCollector {
    fn visit_expr_path(&mut self, p: &'ast syn::ExprPath) {
        if p.qself.is_none() && p.path.segments.len() == 1 {
            let n = p.path.segments[0].ident.to_string();
            if !self.bound.contains(&n) && !self.names.contains(&n) {
                self.names.push(n);
            }
        }
        syn::visit::visit_expr_path(self, p);
    }
}

fn bind_closure_pattern(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    pat: &syn::Pat,
    ty: &Ty,
    addr: Value,
) -> Result<(), String> {
    // Same binding rules as match/let patterns, including
    // reference dereference (`|(i, &(_, rc))|` over
    // `(usize, &(Resp, u64))`).
    bind_pat_at(builder, module, shared, state, pat, ty, addr)
}

fn compile_closure_fn(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    outer: &State,
    closure: &syn::ExprClosure,
    arg_tys: &[Ty],
    ret_ty: &Ty,
    captures: &[(String, Ty, usize)],
) -> Result<FuncId, String> {
    compile_closure_fn_predeclared(builder, module, shared, outer, closure, arg_tys, ret_ty, captures, None)
}

/// As `compile_closure_fn`, but with a FuncId declared up front
/// (inner `fn` items, which may call themselves/each other).
#[allow(clippy::too_many_arguments)]
fn compile_closure_fn_predeclared(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    outer: &State,
    closure: &syn::ExprClosure,
    arg_tys: &[Ty],
    ret_ty: &Ty,
    captures: &[(String, Ty, usize)],
    predeclared: Option<(FuncId, String)>,
) -> Result<FuncId, String> {
    let mut params: Vec<Type> = vec![types::I64]; // ctx
    params.extend(vec![types::I64; arg_tys.len()]);
    params.push(types::I64); // out_ptr
    let sig = sysv_sig(&params, &[types::I32]);
    let (fid, name) = match predeclared {
        Some((fid, name)) => (fid, name),
        None => {
            let name = format!("__cl_closure_{}", shared.closure_counter);
            shared.closure_counter += 1;
            let fid = module
                .declare_function(&name, Linkage::Local, &sig)
                .map_err(|e| format!("declare {name}: {e}"))?;
            shared.local_decls.push((fid.as_u32(), name.clone()));
            (fid, name)
        }
    };
    let mut ctx = module.make_context();
    ctx.func.signature = sig.clone();
    ctx.func.name = cranelift_codegen::ir::UserFuncName::user(0, fid.as_u32());
    let mut fctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    let entry_params = b.block_params(entry).to_vec();
    let ctx_ptr = entry_params[0];
    let arg_ptrs = entry_params[1..1 + arg_tys.len()].to_vec();
    let out_ptr = entry_params[1 + arg_tys.len()];
    let stack_slot = b.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        stack_size() as u32,
        4,
    ));
    let max_locals = stack_size() / LOCAL_STRIDE;
    let mut local_addrs = Vec::with_capacity(max_locals);
    for i in 0..max_locals {
        local_addrs.push(
            b.ins()
                .stack_addr(types::I64, stack_slot, (i * LOCAL_STRIDE) as i32),
        );
    }
    let zero_self = b.ins().iconst(types::I64, 0);
    let mut cstate = State {
        comp_name: outer.comp_name.clone(),
        module_path: outer.module_path.clone(),
        action_name: name.clone(),
        self_ptr: zero_self,
        out_ptr,
        desc: outer.desc,
        ret_ty: ret_ty.clone(),
        local_addrs,
        next_local_idx: 0,
        peak_local_idx: 0,
        dest_hint: None,
        scopes: vec![FastMap::default()],
        blocks: vec![entry],
        terminated: false,
        const_values: outer.const_values.clone(),
        const_types: outer.const_types.clone(),
        pattern_consts: outer.pattern_consts.clone(),
        const_scope: outer.const_scope.clone(),
        name_map: outer.name_map.clone(),
        const_module_path: outer.const_module_path.clone(),
        type_subst: outer.type_subst.clone(),
        local_aliases: outer.local_aliases.clone(),
        impl_type: outer.impl_type.clone(),
        drain_iters: vec![FastMap::default()],
        inner_fns: outer.inner_fns.clone(),
        loops: Vec::new(),
        temp_guards: Vec::new(),
        scope_guards: vec![Vec::new()],
    };
    for (name, ty, off) in captures {
        let val = b
            .ins()
            .load(types::I64, MemFlagsData::trusted(), ctx_ptr, *off as i32);
        if name == "__cl_desc" {
            cstate.desc = val;
            continue;
        }
        cstate.bind(name.clone(), Local { ty: ty.clone(), addr: val });
    }
    for (i, pat) in closure.inputs.iter().enumerate() {
        bind_closure_pattern(&mut b, module, shared, &mut cstate, pat, &arg_tys[i], arg_ptrs[i])?;
    }
    if !ret_ty.is_unit() {
        cstate.dest_hint = Some((ret_ty.clone(), out_ptr));
    }
    let body_val = lower_expr(&mut b, module, shared, &mut cstate, &closure.body, Some(ret_ty))?;
    cstate.dest_hint = None;
    if !cstate.terminated {
        if !ret_ty.is_unit() {
            store_value_state(&mut b, module, shared, &mut cstate, &body_val, out_ptr)?;
        }
        let zero = b.ins().iconst(types::I32, 0);
        b.ins().return_(&[zero]);
        cstate.terminated = true;
    }
    for blk in &cstate.blocks {
        b.seal_block(*blk);
    }
    b.finalize(module.target_config());
    if !capture_fn(&name, &ctx.func, shared) {
        if let Err(e) = module.define_function(fid, &mut ctx) {
            return Err(format!("define {name}: {e:?}"));
        }
    }
    let _ = builder;
    Ok(fid)
}

fn compile_closure_with_captures(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    closure: &syn::ExprClosure,
    arg_tys: &[Ty],
    ret_ty: &Ty,
) -> Result<(FuncId, Value), String> {
    let mut bound = FastSet::default();
    for p in &closure.inputs {
        collect_pat_names(p, &mut bound);
    }
    let mut collector = FreeVarCollector { names: Vec::new(), bound };
    collector.visit_expr(&closure.body);
    let mut captures: Vec<(String, Ty, Value)> = Vec::new();
    for name in collector.names {
        if name == "self" {
            captures.push((name, Ty::Struct(state.comp_name.clone()), state.self_ptr));
        } else if let Some(local) = state.lookup(&name) {
            captures.push((name, local.ty, local.addr));
        }
    }
    let ctx_ty = Ty::Array(
        Box::new(Ty::Int(IntTy::new(false, 64))),
        ArrayLen::Const(captures.len() + 1),
    );
    let ctx_addr = alloc_local(builder, state, &ctx_ty, shared.model)?;
    builder
        .ins()
        .store(MemFlagsData::trusted(), state.desc, ctx_addr, 0);
    for (i, (_, _, addr)) in captures.iter().enumerate() {
        builder
            .ins()
            .store(MemFlagsData::trusted(), *addr, ctx_addr, ((i + 1) * 8) as i32);
    }
    let mut cap_meta: Vec<(String, Ty, usize)> =
        vec![("__cl_desc".to_string(), Ty::Unknown, 0)];
    for (i, (n, t, _)) in captures.iter().enumerate() {
        cap_meta.push((n.clone(), t.clone(), (i + 1) * 8));
    }
    let fid = compile_closure_fn(
        builder,
        module,
        shared,
        state,
        closure,
        arg_tys,
        ret_ty,
        &cap_meta,
    )?;
    Ok((fid, ctx_addr))
}

fn apply_closure(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    closure: &syn::ExprClosure,
    args: &[Val],
    expected: Option<&Ty>,
) -> Result<Val, String> {
    if closure.inputs.len() != args.len() {
        return Err("closure arity mismatch".to_string());
    }
    state.push_scope();
    for (pat, val) in closure.inputs.iter().zip(args.iter()) {
        let addr = alloc_local(builder, state, &val.ty, shared.model)?;
        store_value_state(builder, module, shared, state, val, addr)?;
        bind_closure_pattern(builder, module, shared, state, pat, &val.ty, addr)?;
    }
    let res = lower_expr(builder, module, shared, state, &closure.body, expected);
    state.pop_scope();
    res
}

fn lower_iter_fold(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    m: &syn::ExprMethodCall,
    method: &str,
) -> Result<Val, String> {
    let mut ops: Vec<&syn::ExprMethodCall> = Vec::new();
    let base_expr = collect_iter_chain(&m.receiver, &mut ops)?;
    let base = lower_expr(builder, module, shared, state, base_expr, None)?;
    let (base_addr, base_ty) = match &base.kind {
        ValKind::Addr(a) => {
            let ty = match &base.ty {
                Ty::Ref(inner) | Ty::RefMut(inner) => (**inner).clone(),
                t => t.clone(),
            };
            (*a, ty)
        }
        _ => return Err("iterator base must be an address".to_string()),
    };
    let mut map_closure: Option<&syn::ExprClosure> = None;
    let mut drain = false;
    for op in &ops {
        match op.method.to_string().as_str() {
            "iter" | "copied" => {}
            "drain" => drain = true,
            "map" => {
                if op.args.len() != 1 {
                    return Err("map expects one closure".to_string());
                }
                match &op.args[0] {
                    syn::Expr::Closure(c) => map_closure = Some(c),
                    _ => return Err("map expects a closure".to_string()),
                }
            }
            other => return Err(format!("unsupported iterator method `{other}`")),
        }
    }
    if drain {
        let di = lower_drain_iter_from_val(builder, module, shared, state, &base)?;
        let end_v = builder
            .ins()
            .load(types::I64, MemFlagsData::trusted(), di.end_addr, 0);
        return lower_iter_fold_loop(
            builder,
            module,
            shared,
            state,
            m,
            method,
            di.arr_addr,
            di.elem_ty,
            end_v,
            map_closure,
        );
    }
    let (elem_ty, len_val): (Ty, Value) = match &base_ty {
        Ty::Array(elem, len) => {
            let n = match len {
                ArrayLen::Const(n) => *n,
                ArrayLen::Param(_) => {
                    let key = format!("ty.{}.len", base_ty.key());
                    let v = load_layout(builder, shared, state, &key)?;
                    return lower_iter_fold_loop(
                        builder, module, shared, state, m, method, base_addr, (**elem).clone(),
                        v, map_closure,
                    );
                }
            };
            let v = builder.ins().iconst(types::I64, n as i64);
            ((**elem).clone(), v)
        }
        Ty::PendingBatch(elem, batch_len) => {
            let len = batch_len_value(
                builder, shared, state, &base_ty, elem, batch_len, base_addr,
            )?;
            ((**elem).clone(), len)
        }
        _ => return Err(format!("unsupported iterator base type {}", base_ty.key())),
    };
    lower_iter_fold_loop(
        builder, module, shared, state, m, method, base_addr, elem_ty, len_val, map_closure,
    )
}

fn lower_iter_fold_loop(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    m: &syn::ExprMethodCall,
    method: &str,
    base_addr: Value,
    elem_ty: Ty,
    len_val: Value,
    map_closure: Option<&syn::ExprClosure>,
) -> Result<Val, String> {
    if method == "count" {
        return Ok(Val { ty: Ty::Int(IntTy::usize()), kind: ValKind::Scalar(len_val) });
    }
    if m.args.len() != 2 {
        return Err("fold expects init and closure".to_string());
    }
    let init = lower_expr(builder, module, shared, state, &m.args[0], None)?;
    let fold_closure = match &m.args[1] {
        syn::Expr::Closure(c) => c,
        _ => return Err("fold expects a closure".to_string()),
    };
    let acc_ty = init.ty.clone();
    let acc_addr = alloc_local(builder, state, &acc_ty, shared.model)?;
    store_value_state(builder, module, shared, state, &init, acc_addr)?;
    let idx_ty = Ty::Int(IntTy::usize());
    let idx_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let end_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let zero = builder.ins().iconst(types::I64, 0);
    builder.ins().store(MemFlagsData::trusted(), zero, idx_addr, 0);
    builder.ins().store(MemFlagsData::trusted(), len_val, end_addr, 0);
    let header = new_block(builder, state);
    let body = new_block(builder, state);
    let step = new_block(builder, state);
    let exit = new_block(builder, state);
    builder.ins().jump(header, &[]);
    state.terminated = true;
    switch_block(builder, state, header);
    let idx_v = builder
        .ins()
        .load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
    let end_v = builder
        .ins()
        .load(types::I64, MemFlagsData::trusted(), end_addr, 0);
    let cond = builder.ins().icmp(IntCC::UnsignedLessThan, idx_v, end_v);
    builder.ins().brif(cond, body, &[], exit, &[]);
    state.terminated = true;
    switch_block(builder, state, body);
    state.loops.push(LoopCtx {
        break_block: exit,
        continue_block: step,
    });
    // Entries are contiguous at base_addr (array or batch).
    let eaddr = {
        let esize = size_of_ty(builder, shared, state, &elem_ty)?;
        let off = builder.ins().imul(idx_v, esize);
        builder.ins().iadd(base_addr, off)
    };
    let elem_val = if elem_ty.is_scalar() {
        let v = builder
            .ins()
            .load(cl_type(&elem_ty)?, MemFlagsData::trusted(), eaddr, 0);
        Val { ty: elem_ty.clone(), kind: ValKind::Scalar(v) }
    } else {
        Val { ty: elem_ty.clone(), kind: ValKind::Addr(eaddr) }
    };
    let elem_val = if let Some(c) = map_closure {
        apply_closure(builder, module, shared, state, c, &[elem_val], None)?
    } else {
        elem_val
    };
    let acc_val = if acc_ty.is_scalar() {
        let v = builder
            .ins()
            .load(cl_type(&acc_ty)?, MemFlagsData::trusted(), acc_addr, 0);
        Val { ty: acc_ty.clone(), kind: ValKind::Scalar(v) }
    } else {
        Val { ty: acc_ty.clone(), kind: ValKind::Addr(acc_addr) }
    };
    let next_acc = apply_closure(
        builder,
        module,
        shared,
        state,
        fold_closure,
        &[acc_val, elem_val],
        Some(&acc_ty),
    )?;
    store_value_state(builder, module, shared, state, &next_acc, acc_addr)?;
    state.loops.pop();
    if !state.terminated {
        builder.ins().jump(step, &[]);
        state.terminated = true;
    }
    switch_block(builder, state, step);
    let cur = builder
        .ins()
        .load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
    let next = builder.ins().iadd_imm_s(cur, 1);
    builder.ins().store(MemFlagsData::trusted(), next, idx_addr, 0);
    builder.ins().jump(header, &[]);
    state.terminated = true;
    switch_block(builder, state, exit);
    let out = if acc_ty.is_scalar() {
        let v = builder
            .ins()
            .load(cl_type(&acc_ty)?, MemFlagsData::trusted(), acc_addr, 0);
        Val { ty: acc_ty, kind: ValKind::Scalar(v) }
    } else {
        Val { ty: acc_ty, kind: ValKind::Addr(acc_addr) }
    };
    Ok(out)
}

fn lower_while(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    w: &syn::ExprWhile,
) -> Result<Val, String> {
    if let syn::Expr::Let(le) = &*w.cond {
        // while let PAT = EXPR { BODY }
        //   => loop { match EXPR { PAT => BODY, _ => break } }
        let pat = &le.pat;
        let expr = &le.expr;
        let body = &w.body;
        let loop_expr: syn::ExprLoop = syn::parse_quote! {
            loop {
                match #expr {
                    #pat => #body,
                    _ => break,
                }
            }
        };
        return lower_loop(builder, module, shared, state, &loop_expr);
    }
    let header = new_block(builder, state);
    let body = new_block(builder, state);
    let exit = new_block(builder, state);
    builder.ins().jump(header, &[]);
    state.terminated = true;
    switch_block(builder, state, header);
    let cond = lower_expr(builder, module, shared, state, &w.cond, Some(&Ty::Bool))?;
    let cv = load_scalar(builder, &cond)?;
    builder.ins().brif(cv, body, &[], exit, &[]);
    state.terminated = true;
    switch_block(builder, state, body);
    state.loops.push(LoopCtx {
        break_block: exit,
        continue_block: header,
    });
    let _ = lower_block(builder, module, shared, state, &w.body, None)?;
    state.loops.pop();
    if !state.terminated {
        builder.ins().jump(header, &[]);
        state.terminated = true;
    }
    switch_block(builder, state, exit);
    Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
}

fn lower_loop(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    l: &syn::ExprLoop,
) -> Result<Val, String> {
    let body = new_block(builder, state);
    let exit = new_block(builder, state);
    builder.ins().jump(body, &[]);
    state.terminated = true;
    switch_block(builder, state, body);
    state.loops.push(LoopCtx {
        break_block: exit,
        continue_block: body,
    });
    let _ = lower_block(builder, module, shared, state, &l.body, None)?;
    state.loops.pop();
    if !state.terminated {
        builder.ins().jump(body, &[]);
        state.terminated = true;
    }
    switch_block(builder, state, exit);
    Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
}

fn lower_drain_iter_from_val(
    builder: &mut FunctionBuilder,
    _module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    recv: &Val,
) -> Result<DrainIter, String> {
    let recv_addr = match &recv.kind {
        ValKind::Addr(a) => *a,
        _ => return Err("PendingBatch::drain receiver must be an address".to_string()),
    };
    let recv_ty = match &recv.ty {
        Ty::Ref(inner) | Ty::RefMut(inner) => (**inner).clone(),
        t => t.clone(),
    };
    let Ty::PendingBatch(elem, len) = &recv_ty else {
        return Err("drain() is only supported on PendingBatch".to_string());
    };
    let elem = (**elem).clone();
    let n = len
        .const_val()
        .ok_or_else(|| "PendingBatch::drain requires a concrete capacity".to_string())?;
    let arr_ty = Ty::Array(Box::new(elem.clone()), ArrayLen::Const(n));
    let arr_addr = alloc_local(builder, state, &arr_ty, shared.model)?;
    let drain_len = batch_drain_inline(
        builder, shared, state, &recv_ty, &elem, len, recv_addr, arr_addr,
    )?;
    let idx_ty = Ty::Int(IntTy::usize());
    let idx_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let end_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let zero = builder.ins().iconst(types::I64, 0);
    builder.ins().store(MemFlagsData::trusted(), zero, idx_addr, 0);
    builder.ins().store(MemFlagsData::trusted(), drain_len, end_addr, 0);
    Ok(DrainIter {
        arr_addr,
        idx_addr,
        end_addr,
        elem_ty: elem,
    })
}

fn lower_drain_iter_expr(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    expr: &syn::Expr,
) -> Result<DrainIter, String> {
    let recv = lower_expr(builder, module, shared, state, expr, None)?;
    lower_drain_iter_from_val(builder, module, shared, state, &recv)
}

fn lower_for_seq(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    f: &syn::ExprForLoop,
) -> Result<Option<Val>, String> {
    // Unwrap iterator adapters: enumerate / rev / iter / into_iter /
    // copied / cloned, and a leading reference.
    let mut enumerate = false;
    let mut rev = false;
    let mut saw_borrow_iter = false;
    let mut saw_into_iter = false;
    let mut expr: &syn::Expr = &f.expr;
    loop {
        match expr {
            syn::Expr::MethodCall(mc) if mc.args.is_empty() => {
                match mc.method.to_string().as_str() {
                    "enumerate" => enumerate = true,
                    "rev" => rev = true,
                    "iter" | "iter_mut" | "copied" | "cloned" => saw_borrow_iter = true,
                    "into_iter" => saw_into_iter = true,
                    _ => break,
                }
                expr = &mc.receiver;
            }
            syn::Expr::Reference(r) => expr = &r.expr,
            syn::Expr::Paren(p) => expr = &p.expr,
            syn::Expr::Group(g) => expr = &g.expr,
            _ => break,
        }
    }
    if matches!(expr, syn::Expr::Range(_)) {
        return Ok(None);
    }
    // Only handle bases whose type we can determine statically;
    // otherwise let the caller produce the honest fallback error.
    let Some(base_ty) = infer_expr_ty(shared, state, expr) else {
        return Ok(None);
    };
    let inner_ty = match &base_ty {
        Ty::Ref(i) | Ty::RefMut(i) => (**i).clone(),
        t => t.clone(),
    };
    let elem = match &inner_ty {
        Ty::Vec(e) | Ty::Slice(e) | Ty::Array(e, _) => (**e).clone(),
        // PendingBatch::iter() borrows the contiguous entry
        // array; a bare/into_iter batch would consume it,
        // which this loop does not model, so only the
        // borrowing form is handled.
        Ty::PendingBatch(e, _) if saw_borrow_iter && !saw_into_iter => (**e).clone(),
        _ => return Ok(None),
    };
    // Slice-range base: `&arr[..n]` / `arr[a..b]`.
    if let syn::Expr::Index(ix) = expr {
        if let syn::Expr::Range(range) = &*ix.index {
            let (arr_addr, arr_ty) = lower_place(builder, module, shared, state, &ix.expr)?;
            let arr_inner = match &arr_ty {
                Ty::Ref(i) | Ty::RefMut(i) => (**i).clone(),
                t => t.clone(),
            };
            let (arr_data, arr_len) = match &arr_inner {
                Ty::Array(_, len) => {
                    let len_v = match len {
                        ArrayLen::Const(n) => builder.ins().iconst(types::I64, *n as i64),
                        ArrayLen::Param(_) => {
                            let key = format!("ty.{}.len", arr_inner.key());
                            load_layout(builder, shared, state, &key)?
                        }
                    };
                    (arr_addr, len_v)
                }
                Ty::Vec(_) => {
                    let len = vec_len_value(builder, arr_addr);
                    let data = vec_data_value(builder, arr_addr);
                    (data, len)
                }
                Ty::Slice(_) => {
                    let data = builder.ins().load(types::I64, MemFlagsData::trusted(), arr_addr, 0);
                    let len = builder.ins().load(types::I64, MemFlagsData::trusted(), arr_addr, 8);
                    (data, len)
                }
                _ => return Ok(None),
            };
            let idx_ty = Ty::Int(IntTy::usize());
            let start_v = match &range.start {
                Some(e) => {
                    let v = lower_expr(builder, module, shared, state, e, Some(&idx_ty))?;
                    index_i64(builder, &v)?
                }
                None => builder.ins().iconst(types::I64, 0),
            };
            let end_v = match &range.end {
                Some(e) => {
                    let v = lower_expr(builder, module, shared, state, e, Some(&idx_ty))?;
                    index_i64(builder, &v)?
                }
                None => arr_len,
            };
            let esize = size_of_ty(builder, shared, state, &elem)?;
            let off = builder.ins().imul(start_v, esize);
            let data_ptr = builder.ins().iadd(arr_data, off);
            let len_v = builder.ins().isub(end_v, start_v);
            return lower_for_seq_loop(builder, module, shared, state, f, data_ptr, len_v, &elem, enumerate, rev);
        }
    }
    let base = lower_expr(builder, module, shared, state, expr, None)?;
    let base_addr = match &base.kind {
        ValKind::Addr(a) => *a,
        _ => return Ok(None),
    };
    let (data_ptr, len_v) = match &inner_ty {
        Ty::Slice(_) => {
            // Fat pointer storage: [data, len]. If base was a
            // reference local, base_addr is its storage; if it was
            // a slice-range reference, same layout.
            let data = builder.ins().load(types::I64, MemFlagsData::trusted(), base_addr, 0);
            let len = builder.ins().load(types::I64, MemFlagsData::trusted(), base_addr, 8);
            (data, len)
        }
        Ty::Vec(_) => {
            let len = vec_len_value(builder, base_addr);
            let data = vec_data_value(builder, base_addr);
            (data, len)
        }
        Ty::Array(_, len) => {
            let len_v = match len {
                ArrayLen::Const(n) => builder.ins().iconst(types::I64, *n as i64),
                ArrayLen::Param(_) => {
                    let key = format!("ty.{}.len", inner_ty.key());
                    load_layout(builder, shared, state, &key)?
                }
            };
            (base_addr, len_v)
        }
        Ty::PendingBatch(elem, batch_len) => {
            // Entry storage is contiguous at base_addr
            // (as_slice), so the sequence loop can walk
            // entry(0)..entry(len). The borrow checker
            // guarantees the batch is not mutated while
            // iter() is live.
            let len = batch_len_value(
                builder, shared, state, &inner_ty, elem, batch_len, base_addr,
            )?;
            (base_addr, len)
        }
        _ => unreachable!(),
    };
    lower_for_seq_loop(builder, module, shared, state, f, data_ptr, len_v, &elem, enumerate, rev)
}

fn lower_for_seq_loop(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    f: &syn::ExprForLoop,
    data_ptr: Value,
    len_v: Value,
    elem: &Ty,
    enumerate: bool,
    rev: bool,
) -> Result<Option<Val>, String> {
    let idx_ty = Ty::Int(IntTy::usize());
    let idx_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let end_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let data_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let zero = builder.ins().iconst(types::I64, 0);
    builder.ins().store(MemFlagsData::trusted(), zero, idx_addr, 0);
    builder.ins().store(MemFlagsData::trusted(), len_v, end_addr, 0);
    builder.ins().store(MemFlagsData::trusted(), data_ptr, data_addr, 0);
    let header = new_block(builder, state);
    let body = new_block(builder, state);
    let step = new_block(builder, state);
    let exit = new_block(builder, state);
    builder.ins().jump(header, &[]);
    state.terminated = true;
    switch_block(builder, state, header);
    let idx_v = builder.ins().load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
    let end_cur = builder.ins().load(types::I64, MemFlagsData::trusted(), end_addr, 0);
    let cond = builder.ins().icmp(IntCC::UnsignedLessThan, idx_v, end_cur);
    builder.ins().brif(cond, body, &[], exit, &[]);
    state.terminated = true;
    switch_block(builder, state, body);
    state.loops.push(LoopCtx { break_block: exit, continue_block: step });
    let elem_idx = if rev {
        let last = builder.ins().iadd_imm_s(end_cur, -1);
        builder.ins().isub(last, idx_v)
    } else {
        idx_v
    };
    let data_cur = builder.ins().load(types::I64, MemFlagsData::trusted(), data_addr, 0);
    let esize = size_of_ty(builder, shared, state, elem)?;
    let off = builder.ins().imul(elem_idx, esize);
    let eaddr = builder.ins().iadd(data_cur, off);
    state.push_scope();
    if enumerate {
        // Materialize (idx, elem) tuple for pattern binding.
        let tuple_ty = Ty::Tuple(vec![idx_ty.clone(), elem.clone()]);
        let tuple_addr = alloc_local(builder, state, &tuple_ty, shared.model)?;
        let offsets = tuple_offsets_dynamic(builder, shared, state, &[idx_ty.clone(), elem.clone()])?;
        let iaddr = builder.ins().iadd(tuple_addr, offsets[0]);
        builder.ins().store(MemFlagsData::trusted(), idx_v, iaddr, 0);
        let elen = size_of_ty(builder, shared, state, elem)?;
        let edst = builder.ins().iadd(tuple_addr, offsets[1]);
        emit_copy(builder, state, edst, eaddr, elen)?;
        bind_pat_at(builder, module, shared, state, &f.pat, &tuple_ty, tuple_addr)?;
    } else {
        bind_pat_at(builder, module, shared, state, &f.pat, elem, eaddr)?;
    }
    let _ = lower_block(builder, module, shared, state, &f.body, None)?;
    state.pop_scope();
    state.loops.pop();
    if !state.terminated {
        builder.ins().jump(step, &[]);
        state.terminated = true;
    }
    switch_block(builder, state, step);
    let cur = builder.ins().load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
    let next = builder.ins().iadd_imm_s(cur, 1);
    builder.ins().store(MemFlagsData::trusted(), next, idx_addr, 0);
    builder.ins().jump(header, &[]);
    state.terminated = true;
    switch_block(builder, state, exit);
    Ok(Some(Val { ty: Ty::Unit, kind: ValKind::Unit }))
}

fn lower_for(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    f: &syn::ExprForLoop,
) -> Result<Val, String> {
    if let Some(v) = lower_for_seq(builder, module, shared, state, f)? {
        return Ok(v);
    }
    if let syn::Expr::MethodCall(mc) = &*f.expr {
        if mc.method == "drain" && mc.args.is_empty() {
            let di = lower_drain_iter_expr(builder, module, shared, state, &mc.receiver)?;
            let arr_addr = di.arr_addr;
            let idx_addr = di.idx_addr;
            let end_addr = di.end_addr;
            let elem = di.elem_ty;
            let header = new_block(builder, state);
            let body = new_block(builder, state);
            let step = new_block(builder, state);
            let exit = new_block(builder, state);
            builder.ins().jump(header, &[]);
            state.terminated = true;
            switch_block(builder, state, header);
            let idx_v = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
            let end_v = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), end_addr, 0);
            let cond = builder.ins().icmp(IntCC::UnsignedLessThan, idx_v, end_v);
            builder.ins().brif(cond, body, &[], exit, &[]);
            state.terminated = true;
            switch_block(builder, state, body);
            state.loops.push(LoopCtx {
                break_block: exit,
                continue_block: step,
            });
            let esize = size_of_ty(builder, shared, state, &elem)?;
            let off = builder.ins().imul(idx_v, esize);
            let eaddr = builder.ins().iadd(arr_addr, off);
            state.push_scope();
            bind_pat_at(builder, module, shared, state, &f.pat, &elem, eaddr)?;
            let _ = lower_block(builder, module, shared, state, &f.body, None)?;
            state.pop_scope();
            state.loops.pop();
            if !state.terminated {
                builder.ins().jump(step, &[]);
                state.terminated = true;
            }
            switch_block(builder, state, step);
            let cur = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
            let next = builder.ins().iadd_imm_s(cur, 1);
            builder.ins().store(MemFlagsData::trusted(), next, idx_addr, 0);
            builder.ins().jump(header, &[]);
            state.terminated = true;
            switch_block(builder, state, exit);
            return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
        }
    }
    if let syn::Expr::MethodCall(mc) = &*f.expr {
        if mc.method == "as_slice" && mc.args.is_empty() {
            let arr_val = lower_expr(builder, module, shared, state, &f.expr, None)?;
            let elem = match &arr_val.ty {
                Ty::Ref(inner) | Ty::RefMut(inner) => match inner.as_ref() {
                    Ty::Slice(e) => (**e).clone(),
                    _ => return Err(format!("as_slice for-loop on non-slice {}", arr_val.ty.key())),
                },
                _ => return Err(format!("as_slice for-loop on non-slice {}", arr_val.ty.key())),
            };
            let fat_addr = match &arr_val.kind {
                ValKind::Addr(a) => *a,
                _ => return Err("as_slice for-loop receiver must be an address".to_string()),
            };
            let arr_addr = builder.ins().load(types::I64, MemFlagsData::trusted(), fat_addr, 0);
            let idx_ty = Ty::Int(IntTy::usize());
            let idx_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
            let end_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
            let zero = builder.ins().iconst(types::I64, 0);
            let end_v = builder.ins().load(types::I64, MemFlagsData::trusted(), fat_addr, 8);
            builder.ins().store(MemFlagsData::trusted(), zero, idx_addr, 0);
            builder.ins().store(MemFlagsData::trusted(), end_v, end_addr, 0);
            let header = new_block(builder, state);
            let body = new_block(builder, state);
            let step = new_block(builder, state);
            let exit = new_block(builder, state);
            builder.ins().jump(header, &[]);
            state.terminated = true;
            switch_block(builder, state, header);
            let idx_v = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
            let end_cur = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), end_addr, 0);
            let cond = builder.ins().icmp(IntCC::UnsignedLessThan, idx_v, end_cur);
            builder.ins().brif(cond, body, &[], exit, &[]);
            state.terminated = true;
            switch_block(builder, state, body);
            state.loops.push(LoopCtx {
                break_block: exit,
                continue_block: step,
            });
            let esize = size_of_ty(builder, shared, state, &elem)?;
            let off = builder.ins().imul(idx_v, esize);
            let eaddr = builder.ins().iadd(arr_addr, off);
            state.push_scope();
            bind_pat_at(builder, module, shared, state, &f.pat, &elem, eaddr)?;
            let _ = lower_block(builder, module, shared, state, &f.body, None)?;
            state.pop_scope();
            state.loops.pop();
            if !state.terminated {
                builder.ins().jump(step, &[]);
                state.terminated = true;
            }
            switch_block(builder, state, step);
            let cur = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), idx_addr, 0);
            let next = builder.ins().iadd_imm_s(cur, 1);
            builder.ins().store(MemFlagsData::trusted(), next, idx_addr, 0);
            builder.ins().jump(header, &[]);
            state.terminated = true;
            switch_block(builder, state, exit);
            return Ok(Val { ty: Ty::Unit, kind: ValKind::Unit });
        }
    }
    // Range iterators, possibly with .rev() / .enumerate()
    // adapters: `(0..=2u32).rev()`, `(0..n).enumerate()`,
    // `rev(enumerate(..))` (original indices, reversed) vs
    // `enumerate(rev(..))` (counting from 0 in reverse order).
    let mut rev = false;
    #[derive(PartialEq)]
    enum EnumMode {
        None,
        Counter,
        OrigIndex,
        RevCounter,
    }
    let mut enum_mode = EnumMode::None;
    let mut enum_rev_outside: Option<bool> = None;
    let mut range_expr: &syn::Expr = &f.expr;
    loop {
        match range_expr {
            syn::Expr::MethodCall(mc) if mc.args.is_empty() => {
                match mc.method.to_string().as_str() {
                    "rev" => rev = !rev,
                    "enumerate" => {
                        if enum_rev_outside.is_some() {
                            return Err("nested enumerate in for loop".to_string());
                        }
                        enum_rev_outside = Some(rev);
                    }
                    _ => break,
                }
                range_expr = &mc.receiver;
            }
            syn::Expr::Paren(p) => range_expr = &p.expr,
            syn::Expr::Group(g) => range_expr = &g.expr,
            _ => break,
        }
    }
    if let Some(rev_outside) = enum_rev_outside {
        // rev parity inside the enumerate adapter:
        let rev_inside = rev ^ rev_outside;
        enum_mode = if !rev_inside {
            EnumMode::OrigIndex
        } else if !rev_outside {
            EnumMode::Counter
        } else {
            EnumMode::RevCounter
        };
    }
    let syn::Expr::Range(range) = range_expr else {
        return Err(format!(
            "unsupported for-loop iterator: {}",
            quote::quote!(#f.expr)
        ));
    };
    let from_expr = range
        .start
        .as_ref()
        .ok_or_else(|| "for range needs a start".to_string())?;
    let to_expr = range
        .end
        .as_ref()
        .ok_or_else(|| "for range needs an end".to_string())?;
    // Index type: an unsuffixed literal bound takes the other
    // bound's type (`0..=2u32` iterates u32, not i32).
    let lit_unsuffixed = |e: &syn::Expr| {
        matches!(e, syn::Expr::Lit(l) if matches!(&l.lit, syn::Lit::Int(i) if i.suffix().is_empty()))
    };
    let start_hint = infer_expr_ty(shared, state, from_expr).filter(|t| t.is_int());
    let end_hint = infer_expr_ty(shared, state, to_expr).filter(|t| t.is_int());
    let idx_hint = if lit_unsuffixed(from_expr) && end_hint.is_some() {
        end_hint.clone()
    } else if lit_unsuffixed(to_expr) && start_hint.is_some() {
        start_hint.clone()
    } else {
        start_hint.clone().or(end_hint.clone())
    };
    let start_val = lower_expr(builder, module, shared, state, from_expr, idx_hint.as_ref())?;
    let idx_ty = if start_val.ty.is_int() {
        start_val.ty.clone()
    } else {
        Ty::Int(IntTy::usize())
    };
    let end_val = lower_expr(builder, module, shared, state, to_expr, Some(&idx_ty))?;
    let start_val = coerce_val(builder, &start_val, &idx_ty)?;
    let end_val = coerce_val(builder, &end_val, &idx_ty)?;
    let it = idx_ty.int().ok_or("for range index must be integer")?;
    let inclusive = matches!(range.limits, syn::RangeLimits::Closed(_));
    let start_v = load_scalar(builder, &start_val)?;
    let end_v = load_scalar(builder, &end_val)?;
    let start_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let end_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let idx_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    let done_addr = alloc_local(builder, state, &Ty::Bool, shared.model)?;
    let counter_addr = alloc_local(builder, state, &Ty::Int(IntTy::usize()), shared.model)?;
    builder.ins().store(MemFlagsData::trusted(), start_v, start_addr, 0);
    builder.ins().store(MemFlagsData::trusted(), end_v, end_addr, 0);
    let zero = builder.ins().iconst(types::I64, 0);
    builder.ins().store(MemFlagsData::trusted(), zero, counter_addr, 0);
    // Empty when start > end, or start == end for exclusive.
    // A done flag (rather than comparing idx against the bound
    // in the header) also terminates inclusive ranges ending
    // at the type maximum, where idx += 1 would wrap.
    let gt_cc = if it.signed {
        IntCC::SignedGreaterThan
    } else {
        IntCC::UnsignedGreaterThan
    };
    let gt = builder.ins().icmp(gt_cc, start_v, end_v);
    let empty = if inclusive {
        gt
    } else {
        let eq = builder.ins().icmp(IntCC::Equal, start_v, end_v);
        builder.ins().bor(gt, eq)
    };
    builder.ins().store(MemFlagsData::trusted(), empty, done_addr, 0);
    let first_v = if rev && !inclusive {
        builder.ins().iadd_imm_s(end_v, -1)
    } else if rev {
        end_v
    } else {
        start_v
    };
    builder.ins().store(MemFlagsData::trusted(), first_v, idx_addr, 0);
    let header = new_block(builder, state);
    let body = new_block(builder, state);
    let step = new_block(builder, state);
    let exit = new_block(builder, state);
    builder.ins().jump(header, &[]);
    state.terminated = true;
    switch_block(builder, state, header);
    let done_v = builder.ins().load(types::I8, MemFlagsData::trusted(), done_addr, 0);
    let cond = builder.ins().icmp_imm_s(IntCC::Equal, done_v, 0);
    builder.ins().brif(cond, body, &[], exit, &[]);
    state.terminated = true;
    switch_block(builder, state, body);
    state.loops.push(LoopCtx {
        break_block: exit,
        continue_block: step,
    });
    state.push_scope();
    let idx_v = builder
        .ins()
        .load(cl_type(&idx_ty)?, MemFlagsData::trusted(), idx_addr, 0);
    // Fresh copy per iteration: mutating the loop variable must
    // not perturb iteration.
    let cur_addr = alloc_local(builder, state, &idx_ty, shared.model)?;
    builder.ins().store(MemFlagsData::trusted(), idx_v, cur_addr, 0);
    if enum_mode == EnumMode::None {
        bind_pat_at(builder, module, shared, state, &f.pat, &idx_ty, cur_addr)?;
    } else {
        let usize_ty = Ty::Int(IntTy::usize());
        let tuple_ty = Ty::Tuple(vec![usize_ty.clone(), idx_ty.clone()]);
        let tuple_addr = alloc_local(builder, state, &tuple_ty, shared.model)?;
        let offsets =
            tuple_offsets_dynamic(builder, shared, state, &[usize_ty, idx_ty.clone()])?;
        // Widen a bound value to i64 for index arithmetic, so
        // spans wider than the index type (i8 -128..=127) do
        // not wrap before widening.
        let widen = |builder: &mut FunctionBuilder, v: Value| -> Value {
            if it.bits < 64 {
                if it.signed {
                    builder.ins().sextend(types::I64, v)
                } else {
                    builder.ins().uextend(types::I64, v)
                }
            } else if it.bits > 64 {
                builder.ins().ireduce(types::I64, v)
            } else {
                v
            }
        };
        let enum_v = if enum_mode == EnumMode::Counter {
            builder.ins().load(types::I64, MemFlagsData::trusted(), counter_addr, 0)
        } else if enum_mode == EnumMode::RevCounter {
            // index = (n - 1) - (cur - start), n = element count.
            let start_cur = builder
                .ins()
                .load(cl_type(&idx_ty)?, MemFlagsData::trusted(), start_addr, 0);
            let end_cur = builder
                .ins()
                .load(cl_type(&idx_ty)?, MemFlagsData::trusted(), end_addr, 0);
            let end_w = widen(builder, end_cur);
            let start_w = widen(builder, start_cur);
            let span = builder.ins().isub(end_w, start_w);
            let n_minus_1 = if inclusive {
                span
            } else {
                builder.ins().iadd_imm_s(span, -1)
            };
            let idx_w = widen(builder, idx_v);
            let start_w2 = widen(builder, start_cur);
            let diff = builder.ins().isub(idx_w, start_w2);
            builder.ins().isub(n_minus_1, diff)
        } else {
            // Original index: cur - start, widened to usize.
            let start_cur = builder
                .ins()
                .load(cl_type(&idx_ty)?, MemFlagsData::trusted(), start_addr, 0);
            let idx_w = widen(builder, idx_v);
            let start_w = widen(builder, start_cur);
            builder.ins().isub(idx_w, start_w)
        };
        let iaddr = builder.ins().iadd(tuple_addr, offsets[0]);
        builder.ins().store(MemFlagsData::trusted(), enum_v, iaddr, 0);
        let vaddr = builder.ins().iadd(tuple_addr, offsets[1]);
        builder.ins().store(MemFlagsData::trusted(), idx_v, vaddr, 0);
        bind_pat_at(builder, module, shared, state, &f.pat, &tuple_ty, tuple_addr)?;
    }
    let _ = lower_block(builder, module, shared, state, &f.body, None)?;
    state.pop_scope();
    state.loops.pop();
    if !state.terminated {
        builder.ins().jump(step, &[]);
        state.terminated = true;
    }
    switch_block(builder, state, step);
    let cur = builder
        .ins()
        .load(cl_type(&idx_ty)?, MemFlagsData::trusted(), idx_addr, 0);
    let end_cur = builder
        .ins()
        .load(cl_type(&idx_ty)?, MemFlagsData::trusted(), end_addr, 0);
    let start_cur = builder
        .ins()
        .load(cl_type(&idx_ty)?, MemFlagsData::trusted(), start_addr, 0);
    // Terminal element: forward inclusive/reverse = end/start;
    // forward exclusive stops when the next value would be end.
    let at_terminal = if rev {
        builder.ins().icmp(IntCC::Equal, cur, start_cur)
    } else if inclusive {
        builder.ins().icmp(IntCC::Equal, cur, end_cur)
    } else {
        let next = builder.ins().iadd_imm_s(cur, 1);
        builder.ins().icmp(IntCC::Equal, next, end_cur)
    };
    builder
        .ins()
        .store(MemFlagsData::trusted(), at_terminal, done_addr, 0);
    let next = if rev {
        builder.ins().iadd_imm_s(cur, -1)
    } else {
        builder.ins().iadd_imm_s(cur, 1)
    };
    builder.ins().store(MemFlagsData::trusted(), next, idx_addr, 0);
    let counter = builder
        .ins()
        .load(types::I64, MemFlagsData::trusted(), counter_addr, 0);
    let counter_next = builder.ins().iadd_imm_s(counter, 1);
    builder
        .ins()
        .store(MemFlagsData::trusted(), counter_next, counter_addr, 0);
    builder.ins().jump(header, &[]);
    state.terminated = true;
    switch_block(builder, state, exit);
    Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
}

fn lower_break(
    builder: &mut FunctionBuilder,
    state: &mut State,
    b: &syn::ExprBreak,
) -> Result<Val, String> {
    if b.expr.is_some() {
        return Err("break with value is not supported".to_string());
    }
    let ctx = *state
        .loops
        .last()
        .ok_or_else(|| "break outside loop".to_string())?;
    builder.ins().jump(ctx.break_block, &[]);
    state.terminated = true;
    Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
}

fn lower_continue(
    builder: &mut FunctionBuilder,
    state: &mut State,
    _c: &syn::ExprContinue,
) -> Result<Val, String> {
    let ctx = *state
        .loops
        .last()
        .ok_or_else(|| "continue outside loop".to_string())?;
    builder.ins().jump(ctx.continue_block, &[]);
    state.terminated = true;
    Ok(Val { ty: Ty::Unit, kind: ValKind::Unit })
}

fn lower_if(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    i: &syn::ExprIf,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    let dest = state.dest_hint.take();
    if let syn::Expr::Let(let_expr) = &*i.cond {
        let pat = &let_expr.pat;
        let expr = &let_expr.expr;
        let then_block = &i.then_branch;
        let else_expr: syn::Expr = match &i.else_branch {
            Some((_, e)) => (**e).clone(),
            None => syn::parse_quote!({}),
        };
        let m: syn::ExprMatch = syn::parse_quote! {
            match #expr {
                #pat => #then_block,
                _ => #else_expr,
            }
        };
        state.dest_hint = dest;
        let out = lower_match(builder, module, shared, state, &m, expected);
        state.dest_hint = None;
        return out;
    }
    // Condition temps stay below the branch floor: reclaiming
    // them for branch temps miscompiled Nova LSQ timing
    // (rv64ua-v-amomin_w +10 cycles vs rustc, deterministic),
    // so cond slots are not reused even though the bool is
    // in a register by branch time.
    state.dest_hint = None;
    let cond = lower_expr(builder, module, shared, state, &i.cond, Some(&Ty::Bool))?;
    let cv = load_scalar(builder, &cond)?;
    let mut result_ty = expected.cloned().filter(|t| !t.is_unit());
    if result_ty.is_none() {
        // Join both branch types up front: taking the then
        // branch's type alone truncates a wider else branch
        // (`if n == 0 { 0 } else { val_u64 }` -> i32 result).
        if let Some((_, else_branch)) = &i.else_branch {
            if let (Some(t), Some(e)) = (
                infer_block_ty(shared, state, &i.then_branch),
                infer_branch_ty(shared, state, else_branch),
            ) {
                if !t.is_unit() && !e.is_unit() {
                    result_ty = join_result_ty(&t, &e);
                }
            }
        }
    }
    let mut result_addr: Option<Value> = None;
    // Slot reuse: branch temps are dead once the branch result
    // is stored, so both branches allocate from the same floor
    // (result slot pre-allocated below the floor when its type
    // is known up front, or the caller's destination slot
    // when one was supplied -- then no slot is allocated at
    // all and a nested if/match chain shares one result).
    if let Some(t) = &result_ty {
        result_addr = Some(match dest_for_result(&dest, t) {
            Some(addr) => addr,
            None => alloc_local(builder, state, t, shared.model)?,
        });
    }
    let mut floor = state.next_local_idx;
    let then_block = new_block(builder, state);
    let else_block = new_block(builder, state);
    let merge_block = new_block(builder, state);
    builder
        .ins()
        .brif(cv, then_block, &[], else_block, &[]);
    switch_block(builder, state, then_block);
    if let (Some(t), Some(addr)) = (&result_ty, &result_addr) {
        state.dest_hint = Some((t.clone(), *addr));
    }
    let then_val = lower_block(
        builder,
        module,
        shared,
        state,
        &i.then_branch,
        result_ty.as_ref(),
    )?;
    state.dest_hint = None;
    if result_ty.is_none() && i.else_branch.is_some() && !then_val.ty.is_unit() {
        result_ty = Some(then_val.ty.clone());
    }
    if result_addr.is_none() {
        if let Some(t) = &result_ty {
            match dest_for_result(&dest, t) {
                Some(addr) => result_addr = Some(addr),
                None => {
                    result_addr = Some(alloc_local(builder, state, t, shared.model)?);
                    // Result slot sits above the then-branch temps;
                    // keep both (else branch reuses above this floor).
                    floor = state.next_local_idx;
                }
            }
        }
    }
    if !state.terminated {
        if let (Some(addr), Some(t)) = (&result_addr, &result_ty) {
            // Coerce so a narrower branch writes the full
            // result width (upper bytes must not stay stale).
            let v = coerce_val(builder, &then_val, t)?;
            store_value_state(builder, module, shared, state, &v, *addr)?;
        }
        builder.ins().jump(merge_block, &[]);
        state.terminated = true;
    }
    state.next_local_idx = floor;
    switch_block(builder, state, else_block);
    if let Some((_, else_branch)) = &i.else_branch {
        if let (Some(t), Some(addr)) = (&result_ty, &result_addr) {
            state.dest_hint = Some((t.clone(), *addr));
        }
        let else_val = lower_expr(
            builder,
            module,
            shared,
            state,
            else_branch,
            result_ty.as_ref(),
        )?;
        state.dest_hint = None;
        if !state.terminated {
            if let (Some(addr), Some(t)) = (&result_addr, &result_ty) {
                let v = coerce_val(builder, &else_val, t)?;
                store_value_state(builder, module, shared, state, &v, *addr)?;
            }
            builder.ins().jump(merge_block, &[]);
            state.terminated = true;
        }
    } else {
        if result_ty.is_some() {
            return Err("if expression without else must have unit type".to_string());
        }
        if !state.terminated {
            builder.ins().jump(merge_block, &[]);
            state.terminated = true;
        }
    }
    state.next_local_idx = floor;
    switch_block(builder, state, merge_block);
    match (result_ty, result_addr) {
        (Some(t), Some(addr)) => load_from_addr(builder, &t, addr),
        _ => Ok(Val { ty: Ty::Unit, kind: ValKind::Unit }),
    }
}


/// Resolve a pattern ident against the consts in scope:
/// Ok(Some(v)) = const pattern matching value v (any
/// casing: a lowercase const is still a const pattern, not
/// a binding); Ok(None) = a binding (no in-scope const of
/// that name; a same-name const in another module that is
/// not imported does not count); Err = the name denotes,
/// or might denote, a const we cannot match against
/// exactly (non-scalar, unevaluated, ambiguous import,
/// external glob, const generic parameter) — honest
/// fallback instead of a guessed binding.
///
/// Scope, in priority order: block `const` items, explicit
/// block/module imports and module definitions (name map),
/// then glob imports. A binding that shadows an in-scope
/// const is a Rust error, so no valid binding is lost.
fn const_pat_value(shared: &Shared, state: &State, name: &str) -> Result<Option<i128>, String> {
    if state.pattern_consts.contains(name) {
        return Ok(state.const_values.get(name).copied());
    }
    if state.const_values.contains_key(name) {
        return Err(format!(
            "const generic parameter `{name}` cannot be used as a match pattern"
        ));
    }
    // Explicit candidates: (tier, result). Lower tier wins;
    // conflicting results at the winning tier are ambiguous.
    let mut candidates: Vec<(u8, Result<i128, String>)> = Vec::new();
    if let Some(v) = state.const_scope.imports.get(name) {
        candidates.push((0, v.clone()));
    }
    if let Some(key) = state.name_map.get(name) {
        if let Some(cd) = shared.model.consts.get(key) {
            candidates.push((1, const_def_pat_value(cd, name)));
        }
    }
    // Const defined in the function's own module (covers
    // pure-submodule consts, which the parent name map does
    // not carry).
    if let Some(cd) = const_def_in_module(shared, &state.const_module_path, name) {
        candidates.push((1, const_def_pat_value(&cd, name)));
    }
    let module_scope = module_const_scope(shared, state);
    if let Some(v) = module_scope.imports.get(name) {
        candidates.push((1, v.clone()));
    }
    // Glob candidates.
    let mut glob_candidates: Vec<(u8, Result<i128, String>)> = Vec::new();
    for (tier, scope) in [(2u8, &state.const_scope), (3u8, &*module_scope)] {
        for target in &scope.globs {
            if let Some(cd) = const_def_in_module(shared, target, name) {
                glob_candidates.push((tier, const_def_pat_value(&cd, name)));
            }
        }
    }
    let external_glob = state.const_scope.external_glob || module_scope.external_glob;
    if candidates.is_empty() {
        if state.const_scope.unresolved.contains(name)
            || module_scope.unresolved.contains(name)
        {
            return Err(format!(
                "pattern `{name}` is imported from a path the frontend \
                 cannot resolve; it might be a const pattern"
            ));
        }
        candidates = glob_candidates;
        if candidates.is_empty() {
            if external_glob {
                return Err(format!(
                    "pattern `{name}` might be a const brought in by a \
                     glob import the frontend cannot resolve"
                ));
            }
            return Ok(None);
        }
        if external_glob {
            return Err(format!(
                "pattern `{name}` might also be a const brought in by a \
                 glob import the frontend cannot resolve"
            ));
        }
    }
    let best_tier = candidates.iter().map(|(t, _)| *t).min().unwrap();
    let mut winner: Option<Result<i128, String>> = None;
    for (tier, v) in candidates {
        if tier != best_tier {
            continue;
        }
        match &winner {
            None => winner = Some(v),
            Some(prev) if *prev != v => {
                return Err(format!("ambiguous const pattern `{name}`"));
            }
            _ => {}
        }
    }
    winner.unwrap().map(Some)
}

/// Value of a qualified const path used as a match pattern
/// (`codes::other_op`, `crate::codes::other_op`,
/// `Type::assoc_op`): a path pattern is never a binding,
/// so failure to resolve is an honest fallback.
fn const_pat_path_value(
    shared: &Shared,
    state: &State,
    segs: &[String],
) -> Result<i128, String> {
    if segs.len() == 1 {
        return const_pat_value(shared, state, &segs[0])?
            .ok_or_else(|| format!("unsupported match pattern path `{}`", segs[0]));
    }
    let module_const = const_def_for_path(shared, &state.const_module_path, segs)
        .map(|cd| const_def_pat_value(&cd, &segs.join("::")));
    let assoc_const = assoc_const_pat_value(shared, state, segs);
    match (module_const, assoc_const) {
        (Some(a), Some(b)) if a != b => Err(format!(
            "ambiguous const pattern path `{}`",
            segs.join("::")
        )),
        (Some(a), _) => a,
        (None, Some(b)) => b,
        (None, None) => Err(format!(
            "unsupported match pattern path `{}`",
            segs.join("::")
        )),
    }
}

fn const_pat_cond(
    builder: &mut FunctionBuilder,
    ty: &Ty,
    addr: Value,
    value: i128,
) -> Result<Value, String> {
    let cv = emit_iconst(builder, ty, value)?;
    let sv = builder
        .ins()
        .load(cl_type(ty)?, MemFlagsData::trusted(), addr, 0);
    Ok(builder.ins().icmp(IntCC::Equal, sv, cv))
}

/// Evaluate a match-arm guard in the current block, with the
/// pattern's bindings in scope. Guards were previously ignored
/// entirely, so a guarded arm matched whenever its pattern did
/// (Nova `OPCLASS_NO_OP if low7 == 0x0F` matched op_class 0
/// with low7 0).
fn lower_guard(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    arm: &syn::Arm,
    scrut_ty: &Ty,
    scrut_addr: Value,
) -> Result<Value, String> {
    let guard = &arm.guard.as_ref().unwrap().1;
    let mark = state.next_local_idx;
    state.push_scope();
    let out = bind_match_pat(builder, module, shared, state, arm, scrut_ty, scrut_addr)
        .and_then(|_| lower_expr(builder, module, shared, state, guard, Some(&Ty::Bool)))
        .and_then(|v| load_scalar(builder, &v));
    state.pop_scope();
    // Guard bindings/temps are dead once the bool is loaded;
    // the arm body rebinds what it needs.
    state.next_local_idx = mark;
    out
}

/// Extract an Option/Result payload into a fresh local and
/// return its address. When the discriminant does not match,
/// the local is left uninitialized (callers only read it under
/// the matching condition, or for pattern-condition evaluation
/// whose result is ANDed with the discriminant test).
fn payload_tmp(
    builder: &mut FunctionBuilder,
    _module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    ty: &Ty,
    addr: Value,
    vname: &str,
) -> Result<Option<(Ty, Value)>, String> {
    let (elem, expected_tag) = match (ty, vname) {
        (Ty::Option(e), "Some") => ((**e).clone(), 1),
        (Ty::Result(ok, _), "Ok") => ((**ok).clone(), 0),
        (Ty::Result(_, err), "Err") => ((**err).clone(), 1),
        _ => return Ok(None),
    };
    let tmp = alloc_local(builder, state, &elem, shared.model)?;
    tagged_payload_copy(builder, shared, state, ty, addr, tmp, &elem, expected_tag)?;
    Ok(Some((elem, tmp)))
}

/// Discriminant condition for `Some`/`Ok`/`Err` patterns.
fn variant_disc_cond(
    builder: &mut FunctionBuilder,
    _module: &mut ObjectModule,
    _shared: &mut Shared,
    ty: &Ty,
    addr: Value,
    vname: &str,
) -> Result<Option<Value>, String> {
    match (ty, vname) {
        (Ty::Option(_), "Some") => Ok(Some(opt_is_some(builder, addr))),
        (Ty::Result(_, _), "Ok") => Ok(Some(res_is_ok(builder, addr))),
        (Ty::Result(_, _), "Err") => Ok(Some(opt_is_some(builder, addr))),
        _ => Ok(None),
    }
}

/// Resolve an enum variant's field types (substituting type
/// arguments) and register the field-extraction helpers.
fn enum_variant_fields(
    shared: &mut Shared,
    scrut_ty: &Ty,
    vname: &str,
) -> Option<(String, Vec<Ty>, Vec<String>)> {
    let (ename, args) = match scrut_ty {
        Ty::Enum(n) => (n.clone(), Vec::new()),
        Ty::EnumInst(n, ts) => (n.clone(), ts.clone()),
        _ => return None,
    };
    let ed = shared.model.enums.get(&ename).cloned()?;
    if !ed.variants.iter().any(|v| v == vname) {
        return None;
    }
    let raw_fields = ed.variant_fields.get(vname).cloned().unwrap_or_default();
    let field_names = ed.variant_field_names.get(vname).cloned().unwrap_or_default();
    let mut map = FastMap::default();
    for (tp, arg) in ed.type_params.iter().zip(args.iter()) {
        map.insert(tp.clone(), arg.clone());
    }
    let fields: Vec<Ty> = raw_fields.iter().map(|t| subst_ty_simple(t, &map)).collect();
    let ekey = scrut_ty.key();
    Some((ekey, fields, field_names))
}

/// Address of enum variant field `i` at its canonical
/// offset (batch 4d). Callers guard testing subpatterns
/// with the discriminant test, as before.
fn enum_field_addr(
    builder: &mut FunctionBuilder,
    _module: &mut ObjectModule,
    shared: &mut Shared,
    state: &State,
    ekey: &str,
    vname: &str,
    i: usize,
    scrut_addr: Value,
) -> Result<Value, String> {
    let ety = shared
        .layouts
        .types
        .get(ekey)
        .cloned()
        .ok_or_else(|| format!("enum field of unknown type {ekey}"))?;
    if let Some((_, offsets)) = enum_variant_layout(shared, &ety, vname) {
        let off = builder.ins().iconst(types::I64, offsets[i] as i64);
        return Ok(builder.ins().iadd(scrut_addr, off));
    }
    let all = enum_all_variant_fields(shared, &ety);
    let fields = all
        .iter()
        .find(|(v, _)| v == vname)
        .map(|(_, f)| f.clone())
        .unwrap_or_default();
    let all_tys: Vec<Vec<Ty>> = all.into_iter().map(|(_, f)| f).collect();
    let payload_off = tagged_payload_off_dynamic(builder, shared, state, &all_tys)?;
    let offsets = tuple_offsets_dynamic(builder, shared, state, &fields)?;
    let off = builder.ins().iadd(payload_off, offsets[i]);
    Ok(builder.ins().iadd(scrut_addr, off))
}

/// Plain-struct definition for a pattern scrutinee type, if any.
fn plain_struct_def(shared: &Shared, ty: &Ty) -> Option<(String, StructDef)> {
    let Ty::Struct(name) = ty else { return None };
    if let Some(sd) = shared.model.structs.get(name) {
        if !sd.is_component {
            return Some((name.clone(), sd.clone()));
        }
        return None;
    }
    let last = name.rsplit("::").next()?;
    let sd = shared.model.structs.get(last)?;
    if sd.is_component {
        return None;
    }
    Some((last.to_string(), sd.clone()))
}

fn struct_field_addr(
    builder: &mut FunctionBuilder,
    shared: &mut Shared,
    state: &State,
    sname: &str,
    fname: &str,
    base: Value,
) -> Result<Value, String> {
    let key = format!("ty.{}.f.{fname}.off", Ty::Struct(sname.to_string()).key());
    let off = load_layout(builder, shared, state, &key)?;
    Ok(builder.ins().iadd(base, off))
}


/// Whether evaluating `pat`'s condition dereferences the
/// scrutinee address (as opposed to a wildcard/binding, which
/// always matches and emits no test). Used to decide whether a
/// nested pattern test must be guarded by the outer variant
/// test: the enum field-extraction shim returns null for a
/// non-matching variant, and an Option/Result payload temp is
/// uninitialized for the other variant, so an unguarded nested
/// test (e.g. `VMTYPE { f2: Vmlsop::VLM, .. }` against any
/// other `Instruction`) dereferences null/garbage.
fn pat_needs_test(
    shared: &Shared,
    state: &State,
    pat: &syn::Pat,
    ty: &Ty,
) -> Result<bool, String> {
    match pat {
        syn::Pat::Wild(_) => Ok(false),
        syn::Pat::Ident(pi) => {
            if let Some((_, sub)) = &pi.subpat {
                return pat_needs_test(shared, state, sub, ty);
            }
            let name = pi.ident.to_string();
            if ty.is_option() && name == "None" {
                return Ok(true);
            }
            if ty.is_enum() {
                let ename = match ty {
                    Ty::Enum(n) | Ty::EnumInst(n, _) => n,
                    _ => unreachable!(),
                };
                if shared
                    .model
                    .enums
                    .get(ename)
                    .map(|ed| ed.variants.iter().any(|v| v == &name))
                    .unwrap_or(false)
                {
                    return Ok(true);
                }
            }
            Ok(const_pat_value(shared, state, &name)?.is_some())
        }
        syn::Pat::Or(po) => {
            for case in &po.cases {
                if pat_needs_test(shared, state, case, ty)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        syn::Pat::Reference(pr) => pat_needs_test(shared, state, &pr.pat, ty),
        syn::Pat::Type(pt) => pat_needs_test(shared, state, &pt.pat, ty),
        syn::Pat::Tuple(tp) => {
            let elems = ty.tuple_elems().map(|e| e.to_vec()).unwrap_or_default();
            for (i, ep) in tp.elems.iter().enumerate() {
                let ety = elems.get(i).cloned().unwrap_or(Ty::Unknown);
                if pat_needs_test(shared, state, ep, &ety)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        _ => Ok(true),
    }
}

/// Short-circuit `acc && inner`: evaluate `inner` only when
/// `acc` holds. Pattern conditions cannot be combined with a
/// plain `band` when the inner test dereferences an address
/// that is only valid under the outer test (see
/// `pat_needs_test`).
fn pat_cond_and<F>(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    acc: Value,
    inner: F,
) -> Result<Value, String>
where
    F: FnOnce(
        &mut FunctionBuilder,
        &mut ObjectModule,
        &mut Shared,
        &mut State,
    ) -> Result<Option<Value>, String>,
{
    let res_addr = alloc_local(builder, state, &Ty::Bool, shared.model)?;
    let inner_block = new_block(builder, state);
    let done_block = new_block(builder, state);
    let zero = builder.ins().iconst(types::I8, 0);
    builder.ins().store(MemFlagsData::trusted(), zero, res_addr, 0);
    builder.ins().brif(acc, inner_block, &[], done_block, &[]);
    switch_block(builder, state, inner_block);
    let c = inner(builder, module, shared, state)?;
    let v = match c {
        Some(v) => v,
        None => builder.ins().iconst(types::I8, 1),
    };
    builder.ins().store(MemFlagsData::trusted(), v, res_addr, 0);
    builder.ins().jump(done_block, &[]);
    state.terminated = true;
    switch_block(builder, state, done_block);
    Ok(builder.ins().load(types::I8, MemFlagsData::trusted(), res_addr, 0))
}

/// Condition under which `pat` matches the value of type `ty`
/// at `addr`; None means always matches. Supports tuple
/// patterns of Option/literal/wildcard/binding elements, e.g.
/// `if let (Some(a), Some(d)) = (sta, std_i)`.
fn pat_cond(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    pat: &syn::Pat,
    ty: &Ty,
    addr: Value,
) -> Result<Option<Value>, String> {
    // Payload temps are dead once the condition scalar is
    // computed; nested calls preserve outer temps (their
    // mark is above them).
    let mark = state.next_local_idx;
    let out = pat_cond_inner(builder, module, shared, state, pat, ty, addr);
    state.next_local_idx = mark;
    out
}

fn pat_cond_inner(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    pat: &syn::Pat,
    ty: &Ty,
    addr: Value,
) -> Result<Option<Value>, String> {
    match pat {
        syn::Pat::Wild(_) => Ok(None),
        syn::Pat::Ident(pi) => {
            if pi.by_ref.is_some() || pi.mutability.is_some() || pi.subpat.is_some() {
                // `ref x` / `mut x` / `x @ pat` bind x; a
                // binding cannot shadow an in-scope const
                // (Rust error), so a const here is a fallback,
                // not a binding.
                if const_pat_value(shared, state, &pi.ident.to_string())?.is_some() {
                    return Err(format!(
                        "pattern binding `{}` shadows an in-scope const",
                        pi.ident
                    ));
                }
            }
            if let Some((_, sub)) = &pi.subpat {
                // `x @ pat`: the condition is pat's.
                return pat_cond(builder, module, shared, state, sub, ty, addr);
            }
            if ty.is_option() && pi.ident == "None" {
                Ok(Some(res_is_ok(builder, addr)))
            } else if ty.is_enum() {
                // Bare variant name as a nested pattern
                // (`(Variant, x)`): a discriminant test, not a
                // binding.
                let vname = pi.ident.to_string();
                match enum_variant_fields(shared, ty, &vname) {
                    Some((ekey, _, _)) => {
                        let key = format!("ty.{ekey}.v.{vname}.tag");
                        let tag = load_layout(builder, shared, state, &key)?;
                        let actual = enum_tag_with_state(
                            builder,
                            module,
                            shared,
                            state,
                            &ekey,
                            &Val { ty: ty.clone(), kind: ValKind::Addr(addr) },
                        )?;
                        Ok(Some(builder.ins().icmp(IntCC::Equal, actual, tag)))
                    }
                    None => {
                        // Not a variant: a const pattern (enum
                        // consts are non-scalar and already Err
                        // in resolution) or a binding.
                        match const_pat_value(shared, state, &vname)? {
                            Some(_) => Err(format!(
                                "const pattern `{vname}` on enum scrutinee"
                            )),
                            None => Ok(None),
                        }
                    }
                }
            } else {
                match const_pat_value(shared, state, &pi.ident.to_string())? {
                    Some(v) if ty.is_scalar() => {
                        Ok(Some(const_pat_cond(builder, ty, addr, v)?))
                    }
                    Some(_) => Err(format!(
                        "const pattern `{}` on non-scalar scrutinee {}",
                        pi.ident,
                        ty.key()
                    )),
                    None => Ok(None),
                }
            }
        }
        syn::Pat::Path(p) => {
            let segs: Vec<String> = p
                .path
                .segments
                .iter()
                .map(|x| x.ident.to_string())
                .collect();
            let name = segs.last().cloned().unwrap_or_default();
            let is_none_path = name == "None"
                && (segs.len() == 1
                    || segs.get(segs.len() - 2).map(|x| x.as_str()) == Some("Option"));
            if ty.is_option() && is_none_path {
                Ok(Some(res_is_ok(builder, addr)))
            } else if ty.is_enum() {
                match enum_variant_fields(shared, ty, &name) {
                    Some((ekey, _, _)) => {
                        let key = format!("ty.{ekey}.v.{name}.tag");
                        let tag = load_layout(builder, shared, state, &key)?;
                        let actual = enum_tag_with_state(
                            builder,
                            module,
                            shared,
                            state,
                            &ekey,
                            &Val { ty: ty.clone(), kind: ValKind::Addr(addr) },
                        )?;
                        Ok(Some(builder.ins().icmp(IntCC::Equal, actual, tag)))
                    }
                    None => Err(format!("unsupported match pattern path `{name}`")),
                }
            } else {
                let v = const_pat_path_value(shared, state, &segs)?;
                if ty.is_scalar() {
                    Ok(Some(const_pat_cond(builder, ty, addr, v)?))
                } else {
                    Err(format!(
                        "const pattern path `{}` on non-scalar scrutinee {}",
                        segs.join("::"),
                        ty.key()
                    ))
                }
            }
        }
        syn::Pat::TupleStruct(ts) => {
            let vname = ts.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default();
            if let Some(disc) = variant_disc_cond(builder, module, shared, ty, addr, &vname)? {
                // Inner pattern condition on the payload. The
                // payload temp is uninitialized when the
                // discriminant does not match, so a testing
                // inner pattern must be guarded by `disc`.
                if let Some(ep) = ts.elems.first() {
                    let elem_ty = match ty {
                        Ty::Option(e) => (**e).clone(),
                        Ty::Result(ok, err) => {
                            if vname == "Ok" {
                                (**ok).clone()
                            } else {
                                (**err).clone()
                            }
                        }
                        _ => Ty::Unknown,
                    };
                    if pat_needs_test(shared, state, ep, &elem_ty)? {
                        let ty = ty.clone();
                        let vname = vname.clone();
                        let ep = ep.clone();
                        let acc = pat_cond_and(
                            builder,
                            module,
                            shared,
                            state,
                            disc,
                            move |builder, module, shared, state| {
                                match payload_tmp(
                                    builder, module, shared, state, &ty, addr, &vname,
                                )? {
                                    Some((elem, tmp)) => {
                                        pat_cond(builder, module, shared, state, &ep, &elem, tmp)
                                    }
                                    None => Ok(None),
                                }
                            },
                        )?;
                        return Ok(Some(acc));
                    }
                    if let Some((elem, tmp)) =
                        payload_tmp(builder, module, shared, state, ty, addr, &vname)?
                    {
                        if let Some(inner) =
                            pat_cond(builder, module, shared, state, ep, &elem, tmp)?
                        {
                            return Ok(Some(builder.ins().band(disc, inner)));
                        }
                    }
                }
                return Ok(Some(disc));
            }
            if ty.is_enum() {
                let Some((ekey, fields, _)) = enum_variant_fields(shared, ty, &vname) else {
                    return Err(format!("unknown variant `{vname}` in pattern"));
                };
                let key = format!("ty.{ekey}.v.{vname}.tag");
                let tag = load_layout(builder, shared, state, &key)?;
                let actual = enum_tag_with_state(
                    builder,
                    module,
                    shared,
                    state,
                    &ekey,
                    &Val { ty: ty.clone(), kind: ValKind::Addr(addr) },
                )?;
                let acc = builder.ins().icmp(IntCC::Equal, actual, tag);
                // Field addresses are null when the variant
                // does not match; guard testing subpatterns.
                let mut needs_guard = false;
                for (i, ep) in ts.elems.iter().enumerate() {
                    let fty = fields.get(i).cloned().unwrap_or(Ty::Unknown);
                    if pat_needs_test(shared, state, ep, &fty)? {
                        needs_guard = true;
                        break;
                    }
                }
                if needs_guard {
                    let elems: Vec<syn::Pat> = ts.elems.iter().cloned().collect();
                    let acc = pat_cond_and(
                        builder,
                        module,
                        shared,
                        state,
                        acc,
                        move |builder, module, shared, state| {
                            let mut inner: Option<Value> = None;
                            for (i, ep) in elems.iter().enumerate() {
                                if matches!(ep, syn::Pat::Wild(_)) {
                                    continue;
                                }
                                let fty = fields.get(i).cloned().unwrap_or(Ty::Unknown);
                                let faddr = enum_field_addr(
                                    builder, module, shared, state, &ekey, &vname, i, addr,
                                )?;
                                if let Some(c) =
                                    pat_cond(builder, module, shared, state, ep, &fty, faddr)?
                                {
                                    inner = Some(match inner {
                                        Some(prev) => builder.ins().band(prev, c),
                                        None => c,
                                    });
                                }
                            }
                            Ok(inner)
                        },
                    )?;
                    return Ok(Some(acc));
                }
                let mut acc = acc;
                for (i, ep) in ts.elems.iter().enumerate() {
                    if matches!(ep, syn::Pat::Wild(_)) {
                        continue;
                    }
                    let fty = fields.get(i).cloned().unwrap_or(Ty::Unknown);
                    let faddr = enum_field_addr(builder, module, shared, state, &ekey, &vname, i, addr)?;
                    if let Some(c) = pat_cond(builder, module, shared, state, ep, &fty, faddr)? {
                        acc = builder.ins().band(acc, c);
                    }
                }
                return Ok(Some(acc));
            }
            if let Some((sname, sd)) = plain_struct_def(shared, ty) {
                // Tuple-struct pattern: always matches; inner
                // patterns may still test.
                let mut acc: Option<Value> = None;
                for (i, ep) in ts.elems.iter().enumerate() {
                    let fd = sd
                        .fields
                        .get(i)
                        .ok_or_else(|| format!("tuple-struct pattern field {i} out of range"))?;
                    let faddr =
                        struct_field_addr(builder, shared, state, &sname, &fd.name, addr)?;
                    if let Some(c) = pat_cond(builder, module, shared, state, ep, &fd.ty, faddr)? {
                        acc = Some(match acc {
                            Some(prev) => builder.ins().band(prev, c),
                            None => c,
                        });
                    }
                }
                return Ok(acc);
            }
            Err(format!("unsupported tuple-struct pattern `{vname}` in tuple pattern ty={}", ty.key()))
        }
        syn::Pat::Struct(ps) => {
            let vname = ps.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default();
            if ty.is_enum() {
                let Some((ekey, fields, field_names)) = enum_variant_fields(shared, ty, &vname)
                else {
                    return Err(format!("unknown variant `{vname}` in pattern"));
                };
                let key = format!("ty.{ekey}.v.{vname}.tag");
                let tag = load_layout(builder, shared, state, &key)?;
                let actual = enum_tag_with_state(
                    builder,
                    module,
                    shared,
                    state,
                    &ekey,
                    &Val { ty: ty.clone(), kind: ValKind::Addr(addr) },
                )?;
                let acc = builder.ins().icmp(IntCC::Equal, actual, tag);
                // Resolve fields up front (errors must not be
                // hidden inside the guarded block), then guard
                // testing subpatterns: field addresses are
                // null when the variant does not match.
                let mut resolved: Vec<(usize, Ty, syn::Pat)> = Vec::new();
                let mut needs_guard = false;
                for fp in &ps.fields {
                    let member = match &fp.member {
                        syn::Member::Named(id) => id.to_string(),
                        syn::Member::Unnamed(_) => continue,
                    };
                    let Some(i) = field_names.iter().position(|n| n == &member) else {
                        return Err(format!("unknown field `{member}` in variant `{vname}`"));
                    };
                    let fty = fields.get(i).cloned().unwrap_or(Ty::Unknown);
                    if pat_needs_test(shared, state, &fp.pat, &fty)? {
                        needs_guard = true;
                    }
                    resolved.push((i, fty, (*fp.pat).clone()));
                }
                if needs_guard {
                    let acc = pat_cond_and(
                        builder,
                        module,
                        shared,
                        state,
                        acc,
                        move |builder, module, shared, state| {
                            let mut inner: Option<Value> = None;
                            for (i, fty, pat) in &resolved {
                                let faddr = enum_field_addr(
                                    builder, module, shared, state, &ekey, &vname, *i, addr,
                                )?;
                                if let Some(c) =
                                    pat_cond(builder, module, shared, state, pat, fty, faddr)?
                                {
                                    inner = Some(match inner {
                                        Some(prev) => builder.ins().band(prev, c),
                                        None => c,
                                    });
                                }
                            }
                            Ok(inner)
                        },
                    )?;
                    return Ok(Some(acc));
                }
                let mut acc = acc;
                for (i, fty, pat) in &resolved {
                    let faddr =
                        enum_field_addr(builder, module, shared, state, &ekey, &vname, *i, addr)?;
                    if let Some(c) = pat_cond(builder, module, shared, state, pat, fty, faddr)? {
                        acc = builder.ins().band(acc, c);
                    }
                }
                return Ok(Some(acc));
            }
            if let Some((sname, sd)) = plain_struct_def(shared, ty) {
                let mut acc: Option<Value> = None;
                for fp in &ps.fields {
                    let member = match &fp.member {
                        syn::Member::Named(id) => id.to_string(),
                        syn::Member::Unnamed(idx) => idx.index.to_string(),
                    };
                    let fd = sd
                        .fields
                        .iter()
                        .find(|x| x.name == member)
                        .ok_or_else(|| format!("unknown field `{member}` in struct pattern"))?;
                    let faddr =
                        struct_field_addr(builder, shared, state, &sname, &fd.name, addr)?;
                    if let Some(c) =
                        pat_cond(builder, module, shared, state, &fp.pat, &fd.ty, faddr)?
                    {
                        acc = Some(match acc {
                            Some(prev) => builder.ins().band(prev, c),
                            None => c,
                        });
                    }
                }
                return Ok(acc);
            }
            Err(format!("unsupported struct pattern `{vname}`"))
        }
        syn::Pat::Range(pr) => {
            if !ty.is_scalar() || matches!(ty, Ty::Float(_)) {
                return Err(format!("range pattern on non-integer {}", ty.key()));
            }
            let sv = builder.ins().load(cl_type(ty)?, MemFlagsData::trusted(), addr, 0);
            let signed = ty.int().map(|i| i.signed).unwrap_or(false);
            let mut acc: Option<Value> = None;
            let bound_val = |builder: &mut FunctionBuilder,
                             module: &mut ObjectModule,
                             shared: &mut Shared,
                             state: &mut State,
                             expr: &syn::Expr|
             -> Result<Value, String> {
                match expr {
                    syn::Expr::Lit(pl) => {
                        let v = lower_lit(builder, module, shared, state, pl, Some(ty))?;
                        load_scalar(builder, &v)
                    }
                    syn::Expr::Path(pp) => {
                        let segs: Vec<String> = pp
                            .path
                            .segments
                            .iter()
                            .map(|x| x.ident.to_string())
                            .collect();
                        let v = const_pat_path_value(shared, state, &segs).map_err(|e| {
                            format!("unsupported range pattern bound: {e}")
                        })?;
                        emit_iconst(builder, ty, v)
                    }
                    syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Neg(_)) => {
                        // Negative bound, e.g. `-5..=5`, `-lo_op..=hi_op`.
                        if let syn::Expr::Path(pp) = &*u.expr {
                            let segs: Vec<String> = pp
                                .path
                                .segments
                                .iter()
                                .map(|x| x.ident.to_string())
                                .collect();
                            let v = const_pat_path_value(shared, state, &segs)
                                .map_err(|e| {
                                    format!("unsupported range pattern bound: {e}")
                                })?;
                            return emit_iconst(builder, ty, -v);
                        }
                        let consts = state_const_vals(shared, state);
                        let (v, _) = eval_const_expr(expr, &consts, &state.const_types, Some(ty))?;
                        emit_iconst(builder, ty, v)
                    }
                    syn::Expr::Paren(p) => {
                        // Parenthesized bound: recurse via a
                        // one-off evaluation of the inner expr.
                        match &*p.expr {
                            syn::Expr::Path(pp) => {
                                let segs: Vec<String> = pp
                                    .path
                                    .segments
                                    .iter()
                                    .map(|x| x.ident.to_string())
                                    .collect();
                                let v = const_pat_path_value(shared, state, &segs)
                                    .map_err(|e| {
                                        format!("unsupported range pattern bound: {e}")
                                    })?;
                                emit_iconst(builder, ty, v)
                            }
                            _ => Err("unsupported range pattern bound".to_string()),
                        }
                    }
                    _ => Err("unsupported range pattern bound".to_string()),
                }
            };
            if let Some(start) = &pr.start {
                let bv = bound_val(builder, module, shared, state, start)?;
                let cc = if signed {
                    IntCC::SignedGreaterThanOrEqual
                } else {
                    IntCC::UnsignedGreaterThanOrEqual
                };
                acc = Some(builder.ins().icmp(cc, sv, bv));
            }
            if let Some(end) = &pr.end {
                let bv = bound_val(builder, module, shared, state, end)?;
                let inclusive = matches!(pr.limits, syn::RangeLimits::Closed(_));
                let cc = match (signed, inclusive) {
                    (true, true) => IntCC::SignedLessThanOrEqual,
                    (true, false) => IntCC::SignedLessThan,
                    (false, true) => IntCC::UnsignedLessThanOrEqual,
                    (false, false) => IntCC::UnsignedLessThan,
                };
                let c = builder.ins().icmp(cc, sv, bv);
                acc = Some(match acc {
                    Some(prev) => builder.ins().band(prev, c),
                    None => c,
                });
            }
            Ok(acc)
        }
        syn::Pat::Or(po) => {
            let mut acc: Option<Value> = None;
            for case in &po.cases {
                match pat_cond(builder, module, shared, state, case, ty, addr)? {
                    None => return Ok(None),
                    Some(c) => {
                        acc = Some(match acc {
                            Some(prev) => builder.ins().bor(prev, c),
                            None => c,
                        });
                    }
                }
            }
            Ok(acc)
        }
        syn::Pat::Tuple(tp) => {
            let elems = ty.tuple_elems().ok_or_else(|| "tuple pattern on non-tuple".to_string())?.to_vec();
            if tp.elems.len() != elems.len() {
                return Err("tuple pattern arity mismatch".to_string());
            }
            let offsets = tuple_offsets_dynamic(builder, shared, state, &elems)?;
            let mut acc: Option<Value> = None;
            for (i, ep) in tp.elems.iter().enumerate() {
                let eaddr = builder.ins().iadd(addr, offsets[i]);
                if let Some(c) = pat_cond(builder, module, shared, state, ep, &elems[i], eaddr)? {
                    acc = Some(match acc {
                        Some(a) => builder.ins().band(a, c),
                        None => c,
                    });
                }
            }
            Ok(acc)
        }
        syn::Pat::Lit(pl) => {
            if !ty.is_scalar() {
                return Err(format!("literal pattern on non-scalar {}", ty.key()));
            }
            let lit_val = lower_lit(builder, module, shared, state, pl, Some(ty))?;
            let lv = load_scalar(builder, &lit_val)?;
            let sv = builder.ins().load(cl_type(ty)?, MemFlagsData::trusted(), addr, 0);
            Ok(Some(builder.ins().icmp(IntCC::Equal, sv, lv)))
        }
        syn::Pat::Reference(pr) => {
            if let Ty::Ref(inner) | Ty::RefMut(inner) = ty {
                if !matches!(inner.as_ref(), Ty::Slice(_) | Ty::Str) {
                    let ptr =
                        builder.ins().load(types::I64, MemFlagsData::trusted(), addr, 0);
                    return pat_cond(builder, module, shared, state, &pr.pat, inner, ptr);
                }
            }
            pat_cond(builder, module, shared, state, &pr.pat, ty, addr)
        }
        syn::Pat::Type(pt) => pat_cond(builder, module, shared, state, &pt.pat, ty, addr),
        _ => Err("unsupported match pattern".to_string()),
    }
}

fn lower_match(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    m: &syn::ExprMatch,
    expected: Option<&Ty>,
) -> Result<Val, String> {
    let dest = state.dest_hint.take();
    // Scrutinee expected type for the sail candidate idiom
    // `match <opt> { Some(result) => result, None => .. }`:
    // the identity arm fixes the scrutinee as
    // Option<result type> exactly (aggregate result types
    // admit no coercion, so the payload type is the result
    // type in any valid program). Passing it down lets the
    // scrutinee's if/match nests skip result-type join
    // inference, which otherwise rescans the remaining
    // candidate chain at every level (quadratic lowering).
    let scrut_expected: Option<Ty> = expected.and_then(|r| {
        if r.is_scalar() || r.is_unit() {
            return None;
        }
        let mut some_identity = false;
        let mut has_none = false;
        for arm in &m.arms {
            match &arm.pat {
                syn::Pat::TupleStruct(ts)
                    if ts.path.segments.last().map(|x| x.ident.to_string()).as_deref()
                        == Some("Some")
                        && ts.elems.len() == 1 =>
                {
                    if let syn::Pat::Ident(pi) = &ts.elems[0] {
                        if pi.by_ref.is_none() && pi.subpat.is_none() {
                            if let syn::Expr::Path(p) = &*arm.body {
                                if p.path.segments.len() == 1
                                    && p.path.segments[0].ident == pi.ident
                                {
                                    some_identity = true;
                                }
                            }
                        }
                    }
                }
                syn::Pat::Ident(pi) if pi.ident == "None" => has_none = true,
                syn::Pat::Path(p)
                    if p.path.segments.last().map(|x| x.ident.to_string()).as_deref()
                        == Some("None") =>
                {
                    has_none = true
                }
                _ => {}
            }
        }
        if some_identity && has_none {
            Some(Ty::Option(Box::new(r.clone())))
        } else {
            None
        }
    });
    let scrut_checkpoint = state.next_local_idx;
    state.dest_hint = None;
    let scrut = lower_expr(
        builder,
        module,
        shared,
        state,
        &m.expr,
        scrut_expected.as_ref(),
    )?;
    state.dest_hint = None;
    let scrut_ty = scrut.ty.clone();
    let mut scrut_addr = match &scrut.kind {
        ValKind::Addr(a) => *a,
        ValKind::Scalar(_) => {
            let tmp = alloc_local(builder, state, &scrut_ty, shared.model)?;
            store_scalar(builder, &scrut, tmp)?;
            tmp
        }
        ValKind::EnumConst { .. } => {
            let tmp = alloc_local(builder, state, &scrut_ty, shared.model)?;
            store_value_state(builder, module, shared, state, &scrut, tmp)?;
            tmp
        }
        ValKind::Unit => alloc_local(builder, state, &scrut_ty, shared.model)?,
    };
    // Scrutinee compaction: a plain-data scrutinee produced
    // by a value expression (block/if/match/call/...) sits
    // in a temp slot, but every let/temp its evaluation
    // allocated stays below the arm floor, so nested
    // matches accumulate scrutinee temps per level (sail
    // encdec: peak >4096 slots). Copy the value down to
    // the first slot its evaluation allocated and restore
    // the bump pointer past just the value: arms and
    // deeper nests reuse the rest. Restricted to plain
    // data (no pointer into a reclaimed temp), no `ref`
    // bindings (they point into the scrutinee place), and
    // a non-place scrutinee expression (a place scrutinee
    // allocates no temps and its bindings must alias the
    // place). The copy destination lies within the extent
    // the scrutinee evaluation already allocated, so no
    // live outer slot is touched; emit_copy is memmove,
    // so overlap with the source temp is defined.
    let mut scrut_compacted: Option<usize> = None;
    {
        let scrut_is_place = {
            fn is_place(e: &syn::Expr) -> bool {
                match e {
                    syn::Expr::Path(_) | syn::Expr::Field(_) | syn::Expr::Index(_) => true,
                    syn::Expr::Unary(u) => matches!(u.op, syn::UnOp::Deref(_)),
                    syn::Expr::Paren(p) => is_place(&p.expr),
                    syn::Expr::Group(g) => is_place(&g.expr),
                    _ => false,
                }
            }
            is_place(&m.expr)
        };
        let scrut_slots = slots_for_ty(&scrut_ty, shared.model);
        if !scrut_is_place
            && !scrut_ty.is_unit()
            && ty_is_plain_data(&scrut_ty, shared.model, 0)
            && !m.arms.iter().any(|a| pat_has_ref_binding(&a.pat))
            && state.next_local_idx > scrut_checkpoint + scrut_slots
        {
            let dst = state.local_addrs[scrut_checkpoint];
            if scrut_addr != dst {
                let v = Val {
                    ty: scrut_ty.clone(),
                    kind: ValKind::Addr(scrut_addr),
                };
                store_value_state(builder, module, shared, state, &v, dst)?;
                scrut_addr = dst;
            }
            state.next_local_idx = scrut_checkpoint + scrut_slots;
            scrut_compacted = Some(scrut_checkpoint);
        }
    }
    let mut result_ty = expected.cloned().filter(|t| !t.is_unit());
    if result_ty.is_none() {
        // `match .. { A => None, B => Some(x) }` with no expected
        // type: the first arm would default None to
        // Option<usize>. Pre-infer from a later arm whose body
        // type is statically known (Some(..), struct lit, ...).
        for arm in &m.arms {
            if let Some(t) = infer_expr_ty(shared, state, &arm.body) {
                // Only Option results need this (None default);
                // other inferred types may be wrong (e.g. a
                // comparison arm inferring the operand type).
                if t.is_option()
                    && (!matches!(&t, Ty::Option(e) if **e == Ty::Int(IntTy::usize()))
                        || matches!(&*arm.body, syn::Expr::Call(_)))
                {
                    result_ty = Some(t);
                    break;
                }
            }
        }
    }
    if result_ty.is_none() {
        // Join all arm types up front (same truncation hazard
        // as lower_if: first arm literal, later arm u64).
        let mut acc: Option<Ty> = None;
        let mut joinable = !m.arms.is_empty();
        for arm in &m.arms {
            match infer_branch_ty(shared, state, &arm.body) {
                Some(t) if !t.is_unit() => {
                    acc = Some(match acc.take() {
                        None => t,
                        Some(prev) => match join_result_ty(&prev, &t) {
                            Some(j) => j,
                            None => {
                                joinable = false;
                                break;
                            }
                        },
                    });
                }
                _ => {
                    joinable = false;
                    break;
                }
            }
        }
        if joinable {
            result_ty = acc;
        }
    }
    let mut result_addr: Option<Value> = None;
    // Slot reuse across arms: cond/guard/body temps of one arm
    // are dead once its result is stored (pattern bindings are
    // scoped to the arm), so every arm allocates from the same
    // floor. The result slot is pre-allocated below the floor
    // when its type is known; when an arm discovers it, the
    // floor rises past that arm's temps + result slot.
    let mut dest_shared = false;
    if let Some(t) = &result_ty {
        result_addr = Some(match dest_for_result(&dest, t) {
            Some(addr) => {
                dest_shared = true;
                addr
            }
            None => alloc_local(builder, state, t, shared.model)?,
        });
    }
    let mut floor = state.next_local_idx;
    let mut result_end: Option<usize> = result_addr.map(|_| floor);
    let merge_block = new_block(builder, state);
    let arms = &m.arms;
    for (ai, arm) in arms.iter().enumerate() {
        state.next_local_idx = floor;
        // A no-binding arm body may reuse the compacted
        // scrutinee slot itself (the scrutinee is dead
        // once condition/guard are evaluated), but only
        // when the result slot is the shared destination:
        // otherwise body temps could overwrite the local
        // result slot sitting above the scrutinee.
        let body_floor: Option<usize> = if dest_shared && pat_binds_nothing(&arm.pat) {
            scrut_compacted
        } else {
            None
        };
        let is_last = ai + 1 == arms.len();
        // Determine whether this arm is a wildcard/binding (always matches)
        // and, if not, the condition under which it matches.
        let mut bind_ident: Option<String> = None;
        let mut cond: Option<Value> = None;
        match &arm.pat {
            syn::Pat::Wild(_) => {}
            syn::Pat::Ident(pi) => {
                let ident = pi.ident.to_string();
                if pi.subpat.is_some() {
                    // `y @ 10..=19`: the subpattern test is the
                    // arm condition (previously ignored, making
                    // the arm always match).
                    cond = pat_cond(
                        builder,
                        module,
                        shared,
                        state,
                        &arm.pat,
                        &scrut_ty,
                        scrut_addr,
                    )?;
                    bind_ident = Some(ident);
                } else if scrut_ty.is_option() && ident == "None" {
                    cond = Some(res_is_ok(builder, scrut_addr));
                } else if scrut_ty.is_enum() {
                    let ename = match &scrut_ty {
                        Ty::Enum(n) | Ty::EnumInst(n, _) => n.clone(),
                        _ => unreachable!(),
                    };
                    if shared
                        .model
                        .enums
                        .get(&ename)
                        .map(|ed| ed.variants.iter().any(|v| v == &ident))
                        .unwrap_or(false)
                    {
                        let ekey = scrut_ty.key();
                        let key = format!("ty.{ekey}.v.{ident}.tag");
                        let tag = load_layout(builder, shared, state, &key)?;
                        let actual = enum_tag_with_state(
                            builder,
                            module,
                            shared,
                            state,
                            &ekey,
                            &Val {
                                ty: scrut_ty.clone(),
                                kind: ValKind::Addr(scrut_addr),
                            },
                        )?;
                        cond = Some(builder.ins().icmp(IntCC::Equal, actual, tag));
                    } else if const_pat_value(shared, state, &ident)?.is_some() {
                        return Err(format!(
                            "const pattern `{ident}` on enum scrutinee"
                        ));
                    } else {
                        bind_ident = Some(ident);
                    }
                } else if pi.by_ref.is_some() || pi.mutability.is_some() {
                    if const_pat_value(shared, state, &ident)?.is_some() {
                        return Err(format!(
                            "pattern binding `{ident}` shadows an in-scope const"
                        ));
                    }
                    bind_ident = Some(ident);
                } else {
                    match const_pat_value(shared, state, &ident)? {
                        Some(v) if scrut_ty.is_scalar() => {
                            cond = Some(const_pat_cond(
                                builder,
                                &scrut_ty,
                                scrut_addr,
                                v,
                            )?);
                        }
                        Some(_) => {
                            return Err(format!(
                                "const pattern `{ident}` on non-scalar scrutinee {}",
                                scrut_ty.key()
                            ));
                        }
                        None => bind_ident = Some(ident),
                    }
                }
            }
            syn::Pat::Path(p) => {
                let segs: Vec<String> = p
                    .path
                    .segments
                    .iter()
                    .map(|x| x.ident.to_string())
                    .collect();
                let vname = segs.last().cloned().unwrap_or_default();
                let is_none_path = vname == "None"
                    && (segs.len() == 1
                        || segs.get(segs.len() - 2).map(|x| x.as_str()) == Some("Option"));
                if scrut_ty.is_option() && is_none_path {
                    cond = Some(res_is_ok(builder, scrut_addr));
                } else if scrut_ty.is_enum() {
                    let ekey = scrut_ty.key();
                    let key = format!("ty.{ekey}.v.{vname}.tag");
                    let tag = load_layout(builder, shared, state, &key)?;
                    let actual = enum_tag_with_state(
                        builder,
                        module,
                        shared,
                        state,
                        &ekey,
                        &Val {
                            ty: scrut_ty.clone(),
                            kind: ValKind::Addr(scrut_addr),
                        },
                    )?;
                    cond = Some(builder.ins().icmp(IntCC::Equal, actual, tag));
                } else {
                    let v = const_pat_path_value(shared, state, &segs)?;
                    if !scrut_ty.is_scalar() {
                        return Err(format!(
                            "const pattern path `{}` on non-scalar scrutinee {}",
                            segs.join("::"),
                            scrut_ty.key()
                        ));
                    }
                    cond = Some(const_pat_cond(builder, &scrut_ty, scrut_addr, v)?);
                }
            }
            syn::Pat::TupleStruct(_) | syn::Pat::Struct(_) | syn::Pat::Range(_) => {
                // pat_cond covers Option/Result/enum/plain-struct
                // discriminants plus inner pattern tests (the
                // previous inline arms ignored inner tests like
                // `Some(0)`).
                cond = pat_cond(builder, module, shared, state, &arm.pat, &scrut_ty, scrut_addr)?;
            }
            syn::Pat::Reference(pr) => {
                // `match &x { &Some(y) => .. }`: a thin-reference
                // Val carries the pointee address directly.
                match &scrut_ty {
                    Ty::Ref(inner) | Ty::RefMut(inner)
                        if !matches!(inner.as_ref(), Ty::Slice(_) | Ty::Str) =>
                    {
                        cond =
                            pat_cond(builder, module, shared, state, &pr.pat, inner, scrut_addr)?;
                    }
                    _ => return Err("reference pattern on non-reference scrutinee".to_string()),
                }
            }
            syn::Pat::Lit(pl) => {
                if !scrut_ty.is_scalar() {
                    return Err(format!(
                        "literal match pattern on non-scalar {}",
                        scrut_ty.key()
                    ));
                }
                let lit_val = lower_lit(builder, module, shared, state, pl, Some(&scrut_ty))?;
                let lv = load_scalar(builder, &lit_val)?;
                let sv = builder
                    .ins()
                    .load(cl_type(&scrut_ty)?, MemFlagsData::trusted(), scrut_addr, 0);
                cond = Some(builder.ins().icmp(IntCC::Equal, sv, lv));
            }
            syn::Pat::Or(po) => {
                // Complex subpatterns (ranges, nested
                // destructuring) go through pat_cond; the
                // inline path below covers plain
                // literal/const/variant alternatives.
                let complex = po.cases.iter().any(|c| {
                    !matches!(
                        c,
                        syn::Pat::Wild(_)
                            | syn::Pat::Lit(_)
                            | syn::Pat::Path(_)
                            | syn::Pat::Ident(_)
                    )
                });
                if complex || (!scrut_ty.is_scalar() && !scrut_ty.is_enum()) {
                    cond = pat_cond(builder, module, shared, state, &arm.pat, &scrut_ty, scrut_addr)?;
                } else {
                let sv = if scrut_ty.is_scalar() {
                    builder
                        .ins()
                        .load(cl_type(&scrut_ty)?, MemFlagsData::trusted(), scrut_addr, 0)
                } else {
                    builder.ins().iconst(types::I64, 0)
                };
                let mut acc: Option<Value> = None;
                let mut always = false;
                for case in &po.cases {
                    let c = match case {
                        syn::Pat::Wild(_) => {
                            always = true;
                            break;
                        }
                        syn::Pat::Lit(pl) => {
                            let lit_val = lower_lit(builder, module, shared, state, pl, Some(&scrut_ty))?;
                            let lv = load_scalar(builder, &lit_val)?;
                            builder.ins().icmp(IntCC::Equal, sv, lv)
                        }
                        syn::Pat::Path(pp) => {
                            let segs: Vec<String> = pp
                                .path
                                .segments
                                .iter()
                                .map(|x| x.ident.to_string())
                                .collect();
                            let vname = segs.last().cloned().unwrap_or_default();
                            if scrut_ty.is_enum() {
                                let ekey = scrut_ty.key();
                                let key = format!("ty.{ekey}.v.{vname}.tag");
                                let tag = load_layout(builder, shared, state, &key)?;
                                let actual = enum_tag_with_state(
                                    builder,
                                    module,
                                    shared,
                                    state,
                                    &ekey,
                                    &Val {
                                        ty: scrut_ty.clone(),
                                        kind: ValKind::Addr(scrut_addr),
                                    },
                                )?;
                                builder.ins().icmp(IntCC::Equal, actual, tag)
                            } else if scrut_ty.is_scalar() {
                                let v = const_pat_path_value(shared, state, &segs)?;
                                let cv = emit_iconst(builder, &scrut_ty, v)?;
                                builder.ins().icmp(IntCC::Equal, sv, cv)
                            } else {
                                return Err(format!(
                                    "unsupported or-pattern path `{vname}`"
                                ));
                            }
                        }
                        syn::Pat::Ident(pi) => {
                            let name = pi.ident.to_string();
                            if scrut_ty.is_enum()
                                && pi.by_ref.is_none()
                                && pi.subpat.is_none()
                                && enum_variant_fields(shared, &scrut_ty, &name)
                                    .is_some()
                            {
                                let ekey = scrut_ty.key();
                                let key = format!("ty.{ekey}.v.{name}.tag");
                                let tag = load_layout(builder, shared, state, &key)?;
                                let actual = enum_tag_with_state(
                                    builder,
                                    module,
                                    shared,
                                    state,
                                    &ekey,
                                    &Val {
                                        ty: scrut_ty.clone(),
                                        kind: ValKind::Addr(scrut_addr),
                                    },
                                )?;
                                builder.ins().icmp(IntCC::Equal, actual, tag)
                            } else if scrut_ty.is_scalar()
                                && pi.by_ref.is_none()
                                && pi.mutability.is_none()
                                && pi.subpat.is_none()
                            {
                                match const_pat_value(shared, state, &name)? {
                                    Some(v) => {
                                        let cv = emit_iconst(builder, &scrut_ty, v)?;
                                        builder.ins().icmp(IntCC::Equal, sv, cv)
                                    }
                                    None => {
                                        return Err(
                                            "unsupported or-pattern".to_string()
                                        );
                                    }
                                }
                            } else {
                                return Err("unsupported or-pattern".to_string());
                            }
                        }
                        _ => return Err("unsupported or-pattern".to_string()),
                    };
                    acc = Some(match acc {
                        Some(a) => builder.ins().bor(a, c),
                        None => c,
                    });
                }
                if !always {
                    cond = acc;
                }
                }
            }
            syn::Pat::Tuple(_) => {
                cond = pat_cond(builder, module, shared, state, &arm.pat, &scrut_ty, scrut_addr)?;
            }
            _ => return Err("unsupported match pattern".to_string()),
        };

        let body_block = new_block(builder, state);
        let guard = arm.guard.as_ref().map(|(_, g)| &**g);
        if let Some(c) = cond {
            let next_block = if is_last {
                None
            } else {
                Some(new_block(builder, state))
            };
            // Pattern matched: evaluate the guard (if any) before
            // committing to the arm body.
            let target_block = if guard.is_some() {
                new_block(builder, state)
            } else {
                body_block
            };
            if let Some(nb) = next_block {
                builder.ins().brif(c, target_block, &[], nb, &[]);
                switch_block(builder, state, target_block);
                if guard.is_some() {
                    let gv = lower_guard(builder, module, shared, state, arm, &scrut_ty, scrut_addr)?;
                    builder.ins().brif(gv, body_block, &[], nb, &[]);
                    switch_block(builder, state, body_block);
                }
                lower_match_arm(
                    builder,
                    module,
                    shared,
                    state,
                    arm,
                    &scrut_ty,
                    scrut_addr,
                    &mut result_ty,
                    &mut result_addr,
                    &mut result_end,
                    merge_block,
                    &dest,
                    body_floor,
                )?;
                switch_block(builder, state, nb);
            } else {
                let fail_block = new_block(builder, state);
                builder.ins().brif(c, target_block, &[], fail_block, &[]);
                switch_block(builder, state, fail_block);
                let fc = builder.ins().iconst(types::I32, FAULT_NON_EXHAUSTIVE as i64);
                builder.ins().return_(&[fc]);
                state.terminated = true;
                switch_block(builder, state, target_block);
                if guard.is_some() {
                    let gv = lower_guard(builder, module, shared, state, arm, &scrut_ty, scrut_addr)?;
                    builder.ins().brif(gv, body_block, &[], fail_block, &[]);
                    switch_block(builder, state, body_block);
                }
                lower_match_arm(
                    builder,
                    module,
                    shared,
                    state,
                    arm,
                    &scrut_ty,
                    scrut_addr,
                    &mut result_ty,
                    &mut result_addr,
                    &mut result_end,
                    merge_block,
                    &dest,
                    body_floor,
                )?;
                break;
            }
        } else if guard.is_some() {
            // Wildcard/binding arm with a guard: matches only
            // when the guard holds; later arms stay reachable.
            let guard_block = new_block(builder, state);
            builder.ins().jump(guard_block, &[]);
            state.terminated = true;
            switch_block(builder, state, guard_block);
            let gv = lower_guard(builder, module, shared, state, arm, &scrut_ty, scrut_addr)?;
            if is_last {
                let fail_block = new_block(builder, state);
                builder.ins().brif(gv, body_block, &[], fail_block, &[]);
                switch_block(builder, state, fail_block);
                let fc = builder.ins().iconst(types::I32, FAULT_NON_EXHAUSTIVE as i64);
                builder.ins().return_(&[fc]);
                state.terminated = true;
                switch_block(builder, state, body_block);
                lower_match_arm(
                    builder,
                    module,
                    shared,
                    state,
                    arm,
                    &scrut_ty,
                    scrut_addr,
                    &mut result_ty,
                    &mut result_addr,
                    &mut result_end,
                    merge_block,
                    &dest,
                    body_floor,
                )?;
                break;
            } else {
                let nb = new_block(builder, state);
                builder.ins().brif(gv, body_block, &[], nb, &[]);
                switch_block(builder, state, body_block);
                lower_match_arm(
                    builder,
                    module,
                    shared,
                    state,
                    arm,
                    &scrut_ty,
                    scrut_addr,
                    &mut result_ty,
                    &mut result_addr,
                    &mut result_end,
                    merge_block,
                    &dest,
                    body_floor,
                )?;
                switch_block(builder, state, nb);
            }
        } else {
            // Wildcard or binding arm: always matches.
            builder.ins().jump(body_block, &[]);
            state.terminated = true;
            switch_block(builder, state, body_block);
            state.push_scope();
            if let Some(name) = bind_ident {
                state.bind(
                    name,
                    Local {
                        ty: scrut_ty.clone(),
                        addr: scrut_addr,
                    },
                );
                // `x @ pat` where pat always matches: bind pat's
                // names too.
                if let syn::Pat::Ident(pi) = &arm.pat {
                    if let Some((_, sub)) = &pi.subpat {
                        bind_pat_at(builder, module, shared, state, sub, &scrut_ty, scrut_addr)?;
                    }
                }
            } else if !matches!(&arm.pat, syn::Pat::Wild(_)) {
                // Always-matching destructuring pattern (plain
                // struct/tuple/reference): bind its names.
                bind_match_pat(builder, module, shared, state, arm, &scrut_ty, scrut_addr)?;
            }
            if let Some(bf) = body_floor {
                state.next_local_idx = bf;
            }
            if let (Some(t), Some(addr)) = (&result_ty, &result_addr) {
                state.dest_hint = Some((t.clone(), *addr));
            }
            let body_val = lower_expr(
                builder,
                module,
                shared,
                state,
                &arm.body,
                result_ty.as_ref(),
            )?;
            state.dest_hint = None;
            if result_ty.is_none() && !body_val.ty.is_unit() {
                result_ty = Some(body_val.ty.clone());
            }
            if let Some(t) = &result_ty {
                if result_addr.is_none() {
                    match dest_for_result(&dest, t) {
                        Some(addr) => result_addr = Some(addr),
                        None => {
                            result_addr = Some(alloc_local(builder, state, t, shared.model)?);
                            result_end = Some(state.next_local_idx);
                        }
                    }
                }
                if !state.terminated {
                    let v = coerce_val(builder, &body_val, t)?;
                    store_value_state(
                        builder,
                        module,
                        shared,
                        state,
                        &v,
                        result_addr.unwrap(),
                    )?;
                }
            }
            state.pop_scope();
            if !state.terminated {
                builder.ins().jump(merge_block, &[]);
                state.terminated = true;
            }
            break;
        }
        if let Some(end) = result_end {
            floor = floor.max(end);
        }
    }
    if let Some(end) = result_end {
        floor = floor.max(end);
    }
    state.next_local_idx = floor;
    switch_block(builder, state, merge_block);
    match (result_ty, result_addr) {
        (Some(t), Some(addr)) => load_from_addr(builder, &t, addr),
        _ => Ok(Val { ty: Ty::Unit, kind: ValKind::Unit }),
    }
}

fn bind_pat_at(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    pat: &syn::Pat,
    ty: &Ty,
    addr: Value,
) -> Result<(), String> {
    match pat {
        syn::Pat::Ident(pi) => {
            // `None` as a pattern is a variant, not a binding
            // (lower_match/pat_cond handle the condition). A
            // bare enum variant name is likewise a discriminant
            // test, not a binding. An in-scope const name (any
            // casing) is a const pattern, not a binding: the
            // guard/body reference resolves to the const.
            let is_variant = (ty.is_option() && pi.ident == "None")
                || (ty.is_enum()
                    && pi.subpat.is_none()
                    && enum_variant_fields(shared, ty, &pi.ident.to_string()).is_some());
            if !is_variant {
                let is_const =
                    const_pat_value(shared, state, &pi.ident.to_string())?.is_some();
                if is_const
                    && (pi.by_ref.is_some()
                        || pi.mutability.is_some()
                        || pi.subpat.is_some())
                {
                    return Err(format!(
                        "pattern binding `{}` shadows an in-scope const",
                        pi.ident
                    ));
                }
                if !is_const {
                    state.bind(pi.ident.to_string(), Local { ty: ty.clone(), addr });
                }
            }
            if let Some((_, sub)) = &pi.subpat {
                bind_pat_at(builder, module, shared, state, sub, ty, addr)?;
            }
            Ok(())
        }
        syn::Pat::Wild(_) | syn::Pat::Lit(_) | syn::Pat::Path(_) | syn::Pat::Range(_) => Ok(()),
        syn::Pat::Type(pt) => bind_pat_at(builder, module, shared, state, &pt.pat, ty, addr),
        syn::Pat::Reference(pr) => {
            // `Some(&(a, b))`: ty is &Tuple and addr holds the
            // reference value; dereference before binding. In
            // general `&pat` against &T binds pat against T at
            // the pointee; against a plain T (iterator element
            // places are already dereferenced) it binds in place.
            if let Ty::Ref(inner) | Ty::RefMut(inner) = ty {
                if !matches!(inner.as_ref(), Ty::Slice(_) | Ty::Str) {
                    let ptr = builder.ins().load(types::I64, MemFlagsData::trusted(), addr, 0);
                    return bind_pat_at(builder, module, shared, state, &pr.pat, inner, ptr);
                }
            }
            bind_pat_at(builder, module, shared, state, &pr.pat, ty, addr)
        }
        syn::Pat::Tuple(tp) => {
            let elems = ty
                .tuple_elems()
                .ok_or_else(|| "tuple pattern on non-tuple".to_string())?
                .to_vec();
            let offsets = tuple_offsets_dynamic(builder, shared, state, &elems)?;
            for (i, ep) in tp.elems.iter().enumerate() {
                let ety = elems.get(i).cloned().unwrap_or(Ty::Unknown);
                let eaddr = builder.ins().iadd(addr, offsets[i]);
                bind_pat_at(builder, module, shared, state, ep, &ety, eaddr)?;
            }
            Ok(())
        }
        syn::Pat::TupleStruct(ts) => {
            let vname = ts
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default();
            if let Some(ep) = ts.elems.first() {
                if let Some((elem, tmp)) =
                    payload_tmp(builder, module, shared, state, ty, addr, &vname)?
                {
                    return bind_pat_at(builder, module, shared, state, ep, &elem, tmp);
                }
            } else if payload_tmp(builder, module, shared, state, ty, addr, &vname)?.is_some() {
                return Ok(());
            }
            if ty.is_enum() {
                let Some((ekey, fields, _)) = enum_variant_fields(shared, ty, &vname) else {
                    return Err(format!("unknown variant `{vname}` in pattern"));
                };
                for (i, ep) in ts.elems.iter().enumerate() {
                    if matches!(ep, syn::Pat::Wild(_)) {
                        continue;
                    }
                    let fty = fields.get(i).cloned().unwrap_or(Ty::Unknown);
                    let faddr = enum_field_addr(builder, module, shared, state, &ekey, &vname, i, addr)?;
                    bind_pat_at(builder, module, shared, state, ep, &fty, faddr)?;
                }
                return Ok(());
            }
            if let Some((sname, sd)) = plain_struct_def(shared, ty) {
                for (i, ep) in ts.elems.iter().enumerate() {
                    let fd = sd
                        .fields
                        .get(i)
                        .ok_or_else(|| format!("tuple-struct pattern field {i} out of range"))?;
                    let faddr =
                        struct_field_addr(builder, shared, state, &sname, &fd.name, addr)?;
                    bind_pat_at(builder, module, shared, state, ep, &fd.ty, faddr)?;
                }
                return Ok(());
            }
            Err(format!("unsupported tuple-struct pattern `{vname}`"))
        }
        syn::Pat::Struct(ps) => {
            let vname = ps
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default();
            if ty.is_enum() {
                let Some((ekey, fields, field_names)) = enum_variant_fields(shared, ty, &vname)
                else {
                    return Err(format!("unknown variant `{vname}` in pattern"));
                };
                for fp in &ps.fields {
                    let member = match &fp.member {
                        syn::Member::Named(id) => id.to_string(),
                        syn::Member::Unnamed(_) => continue,
                    };
                    let Some(i) = field_names.iter().position(|n| n == &member) else {
                        return Err(format!("unknown field `{member}` in variant `{vname}`"));
                    };
                    if matches!(&*fp.pat, syn::Pat::Wild(_)) {
                        continue;
                    }
                    let fty = fields.get(i).cloned().unwrap_or(Ty::Unknown);
                    let faddr = enum_field_addr(builder, module, shared, state, &ekey, &vname, i, addr)?;
                    bind_pat_at(builder, module, shared, state, &fp.pat, &fty, faddr)?;
                }
                return Ok(());
            }
            if let Some((sname, sd)) = plain_struct_def(shared, ty) {
                for fp in &ps.fields {
                    let member = match &fp.member {
                        syn::Member::Named(id) => id.to_string(),
                        syn::Member::Unnamed(idx) => idx.index.to_string(),
                    };
                    let fd = sd
                        .fields
                        .iter()
                        .find(|x| x.name == member)
                        .ok_or_else(|| format!("unknown field `{member}` in struct pattern"))?;
                    let faddr =
                        struct_field_addr(builder, shared, state, &sname, &fd.name, addr)?;
                    bind_pat_at(builder, module, shared, state, &fp.pat, &fd.ty, faddr)?;
                }
                return Ok(());
            }
            Err(format!("unsupported struct pattern `{vname}`"))
        }
        syn::Pat::Or(po) => {
            // Binding through an or-pattern is only sound here
            // when no case binds (payload extraction differs per
            // variant); binding cases fall back honestly.
            let mut names = FastSet::default();
            for case in &po.cases {
                collect_pat_names(case, &mut names);
            }
            // Variant/const names collected above are not
            // bindings (at any casing); only reject when a
            // case would bind a name that is not a
            // variant/const test.
            for n in &names {
                let is_variant = (ty.is_option() && n == "None")
                    || (ty.is_enum()
                        && enum_variant_fields(shared, ty, n).is_some());
                if !is_variant
                    && const_pat_value(shared, state, n)?.is_none()
                {
                    return Err("unsupported or-pattern with bindings".to_string());
                }
            }
            Ok(())
        }
        _ => Err("unsupported nested pattern".to_string()),
    }
}

/// Bind a match pattern's names in the current scope. Shared
/// by guard evaluation and arm-body lowering (each binds in its
/// own block/scope; field-address helpers are pure).
fn bind_match_pat(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    arm: &syn::Arm,
    scrut_ty: &Ty,
    scrut_addr: Value,
) -> Result<(), String> {
    match &arm.pat {
        syn::Pat::Reference(pr)
            if matches!(scrut_ty, Ty::Ref(inner) | Ty::RefMut(inner) if !matches!(inner.as_ref(), Ty::Slice(_) | Ty::Str)) =>
        {
            // scrut_addr is the pointee (thin-ref Val convention).
            let inner = match scrut_ty {
                Ty::Ref(i) | Ty::RefMut(i) => (**i).clone(),
                _ => unreachable!(),
            };
            bind_pat_at(builder, module, shared, state, &pr.pat, &inner, scrut_addr)?;
        }
        syn::Pat::Tuple(_)
        | syn::Pat::Reference(_)
        | syn::Pat::Or(_)
        | syn::Pat::TupleStruct(_)
        | syn::Pat::Struct(_)
            if matches!(scrut_ty, Ty::Result(_, _))
                || plain_struct_def(shared, scrut_ty).is_some()
                || matches!(&arm.pat, syn::Pat::Tuple(_) | syn::Pat::Reference(_) | syn::Pat::Or(_)) =>
        {
            bind_pat_at(builder, module, shared, state, &arm.pat, scrut_ty, scrut_addr)?;
        }
        syn::Pat::Ident(_) => {
            // bind_pat_at applies the variant/const-pattern
            // rules: a const arm binds nothing, so guard/body
            // references resolve to the const value.
            bind_pat_at(builder, module, shared, state, &arm.pat, scrut_ty, scrut_addr)?;
        }
        syn::Pat::TupleStruct(ts) => {
            if matches!(scrut_ty, Ty::Result(_, _)) {
                bind_pat_at(
                    builder,
                    module,
                    shared,
                    state,
                    &arm.pat,
                    scrut_ty,
                    scrut_addr,
                )?;
            } else if scrut_ty.is_option() {
                if let Some(ep) = ts.elems.first() {
                    if let Some(elem) = scrut_ty.option_elem() {
                        let tmp = alloc_local(builder, state, elem, shared.model)?;
                        tagged_payload_copy(
                            builder, shared, state, &scrut_ty, scrut_addr, tmp, elem, 1,
                        )?;
                        bind_pat_at(builder, module, shared, state, ep, elem, tmp)?;
                    }
                }
            } else if scrut_ty.is_enum() {
                let vname = ts
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                let ekey = scrut_ty.key();
                let (ename, args) = match scrut_ty {
                    Ty::Enum(n) => (n.clone(), Vec::new()),
                    Ty::EnumInst(n, ts) => (n.clone(), ts.clone()),
                    _ => unreachable!(),
                };
                let ed = shared.model.enums.get(&ename).cloned();
                let raw_fields = ed
                    .as_ref()
                    .and_then(|e| e.variant_fields.get(&vname).cloned())
                    .unwrap_or_default();
                let mut map = FastMap::default();
                if let Some(e) = &ed {
                    for (tp, arg) in e.type_params.iter().zip(args.iter()) {
                        map.insert(tp.clone(), arg.clone());
                    }
                }
                let fields: Vec<Ty> = raw_fields
                    .iter()
                    .map(|t| subst_ty_simple(t, &map))
                    .collect();
                for (i, ep) in ts.elems.iter().enumerate() {
                    if !matches!(ep, syn::Pat::Wild(_)) {
                        let faddr = enum_field_addr(
                            builder, module, shared, state, &ekey, &vname, i, scrut_addr,
                        )?;
                        let fty = fields.get(i).cloned().unwrap_or(Ty::Unknown);
                        bind_pat_at(builder, module, shared, state, ep, &fty, faddr)?;
                    }
                }
            }
        }
        syn::Pat::Struct(ps) => {
            if scrut_ty.is_enum() {
                let vname = ps
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                let ekey = scrut_ty.key();
                let (ename, args) = match scrut_ty {
                    Ty::Enum(n) => (n.clone(), Vec::new()),
                    Ty::EnumInst(n, ts) => (n.clone(), ts.clone()),
                    _ => unreachable!(),
                };
                let ed = shared.model.enums.get(&ename).cloned();
                let raw_fields = ed
                    .as_ref()
                    .and_then(|e| e.variant_fields.get(&vname).cloned())
                    .unwrap_or_default();
                let field_names = ed
                    .as_ref()
                    .and_then(|e| e.variant_field_names.get(&vname).cloned())
                    .unwrap_or_default();
                let mut map = FastMap::default();
                if let Some(e) = &ed {
                    for (tp, arg) in e.type_params.iter().zip(args.iter()) {
                        map.insert(tp.clone(), arg.clone());
                    }
                }
                let fields: Vec<Ty> = raw_fields
                    .iter()
                    .map(|t| subst_ty_simple(t, &map))
                    .collect();
                for fp in &ps.fields {
                    let member = match &fp.member {
                        syn::Member::Named(id) => id.to_string(),
                        syn::Member::Unnamed(_) => continue,
                    };
                    let Some(i) = field_names.iter().position(|n| n == &member) else {
                        return Err(format!("unknown field `{member}` in variant `{vname}`"));
                    };
                    if !matches!(&*fp.pat, syn::Pat::Wild(_)) {
                        let faddr = enum_field_addr(
                            builder, module, shared, state, &ekey, &vname, i, scrut_addr,
                        )?;
                        let fty = fields.get(i).cloned().unwrap_or(Ty::Unknown);
                        bind_pat_at(builder, module, shared, state, &fp.pat, &fty, faddr)?;
                    }
                }
            }
        }
        _ => {}
    }
    Ok(())
}

fn lower_match_arm(
    builder: &mut FunctionBuilder,
    module: &mut ObjectModule,
    shared: &mut Shared,
    state: &mut State,
    arm: &syn::Arm,
    scrut_ty: &Ty,
    scrut_addr: Value,
    result_ty: &mut Option<Ty>,
    result_addr: &mut Option<Value>,
    result_end: &mut Option<usize>,
    merge_block: Block,
    dest: &Option<(Ty, Value)>,
    body_floor: Option<usize>,
) -> Result<(), String> {
    state.push_scope();
    bind_match_pat(builder, module, shared, state, arm, scrut_ty, scrut_addr)?;
    // Binding extraction has read the scrutinee; a
    // no-binding arm body may now reuse its slot.
    if let Some(bf) = body_floor {
        state.next_local_idx = bf;
    }
    if let (Some(t), Some(addr)) = (result_ty.as_ref(), result_addr.as_ref()) {
        state.dest_hint = Some((t.clone(), *addr));
    }
    let body_val = lower_expr(
        builder,
        module,
        shared,
        state,
        &arm.body,
        result_ty.as_ref(),
    )?;
    state.dest_hint = None;
    if result_ty.is_none() && !body_val.ty.is_unit() {
        *result_ty = Some(body_val.ty.clone());
    }
    if let Some(t) = result_ty.as_ref() {
        if result_addr.is_none() {
            match dest_for_result(dest, t) {
                Some(addr) => *result_addr = Some(addr),
                None => {
                    *result_addr = Some(alloc_local(builder, state, t, shared.model)?);
                    *result_end = Some(state.next_local_idx);
                }
            }
        }
        if !state.terminated {
            store_value_state(
                builder,
                module,
                shared,
                state,
                &body_val,
                result_addr.unwrap(),
            )?;
        }
    }
    state.pop_scope();
    if !state.terminated {
        builder.ins().jump(merge_block, &[]);
        state.terminated = true;
    }
    Ok(())
}

pub(crate) const CACHE_VERSION: &str = "55";



/// Per-function object cache. Failures are cached too:
/// a function that cannot lower would otherwise be retried
/// on every emit (Nova: ~383 helpers, ~7s of warm emit).
/// The key covers body, signature and the model context
/// hash, so a cached failure is exact; infrastructure
/// errors (object builder/emit) are not cached.
///
/// An aggregate index (meta_index.json) mirrors the
/// per-key cache files so a warm emit reads one index
/// instead of ~3 files per function, and records which
/// key produced each object file so unchanged objects
/// already in place are not re-read. Per-key files remain
/// the fallback when the index is missing or stale.
#[derive(Clone, Serialize, Deserialize)]
struct CacheEntry {
    part: Option<CodegenOutput>,
    err: Option<String>,
    size: u64,
}

#[derive(Serialize, Deserialize)]
struct CacheIndexFile {
    version: String,
    parts: BTreeMap<String, CacheEntry>,
    objects: BTreeMap<String, (String, u64)>,
}

struct CacheIndex {
    parts: BTreeMap<String, CacheEntry>,
    objects: BTreeMap<String, (String, u64)>,
    dirty: bool,
}

thread_local! {
    static RESIDENT_INDEX: std::cell::RefCell<Option<(std::path::PathBuf, CacheIndex)>> =
        const { std::cell::RefCell::new(None) };
}

fn resident_index_take(cache_dir: &Path) -> Option<CacheIndex> {
    RESIDENT_INDEX.with(|m| {
        let mut slot = m.borrow_mut();
        if slot.as_ref().map(|(d, _)| d.as_path()) == Some(cache_dir) {
            slot.take().map(|(_, idx)| idx)
        } else {
            None
        }
    })
}

fn resident_index_put(cache_dir: &Path, idx: CacheIndex) {
    RESIDENT_INDEX.with(|m| {
        *m.borrow_mut() = Some((cache_dir.to_path_buf(), idx));
    });
}

impl CacheIndex {
    fn load(cache_dir: &Path) -> CacheIndex {
        // Resident session: keep the parsed index in memory
        // between emits (1.4 MB JSON on Nova) instead of
        // re-reading/re-parsing it. Ownership moves out on
        // load and back on save; an emit that errors before
        // save just falls back to the disk copy next time.
        if crate::resident::enabled() {
            if let Some(idx) = resident_index_take(cache_dir) {
                return idx;
            }
        }
        let path = cache_dir.join("meta_index.json");
        if let Ok(text) = std::fs::read_to_string(&path) {
            if let Ok(f) = serde_json::from_str::<CacheIndexFile>(&text) {
                if f.version == CACHE_VERSION {
                    return CacheIndex {
                        parts: f.parts,
                        objects: f.objects,
                        dirty: false,
                    };
                }
            }
        }
        CacheIndex {
            parts: BTreeMap::new(),
            objects: BTreeMap::new(),
            dirty: false,
        }
    }

    fn save(&mut self, cache_dir: &Path, expected: &FastSet<String>) {
        self.objects.retain(|name, _| {
            let keep = expected.contains(name);
            if !keep {
                self.dirty = true;
            }
            keep
        });
        if !self.dirty {
            return;
        }
        let f = CacheIndexFile {
            version: CACHE_VERSION.to_string(),
            parts: self.parts.clone(),
            objects: self.objects.clone(),
        };
        if let Ok(text) = serde_json::to_string(&f) {
            let tmp = cache_dir.join("meta_index.json.tmp");
            if std::fs::write(&tmp, text).is_ok() {
                let _ = std::fs::rename(&tmp, cache_dir.join("meta_index.json"));
            }
        }
    }

    /// Resident session: hand the index back to the memo
    /// after save (disk copy already written by save()).
    fn resident_stash(&mut self, cache_dir: &Path) {
        if crate::resident::enabled() {
            let idx = CacheIndex {
                parts: std::mem::take(&mut self.parts),
                objects: std::mem::take(&mut self.objects),
                dirty: false,
            };
            resident_index_put(cache_dir, idx);
        }
    }
}

enum CacheLoad {
    /// Object bytes to write if different from out file.
    Hit(Vec<u8>, CodegenOutput),
    /// Object already in place in out_dir, unchanged.
    InPlace(CodegenOutput),
    Failed(String),
    Miss,
}

fn cache_load(
    index: &mut CacheIndex,
    cache_dir: &Path,
    out_dir: &Path,
    key: &str,
    fname: &str,
) -> Result<CacheLoad, String> {
    if let Some(entry) = index.parts.get(key).cloned() {
        if let Some(err) = entry.err {
            return Ok(CacheLoad::Failed(err));
        }
        let part = entry.part.expect("cache entry part or err");
        let in_place = index
            .objects
            .get(fname)
            .map(|(k, size)| {
                k == key
                    && *size == entry.size
                    && std::fs::metadata(out_dir.join(fname))
                        .map(|md| md.len() == entry.size)
                        .unwrap_or(false)
            })
            .unwrap_or(false);
        if in_place {
            return Ok(CacheLoad::InPlace(part));
        }
        let obj_cache = cache_dir.join(format!("{key}.o"));
        if let Ok(bytes) = std::fs::read(&obj_cache) {
            index
                .objects
                .insert(fname.to_string(), (key.to_string(), entry.size));
            index.dirty = true;
            return Ok(CacheLoad::Hit(bytes, part));
        }
        // Index without its object file: fall through to
        // per-key files / recompile.
        index.parts.remove(key);
        index.dirty = true;
    }
    let meta_cache = cache_dir.join(format!("{key}.json"));
    if let Ok(meta) = std::fs::read_to_string(&meta_cache) {
        let obj_cache = cache_dir.join(format!("{key}.o"));
        let bytes = std::fs::read(&obj_cache)
            .map_err(|e| format!("read cache {}: {e}", obj_cache.display()))?;
        let part: CodegenOutput = serde_json::from_str(&meta)
            .map_err(|e| format!("parse cache meta {}: {e}", meta_cache.display()))?;
        index.parts.insert(
            key.to_string(),
            CacheEntry {
                part: Some(part.clone()),
                err: None,
                size: bytes.len() as u64,
            },
        );
        index
            .objects
            .insert(fname.to_string(), (key.to_string(), bytes.len() as u64));
        index.dirty = true;
        return Ok(CacheLoad::Hit(bytes, part));
    }
    let err_cache = cache_dir.join(format!("{key}.err"));
    if let Ok(msg) = std::fs::read_to_string(&err_cache) {
        index.parts.insert(
            key.to_string(),
            CacheEntry {
                part: None,
                err: Some(msg.clone()),
                size: 0,
            },
        );
        index.dirty = true;
        return Ok(CacheLoad::Failed(msg));
    }
    Ok(CacheLoad::Miss)
}

fn cache_store(
    index: &mut CacheIndex,
    cache_dir: &Path,
    key: &str,
    fname: &str,
    bytes: &[u8],
    part: &CodegenOutput,
) -> Result<(), String> {
    let obj_cache = cache_dir.join(format!("{key}.o"));
    std::fs::write(&obj_cache, bytes)
        .map_err(|e| format!("write cache {}: {e}", obj_cache.display()))?;
    let meta = serde_json::to_string(part)
        .map_err(|e| format!("serialize cache meta: {e}"))?;
    let meta_cache = cache_dir.join(format!("{key}.json"));
    std::fs::write(&meta_cache, meta)
        .map_err(|e| format!("write cache meta {}: {e}", meta_cache.display()))?;
    let _ = std::fs::remove_file(cache_dir.join(format!("{key}.err")));
    index.parts.insert(
        key.to_string(),
        CacheEntry {
            part: Some(part.clone()),
            err: None,
            size: bytes.len() as u64,
        },
    );
    index
        .objects
        .insert(fname.to_string(), (key.to_string(), bytes.len() as u64));
    index.dirty = true;
    Ok(())
}

fn cache_store_failure(index: &mut CacheIndex, cache_dir: &Path, key: &str, err: &str) {
    if err.contains("object builder") || err.contains("emit object") {
        return;
    }
    let _ = std::fs::write(cache_dir.join(format!("{key}.err")), err);
    index.parts.insert(
        key.to_string(),
        CacheEntry {
            part: None,
            err: Some(err.to_string()),
            size: 0,
        },
    );
    index.dirty = true;
}

/// Body fingerprint for cache keys: the fragment hash
/// when lazy, else token hash of the real body. Both are
/// the same token-hash definition.
fn body_hash(info: &Option<crate::model::BodyInfo>, body: &syn::Block) -> u64 {
    match info {
        Some(info) => info.hash,
        None => crate::parse_cache::body_token_hash(body),
    }
}

fn materialized_action(action: &ActionDef) -> Result<std::borrow::Cow<'_, ActionDef>, String> {
    match &action.body_info {
        Some(info) if action.body.stmts.is_empty() => {
            let mut a = action.clone();
            a.body = info.materialize()?;
            Ok(std::borrow::Cow::Owned(a))
        }
        _ => Ok(std::borrow::Cow::Borrowed(action)),
    }
}

fn plain_method_cache_key(pm: &PlainMethodDef, ctx: u64) -> String {
    use std::fmt::Write as _;
    // Fault codes are a pure function of entry identity
    // (see alloc_fault), so the key needs no counter state.
    let mut s = format!(
        "plain|{}|{}|{}|{}|{:?}|{}|",
        cache_version_tag(), ctx, pm.comp, pm.name, pm.self_kind,
        pm.ret.key()
    );
    for (n, t) in &pm.args {
        let _ = write!(s, "{}:{},", n, t.key());
    }
    let _ = write!(s, "|{:016x}", body_hash(&pm.body_info, &pm.body));
    format!("{:016x}", crate::hash::fast_hash_str(&s))
}

fn context_hash(model: &Model) -> u64 {
    use std::fmt::Write as _;
    let mut s = String::new();
    for (name, sd) in &model.structs {
        let _ = write!(s, "S{}|{}|{}|{}|{}|{}|", name, sd.is_component, sd.rust_name, sd.rust_path, sd.is_generic, sd.type_params.join(","));
        for f in &sd.fields {
            let _ = write!(s, "{}:{}:{:?};", f.name, f.ty.key(), f.class);
        }
        let _ = write!(s, "|{}|", sd.const_params.join(","));
    }
    for (name, ed) in &model.enums {
        let _ = write!(s, "E{}|{}|{}|{}|", name, ed.rust_path, ed.is_generic, ed.type_params.join(","));
        for v in &ed.variants {
            let _ = write!(s, "{};", v);
        }
        for (v, ts) in &ed.variant_fields {
            let _ = write!(s, "{}:", v);
            for t in ts {
                let _ = write!(s, "{},", t.key());
            }
        }
    }
    for (name, c) in &model.consts {
        let _ = write!(s, "C{}:{}:{}:{};", name, c.ty.key(), c.value, c.value_known);
    }
    for (name, c) in &model.components {
        let _ = write!(s, "K{}|{}|{}|{}|{}|{}|", name, c.module_path.join("::"), c.rust_path, c.rust_name, c.synth, c.is_generic);
        for f in &c.fields {
            let _ = write!(s, "{}:{}:{:?};", f.name, f.ty.key(), f.class);
        }
        let _ = write!(s, "|{}|{}|", c.type_params.join(","), c.const_params.join(","));
        for (n, t) in &c.const_param_types {
            let _ = write!(s, "{}:{},", n, t.key());
        }
        for (n, t, v) in &c.const_args {
            let _ = write!(s, "{}:{}={},", n, t.key(), v);
        }
        for (n, t) in &c.type_args {
            let _ = write!(s, "{}:{},", n, t.key());
        }
    }
    for inst in &model.instantiations {
        let _ = write!(s, "I{}|{}|{}|", inst.comp_name, inst.mangled, inst.type_args.iter().map(|t| t.key()).collect::<Vec<_>>().join(","));
        for (n, t, v) in &inst.const_args {
            let _ = write!(s, "{}:{}={},", n, t.key(), v);
        }
    }
    for (name, h) in &model.helper_fns {
        let _ = write!(s, "H{}|{:?}|{}|{}|{}|{:?}|", name, h.module, h.is_generic, h.ret.key(), h.args.iter().map(|(n, t)| format!("{n}:{}", t.key())).collect::<Vec<_>>().join(","), h.generic_order);
        for (n, t) in &h.const_param_types {
            let _ = write!(s, "{}:{},", n, t.key());
        }
    }
    for (name, hs) in &model.helper_overloads {
        let _ = write!(s, "O{}|", name);
        for h in hs {
            let _ = write!(s, "{:?}:{}:{}:{}|", h.module, h.is_generic, h.ret.key(), h.args.iter().map(|(n, t)| format!("{n}:{}", t.key())).collect::<Vec<_>>().join(","));
        }
    }
    for ((c, m), pm) in &model.plain_methods {
        let _ = write!(s, "P{}::{}|{:?}|{}|{}|", c, m, pm.self_kind, pm.ret.key(), pm.args.iter().map(|(n, t)| format!("{n}:{}", t.key())).collect::<Vec<_>>().join(","));
    }
    let mut aliases: Vec<_> = model.type_aliases.iter().collect();
    aliases.sort();
    for (k, v) in aliases {
        let _ = write!(s, "A{}={};", k, v);
    }
    for (k, a) in &model.alias_defs {
        let _ = write!(s, "AL{}|{}|{}|{:?}|{}|", k, a.rust_path, a.target_name, a.params, a.ambiguous);
    }
    for ((c, m), pm) in &model.generic_plain_methods {
        let _ = write!(s, "GP{}::{}|{:?}|{}|{}|", c, m, pm.self_kind, pm.ret.key(), pm.args.iter().map(|(n, t)| format!("{n}:{}", t.key())).collect::<Vec<_>>().join(","));
    }
    for si in &model.struct_instantiations {
        let _ = write!(s, "SI{}|{}|{}|{:?}|", si.base, si.mangled, si.type_args.iter().map(|t| t.key()).collect::<Vec<_>>().join(","), si.const_args);
    }
    for (k, g) in &model.generic_structs {
        let _ = write!(s, "G{}|{}|{:?}|", k, g.is_enum, g.params);
    }
    crate::hash::fast_hash_str(&s)
}

/// Per-entry dependency context for codegen cache keys.
///
/// Previously every entry key included the global
/// `context_hash` (all structs/enums/consts/components/
/// instantiations/helpers/aliases), so editing one const
/// invalidated all 2,391 Nova objects (const-edit emit
/// 22.1s, helpers alone 1,643 misses). Now each entry's
/// key hashes only the model entries it can reference:
/// identifiers in its body, names in its signature types,
/// and the transitive closure of definitions those names
/// resolve to (struct/enum fields, component fields and
/// actions, helper/plain signatures, consts, assoc consts,
/// instantiations, aliases), plus layout-plan entries
/// (key, descriptor index, expr) for the selected names
/// and type keys — layout indices are embedded in objects
/// as descriptor offsets, so an index shift must
/// invalidate exactly the entries that may load it — plus
/// the entry module's name-resolution map.
///
/// Definitions are registered under every name an entry
/// could reference them by (bare and qualified last
/// segment, component name for its plain methods and
/// instantiations, base name for struct instantiations),
/// mirroring the stub patch-cache DepHashes. The residual
/// stale-hit risk is the same class as that cache: a
/// model entry affecting an object's lowering without
/// being named (transitively) by the entry's body or
/// signature types would be missed. Mitigations: closure
/// expansion through every registered definition's field/
/// signature/return types and assoc-const/probe/generic-
/// default expressions, layout entries selected by name
/// pieces as well as exact type-key prefixes, and the
/// whole module map for name resolution. Disable with
/// RATCHET_FRONTEND_NO_CTX_NARROW=1 (global hash, the
/// oracle clean side).
#[derive(Clone)]
struct DepCtx {
    closure: FastMap<String, u64>,
    layout_token: FastMap<String, u64>,
    layout_prefix: FastMap<String, u64>,
    module_maps: FastMap<Vec<String>, u64>,
    global: u64,
    disabled: bool,
}

fn dep_text_tokens(s: &str, names: &mut FastSet<String>) {
    for tok in s.split(|c: char| !c.is_alphanumeric() && c != '_') {
        if !tok.is_empty() {
            names.insert(tok.to_string());
        }
    }
}

fn dep_ty_refs(ty: &Ty, names: &mut FastSet<String>, keys: &mut FastSet<String>) {
    // Memoized: field/signature types repeat across the
    // whole model, and key/token allocation dominated
    // DepCtx build. Pure function of the type.
    thread_local! {
        static MEMO: std::cell::RefCell<FastMap<Ty, (Vec<String>, Vec<String>)>> =
            std::cell::RefCell::new(FastMap::default());
    }
    let hit = MEMO.with(|m| m.borrow().get(ty).cloned());
    if let Some((ns, ks)) = hit {
        names.extend(ns);
        keys.extend(ks);
        return;
    }
    let mut ns = FastSet::default();
    let mut ks = FastSet::default();
    dep_ty_refs_uncached(ty, &mut ns, &mut ks);
    MEMO.with(|m| {
        let mut memo = m.borrow_mut();
        // Bounded: pure function of the type, clearing
        // only costs recomputation.
        if memo.len() >= 8192 {
            memo.clear();
        }
        memo.insert(
            ty.clone(),
            (
                ns.iter().cloned().collect(),
                ks.iter().cloned().collect(),
            ),
        );
    });
    names.extend(ns);
    keys.extend(ks);
}

fn dep_ty_refs_uncached(ty: &Ty, names: &mut FastSet<String>, keys: &mut FastSet<String>) {
    keys.insert(ty.key());
    dep_text_tokens(&ty.key(), names);
    match ty {
        Ty::Struct(n) | Ty::Enum(n) | Ty::CompHandle(n) | Ty::Param(n) | Ty::Opaque(n) => {
            names.insert(n.clone());
            if let Some(bare) = n.rsplit("::").next() {
                names.insert(bare.to_string());
            }
        }
        Ty::StructInst(n, ts, cs) => {
            names.insert(n.clone());
            if let Some(bare) = n.rsplit("::").next() {
                names.insert(bare.to_string());
            }
            for t in ts {
                dep_ty_refs_uncached(t, names, keys);
            }
            for c in cs {
                if let ArrayLen::Param(p) = c {
                    names.insert(p.clone());
                }
            }
        }
        Ty::EnumInst(n, ts) => {
            names.insert(n.clone());
            if let Some(bare) = n.rsplit("::").next() {
                names.insert(bare.to_string());
            }
            for t in ts {
                dep_ty_refs_uncached(t, names, keys);
            }
        }
        Ty::Array(e, l) | Ty::PendingBatch(e, l) => {
            dep_ty_refs_uncached(e, names, keys);
            if let ArrayLen::Param(p) = l {
                names.insert(p.clone());
            }
        }
        Ty::Bits(l) => {
            if let ArrayLen::Param(p) = l {
                names.insert(p.clone());
            }
        }
        Ty::Slice(e)
        | Ty::Vec(e)
        | Ty::VecDeque(e)
        | Ty::Box(e)
        | Ty::Option(e)
        | Ty::Pending(e)
        | Ty::Next(e)
        | Ty::Poison(e)
        | Ty::Probe(e)
        | Ty::Ref(e)
        | Ty::RefMut(e) => dep_ty_refs_uncached(e, names, keys),
        Ty::Tuple(es) => {
            for e in es {
                dep_ty_refs_uncached(e, names, keys);
            }
        }
        Ty::Caller(a, r) | Ty::LatencyCaller(a, r) | Ty::HashMap(a, r) | Ty::Result(a, r) => {
            dep_ty_refs_uncached(a, names, keys);
            dep_ty_refs_uncached(r, names, keys);
        }
        _ => {}
    }
}

fn dep_expr_refs<T: quote::ToTokens>(node: &T, names: &mut FastSet<String>) {
    fn walk(ts: proc_macro2::TokenStream, names: &mut FastSet<String>) {
        for tt in ts {
            match tt {
                proc_macro2::TokenTree::Group(g) => walk(g.stream(), names),
                proc_macro2::TokenTree::Ident(id) => {
                    names.insert(id.to_string());
                }
                _ => {}
            }
        }
    }
    walk(node.to_token_stream(), names);
}

struct DepBuilder {
    acc: FastMap<String, crate::hash::FastHasher>,
    refs: FastMap<String, FastSet<String>>,
    ty_keys: FastMap<String, FastSet<String>>,
}

impl DepBuilder {
    fn add(&mut self, name: &str, text: &str, refs: &FastSet<String>, keys: &FastSet<String>) {
        self.acc.entry(name.to_string()).or_default().write_str(text);
        self.refs
            .entry(name.to_string())
            .or_default()
            .extend(refs.iter().cloned());
        self.ty_keys
            .entry(name.to_string())
            .or_default()
            .extend(keys.iter().cloned());
    }
    fn add_bare(&mut self, name: &str, text: &str, refs: &FastSet<String>, keys: &FastSet<String>) {
        self.add(name, text, refs, keys);
        if let Some(bare) = name.rsplit("::").next() {
            if bare != name {
                self.add(bare, text, refs, keys);
            }
        }
    }
}

fn dep_layout_name_hash(
    h: &mut crate::hash::FastHasher,
    name: &str,
    layout_token: &FastMap<String, u64>,
) {
    for tok in name.split(|c: char| !c.is_alphanumeric()) {
        if !tok.is_empty() {
            if let Some(v) = layout_token.get(tok) {
                h.write_str(tok);
                h.write_u64(*v);
            }
        }
    }
}

fn dep_layout_ty_hash(
    h: &mut crate::hash::FastHasher,
    key: &str,
    layout_token: &FastMap<String, u64>,
    layout_prefix: &FastMap<String, u64>,
) {
    h.write_str(key);
    dep_layout_name_hash(h, key, layout_token);
    // Wrapper types lowering may form around a selected
    // type.
    for prefix in [
        format!("ty.{key}."),
        format!("ty.o_{key}."),
        format!("ty.o_r_{key}."),
        format!("ty.p_{key}."),
        format!("ty.n_{key}."),
        format!("ty.pr_{key}."),
        format!("ty.z_{key}."),
        format!("ty.v_{key}."),
        format!("ty.sl_{key}."),
        format!("ty.box_{key}."),
        format!("ty.vd_{key}."),
        format!("ty.r_{key}."),
        format!("ty.rm_{key}."),
    ] {
        if let Some(v) = layout_prefix.get(&prefix) {
            h.write_str(&prefix);
            h.write_u64(*v);
        }
    }
}

/// Transitive closure hash per name, computed once via
/// SCC condensation: a component's closure reaches most
/// of the model, so per-entry closure walks cost seconds
/// (571 Nova actions, 7.5s at 0 misses). Each SCC hash
/// covers its members' definition hashes, layout entries
/// for member names and their type keys, and successor
/// SCC hashes.
fn dep_closure_hashes(
    per_name: &FastMap<String, u64>,
    refs: &FastMap<String, FastSet<String>>,
    ty_keys: &FastMap<String, FastSet<String>>,
    layout_token: &FastMap<String, u64>,
    layout_prefix: &FastMap<String, u64>,
) -> FastMap<String, u64> {
    let mut names: Vec<String> = Vec::new();
    let mut id: FastMap<String, u32> = FastMap::default();
    let intern = |names: &mut Vec<String>, id: &mut FastMap<String, u32>, n: &str| -> u32 {
        if let Some(v) = id.get(n) {
            return *v;
        }
        let v = names.len() as u32;
        names.push(n.to_string());
        id.insert(n.to_string(), v);
        v
    };
    for n in per_name.keys() {
        intern(&mut names, &mut id, n);
    }
    for (n, rs) in refs {
        intern(&mut names, &mut id, n);
        for r in rs {
            intern(&mut names, &mut id, r);
        }
    }
    let n = names.len();
    let mut edges: Vec<Vec<u32>> = vec![Vec::new(); n];
    let mut redges: Vec<Vec<u32>> = vec![Vec::new(); n];
    for (name, rs) in refs {
        let from = id[name.as_str()];
        for r in rs {
            let to = id[r.as_str()];
            edges[from as usize].push(to);
            redges[to as usize].push(from);
        }
    }
    // Kosaraju, iterative (graph is ~10k nodes).
    let mut visited = vec![false; n];
    let mut order: Vec<u32> = Vec::with_capacity(n);
    for start in 0..n as u32 {
        if visited[start as usize] {
            continue;
        }
        let mut stack: Vec<(u32, usize)> = vec![(start, 0)];
        visited[start as usize] = true;
        while let Some(&(v, i)) = stack.last() {
            if i < edges[v as usize].len() {
                let to = edges[v as usize][i];
                stack.last_mut().unwrap().1 += 1;
                if !visited[to as usize] {
                    visited[to as usize] = true;
                    stack.push((to, 0));
                }
            } else {
                order.push(v);
                stack.pop();
            }
        }
    }
    let mut scc_of = vec![u32::MAX; n];
    let mut sccs: Vec<Vec<u32>> = Vec::new();
    for &start in order.iter().rev() {
        if scc_of[start as usize] != u32::MAX {
            continue;
        }
        let sid = sccs.len() as u32;
        let mut members = Vec::new();
        let mut stack = vec![start];
        scc_of[start as usize] = sid;
        while let Some(v) = stack.pop() {
            members.push(v);
            for &to in &redges[v as usize] {
                if scc_of[to as usize] == u32::MAX {
                    scc_of[to as usize] = sid;
                    stack.push(to);
                }
            }
        }
        sccs.push(members);
    }
    let nscc = sccs.len();
    let mut succ: Vec<Vec<u32>> = vec![Vec::new(); nscc];
    for (from, tos) in edges.iter().enumerate() {
        let sf = scc_of[from];
        for &to in tos {
            let st = scc_of[to as usize];
            if st != sf {
                succ[sf as usize].push(st);
            }
        }
    }
    for s in succ.iter_mut() {
        s.sort_unstable();
        s.dedup();
    }
    let mut name_layout_memo: FastMap<String, u64> = FastMap::default();
    let mut ty_layout_memo: FastMap<String, u64> = FastMap::default();
    let mut scc_hash = vec![0u64; nscc];
    let mut done = vec![false; nscc];
    for start in 0..nscc as u32 {
        if done[start as usize] {
            continue;
        }
        let mut stack: Vec<(u32, bool)> = vec![(start, false)];
        while let Some((sid, expanded)) = stack.pop() {
            if done[sid as usize] {
                continue;
            }
            if !expanded {
                stack.push((sid, true));
                for &st in &succ[sid as usize] {
                    if !done[st as usize] {
                        stack.push((st, false));
                    }
                }
                continue;
            }
            let mut members: Vec<&String> =
                sccs[sid as usize].iter().map(|&v| &names[v as usize]).collect();
            members.sort();
            let mut h = crate::hash::FastHasher::new();
            for name in members {
                h.write_str(name);
                h.write_u64(per_name.get(name).copied().unwrap_or(0));
                let nl = match name_layout_memo.get(name) {
                    Some(v) => *v,
                    None => {
                        let mut lh = crate::hash::FastHasher::new();
                        dep_layout_name_hash(&mut lh, name, layout_token);
                        let v = lh.finish();
                        name_layout_memo.insert(name.clone(), v);
                        v
                    }
                };
                h.write_u64(nl);
                if let Some(keys) = ty_keys.get(name) {
                    let mut keys: Vec<&String> = keys.iter().collect();
                    keys.sort();
                    for k in keys {
                        let tl = match ty_layout_memo.get(k) {
                            Some(v) => *v,
                            None => {
                                let mut lh = crate::hash::FastHasher::new();
                                dep_layout_ty_hash(&mut lh, k, layout_token, layout_prefix);
                                let v = lh.finish();
                                ty_layout_memo.insert(k.clone(), v);
                                v
                            }
                        };
                        h.write_u64(tl);
                    }
                }
            }
            for &st in &succ[sid as usize] {
                h.write_u64(scc_hash[st as usize]);
            }
            scc_hash[sid as usize] = h.finish();
            done[sid as usize] = true;
        }
    }
    names
        .into_iter()
        .enumerate()
        .map(|(i, name)| (name, scc_hash[scc_of[i] as usize]))
        .collect()
}

const DEP_CTX_CACHE_VERSION: u64 = 1;

impl DepCtx {
    /// Dep-ctx cache: resident memo + per-key disk cache.
    ///
    /// Dep-ctx derives from header text, instantiation
    /// sets, the foreign helpers source, and the layout
    /// plan (itself derived from headers + instantiations);
    /// the disk key hashes all of those plus the emit mode
    /// (tree/tb changes plain-method collection), so a
    /// body-only edit — resident or one-shot — loads the
    /// closure maps (~10ms) instead of paying the ~0.2s
    /// build. Per-key files under `.ratchet-cache/dep_ctx/`
    /// retain toggle states. Corrupt/stale = miss.
    /// Disabled-narrowing mode (global hash includes
    /// bodies) never caches; disable the disk cache with
    /// RATCHET_FRONTEND_NO_DEP_CTX_CACHE=1.
    fn build_memo(
        model: &Model,
        layouts: &LayoutPlan,
        cache_dir: &Path,
        mode: Option<(bool, bool)>,
    ) -> DepCtx {
        if std::env::var_os("RATCHET_FRONTEND_NO_CTX_NARROW").is_some() {
            return DepCtx::build(model, layouts);
        }
        if crate::resident::enabled() {
            thread_local! {
                static MEMO: std::cell::RefCell<
                    Option<((u64, u64, u64, Option<(bool, bool)>), DepCtx)>,
                > = const { std::cell::RefCell::new(None) };
            }
            let memo_key = (
                model.header_hash,
                model.instantiation_hash(),
                model.foreign_hash,
                mode,
            );
            let hit = MEMO.with(|m| {
                m.borrow()
                    .as_ref()
                    .filter(|(k, _)| *k == memo_key)
                    .map(|(_, d)| d.clone())
            });
            if let Some(d) = hit {
                return d;
            }
            let key = Self::cache_key(model, layouts, mode);
            let d = Self::load_or_build(model, layouts, cache_dir, key);
            MEMO.with(|m| *m.borrow_mut() = Some((memo_key, d.clone())));
            return d;
        }
        let key = Self::cache_key(model, layouts, mode);
        Self::load_or_build(model, layouts, cache_dir, key)
    }

    fn cache_key(model: &Model, layouts: &LayoutPlan, mode: Option<(bool, bool)>) -> u64 {
        let mut h = crate::hash::FastHasher::new();
        h.write_u64(DEP_CTX_CACHE_VERSION);
        h.write_u64(model.header_hash);
        h.write_u64(model.instantiation_hash());
        h.write_u64(model.foreign_hash);
        match mode {
            Some((tree, tb)) => {
                h.write_u64(1);
                h.write_u64(tree as u64);
                h.write_u64(tb as u64);
            }
            None => h.write_u64(0),
        }
        // Layout plan derives from headers + instantiations
        // (the resident memo already trusts that); field /
        // index counts guard against a plan-shape change.
        // Hashing every expr cost ~20ms, defeating the cache.
        h.write_u64(layouts.fields.len() as u64);
        h.write_u64(layouts.index.len() as u64);
        h.finish()
    }

    fn load_or_build(
        model: &Model,
        layouts: &LayoutPlan,
        cache_dir: &Path,
        key: u64,
    ) -> DepCtx {
        if std::env::var_os("RATCHET_FRONTEND_NO_DEP_CTX_CACHE").is_none() {
            let path = cache_dir
                .join("dep_ctx")
                .join(format!("{key:016x}.bin"));
            if let Some(d) = Self::load_disk(&path, key) {
                if std::env::var_os("RATCHET_FRONTEND_TIMING").is_some() {
                    eprintln!("timing dep-ctx disk hit");
                }
                return d;
            }
            let d = DepCtx::build(model, layouts);
            Self::store_disk(&path, key, &d);
            return d;
        }
        DepCtx::build(model, layouts)
    }

    fn load_disk(path: &Path, key: u64) -> Option<DepCtx> {
        let bytes = std::fs::read(path).ok()?;
        if bytes.len() < 32 || bytes.len() > (64 << 20) {
            return None;
        }
        let (body, tail) = bytes.split_at(bytes.len() - 8);
        if crate::hash::fast_hash(body) != u64::from_le_bytes(tail.try_into().ok()?) {
            return None;
        }
        let mut pos = 0usize;
        let mut take = |n: usize| -> Option<&[u8]> {
            let s = body.get(pos..pos + n)?;
            pos += n;
            Some(s)
        };
        if take(8)? != b"RTDEPCTX" {
            return None;
        }
        if u32::from_le_bytes(take(4)?.try_into().ok()?) != DEP_CTX_CACHE_VERSION as u32 {
            return None;
        }
        if u64::from_le_bytes(take(8)?.try_into().ok()?) != key {
            return None;
        }
        fn read_map(
            body: &[u8],
            pos: &mut usize,
        ) -> Option<FastMap<String, u64>> {
            let take = |pos: &mut usize, n: usize| -> Option<&[u8]> {
                let s = body.get(*pos..*pos + n)?;
                *pos += n;
                Some(s)
            };
            let count = u32::from_le_bytes(take(pos, 4)?.try_into().ok()?) as usize;
            if count > body.len() / 12 + 1 {
                return None;
            }
            let mut map = FastMap::default();
            map.reserve(count);
            for _ in 0..count {
                let len = u32::from_le_bytes(take(pos, 4)?.try_into().ok()?) as usize;
                let name = std::str::from_utf8(take(pos, len)?).ok()?.to_string();
                let v = u64::from_le_bytes(take(pos, 8)?.try_into().ok()?);
                map.insert(name, v);
            }
            Some(map)
        }
        let closure = read_map(body, &mut pos)?;
        let layout_token = read_map(body, &mut pos)?;
        let layout_prefix = read_map(body, &mut pos)?;
        let module_map_entries = read_map(body, &mut pos)?;
        if pos != body.len() {
            return None;
        }
        let module_maps = module_map_entries
            .into_iter()
            .map(|(k, v)| {
                let path = if k.is_empty() {
                    Vec::new()
                } else {
                    k.split("::").map(|s| s.to_string()).collect()
                };
                (path, v)
            })
            .collect();
        Some(DepCtx {
            closure,
            layout_token,
            layout_prefix,
            module_maps,
            global: 0,
            disabled: false,
        })
    }

    fn store_disk(path: &Path, key: u64, d: &DepCtx) {
        let Some(parent) = path.parent() else { return };
        if std::fs::create_dir_all(parent).is_err() || path.exists() {
            return;
        }
        fn write_map(buf: &mut Vec<u8>, map: &FastMap<String, u64>) {
            let mut entries: Vec<(&String, &u64)> = map.iter().collect();
            entries.sort();
            buf.extend_from_slice(&(entries.len() as u32).to_le_bytes());
            for (k, v) in entries {
                buf.extend_from_slice(&(k.len() as u32).to_le_bytes());
                buf.extend_from_slice(k.as_bytes());
                buf.extend_from_slice(&v.to_le_bytes());
            }
        }
        let mut buf = Vec::with_capacity(1 << 19);
        buf.extend_from_slice(b"RTDEPCTX");
        buf.extend_from_slice(&(DEP_CTX_CACHE_VERSION as u32).to_le_bytes());
        buf.extend_from_slice(&key.to_le_bytes());
        write_map(&mut buf, &d.closure);
        write_map(&mut buf, &d.layout_token);
        write_map(&mut buf, &d.layout_prefix);
        let module_maps: FastMap<String, u64> = d
            .module_maps
            .iter()
            .map(|(p, v)| (p.join("::"), *v))
            .collect();
        write_map(&mut buf, &module_maps);
        let sum = crate::hash::fast_hash(&buf);
        buf.extend_from_slice(&sum.to_le_bytes());
        static TMP_COUNTER: std::sync::atomic::AtomicU64 =
            std::sync::atomic::AtomicU64::new(0);
        let tmp = parent.join(format!(
            ".tmp{}-{}",
            crate::hash::process_id(),
            TMP_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
        ));
        if std::fs::write(&tmp, &buf).is_ok() && std::fs::rename(&tmp, path).is_err() {
            let _ = std::fs::remove_file(&tmp);
        }
        // Bound growth: keep the newest 64 state files.
        if let Ok(rd) = std::fs::read_dir(parent) {
            let mut files: Vec<(std::time::SystemTime, std::path::PathBuf)> = rd
                .flatten()
                .filter_map(|e| {
                    let md = e.metadata().ok()?;
                    if md.is_file()
                        && e.path().extension().map(|x| x == "bin").unwrap_or(false)
                    {
                        Some((
                            md.modified()
                                .unwrap_or(std::time::SystemTime::UNIX_EPOCH),
                            e.path(),
                        ))
                    } else {
                        None
                    }
                })
                .collect();
            if files.len() > 64 {
                files.sort_by_key(|(t, _)| *t);
                for (_, p) in &files[..files.len() - 64] {
                    let _ = std::fs::remove_file(p);
                }
            }
        }
    }

    fn build(model: &Model, layouts: &LayoutPlan) -> DepCtx {
        use std::fmt::Write as _;
        if std::env::var_os("RATCHET_FRONTEND_NO_CTX_NARROW").is_some() {
            let global = context_hash(model);
            return DepCtx {
                closure: FastMap::default(),
                layout_token: FastMap::default(),
                layout_prefix: FastMap::default(),
                module_maps: FastMap::default(),
                global,
                disabled: true,
            };
        }
        let t_dep = std::time::Instant::now();
        let mut b = DepBuilder {
            acc: FastMap::default(),
            refs: FastMap::default(),
            ty_keys: FastMap::default(),
        };
        let mut s = String::new();
        for (name, sd) in &model.structs {
            s.clear();
            let _ = write!(s, "S{}|{}|{}|{}|{}|{}|{}|", sd.is_component, sd.rust_name, sd.rust_path, sd.is_generic, sd.type_params.join(","), sd.const_params.join(","), { let g = &sd.generics; quote::quote!(#g) });
            let mut refs = FastSet::default();
            let mut keys = FastSet::default();
            dep_expr_refs(&sd.generics, &mut refs);
            for f in &sd.fields {
                let _ = write!(s, "{}:{}:{:?};", f.name, f.ty.key(), f.class);
                dep_ty_refs(&f.ty, &mut refs, &mut keys);
                if let Some(e) = &f.probe_expr {
                    let _ = write!(s, "pe{};", quote::quote!(#e));
                    dep_expr_refs(e, &mut refs);
                }
                if let Some(e) = &f.probe_target {
                    let _ = write!(s, "pt{};", quote::quote!(#e));
                    dep_expr_refs(e, &mut refs);
                }
            }
            b.add_bare(name, &s, &refs, &keys);
        }
        for (name, ed) in &model.enums {
            s.clear();
            let _ = write!(s, "E{}|{}|{}|", ed.rust_path, ed.is_generic, ed.type_params.join(","));
            let mut refs = FastSet::default();
            let mut keys = FastSet::default();
            for v in &ed.variants {
                let _ = write!(s, "{v};");
                refs.insert(v.clone());
            }
            for (v, ts) in &ed.variant_fields {
                let _ = write!(s, "{v}:");
                for t in ts {
                    let _ = write!(s, "{},", t.key());
                    dep_ty_refs(t, &mut refs, &mut keys);
                }
            }
            let _ = write!(s, "|{:?}|{:?}", ed.variant_named, ed.variant_field_names);
            b.add_bare(name, &s, &refs, &keys);
        }
        for (name, c) in &model.consts {
            s.clear();
            let _ = write!(s, "C{}:{}:{}:{};", name, c.ty.key(), c.value, c.value_known);
            let mut refs = FastSet::default();
            let mut keys = FastSet::default();
            dep_ty_refs(&c.ty, &mut refs, &mut keys);
            b.add_bare(name, &s, &refs, &keys);
        }
        for (name, p) in &model.const_paths {
            let mut refs = FastSet::default();
            dep_text_tokens(p, &mut refs);
            b.add_bare(name, p, &refs, &FastSet::default());
        }
        for ((cname, aname), (ty, expr)) in &model.assoc_consts {
            s.clear();
            let _ = write!(s, "AC{}::{}:{}:{};", cname, aname, ty.key(), quote::quote!(#expr));
            let mut refs = FastSet::default();
            let mut keys = FastSet::default();
            dep_ty_refs(ty, &mut refs, &mut keys);
            dep_expr_refs(expr, &mut refs);
            b.add(cname, &s, &refs, &keys);
            b.add(aname, &s, &refs, &keys);
        }
        for (name, c) in &model.components {
            s.clear();
            let _ = write!(s, "K{}|{}|{}|{}|{}|{}|{}|{}|", c.module_path.join("::"), c.rust_path, c.rust_name, c.synth, c.is_generic, c.type_params.join(","), c.const_params.join(","), { let g = &c.generics; quote::quote!(#g) });
            let mut refs = FastSet::default();
            let mut keys = FastSet::default();
            dep_expr_refs(&c.generics, &mut refs);
            for f in &c.fields {
                let _ = write!(s, "{}:{}:{:?};", f.name, f.ty.key(), f.class);
                dep_ty_refs(&f.ty, &mut refs, &mut keys);
                if let Some(e) = &f.probe_expr {
                    let _ = write!(s, "pe{};", quote::quote!(#e));
                    dep_expr_refs(e, &mut refs);
                }
                if let Some(e) = &f.probe_target {
                    let _ = write!(s, "pt{};", quote::quote!(#e));
                    dep_expr_refs(e, &mut refs);
                }
            }
            for (n, t) in &c.const_param_types {
                let _ = write!(s, "{}:{},", n, t.key());
                dep_ty_refs(t, &mut refs, &mut keys);
            }
            for (n, t, v) in &c.const_args {
                let _ = write!(s, "{}:{}={},", n, t.key(), v);
                dep_ty_refs(t, &mut refs, &mut keys);
            }
            for (n, t) in &c.type_args {
                let _ = write!(s, "{}:{},", n, t.key());
                dep_ty_refs(t, &mut refs, &mut keys);
            }
            for a in &c.actions {
                let _ = write!(s, "{}:{:?}:{:?}:{}:{};", a.name, a.kind, a.self_kind, a.args.iter().map(|(n, t)| format!("{n}:{}", t.key())).collect::<Vec<_>>().join(","), a.ret.key());
                for (_, t) in &a.args {
                    dep_ty_refs(t, &mut refs, &mut keys);
                }
                dep_ty_refs(&a.ret, &mut refs, &mut keys);
            }
            b.add_bare(name, &s, &refs, &keys);
            if c.rust_name != *name {
                b.add(&c.rust_name, &s, &refs, &keys);
            }
        }
        for inst in &model.instantiations {
            s.clear();
            let _ = write!(s, "I{}|{}|{}|", inst.comp_name, inst.mangled, inst.type_args.iter().map(|t| t.key()).collect::<Vec<_>>().join(","));
            let mut refs = FastSet::default();
            let mut keys = FastSet::default();
            refs.insert(inst.comp_name.clone());
            for t in &inst.type_args {
                dep_ty_refs(t, &mut refs, &mut keys);
            }
            for (n, t, v) in &inst.const_args {
                let _ = write!(s, "{}:{}={},", n, t.key(), v);
                dep_ty_refs(t, &mut refs, &mut keys);
            }
            b.add(&inst.comp_name, &s, &refs, &keys);
            b.add(&inst.mangled, &s, &refs, &keys);
        }
        for si in &model.struct_instantiations {
            s.clear();
            let _ = write!(s, "SI{}|{}|{}|{:?};", si.base, si.mangled, si.type_args.iter().map(|t| t.key()).collect::<Vec<_>>().join(","), si.const_args);
            let mut refs = FastSet::default();
            let mut keys = FastSet::default();
            refs.insert(si.base.clone());
            for t in &si.type_args {
                dep_ty_refs(t, &mut refs, &mut keys);
            }
            b.add_bare(&si.base, &s, &refs, &keys);
            b.add(&si.mangled, &s, &refs, &keys);
        }
        let mut add_helper = |b: &mut DepBuilder, name: &str, h: &HelperDef| {
            s.clear();
            let _ = write!(s, "H{:?}|{}|{}|{}|{}|{:?}|", h.module, h.is_generic, h.is_pure, h.ret.key(), h.args.iter().map(|(n, t)| format!("{n}:{}", t.key())).collect::<Vec<_>>().join(","), h.generic_order);
            let mut refs = FastSet::default();
            let mut keys = FastSet::default();
            dep_ty_refs(&h.ret, &mut refs, &mut keys);
            for (_, t) in &h.args {
                dep_ty_refs(t, &mut refs, &mut keys);
            }
            for (n, t) in &h.const_param_types {
                let _ = write!(s, "{}:{},", n, t.key());
                dep_ty_refs(t, &mut refs, &mut keys);
            }
            b.add(name, &s, &refs, &keys);
        };
        for (name, h) in &model.helper_fns {
            add_helper(&mut b, name, h);
        }
        for (name, hs) in &model.helper_overloads {
            for h in hs {
                add_helper(&mut b, name, h);
            }
        }
        for f in &model.plain_fns {
            b.add(f, "F;", &FastSet::default(), &FastSet::default());
        }
        for ((cname, mname), pm) in &model.plain_methods {
            s.clear();
            let _ = write!(s, "PM{}:{:?}:{}:{};", mname, pm.self_kind, pm.args.iter().map(|(n, t)| format!("{n}:{}", t.key())).collect::<Vec<_>>().join(","), pm.ret.key());
            let mut refs = FastSet::default();
            let mut keys = FastSet::default();
            refs.insert(mname.clone());
            for (_, t) in &pm.args {
                dep_ty_refs(t, &mut refs, &mut keys);
            }
            dep_ty_refs(&pm.ret, &mut refs, &mut keys);
            b.add(cname, &s, &refs, &keys);
            b.add(mname, &s, &refs, &keys);
        }
        for ((cname, mname), pm) in &model.generic_plain_methods {
            s.clear();
            // No body hash: the specialized plain method's
            // own key covers its body; other entries only
            // depend on the signature (a shim-body edit
            // otherwise invalidates every O3Core referrer).
            let _ = write!(s, "GPM{}:{:?}:{}:{};", mname, pm.self_kind, pm.args.iter().map(|(n, t)| format!("{n}:{}", t.key())).collect::<Vec<_>>().join(","), pm.ret.key());
            let mut refs = FastSet::default();
            let mut keys = FastSet::default();
            refs.insert(mname.clone());
            for (_, t) in &pm.args {
                dep_ty_refs(t, &mut refs, &mut keys);
            }
            dep_ty_refs(&pm.ret, &mut refs, &mut keys);
            b.add(cname, &s, &refs, &keys);
            b.add(mname, &s, &refs, &keys);
        }
        for (name, g) in &model.generic_structs {
            s.clear();
            let _ = write!(s, "G{}|{:?}|", g.is_enum, g.params);
            let mut refs = FastSet::default();
            for d in g.defaults.iter().flatten() {
                let _ = write!(s, "{};", quote::quote!(#d));
                dep_expr_refs(d, &mut refs);
            }
            for d in g.type_defaults.iter().flatten() {
                let _ = write!(s, "{};", quote::quote!(#d));
                dep_expr_refs(d, &mut refs);
            }
            b.add_bare(name, &s, &refs, &FastSet::default());
        }
        for (name, target) in &model.type_aliases {
            let mut refs = FastSet::default();
            dep_text_tokens(target, &mut refs);
            b.add_bare(name, target, &refs, &FastSet::default());
        }
        for t in &model.type_items {
            s.clear();
            let _ = write!(s, "TI{};", quote::quote!(#t));
            let mut refs = FastSet::default();
            dep_expr_refs(t, &mut refs);
            b.add(&t.ident.to_string(), &s, &refs, &FastSet::default());
        }
        for (name, a) in &model.alias_defs {
            s.clear();
            let _ = write!(s, "AL{}|{}|{}|{:?}|{};", a.module_path.join("::"), a.rust_path, a.target_name, a.params, a.ambiguous);
            let mut refs = FastSet::default();
            refs.insert(a.target_name.clone());
            b.add_bare(name, &s, &refs, &FastSet::default());
        }
        for name in &model.skipped {
            b.add(name, "SKIP;", &FastSet::default(), &FastSet::default());
        }
        // Layout plan: descriptor index + expr per key,
        // registered under underscore pieces of the key
        // (entry names are split the same way at lookup)
        // and under the exact `ty.<key>.` prefix.
        if std::env::var_os("RATCHET_FRONTEND_TIMING").is_some() {
            eprintln!("timing dep-ctx defs: {:.3}s", t_dep.elapsed().as_secs_f64());
        }
        let mut layout_token: FastMap<String, crate::hash::FastHasher> = FastMap::default();
        let mut layout_prefix: FastMap<String, crate::hash::FastHasher> = FastMap::default();
        let mut layout_entries: Vec<(&String, &usize)> = layouts.index.iter().collect();
        layout_entries.sort();
        for (key, idx) in layout_entries {
            let expr = &layouts.fields[*idx].expr;
            let entry_hash = crate::hash::fast_hash_str(&format!("L{key}={idx}:{expr};"));
            for tok in key.split(|c: char| !c.is_alphanumeric()) {
                if !tok.is_empty() {
                    match layout_token.get_mut(tok) {
                        Some(h) => h.write_u64(entry_hash),
                        None => {
                            let mut h = crate::hash::FastHasher::new();
                            h.write_u64(entry_hash);
                            layout_token.insert(tok.to_string(), h);
                        }
                    }
                }
            }
            if let Some(rest) = key.strip_prefix("ty.") {
                if let Some(dot) = rest.find('.') {
                    // Type keys contain no '.', so the first
                    // dot ends the type key.
                    let prefix = format!("ty.{}.", &rest[..dot]);
                    layout_prefix.entry(prefix).or_default().write_u64(entry_hash);
                }
            }
        }
        let mut module_maps: FastMap<Vec<String>, u64> = FastMap::default();
        for (path, map) in &model.module_maps {
            let mut entries: Vec<(&String, &String)> = map.iter().collect();
            entries.sort();
            let mut h = crate::hash::FastHasher::new();
            for (k, v) in entries {
                h.write_str(k);
                h.write_str(v);
            }
            module_maps.insert(path.clone(), h.finish());
        }
        let per_name: FastMap<String, u64> =
            b.acc.into_iter().map(|(k, h)| (k, h.finish())).collect();
        let layout_token: FastMap<String, u64> = layout_token
            .into_iter()
            .map(|(k, h)| (k, h.finish()))
            .collect();
        let layout_prefix: FastMap<String, u64> = layout_prefix
            .into_iter()
            .map(|(k, h)| (k, h.finish()))
            .collect();
        if std::env::var_os("RATCHET_FRONTEND_TIMING").is_some() {
            eprintln!("timing dep-ctx layout+maps: {:.3}s", t_dep.elapsed().as_secs_f64());
        }
        let closure = dep_closure_hashes(
            &per_name,
            &b.refs,
            &b.ty_keys,
            &layout_token,
            &layout_prefix,
        );
        DepCtx {
            closure,
            layout_token,
            layout_prefix,
            module_maps,
            global: 0,
            disabled: false,
        }
    }

    /// Dependency hash for one entry: closure over `names`
    /// (body idents + signature names), layout entries for
    /// the selected names/type keys, and the name maps of
    /// `module_paths`.
    fn entry_hash(
        &self,
        module_paths: &[Vec<String>],
        mut names: FastSet<String>,
        tys: &[Ty],
    ) -> u64 {
        if self.disabled {
            return self.global;
        }
        let mut ty_keys: FastSet<String> = FastSet::default();
        for t in tys {
            dep_ty_refs(t, &mut names, &mut ty_keys);
        }
        let mut sorted: Vec<&String> = names.iter().collect();
        sorted.sort();
        let mut h = crate::hash::FastHasher::new();
        for p in module_paths {
            for seg in p {
                h.write_str(seg);
            }
            h.write_u64(self.module_maps.get(p).copied().unwrap_or(0));
        }
        for n in sorted {
            h.write_str(n);
            match self.closure.get(n) {
                Some(v) => h.write_u64(*v),
                None => dep_layout_name_hash(&mut h, n, &self.layout_token),
            }
        }
        let mut keys: Vec<&String> = ty_keys.iter().collect();
        keys.sort();
        for k in keys {
            dep_layout_ty_hash(&mut h, k, &self.layout_token, &self.layout_prefix);
        }
        h.finish()
    }
}

/// Body identifiers for dep selection: fragment idents
/// when lazy, else collected from the materialized body.
fn body_idents(info: &Option<crate::model::BodyInfo>, body: &syn::Block) -> FastSet<String> {
    match info {
        Some(info) => info.idents.iter().cloned().collect(),
        None => {
            let mut names = FastSet::default();
            dep_expr_refs(body, &mut names);
            names
        }
    }
}

fn plain_method_module_path(model: &Model, pm: &PlainMethodDef) -> Vec<String> {
    if let Some(c) = model.components.get(&pm.comp) {
        return c.module_path.clone();
    }
    // Mirror compile_one_plain_method: derive from the
    // struct's rust path, dropping `crate::` and the type
    // name.
    let Some(sd) = model.structs.get(&pm.comp) else {
        return Vec::new();
    };
    let segs: Vec<String> = sd.rust_path.split("::").map(|x| x.to_string()).collect();
    if segs.len() >= 2 && segs[0] == "crate" {
        segs[1..segs.len() - 1].to_vec()
    } else if !segs.is_empty() {
        segs[..segs.len() - 1].to_vec()
    } else {
        Vec::new()
    }
}

fn helper_module_paths(h: &HelperDef) -> Vec<Vec<String>> {
    // Mirror compile_helper_fn's module derivation,
    // including the pure-parent fallback; include both
    // paths so either name map is covered.
    let path: Vec<String> = h
        .module
        .as_deref()
        .unwrap_or("")
        .trim_start_matches("crate::")
        .split("::")
        .filter(|x| !x.is_empty())
        .map(|x| x.to_string())
        .collect();
    let mut out = vec![path.clone()];
    if path.last().map(|x| x.as_str()) == Some("pure") && path.len() > 1 {
        out.push(path[..path.len() - 1].to_vec());
    }
    if path.len() == 1 && path[0] == "pure" {
        out.push(Vec::new());
    }
    out
}

fn action_dep_hash(dep: &DepCtx, comp: &ComponentDef, action: &ActionDef) -> u64 {
    let mut names = body_idents(&action.body_info, &action.body);
    names.insert(comp.name.clone());
    names.insert(action.name.clone());
    let mut tys: Vec<Ty> = action.args.iter().map(|(_, t)| t.clone()).collect();
    tys.push(action.ret.clone());
    dep.entry_hash(std::slice::from_ref(&comp.module_path), names, &tys)
}

fn rdy_dep_hash(
    dep: &DepCtx,
    comp: &ComponentDef,
    action: &ActionDef,
    rdy: &ActionDef,
) -> u64 {
    let mut names = body_idents(&rdy.body_info, &rdy.body);
    names.insert(comp.name.clone());
    names.insert(action.name.clone());
    // Helper-op resolution reads helper bodies named only
    // by descriptor in the summary, not in the rdy body.
    for hc in &action.summary.helper_calls {
        if let Some(last) = hc.descriptor.rsplit("::").next() {
            names.insert(
                last.trim()
                    .strip_prefix("__cl_summary_")
                    .unwrap_or(last.trim())
                    .to_string(),
            );
        }
    }
    let tys: Vec<Ty> = rdy.args.iter().map(|(_, t)| t.clone()).collect();
    dep.entry_hash(std::slice::from_ref(&comp.module_path), names, &tys)
}

fn plain_dep_hash(dep: &DepCtx, model: &Model, pm: &PlainMethodDef) -> u64 {
    let mut names = body_idents(&pm.body_info, &pm.body);
    names.insert(pm.comp.clone());
    names.insert(pm.name.clone());
    let mut tys: Vec<Ty> = pm.args.iter().map(|(_, t)| t.clone()).collect();
    tys.push(pm.ret.clone());
    let path = plain_method_module_path(model, pm);
    dep.entry_hash(std::slice::from_ref(&path), names, &tys)
}

fn helper_dep_hash(
    dep: &DepCtx,
    h: &HelperDef,
    concrete_args: &[(String, Ty)],
    concrete_ret: &Ty,
    type_args: &[(String, Ty)],
    extra_names: &[String],
) -> u64 {
    let mut names = match &h.body {
        Some(body) => body_idents(&h.body_info, body),
        None => FastSet::default(),
    };
    names.insert(h.name.clone());
    for n in extra_names {
        dep_text_tokens(n, &mut names);
    }
    let mut tys: Vec<Ty> = concrete_args.iter().map(|(_, t)| t.clone()).collect();
    tys.push(concrete_ret.clone());
    for (_, t) in type_args {
        tys.push(t.clone());
    }
    dep.entry_hash(&helper_module_paths(h), names, &tys)
}

fn action_cache_key(comp: &ComponentDef, action: &ActionDef, ctx: u64) -> String {
    use std::fmt::Write as _;
    let mut s = String::new();
    let _ = write!(s, "{}|{}|{}|{}|{:?}|{:?}|{}|", cache_version_tag(), ctx, comp.name, action.name, action.kind, action.self_kind, action.ret.key());
    for (n, t) in &action.args {
        let _ = write!(s, "{}:{},", n, t.key());
    }
    let _ = write!(s, "|{:016x}", body_hash(&action.body_info, &action.body));
    format!("{:016x}", crate::hash::fast_hash_str(&s))
}


fn tramp_cache_key(tag: &str, comp: &ComponentDef, action: &ActionDef) -> String {
    use std::fmt::Write as _;
    let mut s = String::new();
    let _ = write!(
        s,
        "{tag}|{}|{}|{}|{}|{}|",
        cache_version_tag(),
        comp.name,
        action.name,
        action.family,
        action.ret.key()
    );
    for (n, t) in &action.args {
        let _ = write!(s, "{}:{},", n, t.key());
    }
    format!("{:016x}", crate::hash::fast_hash_str(&s))
}

fn const_cache_key(dep: &DepCtx, model: &Model, key: &str) -> String {
    use std::fmt::Write as _;
    let mut names = FastSet::default();
    let mut ty_key = String::new();
    if let Some(cd) = model.consts.get(key) {
        ty_key = cd.ty.key();
    }
    if let Some((_, item)) = model.const_items.iter().find(|(k, _)| k == key) {
        dep_expr_refs(&*item.expr, &mut names);
    }
    names.insert(key.to_string());
    let path = model.const_modules.get(key).cloned().unwrap_or_default();
    let ctx = dep.entry_hash(std::slice::from_ref(&path), names, &[]);
    let mut s = String::new();
    let _ = write!(s, "const|{}|{}|{}|{}", cache_version_tag(), ctx, key, ty_key);
    if let Some((_, item)) = model.const_items.iter().find(|(k, _)| k == key) {
        let expr = &*item.expr;
        let _ = write!(s, "|{}", quote::quote!(#expr));
    }
    format!("{:016x}", crate::hash::fast_hash_str(&s))
}


fn cl_new_cache_key(dep: &DepCtx, model: &Model, comp_name: &str) -> String {
    use std::fmt::Write as _;
    let mut names = FastSet::default();
    names.insert(comp_name.to_string());
    let mut s = String::new();
    let _ = write!(s, "cl_new|{}|{}", cache_version_tag(), comp_name);
    if let Some(comp) = model.components.get(comp_name) {
        for fd in &comp.fields {
            let _ = write!(s, "|{}:{:?}:{}", fd.name, fd.class, fd.ty.key());
            dep_text_tokens(&fd.name, &mut names);
        }
        if let Some(reg) = &comp.registration {
            for fr in &reg.fields {
                let _ = write!(
                    s,
                    "|{}:{}:{}:{}:{:?}",
                    fr.name, fr.class, fr.shape, fr.uninit, fr.caller_kind
                );
                if let Some(d) = &fr.default {
                    let _ = write!(s, ":{}", quote::quote!(#d));
                    dep_expr_refs(d, &mut names);
                }
            }
        }
        let ctx = dep.entry_hash(std::slice::from_ref(&comp.module_path), names, &[]);
        let _ = write!(s, "|{ctx}");
    }
    format!("{:016x}", crate::hash::fast_hash_str(&s))
}


fn plaincall_cache_key(dep: &DepCtx, model: &Model, fname: &str, shim: &PlainCallShim) -> String {
    use std::fmt::Write as _;
    let mut names = FastSet::default();
    names.insert(shim.base.clone());
    names.insert(shim.method.clone());
    let mut s = String::new();
    let _ = write!(
        s,
        "plaincall|{}|{}|{}|{}|{:?}|{:?}",
        cache_version_tag(),
        fname,
        shim.base,
        shim.method,
        shim.type_args.iter().map(|t| t.key()).collect::<Vec<_>>(),
        shim.const_args
    );
    let mut module_path: Vec<String> = Vec::new();
    if let Some(sd) = model.structs.get(&shim.base) {
        let segs: Vec<String> = sd.rust_path.split("::").map(|x| x.to_string()).collect();
        if segs.len() >= 2 && segs[0] == "crate" {
            module_path = segs[1..segs.len() - 1].to_vec();
        } else if !segs.is_empty() {
            module_path = segs[..segs.len() - 1].to_vec();
        }
    }
    if let Some(pm) = model
        .generic_plain_methods
        .get(&(shim.base.clone(), shim.method.clone()))
    {
        names.extend(body_idents(&pm.body_info, &pm.body));
        let _ = write!(s, "|{:016x}", body_hash(&pm.body_info, &pm.body));
    }
    let ctx = dep.entry_hash(std::slice::from_ref(&module_path), names, &shim.args);
    let _ = write!(s, "|{ctx}|{}", shim.ret.key());
    format!("{:016x}", crate::hash::fast_hash_str(&s))
}

fn safe_name(s: &str) -> String {
    s.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect()
}

fn merge_output(global: &mut CodegenOutput, part: CodegenOutput) {
    global.faults.extend(part.faults);
    global.bits_widths.extend(part.bits_widths);
    global.bits_slices.extend(part.bits_slices);
    global.bits_exts.extend(part.bits_exts);
    global.bits_concat.extend(part.bits_concat);
    global.struct_binops.extend(part.struct_binops);
    global.enum_makes.extend(part.enum_makes);
    global.enum_fields.extend(part.enum_fields);
    for h in part.helper_instances {
        if !global.helper_instances.iter().any(|x| x.wrapper_name == h.wrapper_name) {
            global.helper_instances.push(h);
        }
    }
    global.compiled_helpers.extend(part.compiled_helpers);
    global.std_shims.extend(part.std_shims);
    global.option_helpers.extend(part.option_helpers);
    global.result_helpers.extend(part.result_helpers);
    global.format_shims.extend(part.format_shims);
    global.sim_add_named.extend(part.sim_add_named);
    global.bind_shims.extend(part.bind_shims);
    global.fallback_plain_methods.extend(part.fallback_plain_methods);
    global.fallback_actions.extend(part.fallback_actions);
    global.cl_new_comps.extend(part.cl_new_comps);
    global.plain_call_shims.extend(part.plain_call_shims);
    global.pure_ops.extend(part.pure_ops);
    global.rdy_compiled.extend(part.rdy_compiled);
    global.rdy_fallbacks.extend(part.rdy_fallbacks);
    global.tramp_compiled.extend(part.tramp_compiled);
    global.tramp_fallbacks.extend(part.tramp_fallbacks);
    global.exec_compiled.extend(part.exec_compiled);
    global.exec_fallbacks.extend(part.exec_fallbacks);
    global.const_used.extend(part.const_used);
    global.const_compiled.extend(part.const_compiled);
    global.const_fallbacks.extend(part.const_fallbacks);
    global.cl_new_compiled.extend(part.cl_new_compiled);
    global.cl_new_fallbacks.extend(part.cl_new_fallbacks);
    global.plaincall_compiled.extend(part.plaincall_compiled);
    global.plaincall_fallbacks.extend(part.plaincall_fallbacks);
}


/// At a define_function site: when wasm capture is active,
/// snapshot the finalized CLIF (plus id->name maps) for the
/// wasm translator instead of defining into the object
/// module. Native path pays one thread-local check.
fn capture_fn(name: &str, func: &cranelift_codegen::ir::Function, shared: &Shared) -> bool {
    if !crate::wasm::capture_active() {
        return false;
    }
    let mut id_names: Vec<(u32, String)> = shared.local_decls.clone();
    for (n, id) in &shared.externs {
        id_names.push((id.as_u32(), n.clone()));
    }
    crate::wasm::push_captured(crate::wasm::CapturedFn {
        group: 0,
        name: name.to_string(),
        local_ids: shared.local_decls.iter().map(|(id, _)| *id).collect(),
        func: func.clone(),
        id_names,
        extern_sigs: shared
            .extern_sigs
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect(),
        data_decls: shared.data_decls.clone(),
    });
    true
}

/// Serial CLIF capture for emit-wasm: same entry selection
/// as emit_object (actions, plain methods, pure helpers,
/// then discovered helper instances to fixpoint), no
/// caches/objects. Per-entry lowering failures are honest
/// fallbacks: recorded, entry omitted (its name becomes a
/// shim import if referenced), compilation continues.
pub fn capture_model(
    model: &Model,
    layouts: &LayoutPlan,
) -> Result<(Vec<crate::wasm::CapturedFn>, CodegenOutput, Vec<(String, String)>), String> {
    let isa = make_isa()?;
    let mut global = CodegenOutput {
        faults: Vec::new(),
        bits_widths: BTreeSet::new(),
        bits_slices: BTreeSet::new(),
        bits_exts: BTreeSet::new(),
        bits_concat: BTreeSet::new(),
        struct_binops: BTreeSet::new(),
        enum_makes: BTreeMap::new(),
        enum_fields: BTreeMap::new(),
        helper_instances: Vec::new(),
        compiled_helpers: BTreeMap::new(),
        std_shims: BTreeMap::new(),
        option_helpers: BTreeMap::new(),
        result_helpers: BTreeMap::new(),
        format_shims: BTreeMap::new(),
        sim_add_named: BTreeSet::new(),
        bind_shims: BTreeMap::new(),
        fallback_plain_methods: BTreeSet::new(),
        fallback_actions: BTreeSet::new(),
        cl_new_comps: BTreeSet::new(),
        plain_call_shims: BTreeMap::new(),
        pure_ops: BTreeSet::new(),
        rdy_compiled: BTreeSet::new(),
        rdy_fallbacks: BTreeMap::new(),
        tramp_compiled: BTreeSet::new(),
        tramp_fallbacks: BTreeMap::new(),
        exec_compiled: BTreeSet::new(),
        exec_fallbacks: BTreeMap::new(),
        const_used: BTreeSet::new(),
        const_compiled: BTreeSet::new(),
        const_fallbacks: BTreeMap::new(),
        cl_new_compiled: BTreeSet::new(),
        cl_new_fallbacks: BTreeMap::new(),
        plaincall_compiled: BTreeSet::new(),
        plaincall_fallbacks: BTreeMap::new(),
    };
    let mut fallbacks: Vec<(String, String)> = Vec::new();
    crate::wasm::capture_begin();
    let run = |job: &Job, label: String, global: &mut CodegenOutput, fallbacks: &mut Vec<(String, String)>| {
        // Drop captures from a failed attempt (closures
        // captured before the entry failed) by truncating
        // to the pre-job length on error; stack-retry
        // inside run_job can also double-capture, so
        // truncate to the last attempt's captures: run_job
        // retries only on stack overflow, whose captures
        // are the same names; dedupe happens in wasm.rs
        // (last wins for locals, exports must be unique).
        let mark = crate::wasm::capture_len();
        crate::wasm::capture_job_begin();
        match run_job(&isa, model, layouts, job).0 {
            Ok((_bytes, part)) => merge_output(global, part),
            Err(e) => {
                crate::wasm::capture_truncate(mark);
                fallbacks.push((label, e.lines().next().unwrap_or("").to_string()));
            }
        }
    };
    for comp in model.components.values() {
        if comp.is_generic {
            continue;
        }
        for (idx, action) in comp.actions.iter().enumerate() {
            let job = Job {
                kind: JobKind::Action { comp: comp.name.clone(), idx },
                stack: STACK_SIZE,
                retry_stack_max: 1 << 20,
                fault_salt: 0,
            };
            run(&job, format!("{}::{}", comp.name, action.name), &mut global, &mut fallbacks);
        }
    }
    // Derived rdy (batch 5b): failures are recorded in
    // rdy_fallbacks, not the action fallback list.
    for comp in model.components.values() {
        if comp.is_generic {
            continue;
        }
        for (idx, action) in comp.actions.iter().enumerate() {
            if action.kind != ActionKind::Callee {
                continue;
            }
            let job = Job {
                kind: JobKind::Rdy { comp: comp.name.clone(), idx },
                stack: STACK_SIZE,
                retry_stack_max: 1 << 20,
                fault_salt: 0,
            };
            let mark = crate::wasm::capture_len();
            crate::wasm::capture_job_begin();
            match run_job(&isa, model, layouts, &job).0 {
                Ok((_bytes, part)) => merge_output(&mut global, part),
                Err(e) => {
                    crate::wasm::capture_truncate(mark);
                    global.rdy_fallbacks.insert(
                        format!("{}::{}", comp.name, action.name),
                        e.lines().next().unwrap_or("").to_string(),
                    );
                }
            }
        }
    }
    // Dispatch trampolines (batch 9b): failures land in
    // tramp_fallbacks, not the action fallback list.
    for comp in model.components.values() {
        if comp.is_generic {
            continue;
        }
        for (idx, action) in comp.actions.iter().enumerate() {
            if action.kind != ActionKind::Callee {
                continue;
            }
            let job = Job {
                kind: JobKind::Tramp { comp: comp.name.clone(), idx },
                stack: STACK_SIZE,
                retry_stack_max: 1 << 20,
                fault_salt: 0,
            };
            let mark = crate::wasm::capture_len();
            crate::wasm::capture_job_begin();
            match run_job(&isa, model, layouts, &job).0 {
                Ok((_bytes, part)) => merge_output(&mut global, part),
                Err(e) => {
                    crate::wasm::capture_truncate(mark);
                    global.tramp_fallbacks.insert(
                        format!("{}::{}", comp.name, action.name),
                        e.lines().next().unwrap_or("").to_string(),
                    );
                }
            }
        }
    }
    // Exec trampolines (batch 9c): failures land in
    // exec_fallbacks, not the action fallback list.
    for comp in model.components.values() {
        if comp.is_generic {
            continue;
        }
        for (idx, action) in comp.actions.iter().enumerate() {
            if !matches!(action.kind, ActionKind::Once | ActionKind::Commit) {
                continue;
            }
            let job = Job {
                kind: JobKind::ExecTramp { comp: comp.name.clone(), idx },
                stack: STACK_SIZE,
                retry_stack_max: 1 << 20,
                fault_salt: 0,
            };
            let mark = crate::wasm::capture_len();
            crate::wasm::capture_job_begin();
            match run_job(&isa, model, layouts, &job).0 {
                Ok((_bytes, part)) => merge_output(&mut global, part),
                Err(e) => {
                    crate::wasm::capture_truncate(mark);
                    global.exec_fallbacks.insert(
                        format!("{}::{}", comp.name, action.name),
                        e.lines().next().unwrap_or("").to_string(),
                    );
                }
            }
        }
    }
    for ((cname, mname), pm) in &model.plain_methods {
        if let Some(comp) = model.components.get(cname) {
            if comp.is_generic {
                continue;
            }
        }
        let _ = pm;
        let job = Job {
            kind: JobKind::Plain { cname: cname.clone(), mname: mname.clone() },
            stack: STACK_SIZE,
            retry_stack_max: 1 << 20,
            fault_salt: 0,
        };
        run(&job, format!("{cname}::{mname}"), &mut global, &mut fallbacks);
    }
    let mut all_helpers: Vec<&HelperDef> = Vec::new();
    for v in model.helper_overloads.values() {
        for h in v {
            all_helpers.push(h);
        }
    }
    if all_helpers.is_empty() {
        for h in model.helper_fns.values() {
            all_helpers.push(h);
        }
    }
    for h in all_helpers {
        if !h.is_pure || h.is_generic || h.body.is_none() {
            continue;
        }
        if h.args.iter().any(|(_, t)| matches!(t, Ty::Unknown))
            || matches!(h.ret, Ty::Ref(_) | Ty::RefMut(_) | Ty::Unknown)
        {
            continue;
        }
        let wrapper = helper_wrapper_name(h);
        if global.compiled_helpers.contains_key(&wrapper) {
            continue;
        }
        let fname = pure_fn_name(&wrapper);
        let job = Job {
            kind: JobKind::Helper {
                module: h.module.clone(),
                name: h.name.clone(),
                line: h.line,
                col: h.col,
                fname: fname.clone(),
                args: h.args.clone(),
                ret: h.ret.clone(),
            },
            stack: STACK_SIZE,
            retry_stack_max: helper_retry_stack_max(h),
            fault_salt: 0,
        };
        let before = fallbacks.len();
        run(&job, fname.clone(), &mut global, &mut fallbacks);
        if fallbacks.len() == before {
            global.compiled_helpers.insert(wrapper, h.args.len());
        }
    }
    let mut processed = 0usize;
    // Const materializations (batch 6) interleave with
    // helper instances: a const initializer may call a
    // helper instance or reference another const.
    loop {
    while processed < global.helper_instances.len() {
        let snapshot: Vec<HelperInstance> = global.helper_instances[processed..].to_vec();
        processed = global.helper_instances.len();
        for inst in &snapshot {
            if global.compiled_helpers.contains_key(&inst.wrapper_name) {
                continue;
            }
            let Some(h) = find_helper_def(model, inst) else {
                continue;
            };
            // Helper instances actually called from compiled
            // code compile from the body whether or not the
            // helper lives in a `pure` module (ceil_log2 in
            // cl::lsq_v2::config, parse_elf64 in the TB):
            // lowering failure keeps the stub shim, exactly
            // as for pure helpers. The all-helpers sweep
            // above stays pure-only.
            if h.body.is_none() {
                continue;
            }
            if inst.args.iter().any(|(_, t)| matches!(t, Ty::Unknown))
                || matches!(inst.ret, Ty::Ref(_) | Ty::RefMut(_) | Ty::Unknown)
            {
                continue;
            }
            let fname = pure_fn_name(&inst.wrapper_name);
            let job = Job {
                kind: JobKind::Instance { inst: inst.clone(), fname: fname.clone() },
                stack: STACK_SIZE,
                retry_stack_max: helper_retry_stack_max(h),
                fault_salt: 0,
            };
            let before = fallbacks.len();
            run(&job, fname.clone(), &mut global, &mut fallbacks);
            if fallbacks.len() == before {
                global.compiled_helpers.insert(inst.wrapper_name.clone(), inst.args.len());
            }
        }
    }
    let pending_consts: Vec<String> = global
        .const_used
        .iter()
        .filter(|k| {
            !global.const_compiled.contains(*k) && !global.const_fallbacks.contains_key(*k)
        })
        .cloned()
        .collect();
    let pending_cl_new: Vec<String> = global
        .cl_new_comps
        .iter()
        .filter(|k| {
            !global.cl_new_compiled.contains(*k) && !global.cl_new_fallbacks.contains_key(*k)
        })
        .cloned()
        .collect();
    let pending_plaincall: Vec<(String, PlainCallShim)> = global
        .plain_call_shims
        .iter()
        .filter(|(k, _)| {
            !global.plaincall_compiled.contains(*k)
                && !global.plaincall_fallbacks.contains_key(*k)
        })
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    if pending_consts.is_empty() && pending_cl_new.is_empty() && pending_plaincall.is_empty() {
        break;
    }
    for key in pending_consts {
        let job = Job {
            kind: JobKind::Const { key: key.clone() },
            stack: STACK_SIZE,
            retry_stack_max: 1 << 20,
            fault_salt: 0,
        };
        let mark = crate::wasm::capture_len();
        crate::wasm::capture_job_begin();
        match run_job(&isa, model, layouts, &job).0 {
            Ok((_bytes, part)) => merge_output(&mut global, part),
            Err(e) => {
                crate::wasm::capture_truncate(mark);
                global.const_fallbacks.insert(
                    key.clone(),
                    e.lines().next().unwrap_or("").to_string(),
                );
            }
        }
    }
    for comp in pending_cl_new {
        let job = Job {
            kind: JobKind::ClNew { comp: comp.clone() },
            stack: STACK_SIZE,
            retry_stack_max: 1 << 20,
            fault_salt: 0,
        };
        let mark = crate::wasm::capture_len();
        crate::wasm::capture_job_begin();
        match run_job(&isa, model, layouts, &job).0 {
            Ok((_bytes, part)) => merge_output(&mut global, part),
            Err(e) => {
                crate::wasm::capture_truncate(mark);
                global.cl_new_fallbacks.insert(
                    comp.clone(),
                    e.lines().next().unwrap_or("").to_string(),
                );
            }
        }
    }
    for (fname, shim) in pending_plaincall {
        let job = Job {
            kind: JobKind::PlainCall { fname: fname.clone(), shim },
            stack: STACK_SIZE,
            retry_stack_max: 1 << 20,
            fault_salt: 0,
        };
        let mark = crate::wasm::capture_len();
        crate::wasm::capture_job_begin();
        match run_job(&isa, model, layouts, &job).0 {
            Ok((_bytes, part)) => merge_output(&mut global, part),
            Err(e) => {
                crate::wasm::capture_truncate(mark);
                global.plaincall_fallbacks.insert(
                    fname.clone(),
                    e.lines().next().unwrap_or("").to_string(),
                );
            }
        }
    }
    }
    // Synthetic pure definitions for every recorded use.
    // A failure here is a frontend bug, not an honest
    // fallback: the name would become a shim import.
    let pure_names: Vec<String> = global.pure_ops.iter().cloned().collect();
    for name in pure_names {
        let job = Job {
            kind: JobKind::Pure { name: name.clone() },
            stack: STACK_SIZE,
            retry_stack_max: 0,
            fault_salt: 0,
        };
        let before = fallbacks.len();
        run(&job, name.clone(), &mut global, &mut fallbacks);
        if fallbacks.len() != before {
            return Err(format!(
                "synthetic pure function {name} failed: {}",
                fallbacks.last().map(|(_, e)| e.as_str()).unwrap_or("")
            ));
        }
    }
    let captured = crate::wasm::capture_end();
    Ok((captured, global, fallbacks))
}

fn request_std_shim(shared: &mut Shared, kind: &str, ty: &Ty) {
    shared.std_shims.entry(format!("{kind}:{}", ty.key())).or_insert_with(|| ty.clone());
}

// ---- synthetic pure functions (batch 2) ----
//
// `__cl_bits_<n>_<op>` and `__cl_i128/u128_div|rem` are
// frontend-emitted definitions, one object per used name,
// compiled after all model entries from the recorded
// `pure_ops` set. Signatures and semantics are exactly the
// stub shims they replace (Bits is `[u64; 8]` little-endian
// words, bits >= n zero; div/rem are wrapping, trapping on
// a zero divisor like the hardware op / wrapping panic).
// Only i64/i32 ops are emitted, so the wasm translator
// accepts every body (it rejects i128 div/rem).

fn parse_bits_name(name: &str) -> Option<(usize, &str)> {
    let rest = name.strip_prefix("__cl_bits_")?;
    let (w, op) = rest.split_once('_')?;
    let n: usize = w.parse().ok()?;
    if !(1..=512).contains(&n) {
        return None;
    }
    Some((n, op))
}

fn pure_sig(name: &str) -> Result<(Vec<Type>, Vec<Type>), String> {
    let i64s = |n: usize| vec![types::I64; n];
    match name {
        "__cl_i128_div" | "__cl_i128_rem" | "__cl_u128_div" | "__cl_u128_rem" => {
            return Ok((i64s(5), Vec::new()));
        }
        _ => {}
    }
    let (_, op) = parse_bits_name(name).ok_or_else(|| format!("unknown pure function {name}"))?;
    let sig = match op {
        "zero" | "ones" => (i64s(1), Vec::new()),
        "from_u64" | "neg" | "not" => (i64s(2), Vec::new()),
        "from_u128" | "add" | "sub" | "mul" | "and" | "or" | "xor" | "shl" | "shr" => {
            (i64s(3), Vec::new())
        }
        "from_bool" => (vec![types::I32, types::I64], Vec::new()),
        "to_u64" => (i64s(1), i64s(1)),
        "is_zero" | "to_bool" => (i64s(1), vec![types::I32]),
        "get" => (i64s(2), vec![types::I32]),
        "set" => (vec![types::I64, types::I64, types::I32], vec![types::I32]),
        "cmp" => (i64s(2), vec![types::I32]),
        _ if op.starts_with("slice_") => (i64s(3), vec![types::I32]),
        _ if op.starts_with("concat_") => (i64s(3), Vec::new()),
        _ if op.starts_with("zext_") || op.starts_with("sext_") => (i64s(2), Vec::new()),
        _ => return Err(format!("unknown pure function {name}")),
    };
    Ok(sig)
}

fn iconst64(builder: &mut FunctionBuilder, v: i64) -> Value {
    builder.ins().iconst(types::I64, v)
}

fn load_words(builder: &mut FunctionBuilder, ptr: Value) -> [Value; 8] {
    let mut words = [ptr; 8];
    for (i, w) in words.iter_mut().enumerate() {
        *w = builder
            .ins()
            .load(types::I64, MemFlagsData::trusted(), ptr, (i * 8) as i32);
    }
    words
}

fn store_words(builder: &mut FunctionBuilder, ptr: Value, words: &[Value; 8]) {
    for (i, w) in words.iter().enumerate() {
        builder
            .ins()
            .store(MemFlagsData::trusted(), *w, ptr, (i * 8) as i32);
    }
}

/// Zero bits >= n (the Bits invariant every op maintains).
fn mask_words(builder: &mut FunctionBuilder, mut words: [Value; 8], n: usize) -> [Value; 8] {
    for (i, w) in words.iter_mut().enumerate() {
        if i * 64 >= n {
            *w = iconst64(builder, 0);
        } else if (i + 1) * 64 > n {
            let mask = iconst64(builder, ((1u64 << (n % 64)) - 1) as i64);
            *w = builder.ins().band(*w, mask);
        }
    }
    words
}

fn ones_words(builder: &mut FunctionBuilder, n: usize) -> [Value; 8] {
    let all = iconst64(builder, -1);
    mask_words(builder, [all; 8], n)
}

fn add_words(builder: &mut FunctionBuilder, a: [Value; 8], b: [Value; 8]) -> [Value; 8] {
    let mut out = a;
    let mut carry = iconst64(builder, 0);
    for i in 0..8 {
        let (s1, c1) = builder.ins().uadd_overflow(a[i], b[i]);
        let (s2, c2) = builder.ins().uadd_overflow(s1, carry);
        let c1 = builder.ins().uextend(types::I64, c1);
        let c2 = builder.ins().uextend(types::I64, c2);
        carry = builder.ins().iadd(c1, c2);
        out[i] = s2;
    }
    out
}

fn sub_words(builder: &mut FunctionBuilder, a: [Value; 8], b: [Value; 8]) -> [Value; 8] {
    let mut out = a;
    let mut borrow = iconst64(builder, 0);
    for i in 0..8 {
        let (d1, b1) = builder.ins().usub_overflow(a[i], b[i]);
        let (d2, b2) = builder.ins().usub_overflow(d1, borrow);
        let b1 = builder.ins().uextend(types::I64, b1);
        let b2 = builder.ins().uextend(types::I64, b2);
        borrow = builder.ins().iadd(b1, b2);
        out[i] = d2;
    }
    out
}

fn mul_words(builder: &mut FunctionBuilder, a: [Value; 8], b: [Value; 8]) -> [Value; 8] {
    // Schoolbook low 8 words; carry is the true high word
    // of each column sum, so the wrapping iadd for it is
    // exact (it never exceeds u64::MAX).
    let zero = iconst64(builder, 0);
    let mut out = [zero; 8];
    for i in 0..8 {
        let mut carry = zero;
        for j in 0..(8 - i) {
            let idx = i + j;
            let p_lo = builder.ins().imul(a[i], b[j]);
            let p_hi = builder.ins().umulhi(a[i], b[j]);
            let (s1, c1) = builder.ins().uadd_overflow(p_lo, out[idx]);
            let (s2, c2) = builder.ins().uadd_overflow(s1, carry);
            let c1 = builder.ins().uextend(types::I64, c1);
            let c2 = builder.ins().uextend(types::I64, c2);
            let hi = builder.ins().iadd(p_hi, c1);
            carry = builder.ins().iadd(hi, c2);
            out[idx] = s2;
        }
    }
    out
}

/// Dynamic logical shift of the 8-word value; a shift
/// amount >= width (unsigned, so negative amounts count)
/// yields zero, matching `Bits` Shl/Shr.
fn shift_words(
    builder: &mut FunctionBuilder,
    words: [Value; 8],
    sh: Value,
    left: bool,
    width: usize,
) -> [Value; 8] {
    let zero = iconst64(builder, 0);
    let width_v = iconst64(builder, width as i64);
    let valid = builder.ins().icmp(IntCC::UnsignedLessThan, sh, width_v);
    let six = iconst64(builder, 6);
    let word_sh = builder.ins().ushr(sh, six);
    let mask63 = iconst64(builder, 63);
    let bit_sh = builder.ins().band(sh, mask63);
    let sixty_four = iconst64(builder, 64);
    let rev = builder.ins().isub(sixty_four, bit_sh);
    let bit_zero = builder.ins().icmp(IntCC::Equal, bit_sh, zero);
    let mut out = [zero; 8];
    for i in 0..8 {
        let mut v = zero;
        let ks: Vec<usize> = if left { (0..=i).collect() } else { (i..8).collect() };
        for k in ks {
            let cand = if left {
                let hi = builder.ins().ishl(words[k], bit_sh);
                if k > 0 {
                    let cross = builder.ins().ushr(words[k - 1], rev);
                    let cross = builder.ins().select(bit_zero, zero, cross);
                    builder.ins().bor(hi, cross)
                } else {
                    hi
                }
            } else {
                let lo = builder.ins().ushr(words[k], bit_sh);
                if k < 7 {
                    let cross = builder.ins().ishl(words[k + 1], rev);
                    let cross = builder.ins().select(bit_zero, zero, cross);
                    builder.ins().bor(lo, cross)
                } else {
                    lo
                }
            };
            let delta = if left { i - k } else { k - i };
            let delta_v = iconst64(builder, delta as i64);
            let cond = builder.ins().icmp(IntCC::Equal, word_sh, delta_v);
            v = builder.ins().select(cond, cand, v);
        }
        out[i] = builder.ins().select(valid, v, zero);
    }
    mask_words(builder, out, width)
}

fn neg128(builder: &mut FunctionBuilder, lo: Value, hi: Value) -> (Value, Value) {
    let zero = iconst64(builder, 0);
    let nlo = builder.ins().isub(zero, lo);
    let borrow = builder.ins().icmp(IntCC::NotEqual, lo, zero);
    let borrow = builder.ins().uextend(types::I64, borrow);
    let nhi = builder.ins().isub(zero, hi);
    let nhi = builder.ins().isub(nhi, borrow);
    (nlo, nhi)
}

/// Unsigned 128/128 divmod by aligned shift-subtract:
/// iterations = bitlen(a) - bitlen(b) + 1 (<= 128, small
/// when the operands are narrow, the common sail case).
/// Traps on a zero divisor.
fn emit_divmod128(
    builder: &mut FunctionBuilder,
    a_lo: Value,
    a_hi: Value,
    b_lo: Value,
    b_hi: Value,
) -> (Value, Value, Value, Value) {
    let zero = iconst64(builder, 0);
    let b_lo_zero = builder.ins().icmp(IntCC::Equal, b_lo, zero);
    let b_hi_zero = builder.ins().icmp(IntCC::Equal, b_hi, zero);
    let b_zero = builder.ins().band(b_lo_zero, b_hi_zero);
    builder
        .ins()
        .trapnz(b_zero, cranelift_codegen::ir::TrapCode::INTEGER_DIVISION_BY_ZERO);
    let hi_lt = builder.ins().icmp(IntCC::UnsignedLessThan, a_hi, b_hi);
    let hi_eq = builder.ins().icmp(IntCC::Equal, a_hi, b_hi);
    let lo_lt = builder.ins().icmp(IntCC::UnsignedLessThan, a_lo, b_lo);
    let eq_lt = builder.ins().band(hi_eq, lo_lt);
    let a_lt_b = builder.ins().bor(hi_lt, eq_lt);

    let done = builder.create_block();
    for _ in 0..4 {
        builder.append_block_param(done, types::I64);
    }
    let init = builder.create_block();
    builder
        .ins()
        .brif(a_lt_b, done, &[BlockArg::Value(zero), BlockArg::Value(zero), BlockArg::Value(a_lo), BlockArg::Value(a_hi)], init, &[]);
    builder.seal_block(init);

    // init: shift = clz(b) - clz(a) >= 0; bs = b << shift.
    builder.switch_to_block(init);
    let clz128 = |builder: &mut FunctionBuilder, lo: Value, hi: Value| {
        let clz_hi = builder.ins().clz(hi);
        let clz_lo = builder.ins().clz(lo);
        let sixty_four = iconst64(builder, 64);
        let clz_lo = builder.ins().iadd(clz_lo, sixty_four);
        let hi_zero = builder.ins().icmp(IntCC::Equal, hi, zero);
        builder.ins().select(hi_zero, clz_lo, clz_hi)
    };
    let clz_a = clz128(builder, a_lo, a_hi);
    let clz_b = clz128(builder, b_lo, b_hi);
    let shift = builder.ins().isub(clz_b, clz_a);
    let sixty_four = iconst64(builder, 64);
    let ge64 = builder
        .ins()
        .icmp(IntCC::UnsignedGreaterThanOrEqual, shift, sixty_four);
    let mask63 = iconst64(builder, 63);
    let amt = builder.ins().band(shift, mask63);
    let lo_shifted = builder.ins().ishl(b_lo, amt);
    let hi_shifted = builder.ins().ishl(b_hi, amt);
    let rev = builder.ins().isub(sixty_four, amt);
    let carry = builder.ins().ushr(b_lo, rev);
    let amt_zero = builder.ins().icmp(IntCC::Equal, amt, zero);
    let no_carry = builder.ins().bor(amt_zero, ge64);
    let carry = builder.ins().select(no_carry, zero, carry);
    let bs_lo = builder.ins().select(ge64, zero, lo_shifted);
    let bs_hi_wide = builder.ins().bor(hi_shifted, carry);
    let bs_hi = builder.ins().select(ge64, lo_shifted, bs_hi_wide);

    let loop_block = builder.create_block();
    for _ in 0..7 {
        builder.append_block_param(loop_block, types::I64);
    }
    builder.ins().jump(
        loop_block,
        &[BlockArg::Value(shift), BlockArg::Value(a_lo), BlockArg::Value(a_hi), BlockArg::Value(zero), BlockArg::Value(zero), BlockArg::Value(bs_lo), BlockArg::Value(bs_hi)],
    );

    builder.switch_to_block(loop_block);
    let p = builder.block_params(loop_block).to_vec();
    let (i, r_lo, r_hi, q_lo, q_hi, bs_lo, bs_hi) = (p[0], p[1], p[2], p[3], p[4], p[5], p[6]);
    let hi_gt = builder.ins().icmp(IntCC::UnsignedGreaterThan, r_hi, bs_hi);
    let hi_eq = builder.ins().icmp(IntCC::Equal, r_hi, bs_hi);
    let lo_ge = builder
        .ins()
        .icmp(IntCC::UnsignedGreaterThanOrEqual, r_lo, bs_lo);
    let eq_ge = builder.ins().band(hi_eq, lo_ge);
    let ge = builder.ins().bor(hi_gt, eq_ge);
    let (d_lo, borrow) = builder.ins().usub_overflow(r_lo, bs_lo);
    let borrow = builder.ins().uextend(types::I64, borrow);
    let d_hi = builder.ins().isub(r_hi, bs_hi);
    let d_hi = builder.ins().isub(d_hi, borrow);
    let r_lo2 = builder.ins().select(ge, d_lo, r_lo);
    let r_hi2 = builder.ins().select(ge, d_hi, r_hi);
    // q |= 1 << i when ge.
    let amt = builder.ins().band(i, mask63);
    let one = iconst64(builder, 1);
    let bit = builder.ins().ishl(one, amt);
    let i_lt64 = builder.ins().icmp(IntCC::UnsignedLessThan, i, sixty_four);
    let bit_lo = builder.ins().select(i_lt64, bit, zero);
    let bit_hi = builder.ins().select(i_lt64, zero, bit);
    let q_lo_or = builder.ins().bor(q_lo, bit_lo);
    let q_hi_or = builder.ins().bor(q_hi, bit_hi);
    let q_lo2 = builder.ins().select(ge, q_lo_or, q_lo);
    let q_hi2 = builder.ins().select(ge, q_hi_or, q_hi);
    // bs >>= 1.
    let bs_lo2 = builder.ins().ushr(bs_lo, one);
    let bs_carry = builder.ins().ishl(bs_hi, mask63);
    let bs_lo2 = builder.ins().bor(bs_lo2, bs_carry);
    let bs_hi2 = builder.ins().ushr(bs_hi, one);
    let i1 = builder.ins().iadd_imm_s(i, -1);
    let last = builder.ins().icmp(IntCC::Equal, i, zero);
    builder.ins().brif(
        last,
        done,
        &[BlockArg::Value(q_lo2), BlockArg::Value(q_hi2), BlockArg::Value(r_lo2), BlockArg::Value(r_hi2)],
        loop_block,
        &[BlockArg::Value(i1), BlockArg::Value(r_lo2), BlockArg::Value(r_hi2), BlockArg::Value(q_lo2), BlockArg::Value(q_hi2), BlockArg::Value(bs_lo2), BlockArg::Value(bs_hi2)],
    );
    builder.seal_block(loop_block);
    builder.seal_block(done);
    builder.switch_to_block(done);
    let p = builder.block_params(done).to_vec();
    (p[0], p[1], p[2], p[3])
}

fn emit_pure_body(
    builder: &mut FunctionBuilder,
    name: &str,
    params: &[Value],
) -> Result<(), String> {
    let zero = iconst64(builder, 0);
    // i128/u128 div/rem: (a_lo, a_hi, b_lo, b_hi, out).
    if let Some(rest) = name
        .strip_prefix("__cl_u128_")
        .map(|r| (false, r))
        .or_else(|| name.strip_prefix("__cl_i128_").map(|r| (true, r)))
    {
        let (signed, op) = rest;
        let (a_lo, a_hi, b_lo, b_hi, out) = (params[0], params[1], params[2], params[3], params[4]);
        let (q_lo, q_hi, r_lo, r_hi) = if signed {
            let sign_a = builder.ins().icmp_imm_s(IntCC::SignedLessThan, a_hi, 0);
            let sign_b = builder.ins().icmp_imm_s(IntCC::SignedLessThan, b_hi, 0);
            let (na_lo, na_hi) = neg128(builder, a_lo, a_hi);
            let (nb_lo, nb_hi) = neg128(builder, b_lo, b_hi);
            let aa_lo = builder.ins().select(sign_a, na_lo, a_lo);
            let aa_hi = builder.ins().select(sign_a, na_hi, a_hi);
            let ab_lo = builder.ins().select(sign_b, nb_lo, b_lo);
            let ab_hi = builder.ins().select(sign_b, nb_hi, b_hi);
            let (q_lo, q_hi, r_lo, r_hi) = emit_divmod128(builder, aa_lo, aa_hi, ab_lo, ab_hi);
            let (nq_lo, nq_hi) = neg128(builder, q_lo, q_hi);
            let (nr_lo, nr_hi) = neg128(builder, r_lo, r_hi);
            let q_sign = builder.ins().bxor(sign_a, sign_b);
            (
                builder.ins().select(q_sign, nq_lo, q_lo),
                builder.ins().select(q_sign, nq_hi, q_hi),
                builder.ins().select(sign_a, nr_lo, r_lo),
                builder.ins().select(sign_a, nr_hi, r_hi),
            )
        } else {
            emit_divmod128(builder, a_lo, a_hi, b_lo, b_hi)
        };
        let (res_lo, res_hi) = if op == "div" { (q_lo, q_hi) } else { (r_lo, r_hi) };
        builder
            .ins()
            .store(MemFlagsData::trusted(), res_lo, out, 0);
        builder
            .ins()
            .store(MemFlagsData::trusted(), res_hi, out, 8);
        builder.ins().return_(&[]);
        return Ok(());
    }

    let (n, op) = parse_bits_name(name).ok_or_else(|| format!("unknown pure function {name}"))?;
    let parse_width = |s: &str| -> Result<usize, String> {
        let w: usize = s
            .parse()
            .map_err(|_| format!("bad width in pure function {name}"))?;
        if !(1..=512).contains(&w) {
            return Err(format!("width out of range in pure function {name}"));
        }
        Ok(w)
    };
    match op {
        "zero" => {
            store_words(builder, params[0], &[zero; 8]);
        }
        "ones" => {
            let words = ones_words(builder, n);
            store_words(builder, params[0], &words);
        }
        "from_u64" => {
            let mut words = [zero; 8];
            words[0] = params[0];
            let words = mask_words(builder, words, n);
            store_words(builder, params[1], &words);
        }
        "from_u128" => {
            let mut words = [zero; 8];
            words[0] = params[0];
            words[1] = params[1];
            let words = mask_words(builder, words, n);
            store_words(builder, params[2], &words);
        }
        "from_bool" => {
            let is_true = builder.ins().icmp_imm_s(IntCC::NotEqual, params[0], 0);
            let one = iconst64(builder, 1);
            let mut words = [zero; 8];
            words[0] = builder.ins().select(is_true, one, zero);
            let words = mask_words(builder, words, n);
            store_words(builder, params[1], &words);
        }
        "to_u64" => {
            let w = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), params[0], 0);
            builder.ins().return_(&[w]);
            return Ok(());
        }
        "is_zero" => {
            let words = load_words(builder, params[0]);
            let mut acc = zero;
            for w in words {
                acc = builder.ins().bor(acc, w);
            }
            let is_zero = builder.ins().icmp(IntCC::Equal, acc, zero);
            let r = builder.ins().uextend(types::I32, is_zero);
            builder.ins().return_(&[r]);
            return Ok(());
        }
        "to_bool" => {
            // Stub semantics: to_u64() != 0 (low word only).
            let w = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), params[0], 0);
            let nz = builder.ins().icmp(IntCC::NotEqual, w, zero);
            let r = builder.ins().uextend(types::I32, nz);
            builder.ins().return_(&[r]);
            return Ok(());
        }
        "get" => {
            let (ptr, idx) = (params[0], params[1]);
            let n_v = iconst64(builder, n as i64);
            let valid = builder.ins().icmp(IntCC::UnsignedLessThan, idx, n_v);
            let words = load_words(builder, ptr);
            let six = iconst64(builder, 6);
            let word_idx = builder.ins().ushr(idx, six);
            let mask63 = iconst64(builder, 63);
            let bit_idx = builder.ins().band(idx, mask63);
            let mut word = zero;
            for (k, w) in words.iter().enumerate() {
                let k_v = iconst64(builder, k as i64);
                let cond = builder.ins().icmp(IntCC::Equal, word_idx, k_v);
                word = builder.ins().select(cond, *w, word);
            }
            let shifted = builder.ins().ushr(word, bit_idx);
            let one = iconst64(builder, 1);
            let bit = builder.ins().band(shifted, one);
            let neg_one = iconst64(builder, -1);
            let r = builder.ins().select(valid, bit, neg_one);
            let r = builder.ins().ireduce(types::I32, r);
            builder.ins().return_(&[r]);
            return Ok(());
        }
        "set" => {
            let (ptr, idx, val) = (params[0], params[1], params[2]);
            let n_v = iconst64(builder, n as i64);
            let valid = builder.ins().icmp(IntCC::UnsignedLessThan, idx, n_v);
            let ok_block = builder.create_block();
            let bad_block = builder.create_block();
            builder.ins().brif(valid, ok_block, &[], bad_block, &[]);
            builder.seal_block(ok_block);
            builder.seal_block(bad_block);
            builder.switch_to_block(bad_block);
            let one32 = builder.ins().iconst(types::I32, 1);
            builder.ins().return_(&[one32]);
            builder.switch_to_block(ok_block);
            let mut words = load_words(builder, ptr);
            let six = iconst64(builder, 6);
            let word_idx = builder.ins().ushr(idx, six);
            let mask63 = iconst64(builder, 63);
            let bit_idx = builder.ins().band(idx, mask63);
            let one = iconst64(builder, 1);
            let mask = builder.ins().ishl(one, bit_idx);
            let not_mask = builder.ins().bnot(mask);
            let val_true = builder.ins().icmp_imm_s(IntCC::NotEqual, val, 0);
            for (k, w) in words.iter_mut().enumerate() {
                let set_w = builder.ins().bor(*w, mask);
                let clr_w = builder.ins().band(*w, not_mask);
                let new_w = builder.ins().select(val_true, set_w, clr_w);
                let k_v = iconst64(builder, k as i64);
                let cond = builder.ins().icmp(IntCC::Equal, word_idx, k_v);
                *w = builder.ins().select(cond, new_w, *w);
            }
            store_words(builder, ptr, &words);
            let zero32 = builder.ins().iconst(types::I32, 0);
            builder.ins().return_(&[zero32]);
            return Ok(());
        }
        "add" | "sub" | "mul" | "and" | "or" | "xor" => {
            let a = load_words(builder, params[0]);
            let b = load_words(builder, params[1]);
            let out = match op {
                "add" => add_words(builder, a, b),
                "sub" => sub_words(builder, a, b),
                "mul" => mul_words(builder, a, b),
                _ => {
                    let mut out = a;
                    for i in 0..8 {
                        out[i] = match op {
                            "and" => builder.ins().band(a[i], b[i]),
                            "or" => builder.ins().bor(a[i], b[i]),
                            _ => builder.ins().bxor(a[i], b[i]),
                        };
                    }
                    out
                }
            };
            let out = mask_words(builder, out, n);
            store_words(builder, params[2], &out);
        }
        "neg" => {
            let a = load_words(builder, params[0]);
            let out = sub_words(builder, [zero; 8], a);
            let out = mask_words(builder, out, n);
            store_words(builder, params[1], &out);
        }
        "not" => {
            let a = load_words(builder, params[0]);
            let mut out = a;
            for w in out.iter_mut() {
                *w = builder.ins().bnot(*w);
            }
            let out = mask_words(builder, out, n);
            store_words(builder, params[1], &out);
        }
        "shl" | "shr" => {
            let a = load_words(builder, params[0]);
            let out = shift_words(builder, a, params[1], op == "shl", n);
            store_words(builder, params[2], &out);
        }
        "cmp" => {
            let a = load_words(builder, params[0]);
            let b = load_words(builder, params[1]);
            // Low to high: higher words override.
            let mut r = zero;
            let neg_one = iconst64(builder, -1);
            let one = iconst64(builder, 1);
            for i in 0..8 {
                let lt = builder.ins().icmp(IntCC::UnsignedLessThan, a[i], b[i]);
                let gt = builder.ins().icmp(IntCC::UnsignedGreaterThan, a[i], b[i]);
                let r1 = builder.ins().select(gt, one, r);
                r = builder.ins().select(lt, neg_one, r1);
            }
            let r = builder.ins().ireduce(types::I32, r);
            builder.ins().return_(&[r]);
            return Ok(());
        }
        _ if op.starts_with("slice_") => {
            let dst = parse_width(&op["slice_".len()..])?;
            let (ptr, lo, out) = (params[0], params[1], params[2]);
            // Valid iff 0 <= lo and lo + dst <= n (stub).
            let lo_nonneg = builder.ins().icmp_imm_s(IntCC::SignedGreaterThanOrEqual, lo, 0);
            let limit = iconst64(builder, (n as i64) - (dst as i64));
            let lo_ok = builder.ins().icmp(IntCC::SignedLessThanOrEqual, lo, limit);
            let valid = builder.ins().band(lo_nonneg, lo_ok);
            let ok_block = builder.create_block();
            let bad_block = builder.create_block();
            builder.ins().brif(valid, ok_block, &[], bad_block, &[]);
            builder.seal_block(ok_block);
            builder.seal_block(bad_block);
            builder.switch_to_block(bad_block);
            let one32 = builder.ins().iconst(types::I32, 1);
            builder.ins().return_(&[one32]);
            builder.switch_to_block(ok_block);
            let a = load_words(builder, ptr);
            let shifted = shift_words(builder, a, lo, false, n);
            let out_words = mask_words(builder, shifted, dst);
            store_words(builder, out, &out_words);
            let zero32 = builder.ins().iconst(types::I32, 0);
            builder.ins().return_(&[zero32]);
            return Ok(());
        }
        _ if op.starts_with("concat_") => {
            let rest = &op["concat_".len()..];
            let (m_s, dst_s) = rest
                .split_once('_')
                .ok_or_else(|| format!("bad concat pure function {name}"))?;
            let m = parse_width(m_s)?;
            let dst = parse_width(dst_s)?;
            if dst != n + m {
                return Err(format!(
                    "concat width mismatch in pure function {name}: {n} + {m} != {dst}"
                ));
            }
            let a = load_words(builder, params[0]);
            let b = load_words(builder, params[1]);
            let m_v = iconst64(builder, m as i64);
            let hi = shift_words(builder, a, m_v, true, dst);
            let mut out = hi;
            for i in 0..8 {
                out[i] = builder.ins().bor(hi[i], b[i]);
            }
            let out = mask_words(builder, out, dst);
            store_words(builder, params[2], &out);
        }
        _ if op.starts_with("zext_") || op.starts_with("sext_") => {
            let is_sext = op.starts_with("sext_");
            let dst = parse_width(&op[5..])?;
            if dst < n {
                return Err(format!(
                    "extension narrows in pure function {name}: {n} -> {dst}"
                ));
            }
            let a = load_words(builder, params[0]);
            let mut out = mask_words(builder, a, dst);
            if is_sext {
                // Fill bits >= n when the sign bit is set.
                let sign_word = a[(n - 1) / 64];
                let sign = builder
                    .ins()
                    .ushr_imm_s(sign_word, ((n - 1) % 64) as i64);
                let one = iconst64(builder, 1);
                let sign = builder.ins().band(sign, one);
                let sign_set = builder.ins().icmp(IntCC::NotEqual, sign, zero);
                for (i, w) in out.iter_mut().enumerate() {
                    let fill: u64 = if (i + 1) * 64 <= n {
                        0
                    } else if i * 64 >= n {
                        u64::MAX
                    } else {
                        u64::MAX << (n % 64)
                    };
                    if fill != 0 {
                        let fill_v = iconst64(builder, fill as i64);
                        let filled = builder.ins().bor(*w, fill_v);
                        *w = builder.ins().select(sign_set, filled, *w);
                    }
                }
                out = mask_words(builder, out, dst);
            }
            store_words(builder, params[1], &out);
        }
        _ => return Err(format!("unknown pure function {name}")),
    }
    builder.ins().return_(&[]);
    Ok(())
}

fn compile_one_pure(
    isa: &cranelift_codegen::isa::OwnedTargetIsa,
    model: &Model,
    layouts: &LayoutPlan,
    name: &str,
) -> Result<(Vec<u8>, CodegenOutput), String> {
    let obj_builder = ObjectBuilder::new(isa.clone(), "model", default_libcall_names())
        .map_err(|e| format!("object builder: {e}"))?;
    let mut module = ObjectModule::new(obj_builder);
    let mut shared = Shared {
        model,
        layouts,
        externs: FastMap::default(),
        faults: Vec::new(),
        fault_identity: format!("pure:{name}"),
        fault_salt: current_fault_salt(),
        assert_ordinal: 0,
        oob_codes: FastMap::default(),
        oob_ordinal: 0,
        bits_widths: BTreeSet::new(),
        bits_slices: BTreeSet::new(),
        bits_exts: BTreeSet::new(),
        bits_concat: BTreeSet::new(),
        struct_binops: BTreeSet::new(),
        enum_makes: BTreeMap::new(),
        enum_fields: BTreeMap::new(),
        helper_instances: Vec::new(),
        std_shims: BTreeMap::new(),
        option_helpers: BTreeMap::new(),
        result_helpers: BTreeMap::new(),
        format_shims: BTreeMap::new(),
        sim_add_named: BTreeSet::new(),
        bind_shims: BTreeMap::new(),
        cl_new_comps: BTreeSet::new(),
        plain_call_shims: BTreeMap::new(),
        pure_ops: BTreeSet::new(),
        const_used: BTreeSet::new(),
        closure_counter: 0,
        str_lit_counter: 0,
        extern_sigs: FastMap::default(),
        local_decls: Vec::new(),
        data_decls: Vec::new(),
    };
    let (params, returns) = pure_sig(name)?;
    let sig = sysv_sig(&params, &returns);
    let fid = module
        .declare_function(name, Linkage::Export, &sig)
        .map_err(|e| format!("declare {name}: {e}"))?;
    shared.local_decls.push((fid.as_u32(), name.to_string()));
    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    ctx.func.name = cranelift_codegen::ir::UserFuncName::user(0, fid.as_u32());
    let mut fctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fctx);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    let entry_params = builder.block_params(entry).to_vec();
    emit_pure_body(&mut builder, name, &entry_params)?;
    builder.seal_block(entry);
    builder.finalize(module.target_config());
    if !capture_fn(name, &ctx.func, &shared) {
        if let Err(e) = module.define_function(fid, &mut ctx) {
            return Err(format!("define {name}: {e:?}\n--- IR ---\n{}", ctx.func));
        }
    }
    let bytes = if crate::wasm::capture_active() {
        Vec::new()
    } else {
        let product = module.finish();
        product.emit().map_err(|e| format!("emit object: {e}"))?
    };
    let out = CodegenOutput {
        faults: shared.faults,
        bits_widths: shared.bits_widths,
        bits_slices: shared.bits_slices,
        bits_exts: shared.bits_exts,
        bits_concat: shared.bits_concat,
        struct_binops: shared.struct_binops,
        enum_makes: shared.enum_makes,
        enum_fields: shared.enum_fields,
        helper_instances: shared.helper_instances,
        compiled_helpers: BTreeMap::new(),
        std_shims: shared.std_shims,
        option_helpers: shared.option_helpers,
        result_helpers: shared.result_helpers,
        format_shims: shared.format_shims,
        sim_add_named: shared.sim_add_named,
        bind_shims: shared.bind_shims,
        fallback_plain_methods: BTreeSet::new(),
        fallback_actions: BTreeSet::new(),
        cl_new_comps: shared.cl_new_comps,
        plain_call_shims: shared.plain_call_shims,
        pure_ops: shared.pure_ops,
        rdy_compiled: BTreeSet::new(),
        rdy_fallbacks: BTreeMap::new(),
        tramp_compiled: BTreeSet::new(),
        tramp_fallbacks: BTreeMap::new(),
        exec_compiled: BTreeSet::new(),
        exec_fallbacks: BTreeMap::new(),
        const_used: shared.const_used,
        const_compiled: BTreeSet::new(),
        const_fallbacks: BTreeMap::new(),
        cl_new_compiled: BTreeSet::new(),
        cl_new_fallbacks: BTreeMap::new(),
        plaincall_compiled: BTreeSet::new(),
        plaincall_fallbacks: BTreeMap::new(),
    };
    Ok((bytes, out))
}

// ---- dispatch trampolines (batch 9b) ----
//
// One call + one rdy trampoline per callee action (the
// family index arrives at runtime in the entry, so no
// per-index objects): `__cl_tramp_<Comp>_<action>` /
// `__cl_rdytramp_<Comp>_<action>`, ABI per
// ratchet::RawBinding (docs §9a). The call trampoline
// unpacks the caller argument (unit / single / canonical
// ClTupleN declaration-order offsets) into the compiled
// action's per-arg pointers; the rdy trampoline wraps
// the derived-rdy function, mapping fault c to -c and
// the bool out-param to 1/0. Bind installs these into
// the binding entry; dispatch still goes through the
// typed shims until the flip (9e), so a trampoline
// failure only keeps the typed adapter trampolines.

pub(crate) fn tramp_symbols(comp: &str, action: &str) -> (String, String) {
    (
        format!("__cl_tramp_{comp}_{action}"),
        format!("__cl_rdytramp_{comp}_{action}"),
    )
}

fn compile_one_tramp(
    isa: &cranelift_codegen::isa::OwnedTargetIsa,
    model: &Model,
    layouts: &LayoutPlan,
    comp: &ComponentDef,
    action: &ActionDef,
) -> Result<(Vec<u8>, CodegenOutput), String> {
    let call_args: &[(String, Ty)] = if action.family {
        if action.args.is_empty() {
            return Err("family callee without index argument".to_string());
        }
        &action.args[1..]
    } else {
        &action.args[..]
    };
    // Caller argument tuple field offsets (canonical
    // declaration order); single/unit need none.
    let offsets: Vec<u64> = if call_args.len() > 1 {
        let tuple_ty = Ty::Tuple(call_args.iter().map(|(_, t)| t.clone()).collect());
        let cl = crate::layouts::canonical_layout_of(model, &tuple_ty)
            .map_err(|e| format!("trampoline arg tuple layout: {e}"))?;
        if cl.field_offsets.len() != call_args.len() {
            return Err("trampoline arg tuple offset count mismatch".to_string());
        }
        cl.field_offsets.iter().map(|(_, o)| *o).collect()
    } else {
        vec![0; call_args.len()]
    };
    let obj_builder = ObjectBuilder::new(isa.clone(), "model", default_libcall_names())
        .map_err(|e| format!("object builder: {e}"))?;
    let mut module = ObjectModule::new(obj_builder);
    let mut shared = Shared {
        model,
        layouts,
        externs: FastMap::default(),
        faults: Vec::new(),
        fault_identity: format!("tramp:{}::{}", comp.name, action.name),
        fault_salt: current_fault_salt(),
        assert_ordinal: 0,
        oob_codes: FastMap::default(),
        oob_ordinal: 0,
        bits_widths: BTreeSet::new(),
        bits_slices: BTreeSet::new(),
        bits_exts: BTreeSet::new(),
        bits_concat: BTreeSet::new(),
        struct_binops: BTreeSet::new(),
        enum_makes: BTreeMap::new(),
        enum_fields: BTreeMap::new(),
        helper_instances: Vec::new(),
        std_shims: BTreeMap::new(),
        option_helpers: BTreeMap::new(),
        result_helpers: BTreeMap::new(),
        format_shims: BTreeMap::new(),
        sim_add_named: BTreeSet::new(),
        bind_shims: BTreeMap::new(),
        cl_new_comps: BTreeSet::new(),
        plain_call_shims: BTreeMap::new(),
        pure_ops: BTreeSet::new(),
        const_used: BTreeSet::new(),
        closure_counter: 0,
        str_lit_counter: 0,
        extern_sigs: FastMap::default(),
        local_decls: Vec::new(),
        data_decls: Vec::new(),
    };
    let (call_sym, rdy_sym) = tramp_symbols(&comp.name, &action.name);
    // --- call trampoline: (instance, index, args, out, desc, entry) -> i32
    {
        let sig = sysv_sig(&[types::I64; 6], &[types::I32]);
        let fid = module
            .declare_function(&call_sym, Linkage::Export, &sig)
            .map_err(|e| format!("declare {call_sym}: {e}"))?;
        shared.local_decls.push((fid.as_u32(), call_sym.clone()));
        let mut ctx = module.make_context();
        ctx.func.signature = sig;
        ctx.func.name = cranelift_codegen::ir::UserFuncName::user(0, fid.as_u32());
        let mut fctx = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        let p = builder.block_params(entry).to_vec();
        let mut call_ptrs: Vec<Value> = vec![p[0]];
        if action.family {
            let slot = builder.create_sized_stack_slot(StackSlotData::new(
                StackSlotKind::ExplicitSlot,
                8,
                3,
            ));
            let addr = builder.ins().stack_addr(types::I64, slot, 0);
            builder.ins().store(MemFlagsData::trusted(), p[1], addr, 0);
            call_ptrs.push(addr);
        }
        for off in &offsets {
            if *off == 0 {
                call_ptrs.push(p[2]);
            } else {
                call_ptrs.push(builder.ins().iadd_imm_s(p[2], *off as i64));
            }
        }
        call_ptrs.push(p[3]);
        call_ptrs.push(p[4]);
        let params = vec![types::I64; call_ptrs.len()];
        let action_sym = format!("__cl_{}_{}", comp.name, action.name);
        let res = call_extern(
            &mut builder,
            &mut module,
            &mut shared,
            &action_sym,
            &params,
            &[types::I32],
            &call_ptrs,
        )?;
        builder.ins().return_(&[res[0]]);
        builder.seal_block(entry);
        builder.finalize(module.target_config());
        if !capture_fn(&call_sym, &ctx.func, &shared) {
            module
                .define_function(fid, &mut ctx)
                .map_err(|e| format!("define {call_sym}: {e:?}"))?;
        }
    }
    // --- rdy trampoline: (instance, index, desc, entry) -> i32
    {
        let sig = sysv_sig(&[types::I64; 4], &[types::I32]);
        let fid = module
            .declare_function(&rdy_sym, Linkage::Export, &sig)
            .map_err(|e| format!("declare {rdy_sym}: {e}"))?;
        shared.local_decls.push((fid.as_u32(), rdy_sym.clone()));
        let mut ctx = module.make_context();
        ctx.func.signature = sig;
        ctx.func.name = cranelift_codegen::ir::UserFuncName::user(0, fid.as_u32());
        let mut fctx = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        let p = builder.block_params(entry).to_vec();
        let slot = builder.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            16,
            3,
        ));
        let idx_addr = builder.ins().stack_addr(types::I64, slot, 0);
        let bool_addr = builder.ins().stack_addr(types::I64, slot, 8);
        let zero64 = builder.ins().iconst(types::I64, 0);
        builder
            .ins()
            .store(MemFlagsData::trusted(), zero64, bool_addr, 0);
        let mut call_ptrs: Vec<Value> = vec![p[0]];
        if action.family {
            builder
                .ins()
                .store(MemFlagsData::trusted(), p[1], idx_addr, 0);
            call_ptrs.push(idx_addr);
        }
        call_ptrs.push(bool_addr);
        call_ptrs.push(p[2]);
        let params = vec![types::I64; call_ptrs.len()];
        let rdy_fn_sym = format!("__cl_{}___cl_rdy_{}", comp.name, action.name);
        let res = call_extern(
            &mut builder,
            &mut module,
            &mut shared,
            &rdy_fn_sym,
            &params,
            &[types::I32],
            &call_ptrs,
        )?;
        let code = res[0];
        let zero32 = builder.ins().iconst(types::I32, 0);
        let is_err = builder.ins().icmp(IntCC::NotEqual, code, zero32);
        let err_block = builder.create_block();
        let ok_block = builder.create_block();
        builder.ins().brif(is_err, err_block, &[], ok_block, &[]);
        builder.seal_block(entry);
        builder.seal_block(err_block);
        builder.seal_block(ok_block);
        builder.switch_to_block(err_block);
        let neg = builder.ins().ineg(code);
        builder.ins().return_(&[neg]);
        builder.switch_to_block(ok_block);
        let b = builder
            .ins()
            .load(types::I8, MemFlagsData::trusted(), bool_addr, 0);
        let b32 = builder.ins().uextend(types::I32, b);
        builder.ins().return_(&[b32]);
        builder.finalize(module.target_config());
        if !capture_fn(&rdy_sym, &ctx.func, &shared) {
            module
                .define_function(fid, &mut ctx)
                .map_err(|e| format!("define {rdy_sym}: {e:?}"))?;
        }
    }
    let bytes = if crate::wasm::capture_active() {
        Vec::new()
    } else {
        let product = module.finish();
        product.emit().map_err(|e| format!("emit object: {e}"))?
    };
    let out = CodegenOutput {
        faults: shared.faults,
        bits_widths: shared.bits_widths,
        bits_slices: shared.bits_slices,
        bits_exts: shared.bits_exts,
        bits_concat: shared.bits_concat,
        struct_binops: shared.struct_binops,
        enum_makes: shared.enum_makes,
        enum_fields: shared.enum_fields,
        helper_instances: shared.helper_instances,
        compiled_helpers: BTreeMap::new(),
        std_shims: shared.std_shims,
        option_helpers: shared.option_helpers,
        result_helpers: shared.result_helpers,
        format_shims: shared.format_shims,
        sim_add_named: shared.sim_add_named,
        bind_shims: shared.bind_shims,
        fallback_plain_methods: BTreeSet::new(),
        fallback_actions: BTreeSet::new(),
        cl_new_comps: shared.cl_new_comps,
        plain_call_shims: shared.plain_call_shims,
        pure_ops: shared.pure_ops,
        rdy_compiled: BTreeSet::new(),
        rdy_fallbacks: BTreeMap::new(),
        tramp_compiled: BTreeSet::new(),
        tramp_fallbacks: BTreeMap::new(),
        exec_compiled: BTreeSet::new(),
        exec_fallbacks: BTreeMap::new(),
        const_used: shared.const_used,
        const_compiled: BTreeSet::new(),
        const_fallbacks: BTreeMap::new(),
        cl_new_compiled: BTreeSet::new(),
        cl_new_fallbacks: BTreeMap::new(),
        plaincall_compiled: BTreeSet::new(),
        plaincall_fallbacks: BTreeMap::new(),
    };
    Ok((bytes, out))
}

// ---- exec trampolines (batch 9c) ----
//
// `__cl_exectramp_<Comp>_<action>(instance, desc) -> i32`
// for once/commit actions: the uniform exec ABI the
// table-driven registrar descriptor points at, so tick
// over tables needs no per-action signature knowledge.
// The action's return value (unit for valid once/commit
// actions) lands in a dummy stack slot.

pub(crate) fn exec_tramp_symbol(comp: &str, action: &str) -> String {
    format!("__cl_exectramp_{comp}_{action}")
}

fn compile_one_exec_tramp(
    isa: &cranelift_codegen::isa::OwnedTargetIsa,
    model: &Model,
    layouts: &LayoutPlan,
    comp: &ComponentDef,
    action: &ActionDef,
) -> Result<(Vec<u8>, CodegenOutput), String> {
    if !action.args.is_empty() {
        return Err("once/commit action with arguments".to_string());
    }
    let ret_size = crate::layouts::canonical_layout_of(model, &action.ret)
        .map(|cl| cl.size)
        .unwrap_or(8);
    let slot_size = ((ret_size.max(8) + 15) & !15) as u32;
    let obj_builder = ObjectBuilder::new(isa.clone(), "model", default_libcall_names())
        .map_err(|e| format!("object builder: {e}"))?;
    let mut module = ObjectModule::new(obj_builder);
    let mut shared = Shared {
        model,
        layouts,
        externs: FastMap::default(),
        faults: Vec::new(),
        fault_identity: format!("exectramp:{}::{}", comp.name, action.name),
        fault_salt: current_fault_salt(),
        assert_ordinal: 0,
        oob_codes: FastMap::default(),
        oob_ordinal: 0,
        bits_widths: BTreeSet::new(),
        bits_slices: BTreeSet::new(),
        bits_exts: BTreeSet::new(),
        bits_concat: BTreeSet::new(),
        struct_binops: BTreeSet::new(),
        enum_makes: BTreeMap::new(),
        enum_fields: BTreeMap::new(),
        helper_instances: Vec::new(),
        std_shims: BTreeMap::new(),
        option_helpers: BTreeMap::new(),
        result_helpers: BTreeMap::new(),
        format_shims: BTreeMap::new(),
        sim_add_named: BTreeSet::new(),
        bind_shims: BTreeMap::new(),
        cl_new_comps: BTreeSet::new(),
        plain_call_shims: BTreeMap::new(),
        pure_ops: BTreeSet::new(),
        const_used: BTreeSet::new(),
        closure_counter: 0,
        str_lit_counter: 0,
        extern_sigs: FastMap::default(),
        local_decls: Vec::new(),
        data_decls: Vec::new(),
    };
    let sym = exec_tramp_symbol(&comp.name, &action.name);
    let sig = sysv_sig(&[types::I64; 2], &[types::I32]);
    let fid = module
        .declare_function(&sym, Linkage::Export, &sig)
        .map_err(|e| format!("declare {sym}: {e}"))?;
    shared.local_decls.push((fid.as_u32(), sym.clone()));
    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    ctx.func.name = cranelift_codegen::ir::UserFuncName::user(0, fid.as_u32());
    let mut fctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fctx);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    let p = builder.block_params(entry).to_vec();
    let slot = builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        slot_size,
        4,
    ));
    let out_addr = builder.ins().stack_addr(types::I64, slot, 0);
    let action_sym = format!("__cl_{}_{}", comp.name, action.name);
    let res = call_extern(
        &mut builder,
        &mut module,
        &mut shared,
        &action_sym,
        &[types::I64; 3],
        &[types::I32],
        &[p[0], out_addr, p[1]],
    )?;
    builder.ins().return_(&[res[0]]);
    builder.seal_block(entry);
    builder.finalize(module.target_config());
    if !capture_fn(&sym, &ctx.func, &shared) {
        module
            .define_function(fid, &mut ctx)
            .map_err(|e| format!("define {sym}: {e:?}"))?;
    }
    let bytes = if crate::wasm::capture_active() {
        Vec::new()
    } else {
        let product = module.finish();
        product.emit().map_err(|e| format!("emit object: {e}"))?
    };
    let out = CodegenOutput {
        faults: shared.faults,
        bits_widths: shared.bits_widths,
        bits_slices: shared.bits_slices,
        bits_exts: shared.bits_exts,
        bits_concat: shared.bits_concat,
        struct_binops: shared.struct_binops,
        enum_makes: shared.enum_makes,
        enum_fields: shared.enum_fields,
        helper_instances: shared.helper_instances,
        compiled_helpers: BTreeMap::new(),
        std_shims: shared.std_shims,
        option_helpers: shared.option_helpers,
        result_helpers: shared.result_helpers,
        format_shims: shared.format_shims,
        sim_add_named: shared.sim_add_named,
        bind_shims: shared.bind_shims,
        fallback_plain_methods: BTreeSet::new(),
        fallback_actions: BTreeSet::new(),
        cl_new_comps: shared.cl_new_comps,
        plain_call_shims: shared.plain_call_shims,
        pure_ops: shared.pure_ops,
        rdy_compiled: BTreeSet::new(),
        rdy_fallbacks: BTreeMap::new(),
        tramp_compiled: BTreeSet::new(),
        tramp_fallbacks: BTreeMap::new(),
        exec_compiled: BTreeSet::new(),
        exec_fallbacks: BTreeMap::new(),
        const_used: shared.const_used,
        const_compiled: BTreeSet::new(),
        const_fallbacks: BTreeMap::new(),
        cl_new_compiled: BTreeSet::new(),
        cl_new_fallbacks: BTreeMap::new(),
        plaincall_compiled: BTreeSet::new(),
        plaincall_fallbacks: BTreeMap::new(),
    };
    Ok((bytes, out))
}

// ---- derived rdy (batch 5b) ----
//
// The frontend compiles each callee's derived `rdy` — guard
// expression && derived slot/batch checks — as its own
// action-shaped function `__cl_<Comp>___cl_rdy_<action>`
// (family callees take the bind-time index), mirroring the
// derive-generated `__cl_rdy_<action>` method exactly:
// set-writes minus consume-before-set and batch-checked
// fields get the all-free check, batch checks get room /
// capacity checks, and checked-helper calls get the check
// their resolved descriptor ops imply. Nothing calls these
// yet (caller dispatch still goes through the typed
// binding); they are the dispatch targets the arena
// binding table will point at, and their compilation is
// differentially checked against the typed rdy.

/// Resolved checked-helper ops for one descriptor path:
/// HelperOp names plus total push sites, nested descriptors
/// folded in.
pub(crate) struct ResolvedHelperOps {
    pub(crate) ops: BTreeSet<String>,
    pub(crate) push_count: usize,
}

pub(crate) fn resolve_helper_ops(
    model: &Model,
    comp_module: &[String],
    descriptor: &str,
    depth: usize,
) -> Result<ResolvedHelperOps, String> {
    if depth > 32 {
        return Err(format!("helper descriptor `{descriptor}`: nesting too deep"));
    }
    let segs: Vec<String> = descriptor
        .split("::")
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .collect();
    let last = segs
        .last()
        .ok_or_else(|| format!("helper descriptor `{descriptor}`: empty path"))?;
    let name = last
        .strip_prefix("__cl_summary_")
        .ok_or_else(|| format!("helper descriptor `{descriptor}`: not a summary descriptor"))?;
    let type_seg = if segs.len() >= 2 {
        let prev = &segs[segs.len() - 2];
        if prev != "pure"
            && prev.chars().next().map(|c| c.is_ascii_uppercase()).unwrap_or(false)
        {
            Some(prev.clone())
        } else {
            None
        }
    } else {
        None
    };
    let candidates: Vec<&HelperDef> = match model.helper_overloads.get(name) {
        Some(v) => v.iter().collect(),
        None => model.helper_fns.get(name).into_iter().collect(),
    };
    let helper = if let Some(t) = &type_seg {
        let want = format!("impl::{t}");
        candidates
            .iter()
            .find(|h| h.module.as_deref() == Some(want.as_str()))
            .copied()
    } else {
        let pure: Vec<&&HelperDef> = candidates.iter().filter(|h| h.is_pure).collect();
        match pure.len() {
            1 => Some(*pure[0]),
            0 => candidates.first().copied(),
            _ => {
                // Prefer the helper whose module path ends in
                // `pure` matching the descriptor's module
                // segments; refuse a genuine ambiguity.
                let mod_segs: Vec<&String> = segs[..segs.len() - 1].iter().collect();
                let matching: Vec<&&HelperDef> = pure
                    .iter()
                    .filter(|h| {
                        let m = h.module.as_deref().unwrap_or("");
                        mod_segs.iter().all(|s| {
                            m.split("::").any(|seg| seg == s.as_str())
                        })
                    })
                    .copied()
                    .collect();
                if matching.len() == 1 {
                    Some(*matching[0])
                } else {
                    // Descriptor paths are relative to the
                    // component's module: prefer a helper in
                    // that module's `pure` submodule, then
                    // anywhere under the component module.
                    let comp_path = comp_module.join("::");
                    let exact = format!("{comp_path}::pure");
                    matching
                        .iter()
                        .find(|h| h.module.as_deref() == Some(exact.as_str()))
                        .map(|h| **h)
                        .or_else(|| {
                            let under: Vec<&&HelperDef> = matching
                                .iter()
                                .filter(|h| {
                                    h.module
                                        .as_deref()
                                        .map(|m| {
                                            m == comp_path
                                                || m.starts_with(&format!("{comp_path}::"))
                                        })
                                        .unwrap_or(false)
                                })
                                .copied()
                                .collect();
                            if under.len() == 1 {
                                Some(*under[0])
                            } else {
                                None
                            }
                        })
                }
            }
        }
    }
    .ok_or_else(|| {
        format!("helper descriptor `{descriptor}`: cannot resolve helper `{name}` uniquely")
    })?;
    let body = match (&helper.body_info, &helper.body) {
        (Some(info), Some(b)) if b.stmts.is_empty() => info.materialize()?,
        (_, Some(b)) => b.clone(),
        (Some(info), None) => info.materialize()?,
        (None, None) => {
            return Err(format!(
                "helper descriptor `{descriptor}`: helper `{name}` body unavailable"
            ))
        }
    };
    // Reconstruct the checked fn for the derive PureWalk:
    // only the &mut/& parameter shapes and the body matter.
    let mut inputs: Vec<syn::FnArg> = Vec::new();
    for (aname, aty) in &helper.args {
        let ident = syn::Ident::new(aname, proc_macro2::Span::call_site());
        let ty_str = rust_type(aty, &model.structs);
        let ty: syn::Type = syn::parse_str(&ty_str)
            .map_err(|e| format!("helper `{name}` arg type `{ty_str}`: {e}"))?;
        inputs.push(syn::parse_quote!(#ident: #ty));
    }
    let ret_ty_str = rust_type(&helper.ret, &model.structs);
    let ret_ty: syn::Type = syn::parse_str(&ret_ty_str)
        .map_err(|e| format!("helper `{name}` ret type `{ret_ty_str}`: {e}"))?;
    let fname = syn::Ident::new(name, proc_macro2::Span::call_site());
    let item: syn::ItemFn = syn::parse_quote! {
        fn #fname(#(#inputs),*) -> #ret_ty #body
    };
    let siblings: Vec<String> = model
        .helper_overloads
        .values()
        .flatten()
        .filter(|h| h.module == helper.module)
        .map(|h| h.name.clone())
        .collect();
    let (impl_types, impl_methods) = match &helper.module {
        Some(m) if m.starts_with("impl::") => (
            vec![m["impl::".len()..].to_string()],
            siblings.clone(),
        ),
        _ => (Vec::new(), Vec::new()),
    };
    let info = ratchet_derive::derive_pure_fn_ops(&item, &siblings, &impl_types, &impl_methods)
        .map_err(|e| format!("helper descriptor `{descriptor}`: {e}"))?;
    let mut ops: BTreeSet<String> = info.ops.into_iter().collect();
    let mut push_count = info.push_count;
    for nested in &info.nested {
        let sub = resolve_helper_ops(model, comp_module, nested, depth + 1)?;
        ops.extend(sub.ops);
        push_count += sub.push_count;
    }
    Ok(ResolvedHelperOps { ops, push_count })
}

/// All-free check expression for a slot/batch field value,
/// mirroring `SlotCheck::__cl_all_free`.
fn slot_all_free_expr(ty: &Ty, access: &syn::Expr, depth: usize) -> syn::Expr {
    match ty {
        Ty::Pending(_) => syn::parse_quote!((!#access.valid() || #access.consumed())),
        Ty::PendingBatch(_, _) => syn::parse_quote!((!#access.is_full())),
        Ty::Array(elem, len) => {
            let n = match len {
                ArrayLen::Const(n) => *n,
                ArrayLen::Param(_) => return syn::parse_quote!(true),
            };
            let iv = syn::Ident::new(&format!("__cl_i{depth}"), proc_macro2::Span::call_site());
            let ok = syn::Ident::new(&format!("__cl_ok{depth}"), proc_macro2::Span::call_site());
            let inner_access: syn::Expr = syn::parse_quote!(#access[#iv]);
            let inner = slot_all_free_expr(elem, &inner_access, depth + 1);
            syn::parse_quote!({
                let mut #ok = true;
                let mut #iv = 0usize;
                while #iv < #n {
                    if !#inner {
                        #ok = false;
                    }
                    #iv += 1;
                }
                #ok
            })
        }
        Ty::Vec(elem) => {
            let iv = syn::Ident::new(&format!("__cl_i{depth}"), proc_macro2::Span::call_site());
            let ok = syn::Ident::new(&format!("__cl_ok{depth}"), proc_macro2::Span::call_site());
            let inner_access: syn::Expr = syn::parse_quote!(#access[#iv]);
            let inner = slot_all_free_expr(elem, &inner_access, depth + 1);
            syn::parse_quote!({
                let mut #ok = true;
                let mut #iv = 0usize;
                while #iv < #access.len() {
                    if !#inner {
                        #ok = false;
                    }
                    #iv += 1;
                }
                #ok
            })
        }
        // Next/Poison/plain: SlotCheck is trivially true.
        _ => syn::parse_quote!(true),
    }
}

/// Room check mirroring `SlotCheck::__cl_has_room`.
fn slot_has_room_expr(ty: &Ty, access: &syn::Expr, n: usize, depth: usize) -> syn::Expr {
    match ty {
        Ty::PendingBatch(_, cap) => {
            let cap = match cap {
                ArrayLen::Const(c) => *c,
                ArrayLen::Param(_) => return syn::parse_quote!(true),
            };
            syn::parse_quote!((#access.len() + #n <= #cap))
        }
        Ty::Array(elem, len) => {
            let count = match len {
                ArrayLen::Const(c) => *c,
                ArrayLen::Param(_) => return syn::parse_quote!(true),
            };
            let iv = syn::Ident::new(&format!("__cl_i{depth}"), proc_macro2::Span::call_site());
            let ok = syn::Ident::new(&format!("__cl_ok{depth}"), proc_macro2::Span::call_site());
            let inner_access: syn::Expr = syn::parse_quote!(#access[#iv]);
            let inner = slot_has_room_expr(elem, &inner_access, n, depth + 1);
            syn::parse_quote!({
                let mut #ok = true;
                let mut #iv = 0usize;
                while #iv < #count {
                    if !#inner {
                        #ok = false;
                    }
                    #iv += 1;
                }
                #ok
            })
        }
        Ty::Vec(elem) => {
            let iv = syn::Ident::new(&format!("__cl_i{depth}"), proc_macro2::Span::call_site());
            let ok = syn::Ident::new(&format!("__cl_ok{depth}"), proc_macro2::Span::call_site());
            let inner_access: syn::Expr = syn::parse_quote!(#access[#iv]);
            let inner = slot_has_room_expr(elem, &inner_access, n, depth + 1);
            syn::parse_quote!({
                let mut #ok = true;
                let mut #iv = 0usize;
                while #iv < #access.len() {
                    if !#inner {
                        #ok = false;
                    }
                    #iv += 1;
                }
                #ok
            })
        }
        _ => slot_all_free_expr(ty, access, depth),
    }
}

/// Capacity check mirroring `SlotCheck::__cl_capacity_at_least`.
fn slot_capacity_expr(ty: &Ty, access: &syn::Expr, n: usize, depth: usize) -> syn::Expr {
    match ty {
        Ty::PendingBatch(_, cap) => match cap {
            ArrayLen::Const(c) => {
                let v = *c >= n;
                syn::parse_quote!(#v)
            }
            ArrayLen::Param(_) => syn::parse_quote!(true),
        },
        Ty::Array(elem, len) => {
            let count = match len {
                ArrayLen::Const(c) => *c,
                ArrayLen::Param(_) => return syn::parse_quote!(true),
            };
            let iv = syn::Ident::new(&format!("__cl_i{depth}"), proc_macro2::Span::call_site());
            let ok = syn::Ident::new(&format!("__cl_ok{depth}"), proc_macro2::Span::call_site());
            let inner_access: syn::Expr = syn::parse_quote!(#access[#iv]);
            let inner = slot_capacity_expr(elem, &inner_access, n, depth + 1);
            syn::parse_quote!({
                let mut #ok = true;
                let mut #iv = 0usize;
                while #iv < #count {
                    if !#inner {
                        #ok = false;
                    }
                    #iv += 1;
                }
                #ok
            })
        }
        Ty::Vec(elem) => {
            let iv = syn::Ident::new(&format!("__cl_i{depth}"), proc_macro2::Span::call_site());
            let ok = syn::Ident::new(&format!("__cl_ok{depth}"), proc_macro2::Span::call_site());
            let inner_access: syn::Expr = syn::parse_quote!(#access[#iv]);
            let inner = slot_capacity_expr(elem, &inner_access, n, depth + 1);
            syn::parse_quote!({
                let mut #ok = true;
                let mut #iv = 0usize;
                while #iv < #access.len() {
                    if !#inner {
                        #ok = false;
                    }
                    #iv += 1;
                }
                #ok
            })
        }
        _ => syn::parse_quote!(true),
    }
}

/// Synthesize the derived-`rdy` action for a callee (or
/// latency accept, whose rdy is the queue-space check the
/// typed `LatencyMethodRef` carries — synthesized in the
/// Sim batch, not here).
pub fn rdy_action(
    model: &Model,
    comp: &ComponentDef,
    action: &ActionDef,
) -> Result<ActionDef, String> {
    if let Some(e) = &action.summary_error {
        return Err(format!("summary derivation failed: {e}"));
    }
    let family_param: Option<String> = if action.family {
        Some(
            action
                .args
                .first()
                .map(|(n, _)| n.clone())
                .ok_or_else(|| "family callee without index argument".to_string())?,
        )
    } else {
        None
    };
    let access = |field: &str, elem: ratchet_derive::SummaryElem| -> Result<(syn::Expr, Ty), String> {
        let fdef = comp
            .fields
            .iter()
            .find(|f| f.name == field)
            .ok_or_else(|| format!("rdy check names unknown field `{field}`"))?;
        let fident = syn::Ident::new(field, proc_macro2::Span::call_site());
        let (expr, ty) = match elem {
            ratchet_derive::SummaryElem::Whole => {
                (syn::parse_quote!(self.#fident), fdef.ty.clone())
            }
            ratchet_derive::SummaryElem::Index(i) => {
                let elem_ty = match &fdef.ty {
                    Ty::Array(e, _) | Ty::Vec(e) => (**e).clone(),
                    _ => fdef.ty.clone(),
                };
                (syn::parse_quote!(self.#fident[#i]), elem_ty)
            }
            ratchet_derive::SummaryElem::Family => {
                let idx = family_param
                    .as_ref()
                    .ok_or_else(|| "family elem in non-family callee".to_string())?;
                let iident = syn::Ident::new(idx, proc_macro2::Span::call_site());
                let elem_ty = match &fdef.ty {
                    Ty::Array(e, _) | Ty::Vec(e) => (**e).clone(),
                    _ => fdef.ty.clone(),
                };
                (syn::parse_quote!(self.#fident[#iident]), elem_ty)
            }
        };
        Ok((expr, ty))
    };
    let summary = &action.summary;
    let mut checks: Vec<syn::Expr> = Vec::new();
    let mut seen: Vec<(String, ratchet_derive::SummaryElem)> = Vec::new();
    for r in &summary.set_writes {
        if summary
            .batch_checks
            .iter()
            .any(|b| b.field == r.field && b.elem == r.elem)
        {
            continue;
        }
        if summary
            .consume_before_set
            .iter()
            .any(|c| c.field == r.field && c.elem == r.elem)
        {
            continue;
        }
        if seen.contains(&(r.field.clone(), r.elem)) {
            continue;
        }
        seen.push((r.field.clone(), r.elem));
        let (expr, ty) = access(&r.field, r.elem)?;
        checks.push(slot_all_free_expr(&ty, &expr, 0));
    }
    for b in &summary.batch_checks {
        let (expr, ty) = access(&b.field, b.elem)?;
        if b.initial > 0 {
            checks.push(slot_has_room_expr(&ty, &expr, b.initial, 0));
        }
        if b.segment_max > 0 {
            checks.push(slot_capacity_expr(&ty, &expr, b.segment_max, 0));
        }
    }
    for hc in &summary.helper_calls {
        let resolved = resolve_helper_ops(model, &comp.module_path, &hc.descriptor, 0)?;
        let freed = resolved.ops.contains("ConsumeBeforeSet");
        let (expr, ty) = access(&hc.field, hc.elem)?;
        if resolved.push_count > 0 {
            if freed {
                checks.push(slot_capacity_expr(&ty, &expr, resolved.push_count, 0));
            } else {
                checks.push(slot_has_room_expr(&ty, &expr, resolved.push_count, 0));
            }
        } else if resolved.ops.contains("Set") && !freed {
            checks.push(slot_all_free_expr(&ty, &expr, 0));
        }
    }
    let guard_expr: syn::Expr = match &action.guard {
        Some(g) => g.clone(),
        None => syn::parse_quote!(true),
    };
    let body: syn::Block = if checks.is_empty() {
        syn::parse_quote!({ #guard_expr })
    } else {
        syn::parse_quote!({ (#guard_expr) && #(#checks)&&* })
    };
    let rdy_name = format!("__cl_rdy_{}", action.name);
    let (args, sig): (Vec<(String, Ty)>, syn::Signature) = match &family_param {
        Some(idx) => {
            let iident = syn::Ident::new(idx, proc_macro2::Span::call_site());
            let nident = syn::Ident::new(&rdy_name, proc_macro2::Span::call_site());
            (
                vec![(idx.clone(), Ty::Int(IntTy::usize()))],
                syn::parse_quote!(fn #nident(&self, #iident: usize) -> bool),
            )
        }
        None => {
            let nident = syn::Ident::new(&rdy_name, proc_macro2::Span::call_site());
            (Vec::new(), syn::parse_quote!(fn #nident(&self) -> bool))
        }
    };
    Ok(ActionDef {
        name: rdy_name,
        kind: ActionKind::Callee,
        self_kind: SelfKind::Ref,
        args,
        ret: Ty::Bool,
        body,
        body_info: None,
        vis: syn::Visibility::Inherited,
        sig,
        line: action.line,
        col: action.col,
        guard: None,
        summary: Default::default(),
        guard_summary: Default::default(),
        callee_vis: None,
        family: action.family,
        latency: None,
        summary_error: None,
    })
}

fn compile_one_action(
    isa: &cranelift_codegen::isa::OwnedTargetIsa,
    model: &Model,
    layouts: &LayoutPlan,
    comp: &ComponentDef,
    action: &ActionDef,
    fctx: &mut FunctionBuilderContext,
) -> Result<(Vec<u8>, CodegenOutput), String> {
    let obj_builder = ObjectBuilder::new(isa.clone(), "model", default_libcall_names())
        .map_err(|e| format!("object builder: {e}"))?;
    let mut module = ObjectModule::new(obj_builder);
    let mut shared = Shared {
        model,
        layouts,
        externs: FastMap::default(),
        faults: Vec::new(),
        fault_identity: format!("action:{}::{}", comp.name, action.name),
        fault_salt: current_fault_salt(),
        assert_ordinal: 0,
        oob_codes: FastMap::default(),
        oob_ordinal: 0,
        bits_widths: BTreeSet::new(),
        bits_slices: BTreeSet::new(),
        bits_exts: BTreeSet::new(),
        bits_concat: BTreeSet::new(),
        struct_binops: BTreeSet::new(),
        enum_makes: BTreeMap::new(),
        enum_fields: BTreeMap::new(),
        helper_instances: Vec::new(),
        std_shims: BTreeMap::new(),
        option_helpers: BTreeMap::new(),
        result_helpers: BTreeMap::new(),
        format_shims: BTreeMap::new(),
        sim_add_named: BTreeSet::new(),
        bind_shims: BTreeMap::new(),
        cl_new_comps: BTreeSet::new(),
        plain_call_shims: BTreeMap::new(),
        pure_ops: BTreeSet::new(),
        const_used: BTreeSet::new(),
        closure_counter: 0,
        str_lit_counter: 0,
        extern_sigs: FastMap::default(),
        local_decls: Vec::new(),
        data_decls: Vec::new(),
    };
    let action_owned = materialized_action(action)?;
    compile_action(&mut module, &mut shared, comp, &action_owned, fctx)
        .map_err(|e| format!("{}:{}: {}.{}: {e}", action.line, action.col, comp.name, action.name))?;
    let bytes = if crate::wasm::capture_active() {
        Vec::new()
    } else {
        let product = module.finish();
        product.emit().map_err(|e| format!("emit object: {e}"))?
    };
    let out = CodegenOutput {
        faults: shared.faults,
        bits_widths: shared.bits_widths,
        bits_slices: shared.bits_slices,
        bits_exts: shared.bits_exts,
        bits_concat: shared.bits_concat,
        struct_binops: shared.struct_binops,
        enum_makes: shared.enum_makes,
        enum_fields: shared.enum_fields,
        helper_instances: shared.helper_instances,
        compiled_helpers: BTreeMap::new(),
        std_shims: shared.std_shims,
        option_helpers: shared.option_helpers,
        result_helpers: shared.result_helpers,
        format_shims: shared.format_shims,
        sim_add_named: shared.sim_add_named,
        bind_shims: shared.bind_shims,
        fallback_plain_methods: BTreeSet::new(),
        fallback_actions: BTreeSet::new(),
        cl_new_comps: shared.cl_new_comps,
        plain_call_shims: shared.plain_call_shims,
        pure_ops: shared.pure_ops,
        rdy_compiled: BTreeSet::new(),
        rdy_fallbacks: BTreeMap::new(),
        tramp_compiled: BTreeSet::new(),
        tramp_fallbacks: BTreeMap::new(),
        exec_compiled: BTreeSet::new(),
        exec_fallbacks: BTreeMap::new(),
        const_used: shared.const_used,
        const_compiled: BTreeSet::new(),
        const_fallbacks: BTreeMap::new(),
        cl_new_compiled: BTreeSet::new(),
        cl_new_fallbacks: BTreeMap::new(),
        plaincall_compiled: BTreeSet::new(),
        plaincall_fallbacks: BTreeMap::new(),
    };
    Ok((bytes, out))
}

pub fn helper_wrapper_name(h: &HelperDef) -> String {
    let module_prefix = match &h.module {
        Some(m) => format!("{}_", m.trim_start_matches("crate::").replace("::", "_")),
        None => String::new(),
    };
    format!("__cl_helper_{module_prefix}{}_{}", h.name, h.args.len())
}

pub fn pure_fn_name(wrapper_name: &str) -> String {
    wrapper_name.replacen("__cl_helper_", "__cl_pure_", 1)
}

fn helper_cache_key(
    ctx: u64,
    h: &HelperDef,
    concrete_args: &[(String, Ty)],
    concrete_ret: &Ty,
    type_args: &[(String, Ty)],
    const_args: &[(String, Ty, i128)],
) -> String {
    use std::fmt::Write as _;
    let mut s = format!("{}|{}|{}|{:?}|{}|{}|", cache_version_tag(), ctx, h.name, h.module, h.line, h.col);
    for (n, t) in concrete_args {
        let _ = write!(s, "{}:{},", n, t.key());
    }
    let _ = write!(s, "|{}|", concrete_ret.key());
    for (n, t) in type_args {
        let _ = write!(s, "{}:{},", n, t.key());
    }
    for (n, t, v) in const_args {
        let _ = write!(s, "{}:{}={},", n, t.key(), v);
    }
    if let Some(body) = &h.body {
        let _ = write!(s, "|{:016x}", body_hash(&h.body_info, body));
    }
    format!("{:016x}", crate::hash::fast_hash_str(&s))
}

fn find_helper_def<'a>(model: &'a Model, inst: &HelperInstance) -> Option<&'a HelperDef> {
    if let Some(v) = model.helper_overloads.get(&inst.name) {
        if let Some(h) = v
            .iter()
            .find(|h| h.module == inst.module && h.args.len() == inst.args.len())
        {
            return Some(h);
        }
        if let Some(h) = v.iter().find(|h| h.args.len() == inst.args.len()) {
            return Some(h);
        }
    }
    model.helper_fns.get(&inst.name)
}

/// Name map for a helper's module: parent module names
/// (definitions the pure submodule uses via `super::`)
/// overlaid with the pure submodule's own imports, which
/// win on conflict (duplicate consts imported
/// differently). Memoized per module path: rebuilding it
/// cloned both maps for every helper job. Keyed by the
/// model header/foreign hashes like approx_memo (module
/// maps derive from header imports); a key change resets
/// the single-entry memo.
fn merged_name_map(
    model: &Model,
    module_path: &[String],
) -> std::rc::Rc<FastMap<String, String>> {
    thread_local! {
        static MEMO: std::cell::RefCell<
            Option<((u64, u64), FastMap<Vec<String>, std::rc::Rc<FastMap<String, String>>>)>,
        > = const { std::cell::RefCell::new(None) };
    }
    let model_key = (model.header_hash, model.foreign_hash);
    let hit = MEMO.with(|m| {
        let mut m = m.borrow_mut();
        match m.as_mut() {
            Some((k, map)) if *k == model_key => map.get(module_path).cloned(),
            _ => {
                *m = Some((model_key, FastMap::default()));
                None
            }
        }
    });
    if let Some(v) = hit {
        return v;
    }
    let mut merged: FastMap<String, String> = FastMap::default();
    if module_path.last().map(|x| x.as_str()) == Some("pure") {
        let parent = &module_path[..module_path.len() - 1];
        if let Some(m) = model.module_maps.get(parent) {
            for (k, v) in m.iter() {
                merged.insert(k.clone(), v.clone());
            }
        }
    }
    if let Some(m) = model.module_maps.get(module_path) {
        for (k, v) in m.iter() {
            merged.insert(k.clone(), v.clone());
        }
    }
    let merged = std::rc::Rc::new(merged);
    MEMO.with(|m| {
        if let Some((k, map)) = m.borrow_mut().as_mut() {
            if *k == model_key {
                map.insert(module_path.to_vec(), merged.clone());
            }
        }
    });
    merged
}

fn compile_helper_fn(
    module: &mut ObjectModule,
    shared: &mut Shared,
    helper: &HelperDef,
    fname: &str,
    concrete_args: &[(String, Ty)],
    concrete_ret: &Ty,
    type_subst: FastMap<String, Ty>,
    const_values: FastMap<String, i128>,
    const_types: FastMap<String, Ty>,
    fctx: &mut FunctionBuilderContext,
) -> Result<(), String> {
    let mut params: Vec<Type> = Vec::new();
    for _ in concrete_args {
        params.push(types::I64);
    }
    params.push(types::I64);
    params.push(types::I64);
    let sig = sysv_sig(&params, &[types::I32]);
    let fid = module
        .declare_function(fname, Linkage::Export, &sig)
        .map_err(|e| format!("declare {fname}: {e}"))?;
    shared.local_decls.push((fid.as_u32(), fname.to_string()));
    let mut ctx = module.make_context();
    ctx.func.signature = sig.clone();
    ctx.func.name = cranelift_codegen::ir::UserFuncName::user(0, fid.as_u32());
    let mut builder = FunctionBuilder::new(&mut ctx.func, fctx);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    let entry_params = builder.block_params(entry).to_vec();
    let mut arg_ptrs = Vec::new();
    for i in 0..concrete_args.len() {
        arg_ptrs.push(entry_params[i]);
    }
    let out_ptr = entry_params[concrete_args.len()];
    let desc = entry_params[concrete_args.len() + 1];
    let stack_slot = builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        stack_size() as u32,
        4,
    ));
    let max_locals = stack_size() / LOCAL_STRIDE;
    let mut local_addrs = Vec::with_capacity(max_locals);
    for i in 0..max_locals {
        local_addrs.push(
            builder
                .ins()
                .stack_addr(types::I64, stack_slot, (i * LOCAL_STRIDE) as i32),
        );
    }
    let zero_self = builder.ins().iconst(types::I64, 0);
    let mut helper_module: Vec<String> = helper
        .module
        .as_deref()
        .unwrap_or("")
        .trim_start_matches("crate::")
        .split("::")
        .filter(|x| !x.is_empty())
        .map(|x| x.to_string())
        .collect();
    let helper_const_module = helper_module.clone();
    // Pure helpers resolve names in their own submodule when
    // the model has a map for it (its imports can differ from
    // the parent's, e.g. duplicate consts); otherwise fall
    // back to the parent module.
    if helper_module.last().map(|x| x.as_str()) == Some("pure")
        && !shared.model.module_maps.contains_key(&helper_module)
    {
        helper_module.pop();
    }
    if helper_module.len() == 1 && helper_module[0] == "pure" {
        helper_module.clear();
    }
    let impl_type = helper
        .module
        .as_deref()
        .and_then(|m| m.strip_prefix("impl::"))
        .map(|s| s.to_string());
    let mut state = State {
        comp_name: String::new(),
        module_path: helper_module.clone(),
        action_name: helper.name.clone(),
        self_ptr: zero_self,
        out_ptr,
        desc,
        ret_ty: concrete_ret.clone(),
        local_addrs,
        next_local_idx: 0,
        peak_local_idx: 0,
        dest_hint: None,
        scopes: vec![FastMap::default()],
        blocks: vec![entry],
        terminated: false,
        const_values,
        const_types,
        pattern_consts: FastSet::default(),
        const_scope: ConstScope::default(),
        name_map: merged_name_map(shared.model, &helper_module),
        const_module_path: helper_const_module,
        type_subst,
        local_aliases: FastMap::default(),
        impl_type,
        drain_iters: vec![FastMap::default()],
        inner_fns: vec![FastMap::default()],
        loops: Vec::new(),
        temp_guards: Vec::new(),
        scope_guards: vec![Vec::new()],
    };
    crate::types::set_name_map(state.name_map.clone());
    let body = helper.body.as_ref().ok_or("helper has no body")?;
    let t_lower = std::time::Instant::now();
    bind_params_copy(&mut builder, module, shared, &mut state, &concrete_args, &arg_ptrs, body)?;
    if !concrete_ret.is_unit() {
        state.dest_hint = Some((concrete_ret.clone(), out_ptr));
    }
    let body_val = lower_block(&mut builder, module, shared, &mut state, body, Some(concrete_ret))?;
    state.dest_hint = None;
    if std::env::var_os("RATCHET_FRONTEND_SLOT_PEAK").is_some() {
        eprintln!("slot-peak {} {}", helper.name, state.peak_local_idx);
    }
    if !state.terminated {
        if !concrete_ret.is_unit() {
            store_value_state(&mut builder, module, shared, &mut state, &body_val, out_ptr)?;
        }
        let zero = builder.ins().iconst(types::I32, 0);
        builder.ins().return_(&[zero]);
        state.terminated = true;
    }
    for b in &state.blocks {
        builder.seal_block(*b);
    }
    builder.finalize(module.target_config());
    let t_define = std::time::Instant::now();
    if !capture_fn(fname, &ctx.func, shared) {
        if let Err(e) = module.define_function(fid, &mut ctx) {
            return Err(format!("define {fname}: {e:?}\n--- IR ---\n{}", ctx.func));
        }
    }
    if std::env::var_os("RATCHET_FRONTEND_JOB_TIMING").is_some()
        && t_lower.elapsed().as_secs_f64() > 0.05
    {
        eprintln!(
            "phase {} lower {:.3} define {:.3}",
            fname,
            t_define.duration_since(t_lower).as_secs_f64(),
            t_define.elapsed().as_secs_f64()
        );
    }
    Ok(())
}

fn compile_one_helper(
    isa: &cranelift_codegen::isa::OwnedTargetIsa,
    model: &Model,
    layouts: &LayoutPlan,
    helper: &HelperDef,
    fname: &str,
    concrete_args: &[(String, Ty)],
    concrete_ret: &Ty,
    type_subst: FastMap<String, Ty>,
    const_values: FastMap<String, i128>,
    const_types: FastMap<String, Ty>,
) -> Result<(Vec<u8>, CodegenOutput), String> {
    // Materialize lazy body on cache miss. A body holding
    // only synthesized `let <pat> = __argN;` param-pattern
    // lets is also lazy: model collection prepends those to
    // an empty placeholder block, which used to defeat the
    // empty check and compile a body with no tail (worker
    // models parse cached; main model has real bodies, so
    // the miscompile depended on job scheduling).
    let helper_owned;
    let is_param_let = |stmt: &syn::Stmt| -> bool {
        match stmt {
            syn::Stmt::Local(local) => match &local.init {
                Some(init) => match &*init.expr {
                    syn::Expr::Path(p) => {
                        p.path.segments.len() == 1
                            && p.path.segments[0]
                                .ident
                                .to_string()
                                .starts_with("__arg")
                    }
                    _ => false,
                },
                None => false,
            },
            _ => false,
        }
    };
    let helper = match (&helper.body_info, &helper.body) {
        (Some(info), Some(body))
            if body.stmts.iter().all(|s| is_param_let(s)) =>
        {
            let mut h = helper.clone();
            let mut block = info.materialize()?;
            let mut stmts = body.stmts.clone();
            stmts.extend(block.stmts);
            block.stmts = stmts;
            h.body = Some(block);
            helper_owned = h;
            &helper_owned
        }
        _ => helper,
    };
    let mut fctx = FunctionBuilderContext::new();
    let obj_builder = ObjectBuilder::new(isa.clone(), "model", default_libcall_names())
        .map_err(|e| format!("object builder: {e}"))?;
    let mut module = ObjectModule::new(obj_builder);
    let mut shared = Shared {
        model,
        layouts,
        externs: FastMap::default(),
        faults: Vec::new(),
        fault_identity: format!("helper:{fname}"),
        fault_salt: current_fault_salt(),
        assert_ordinal: 0,
        oob_codes: FastMap::default(),
        oob_ordinal: 0,
        bits_widths: BTreeSet::new(),
        bits_slices: BTreeSet::new(),
        bits_exts: BTreeSet::new(),
        bits_concat: BTreeSet::new(),
        struct_binops: BTreeSet::new(),
        enum_makes: BTreeMap::new(),
        enum_fields: BTreeMap::new(),
        helper_instances: Vec::new(),
        std_shims: BTreeMap::new(),
        option_helpers: BTreeMap::new(),
        result_helpers: BTreeMap::new(),
        format_shims: BTreeMap::new(),
        sim_add_named: BTreeSet::new(),
        bind_shims: BTreeMap::new(),
        cl_new_comps: BTreeSet::new(),
        plain_call_shims: BTreeMap::new(),
        pure_ops: BTreeSet::new(),
        const_used: BTreeSet::new(),
        closure_counter: 0,
        str_lit_counter: 0,
        extern_sigs: FastMap::default(),
        local_decls: Vec::new(),
        data_decls: Vec::new(),
    };
    compile_helper_fn(
        &mut module,
        &mut shared,
        helper,
        fname,
        concrete_args,
        concrete_ret,
        type_subst,
        const_values,
        const_types,
        &mut fctx,
    )
    .map_err(|e| format!("{}:{}: helper {}: {e}", helper.line, helper.col, helper.name))?;
    let bytes = if crate::wasm::capture_active() {
        Vec::new()
    } else {
        let product = module.finish();
        product.emit().map_err(|e| format!("emit object: {e}"))?
    };
    let out = CodegenOutput {
        faults: shared.faults,
        bits_widths: shared.bits_widths,
        bits_slices: shared.bits_slices,
        bits_exts: shared.bits_exts,
        bits_concat: shared.bits_concat,
        struct_binops: shared.struct_binops,
        enum_makes: shared.enum_makes,
        enum_fields: shared.enum_fields,
        helper_instances: shared.helper_instances,
        compiled_helpers: BTreeMap::new(),
        std_shims: shared.std_shims,
        option_helpers: shared.option_helpers,
        result_helpers: shared.result_helpers,
        format_shims: shared.format_shims,
        sim_add_named: shared.sim_add_named,
        bind_shims: shared.bind_shims,
        fallback_plain_methods: BTreeSet::new(),
        fallback_actions: BTreeSet::new(),
        cl_new_comps: shared.cl_new_comps,
        plain_call_shims: shared.plain_call_shims,
        pure_ops: shared.pure_ops,
        rdy_compiled: BTreeSet::new(),
        rdy_fallbacks: BTreeMap::new(),
        tramp_compiled: BTreeSet::new(),
        tramp_fallbacks: BTreeMap::new(),
        exec_compiled: BTreeSet::new(),
        exec_fallbacks: BTreeMap::new(),
        const_used: shared.const_used,
        const_compiled: BTreeSet::new(),
        const_fallbacks: BTreeMap::new(),
        cl_new_compiled: BTreeSet::new(),
        cl_new_fallbacks: BTreeMap::new(),
        plaincall_compiled: BTreeSet::new(),
        plaincall_fallbacks: BTreeMap::new(),
    };
    Ok((bytes, out))
}


/// Frontend-emitted `__cl_const_<key>` definition
/// (batch 6): lowers the const initializer as a synthetic
/// plain-ABI function `(0, out, desc) -> i32` in the
/// const's defining module, so aggregate/enum/array
/// consts and scalar const-fn calls materialize without
/// the stub shim. Failure is an honest fallback: the
/// caller records it and the stub shim (same name/ABI)
/// still serves the const.
fn compile_one_const(
    isa: &cranelift_codegen::isa::OwnedTargetIsa,
    model: &Model,
    layouts: &LayoutPlan,
    key: &str,
) -> Result<(Vec<u8>, CodegenOutput), String> {
    let cd = model
        .consts
        .get(key)
        .ok_or_else(|| format!("worker model: unknown const {key}"))?;
    let item = model
        .const_items
        .iter()
        .find(|(k, _)| k == key)
        .map(|(_, c)| c)
        .ok_or_else(|| format!("worker model: no const item for {key}"))?;
    let module_path = model.const_modules.get(key).cloned().unwrap_or_default();
    let ret = rewrite_ty_struct_insts(&cd.ty, &model.structs);
    if matches!(ret, Ty::Unknown) || crate::model::ty_has_param(&ret) {
        return Err(format!("const {key}: type {} is not concrete", ret.key()));
    }
    let comp = ComponentDef {
        name: format!("__cl_const_{}", crate::layouts::sanitize(key)),
        module_path: module_path.clone(),
        rust_path: String::new(),
        fields: Vec::new(),
        actions: Vec::new(),
        synth: true,
        rust_name: String::new(),
        is_generic: false,
        generics: syn::Generics::default(),
        type_params: Vec::new(),
        const_params: Vec::new(),
        const_param_types: Vec::new(),
        const_args: Vec::new(),
        type_args: Vec::new(),
        method_kinds: Vec::new(),
        registration: None,
        registration_error: None,
    };
    let expr = (*item.expr).clone();
    let action = ActionDef {
        name: "const".to_string(),
        kind: ActionKind::Callee,
        self_kind: SelfKind::None,
        args: Vec::new(),
        ret: ret.clone(),
        body: syn::Block {
            brace_token: syn::token::Brace::default(),
            stmts: vec![syn::Stmt::Expr(expr, None)],
        },
        body_info: None,
        vis: syn::Visibility::Inherited,
        sig: syn::parse_quote!(fn __cl_const()),
        line: 0,
        col: 0,
        guard: None,
        summary: Default::default(),
        guard_summary: Default::default(),
        callee_vis: None,
        family: false,
        latency: None,
        summary_error: None,
    };
    let obj_builder = ObjectBuilder::new(isa.clone(), "model", default_libcall_names())
        .map_err(|e| format!("object builder: {e}"))?;
    let mut module = ObjectModule::new(obj_builder);
    let mut shared = Shared {
        model,
        layouts,
        externs: FastMap::default(),
        faults: Vec::new(),
        fault_identity: format!("const:{key}"),
        fault_salt: current_fault_salt(),
        assert_ordinal: 0,
        oob_codes: FastMap::default(),
        oob_ordinal: 0,
        bits_widths: BTreeSet::new(),
        bits_slices: BTreeSet::new(),
        bits_exts: BTreeSet::new(),
        bits_concat: BTreeSet::new(),
        struct_binops: BTreeSet::new(),
        enum_makes: BTreeMap::new(),
        enum_fields: BTreeMap::new(),
        helper_instances: Vec::new(),
        std_shims: BTreeMap::new(),
        option_helpers: BTreeMap::new(),
        result_helpers: BTreeMap::new(),
        format_shims: BTreeMap::new(),
        sim_add_named: BTreeSet::new(),
        bind_shims: BTreeMap::new(),
        cl_new_comps: BTreeSet::new(),
        plain_call_shims: BTreeMap::new(),
        pure_ops: BTreeSet::new(),
        const_used: BTreeSet::new(),
        closure_counter: 0,
        str_lit_counter: 0,
        extern_sigs: FastMap::default(),
        local_decls: Vec::new(),
        data_decls: Vec::new(),
    };
    let fname = format!("__cl_const_{}", crate::layouts::sanitize(key));
    let mut fctx = FunctionBuilderContext::new();
    compile_action_named(&mut module, &mut shared, &comp, &action, &mut fctx, &fname, true)
        .map_err(|e| format!("const {key}: {e}"))?;
    let bytes = if crate::wasm::capture_active() {
        Vec::new()
    } else {
        let product = module.finish();
        product.emit().map_err(|e| format!("emit object: {e}"))?
    };
    let out = CodegenOutput {
        faults: shared.faults,
        bits_widths: shared.bits_widths,
        bits_slices: shared.bits_slices,
        bits_exts: shared.bits_exts,
        bits_concat: shared.bits_concat,
        struct_binops: shared.struct_binops,
        enum_makes: shared.enum_makes,
        enum_fields: shared.enum_fields,
        helper_instances: shared.helper_instances,
        compiled_helpers: BTreeMap::new(),
        std_shims: shared.std_shims,
        option_helpers: shared.option_helpers,
        result_helpers: shared.result_helpers,
        format_shims: shared.format_shims,
        sim_add_named: shared.sim_add_named,
        bind_shims: shared.bind_shims,
        fallback_plain_methods: BTreeSet::new(),
        fallback_actions: BTreeSet::new(),
        cl_new_comps: shared.cl_new_comps,
        plain_call_shims: shared.plain_call_shims,
        pure_ops: shared.pure_ops,
        rdy_compiled: BTreeSet::new(),
        rdy_fallbacks: BTreeMap::new(),
        tramp_compiled: BTreeSet::new(),
        tramp_fallbacks: BTreeMap::new(),
        exec_compiled: BTreeSet::new(),
        exec_fallbacks: BTreeMap::new(),
        const_used: shared.const_used,
        const_compiled: BTreeSet::new(),
        const_fallbacks: BTreeMap::new(),
        cl_new_compiled: BTreeSet::new(),
        cl_new_fallbacks: BTreeMap::new(),
        plaincall_compiled: BTreeSet::new(),
        plaincall_fallbacks: BTreeMap::new(),
    };
    Ok((bytes, out))
}


/// Frontend-emitted `__cl_cl_new_<Comp>` definition
/// (batch 6): synthesize the derive `cl_new` body as a
/// struct literal from registration metadata (field
/// class/shape/default/uninit/caller kind, batch 5b) and
/// lower it as a synthetic plain-ABI function
/// `(out, plain..., desc) -> i32` in the component's
/// module. Init expressions mirror derive's `init_expr`
/// exactly: plain params pass through, state/ghost take
/// their default (or `Poison::uninit`), pending/next/
/// caller construct empty/unbound, vec-shaped fields
/// construct `Vec::new()`, array-shaped fields construct
/// elementwise. Probe fields are an honest fallback
/// (typed probe cells are runtime-owned until the probe
/// batch); so is any synthesis/lowering failure — the
/// stub shim (same name/ABI) still serves those.
fn compile_one_cl_new(
    isa: &cranelift_codegen::isa::OwnedTargetIsa,
    model: &Model,
    layouts: &LayoutPlan,
    comp_name: &str,
) -> Result<(Vec<u8>, CodegenOutput), String> {
    let comp = model
        .components
        .get(comp_name)
        .ok_or_else(|| format!("worker model: unknown component {comp_name}"))?
        .clone();
    if comp.is_generic {
        return Err(format!("cl_new {comp_name}: generic component"));
    }
    let reg = comp
        .registration
        .clone()
        .ok_or_else(|| {
            format!(
                "cl_new {comp_name}: no registration metadata ({})",
                comp.registration_error.as_deref().unwrap_or("none")
            )
        })?;
    let ctor_expr = |text: &str| -> syn::Expr {
        syn::parse_str::<syn::Expr>(text).expect("ctor expr parses")
    };
    let shaped = |fd: &FieldDef, shape: &str, ctor: syn::Expr| -> Result<syn::Expr, String> {
        match shape {
            "single" => Ok(ctor),
            "vec" => Ok(ctor_expr("Vec::new()")),
            "array" => {
                let n = match &fd.ty {
                    Ty::Array(_, ArrayLen::Const(n)) => *n,
                    _ => {
                        return Err(format!(
                            "cl_new {comp_name}: array field {} has no const length",
                            fd.name
                        ))
                    }
                };
                let elems: syn::punctuated::Punctuated<syn::Expr, syn::token::Comma> =
                    (0..n).map(|_| ctor.clone()).collect();
                Ok(syn::Expr::Array(syn::ExprArray {
                    attrs: Vec::new(),
                    bracket_token: syn::token::Bracket::default(),
                    elems,
                }))
            }
            other => Err(format!("cl_new {comp_name}: unknown shape {other}")),
        }
    };
    // Field assignments through `self` (= out): each
    // statement reclaims its init temps, and no
    // whole-component local is allocated (a large
    // component would overflow the frame slot budget).
    let mut stmts: Vec<syn::Stmt> = Vec::new();
    for fd in &comp.fields {
        let fr = reg
            .fields
            .iter()
            .find(|f| f.name == fd.name)
            .ok_or_else(|| format!("cl_new {comp_name}: field {} not registered", fd.name))?;
        let init: syn::Expr = match fd.class {
            FieldClass::Plain => ctor_expr(&fd.name),
            FieldClass::State | FieldClass::Ghost => {
                if fr.uninit {
                    shaped(fd, &fr.shape, ctor_expr("Poison::uninit()"))?
                } else {
                    fr.default.clone().ok_or_else(|| {
                        format!("cl_new {comp_name}: field {} has no default", fd.name)
                    })?
                }
            }
            FieldClass::Pending => {
                let ctor = if fr.batch || matches!(fd.ty, Ty::PendingBatch(_, _)) {
                    ctor_expr("PendingBatch::new()")
                } else {
                    ctor_expr("Pending::new()")
                };
                shaped(fd, &fr.shape, ctor)?
            }
            FieldClass::Next => shaped(fd, &fr.shape, ctor_expr("Next::new()"))?,
            FieldClass::Caller => {
                let ctor = match fr.caller_kind.as_deref() {
                    Some("latency") => ctor_expr("LatencyCaller::unbound()"),
                    Some("contract") => ctor_expr("ContractCaller::unbound()"),
                    _ => ctor_expr("Caller::unbound()"),
                };
                shaped(fd, &fr.shape, ctor)?
            }
            FieldClass::Probe => {
                return Err(format!(
                    "cl_new {comp_name}: probe field {} is runtime-owned",
                    fd.name
                ))
            }
        };
        let assign = syn::Expr::Assign(syn::ExprAssign {
            attrs: Vec::new(),
            left: Box::new(ctor_expr(&format!("self.{}", fd.name))),
            eq_token: syn::token::Eq::default(),
            right: Box::new(init),
        });
        stmts.push(syn::Stmt::Expr(assign, Some(syn::token::Semi::default())));
    }
    let plain: Vec<(String, Ty)> = comp
        .fields
        .iter()
        .filter(|f| f.class == FieldClass::Plain)
        .map(|f| (f.name.clone(), f.ty.clone()))
        .collect();
    let action = ActionDef {
        name: "cl_new".to_string(),
        kind: ActionKind::Callee,
        self_kind: SelfKind::None,
        args: plain,
        ret: Ty::Unit,
        body: syn::Block {
            brace_token: syn::token::Brace::default(),
            stmts,
        },
        body_info: None,
        vis: syn::Visibility::Inherited,
        sig: syn::parse_quote!(fn __cl_cl_new()),
        line: 0,
        col: 0,
        guard: None,
        summary: Default::default(),
        guard_summary: Default::default(),
        callee_vis: None,
        family: false,
        latency: None,
        summary_error: None,
    };
    let obj_builder = ObjectBuilder::new(isa.clone(), "model", default_libcall_names())
        .map_err(|e| format!("object builder: {e}"))?;
    let mut module = ObjectModule::new(obj_builder);
    let mut shared = Shared {
        model,
        layouts,
        externs: FastMap::default(),
        faults: Vec::new(),
        fault_identity: format!("cl_new:{comp_name}"),
        fault_salt: current_fault_salt(),
        assert_ordinal: 0,
        oob_codes: FastMap::default(),
        oob_ordinal: 0,
        bits_widths: BTreeSet::new(),
        bits_slices: BTreeSet::new(),
        bits_exts: BTreeSet::new(),
        bits_concat: BTreeSet::new(),
        struct_binops: BTreeSet::new(),
        enum_makes: BTreeMap::new(),
        enum_fields: BTreeMap::new(),
        helper_instances: Vec::new(),
        std_shims: BTreeMap::new(),
        option_helpers: BTreeMap::new(),
        result_helpers: BTreeMap::new(),
        format_shims: BTreeMap::new(),
        sim_add_named: BTreeSet::new(),
        bind_shims: BTreeMap::new(),
        cl_new_comps: BTreeSet::new(),
        plain_call_shims: BTreeMap::new(),
        pure_ops: BTreeSet::new(),
        const_used: BTreeSet::new(),
        closure_counter: 0,
        str_lit_counter: 0,
        extern_sigs: FastMap::default(),
        local_decls: Vec::new(),
        data_decls: Vec::new(),
    };
    let fname = format!("__cl_cl_new_{comp_name}");
    let mut fctx = FunctionBuilderContext::new();
    compile_action_named(&mut module, &mut shared, &comp, &action, &mut fctx, &fname, true)
        .map_err(|e| format!("cl_new {comp_name}: {e}"))?;
    let bytes = if crate::wasm::capture_active() {
        Vec::new()
    } else {
        let product = module.finish();
        product.emit().map_err(|e| format!("emit object: {e}"))?
    };
    let out = CodegenOutput {
        faults: shared.faults,
        bits_widths: shared.bits_widths,
        bits_slices: shared.bits_slices,
        bits_exts: shared.bits_exts,
        bits_concat: shared.bits_concat,
        struct_binops: shared.struct_binops,
        enum_makes: shared.enum_makes,
        enum_fields: shared.enum_fields,
        helper_instances: shared.helper_instances,
        compiled_helpers: BTreeMap::new(),
        std_shims: shared.std_shims,
        option_helpers: shared.option_helpers,
        result_helpers: shared.result_helpers,
        format_shims: shared.format_shims,
        sim_add_named: shared.sim_add_named,
        bind_shims: shared.bind_shims,
        fallback_plain_methods: BTreeSet::new(),
        fallback_actions: BTreeSet::new(),
        cl_new_comps: shared.cl_new_comps,
        plain_call_shims: shared.plain_call_shims,
        pure_ops: shared.pure_ops,
        rdy_compiled: BTreeSet::new(),
        rdy_fallbacks: BTreeMap::new(),
        tramp_compiled: BTreeSet::new(),
        tramp_fallbacks: BTreeMap::new(),
        exec_compiled: BTreeSet::new(),
        exec_fallbacks: BTreeMap::new(),
        const_used: shared.const_used,
        const_compiled: BTreeSet::new(),
        const_fallbacks: BTreeMap::new(),
        cl_new_compiled: BTreeSet::new(),
        cl_new_fallbacks: BTreeMap::new(),
        plaincall_compiled: BTreeSet::new(),
        plaincall_fallbacks: BTreeMap::new(),
    };
    Ok((bytes, out))
}


/// Frontend-emitted `__cl_plaincall_<mangled>_<method>`
/// definition (batch 6): compile the generic plain-method
/// body at one exact instantiation (const/type arguments
/// bound in the synthetic component, signature already
/// substituted at the call site). Failure is an honest
/// fallback: the stub shim (same name, plain-call ABI
/// `(0, args..., out, desc) -> i32`) still serves it —
/// e.g. `O3Core::build` wiring bodies that use
/// format!/bind-ref surface the frontend does not lower.
fn compile_one_plaincall(
    isa: &cranelift_codegen::isa::OwnedTargetIsa,
    model: &Model,
    layouts: &LayoutPlan,
    fname: &str,
    shim: &PlainCallShim,
) -> Result<(Vec<u8>, CodegenOutput), String> {
    if shim.base.is_empty() {
        return Err(format!("plaincall {fname}: no instantiation identity"));
    }
    let sd = model
        .structs
        .get(&shim.base)
        .ok_or_else(|| format!("plaincall {fname}: unknown struct {}", shim.base))?
        .clone();
    let pm = model
        .generic_plain_methods
        .get(&(shim.base.clone(), shim.method.clone()))
        .ok_or_else(|| {
            format!("plaincall {fname}: no generic plain method {}::{}", shim.base, shim.method)
        })?
        .clone();
    if pm.args.len() != shim.args.len() {
        return Err(format!("plaincall {fname}: arity mismatch"));
    }
    let module_path = {
        let segs: Vec<String> = sd.rust_path.split("::").map(|x| x.to_string()).collect();
        if segs.len() >= 2 && segs[0] == "crate" {
            segs[1..segs.len() - 1].to_vec()
        } else if !segs.is_empty() {
            segs[..segs.len() - 1].to_vec()
        } else {
            Vec::new()
        }
    };
    let fields: Vec<FieldDef> = model
        .structs
        .get(&shim.mangled)
        .map(|msd| msd.fields.clone())
        .unwrap_or_else(|| sd.fields.clone());
    let comp = ComponentDef {
        name: shim.mangled.clone(),
        module_path,
        rust_path: sd.rust_path.clone(),
        fields: fields
            .iter()
            .map(|f| FieldDef {
                name: f.name.clone(),
                ty: f.ty.clone(),
                class: FieldClass::Plain,
                probe_expr: None,
                probe_target: None,
            })
            .collect(),
        actions: Vec::new(),
        synth: false,
        rust_name: sd.rust_name.clone(),
        is_generic: false,
        generics: sd.generics.clone(),
        type_params: Vec::new(),
        const_params: Vec::new(),
        const_param_types: Vec::new(),
        const_args: sd
            .const_params
            .iter()
            .cloned()
            .zip(shim.const_args.iter().copied())
            .map(|(n, v)| (n, Ty::Int(crate::types::IntTy::new(false, 64)), v))
            .collect(),
        type_args: sd
            .type_params
            .iter()
            .cloned()
            .zip(shim.type_args.iter().cloned())
            .collect(),
        method_kinds: Vec::new(),
        registration: None,
        registration_error: None,
    };
    let action = ActionDef {
        name: pm.name.clone(),
        kind: ActionKind::Callee,
        self_kind: pm.self_kind,
        args: pm
            .args
            .iter()
            .map(|(n, _)| n.clone())
            .zip(shim.args.iter().cloned())
            .collect(),
        ret: shim.ret.clone(),
        body: match &pm.body_info {
            Some(info) if pm.body.stmts.is_empty() => info.materialize()?,
            _ => pm.body.clone(),
        },
        body_info: pm.body_info.clone(),
        vis: pm.vis.clone(),
        sig: pm.sig.clone(),
        line: pm.line,
        col: pm.col,
        guard: None,
        summary: Default::default(),
        guard_summary: Default::default(),
        callee_vis: None,
        family: false,
        latency: None,
        summary_error: None,
    };
    let obj_builder = ObjectBuilder::new(isa.clone(), "model", default_libcall_names())
        .map_err(|e| format!("object builder: {e}"))?;
    let mut module = ObjectModule::new(obj_builder);
    let mut shared = Shared {
        model,
        layouts,
        externs: FastMap::default(),
        faults: Vec::new(),
        fault_identity: format!("plaincall:{fname}"),
        fault_salt: current_fault_salt(),
        assert_ordinal: 0,
        oob_codes: FastMap::default(),
        oob_ordinal: 0,
        bits_widths: BTreeSet::new(),
        bits_slices: BTreeSet::new(),
        bits_exts: BTreeSet::new(),
        bits_concat: BTreeSet::new(),
        struct_binops: BTreeSet::new(),
        enum_makes: BTreeMap::new(),
        enum_fields: BTreeMap::new(),
        helper_instances: Vec::new(),
        std_shims: BTreeMap::new(),
        option_helpers: BTreeMap::new(),
        result_helpers: BTreeMap::new(),
        format_shims: BTreeMap::new(),
        sim_add_named: BTreeSet::new(),
        bind_shims: BTreeMap::new(),
        cl_new_comps: BTreeSet::new(),
        plain_call_shims: BTreeMap::new(),
        pure_ops: BTreeSet::new(),
        const_used: BTreeSet::new(),
        closure_counter: 0,
        str_lit_counter: 0,
        extern_sigs: FastMap::default(),
        local_decls: Vec::new(),
        data_decls: Vec::new(),
    };
    let mut fctx = FunctionBuilderContext::new();
    compile_action_named(&mut module, &mut shared, &comp, &action, &mut fctx, fname, true)
        .map_err(|e| format!("plaincall {fname}: {e}"))?;
    let bytes = if crate::wasm::capture_active() {
        Vec::new()
    } else {
        let product = module.finish();
        product.emit().map_err(|e| format!("emit object: {e}"))?
    };
    let out = CodegenOutput {
        faults: shared.faults,
        bits_widths: shared.bits_widths,
        bits_slices: shared.bits_slices,
        bits_exts: shared.bits_exts,
        bits_concat: shared.bits_concat,
        struct_binops: shared.struct_binops,
        enum_makes: shared.enum_makes,
        enum_fields: shared.enum_fields,
        helper_instances: shared.helper_instances,
        compiled_helpers: BTreeMap::new(),
        std_shims: shared.std_shims,
        option_helpers: shared.option_helpers,
        result_helpers: shared.result_helpers,
        format_shims: shared.format_shims,
        sim_add_named: shared.sim_add_named,
        bind_shims: shared.bind_shims,
        fallback_plain_methods: BTreeSet::new(),
        fallback_actions: BTreeSet::new(),
        cl_new_comps: shared.cl_new_comps,
        plain_call_shims: shared.plain_call_shims,
        pure_ops: shared.pure_ops,
        rdy_compiled: BTreeSet::new(),
        rdy_fallbacks: BTreeMap::new(),
        tramp_compiled: BTreeSet::new(),
        tramp_fallbacks: BTreeMap::new(),
        exec_compiled: BTreeSet::new(),
        exec_fallbacks: BTreeMap::new(),
        const_used: shared.const_used,
        const_compiled: BTreeSet::new(),
        const_fallbacks: BTreeMap::new(),
        cl_new_compiled: BTreeSet::new(),
        cl_new_fallbacks: BTreeMap::new(),
        plaincall_compiled: BTreeSet::new(),
        plaincall_fallbacks: BTreeMap::new(),
    };
    Ok((bytes, out))
}

fn compile_one_plain_method(
    isa: &cranelift_codegen::isa::OwnedTargetIsa,
    model: &Model,
    layouts: &LayoutPlan,
    pm: &PlainMethodDef,
    fctx: &mut FunctionBuilderContext,
) -> Result<(Vec<u8>, CodegenOutput), String> {
    let comp = if let Some(c) = model.components.get(&pm.comp) {
        let mut c = c.clone();
        c.actions.clear();
        c
    } else {
        let sd = model
            .structs
            .get(&pm.comp)
            .ok_or_else(|| format!("plain method {}::{}: unknown struct", pm.comp, pm.name))?;
        ComponentDef {
            name: sd.name.clone(),
            // Module context for bare-name resolution (duplicate
            // consts are qualified by module): derive from the
            // struct's rust path, dropping `crate::` and the
            // type name.
            module_path: {
                let segs: Vec<String> = sd
                    .rust_path
                    .split("::")
                    .map(|x| x.to_string())
                    .collect();
                if segs.len() >= 2 && segs[0] == "crate" {
                    segs[1..segs.len() - 1].to_vec()
                } else if segs.len() >= 1 {
                    segs[..segs.len() - 1].to_vec()
                } else {
                    Vec::new()
                }
            },
            rust_path: sd.rust_path.clone(),
            fields: sd
                .fields
                .iter()
                .map(|f| FieldDef {
                    name: f.name.clone(),
                    ty: f.ty.clone(),
                    class: FieldClass::Plain,
                    probe_expr: None,
                    probe_target: None,
                })
                .collect(),
            actions: Vec::new(),
            synth: false,
            rust_name: sd.rust_name.clone(),
            is_generic: false,
            generics: sd.generics.clone(),
            type_params: Vec::new(),
            const_params: Vec::new(),
            const_param_types: Vec::new(),
            const_args: Vec::new(),
            type_args: Vec::new(),
            method_kinds: Vec::new(),
            registration: None,
            registration_error: None,
        }
    };
    let action = ActionDef {
        name: pm.name.clone(),
        kind: ActionKind::Callee,
        self_kind: pm.self_kind,
        args: pm.args.clone(),
        ret: pm.ret.clone(),
        body: match &pm.body_info {
            Some(info) if pm.body.stmts.is_empty() => info.materialize()?,
            _ => pm.body.clone(),
        },
        body_info: pm.body_info.clone(),
        vis: pm.vis.clone(),
        sig: pm.sig.clone(),
        line: pm.line,
        col: pm.col,
        guard: None,
        summary: Default::default(),
        guard_summary: Default::default(),
        callee_vis: None,
        family: false,
        latency: None,
        summary_error: None,
    };
    let obj_builder = ObjectBuilder::new(isa.clone(), "model", default_libcall_names())
        .map_err(|e| format!("object builder: {e}"))?;
    let mut module = ObjectModule::new(obj_builder);
    let mut shared = Shared {
        model,
        layouts,
        externs: FastMap::default(),
        faults: Vec::new(),
        fault_identity: format!("plain:{}::{}", pm.comp, pm.name),
        fault_salt: current_fault_salt(),
        assert_ordinal: 0,
        oob_codes: FastMap::default(),
        oob_ordinal: 0,
        bits_widths: BTreeSet::new(),
        bits_slices: BTreeSet::new(),
        bits_exts: BTreeSet::new(),
        bits_concat: BTreeSet::new(),
        struct_binops: BTreeSet::new(),
        enum_makes: BTreeMap::new(),
        enum_fields: BTreeMap::new(),
        helper_instances: Vec::new(),
        std_shims: BTreeMap::new(),
        option_helpers: BTreeMap::new(),
        result_helpers: BTreeMap::new(),
        format_shims: BTreeMap::new(),
        sim_add_named: BTreeSet::new(),
        bind_shims: BTreeMap::new(),
        cl_new_comps: BTreeSet::new(),
        plain_call_shims: BTreeMap::new(),
        pure_ops: BTreeSet::new(),
        const_used: BTreeSet::new(),
        closure_counter: 0,
        str_lit_counter: 0,
        extern_sigs: FastMap::default(),
        local_decls: Vec::new(),
        data_decls: Vec::new(),
    };
    let fname = format!("__cl_method_{}_{}", pm.comp, pm.name);
    let mut local_fctx = FunctionBuilderContext::new();
    let _ = fctx;
    compile_action_named(&mut module, &mut shared, &comp, &action, &mut local_fctx, &fname, true)
        .map_err(|e| format!("{}:{}: {}::{}: {e}", pm.line, pm.col, pm.comp, pm.name))?;
    let bytes = if crate::wasm::capture_active() {
        Vec::new()
    } else {
        let product = module.finish();
        product.emit().map_err(|e| format!("emit object: {e}"))?
    };
    let out = CodegenOutput {
        faults: shared.faults,
        bits_widths: shared.bits_widths,
        bits_slices: shared.bits_slices,
        bits_exts: shared.bits_exts,
        bits_concat: shared.bits_concat,
        struct_binops: shared.struct_binops,
        enum_makes: shared.enum_makes,
        enum_fields: shared.enum_fields,
        helper_instances: shared.helper_instances,
        compiled_helpers: BTreeMap::new(),
        std_shims: shared.std_shims,
        option_helpers: shared.option_helpers,
        result_helpers: shared.result_helpers,
        format_shims: shared.format_shims,
        sim_add_named: shared.sim_add_named,
        bind_shims: shared.bind_shims,
        fallback_plain_methods: BTreeSet::new(),
        fallback_actions: BTreeSet::new(),
        cl_new_comps: shared.cl_new_comps,
        plain_call_shims: shared.plain_call_shims,
        pure_ops: shared.pure_ops,
        rdy_compiled: BTreeSet::new(),
        rdy_fallbacks: BTreeMap::new(),
        tramp_compiled: BTreeSet::new(),
        tramp_fallbacks: BTreeMap::new(),
        exec_compiled: BTreeSet::new(),
        exec_fallbacks: BTreeMap::new(),
        const_used: shared.const_used,
        const_compiled: BTreeSet::new(),
        const_fallbacks: BTreeMap::new(),
        cl_new_compiled: BTreeSet::new(),
        cl_new_fallbacks: BTreeMap::new(),
        plaincall_compiled: BTreeSet::new(),
        plaincall_fallbacks: BTreeMap::new(),
    };
    Ok((bytes, out))
}

/// Where a worker thread can rebuild the model from.
/// syn ASTs are neither Send nor Sync (proc-macro2's
/// fallback TokenStream is Rc-based, and span-locations
/// keeps a thread-local source map), so parallel codegen
/// cannot share `&Model`. Each worker instead re-parses
/// the model from source on its own thread (header/body
/// fragment cache and instantiation cache are warm by
/// then, main parsed first), which also sets every
/// thread-local codegen depends on (type aliases,
/// allow-opaque, enum paths; name map is set per job)
/// exactly as on the main thread.
pub struct ModelSource {
    pub paths: Vec<std::path::PathBuf>,
    pub tree: bool,
    pub tb: bool,
}

fn make_isa() -> Result<cranelift_codegen::isa::OwnedTargetIsa, String> {
    let mut flag_builder = settings::builder();
    flag_builder
        .set("opt_level", "none")
        .map_err(|e| format!("cranelift settings: {e}"))?;
    flag_builder
        .enable("is_pic")
        .map_err(|e| format!("cranelift is_pic: {e}"))?;
    // On wasm the frontend itself runs in a browser/WASI
    // host with no native ISA to detect; cross-emit x86_64
    // objects (the object target is independent of the
    // host running the frontend).
    #[cfg(target_arch = "wasm32")]
    let isa_builder = cranelift_codegen::isa::lookup_by_name("x86_64")
        .map_err(|e| format!("x86_64 isa lookup: {e:?}"))?;
    #[cfg(not(target_arch = "wasm32"))]
    let isa_builder = cranelift_native::builder().map_err(|e| format!("native isa: {e}"))?;
    isa_builder
        .finish(settings::Flags::new(flag_builder))
        .map_err(|e| format!("isa finish: {e}"))
}

/// Parallel job count: RATCHET_FRONTEND_JOBS=N (0/1 =
/// serial), RATCHET_FRONTEND_NO_PARALLEL=1 = serial.
/// Default available_parallelism, capped at 8. Wasm hosts
/// have no threads to spawn, so always serial there.
fn frontend_jobs() -> usize {
    if cfg!(target_arch = "wasm32") {
        return 1;
    }
    if std::env::var_os("RATCHET_FRONTEND_NO_PARALLEL").is_some() {
        return 1;
    }
    if let Ok(v) = std::env::var("RATCHET_FRONTEND_JOBS") {
        if let Ok(n) = v.trim().parse::<usize>() {
            return n.clamp(1, 16);
        }
    }
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .min(8)
}

/// Misses needed to spawn the worker pool (workers
/// re-parse the model, ~1.1s CPU each on Nova TB).
/// RATCHET_FRONTEND_SPAWN_THRESHOLD overrides.
fn spawn_threshold() -> usize {
    std::env::var("RATCHET_FRONTEND_SPAWN_THRESHOLD")
        .ok()
        .and_then(|v| v.trim().parse::<usize>().ok())
        .unwrap_or(256)
}

/// One compilable unit, identified by name so a worker
/// can find it in its own model. All fields are owned
/// Send data; no syn nodes cross threads.
#[derive(Clone)]
enum JobKind {
    Action { comp: String, idx: usize },
    /// Derived `rdy` for the callee action at idx (batch 5b).
    Rdy { comp: String, idx: usize },
    /// Dispatch trampolines for the callee at idx
    /// (batch 9b): call + rdy, index at runtime.
    Tramp { comp: String, idx: usize },
    /// Exec trampoline for the once/commit action at
    /// idx (batch 9c).
    ExecTramp { comp: String, idx: usize },
    Plain { cname: String, mname: String },
    Helper {
        module: Option<String>,
        name: String,
        line: usize,
        col: usize,
        fname: String,
        args: Vec<(String, Ty)>,
        ret: Ty,
    },
    Instance { inst: HelperInstance, fname: String },
    /// Synthetic pure function (`__cl_bits_*`,
    /// `__cl_i128/u128_*`), frontend-emitted (batch 2).
    Pure { name: String },
    /// Synthetic const materialization (`__cl_const_*`),
    /// frontend-emitted from the initializer (batch 6).
    Const { key: String },
    /// Synthetic `cl_new` construction (`__cl_cl_new_*`),
    /// frontend-emitted from registration metadata
    /// (batch 6).
    ClNew { comp: String },
    /// Generic plain-method instantiation
    /// (`__cl_plaincall_*`), frontend-compiled from the
    /// generic body at exact generic arguments (batch 6).
    /// The shim record (base/method/args) is looked up in
    /// the merged output by symbol at emit time; the job
    /// carries it because workers re-parse the model.
    PlainCall { fname: String, shim: PlainCallShim },
}

#[derive(Clone)]
struct Job {
    kind: JobKind,
    stack: usize,
    /// Fault-code collision salt for this compile (0 =
    /// unsalted). Nonzero only on emit_object's
    /// deterministic collision retry.
    fault_salt: u32,
    /// Stack-frame retry ceiling on overflow (0 = no
    /// retry). Actions/TB retry to 1 MB. Helpers retry
    /// only when the body is small (see
    /// helper_retry_stack_max): a huge body that still
    /// overflows the 256-slot frame after destination
    /// sharing / scrutinee compaction (the sail encdec
    /// pair now peaks at 29 slots and needs no retry)
    /// would cost seconds of lowering per attempt, but
    /// moderate helpers that overflow compile in well
    /// under a second and remove their retained rustc
    /// bodies.
    retry_stack_max: usize,
}

type JobOutcome = (Result<(Vec<u8>, CodegenOutput), String>, usize);

/// Retry ceiling for a helper job: 1 MB frame for bodies
/// up to 128 KB of source, no retry above that
/// (RATCHET_FRONTEND_HELPER_RETRY_MAX_BODY_BYTES overrides
/// the cap, for diagnosis). Body length is exact for lazy
/// bodies (fragment/text len); materialized bodies are
/// measured by token text.
fn helper_retry_stack_max(h: &HelperDef) -> usize {
    let max_body_bytes: usize = std::env::var("RATCHET_FRONTEND_HELPER_RETRY_MAX_BODY_BYTES")
        .ok()
        .and_then(|v| v.trim().parse().ok())
        .unwrap_or(128 * 1024);
    let len = match &h.body_info {
        Some(info) => match &info.source {
            crate::parse_cache::BodySource::Text(t) => t.len(),
            crate::parse_cache::BodySource::Fragment { len, .. } => *len as usize,
        },
        None => match &h.body {
            Some(body) => quote::quote!(#body).to_string().len(),
            None => return 0,
        },
    };
    if len <= max_body_bytes {
        1 << 20
    } else {
        0
    }
}

fn run_job_once(
    isa: &cranelift_codegen::isa::OwnedTargetIsa,
    model: &Model,
    layouts: &LayoutPlan,
    job: &Job,
) -> Result<(Vec<u8>, CodegenOutput), String> {
    FAULT_SALT.with(|c| c.set(job.fault_salt));
    match &job.kind {
        JobKind::Action { comp, idx } => {
            let comp = model
                .components
                .get(comp)
                .ok_or_else(|| format!("worker model: unknown component {comp}"))?;
            let action = comp
                .actions
                .get(*idx)
                .ok_or_else(|| format!("worker model: unknown action {idx}"))?;
            let mut fctx = FunctionBuilderContext::new();
            compile_one_action(
                isa, model, layouts, comp, action, &mut fctx,
            )
        }
        JobKind::Rdy { comp, idx } => {
            let comp = model
                .components
                .get(comp)
                .ok_or_else(|| format!("worker model: unknown component {comp}"))?;
            let action = comp
                .actions
                .get(*idx)
                .ok_or_else(|| format!("worker model: unknown action {idx}"))?;
            let rdy = rdy_action(model, comp, action)?;
            let mut fctx = FunctionBuilderContext::new();
            let (bytes, mut part) =
                compile_one_action(isa, model, layouts, comp, &rdy, &mut fctx)?;
            part.rdy_compiled
                .insert(format!("{}::{}", comp.name, action.name));
            Ok((bytes, part))
        }
        JobKind::Tramp { comp, idx } => {
            let comp = model
                .components
                .get(comp)
                .ok_or_else(|| format!("worker model: unknown component {comp}"))?;
            let action = comp
                .actions
                .get(*idx)
                .ok_or_else(|| format!("worker model: unknown action {idx}"))?;
            let (bytes, mut part) = compile_one_tramp(isa, model, layouts, comp, action)?;
            part.tramp_compiled
                .insert(format!("{}::{}", comp.name, action.name));
            Ok((bytes, part))
        }
        JobKind::ExecTramp { comp, idx } => {
            let comp = model
                .components
                .get(comp)
                .ok_or_else(|| format!("worker model: unknown component {comp}"))?;
            let action = comp
                .actions
                .get(*idx)
                .ok_or_else(|| format!("worker model: unknown action {idx}"))?;
            let (bytes, mut part) =
                compile_one_exec_tramp(isa, model, layouts, comp, action)?;
            part.exec_compiled
                .insert(format!("{}::{}", comp.name, action.name));
            Ok((bytes, part))
        }
        JobKind::Plain { cname, mname } => {
            let pm = model
                .plain_methods
                .get(&(cname.clone(), mname.clone()))
                .ok_or_else(|| format!("worker model: unknown plain method {cname}::{mname}"))?;
            let mut fctx = FunctionBuilderContext::new();
            compile_one_plain_method(
                isa, model, layouts, pm, &mut fctx,
            )
        }
        JobKind::Helper { module, name, line, col, fname, args, ret } => {
            let mut found: Option<&HelperDef> = None;
            for v in model.helper_overloads.values() {
                for h in v {
                    if &h.module == module && &h.name == name && h.line == *line && h.col == *col {
                        found = Some(h);
                    }
                }
            }
            if found.is_none() {
                for h in model.helper_fns.values() {
                    if &h.module == module && &h.name == name && h.line == *line && h.col == *col {
                        found = Some(h);
                    }
                }
            }
            let h = found
                .ok_or_else(|| format!("worker model: unknown helper {name} at {line}:{col}"))?;
            compile_one_helper(
                isa,
                model,
                layouts,
                h,
                fname,
                args,
                ret,
                FastMap::default(),
                FastMap::default(),
                FastMap::default(),
            )
        }
        JobKind::Pure { name } => compile_one_pure(isa, model, layouts, name),
        JobKind::Const { key } => {
            let (bytes, mut part) = compile_one_const(isa, model, layouts, key)?;
            part.const_compiled.insert(key.clone());
            Ok((bytes, part))
        }
        JobKind::ClNew { comp } => {
            let (bytes, mut part) = compile_one_cl_new(isa, model, layouts, comp)?;
            part.cl_new_compiled.insert(comp.clone());
            Ok((bytes, part))
        }
        JobKind::PlainCall { fname, shim } => {
            let (bytes, mut part) = compile_one_plaincall(isa, model, layouts, fname, shim)?;
            part.plaincall_compiled.insert(fname.clone());
            Ok((bytes, part))
        }
        JobKind::Instance { inst, fname } => {
            let h = find_helper_def(model, inst)
                .ok_or_else(|| format!("worker model: unknown helper instance {}", inst.name))?;
            let type_subst: FastMap<String, Ty> = inst.type_args.iter().cloned().collect();
            let const_values: FastMap<String, i128> =
                inst.const_args.iter().map(|(n, _, v)| (n.clone(), *v)).collect();
            let const_types: FastMap<String, Ty> = inst
                .const_args
                .iter()
                .map(|(n, t, _)| (n.clone(), t.clone()))
                .collect();
            compile_one_helper(
                isa,
                model,
                layouts,
                h,
                fname,
                &inst.args,
                &inst.ret,
                type_subst,
                const_values,
                const_types,
            )
        }
    }
}

fn run_job(
    isa: &cranelift_codegen::isa::OwnedTargetIsa,
    model: &Model,
    layouts: &LayoutPlan,
    job: &Job,
) -> JobOutcome {
    let t_job = std::time::Instant::now();
    let mut attempt_stack = job.stack;
    let compiled = loop {
        set_stack_size(attempt_stack);
        let r = run_job_once(isa, model, layouts, job);
        match &r {
            Err(e)
                if e.contains("stack frame overflow")
                    && attempt_stack < job.retry_stack_max =>
            {
                attempt_stack *= 4;
            }
            _ => break r,
        }
    };
    set_stack_size(STACK_SIZE);
    if std::env::var_os("RATCHET_FRONTEND_JOB_TIMING").is_some() {
        let label = match &job.kind {
            JobKind::Action { comp, idx } => format!("action {comp}#{idx}"),
            JobKind::Rdy { comp, idx } => format!("rdy {comp}#{idx}"),
            JobKind::Tramp { comp, idx } => format!("tramp {comp}#{idx}"),
            JobKind::ExecTramp { comp, idx } => format!("exectramp {comp}#{idx}"),
            JobKind::Plain { cname, mname } => format!("plain {cname}::{mname}"),
            JobKind::Helper { name, fname, .. } => format!("helper {name} {fname}"),
            JobKind::Instance { inst, fname } => format!("instance {} {fname}", inst.name),
            JobKind::Pure { name } => format!("pure {name}"),
            JobKind::Const { key } => format!("const {key}"),
            JobKind::ClNew { comp } => format!("cl_new {comp}"),
            JobKind::PlainCall { fname, .. } => format!("plaincall {fname}"),
        };
        eprintln!(
            "job {:.4} {} stack={} ok={}",
            t_job.elapsed().as_secs_f64(),
            label,
            attempt_stack,
            compiled.is_ok()
        );
    }
    (compiled, attempt_stack)
}

/// Worker pool: jobs-1 spawned threads, each with its
/// own parsed model; the main thread also pulls jobs
/// from the queue (its model is already parsed), so a
/// batch starts making progress while workers parse.
/// A worker that fails to parse simply exits and the
/// remaining threads (at worst main alone) cover the
/// queue: output is identical either way.
struct Pool {
    queue: std::sync::Arc<(
        std::sync::Mutex<std::collections::VecDeque<(usize, Job)>>,
        std::sync::Condvar,
    )>,
    results: std::sync::mpsc::Receiver<(usize, JobOutcome)>,
    shutdown: std::sync::Arc<std::sync::atomic::AtomicBool>,
    handles: Vec<std::thread::JoinHandle<()>>,
}

impl Pool {
    fn spawn(workers: usize, source: &ModelSource, cache_dir: &Path) -> Pool {
        let queue = std::sync::Arc::new((
            std::sync::Mutex::new(std::collections::VecDeque::new()),
            std::sync::Condvar::new(),
        ));
        let (result_tx, results) = std::sync::mpsc::channel::<(usize, JobOutcome)>();
        let shutdown = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let mut handles = Vec::new();
        for _ in 0..workers {
            let queue = queue.clone();
            let result_tx = result_tx.clone();
            let shutdown = shutdown.clone();
            let paths = source.paths.clone();
            let tree = source.tree;
            let tb = source.tb;
            let cache_dir = cache_dir.to_path_buf();
            // Codegen recursion needs a main-thread-sized
            // stack (default worker stack overflows).
            let worker = std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn(move || {
                let path_refs: Vec<&Path> = paths.iter().map(|p| p.as_path()).collect();
                let model = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let m = crate::model::parse_model_cached(&path_refs, tree, tb, &cache_dir)?;
                    if m.body_lookup_failed {
                        crate::model::parse_model_full_cached(&path_refs, tree, tb, &cache_dir)
                    } else {
                        Ok(m)
                    }
                }));
                let model = match model {
                    Ok(Ok(m)) => m,
                    _ => return,
                };
                let layouts = LayoutPlan::build(&model);
                let isa = match make_isa() {
                    Ok(v) => v,
                    Err(_) => return,
                };
                loop {
                    let item = {
                        let (lock, cvar) = &*queue;
                        let mut q = lock.lock().unwrap();
                        loop {
                            if let Some(item) = q.pop_front() {
                                break Some(item);
                            }
                            if shutdown.load(std::sync::atomic::Ordering::Relaxed) {
                                break None;
                            }
                            q = cvar.wait(q).unwrap();
                        }
                    };
                    let Some((idx, job)) = item else { return };
                    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                        run_job(&isa, &model, &layouts, &job)
                    }))
                    .unwrap_or_else(|_| {
                        set_stack_size(STACK_SIZE);
                        (Err("codegen worker panicked".to_string()), job.stack)
                    });
                    if result_tx.send((idx, outcome)).is_err() {
                        return;
                    }
                }
                })
                .expect("spawn codegen worker");
            handles.push(worker);
        }
        Pool { queue, results, shutdown, handles }
    }

    /// Run a batch; results in job order regardless of
    /// completion order.
    fn run_batch(
        &self,
        jobs: Vec<Job>,
        isa: &cranelift_codegen::isa::OwnedTargetIsa,
        model: &Model,
        layouts: &LayoutPlan,
    ) -> Vec<JobOutcome> {
        let n = jobs.len();
        {
            let (lock, cvar) = &*self.queue;
            let mut q = lock.lock().unwrap();
            for (i, job) in jobs.into_iter().enumerate() {
                q.push_back((i, job));
            }
            cvar.notify_all();
        }
        let mut out: Vec<Option<JobOutcome>> = (0..n).map(|_| None).collect();
        let mut done = 0usize;
        while done < n {
            // Main thread pulls work too.
            let item = {
                let (lock, _) = &*self.queue;
                lock.lock().unwrap().pop_front()
            };
            if let Some((idx, job)) = item {
                out[idx] = Some(run_job(isa, model, layouts, &job));
                done += 1;
                continue;
            }
            match self.results.recv_timeout(std::time::Duration::from_millis(2)) {
                Ok((idx, outcome)) => {
                    out[idx] = Some(outcome);
                    done += 1;
                }
                Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {}
                Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => {
                    // All workers gone and queue empty but
                    // results missing: cannot happen (a
                    // worker sends before pulling the next
                    // job, and panics are caught), but do
                    // not hang if it somehow does.
                    for slot in out.iter_mut() {
                        if slot.is_none() {
                            *slot = Some((
                                Err("codegen worker lost".to_string()),
                                STACK_SIZE,
                            ));
                            done += 1;
                        }
                    }
                }
            }
            while let Ok((idx, outcome)) = self.results.try_recv() {
                if out[idx].is_none() {
                    out[idx] = Some(outcome);
                    done += 1;
                }
            }
        }
        out.into_iter().map(|o| o.unwrap()).collect()
    }
}

impl Drop for Pool {
    fn drop(&mut self) {
        self.shutdown.store(true, std::sync::atomic::Ordering::Relaxed);
        let (_, cvar) = &*self.queue;
        cvar.notify_all();
        for h in self.handles.drain(..) {
            let _ = h.join();
        }
    }
}

/// One section entry in exact serial order. Bookkeeping
/// (merge order, fallback sets, duplicate skipping) is
/// always done serially on the main thread in entry
/// order; only the compile of cache misses may run in
/// parallel. Fault codes are a pure function of entry
/// identity (see alloc_fault), so a parallel compile
/// needs no serial state and its object is byte-identical
/// to the serial compile.
struct Entry {
    fname: Option<String>,
    key: Option<String>,
    /// Retained compile job + fault identity so a cached
    /// entry can be re-compiled salted if its fault codes
    /// collide (see EmitCtx::resolve_fault_collisions).
    job: Option<Job>,
    fault_id: String,
    /// compiled_helpers insertion on success; also the
    /// duplicate-skip identity within/across sections.
    wrapper: Option<(String, usize)>,
    /// (kind, name) fallback-set insertion on failure:
    /// 1 = action, 0 = plain method, 2 = derived rdy,
    /// 3 = const materialization, 4 = cl_new,
    /// 5 = plaincall instantiation, 6 = dispatch trampoline,
    /// 7 = exec trampoline.
    fallback: Option<(u8, String)>,
    warn_label: Option<String>,
    init: EntryInit,
}

enum EntryInit {
    Cached(Option<Vec<u8>>, CodegenOutput),
    FailedCache(String),
    Miss(Job),
    ForceFallback,
    Skip,
}

enum Final {
    Skip,
    ForceFallback,
    Cached(Option<Vec<u8>>, CodegenOutput),
    Compiled(Vec<u8>, CodegenOutput),
    Failed(String, bool),
}

/// One successfully merged entry, in merge order, for
/// fault-collision resolution.
struct SuccessRec {
    fname: String,
    key: String,
    job: Job,
    fault_id: String,
    faults: Vec<(i32, String)>,
    /// Hash of the merged part with faults cleared: a
    /// salted recompile must reproduce it exactly.
    part_fingerprint: u64,
    salt: u32,
}

struct EmitCtx<'a> {
    model: &'a Model,
    layouts: &'a LayoutPlan,
    isa: cranelift_codegen::isa::OwnedTargetIsa,
    index: CacheIndex,
    cache_dir: std::path::PathBuf,
    out_dir: &'a Path,
    jobs: usize,
    source: Option<&'a ModelSource>,
    pool: Option<Pool>,
    global: CodegenOutput,
    expected_objects: FastSet<String>,
    objects_changed: bool,
    successes: Vec<SuccessRec>,
}

impl EmitCtx<'_> {
    /// Parallel batch if worthwhile: pool already up and
    /// at least 8 misses, or at least spawn_threshold()
    /// misses (worth spawning workers that must re-parse
    /// the model). The threshold is 256, not the old
    /// 1024: spawning at the actions section (Nova 571
    /// misses) overlaps worker parse with action compiles
    /// and leaves the pool warm for plain methods and
    /// helpers (~1.2s off clean emit on the 1.5-CPU VM;
    /// more on a real multicore host). Warm/shim edits
    /// (a handful of misses) stay serial and never spawn.
    fn run_misses(&mut self, jobs: Vec<Job>) -> Vec<JobOutcome> {
        let parallel = self.jobs > 1
            && self.source.is_some()
            && ((self.pool.is_some() && jobs.len() >= 8)
                || jobs.len() >= spawn_threshold());
        if parallel {
            if self.pool.is_none() {
                let source = self.source.unwrap();
                self.pool = Some(Pool::spawn(self.jobs - 1, source, &self.cache_dir));
            }
            let pool = self.pool.as_ref().unwrap();
            pool.run_batch(jobs, &self.isa, self.model, self.layouts)
        } else {
            jobs.iter()
                .map(|job| run_job(&self.isa, self.model, self.layouts, job))
                .collect()
        }
    }

    fn process(&mut self, entries: Vec<Entry>, allow_spawn: bool) -> Result<(), String> {
        let n = entries.len();
        let miss_idx: Vec<usize> = (0..n)
            .filter(|&i| matches!(entries[i].init, EntryInit::Miss(_)))
            .collect();
        let spawn_threshold = spawn_threshold();
        let parallel = self.jobs > 1
            && self.source.is_some()
            && ((self.pool.is_some() && miss_idx.len() >= 8)
                || (allow_spawn && miss_idx.len() >= spawn_threshold));
        // Compile misses (parallel when worthwhile, else
        // serial in entry order). Results are identical
        // either way: fault codes depend only on entry
        // identity, not on compile order.
        let mut compiled: FastMap<usize, JobOutcome> = FastMap::default();
        if !miss_idx.is_empty() {
            let jobs: Vec<Job> = miss_idx
                .iter()
                .map(|&i| match &entries[i].init {
                    EntryInit::Miss(job) => job.clone(),
                    _ => unreachable!(),
                })
                .collect();
            let outcomes = if parallel {
                self.run_misses(jobs)
            } else {
                jobs.iter()
                    .map(|job| run_job(&self.isa, self.model, self.layouts, job))
                    .collect()
            };
            for (&i, outcome) in miss_idx.iter().zip(outcomes) {
                compiled.insert(i, outcome);
            }
        }
        if std::env::var_os("RATCHET_FRONTEND_TIMING").is_some() {
            eprintln!("timing codegen batch: {} misses", miss_idx.len());
        }
        // Serial walk: skip duplicates (a wrapper already
        // compiled successfully earlier in this or a prior
        // section), assign finals in entry order.
        let mut finals: Vec<Option<Final>> = (0..n).map(|_| None).collect();
        let mut compiled_set: FastSet<String> =
            self.global.compiled_helpers.keys().cloned().collect();
        for i in 0..n {
            if let Some((wrapper, _)) = &entries[i].wrapper {
                if compiled_set.contains(wrapper) {
                    finals[i] = Some(Final::Skip);
                    continue;
                }
            }
            match &entries[i].init {
                EntryInit::Skip => finals[i] = Some(Final::Skip),
                EntryInit::ForceFallback => finals[i] = Some(Final::ForceFallback),
                EntryInit::FailedCache(e) => {
                    finals[i] = Some(Final::Failed(e.clone(), true));
                }
                EntryInit::Cached(bytes, part) => {
                    if let Some((wrapper, _)) = &entries[i].wrapper {
                        compiled_set.insert(wrapper.clone());
                    }
                    finals[i] = Some(Final::Cached(bytes.clone(), part.clone()));
                }
                EntryInit::Miss(_) => {
                    let outcome = compiled.remove(&i).unwrap();
                    match outcome.0 {
                        Ok((bytes, part)) => {
                            if let Some((wrapper, _)) = &entries[i].wrapper {
                                compiled_set.insert(wrapper.clone());
                            }
                            finals[i] = Some(Final::Compiled(bytes, part));
                        }
                        Err(e) => {
                            finals[i] = Some(Final::Failed(e, false));
                        }
                    }
                }
            }
        }
        // Merge walk, serial order.
        for (entry, fin) in entries.into_iter().zip(finals) {
            match fin.unwrap() {
                Final::Skip => {}
                Final::ForceFallback => {
                    if let Some((kind, name)) = entry.fallback {
                        match kind {
                            1 => {
                                self.global.fallback_actions.insert(name);
                            }
                            2 => {
                                self.global.rdy_fallbacks.insert(name, "forced fallback".to_string());
                            }
                            3 => {
                                self.global.const_fallbacks.insert(name, "forced fallback".to_string());
                            }
                            4 => {
                                self.global.cl_new_fallbacks.insert(name, "forced fallback".to_string());
                            }
                            5 => {
                                self.global.plaincall_fallbacks.insert(name, "forced fallback".to_string());
                            }
                            6 => {
                                self.global.tramp_fallbacks.insert(name, "forced fallback".to_string());
                            }
                            7 => {
                                self.global.exec_fallbacks.insert(name, "forced fallback".to_string());
                            }
                            _ => {
                                self.global.fallback_plain_methods.insert(name);
                            }
                        }
                    }
                }
                Final::Failed(e, from_cache) => {
                    if !from_cache {
                        if let Some(key) = &entry.key {
                            cache_store_failure(&mut self.index, &self.cache_dir, key, &e);
                        }
                    }
                    if let Some(label) = &entry.warn_label {
                        if std::env::var_os("RATCHET_FRONTEND_TB_WARN").is_some() {
                            eprintln!("{label}: {e}");
                        }
                    }
                    if let Some((kind, name)) = entry.fallback {
                        match kind {
                            1 => {
                                self.global.fallback_actions.insert(name);
                            }
                            2 => {
                                self.global.rdy_fallbacks.insert(name, e.clone());
                            }
                            3 => {
                                self.global.const_fallbacks.insert(name, e.clone());
                            }
                            4 => {
                                self.global.cl_new_fallbacks.insert(name, e.clone());
                            }
                            5 => {
                                self.global.plaincall_fallbacks.insert(name, e.clone());
                            }
                            6 => {
                                self.global.tramp_fallbacks.insert(name, e.clone());
                            }
                            7 => {
                                self.global.exec_fallbacks.insert(name, e.clone());
                            }
                            _ => {
                                self.global.fallback_plain_methods.insert(name);
                            }
                        }
                    }
                }
                Final::Cached(bytes, part) => {
                    self.merge_success(&entry, bytes.as_deref(), part)?;
                }
                Final::Compiled(bytes, part) => {
                    if let (Some(key), Some(fname)) = (&entry.key, &entry.fname) {
                        cache_store(
                            &mut self.index,
                            &self.cache_dir,
                            key,
                            fname,
                            &bytes,
                            &part,
                        )?;
                    }
                    self.merge_success(&entry, Some(&bytes), part)?;
                }
            }
        }
        Ok(())
    }

    fn merge_success(
        &mut self,
        entry: &Entry,
        bytes: Option<&[u8]>,
        part: CodegenOutput,
    ) -> Result<(), String> {
        if let (Some(fname), Some(key), Some(job)) = (&entry.fname, &entry.key, &entry.job) {
            let mut cleared = part.clone();
            cleared.faults.clear();
            let part_fingerprint = crate::hash::fast_hash_str(
                &serde_json::to_string(&cleared).unwrap_or_default(),
            );
            self.successes.push(SuccessRec {
                fname: fname.clone(),
                key: key.clone(),
                job: job.clone(),
                fault_id: entry.fault_id.clone(),
                faults: part.faults.clone(),
                part_fingerprint,
                salt: 0,
            });
        }
        merge_output(&mut self.global, part);
        if let Some((wrapper, argc)) = &entry.wrapper {
            self.global.compiled_helpers.insert(wrapper.clone(), *argc);
        }
        if let Some(fname) = &entry.fname {
            self.expected_objects.insert(fname.clone());
            if let Some(bytes) = bytes {
                let out_path = self.out_dir.join(fname);
                let unchanged =
                    std::fs::read(&out_path).map(|old| old == bytes).unwrap_or(false);
                if !unchanged {
                    self.objects_changed = true;
                    std::fs::write(&out_path, bytes)
                        .map_err(|e| format!("write object: {e}"))?;
                }
            }
        }
        Ok(())
    }

    /// Auto-resolve same-code/different-message fault
    /// collisions (see alloc_fault): the lexicographically
    /// first colliding fault identity keeps its codes;
    /// each other colliding entry is re-compiled with a
    /// deterministic salt (1, 2, ... until its codes are
    /// internally distinct and clear of every other
    /// entry). Non-colliding entries are never recompiled
    /// or renumbered. Salted objects cache under
    /// `{key}-salt{salt}`, never under the unsalted key, so
    /// a later emit without the collision reuses the
    /// unsalted object and clean/incremental outputs agree.
    fn resolve_fault_collisions(&mut self) -> Result<(), String> {
        for _round in 0..64 {
            // Colliding codes: code -> distinct messages.
            let mut by_code: FastMap<i32, FastSet<&str>> = FastMap::default();
            for rec in &self.successes {
                for (code, msg) in &rec.faults {
                    by_code.entry(*code).or_default().insert(msg.as_str());
                }
            }
            let colliding: FastSet<i32> = by_code
                .iter()
                .filter(|(_, msgs)| msgs.len() > 1)
                .map(|(code, _)| *code)
                .collect();
            if colliding.is_empty() {
                return Ok(());
            }
            // Victims: entries contributing a colliding
            // code, except the first by fault identity for
            // each code. A self-colliding entry (two of its
            // own messages on one code) is its own victim.
            let mut victim_idx: Vec<usize> = Vec::new();
            for code in &colliding {
                let mut contributors: Vec<usize> = self
                    .successes
                    .iter()
                    .enumerate()
                    .filter(|(_, rec)| rec.faults.iter().any(|(c, _)| c == code))
                    .map(|(i, _)| i)
                    .collect();
                contributors.sort_by(|&a, &b| {
                    self.successes[a]
                        .fault_id
                        .cmp(&self.successes[b].fault_id)
                });
                let keeper = contributors[0];
                let keeper_msgs: FastSet<&str> = self.successes[keeper]
                    .faults
                    .iter()
                    .filter(|(c, _)| c == code)
                    .map(|(_, m)| m.as_str())
                    .collect();
                if keeper_msgs.len() > 1 {
                    victim_idx.push(keeper);
                }
                for &i in &contributors[1..] {
                    victim_idx.push(i);
                }
            }
            victim_idx.sort_by(|&a, &b| {
                self.successes[a]
                    .fault_id
                    .cmp(&self.successes[b].fault_id)
            });
            victim_idx.dedup();
            for idx in victim_idx {
                self.salt_entry(idx)?;
            }
            // Rebuild the global fault list in merge order.
            self.global.faults = self
                .successes
                .iter()
                .flat_map(|rec| rec.faults.iter().cloned())
                .collect();
        }
        Err("fault code collision: auto-salt did not converge".to_string())
    }

    /// Re-compile successes[idx] with increasing salts
    /// until its fault codes are internally distinct and
    /// do not collide (different message) with any other
    /// entry's current codes.
    fn salt_entry(&mut self, idx: usize) -> Result<(), String> {
        let others: FastMap<i32, FastSet<String>> = {
            let mut m: FastMap<i32, FastSet<String>> = FastMap::default();
            for (i, rec) in self.successes.iter().enumerate() {
                if i == idx {
                    continue;
                }
                for (code, msg) in &rec.faults {
                    m.entry(*code).or_default().insert(msg.clone());
                }
            }
            m
        };
        let mut salt = self.successes[idx].salt;
        loop {
            salt += 1;
            if salt > 1024 {
                return Err(format!(
                    "fault code collision: no salt resolves {}",
                    self.successes[idx].fault_id
                ));
            }
            let (fname, key, job) = {
                let rec = &self.successes[idx];
                (rec.fname.clone(), rec.key.clone(), rec.job.clone())
            };
            let salted_key = format!("{key}-salt{salt}");
            let (bytes, part) = match cache_load(
                &mut self.index,
                &self.cache_dir,
                self.out_dir,
                &salted_key,
                &fname,
            )? {
                CacheLoad::Hit(bytes, part) => (Some(bytes), part),
                CacheLoad::InPlace(part) => (None, part),
                CacheLoad::Failed(_) | CacheLoad::Miss => {
                    let mut job = job;
                    job.fault_salt = salt;
                    let (bytes, part) = run_job(&self.isa, self.model, self.layouts, &job).0
                        .map_err(|e| {
                            format!(
                                "fault auto-salt recompile of {} failed: {e}",
                                self.successes[idx].fault_id
                            )
                        })?;
                    cache_store(
                        &mut self.index,
                        &self.cache_dir,
                        &salted_key,
                        &fname,
                        &bytes,
                        &part,
                    )?;
                    (Some(bytes), part)
                }
            };
            // The salted part must differ only in faults.
            let mut cleared = part.clone();
            cleared.faults.clear();
            let fingerprint = crate::hash::fast_hash_str(
                &serde_json::to_string(&cleared).unwrap_or_default(),
            );
            if fingerprint != self.successes[idx].part_fingerprint {
                return Err(format!(
                    "fault auto-salt recompile of {} changed non-fault output",
                    self.successes[idx].fault_id
                ));
            }
            // Internally distinct + clear of others?
            let mut own: FastMap<i32, &str> = FastMap::default();
            let mut ok = true;
            for (code, msg) in &part.faults {
                if let Some(prev) = own.insert(*code, msg.as_str()) {
                    if prev != msg.as_str() {
                        ok = false;
                    }
                }
                if let Some(msgs) = others.get(code) {
                    if msgs.iter().any(|m| m != msg) {
                        ok = false;
                    }
                }
            }
            if !ok {
                continue;
            }
            if let Some(bytes) = bytes {
                let out_path = self.out_dir.join(&fname);
                let unchanged =
                    std::fs::read(&out_path).map(|old| old == bytes).unwrap_or(false);
                if !unchanged {
                    self.objects_changed = true;
                    std::fs::write(&out_path, &bytes)
                        .map_err(|e| format!("write object: {e}"))?;
                }
            }
            self.successes[idx].faults = part.faults;
            self.successes[idx].salt = salt;
            return Ok(());
        }
    }
}

/// Returns the codegen output and whether any object file
/// in out_dir was written or removed (for relink touching).
pub fn emit_object(
    model: &Model,
    layouts: &LayoutPlan,
    out_dir: &Path,
    source: Option<&ModelSource>,
) -> Result<(CodegenOutput, bool), String> {
    let timing = std::env::var_os("RATCHET_FRONTEND_TIMING").is_some();
    let t_cg = std::time::Instant::now();
    let cache_dir = out_dir.join(".ratchet-cache");
    std::fs::create_dir_all(&cache_dir).map_err(|e| format!("mkdir cache: {e}"))?;
    let index = CacheIndex::load(&cache_dir);
    let dep = DepCtx::build_memo(
        model,
        layouts,
        &cache_dir,
        source.map(|s| (s.tree, s.tb)),
    );
    if timing { eprintln!("timing codegen dep-ctx: {:.3}s", t_cg.elapsed().as_secs_f64()); }
    let jobs = frontend_jobs();
    if timing { eprintln!("timing codegen jobs: {jobs}"); }
    let mut ec = EmitCtx {
        model,
        layouts,
        isa: make_isa()?,
        index,
        cache_dir: cache_dir.clone(),
        out_dir,
        jobs,
        source,
        pool: None,
        global: CodegenOutput {
            faults: Vec::new(),
            bits_widths: BTreeSet::new(),
            bits_slices: BTreeSet::new(),
            bits_exts: BTreeSet::new(),
            bits_concat: BTreeSet::new(),
            struct_binops: BTreeSet::new(),
            enum_makes: BTreeMap::new(),
            enum_fields: BTreeMap::new(),
            helper_instances: Vec::new(),
            compiled_helpers: BTreeMap::new(),
            std_shims: BTreeMap::new(),
            option_helpers: BTreeMap::new(),
            result_helpers: BTreeMap::new(),
            format_shims: BTreeMap::new(),
            sim_add_named: BTreeSet::new(),
            bind_shims: BTreeMap::new(),
            fallback_plain_methods: BTreeSet::new(),
            fallback_actions: BTreeSet::new(),
            cl_new_comps: BTreeSet::new(),
            plain_call_shims: BTreeMap::new(),
            pure_ops: BTreeSet::new(),
        rdy_compiled: BTreeSet::new(),
        rdy_fallbacks: BTreeMap::new(),
        tramp_compiled: BTreeSet::new(),
        tramp_fallbacks: BTreeMap::new(),
        exec_compiled: BTreeSet::new(),
        exec_fallbacks: BTreeMap::new(),
        const_used: BTreeSet::new(),
        const_compiled: BTreeSet::new(),
        const_fallbacks: BTreeMap::new(),
        cl_new_compiled: BTreeSet::new(),
        cl_new_fallbacks: BTreeMap::new(),
        plaincall_compiled: BTreeSet::new(),
        plaincall_fallbacks: BTreeMap::new(),
        },
        expected_objects: FastSet::default(),
        objects_changed: false,
        successes: Vec::new(),
    };
    let skip_component_actions = std::env::var_os("RATCHET_FRONTEND_SKIP_COMPONENT_ACTIONS").is_some();
    // Debug/bisect knob: comma-separated `Comp::name` entries
    // forced to the rustc fallback body.
    let force_fallback: FastSet<String> = std::env::var("RATCHET_FRONTEND_FORCE_FALLBACK")
        .map(|v| v.split(',').map(|s| s.trim().to_string()).collect())
        .unwrap_or_default();
    let helper_filter: Option<Vec<String>> = std::env::var("RATCHET_FRONTEND_HELPER_FILTER")
        .ok()
        .filter(|f| !f.is_empty())
        .map(|f| f.split(',').map(|s| s.to_string()).collect());

    let t_sec = std::time::Instant::now();
    let mut entries: Vec<Entry> = Vec::new();
    for comp in model.components.values() {
        if comp.is_generic || skip_component_actions {
            continue;
        }
        for (idx, action) in comp.actions.iter().enumerate() {
            let name = format!("{}::{}", comp.name, action.name);
            if force_fallback.contains(&name) {
                entries.push(Entry {
                    fname: None,
                    key: None,
                    job: None,
                    fault_id: String::new(),
                    wrapper: None,
                    fallback: Some((1, name)),
                    warn_label: None,
                    init: EntryInit::ForceFallback,
                });
                continue;
            }
            let key = action_cache_key(comp, action, action_dep_hash(&dep, comp, action));
            let fname = format!("model_{}_{}.o", safe_name(&comp.name), safe_name(&action.name));
            let job = Job {
                kind: JobKind::Action { comp: comp.name.clone(), idx },
                stack: STACK_SIZE,
                retry_stack_max: 1 << 20,
                fault_salt: 0,
            };
            let init = match cache_load(&mut ec.index, &cache_dir, out_dir, &key, &fname)? {
                CacheLoad::Hit(bytes, part) => EntryInit::Cached(Some(bytes), part),
                CacheLoad::InPlace(part) => EntryInit::Cached(None, part),
                CacheLoad::Failed(e) => EntryInit::FailedCache(e),
                CacheLoad::Miss => EntryInit::Miss(job.clone()),
            };
            entries.push(Entry {
                fname: Some(fname),
                key: Some(key),
                job: Some(job),
                fault_id: format!("action:{}::{}", comp.name, action.name),
                wrapper: None,
                fallback: Some((1, name.clone())),
                warn_label: Some(format!("action fallback: {name}")),
                init,
            });
        }
    }
    ec.process(entries, true)?;
    if timing { eprintln!("timing codegen actions: {:.3}s", t_sec.elapsed().as_secs_f64()); }

    // Derived rdy (batch 5b): one object per callee,
    // `model_rdy_<Comp>_<action>.o` defining
    // `__cl_<Comp>___cl_rdy_<action>`. Failures land in
    // rdy_fallbacks, never the action fallback set.
    let t_sec = std::time::Instant::now();
    let mut entries: Vec<Entry> = Vec::new();
    for comp in model.components.values() {
        if comp.is_generic || skip_component_actions {
            continue;
        }
        for (idx, action) in comp.actions.iter().enumerate() {
            if action.kind != ActionKind::Callee {
                continue;
            }
            let name = format!("{}::{}", comp.name, action.name);
            let fname = format!(
                "model_rdy_{}_{}.o",
                safe_name(&comp.name),
                safe_name(&action.name)
            );
            let job = Job {
                kind: JobKind::Rdy { comp: comp.name.clone(), idx },
                stack: STACK_SIZE,
                retry_stack_max: 1 << 20,
                fault_salt: 0,
            };
            let (key, init) = match rdy_action(model, comp, action) {
                Ok(rdy) => {
                    let key = action_cache_key(
                        comp,
                        &rdy,
                        rdy_dep_hash(&dep, comp, action, &rdy),
                    );
                    let init = match cache_load(
                        &mut ec.index,
                        &cache_dir,
                        out_dir,
                        &key,
                        &fname,
                    )? {
                        CacheLoad::Hit(bytes, part) => {
                            EntryInit::Cached(Some(bytes), part)
                        }
                        CacheLoad::InPlace(part) => EntryInit::Cached(None, part),
                        CacheLoad::Failed(e) => EntryInit::FailedCache(e),
                        CacheLoad::Miss => EntryInit::Miss(job.clone()),
                    };
                    (Some(key), init)
                }
                Err(e) => (None, EntryInit::FailedCache(e)),
            };
            entries.push(Entry {
                fname: Some(fname),
                key,
                job: Some(job),
                fault_id: format!("rdy:{}::{}", comp.name, action.name),
                wrapper: None,
                fallback: Some((2, name.clone())),
                warn_label: Some(format!("rdy fallback: {name}")),
                init,
            });
        }
    }
    ec.process(entries, true)?;
    if timing { eprintln!("timing codegen rdy: {:.3}s", t_sec.elapsed().as_secs_f64()); }

    // Dispatch trampolines (batch 9b): one object per
    // callee, `model_tramp_<Comp>_<action>.o` defining
    // call + rdy trampolines. Failures land in
    // tramp_fallbacks, never the action fallback set.
    let t_sec = std::time::Instant::now();
    let mut entries: Vec<Entry> = Vec::new();
    for comp in model.components.values() {
        if comp.is_generic || skip_component_actions {
            continue;
        }
        for (idx, action) in comp.actions.iter().enumerate() {
            if action.kind != ActionKind::Callee {
                continue;
            }
            let name = format!("{}::{}", comp.name, action.name);
            let fname = format!(
                "model_tramp_{}_{}.o",
                safe_name(&comp.name),
                safe_name(&action.name)
            );
            let job = Job {
                kind: JobKind::Tramp { comp: comp.name.clone(), idx },
                stack: STACK_SIZE,
                retry_stack_max: 1 << 20,
                fault_salt: 0,
            };
            let key = tramp_cache_key("tramp", comp, action);
            let init = match cache_load(&mut ec.index, &cache_dir, out_dir, &key, &fname)? {
                CacheLoad::Hit(bytes, part) => EntryInit::Cached(Some(bytes), part),
                CacheLoad::InPlace(part) => EntryInit::Cached(None, part),
                CacheLoad::Failed(e) => EntryInit::FailedCache(e),
                CacheLoad::Miss => EntryInit::Miss(job.clone()),
            };
            entries.push(Entry {
                fname: Some(fname),
                key: Some(key),
                job: Some(job),
                fault_id: format!("tramp:{}::{}", comp.name, action.name),
                wrapper: None,
                fallback: Some((6, name.clone())),
                warn_label: Some(format!("tramp fallback: {name}")),
                init,
            });
        }
    }
    ec.process(entries, true)?;
    if timing { eprintln!("timing codegen tramp: {:.3}s", t_sec.elapsed().as_secs_f64()); }

    // Exec trampolines (batch 9c): one object per
    // once/commit action, `model_exectramp_<Comp>_<action>.o`.
    let t_sec = std::time::Instant::now();
    let mut entries: Vec<Entry> = Vec::new();
    for comp in model.components.values() {
        if comp.is_generic || skip_component_actions {
            continue;
        }
        for (idx, action) in comp.actions.iter().enumerate() {
            if !matches!(action.kind, ActionKind::Once | ActionKind::Commit) {
                continue;
            }
            let name = format!("{}::{}", comp.name, action.name);
            let fname = format!(
                "model_exectramp_{}_{}.o",
                safe_name(&comp.name),
                safe_name(&action.name)
            );
            let job = Job {
                kind: JobKind::ExecTramp { comp: comp.name.clone(), idx },
                stack: STACK_SIZE,
                retry_stack_max: 1 << 20,
                fault_salt: 0,
            };
            let key = tramp_cache_key("exectramp", comp, action);
            let init = match cache_load(&mut ec.index, &cache_dir, out_dir, &key, &fname)? {
                CacheLoad::Hit(bytes, part) => EntryInit::Cached(Some(bytes), part),
                CacheLoad::InPlace(part) => EntryInit::Cached(None, part),
                CacheLoad::Failed(e) => EntryInit::FailedCache(e),
                CacheLoad::Miss => EntryInit::Miss(job.clone()),
            };
            entries.push(Entry {
                fname: Some(fname),
                key: Some(key),
                job: Some(job),
                fault_id: format!("exectramp:{}::{}", comp.name, action.name),
                wrapper: None,
                fallback: Some((7, name.clone())),
                warn_label: Some(format!("exectramp fallback: {name}")),
                init,
            });
        }
    }
    ec.process(entries, true)?;
    if timing { eprintln!("timing codegen exectramp: {:.3}s", t_sec.elapsed().as_secs_f64()); }

    let t_sec = std::time::Instant::now();
    let mut entries: Vec<Entry> = Vec::new();
    for ((cname, mname), pm) in &model.plain_methods {
        if let Some(comp) = model.components.get(cname) {
            if comp.is_generic {
                continue;
            }
        }
        let name = format!("{cname}::{mname}");
        if force_fallback.contains(&name) {
            entries.push(Entry {
                fname: None,
                key: None,
                job: None,
                fault_id: String::new(),
                wrapper: None,
                fallback: Some((0, name)),
                warn_label: None,
                init: EntryInit::ForceFallback,
            });
            continue;
        }
        let fname = format!("model_method_{}_{}.o", safe_name(cname), safe_name(mname));
        let key = plain_method_cache_key(pm, plain_dep_hash(&dep, model, pm));
        let job = Job {
            kind: JobKind::Plain { cname: cname.clone(), mname: mname.clone() },
            stack: STACK_SIZE,
            retry_stack_max: 1 << 20,
            fault_salt: 0,
        };
        let init = match cache_load(&mut ec.index, &cache_dir, out_dir, &key, &fname)? {
            CacheLoad::Hit(bytes, part) => EntryInit::Cached(Some(bytes), part),
            CacheLoad::InPlace(part) => EntryInit::Cached(None, part),
            CacheLoad::Failed(e) => EntryInit::FailedCache(e),
            CacheLoad::Miss => EntryInit::Miss(job.clone()),
        };
        entries.push(Entry {
            fname: Some(fname),
            key: Some(key),
            job: Some(job),
            fault_id: format!("plain:{cname}::{mname}"),
            wrapper: None,
            fallback: Some((0, name.clone())),
            warn_label: Some(format!("tb fallback: {name}")),
            init,
        });
    }
    ec.process(entries, false)?;
    if timing { eprintln!("timing codegen plain-methods: {:.3}s", t_sec.elapsed().as_secs_f64()); }

    let t_sec = std::time::Instant::now();
    let skip_helpers = std::env::var_os("RATCHET_FRONTEND_SKIP_HELPERS").is_some();
    let mut all_helpers: Vec<&HelperDef> = Vec::new();
    for v in model.helper_overloads.values() {
        for h in v {
            all_helpers.push(h);
        }
    }
    if all_helpers.is_empty() {
        for h in model.helper_fns.values() {
            all_helpers.push(h);
        }
    }
    let mut entries: Vec<Entry> = Vec::new();
    for h in all_helpers {
        if skip_helpers {
            break;
        }
        if !h.is_pure || h.is_generic || h.body.is_none() {
            continue;
        }
        if h.args.iter().any(|(_, t)| matches!(t, Ty::Unknown))
            || matches!(h.ret, Ty::Ref(_) | Ty::RefMut(_) | Ty::Unknown)
        {
            continue;
        }
        let wrapper = helper_wrapper_name(h);
        if force_fallback.contains(&wrapper) {
            continue;
        }
        if let Some(filter) = &helper_filter {
            if !filter.iter().any(|f| wrapper.contains(f.as_str())) {
                continue;
            }
        }
        if ec.global.compiled_helpers.contains_key(&wrapper) {
            continue;
        }
        let fname = pure_fn_name(&wrapper);
        let key = helper_cache_key(helper_dep_hash(&dep, h, &h.args, &h.ret, &[], &[]), h, &h.args, &h.ret, &[], &[]);
        let obj_name = format!("model_helper_{}.o", safe_name(&wrapper));
        let job = Job {
            kind: JobKind::Helper {
                module: h.module.clone(),
                name: h.name.clone(),
                line: h.line,
                col: h.col,
                fname: fname.clone(),
                args: h.args.clone(),
                ret: h.ret.clone(),
            },
            stack: STACK_SIZE,
            retry_stack_max: helper_retry_stack_max(h),
            fault_salt: 0,
        };
        let init = match cache_load(&mut ec.index, &cache_dir, out_dir, &key, &obj_name)? {
            CacheLoad::Hit(bytes, part) => EntryInit::Cached(Some(bytes), part),
            CacheLoad::InPlace(part) => EntryInit::Cached(None, part),
            CacheLoad::Failed(e) => EntryInit::FailedCache(e),
            CacheLoad::Miss => EntryInit::Miss(job.clone()),
        };
        entries.push(Entry {
            fname: Some(obj_name),
            key: Some(key),
            job: Some(job),
            fault_id: format!("helper:{fname}"),
            wrapper: Some((wrapper, h.args.len())),
            fallback: None,
            warn_label: None,
            init,
        });
    }
    ec.process(entries, true)?;
    if timing { eprintln!("timing codegen helpers: {:.3}s", t_sec.elapsed().as_secs_f64()); }

    let t_sec = std::time::Instant::now();
    let mut processed = 0usize;
    // Const materializations (batch 6) interleave with
    // helper instances (see capture_model).
    loop {
    while !skip_helpers && processed < ec.global.helper_instances.len() {
        let snapshot: Vec<HelperInstance> =
            ec.global.helper_instances[processed..].to_vec();
        processed = ec.global.helper_instances.len();
        let mut entries: Vec<Entry> = Vec::new();
        for inst in &snapshot {
            if force_fallback.contains(&inst.wrapper_name) {
                continue;
            }
            if let Some(filter) = &helper_filter {
                if !filter.iter().any(|f| inst.wrapper_name.contains(f.as_str())) {
                    continue;
                }
            }
            if ec.global.compiled_helpers.contains_key(&inst.wrapper_name) {
                continue;
            }
            let Some(h) = find_helper_def(model, inst) else {
                continue;
            };
            // Helper instances actually called from compiled
            // code compile from the body whether or not the
            // helper lives in a `pure` module (ceil_log2 in
            // cl::lsq_v2::config, parse_elf64 in the TB):
            // lowering failure keeps the stub shim, exactly
            // as for pure helpers. The all-helpers sweep
            // above stays pure-only.
            if h.body.is_none() {
                continue;
            }
            if inst.args.iter().any(|(_, t)| matches!(t, Ty::Unknown))
                || matches!(inst.ret, Ty::Ref(_) | Ty::RefMut(_) | Ty::Unknown)
            {
                continue;
            }
            let fname = pure_fn_name(&inst.wrapper_name);
            let key = helper_cache_key(helper_dep_hash(&dep, h, &inst.args, &inst.ret, &inst.type_args, &inst.turbofish), h, &inst.args, &inst.ret, &inst.type_args, &inst.const_args);
            let obj_name = format!("model_helper_{}.o", safe_name(&inst.wrapper_name));
            let job = Job {
                kind: JobKind::Instance { inst: inst.clone(), fname: fname.clone() },
                stack: STACK_SIZE,
                retry_stack_max: helper_retry_stack_max(h),
                fault_salt: 0,
            };
            let init = match cache_load(&mut ec.index, &cache_dir, out_dir, &key, &obj_name)? {
                CacheLoad::Hit(bytes, part) => EntryInit::Cached(Some(bytes), part),
                CacheLoad::InPlace(part) => EntryInit::Cached(None, part),
                CacheLoad::Failed(e) => EntryInit::FailedCache(e),
                CacheLoad::Miss => EntryInit::Miss(job.clone()),
            };
            entries.push(Entry {
                fname: Some(obj_name),
                key: Some(key),
                job: Some(job),
                fault_id: format!("helper:{fname}"),
                wrapper: Some((inst.wrapper_name.clone(), inst.args.len())),
                fallback: None,
                warn_label: None,
                init,
            });
        }
        ec.process(entries, false)?;
    }
    let pending_consts: Vec<String> = ec
        .global
        .const_used
        .iter()
        .filter(|k| {
            !ec.global.const_compiled.contains(*k)
                && !ec.global.const_fallbacks.contains_key(*k)
        })
        .cloned()
        .collect();
    let pending_cl_new: Vec<String> = ec
        .global
        .cl_new_comps
        .iter()
        .filter(|k| {
            !ec.global.cl_new_compiled.contains(*k)
                && !ec.global.cl_new_fallbacks.contains_key(*k)
        })
        .cloned()
        .collect();
    let pending_plaincall: Vec<(String, PlainCallShim)> = ec.global
        .plain_call_shims
        .iter()
        .filter(|(k, _)| {
            !ec.global.plaincall_compiled.contains(*k)
                && !ec.global.plaincall_fallbacks.contains_key(*k)
        })
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    if pending_consts.is_empty() && pending_cl_new.is_empty() && pending_plaincall.is_empty() {
        break;
    }
    let mut entries: Vec<Entry> = Vec::new();
    for key in &pending_consts {
        let obj_name = format!(
            "model_const_{}.o",
            safe_name(&crate::layouts::sanitize(key))
        );
        let ckey = const_cache_key(&dep, model, key);
        let job = Job {
            kind: JobKind::Const { key: key.clone() },
            stack: STACK_SIZE,
            retry_stack_max: 1 << 20,
            fault_salt: 0,
        };
        let init = match cache_load(&mut ec.index, &cache_dir, out_dir, &ckey, &obj_name)? {
            CacheLoad::Hit(bytes, part) => EntryInit::Cached(Some(bytes), part),
            CacheLoad::InPlace(part) => EntryInit::Cached(None, part),
            CacheLoad::Failed(e) => EntryInit::FailedCache(e),
            CacheLoad::Miss => EntryInit::Miss(job.clone()),
        };
        entries.push(Entry {
            fname: Some(obj_name),
            key: Some(ckey),
            job: Some(job),
            fault_id: format!("const:{key}"),
            wrapper: None,
            fallback: Some((3, key.clone())),
            warn_label: Some(format!("const fallback: {key}")),
            init,
        });
    }
    ec.process(entries, false)?;
    let mut entries: Vec<Entry> = Vec::new();
    for comp in &pending_cl_new {
        let obj_name = format!("model_cl_new_{}.o", safe_name(comp));
        let ckey = cl_new_cache_key(&dep, model, comp);
        let job = Job {
            kind: JobKind::ClNew { comp: comp.clone() },
            stack: STACK_SIZE,
            retry_stack_max: 1 << 20,
            fault_salt: 0,
        };
        let init = match cache_load(&mut ec.index, &cache_dir, out_dir, &ckey, &obj_name)? {
            CacheLoad::Hit(bytes, part) => EntryInit::Cached(Some(bytes), part),
            CacheLoad::InPlace(part) => EntryInit::Cached(None, part),
            CacheLoad::Failed(e) => EntryInit::FailedCache(e),
            CacheLoad::Miss => EntryInit::Miss(job.clone()),
        };
        entries.push(Entry {
            fname: Some(obj_name),
            key: Some(ckey),
            job: Some(job),
            fault_id: format!("cl_new:{comp}"),
            wrapper: None,
            fallback: Some((4, comp.clone())),
            warn_label: Some(format!("cl_new fallback: {comp}")),
            init,
        });
    }
    ec.process(entries, false)?;
    let mut entries: Vec<Entry> = Vec::new();
    for (fname, shim) in &pending_plaincall {
        let obj_name = format!("model_plaincall_{}.o", safe_name(fname));
        let ckey = plaincall_cache_key(&dep, model, fname, shim);
        let job = Job {
            kind: JobKind::PlainCall { fname: fname.clone(), shim: shim.clone() },
            stack: STACK_SIZE,
            retry_stack_max: 1 << 20,
            fault_salt: 0,
        };
        // Bisect knob: RATCHET_FRONTEND_FORCE_FALLBACK also
        // names plaincall fnames (__cl_plaincall_...).
        let init = if force_fallback.contains(fname) {
            EntryInit::ForceFallback
        } else {
            match cache_load(&mut ec.index, &cache_dir, out_dir, &ckey, &obj_name)? {
                CacheLoad::Hit(bytes, part) => EntryInit::Cached(Some(bytes), part),
                CacheLoad::InPlace(part) => EntryInit::Cached(None, part),
                CacheLoad::Failed(e) => EntryInit::FailedCache(e),
                CacheLoad::Miss => EntryInit::Miss(job.clone()),
            }
        };
        entries.push(Entry {
            fname: Some(obj_name),
            key: Some(ckey),
            job: Some(job),
            fault_id: format!("plaincall:{fname}"),
            wrapper: None,
            fallback: Some((5, fname.clone())),
            warn_label: Some(format!("plaincall fallback: {fname}")),
            init,
        });
    }
    ec.process(entries, false)?;
    }
    if timing { eprintln!("timing codegen helper-instances+consts+cl_new+plaincall: {:.3}s", t_sec.elapsed().as_secs_f64()); }

    // Synthetic pure definitions (batch 2): one object per
    // recorded `__cl_bits_*` / `__cl_i128/u128_*` use. A
    // failure is a frontend bug, not an honest fallback.
    let t_sec = std::time::Instant::now();
    let pure_names: Vec<String> = ec.global.pure_ops.iter().cloned().collect();
    let mut entries: Vec<Entry> = Vec::new();
    for name in &pure_names {
        let obj_name = format!("model_pure_{}.o", safe_name(name));
        let key = format!(
            "{:016x}",
            crate::hash::fast_hash_str(&format!("pure|{}|{name}", cache_version_tag()))
        );
        let job = Job {
            kind: JobKind::Pure { name: name.clone() },
            stack: STACK_SIZE,
            retry_stack_max: 0,
            fault_salt: 0,
        };
        let init = match cache_load(&mut ec.index, &cache_dir, out_dir, &key, &obj_name)? {
            CacheLoad::Hit(bytes, part) => EntryInit::Cached(Some(bytes), part),
            CacheLoad::InPlace(part) => EntryInit::Cached(None, part),
            CacheLoad::Failed(e) => EntryInit::FailedCache(e),
            CacheLoad::Miss => EntryInit::Miss(job.clone()),
        };
        entries.push(Entry {
            fname: Some(obj_name),
            key: Some(key),
            job: Some(job),
            fault_id: format!("pure:{name}"),
            wrapper: None,
            fallback: None,
            warn_label: Some(format!("pure function failed: {name}")),
            init,
        });
    }
    ec.process(entries, false)?;
    for name in &pure_names {
        let obj_name = format!("model_pure_{}.o", safe_name(name));
        if !ec.expected_objects.contains(&obj_name) {
            return Err(format!("synthetic pure function {name} failed to compile"));
        }
    }
    if timing { eprintln!("timing codegen pure: {:.3}s", t_sec.elapsed().as_secs_f64()); }
    // Shut the pool down before returning (workers hold
    // parsed models; join explicitly rather than at drop
    // of the whole context).
    drop(ec.pool.take());
    if let Ok(rd) = std::fs::read_dir(out_dir) {
        for e in rd.flatten() {
            let name = e.file_name().to_string_lossy().to_string();
            if name.starts_with("model_") && name.ends_with(".o") && !ec.expected_objects.contains(&name) {
                if std::fs::remove_file(e.path()).is_ok() {
                    ec.objects_changed = true;
                }
            }
        }
    }
    // Same-code/different-message faults would map to the
    // wrong panic message; auto-salt the colliding entries
    // (see alloc_fault / resolve_fault_collisions).
    ec.resolve_fault_collisions()?;
    ec.index.save(&cache_dir, &ec.expected_objects);
    ec.index.resident_stash(&cache_dir);
    Ok((ec.global, ec.objects_changed))
}

fn compile_action(
    module: &mut ObjectModule,
    shared: &mut Shared,
    comp: &ComponentDef,
    action: &ActionDef,
    fctx: &mut FunctionBuilderContext,
) -> Result<(), String> {
    let fname = format!("__cl_{}_{}", comp.name, action.name);
    compile_action_named(module, shared, comp, action, fctx, &fname, false)
}

fn compile_action_named(
    module: &mut ObjectModule,
    shared: &mut Shared,
    comp: &ComponentDef,
    action: &ActionDef,
    fctx: &mut FunctionBuilderContext,
    fname: &str,
    plain_abi: bool,
) -> Result<(), String> {
    let fname = fname.to_string();
    let has_out = !plain_abi || !action.ret.is_unit();
    let mut params: Vec<Type> = Vec::new();
    params.push(types::I64); // self_ptr
    for _ in &action.args {
        params.push(types::I64); // arg pointers
    }
    if has_out {
        params.push(types::I64); // out_ptr
    }
    params.push(types::I64); // desc
    let sig = sysv_sig(&params, &[types::I32]);
    let fid = module
        .declare_function(&fname, Linkage::Export, &sig)
        .map_err(|e| format!("declare {fname}: {e}"))?;
    shared.local_decls.push((fid.as_u32(), fname.clone()));

    let mut ctx = module.make_context();
    ctx.func.signature = sig.clone();
    ctx.func.name = cranelift_codegen::ir::UserFuncName::user(0, fid.as_u32());
    let mut builder = FunctionBuilder::new(&mut ctx.func, fctx);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    let entry_params = builder.block_params(entry).to_vec();
    let self_ptr = entry_params[0];
    let mut arg_ptrs = Vec::new();
    for i in 0..action.args.len() {
        arg_ptrs.push(entry_params[1 + i]);
    }
    let mut next_param = 1 + action.args.len();
    let out_ptr = if has_out {
        let v = entry_params[next_param];
        next_param += 1;
        v
    } else {
        builder.ins().iconst(types::I64, 0)
    };
    let desc = entry_params[next_param];
    let stack_slot = builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        stack_size() as u32,
        4,
    ));
    let max_locals = stack_size() / LOCAL_STRIDE;
    let mut local_addrs = Vec::with_capacity(max_locals);
    for i in 0..max_locals {
        local_addrs.push(
            builder
                .ins()
                .stack_addr(types::I64, stack_slot, (i * LOCAL_STRIDE) as i32),
        );
    }
    let mut const_values: FastMap<String, i128> = FastMap::default();
    let mut const_types: FastMap<String, Ty> = FastMap::default();
    for (name, ty, value) in &comp.const_args {
        const_values.insert(name.clone(), *value);
        const_types.insert(name.clone(), ty.clone());
    }
    let mut state = State {
        comp_name: comp.name.clone(),
        module_path: comp.module_path.clone(),
        action_name: action.name.clone(),
        self_ptr,
        out_ptr,
        desc,
        ret_ty: action.ret.clone(),
        local_addrs,
        next_local_idx: 0,
        peak_local_idx: 0,
        dest_hint: None,
        scopes: vec![FastMap::default()],
        blocks: vec![entry],
        terminated: false,
        const_values,
        const_types,
        pattern_consts: FastSet::default(),
        const_scope: ConstScope::default(),
        name_map: shared
            .model
            .module_maps
            .get(&comp.module_path)
            .cloned()
            .unwrap_or_else(|| std::rc::Rc::new(FastMap::default())),
        const_module_path: comp.module_path.clone(),
        type_subst: comp.type_args.iter().cloned().collect(),
        local_aliases: FastMap::default(),
        impl_type: None,
        drain_iters: vec![FastMap::default()],
        inner_fns: vec![FastMap::default()],
        loops: Vec::new(),
        temp_guards: Vec::new(),
        scope_guards: vec![Vec::new()],
    };
    crate::types::set_name_map(state.name_map.clone());
    state.bind(
        "self".to_string(),
        Local {
            ty: Ty::Struct(comp.name.clone()),
            addr: self_ptr,
        },
    );
    // Actions: alias arg ptrs (shim passes addr of its own
    // copy; compiled callers pass temps). Copying mutated
    // action params segfaulted Nova tick 0 — cause not yet
    // isolated; helpers (the log2_pow2 const-slot bug) copy.
    for ((aname, aty), aptr) in action.args.iter().zip(arg_ptrs.iter()) {
        state.bind(aname.clone(), Local { ty: aty.clone(), addr: *aptr });
    }

    if !action.ret.is_unit() {
        state.dest_hint = Some((action.ret.clone(), out_ptr));
    }
    let body_val = lower_block(
        &mut builder,
        module,
        shared,
        &mut state,
        &action.body,
        Some(&action.ret),
    )?;
    state.dest_hint = None;
    if !state.terminated {
        if !action.ret.is_unit() {
            store_value_state(
                &mut builder,
                module,
                shared,
                &mut state,
                &body_val,
                out_ptr,
            )?;
        }
        let zero = builder.ins().iconst(types::I32, 0);
        builder.ins().return_(&[zero]);
        state.terminated = true;
    }
    for b in &state.blocks {
        builder.seal_block(*b);
    }
    builder.finalize(module.target_config());
    if !capture_fn(&fname, &ctx.func, shared) {
        if let Err(e) = module.define_function(fid, &mut ctx) {
            return Err(format!("define {fname}: {e:?}\n--- IR ---\n{}", ctx.func));
        }
    }
    Ok(())
}
