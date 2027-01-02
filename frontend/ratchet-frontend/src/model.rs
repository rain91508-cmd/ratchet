#![allow(dead_code)]

use crate::layouts::rust_type;
use serde::{Deserialize, Serialize};
use syn::spanned::Spanned;
use crate::types::{eval_const_int, eval_const_int_typed, resolve_type_with_generics, ArrayLen, GenericStructInfo, Ty};
use crate::hash::{FastMap, FastSet};
pub use crate::parse_cache::{BodyEntry, BodyInfo, BodyKey};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FieldClass {
    State,
    Next,
    Pending,
    Caller,
    Probe,
    Ghost,
    Plain,
}

/// Definition site in model source (absolute parsed path +
/// 1-based line), for KDB source locations. Struct member
/// leaves point at the member definition, not the instance
/// field (mirrors ratchet::SourceLoc).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SrcLoc {
    pub file: String,
    pub line: u32,
}

impl SrcLoc {
    pub fn at(file: &str, span: proc_macro2::Span) -> Option<SrcLoc> {
        let line = span.start().line as u32;
        if line == 0 || file.is_empty() {
            None
        } else {
            Some(SrcLoc { file: file.to_string(), line })
        }
    }
}

#[derive(Clone, Debug)]
pub struct FieldDef {
    pub name: String,
    pub ty: Ty,
    pub class: FieldClass,
    pub probe_expr: Option<syn::Expr>,
    pub probe_target: Option<syn::Expr>,
    pub probe_state: bool,
    pub probe_default: Option<syn::Expr>,
    pub loc: Option<SrcLoc>,
}

#[derive(Clone, Debug)]
pub struct StructDef {
    pub name: String,
    pub is_component: bool,
    /// `#[derive(ClTrace)]` present (batch 10c trace
    /// tables: derived structs flatten, others trace
    /// as one opaque leaf).
    pub cl_trace: bool,
    /// `#[derive(Default)]` present: `Type::default()` in
    /// checked code lowers to the derived field defaults.
    pub derive_default: bool,
    pub fields: Vec<FieldDef>,
    pub rust_name: String,
    pub rust_path: String,
    pub is_generic: bool,
    pub generics: syn::Generics,
    pub type_params: Vec<String>,
    pub const_params: Vec<String>,
    pub loc: Option<SrcLoc>,
}

#[derive(Clone, Debug)]
pub struct EnumDef {
    pub name: String,
    /// `#[derive(ClTrace)]` present (batch 10c).
    pub cl_trace: bool,
    /// `#[derive(Default)]` present, with the
    /// `#[default]` variant name when marked.
    pub derive_default: bool,
    pub default_variant: Option<String>,
    pub variants: Vec<String>,
    /// Discriminant per variant (parallel to `variants`):
    /// explicit value evaluated, else previous + 1. `None`
    /// when the explicit expression does not evaluate —
    /// canonical layout then reports the enum uncovered
    /// (the canonical tag is the discriminant, batch 4b).
    pub discriminants: Vec<Option<i128>>,
    pub variant_fields: BTreeMap<String, Vec<Ty>>,
    pub variant_named: BTreeMap<String, bool>,
    pub variant_field_names: BTreeMap<String, Vec<String>>,
    pub rust_path: String,
    pub is_generic: bool,
    pub type_params: Vec<String>,
    /// Const generic parameters (name, type) in declaration
    /// order: per-instantiation plain-method specialization
    /// binds these from the collected enum instantiation.
    pub const_params: Vec<(String, Ty)>,
    /// Syntactic variant field types, parallel to
    /// `variant_fields`: `Ty` erases
    /// `CompHandle<Alias<C, G, H>>` arguments, which payload
    /// specialization at a concrete enum instantiation needs.
    pub variant_field_tys_syn: BTreeMap<String, Vec<syn::Type>>,
    pub loc: Option<SrcLoc>,
    pub variant_locs: BTreeMap<String, Option<SrcLoc>>,
    pub variant_field_locs: BTreeMap<String, Vec<Option<SrcLoc>>>,
}

#[derive(Clone, Debug)]
pub struct ConstDef {
    pub name: String,
    pub ty: Ty,
    pub value: i128,
    /// False when the initializer did not evaluate in the
    /// frontend's const evaluator (`value` is then a 0
    /// placeholder): pattern matching against it must fall
    /// back honestly instead of matching 0.
    pub value_known: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ActionKind {
    Callee,
    Once,
    Commit,
    Latency,
    Probe,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SelfKind {
    Ref,
    MutRef,
    Value,
    None,
}

#[derive(Clone, Debug)]
pub struct ActionDef {
    pub name: String,
    pub kind: ActionKind,
    pub self_kind: SelfKind,
    pub args: Vec<(String, Ty)>,
    pub ret: Ty,
    pub body: syn::Block,
    /// Lazy body (header/body split): when present, `body`
    /// may be an empty placeholder and the real body is
    /// materialized from here on codegen cache miss.
    pub body_info: Option<BodyInfo>,
    pub vis: syn::Visibility,
    pub sig: syn::Signature,
    pub line: usize,
    pub col: usize,
    pub file: Option<String>,
    /// `#[callee(rdy = expr)]` guard expression, when declared
    /// (batch 5b: frontend owns summary derivation and
    /// derived-`rdy` compilation).
    pub guard: Option<syn::Expr>,
    /// Derived body summary (§4), from ratchet-derive's
    /// Deriver over the materialized body. Helper calls stay
    /// unresolved descriptor paths; resolution happens at
    /// rdy/Sim emission from current helper bodies.
    pub summary: ratchet_derive::DerivedSummary,
    /// Derived guard summary (empty when no guard; latency
    /// carries the synthetic state-field read).
    pub guard_summary: ratchet_derive::DerivedSummary,
    /// Declared visibility: `bypass` / `pipe` (latency: pipe).
    pub callee_vis: Option<String>,
    pub family: bool,
    /// `#[latency(N, pipelined|multicycle)]` contract.
    pub latency: Option<(u32, String)>,
    /// Summary derivation error, when the Deriver rejected
    /// the body/guard (the stub derive expansion reports the
    /// same error; summaries are then default/empty).
    pub summary_error: Option<String>,
}

#[derive(Clone)]
pub struct ComponentDef {
    pub name: String,
    pub module_path: Vec<String>,
    pub rust_path: String,
    pub fields: Vec<FieldDef>,
    pub actions: Vec<ActionDef>,
    pub synth: bool,
    pub rust_name: String,
    pub is_generic: bool,
    pub generics: syn::Generics,
    pub type_params: Vec<String>,
    pub const_params: Vec<String>,
    pub const_param_types: Vec<(String, Ty)>,
    pub const_args: Vec<(String, Ty, i128)>,
    pub type_args: Vec<(String, Ty)>,
    /// Every method in the cl_impl with its kind string
    /// (callee/once/commit/latency/pure), for summary
    /// re-derivation when a body changes under resident reuse.
    pub method_kinds: Vec<(String, String)>,
    /// Structured registration metadata (batch 5b/5c):
    /// field table, caller fields, probes, hooks, synth,
    /// interfaces — derived by ratchet-derive from the
    /// component struct item, cloned into specialized
    /// instantiations (field types there come from the
    /// substituted `fields`). `None` with
    /// `registration_error` set when derivation failed.
    pub registration: Option<ratchet_derive::ComponentRegistration>,
    pub registration_error: Option<String>,
    pub loc: Option<SrcLoc>,
}

#[derive(Clone, Debug)]
pub struct PlainMethodDef {
    pub comp: String,
    /// Base owner name when `comp` is a mangled
    /// instantiation (generic enum methods specialized per
    /// collected instantiation); equals `comp` otherwise.
    pub base_comp: String,
    /// Concrete generic arguments of the instantiation this
    /// method was specialized for (empty for unspecialized).
    pub const_args: Vec<(String, Ty, i128)>,
    pub type_args: Vec<(String, Ty)>,
    pub name: String,
    pub self_kind: SelfKind,
    pub args: Vec<(String, Ty)>,
    pub ret: Ty,
    pub body: syn::Block,
    pub body_info: Option<BodyInfo>,
    pub vis: syn::Visibility,
    pub sig: syn::Signature,
    pub line: usize,
    pub col: usize,
    pub file: Option<String>,
}

#[derive(Clone, Debug)]
pub struct HelperDef {
    pub name: String,
    pub module: Option<String>,
    pub args: Vec<(String, Ty)>,
    pub ret: Ty,
    /// Syntactic arg/return types: `Ty` erases
    /// `CompHandle<Comp<NUM_SETS, ..>>` generic arguments,
    /// which const-generic inference at a call site needs
    /// (actual handle carries the mangled specialization).
    pub arg_tys_syn: Vec<syn::Type>,
    pub ret_ty_syn: Option<syn::Type>,
    pub is_generic: bool,
    pub generic_order: Vec<(bool, String)>,
    pub const_param_types: Vec<(String, Ty)>,
    pub body: Option<syn::Block>,
    pub body_info: Option<BodyInfo>,
    pub line: usize,
    pub col: usize,
    pub is_pure: bool,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HelperInstance {
    pub wrapper_name: String,
    pub module: Option<String>,
    pub name: String,
    pub turbofish: Vec<String>,
    pub args: Vec<(String, Ty)>,
    pub ret: Ty,
    pub type_args: Vec<(String, Ty)>,
    pub const_args: Vec<(String, Ty, i128)>,
}

#[derive(Clone, Debug)]
pub struct Instantiation {
    pub comp_name: String,
    pub type_args: Vec<Ty>,
    pub const_args: Vec<(String, Ty, i128)>,
    pub mangled: String,
}

/// A concrete instantiation of a generic enum, collected
/// from concrete struct/component fields (same walk as
/// component instantiations). Plain methods of the enum are
/// specialized per instantiation: the unspecialized body
/// cannot resolve payload handles that depend on the const
/// arguments (`L1CPredHandle<C,G,H>::perf` borrowing
/// `CompHandle<GshL1T<C,G,H>>`).
#[derive(Clone, Debug)]
pub struct EnumInstantiation {
    pub base: String,
    pub type_args: Vec<Ty>,
    pub const_args: Vec<(String, Ty, i128)>,
    pub mangled: String,
}

/// Mangled name for a generic-enum instantiation, matching
/// component instantiation mangling (type-arg keys, then
/// const values, `__`-joined).
pub fn enum_inst_mangled(base: &str, type_args: &[Ty], const_vals: &[i128]) -> String {
    let mut parts: Vec<String> = type_args.iter().map(|t| t.key()).collect();
    for v in const_vals {
        parts.push(v.to_string());
    }
    if parts.is_empty() {
        base.to_string()
    } else {
        format!("{}__{}", base, parts.join("__"))
    }
}

/// A type alias definition with its defining module, so alias
/// instantiations can be expanded with exact generic arguments
/// instead of relying on coincidentally matching defaults.
/// `ambiguous` is set when the same alias name is defined in
/// more than one module; expansion then refuses (honest fallback).
#[derive(Clone, Debug)]
pub struct AliasDef {
    pub name: String,
    pub module_path: Vec<String>,
    pub rust_path: String,
    pub target_name: String,
    pub params: Vec<(bool, String)>,
    pub ambiguous: bool,
}

/// A concrete instantiation of a generic (non-component) struct,
/// recorded during specialization with exact generic arguments.
#[derive(Clone, Debug)]
pub struct StructInstantiation {
    pub base: String,
    pub mangled: String,
    pub type_args: Vec<Ty>,
    pub const_args: Vec<i128>,
}

pub struct Model {
    pub structs: BTreeMap<String, StructDef>,
    pub enums: BTreeMap<String, EnumDef>,
    pub consts: BTreeMap<String, ConstDef>,
    /// Every const definition by exact defining module,
    /// including identical duplicates that share the bare
    /// `consts` key. Pattern resolution is module-scoped:
    /// a bare name only denotes a const when the current
    /// module defines or imports it, so resolution needs
    /// the per-module definition, not the bare key.
    pub consts_by_module: BTreeMap<(Vec<String>, String), ConstDef>,
    pub const_paths: BTreeMap<String, String>,
    /// Defining module per `consts` key (batch 6: const
    /// initializer lowering resolves names in that module).
    pub const_modules: BTreeMap<String, Vec<String>>,
    pub components: BTreeMap<String, ComponentDef>,
    pub instantiations: Vec<Instantiation>,
    pub enum_instantiations: Vec<EnumInstantiation>,
    pub payload_struct_items: Vec<syn::ItemStruct>,
    pub payload_enum_items: Vec<syn::ItemEnum>,
    pub component_struct_items: Vec<syn::ItemStruct>,
    pub const_items: Vec<(String, syn::ItemConst)>,
    pub type_items: Vec<syn::ItemType>,
    pub plain_fns: Vec<String>,
    pub inline_mods: Vec<syn::ItemMod>,
    pub helper_fns: BTreeMap<String, HelperDef>,
    pub helper_overloads: BTreeMap<String, Vec<HelperDef>>,
    pub module_items: Vec<(Vec<String>, syn::Item)>,
    /// Source file index (into source_files) per module item.
    pub item_files: Vec<u32>,
    pub module_maps: FastMap<Vec<String>, std::rc::Rc<FastMap<String, String>>>,
    pub pure_paths: FastSet<Vec<String>>,
    pub generic_structs: BTreeMap<String, GenericStructInfo>,
    pub type_aliases: FastMap<String, String>,
    pub alias_defs: BTreeMap<String, AliasDef>,
    pub generic_plain_methods: BTreeMap<(String, String), PlainMethodDef>,
    pub struct_instantiations: Vec<StructInstantiation>,
    pub spec_fns: Vec<syn::ItemFn>,
    pub interface_traits: Vec<syn::ItemTrait>,
    pub plain_traits: Vec<syn::ItemTrait>,
    pub inherent_impls: Vec<syn::ItemImpl>,
    pub trait_impls: Vec<syn::ItemImpl>,
    /// Owners (bare type name) with a hand-written
    /// `impl Default` visible in the source. Checked code
    /// must refuse `Type::default()` for these by name:
    /// only the derived plain-data default is lowered.
    pub handwritten_default_owners: BTreeSet<String>,
    /// Owners with an inherent zero-argument `fn default()`
    /// (which shadows the trait method at `Type::default()`
    /// call sites), and the subset declared `#[cl_pure]`
    /// (compiled as a pure helper; the rest refuse by name
    /// in checked code).
    pub inherent_default_owners: BTreeSet<String>,
    pub pure_inherent_default_owners: BTreeSet<String>,
    pub cl_impls: Vec<syn::ItemImpl>,
    pub plain_methods: BTreeMap<(String, String), PlainMethodDef>,
    pub assoc_consts: BTreeMap<(String, String), (Ty, syn::Expr)>,
    pub skipped: Vec<String>,
    /// Body hashes by fn identity, for stub signature
    /// (header items have blank bodies).
    pub body_hashes: FastMap<BodyKey, Vec<(String, u64)>>,
    /// Lazy bodies by fn identity, retained so stub
    /// rendering can materialize bodies per module on
    /// module-cache miss instead of re-parsing fully.
    pub bodies: FastMap<BodyKey, Vec<BodyEntry>>,
    /// True when module_items are header-only (fn bodies
    /// blanked); stub rendering materializes per module.
    pub lazy_bodies: bool,
    /// A lazy body lookup was ambiguous; caller should
    /// re-parse without the fragment cache.
    pub body_lookup_failed: bool,
    pub source_hash: u64,
    /// Hash of header sources only (fn bodies blanked;
    /// full source for files without a fragment). Equal
    /// header_hash + equal instantiations => layouts and
    /// dep-ctx are identical, which the resident session
    /// memoizes across body-only edits.
    pub header_hash: u64,
    /// Hash of the foreign ratchet-stdlib helpers source
    /// folded into helper_fns during model build (0 when
    /// none found). Not covered by header_hash; resident
    /// model reuse and the dep-ctx cache key include it.
    pub foreign_hash: u64,
    pub source_files: Vec<(String, u64)>,
}

fn attr_tokens(attr: &syn::Attribute) -> proc_macro2::TokenStream {
    match &attr.meta {
        syn::Meta::List(l) => l.tokens.clone(),
        _ => proc_macro2::TokenStream::new(),
    }
}

fn has_attr(attrs: &[syn::Attribute], name: &str) -> bool {
    attrs
        .iter()
        .any(|a| a.path().segments.last().map(|s| s.ident == name).unwrap_or(false))
}

/// `#[derive(.., ClTrace, ..)]` present (batch 10c).
fn has_cl_trace_derive(attrs: &[syn::Attribute]) -> bool {
    has_derive(attrs, "ClTrace")
}

/// `#[derive(.., <name>, ..)]` present.
fn has_derive(attrs: &[syn::Attribute], name: &str) -> bool {
    attrs.iter().any(|a| {
        a.path().is_ident("derive")
            && a.parse_args_with(
                syn::punctuated::Punctuated::<syn::Path, syn::Token![,]>::parse_terminated,
            )
            .map(|paths| {
                paths.iter().any(|p| {
                    p.segments
                        .last()
                        .map(|seg| seg.ident == name)
                        .unwrap_or(false)
                })
            })
            .unwrap_or(false)
    })
}

fn is_cfg_test(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| {
        if !a.path().is_ident("cfg") {
            return false;
        }
        let syn::Meta::List(l) = &a.meta else { return false; };
        let text = l.tokens.to_string();
        text.contains("test")
    })
}

fn type_name(ty: &syn::Type) -> Option<String> {
    match ty {
        syn::Type::Path(tp) => tp.path.segments.last().map(|s| s.ident.to_string()),
        _ => None,
    }
}

fn field_class(attrs: &[syn::Attribute]) -> FieldClass {
    for a in attrs {
        if a.path().is_ident("state") {
            return FieldClass::State;
        }
        if a.path().is_ident("next") {
            return FieldClass::Next;
        }
        if a.path().is_ident("pending") {
            return FieldClass::Pending;
        }
        if a.path().is_ident("caller") {
            return FieldClass::Caller;
        }
        if a.path().is_ident("probe") {
            return FieldClass::Probe;
        }
        if a.path().is_ident("ghost") {
            return FieldClass::Ghost;
        }
    }
    FieldClass::Plain
}

fn parse_action_kind(attrs: &[syn::Attribute]) -> Option<ActionKind> {
    for a in attrs {
        if a.path().is_ident("callee") {
            return Some(ActionKind::Callee);
        }
        if a.path().is_ident("once") {
            return Some(ActionKind::Once);
        }
        if a.path().is_ident("commit") {
            return Some(ActionKind::Commit);
        }
        if a.path().is_ident("latency") {
            return Some(ActionKind::Latency);
        }
    }
    None
}

/// True when a field type spells a probe runtime type
/// (`Probe`/`ProbeState`/`ProbeVal`) anywhere inside it.
fn type_mentions_probe(ty: &syn::Type) -> bool {
    fn walk(ts: proc_macro2::TokenStream) -> bool {
        ts.into_iter().any(|tt| match tt {
            proc_macro2::TokenTree::Ident(id) => {
                matches!(id.to_string().as_str(), "Probe" | "ProbeState" | "ProbeVal")
            }
            proc_macro2::TokenTree::Group(g) => walk(g.stream()),
            _ => false,
        })
    }
    walk(quote::ToTokens::to_token_stream(ty))
}

fn parse_probe_attrs(
    attrs: &[syn::Attribute],
) -> (
    Option<syn::Expr>,
    Option<syn::Expr>,
    bool,
    Option<syn::Expr>,
) {
    let mut expr = None;
    let mut target = None;
    let mut state = false;
    let mut default = None;
    for a in attrs {
        if !a.path().is_ident("probe") {
            continue;
        }
        let _ = a.parse_nested_meta(|m| {
            if m.path.is_ident("expr") {
                expr = Some(m.value()?.parse()?);
            } else if m.path.is_ident("target") {
                target = Some(m.value()?.parse()?);
            } else if m.path.is_ident("state") {
                state = true;
            } else if m.path.is_ident("default") {
                default = Some(m.value()?.parse()?);
            } else if m.path.is_ident("rw") || m.path.is_ident("layer") {
                if m.input.peek(syn::Token![=]) {
                    let _ = m.value()?.parse::<syn::Expr>();
                }
            }
            Ok(())
        });
    }
    (expr, target, state, default)
}
fn parse_self_kind(sig: &syn::Signature) -> SelfKind {
    match sig.inputs.first() {
        Some(syn::FnArg::Receiver(r)) => {
            if r.reference.is_some() {
                if r.mutability.is_some() {
                    SelfKind::MutRef
                } else {
                    SelfKind::Ref
                }
            } else {
                SelfKind::Value
            }
        }
        _ => SelfKind::None,
    }
}

fn generic_params(g: &syn::Generics) -> (Vec<String>, Vec<String>) {
    let mut tps = Vec::new();
    let mut cps = Vec::new();
    for p in &g.params {
        match p {
            syn::GenericParam::Type(t) => tps.push(t.ident.to_string()),
            syn::GenericParam::Const(c) => cps.push(c.ident.to_string()),
            _ => {}
        }
    }
    (tps, cps)
}

fn rust_name_for(name: &str, g: &syn::Generics) -> String {
    let args: Vec<String> = g
        .params
        .iter()
        .filter_map(|p| match p {
            syn::GenericParam::Type(t) => Some(t.ident.to_string()),
            syn::GenericParam::Const(c) => Some(c.ident.to_string()),
            _ => None,
        })
        .collect();
    if args.is_empty() {
        name.to_string()
    } else {
        format!("{name}<{}>", args.join(", "))
    }
}

fn parse_args(
    sig: &syn::Signature,
    consts: &FastMap<String, i128>,
    structs: &FastSet<String>,
    enums: &FastSet<String>,
    self_ty: &str,
    type_params: &FastSet<String>,
    const_params: &FastSet<String>,
    generic_structs: &BTreeMap<String, GenericStructInfo>,
) -> Result<Vec<(String, Ty)>, String> {
    let mut out = Vec::new();
    for input in &sig.inputs {
        match input {
            syn::FnArg::Receiver(_) => {}
            syn::FnArg::Typed(pt) => {
                let name = match &*pt.pat {
                    syn::Pat::Ident(pi) => pi.ident.to_string(),
                    _ => return Err("non-ident action argument pattern".to_string()),
                };
                let ty = resolve_type_with_generics(
                    &pt.ty,
                    consts,
                    structs,
                    enums,
                    Some(self_ty),
                    type_params,
                    const_params,
                    generic_structs,
                )?;
                out.push((name, ty));
            }
        }
    }
    Ok(out)
}

fn parse_ret(
    sig: &syn::Signature,
    consts: &FastMap<String, i128>,
    structs: &FastSet<String>,
    enums: &FastSet<String>,
    self_ty: &str,
    type_params: &FastSet<String>,
    const_params: &FastSet<String>,
    generic_structs: &BTreeMap<String, GenericStructInfo>,
) -> Result<Ty, String> {
    match &sig.output {
        syn::ReturnType::Default => Ok(Ty::Unit),
        syn::ReturnType::Type(_, t) => resolve_type_with_generics(
            t,
            consts,
            structs,
            enums,
            Some(self_ty),
            type_params,
            const_params,
            generic_structs,
        ),
    }
}

pub fn ty_has_param(ty: &Ty) -> bool {
    match ty {
        Ty::Param(_) => true,
        Ty::Array(e, len) => ty_has_param(e) || matches!(len, ArrayLen::Param(_)),
        Ty::Slice(e) | Ty::Vec(e) | Ty::Option(e) | Ty::Pending(e) | Ty::Next(e)
        | Ty::Poison(e) | Ty::Probe(e) | Ty::ProbeState(e) | Ty::ProbeVal(e) | Ty::Box(e) | Ty::VecDeque(e) | Ty::Ref(e)
        | Ty::RefMut(e) => ty_has_param(e),
        Ty::PendingBatch(e, len) => ty_has_param(e) || matches!(len, ArrayLen::Param(_)),
        Ty::Bits(len) => matches!(len, ArrayLen::Param(_)),
        Ty::Tuple(ts) => ts.iter().any(ty_has_param),
        Ty::StructInst(_, ts, cs) => {
            ts.iter().any(ty_has_param) || cs.iter().any(|c| matches!(c, ArrayLen::Param(_)))
        }
        Ty::EnumInst(_, ts, cs) => ts.iter().any(ty_has_param) || cs.iter().any(|c| matches!(c, ArrayLen::Param(_))),
        Ty::Caller(a, r) | Ty::LatencyCaller(a, r) => ty_has_param(a) || ty_has_param(r),
        Ty::HashMap(k, v) => ty_has_param(k) || ty_has_param(v),
        Ty::Result(a, b) => ty_has_param(a) || ty_has_param(b),
        _ => false,
    }
}

struct InstCollector<'a> {
    structs: FastMap<String, (&'a Vec<String>, &'a syn::ItemStruct)>,
    enums: FastMap<String, (&'a Vec<String>, &'a syn::ItemEnum)>,
    components: &'a BTreeMap<String, ComponentDef>,
    module_maps: &'a FastMap<Vec<String>, std::rc::Rc<FastMap<String, String>>>,
    const_vals: &'a FastMap<String, i128>,
    struct_names: &'a FastSet<String>,
    enum_names: &'a FastSet<String>,
    generic_structs: &'a BTreeMap<String, GenericStructInfo>,
    alias_defs: &'a BTreeMap<String, AliasDef>,
    instantiations: Vec<Instantiation>,
    enum_instantiations: Vec<EnumInstantiation>,
    seen: FastSet<String>,
    visited: FastSet<String>,
}

impl<'a> InstCollector<'a> {
    fn resolve_key(&self, path: &[String], name: &str) -> Option<String> {
        if let Some(m) = self.module_maps.get(path) {
            if let Some(k) = m.get(name) {
                if self.structs.contains_key(k) {
                    return Some(k.clone());
                }
            }
        }
        if self.structs.contains_key(name) {
            return Some(name.to_string());
        }
        let mut found = None;
        for k in self.structs.keys() {
            if k.ends_with(&format!("::{name}")) {
                if found.is_some() {
                    return None;
                }
                found = Some(k.clone());
            }
        }
        found
    }

    /// Run `f` with const_env as the const overlay over
    /// const_vals (see types::const_lookup). Cloning the
    /// whole const map per resolve was the collect phase's
    /// main cost.
    fn with_const_overlay<R>(
        &self,
        const_env: &FastMap<String, i128>,
        f: impl FnOnce(&FastMap<String, i128>) -> R,
    ) -> R {
        if const_env.is_empty() {
            return f(self.const_vals);
        }
        crate::types::set_const_overlay(Some(std::rc::Rc::new(const_env.clone())));
        let r = f(self.const_vals);
        crate::types::set_const_overlay(None);
        r
    }

    fn resolve_type_arg(
        &self,
        t: &syn::Type,
        type_env: &FastMap<String, Ty>,
        const_env: &FastMap<String, i128>,
        current_type_params: &FastSet<String>,
    ) -> Option<Ty> {
        let ty = self.with_const_overlay(const_env, |consts| {
            resolve_type_with_generics(
            t,
            consts,
            self.struct_names,
            self.enum_names,
            None,
            current_type_params,
            &FastSet::default(),
            self.generic_structs,
            )
        })
        .ok()?;
        let ty = subst_ty(&ty, type_env, const_env);
        if ty_has_param(&ty) {
            return None;
        }
        Some(ty)
    }

    fn resolve_const_arg(
        &self,
        e: &syn::Expr,
        const_env: &FastMap<String, i128>,
    ) -> Option<i128> {
        self.with_const_overlay(const_env, |consts| eval_const_int(e, consts).ok())
    }

    fn resolve_args(
        &self,
        seg: &syn::PathSegment,
        generics: &syn::Generics,
        type_env: &FastMap<String, Ty>,
        const_env: &FastMap<String, i128>,
        current_type_params: &FastSet<String>,
        path: &[String],
        def_path: &[String],
    ) -> Option<(Vec<Ty>, Vec<i128>)> {
        // Provided arguments resolve in the module where the
        // type text appears (bare const names may be
        // ambiguous globally: Nova RESPONSE_BUFFER_DEPTH is
        // params::=4 vs lsq_v2::config::=16); parameter
        // defaults resolve in the defining module.
        set_module_map(self.module_maps, path);
        let provided: Vec<&syn::GenericArgument> = match &seg.arguments {
            syn::PathArguments::None => Vec::new(),
            syn::PathArguments::AngleBracketed(ab) => ab.args.iter().collect(),
            _ => return None,
        };
        let params: Vec<&syn::GenericParam> = generics.params.iter().collect();
        if provided.len() > params.len() {
            return None;
        }
        let mut type_args = Vec::new();
        let mut const_args = Vec::new();
        for (i, p) in params.iter().enumerate() {
            match p {
                syn::GenericParam::Type(tp) => {
                    let ty = if let Some(arg) = provided.get(i) {
                        match arg {
                            syn::GenericArgument::Type(t) => self.resolve_type_arg(
                                t,
                                type_env,
                                const_env,
                                current_type_params,
                            )?,
                            _ => return None,
                        }
                    } else if let Some(def) = &tp.default {
                        set_module_map(self.module_maps, def_path);
                        let r = self.resolve_type_arg(def, type_env, const_env, current_type_params);
                        set_module_map(self.module_maps, path);
                        r?
                    } else {
                        return None;
                    };
                    type_args.push(ty);
                }
                syn::GenericParam::Const(cp) => {
                    let v = if let Some(arg) = provided.get(i) {
                        match arg {
                            syn::GenericArgument::Const(e) => self.resolve_const_arg(e, const_env)?,
                            syn::GenericArgument::Type(syn::Type::Path(tp))
                                if tp.qself.is_none() && tp.path.segments.len() == 1 =>
                            {
                                let name = tp.path.segments[0].ident.to_string();
                                self.with_const_overlay(const_env, |consts| {
                                    crate::types::const_lookup(
                                        consts,
                                        &crate::types::resolve_name(&name),
                                    )
                                    .or_else(|| crate::types::const_lookup(consts, &name))
                                    .or_else(|| {
                                        // Unique qualified key with
                                        // this last segment.
                                        let suffix = format!("::{name}");
                                        let mut found = None;
                                        for (k, v) in consts {
                                            if k.ends_with(&suffix) {
                                                if found.is_some() {
                                                    return None;
                                                }
                                                found = Some(*v);
                                            }
                                        }
                                        found
                                    })
                                })?
                            }
                            _ => return None,
                        }
                    } else if let Some(def) = &cp.default {
                        set_module_map(self.module_maps, def_path);
                        let r = self.resolve_const_arg(def, const_env);
                        set_module_map(self.module_maps, path);
                        r?
                    } else {
                        return None;
                    };
                    const_args.push(v);
                }
                _ => return None,
            }
        }
        Some((type_args, const_args))
    }

    fn visit_struct(
        &mut self,
        key: &str,
        type_env: FastMap<String, Ty>,
        const_env: FastMap<String, i128>,
    ) {
        let Some((path, item)) = self.structs.get(key).copied() else {
            return;
        };
        let path = path.clone();
        let mut tkeys: Vec<String> = type_env
            .iter()
            .map(|(k, v)| format!("{k}={}", v.key()))
            .collect();
        tkeys.sort();
        let mut ckeys: Vec<String> = const_env
            .iter()
            .map(|(k, v)| format!("{k}={v}"))
            .collect();
        ckeys.sort();
        let visit_key = format!("{key}|{}|{}", tkeys.join(","), ckeys.join(","));
        if !self.visited.insert(visit_key) {
            return;
        }
        let current_type_params: FastSet<String> = item
            .generics
            .params
            .iter()
            .filter_map(|p| match p {
                syn::GenericParam::Type(t) => Some(t.ident.to_string()),
                _ => None,
            })
            .collect();
        for f in &item.fields {
            self.visit_type(&f.ty, &path, &type_env, &const_env, &current_type_params);
        }
    }

    fn visit_comp_handle(
        &mut self,
        inner: &syn::Type,
        path: &[String],
        type_env: &FastMap<String, Ty>,
        const_env: &FastMap<String, i128>,
        current_type_params: &FastSet<String>,
    ) {
        // Expand type aliases first: CompHandle<IntCluster<NT>>
        // is CompHandle<IntIQCL<...>> with exact arguments.
        if let syn::Type::Path(tp0) = inner {
            if let Some(seg0) = tp0.path.segments.last() {
                let aname = seg0.ident.to_string();
                if let Some(ad) = self.alias_defs.get(&aname) {
                    if ad.ambiguous {
                        return;
                    }
                    if let Some(expanded) = crate::types::expand_alias_type(inner, 0) {
                        self.visit_comp_handle(&expanded, path, type_env, const_env, current_type_params);
                        return;
                    }
                    return;
                }
            }
        }
        let syn::Type::Path(tp) = inner else {
            return;
        };
        let Some(seg) = tp.path.segments.last() else {
            return;
        };
        let name = seg.ident.to_string();
        let Some(comp_key) = self.resolve_key(path, &name) else {
            return;
        };
        let Some(comp) = self.components.get(&comp_key) else {
            return;
        };
        set_module_map(self.module_maps, path);
        let comp_module_path = comp.module_path.clone();
        let comp_generics = comp.generics.clone();
        let is_generic = comp.is_generic;
        let comp_name = comp.name.clone();
        let const_params = comp.const_params.clone();
        let const_param_types = comp.const_param_types.clone();
        if is_generic {
            let Some((type_args, const_vals)) = self.resolve_args(
                seg,
                &comp_generics,
                type_env,
                const_env,
                current_type_params,
                path,
                &comp_module_path,
            ) else {
                return;
            };
            let mut const_args: Vec<(String, Ty, i128)> = Vec::new();
            for (i, cname) in const_params.iter().enumerate() {
                let cty = const_param_types
                    .iter()
                    .find(|(n, _)| n == cname)
                    .map(|(_, t)| t.clone())
                    .unwrap_or(Ty::Int(crate::types::IntTy::usize()));
                const_args.push((cname.clone(), cty, const_vals[i]));
            }
            let mut parts: Vec<String> = type_args.iter().map(|t| t.key()).collect();
            for (_, _, v) in &const_args {
                parts.push(v.to_string());
            }
            let mangled = format!("{}__{}", comp_name, parts.join("__"));
            if self.seen.insert(mangled.clone()) {
                self.instantiations.push(Instantiation {
                    comp_name: comp_name.clone(),
                    type_args: type_args.clone(),
                    const_args: const_args.clone(),
                    mangled: mangled.clone(),
                });
            }
            let mut new_type_env = FastMap::default();
            let mut new_const_env = FastMap::default();
            let mut ti = 0;
            let mut ci = 0;
            for p in &comp_generics.params {
                match p {
                    syn::GenericParam::Type(t) => {
                        if let Some(v) = type_args.get(ti) {
                            new_type_env.insert(t.ident.to_string(), v.clone());
                        }
                        ti += 1;
                    }
                    syn::GenericParam::Const(c) => {
                        if let Some(v) = const_vals.get(ci) {
                            new_const_env.insert(c.ident.to_string(), *v);
                        }
                        ci += 1;
                    }
                    _ => {}
                }
            }
            self.visit_struct(&comp_key, new_type_env, new_const_env);
        } else {
            self.visit_struct(&comp_key, FastMap::default(), FastMap::default());
        }
    }

    fn visit_type(
        &mut self,
        ty: &syn::Type,
        path: &[String],
        type_env: &FastMap<String, Ty>,
        const_env: &FastMap<String, i128>,
        current_type_params: &FastSet<String>,
    ) {
        set_module_map(self.module_maps, path);
        match ty {
            syn::Type::Path(tp) => {
                let Some(seg) = tp.path.segments.last() else {
                    return;
                };
                let name = seg.ident.to_string();
                if name != "CompHandle" {
                    if let Some(ad) = self.alias_defs.get(&name) {
                        if ad.ambiguous {
                            return;
                        }
                        if let Some(expanded) = crate::types::expand_alias_type(ty, 0) {
                            self.visit_type(&expanded, path, type_env, const_env, current_type_params);
                            return;
                        }
                        return;
                    }
                }
                if name == "CompHandle" {
                    if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                        for a in &ab.args {
                            if let syn::GenericArgument::Type(inner) = a {
                                self.visit_comp_handle(
                                    inner,
                                    path,
                                    type_env,
                                    const_env,
                                    current_type_params,
                                );
                            }
                        }
                    }
                    return;
                }
                // Enum payloads can hold CompHandles
                // (L1CPredHandle::Gshare(CompHandle<..>)):
                // visit variant field types with the enum's
                // generic arguments bound.
                if let Some((epath, eitem)) = self.enums.get(&name).copied() {
                    let epath = epath.clone();
                    let (type_env, const_env) = if eitem.generics.params.is_empty() {
                        (FastMap::default(), FastMap::default())
                    } else if let Some((type_args, const_args)) = self.resolve_args(
                        seg,
                        &eitem.generics,
                        type_env,
                        const_env,
                        current_type_params,
                        path,
                        &epath,
                    ) {
                        let mut new_type_env = FastMap::default();
                        let mut new_const_env = FastMap::default();
                        let mut ti = 0;
                        let mut ci = 0;
                        for p in &eitem.generics.params {
                            match p {
                                syn::GenericParam::Type(t) => {
                                    if let Some(v) = type_args.get(ti) {
                                        new_type_env
                                            .insert(t.ident.to_string(), v.clone());
                                    }
                                    ti += 1;
                                }
                                syn::GenericParam::Const(c) => {
                                    if let Some(v) = const_args.get(ci) {
                                        new_const_env
                                            .insert(c.ident.to_string(), *v);
                                    }
                                    ci += 1;
                                }
                                _ => {}
                            }
                        }
                        // Record the concrete enum instantiation
                        // for per-instantiation plain-method
                        // specialization.
                        {
                            let mut cas: Vec<(String, Ty, i128)> = Vec::new();
                            let mut ci = 0;
                            for p in &eitem.generics.params {
                                if let syn::GenericParam::Const(c) = p {
                                    if let Some(v) = const_args.get(ci) {
                                        let cty = resolve_type_with_generics(
                                            &c.ty,
                                            self.const_vals,
                                            self.struct_names,
                                            self.enum_names,
                                            None,
                                            &FastSet::default(),
                                            &FastSet::default(),
                                            self.generic_structs,
                                        )
                                        .unwrap_or(Ty::Int(
                                            crate::types::IntTy::usize(),
                                        ));
                                        cas.push((
                                            c.ident.to_string(),
                                            cty,
                                            *v,
                                        ));
                                    }
                                    ci += 1;
                                }
                            }
                            let mangled = enum_inst_mangled(
                                &name,
                                &type_args,
                                &const_args,
                            );
                            if self.seen.insert(format!("enum:{mangled}")) {
                                self.enum_instantiations.push(
                                    EnumInstantiation {
                                        base: name.clone(),
                                        type_args: type_args.clone(),
                                        const_args: cas,
                                        mangled,
                                    },
                                );
                            }
                        }
                        (new_type_env, new_const_env)
                    } else {
                        (FastMap::default(), FastMap::default())
                    };
                    let enum_tp: FastSet<String> = eitem
                        .generics
                        .params
                        .iter()
                        .filter_map(|p| match p {
                            syn::GenericParam::Type(t) => {
                                Some(t.ident.to_string())
                            }
                            _ => None,
                        })
                        .collect();
                    for variant in &eitem.variants {
                        for f in &variant.fields {
                            self.visit_type(
                                &f.ty,
                                &epath,
                                &type_env,
                                &const_env,
                                &enum_tp,
                            );
                        }
                    }
                }
                if let Some(key) = self.resolve_key(path, &name) {
                    if let Some((spath, item)) = self.structs.get(&key).copied() {
                        let spath = spath.clone();
                        if item.generics.params.is_empty() {
                            self.visit_struct(&key, FastMap::default(), FastMap::default());
                        } else if let Some((type_args, const_args)) = self.resolve_args(
                            seg,
                            &item.generics,
                            type_env,
                            const_env,
                            current_type_params,
                            path,
                            &spath,
                        ) {
                            let mut new_type_env = FastMap::default();
                            let mut new_const_env = FastMap::default();
                            let mut ti = 0;
                            let mut ci = 0;
                            for p in &item.generics.params {
                                match p {
                                    syn::GenericParam::Type(t) => {
                                        if let Some(v) = type_args.get(ti) {
                                            new_type_env.insert(t.ident.to_string(), v.clone());
                                        }
                                        ti += 1;
                                    }
                                    syn::GenericParam::Const(c) => {
                                        if let Some(v) = const_args.get(ci) {
                                            new_const_env.insert(c.ident.to_string(), *v);
                                        }
                                        ci += 1;
                                    }
                                    _ => {}
                                }
                            }
                            self.visit_struct(&key, new_type_env, new_const_env);
                        }
                    }
                }
                if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                    for a in &ab.args {
                        if let syn::GenericArgument::Type(t) = a {
                            self.visit_type(t, path, type_env, const_env, current_type_params);
                        }
                    }
                }
            }
            syn::Type::Array(a) => {
                self.visit_type(&a.elem, path, type_env, const_env, current_type_params)
            }
            syn::Type::Tuple(t) => {
                for e in &t.elems {
                    self.visit_type(e, path, type_env, const_env, current_type_params);
                }
            }
            syn::Type::Reference(r) => {
                self.visit_type(&r.elem, path, type_env, const_env, current_type_params)
            }
            syn::Type::Paren(p) => {
                self.visit_type(&p.elem, path, type_env, const_env, current_type_params)
            }
            syn::Type::Group(g) => {
                self.visit_type(&g.elem, path, type_env, const_env, current_type_params)
            }
            _ => {}
        }
    }
}

/// Instantiation-collection cache: collect is ~0.3s of warm
/// model-build on Nova and its result depends only on
/// struct field types/generics, name resolution maps, const
/// values, generic struct info, component generics, and
/// alias definitions — not on action/plain/helper bodies.
/// Key hashes all of those inputs exactly; a body-only edit
/// hits, any relevant shape/const/alias change misses.
/// Stored in the output cache dir (like parse fragments);
/// disable with RATCHET_FRONTEND_NO_MODEL_CACHE=1.
const MODEL_INST_CACHE_VERSION: u64 = 7;

fn hash_tokens_model(h: &mut crate::hash::FastHasher, ts: proc_macro2::TokenStream) {
    use std::fmt::Write as _;
    let mut scratch = String::new();
    for tt in ts {
        match tt {
            proc_macro2::TokenTree::Group(g) => {
                h.write_u64(g.delimiter() as u64 + 1);
                hash_tokens_model(h, g.stream());
                h.write_u64(0xff);
            }
            proc_macro2::TokenTree::Ident(id) => {
                scratch.clear();
                let _ = write!(scratch, "{id}");
                h.write_str(&scratch);
            }
            proc_macro2::TokenTree::Punct(p) => {
                h.write_u64(p.as_char() as u64);
                h.write_u64(p.spacing() as u64);
            }
            proc_macro2::TokenTree::Literal(l) => {
                scratch.clear();
                let _ = write!(scratch, "{l}");
                h.write_str(&scratch);
            }
        }
    }
}

thread_local! {
    /// Host-driver TB seeding (default-instantiation TB
    /// structs + entry plaincalls) is only for the
    /// no-rustc hosts: NO_STUB / C_HOST native emit and
    /// wasm emit. The rustc stub path must not seed: the
    /// seeded cache-hierarchy instantiations create a
    /// split-crate dependency cycle in the stub render
    /// (Nova transport <-> bpred), and typed TB methods
    /// already serve stub drivers.
    static SEED_TB_HOST: std::cell::Cell<bool> =
        const { std::cell::Cell::new(false) };
}

pub fn set_seed_tb_host(on: bool) {
    SEED_TB_HOST.with(|f| f.set(on));
}

pub fn seed_tb_enabled(compile_plain_methods: bool) -> bool {
    compile_plain_methods
        && (SEED_TB_HOST.with(|f| f.get())
            || std::env::var_os("RATCHET_FRONTEND_NO_STUB").is_some()
            || std::env::var_os("RATCHET_FRONTEND_C_HOST").is_some())
}

#[allow(clippy::too_many_arguments)]
fn instantiations_cache_key(
    struct_items: &[(Vec<String>, syn::ItemStruct)],
    type_items: &[(Vec<String>, syn::ItemType)],
    def_keys: &FastMap<(Vec<String>, String), String>,
    module_maps: &FastMap<Vec<String>, std::rc::Rc<FastMap<String, String>>>,
    const_vals: &FastMap<String, i128>,
    struct_names: &FastSet<String>,
    enum_names: &FastSet<String>,
    generic_structs: &BTreeMap<String, GenericStructInfo>,
    components: &BTreeMap<String, ComponentDef>,
    alias_defs: &BTreeMap<String, AliasDef>,
    compile_plain_methods: bool,
    seed_tb: bool,
) -> u64 {
    use quote::ToTokens as _;
    let mut h = crate::hash::FastHasher::new();
    h.write_u64(MODEL_INST_CACHE_VERSION);
    h.write_u64(compile_plain_methods as u64);
    h.write_u64(seed_tb as u64);
    for (path, s) in struct_items {
        for seg in path {
            h.write_str(seg);
        }
        h.write_u64(0x51);
        hash_tokens_model(&mut h, s.to_token_stream());
    }
    for (path, t) in type_items {
        for seg in path {
            h.write_str(seg);
        }
        h.write_u64(0x52);
        hash_tokens_model(&mut h, t.to_token_stream());
    }
    let mut dk: Vec<(&(Vec<String>, String), &String)> = def_keys.iter().collect();
    dk.sort();
    for ((path, name), key) in dk {
        for seg in path {
            h.write_str(seg);
        }
        h.write_str(name);
        h.write_str(key);
    }
    let mut mm: Vec<(&Vec<String>, &std::rc::Rc<FastMap<String, String>>)> =
        module_maps.iter().collect();
    mm.sort_by(|a, b| a.0.cmp(b.0));
    for (path, map) in mm {
        for seg in path {
            h.write_str(seg);
        }
        h.write_u64(0x53);
        let mut entries: Vec<(&String, &String)> = map.iter().collect();
        entries.sort();
        for (k, v) in entries {
            h.write_str(k);
            h.write_str(v);
        }
    }
    let mut cv: Vec<(&String, &i128)> = const_vals.iter().collect();
    cv.sort();
    for (k, v) in cv {
        h.write_str(k);
        h.write_bytes(&v.to_le_bytes());
    }
    for names in [struct_names, enum_names] {
        let mut ns: Vec<&String> = names.iter().collect();
        ns.sort();
        for n in ns {
            h.write_str(n);
        }
        h.write_u64(0x54);
    }
    for (name, g) in generic_structs {
        h.write_str(name);
        h.write_u64(g.is_enum as u64);
        for (is_const, p) in &g.params {
            h.write_u64(*is_const as u64);
            h.write_str(p);
        }
        for d in &g.defaults {
            match d {
                Some(e) => hash_tokens_model(&mut h, e.to_token_stream()),
                None => h.write_u64(0),
            }
        }
        for d in &g.type_defaults {
            match d {
                Some(t) => hash_tokens_model(&mut h, t.to_token_stream()),
                None => h.write_u64(0),
            }
        }
    }
    for (name, c) in components {
        h.write_str(name);
        h.write_u64(c.is_generic as u64);
        hash_tokens_model(&mut h, c.generics.to_token_stream());
        for p in &c.const_params {
            h.write_str(p);
        }
        for (n, t) in &c.const_param_types {
            h.write_str(n);
            h.write_str(&t.key());
        }
    }
    for (name, a) in alias_defs {
        h.write_str(name);
        for seg in &a.module_path {
            h.write_str(seg);
        }
        h.write_str(&a.rust_path);
        h.write_str(&a.target_name);
        h.write_u64(a.ambiguous as u64);
        for (is_const, p) in &a.params {
            h.write_u64(*is_const as u64);
            h.write_str(p);
        }
    }
    h.finish()
}

type InstCacheEntry = (String, Vec<Ty>, Vec<(String, Ty, String)>, String);

fn load_instantiations_cache(
    cache_dir: &Path,
    key: u64,
) -> Option<(Vec<Instantiation>, Vec<EnumInstantiation>)> {
    if std::env::var_os("RATCHET_FRONTEND_NO_MODEL_CACHE").is_some() {
        return None;
    }
    // Per-key files: a const toggle (A->B->A) hits instead
    // of re-collecting (~0.34s on Nova); legacy single-slot
    // file is read as a fallback.
    let text = std::fs::read_to_string(
        cache_dir.join(format!("model_instantiations_{key:016x}.json")),
    )
    .or_else(|_| std::fs::read_to_string(cache_dir.join("model_instantiations.json")))
    .ok()?;
    let (k, entries, enum_entries): (u64, Vec<InstCacheEntry>, Vec<InstCacheEntry>) =
        serde_json::from_str(&text).ok()?;
    if k != key {
        return None;
    }
    let mut out = Vec::with_capacity(entries.len());
    for (comp_name, type_args, const_args, mangled) in entries {
        let mut cas = Vec::with_capacity(const_args.len());
        for (n, t, v) in const_args {
            cas.push((n, t, v.parse::<i128>().ok()?));
        }
        out.push(Instantiation { comp_name, type_args, const_args: cas, mangled });
    }
    let mut enum_out = Vec::with_capacity(enum_entries.len());
    for (base, type_args, const_args, mangled) in enum_entries {
        let mut cas = Vec::with_capacity(const_args.len());
        for (n, t, v) in const_args {
            cas.push((n, t, v.parse::<i128>().ok()?));
        }
        enum_out.push(EnumInstantiation { base, type_args, const_args: cas, mangled });
    }
    Some((out, enum_out))
}

fn store_instantiations_cache(
    cache_dir: &Path,
    key: u64,
    insts: &[Instantiation],
    enum_insts: &[EnumInstantiation],
) {
    if std::env::var_os("RATCHET_FRONTEND_NO_MODEL_CACHE").is_some() {
        return;
    }
    let entries: Vec<InstCacheEntry> = insts
        .iter()
        .map(|i| {
            (
                i.comp_name.clone(),
                i.type_args.clone(),
                i.const_args
                    .iter()
                    .map(|(n, t, v)| (n.clone(), t.clone(), v.to_string()))
                    .collect(),
                i.mangled.clone(),
            )
        })
        .collect();
    let enum_entries: Vec<InstCacheEntry> = enum_insts
        .iter()
        .map(|i| {
            (
                i.base.clone(),
                i.type_args.clone(),
                i.const_args
                    .iter()
                    .map(|(n, t, v)| (n.clone(), t.clone(), v.to_string()))
                    .collect(),
                i.mangled.clone(),
            )
        })
        .collect();
    if let Ok(json) = serde_json::to_string(&(key, entries, enum_entries)) {
        static TMP_COUNTER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let tmp = cache_dir.join(format!(
            "model_instantiations.json.tmp{}-{}",
            crate::hash::process_id(),
            TMP_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
        ));
        if std::fs::write(&tmp, json).is_ok() {
            let _ = std::fs::rename(
                &tmp,
                cache_dir.join(format!("model_instantiations_{key:016x}.json")),
            );
        }
    }
    prune_instantiations_cache(cache_dir);
}

/// Bound per-key instantiation cache files
/// (`model_instantiations_<key>.json`): oldest beyond the
/// file/byte caps are deleted (pure cache; a miss
/// re-collects). Runs on the first store in a process and
/// every 64 stores after, so long resident sessions stay
/// bounded. The legacy single-slot file is left alone.
/// Cap override for tests:
/// RATCHET_FRONTEND_INST_CACHE_MAX_FILES.
fn prune_instantiations_cache(cache_dir: &Path) {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static STORES: AtomicUsize = AtomicUsize::new(0);
    let n = STORES.fetch_add(1, Ordering::Relaxed);
    if n % 64 != 0 {
        return;
    }
    let max_files = std::env::var("RATCHET_FRONTEND_INST_CACHE_MAX_FILES")
        .ok()
        .and_then(|v| v.trim().parse::<usize>().ok())
        .unwrap_or(512)
        .max(1);
    const MAX_BYTES: u64 = 64 << 20;
    let Ok(rd) = std::fs::read_dir(cache_dir) else { return };
    let mut entries: Vec<(std::time::SystemTime, u64, std::path::PathBuf)> = Vec::new();
    let mut total: u64 = 0;
    for e in rd.flatten() {
        let name = e.file_name().to_string_lossy().to_string();
        let per_key = name
            .strip_prefix("model_instantiations_")
            .and_then(|rest| rest.strip_suffix(".json"))
            .map(|hex| hex.len() == 16 && hex.chars().all(|c| c.is_ascii_hexdigit()))
            .unwrap_or(false);
        if !per_key {
            continue;
        }
        if let Ok(md) = e.metadata() {
            if md.is_file() {
                total += md.len();
                entries.push((
                    md.modified().unwrap_or(std::time::SystemTime::UNIX_EPOCH),
                    md.len(),
                    e.path(),
                ));
            }
        }
    }
    if entries.len() <= max_files && total <= MAX_BYTES {
        return;
    }
    entries.sort_by_key(|(t, _, _)| *t);
    let mut count = entries.len();
    for (_, len, path) in entries {
        if count <= max_files && total <= MAX_BYTES {
            break;
        }
        if std::fs::remove_file(&path).is_ok() {
            count -= 1;
            total = total.saturating_sub(len);
        }
    }
}

fn collect_generic_instantiations(
    struct_items: &[(Vec<String>, syn::ItemStruct)],
    enum_items: &[(Vec<String>, syn::ItemEnum)],
    def_keys: &FastMap<(Vec<String>, String), String>,
    module_maps: &FastMap<Vec<String>, std::rc::Rc<FastMap<String, String>>>,
    const_vals: &FastMap<String, i128>,
    struct_names: &FastSet<String>,
    enum_names: &FastSet<String>,
    generic_structs: &BTreeMap<String, GenericStructInfo>,
    components: &BTreeMap<String, ComponentDef>,
    alias_defs: &BTreeMap<String, AliasDef>,
    seed_tb: bool,
    collect_defaults: bool,
) -> (Vec<Instantiation>, Vec<EnumInstantiation>) {
    let mut structs: FastMap<String, (&Vec<String>, &syn::ItemStruct)> = FastMap::default();
    for (path, s) in struct_items {
        let key = def_keys
            .get(&(path.clone(), s.ident.to_string()))
            .cloned()
            .unwrap_or_else(|| s.ident.to_string());
        structs.insert(key, (path, s));
    }
    let mut enums: FastMap<String, (&Vec<String>, &syn::ItemEnum)> = FastMap::default();
    for (path, e) in enum_items {
        enums.entry(e.ident.to_string()).or_insert((path, e));
    }
    let mut collector = InstCollector {
        structs,
        enums,
        components,
        module_maps,
        const_vals,
        struct_names,
        enum_names,
        generic_structs,
        alias_defs,
        instantiations: Vec::new(),
        enum_instantiations: Vec::new(),
        seen: FastSet::default(),
        visited: FastSet::default(),
    };
    for (path, s) in struct_items {
        if !s.generics.params.is_empty() {
            continue;
        }
        let key = def_keys
            .get(&(path.clone(), s.ident.to_string()))
            .cloned()
            .unwrap_or_else(|| s.ident.to_string());
        collector.visit_struct(&key, FastMap::default(), FastMap::default());
    }
    // Seed the default instantiation of generic TB structs
    // (TB mode only: core emit must not pull the whole
    // testbench/cache hierarchy into the model).
    // (module path contains `tb`, every parameter a const
    // with an evaluable default): the host driver
    // constructs exactly that instantiation, so its nested
    // composite structs and CompHandle components must be
    // collected/specialized even though no non-generic
    // struct field names them. Without this the TB entry
    // plaincalls compile against a model with no core
    // components and NO_STUB/wasm execution is impossible.
    for (path, s) in struct_items {
        if !seed_tb
            || s.generics.params.is_empty()
            || !path.iter().any(|p| p == "tb")
        {
            continue;
        }
        set_module_map(module_maps, path);
        let mut const_env: FastMap<String, i128> = FastMap::default();
        let mut ok = true;
        for param in &s.generics.params {
            match param {
                syn::GenericParam::Const(cp) => match &cp.default {
                    Some(d) => match eval_const_int(d, const_vals) {
                        Ok(v) if v >= 0 => {
                            const_env.insert(cp.ident.to_string(), v);
                        }
                        _ => {
                            ok = false;
                            break;
                        }
                    },
                    None => {
                        ok = false;
                        break;
                    }
                },
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if !ok {
            continue;
        }
        let key = def_keys
            .get(&(path.clone(), s.ident.to_string()))
            .cloned()
            .unwrap_or_else(|| s.ident.to_string());
        collector.visit_struct(&key, FastMap::default(), const_env);
    }
    // Plain-method mode (TB emit): also visit every generic
    // struct at its default instantiation. Generic-enum
    // plain methods are specialized per collected enum
    // instantiation, and their bodies borrow payload
    // components (`L1CPredHandle<C,G,H>::perf` ->
    // `CompHandle<GshL1T<C,G,H>>`): both the enum
    // instantiation (a field of generic `FrontendV2`) and
    // the payload component instantiation are only reached
    // by walking the composite struct, which no
    // non-generic field names in unseeded TB mode. The
    // default walk collects exactly those; dispatch still
    // keys on exact arguments, so a non-default used
    // instantiation collected elsewhere wins its own copy.
    if collect_defaults {
        for (path, s) in struct_items {
            if s.generics.params.is_empty() {
                continue;
            }
            set_module_map(module_maps, path);
            let mut type_env: FastMap<String, Ty> = FastMap::default();
            let mut const_env: FastMap<String, i128> = FastMap::default();
            let mut ok = true;
            for param in &s.generics.params {
                match param {
                    syn::GenericParam::Const(cp) => match &cp.default {
                        Some(d) => match eval_const_int(d, const_vals) {
                            Ok(v) => {
                                const_env.insert(cp.ident.to_string(), v);
                            }
                            Err(_) => {
                                ok = false;
                                break;
                            }
                        },
                        None => {
                            ok = false;
                            break;
                        }
                    },
                    syn::GenericParam::Type(tp) => match &tp.default {
                        Some(dty) => {
                            match collector.resolve_type_arg(
                                dty,
                                &type_env,
                                &const_env,
                                &FastSet::default(),
                            ) {
                                Some(t) => {
                                    type_env.insert(tp.ident.to_string(), t);
                                }
                                None => {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                        None => {
                            ok = false;
                            break;
                        }
                    },
                    _ => {}
                }
            }
            if !ok {
                continue;
            }
            let key = def_keys
                .get(&(path.clone(), s.ident.to_string()))
                .cloned()
                .unwrap_or_else(|| s.ident.to_string());
            collector.visit_struct(&key, type_env, const_env);
        }
    }
    (collector.instantiations, collector.enum_instantiations)
}

fn find_comp_handles(ty: &syn::Type, out: &mut Vec<syn::Type>) {
    match ty {
        syn::Type::Path(tp) => {
            if let Some(seg) = tp.path.segments.last() {
                if seg.ident == "CompHandle" {
                    if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                        for a in &ab.args {
                            if let syn::GenericArgument::Type(t) = a {
                                out.push(t.clone());
                            }
                        }
                    }
                }
                if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                    for a in &ab.args {
                        if let syn::GenericArgument::Type(t) = a {
                            find_comp_handles(t, out);
                        }
                    }
                }
            }
        }
        syn::Type::Array(a) => find_comp_handles(&a.elem, out),
        syn::Type::Tuple(t) => {
            for e in &t.elems {
                find_comp_handles(e, out);
            }
        }
        syn::Type::Reference(r) => find_comp_handles(&r.elem, out),
        syn::Type::Paren(p) => find_comp_handles(&p.elem, out),
        syn::Type::Group(g) => find_comp_handles(&g.elem, out),
        _ => {}
    }
}

pub fn subst_ty(
    ty: &Ty,
    type_map: &FastMap<String, Ty>,
    const_map: &FastMap<String, i128>,
) -> Ty {
    // A const parameter absent from the map stays a
    // parameter (e.g. a generic plain method's own const
    // params when the enclosing component is specialized):
    // substituting 0 would silently change array/Bits
    // sizes. Callers that need a concrete type check
    // `ty_has_param` and fall back honestly.
    fn subst_len(len: &ArrayLen, const_map: &FastMap<String, i128>) -> ArrayLen {
        match len {
            ArrayLen::Const(n) => ArrayLen::Const(*n),
            ArrayLen::Param(p) => match const_map.get(p) {
                Some(v) => ArrayLen::Const(*v as usize),
                None => ArrayLen::Param(p.clone()),
            },
        }
    }
    match ty {
        Ty::Param(n) => type_map.get(n).cloned().unwrap_or_else(|| ty.clone()),
        Ty::Array(e, len) => Ty::Array(
            Box::new(subst_ty(e, type_map, const_map)),
            subst_len(len, const_map),
        ),
        Ty::StructInst(n, ts, cs) => Ty::StructInst(
            n.clone(),
            ts.iter().map(|t| subst_ty(t, type_map, const_map)).collect(),
            cs.iter().map(|c| subst_len(c, const_map)).collect(),
        ),
        Ty::EnumInst(n, ts, cs) => Ty::EnumInst(
            n.clone(),
            ts.iter().map(|t| subst_ty(t, type_map, const_map)).collect(),
            cs.iter().map(|c| subst_len(c, const_map)).collect(),
        ),
        Ty::Option(e) => Ty::Option(Box::new(subst_ty(e, type_map, const_map))),
        Ty::Slice(e) => Ty::Slice(Box::new(subst_ty(e, type_map, const_map))),
        Ty::Vec(e) => Ty::Vec(Box::new(subst_ty(e, type_map, const_map))),
        Ty::VecDeque(e) => Ty::VecDeque(Box::new(subst_ty(e, type_map, const_map))),
        Ty::Box(e) => Ty::Box(Box::new(subst_ty(e, type_map, const_map))),
        Ty::PendingBatch(e, n) => Ty::PendingBatch(
            Box::new(subst_ty(e, type_map, const_map)),
            subst_len(n, const_map),
        ),
        Ty::Bits(n) => Ty::Bits(subst_len(n, const_map)),
        Ty::Pending(e) => Ty::Pending(Box::new(subst_ty(e, type_map, const_map))),
        Ty::Next(e) => Ty::Next(Box::new(subst_ty(e, type_map, const_map))),
        Ty::Poison(e) => Ty::Poison(Box::new(subst_ty(e, type_map, const_map))),
        Ty::Probe(e) => Ty::Probe(Box::new(subst_ty(e, type_map, const_map))),
        Ty::ProbeState(e) => Ty::ProbeState(Box::new(subst_ty(e, type_map, const_map))),
        Ty::ProbeVal(e) => Ty::ProbeVal(Box::new(subst_ty(e, type_map, const_map))),
        Ty::Caller(a, r) => Ty::Caller(
            Box::new(subst_ty(a, type_map, const_map)),
            Box::new(subst_ty(r, type_map, const_map)),
        ),
        Ty::LatencyCaller(a, r) => Ty::LatencyCaller(
            Box::new(subst_ty(a, type_map, const_map)),
            Box::new(subst_ty(r, type_map, const_map)),
        ),
        Ty::HashMap(a, r) => Ty::HashMap(
            Box::new(subst_ty(a, type_map, const_map)),
            Box::new(subst_ty(r, type_map, const_map)),
        ),
        Ty::Result(a, r) => Ty::Result(
            Box::new(subst_ty(a, type_map, const_map)),
            Box::new(subst_ty(r, type_map, const_map)),
        ),
        Ty::Tuple(es) => Ty::Tuple(
            es.iter()
                .map(|e| subst_ty(e, type_map, const_map))
                .collect(),
        ),
        Ty::Ref(e) => Ty::Ref(Box::new(subst_ty(e, type_map, const_map))),
        Ty::RefMut(e) => Ty::RefMut(Box::new(subst_ty(e, type_map, const_map))),
        _ => ty.clone(),
    }
}

fn ty_refs_missing(ty: &Ty, supported: &FastSet<String>) -> bool {
    match ty {
        Ty::Struct(n) => !supported.contains(n),
        // CompHandle is opaque (name only); a composite struct
        // holding handles to skipped/foreign components is
        // still a valid layout/codegen target.
        Ty::CompHandle(_) => false,
        Ty::StructInst(n, ts, _) => {
            !supported.contains(n) || ts.iter().any(|t| ty_refs_missing(t, supported))
        }
        Ty::Array(e, _)
        | Ty::Slice(e)
        | Ty::Vec(e)
        | Ty::PendingBatch(e, _)
        | Ty::Option(e)
        | Ty::Pending(e)
        | Ty::Next(e)
        | Ty::Poison(e)
        | Ty::Probe(e) | Ty::ProbeState(e) | Ty::ProbeVal(e)
        | Ty::Ref(e)
        | Ty::RefMut(e) => ty_refs_missing(e, supported),
        Ty::Tuple(es) => es.iter().any(|e| ty_refs_missing(e, supported)),
        Ty::Caller(a, r) => ty_refs_missing(a, supported) || ty_refs_missing(r, supported),
        _ => false,
    }
}


/// Header/body parse-cache state threaded through collect.
struct CollectCtx {
    cache_dir: Option<PathBuf>,
    bodies: FastMap<BodyKey, Vec<crate::parse_cache::BodyEntry>>,
    lazy_bodies: bool,
    ambiguous: bool,
    lookup_failed: bool,
    hits: usize,
    misses: usize,
}

impl CollectCtx {
    fn register(&mut self, frag: crate::parse_cache::FileFragment) {
        for (key, entry) in frag.bodies {
            let entries = self.bodies.entry(key).or_default();
            if entries
                .iter()
                .any(|e| e.container == entry.container && e.info.hash != entry.info.hash)
            {
                self.ambiguous = true;
            }
            if !entries
                .iter()
                .any(|e| e.container == entry.container && e.info.hash == entry.info.hash)
            {
                entries.push(entry);
            }
        }
    }
    fn lookup(
        &mut self,
        container: &str,
        name: &str,
        line: usize,
        col: usize,
    ) -> Option<BodyInfo> {
        let entries = self.bodies.get(&(name.to_string(), line, col))?;
        let mut matching = entries.iter().filter(|e| e.container == container);
        if let Some(e) = matching.next() {
            if matching.next().is_none() {
                return Some(e.info.clone());
            }
            self.lookup_failed = true;
            return None;
        }
        if entries.len() == 1 {
            return Some(entries[0].info.clone());
        }
        // Multiple bodies share name+position and none
        // matches the container: ambiguous.
        self.lookup_failed = true;
        None
    }
}

fn collect_items(
    path: &Path,
    recurse_mods: bool,
    seen: &mut FastSet<PathBuf>,
    prefix: &[String],
    out: &mut Vec<(Vec<String>, syn::Item)>,
    out_files: &mut Vec<u32>,
    pure_paths: &mut FastSet<Vec<String>>,
    source_hash: &mut crate::hash::FastHasher,
    header_hash: &mut crate::hash::FastHasher,
    source_files: &mut Vec<(String, u64)>,
    ctx: &mut CollectCtx,
) -> Result<(), String> {
    let canon = path
        .canonicalize()
        .map_err(|e| format!("canonicalize {}: {e}", path.display()))?;
    if !seen.insert(canon.clone()) {
        return Ok(());
    }
    let (src_rc, file_hash) = crate::resident::read_source(&canon, path)?;
    let src: &str = &src_rc;
    let file_id = source_files.len() as u32;
    source_files.push((canon.to_string_lossy().to_string(), file_hash));
    source_hash.write_bytes(canon.to_string_lossy().as_bytes());
    source_hash.write_bytes(src.as_bytes());
    header_hash.write_bytes(canon.to_string_lossy().as_bytes());
    // Header/body split: on a fragment hit, syn-parse only
    // the header source (fn bodies blanked, positions
    // preserved) and register lazy bodies. On a miss,
    // full-parse and build/validate/store the fragment.
    let mut header_items: Option<Vec<syn::Item>> = None;
    if crate::parse_cache::cache_enabled() {
        if let Some(dir) = &ctx.cache_dir {
            if let Some(frag) = crate::parse_cache::load_fragment_memo(dir, &canon, file_hash) {
                if let Some(items) = crate::parse_cache::header_items(&canon, &frag.header_src) {
                    // Persisted header token hash: equal for
                    // body-only edits in both resident and
                    // one-shot modes.
                    header_hash.write_u64(frag.header_token_hash);
                    ctx.register(frag);
                    ctx.lazy_bodies = true;
                    ctx.hits += 1;
                    header_items = Some(items);
                }
            }
        }
    }
    let items = match header_items {
        Some(items) => items,
        None => {
            let file =
                syn::parse_file(src).map_err(|e| format!("parse {}: {e}", path.display()))?;
            let mut hashed_header = false;
            if crate::parse_cache::cache_enabled() && ctx.cache_dir.is_some() {
                if let Some(frag) = crate::parse_cache::build_fragment(
                    ctx.cache_dir.as_deref(),
                    &canon,
                    src,
                    file_hash,
                    &file.items,
                ) {
                    header_hash.write_u64(frag.header_token_hash);
                    hashed_header = true;
                    if let Some(dir) = &ctx.cache_dir {
                        crate::parse_cache::note_fragment(dir, &canon, file_hash, &frag);
                    }
                    ctx.register(frag);
                    ctx.misses += 1;
                }
            }
            if !hashed_header {
                // No fragment: header is the full source, so
                // any edit (body included) changes header_hash.
                header_hash.write_bytes(src.as_bytes());
            }
            file.items
        }
    };
    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("");
    let mod_dir = if stem == "lib" || stem == "main" || stem == "mod" {
        parent.to_path_buf()
    } else {
        parent.join(stem)
    };
    collect_mod_items(
        items,
        recurse_mods,
        seen,
        prefix,
        &mod_dir,
        out,
        out_files,
        file_id,
        pure_paths,
        source_hash,
        header_hash,
        source_files,
        ctx,
    )
}

fn collect_mod_items(
    items: Vec<syn::Item>,
    recurse_mods: bool,
    seen: &mut FastSet<PathBuf>,
    prefix: &[String],
    mod_dir: &Path,
    out: &mut Vec<(Vec<String>, syn::Item)>,
    out_files: &mut Vec<u32>,
    file_id: u32,
    pure_paths: &mut FastSet<Vec<String>>,
    source_hash: &mut crate::hash::FastHasher,
    header_hash: &mut crate::hash::FastHasher,
    source_files: &mut Vec<(String, u64)>,
    ctx: &mut CollectCtx,
) -> Result<(), String> {
    for item in items {
        match item {
            syn::Item::Mod(m) => {
                if is_cfg_test(&m.attrs) {
                    continue;
                }
                let name = m.ident.to_string();
                let mut child = prefix.to_vec();
                child.push(name.clone());
                if let Some((_, sub_items)) = m.content {
                    if has_attr(&m.attrs, "cl_pure") {
                        pure_paths.insert(child.clone());
                    }
                    let child_dir = mod_dir.join(&name);
                    collect_mod_items(sub_items, recurse_mods, seen, &child, &child_dir, out, out_files, file_id, pure_paths, source_hash, header_hash, source_files, ctx)?;
                } else if recurse_mods {
                    let cand1 = mod_dir.join(format!("{name}.rs"));
                    let cand2 = mod_dir.join(&name).join("mod.rs");
                    let target = if cand1.exists() {
                        Some(cand1)
                    } else if cand2.exists() {
                        Some(cand2)
                    } else {
                        None
                    };
                    if let Some(t) = target {
                        collect_items(&t, recurse_mods, seen, &child, out, out_files, pure_paths, source_hash, header_hash, source_files, ctx)?;
                    } else {
                        out.push((prefix.to_vec(), syn::Item::Mod(m)));
                    out_files.push(file_id);
                        out_files.push(file_id);
                    }
                } else {
                    out.push((prefix.to_vec(), syn::Item::Mod(m)));
                    out_files.push(file_id);
                }
            }
            other => {
                let attrs: &[syn::Attribute] = match &other {
                    syn::Item::Fn(f) => &f.attrs,
                    syn::Item::Struct(s) => &s.attrs,
                    syn::Item::Enum(e) => &e.attrs,
                    syn::Item::Const(c) => &c.attrs,
                    syn::Item::Type(t) => &t.attrs,
                    syn::Item::Impl(i) => &i.attrs,
                    syn::Item::Trait(t) => &t.attrs,
                    syn::Item::Use(u) => &u.attrs,
                    _ => &[],
                };
                if is_cfg_test(attrs) || has_attr(attrs, "test") {
                    continue;
                }
                out.push((prefix.to_vec(), other));
                out_files.push(file_id);
            }
        }
    }
    Ok(())
}

pub fn parse_model(paths: &[&Path]) -> Result<Model, String> {
    parse_model_inner(paths, false, false, None, None)
}

pub fn parse_model_tree(paths: &[&Path]) -> Result<Model, String> {
    parse_model_inner(paths, true, false, None, None)
}

pub fn parse_model_with_plain_methods(
    paths: &[&Path],
    compile_plain_methods: bool,
) -> Result<Model, String> {
    parse_model_inner(paths, false, compile_plain_methods, None, None)
}

pub fn parse_model_tree_with_plain_methods(
    paths: &[&Path],
    compile_plain_methods: bool,
) -> Result<Model, String> {
    parse_model_inner(paths, true, compile_plain_methods, None, None)
}

/// Parse with the header/body fragment cache in
/// `cache_dir` (see parse_cache.rs).
pub fn parse_model_cached(
    paths: &[&Path],
    tree: bool,
    compile_plain_methods: bool,
    cache_dir: &Path,
) -> Result<Model, String> {
    parse_model_inner(paths, tree, compile_plain_methods, Some(cache_dir), Some(cache_dir))
}

fn collect_struct_insts_ty(ty: &Ty, out: &mut Vec<(String, Vec<Ty>, Vec<ArrayLen>)>) {
    match ty {
        Ty::StructInst(n, ts, cs) => {
            out.push((n.clone(), ts.clone(), cs.clone()));
            for t in ts {
                collect_struct_insts_ty(t, out);
            }
        }
        Ty::Array(e, _)
        | Ty::Slice(e)
        | Ty::Vec(e)
        | Ty::PendingBatch(e, _)
        | Ty::Option(e)
        | Ty::Pending(e)
        | Ty::Next(e)
        | Ty::Poison(e)
        | Ty::Probe(e) | Ty::ProbeState(e) | Ty::ProbeVal(e)
        | Ty::Ref(e)
        | Ty::RefMut(e) => collect_struct_insts_ty(e, out),
        Ty::Caller(a, r) | Ty::LatencyCaller(a, r) => {
            collect_struct_insts_ty(a, out);
            collect_struct_insts_ty(r, out);
        }
        Ty::Tuple(es) => {
            for e in es {
                collect_struct_insts_ty(e, out);
            }
        }
        _ => {}
    }
}

fn struct_inst_parts(
    name: &str,
    ts: &[Ty],
    cs: &[ArrayLen],
    structs: &BTreeMap<String, StructDef>,
) -> (String, String) {
    let mut key_parts: Vec<String> = ts.iter().map(|t| t.key()).collect();
    let mut rust_parts: Vec<String> = ts.iter().map(|t| rust_type(t, structs)).collect();
    // Bool const params render as `true`/`false` in the
    // rust name (a bare 0/1 is E0308 in the stub's
    // concrete wrapper return type, Nova FrontendV2
    // L2_ENABLE); the mangled key keeps the integer.
    let bool_params: Vec<bool> = structs
        .get(name)
        .map(|sd| {
            sd.generics
                .params
                .iter()
                .filter_map(|p| match p {
                    syn::GenericParam::Const(cp) => Some(
                        matches!(&cp.ty, syn::Type::Path(tp) if tp.path.is_ident("bool")),
                    ),
                    _ => None,
                })
                .collect()
        })
        .unwrap_or_default();
    for (i, c) in cs.iter().enumerate() {
        key_parts.push(c.key());
        rust_parts.push(match c {
            ArrayLen::Const(v) if bool_params.get(i).copied().unwrap_or(false) => {
                if *v != 0 { "true".to_string() } else { "false".to_string() }
            }
            ArrayLen::Const(v) => v.to_string(),
            ArrayLen::Param(p) => p.clone(),
        });
    }
    (
        format!("{name}__{}", key_parts.join("__")),
        format!("{name}<{}>", rust_parts.join(", ")),
    )
}

pub fn rewrite_ty_struct_insts(ty: &Ty, structs: &BTreeMap<String, StructDef>) -> Ty {
    match ty {
        Ty::StructInst(n, ts, cs) => {
            let has_param = ts.iter().any(|t| matches!(t, Ty::Param(_)))
                || cs.iter().any(|c| matches!(c, ArrayLen::Param(_)));
            if has_param {
                return ty.clone();
            }
            let (mangled, _) = struct_inst_parts(n, ts, cs, structs);
            Ty::Struct(mangled)
        }
        Ty::Array(e, l) => Ty::Array(Box::new(rewrite_ty_struct_insts(e, structs)), l.clone()),
        Ty::Slice(e) => Ty::Slice(Box::new(rewrite_ty_struct_insts(e, structs))),
        Ty::Vec(e) => Ty::Vec(Box::new(rewrite_ty_struct_insts(e, structs))),
        Ty::PendingBatch(e, l) => {
            Ty::PendingBatch(Box::new(rewrite_ty_struct_insts(e, structs)), l.clone())
        }
        Ty::Option(e) => Ty::Option(Box::new(rewrite_ty_struct_insts(e, structs))),
        Ty::Pending(e) => Ty::Pending(Box::new(rewrite_ty_struct_insts(e, structs))),
        Ty::Next(e) => Ty::Next(Box::new(rewrite_ty_struct_insts(e, structs))),
        Ty::Poison(e) => Ty::Poison(Box::new(rewrite_ty_struct_insts(e, structs))),
        Ty::Probe(e) => Ty::Probe(Box::new(rewrite_ty_struct_insts(e, structs))),
        Ty::ProbeState(e) => Ty::ProbeState(Box::new(rewrite_ty_struct_insts(e, structs))),
        Ty::ProbeVal(e) => Ty::ProbeVal(Box::new(rewrite_ty_struct_insts(e, structs))),
        Ty::Caller(a, r) => Ty::Caller(
            Box::new(rewrite_ty_struct_insts(a, structs)),
            Box::new(rewrite_ty_struct_insts(r, structs)),
        ),
        Ty::LatencyCaller(a, r) => Ty::LatencyCaller(
            Box::new(rewrite_ty_struct_insts(a, structs)),
            Box::new(rewrite_ty_struct_insts(r, structs)),
        ),
        Ty::Tuple(es) => Ty::Tuple(
            es.iter()
                .map(|e| rewrite_ty_struct_insts(e, structs))
                .collect(),
        ),
        Ty::Ref(e) => Ty::Ref(Box::new(rewrite_ty_struct_insts(e, structs))),
        Ty::RefMut(e) => Ty::RefMut(Box::new(rewrite_ty_struct_insts(e, structs))),
        _ => ty.clone(),
    }
}

struct TurbofishConstCollector<'a> {
    consts: &'a FastMap<String, i128>,
    vals: BTreeSet<i128>,
}

impl<'ast, 'a> syn::visit::Visit<'ast> for TurbofishConstCollector<'a> {
    fn visit_generic_argument(&mut self, arg: &'ast syn::GenericArgument) {
        if let syn::GenericArgument::Const(e) = arg {
            if let Ok(v) = eval_const_int(e, self.consts) {
                self.vals.insert(v);
            }
        }
        syn::visit::visit_generic_argument(self, arg);
    }
}

fn specialize_generic_structs(
    structs: &mut BTreeMap<String, StructDef>,
    components: &mut BTreeMap<String, ComponentDef>,
    helper_fns: &mut BTreeMap<String, HelperDef>,
    plain_methods: &mut BTreeMap<(String, String), PlainMethodDef>,
    generic_plain_methods: &BTreeMap<(String, String), PlainMethodDef>,
    generic_structs: &BTreeMap<String, GenericStructInfo>,
    enum_names: &FastSet<String>,
    instantiations: &mut Vec<Instantiation>,
    const_vals: &FastMap<String, i128>,
    struct_instantiations: &mut Vec<StructInstantiation>,
    seed_tb: bool,
) {
    let mut work: Vec<(String, Vec<Ty>, Vec<ArrayLen>)> = Vec::new();
    // Generic-with-defaults testbench structs
    // (Nova O3CoreBareMetalTb<false, 2, ..>): the host
    // driver instantiates them at their defaults, but no
    // concrete use in the model names that instantiation,
    // so neither the TB struct nor its nested composites
    // (O3Core<1, 32, 16, 16, false, 2, ..>) were
    // specialized and the seeded TB entry plaincalls had
    // no StructDefs to compile against. Seed the default
    // instantiation; nested field instantiations follow
    // through the work loop below.
    for sd in structs.values() {
        if !seed_tb
            || !sd.is_generic
            || !sd.rust_path.contains("::tb::")
            || !sd.type_params.is_empty()
        {
            continue;
        }
        let mut cs: Vec<ArrayLen> = Vec::new();
        let mut ok = true;
        for param in &sd.generics.params {
            match param {
                syn::GenericParam::Const(cp) => match &cp.default {
                    Some(d) => match eval_const_int(d, const_vals) {
                        Ok(v) if v >= 0 => cs.push(ArrayLen::Const(v as usize)),
                        _ => {
                            ok = false;
                            break;
                        }
                    },
                    None => {
                        ok = false;
                        break;
                    }
                },
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if ok && cs.len() == sd.const_params.len() {
            work.push((sd.name.clone(), Vec::new(), cs));
        }
    }
    for sd in structs.values() {
        if sd.is_generic {
            continue;
        }
        for f in &sd.fields {
            collect_struct_insts_ty(&f.ty, &mut work);
        }
    }
    for c in components.values() {
        if c.is_generic {
            continue;
        }
        for f in &c.fields {
            collect_struct_insts_ty(&f.ty, &mut work);
        }
        for a in &c.actions {
            for (_, t) in &a.args {
                collect_struct_insts_ty(t, &mut work);
            }
            collect_struct_insts_ty(&a.ret, &mut work);
        }
    }
    for h in helper_fns.values() {
        for (_, t) in &h.args {
            collect_struct_insts_ty(t, &mut work);
        }
        collect_struct_insts_ty(&h.ret, &mut work);
    }
    // Plain (TB) methods can reference generic composite structs
    // (e.g. Nova IEW<1,16,16>); without this their mangled name
    // is referenced in layouts/wrappers but no StructDef exists.
    for pm in plain_methods.values() {
        for (_, t) in &pm.args {
            collect_struct_insts_ty(t, &mut work);
        }
        collect_struct_insts_ty(&pm.ret, &mut work);
    }
    // Generic-struct instantiations that appear only in
    // bodies (`Packer::<2>::new()` inside ReqFlit::encode,
    // a private const-generic helper struct named in no
    // signature or field): scan `Name::<args>` path
    // segments in plain/generic-plain/helper/action
    // bodies. Lazy bodies carry the segment texts in
    // BodyInfo.turbo (`seg:` entries); materialized
    // bodies are visited directly. Only exact concrete
    // arguments collect; parameter-dependent segments
    // (generic owners) and ambiguous bare names skip.
    {
        struct SegCollector {
            segs: Vec<String>,
        }
        impl<'ast> syn::visit::Visit<'ast> for SegCollector {
            fn visit_path_segment(&mut self, seg: &'ast syn::PathSegment) {
                if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                    if !ab.args.is_empty() {
                        self.segs.push(format!(
                            "seg:{}",
                            quote::ToTokens::to_token_stream(seg)
                        ));
                    }
                }
                syn::visit::visit_path_segment(self, seg);
            }
        }
        let mut seg_texts: Vec<String> = Vec::new();
        let take_body = |body: Option<&syn::Block>,
                             info: Option<&BodyInfo>,
                             seg_texts: &mut Vec<String>| {
            if let Some(info) = info {
                seg_texts.extend(
                    info.turbo
                        .iter()
                        .filter(|t| t.starts_with("seg:"))
                        .cloned(),
                );
            }
            if let Some(body) = body {
                if !body.stmts.is_empty() {
                    let mut sc = SegCollector { segs: Vec::new() };
                    syn::visit::Visit::visit_block(&mut sc, body);
                    seg_texts.extend(sc.segs);
                }
            }
        };
        for pm in plain_methods.values() {
            take_body(Some(&pm.body), pm.body_info.as_ref(), &mut seg_texts);
        }
        for pm in generic_plain_methods.values() {
            take_body(Some(&pm.body), pm.body_info.as_ref(), &mut seg_texts);
        }
        for h in helper_fns.values() {
            take_body(h.body.as_ref(), h.body_info.as_ref(), &mut seg_texts);
        }
        for c in components.values() {
            for a in &c.actions {
                take_body(Some(&a.body), a.body_info.as_ref(), &mut seg_texts);
            }
        }
        seg_texts.sort();
        seg_texts.dedup();
        let struct_names: FastSet<String> = structs.keys().cloned().collect();
        for text in &seg_texts {
            let Some(seg_src) = text.strip_prefix("seg:") else {
                continue;
            };
            let Ok(seg) = syn::parse_str::<syn::PathSegment>(seg_src) else {
                continue;
            };
            let raw_name = seg.ident.to_string();
            // Exact key, else a unique generic struct whose
            // (possibly module-qualified) key ends in the
            // bare name.
            let key = if structs
                .get(&raw_name)
                .map(|sd| sd.is_generic)
                .unwrap_or(false)
            {
                Some(raw_name.clone())
            } else {
                let mut cands = structs.values().filter(|sd| {
                    sd.is_generic
                        && sd.name.rsplit("::").next() == Some(raw_name.as_str())
                });
                match (cands.next(), cands.next()) {
                    (Some(one), None) => Some(one.name.clone()),
                    _ => None,
                }
            };
            let Some(key) = key else { continue };
            let Some(sd) = structs.get(&key).cloned() else {
                continue;
            };
            let provided: Vec<&syn::GenericArgument> = match &seg.arguments {
                syn::PathArguments::AngleBracketed(ab) => ab
                    .args
                    .iter()
                    .filter(|a| !matches!(a, syn::GenericArgument::Lifetime(_)))
                    .collect(),
                _ => continue,
            };
            let params: Vec<&syn::GenericParam> = sd
                .generics
                .params
                .iter()
                .filter(|p| !matches!(p, syn::GenericParam::Lifetime(_)))
                .collect();
            if provided.len() > params.len() {
                continue;
            }
            let mut type_args: Vec<Ty> = Vec::new();
            let mut const_args: Vec<ArrayLen> = Vec::new();
            let mut ok = true;
            for (i, param) in params.iter().enumerate() {
                match param {
                    syn::GenericParam::Type(tp) => {
                        let ty = match provided.get(i) {
                            Some(syn::GenericArgument::Type(t)) => {
                                resolve_type_with_generics(
                                    t,
                                    const_vals,
                                    &struct_names,
                                    enum_names,
                                    None,
                                    &FastSet::default(),
                                    &FastSet::default(),
                                    generic_structs,
                                )
                                .ok()
                            }
                            Some(_) => None,
                            None => tp.default.as_ref().and_then(|d| {
                                resolve_type_with_generics(
                                    d,
                                    const_vals,
                                    &struct_names,
                                    enum_names,
                                    None,
                                    &FastSet::default(),
                                    &FastSet::default(),
                                    generic_structs,
                                )
                                .ok()
                            }),
                        };
                        match ty {
                            Some(t) if !ty_has_param(&t) => type_args.push(t),
                            _ => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    syn::GenericParam::Const(cp) => {
                        let v = match provided.get(i) {
                            Some(syn::GenericArgument::Const(e)) => {
                                eval_const_int(e, const_vals).ok()
                            }
                            Some(syn::GenericArgument::Type(syn::Type::Path(tp)))
                                if tp.qself.is_none()
                                    && tp.path.segments.len() == 1 =>
                            {
                                let name =
                                    tp.path.segments[0].ident.to_string();
                                const_vals.get(&name).copied().or_else(|| {
                                    let suffix = format!("::{name}");
                                    let mut found = None;
                                    for (k, v) in const_vals.iter() {
                                        if k.ends_with(&suffix) {
                                            if found.is_some() {
                                                return None;
                                            }
                                            found = Some(*v);
                                        }
                                    }
                                    found
                                })
                            }
                            Some(_) => None,
                            None => cp
                                .default
                                .as_ref()
                                .and_then(|d| eval_const_int(d, const_vals).ok()),
                        };
                        match v {
                            Some(v) if v >= 0 => {
                                const_args.push(ArrayLen::Const(v as usize))
                            }
                            _ => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    syn::GenericParam::Lifetime(_) => {}
                }
            }
            if ok
                && type_args.len() == sd.type_params.len()
                && const_args.len() == sd.const_params.len()
            {
                work.push((key, type_args, const_args));
            }
        }
    }
    let mut concrete_consts: BTreeSet<i128> = const_vals
        .values()
        .copied()
        .filter(|v| *v >= 1 && *v <= 512)
        .collect();
    {
        let mut collector = TurbofishConstCollector {
            consts: const_vals,
            vals: BTreeSet::new(),
        };
        // With lazy bodies, the exact generic-const expr
        // texts were recorded at fragment build time;
        // evaluate those instead of visiting blank bodies.
        let mut turbo_exprs: Vec<String> = Vec::new();
        for h in helper_fns.values() {
            match &h.body_info {
                Some(info) => turbo_exprs.extend(info.turbo.iter().cloned()),
                None => {
                    if let Some(b) = &h.body {
                        syn::visit::Visit::visit_block(&mut collector, b);
                    }
                }
            }
        }
        for c in components.values() {
            for a in &c.actions {
                match &a.body_info {
                    Some(info) => turbo_exprs.extend(info.turbo.iter().cloned()),
                    None => syn::visit::Visit::visit_block(&mut collector, &a.body),
                }
            }
        }
        for text in &turbo_exprs {
            if let Ok(e) = syn::parse_str::<syn::Expr>(text) {
                if let Ok(v) = eval_const_int(&e, const_vals) {
                    collector.vals.insert(v);
                }
            }
        }
        concrete_consts.extend(collector.vals.into_iter().filter(|v| *v >= 1 && *v <= 512));
    }
    let mut seen: FastSet<String> = FastSet::default();
    while let Some((name, ts, cs)) = work.pop() {
        if cs.iter().any(|c| matches!(c, ArrayLen::Param(_))) {
            let Some(g) = structs.get(&name).cloned() else {
                continue;
            };
            if !g.is_generic
                || !ts.is_empty()
                || g.type_params.len() != ts.len()
                || g.const_params.len() != cs.len()
                || g.const_params.len() != 1
            {
                continue;
            }
            let mut combos: Vec<Vec<ArrayLen>> = vec![Vec::new()];
            for c in &cs {
                match c {
                    ArrayLen::Const(v) => {
                        for combo in &mut combos {
                            combo.push(ArrayLen::Const(*v));
                        }
                    }
                    ArrayLen::Param(_) => {
                        let mut next = Vec::new();
                        for combo in &combos {
                            for v in &concrete_consts {
                                let mut c2 = combo.clone();
                                c2.push(ArrayLen::Const(*v as usize));
                                next.push(c2);
                            }
                        }
                        combos = next;
                    }
                }
            }
            for c2 in combos {
                work.push((name.clone(), ts.clone(), c2));
            }
            continue;
        }
        let (mangled, rust_name) = struct_inst_parts(&name, &ts, &cs, structs);
        if !seen.insert(mangled.clone()) {
            continue;
        }
        let Some(g) = structs.get(&name).cloned() else {
            continue;
        };
        if !g.is_generic {
            continue;
        }
        if ts.len() != g.type_params.len() || cs.len() != g.const_params.len() {
            continue;
        }
        let type_map: FastMap<String, Ty> = g
            .type_params
            .iter()
            .cloned()
            .zip(ts.iter().cloned())
            .collect();
        let mut const_map: FastMap<String, i128> = FastMap::default();
        let mut ok = true;
        for (cp, len) in g.const_params.iter().zip(cs.iter()) {
            match len {
                ArrayLen::Const(v) => {
                    const_map.insert(cp.clone(), *v as i128);
                }
                ArrayLen::Param(_) => {
                    ok = false;
                    break;
                }
            }
        }
        if !ok {
            continue;
        }
        let fields: Vec<FieldDef> = g
            .fields
            .iter()
            .map(|f| FieldDef {
                name: f.name.clone(),
                ty: subst_ty(&f.ty, &type_map, &const_map),
                class: f.class,
                probe_expr: f.probe_expr.clone(),
                probe_target: f.probe_target.clone(),
                probe_state: f.probe_state,
                probe_default: f.probe_default.clone(),
                loc: f.loc.clone(),
            })
            .collect();
        for f in &fields {
            collect_struct_insts_ty(&f.ty, &mut work);
        }
        // `name` may itself be module-qualified
        // (`cl::pl2_cache::MSHREntry` for a name defined in
        // more than one module); prefixing the defining
        // module again duplicated the path
        // (`crate::cl::pl2_cache::cl::pl2_cache::MSHREntry`)
        // and broke the split stub layout crates.
        let inst_rust_path = if rust_name.contains("::") {
            format!("crate::{rust_name}")
        } else if let Some(orig) = structs.get(&name) {
            if orig.rust_path.contains("::") {
                let base = orig.rust_path.rsplit_once("::").map(|(p, _)| p.to_string()).unwrap_or_default();
                format!("{base}::{}", rust_name)
            } else {
                rust_name.clone()
            }
        } else {
            rust_name.clone()
        };
        struct_instantiations.push(StructInstantiation {
            base: name.clone(),
            mangled: mangled.clone(),
            type_args: ts.clone(),
            const_args: cs
                .iter()
                .map(|c| match c {
                    ArrayLen::Const(v) => *v as i128,
                    ArrayLen::Param(_) => 0,
                })
                .collect(),
        });
        structs.insert(
            mangled.clone(),
            StructDef {
                name: mangled.clone(),
                is_component: false,
                cl_trace: structs.get(&name).map(|o| o.cl_trace).unwrap_or(false),
                derive_default: structs
                    .get(&name)
                    .map(|o| o.derive_default)
                    .unwrap_or(false),
                fields,
                rust_name,
                rust_path: inst_rust_path,
                is_generic: false,
                generics: syn::Generics::default(),
                type_params: Vec::new(),
                const_params: Vec::new(),
                loc: structs.get(&name).and_then(|o| o.loc.clone()),
            },
        );
    }
    let snapshot = structs.clone();
    for sd in structs.values_mut() {
        if sd.is_generic {
            continue;
        }
        for f in &mut sd.fields {
            f.ty = rewrite_ty_struct_insts(&f.ty, &snapshot);
        }
    }
    for c in components.values_mut() {
        if c.is_generic {
            continue;
        }
        for f in &mut c.fields {
            f.ty = rewrite_ty_struct_insts(&f.ty, &snapshot);
        }
        for a in &mut c.actions {
            for (_, t) in &mut a.args {
                *t = rewrite_ty_struct_insts(t, &snapshot);
            }
            a.ret = rewrite_ty_struct_insts(&a.ret, &snapshot);
        }
    }
    for h in helper_fns.values_mut() {
        for (_, t) in &mut h.args {
            *t = rewrite_ty_struct_insts(t, &snapshot);
        }
        h.ret = rewrite_ty_struct_insts(&h.ret, &snapshot);
    }
    for inst in instantiations.iter_mut() {
        for t in &mut inst.type_args {
            *t = rewrite_ty_struct_insts(t, &snapshot);
        }
    }
    for pm in plain_methods.values_mut() {
        for (_, t) in &mut pm.args {
            *t = rewrite_ty_struct_insts(t, &snapshot);
        }
        pm.ret = rewrite_ty_struct_insts(&pm.ret, &snapshot);
    }
}


/// Rewrite `Ty::Struct(original)` (a `Self` return/arg) to the
/// specialized instantiation name, recursively. Without this,
/// fallback wrappers write `*mut BypassQueueCL` (missing
/// generics) instead of `*mut BypassQueueCL<FetchPkt, 2>`.
fn rewrite_self_ty(ty: &Ty, original: &str, mangled: &str) -> Ty {
    match ty {
        Ty::Struct(n) if n == original || n == "Self" => Ty::Struct(mangled.to_string()),
        Ty::CompHandle(n) if n == original || n == "Self" => {
            Ty::CompHandle(mangled.to_string())
        }
        Ty::Array(e, l) => Ty::Array(Box::new(rewrite_self_ty(e, original, mangled)), l.clone()),
        Ty::Slice(e) => Ty::Slice(Box::new(rewrite_self_ty(e, original, mangled))),
        Ty::Vec(e) => Ty::Vec(Box::new(rewrite_self_ty(e, original, mangled))),
        Ty::VecDeque(e) => Ty::VecDeque(Box::new(rewrite_self_ty(e, original, mangled))),
        Ty::Box(e) => Ty::Box(Box::new(rewrite_self_ty(e, original, mangled))),
        Ty::Option(e) => Ty::Option(Box::new(rewrite_self_ty(e, original, mangled))),
        Ty::Pending(e) => Ty::Pending(Box::new(rewrite_self_ty(e, original, mangled))),
        Ty::Next(e) => Ty::Next(Box::new(rewrite_self_ty(e, original, mangled))),
        Ty::Poison(e) => Ty::Poison(Box::new(rewrite_self_ty(e, original, mangled))),
        Ty::Probe(e) => Ty::Probe(Box::new(rewrite_self_ty(e, original, mangled))),
        Ty::ProbeState(e) => Ty::ProbeState(Box::new(rewrite_self_ty(e, original, mangled))),
        Ty::ProbeVal(e) => Ty::ProbeVal(Box::new(rewrite_self_ty(e, original, mangled))),
        Ty::Ref(e) => Ty::Ref(Box::new(rewrite_self_ty(e, original, mangled))),
        Ty::RefMut(e) => Ty::RefMut(Box::new(rewrite_self_ty(e, original, mangled))),
        Ty::PendingBatch(e, l) => {
            Ty::PendingBatch(Box::new(rewrite_self_ty(e, original, mangled)), l.clone())
        }
        Ty::Caller(a, r) => Ty::Caller(
            Box::new(rewrite_self_ty(a, original, mangled)),
            Box::new(rewrite_self_ty(r, original, mangled)),
        ),
        Ty::LatencyCaller(a, r) => Ty::LatencyCaller(
            Box::new(rewrite_self_ty(a, original, mangled)),
            Box::new(rewrite_self_ty(r, original, mangled)),
        ),
        Ty::Tuple(es) => Ty::Tuple(
            es.iter()
                .map(|e| rewrite_self_ty(e, original, mangled))
                .collect(),
        ),
        Ty::StructInst(n, ts, cs) => Ty::StructInst(
            n.clone(),
            ts.iter()
                .map(|t| rewrite_self_ty(t, original, mangled))
                .collect(),
            cs.clone(),
        ),
        Ty::EnumInst(n, ts, cs) => Ty::EnumInst(
            n.clone(),
            ts.iter()
                .map(|t| rewrite_self_ty(t, original, mangled))
                .collect(),
            cs.clone(),
        ),
        Ty::Result(a, b) => Ty::Result(
            Box::new(rewrite_self_ty(a, original, mangled)),
            Box::new(rewrite_self_ty(b, original, mangled)),
        ),
        Ty::HashMap(k, v) => Ty::HashMap(
            Box::new(rewrite_self_ty(k, original, mangled)),
            Box::new(rewrite_self_ty(v, original, mangled)),
        ),
        _ => ty.clone(),
    }
}

fn specialize_plain_methods(
    _structs: &BTreeMap<String, StructDef>,
    components: &BTreeMap<String, ComponentDef>,
    instantiations: &[Instantiation],
    plain_methods: &mut BTreeMap<(String, String), PlainMethodDef>,
) {
    let mut additions: Vec<((String, String), PlainMethodDef)> = Vec::new();
    for inst in instantiations {
        let Some(gcomp) = components.get(&inst.comp_name) else {
            continue;
        };
        if !gcomp.is_generic {
            continue;
        }
        let type_map: FastMap<String, Ty> = gcomp
            .type_params
            .iter()
            .cloned()
            .zip(inst.type_args.iter().cloned())
            .collect();
        let const_map: FastMap<String, i128> = gcomp
            .const_params
            .iter()
            .cloned()
            .zip(inst.const_args.iter().map(|(_, _, v)| *v))
            .collect();
        let existing: Vec<((String, String), PlainMethodDef)> = plain_methods
            .iter()
            .filter(|((c, _), _)| c == &inst.comp_name)
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        for ((_, mname), pm) in existing {
            let args = pm
                .args
                .iter()
                .map(|(n, t)| {
                    (
                        n.clone(),
                        rewrite_self_ty(
                            &subst_ty(t, &type_map, &const_map),
                            &inst.comp_name,
                            &inst.mangled,
                        ),
                    )
                })
                .collect();
            let ret = rewrite_self_ty(
                &subst_ty(&pm.ret, &type_map, &const_map),
                &inst.comp_name,
                &inst.mangled,
            );
            additions.push((
                (inst.mangled.clone(), mname.clone()),
                PlainMethodDef {
                    comp: inst.mangled.clone(),
                    base_comp: pm.base_comp.clone(),
                    const_args: inst.const_args.clone(),
                    type_args: gcomp
                        .type_params
                        .iter()
                        .cloned()
                        .zip(inst.type_args.iter().cloned())
                        .collect(),
                    name: mname,
                    self_kind: pm.self_kind,
                    args,
                    ret,
                    body: pm.body.clone(),
                    body_info: pm.body_info.clone(),
                    vis: pm.vis.clone(),
                    sig: pm.sig.clone(),
                    line: pm.line,
                    col: pm.col,
                    file: pm.file.clone(),
                },
            ));
        }
    }
    for (k, v) in additions {
        plain_methods.entry(k).or_insert(v);
    }
}

/// Specialize generic-enum plain methods per collected
/// instantiation, mirroring `specialize_plain_methods` for
/// components. The unspecialized body cannot resolve
/// payload handles depending on the enum's const arguments
/// (`L1CPredHandle<C,G,H>::perf` borrows
/// `CompHandle<GshL1T<C,G,H>>`, whose specialization is
/// ambiguous without C/G/H); each specialized copy carries
/// the concrete const/type arguments for codegen and is
/// keyed by the mangled instantiation name, which is also
/// the dispatch key at call sites (receiver EnumInst args).
/// Collect generic-enum instantiations named by concrete
/// types after generic-struct specialization (specialized
/// struct/component fields, plain-method and helper
/// signatures). The instantiation collector walk only
/// reaches fields of non-generic structs (plus seeded TB
/// roots), so an enum field of a generic composite struct
/// (`FrontendV2::l1_cpred: L1CPredHandle<GSH_CTRS, ..>`)
/// is only concrete once that struct is specialized.
fn collect_enum_instantiations_from_types(
    enums: &BTreeMap<String, EnumDef>,
    structs: &BTreeMap<String, StructDef>,
    components: &BTreeMap<String, ComponentDef>,
    plain_methods: &BTreeMap<(String, String), PlainMethodDef>,
    generic_plain_methods: &BTreeMap<(String, String), PlainMethodDef>,
    helper_fns: &BTreeMap<String, HelperDef>,
    struct_instantiations: &[StructInstantiation],
    type_items: &[(Vec<String>, syn::ItemType)],
    generic_structs: &BTreeMap<String, GenericStructInfo>,
    const_vals: &FastMap<String, i128>,
    out: &mut Vec<EnumInstantiation>,
) {
    fn walk(
        ty: &Ty,
        enums: &BTreeMap<String, EnumDef>,
        out: &mut Vec<EnumInstantiation>,
        seen: &mut FastSet<String>,
    ) {
        match ty {
            Ty::EnumInst(name, type_args, const_args) => {
                if let Some(ed) = enums.get(name) {
                    if ed.is_generic
                        && type_args.len() == ed.type_params.len()
                        && const_args.len() == ed.const_params.len()
                        && (!type_args.is_empty() || !const_args.is_empty())
                    {
                        let vals: Option<Vec<i128>> = const_args
                            .iter()
                            .map(|c| match c {
                                crate::types::ArrayLen::Const(v) => {
                                    Some(*v as i128)
                                }
                                _ => None,
                            })
                            .collect();
                        if let Some(vals) = vals {
                            let mangled =
                                enum_inst_mangled(name, type_args, &vals);
                            if seen.insert(mangled.clone()) {
                                out.push(EnumInstantiation {
                                    base: name.clone(),
                                    type_args: type_args.clone(),
                                    const_args: ed
                                        .const_params
                                        .iter()
                                        .cloned()
                                        .zip(vals.iter())
                                        .map(|((n, t), v)| (n, t, *v))
                                        .collect(),
                                    mangled,
                                });
                            }
                        }
                    }
                }
                for t in type_args {
                    walk(t, enums, out, seen);
                }
            }
            Ty::Array(e, _)
            | Ty::Slice(e)
            | Ty::Vec(e)
            | Ty::VecDeque(e)
            | Ty::Box(e)
            | Ty::Option(e)
            | Ty::Ref(e)
            | Ty::RefMut(e)
            | Ty::Pending(e)
            | Ty::Next(e)
            | Ty::Poison(e)
            | Ty::Probe(e)
            | Ty::ProbeState(e)
            | Ty::ProbeVal(e)
            | Ty::PendingBatch(e, _) => walk(e, enums, out, seen),
            Ty::Tuple(elems) => {
                for e in elems {
                    walk(e, enums, out, seen);
                }
            }
            Ty::Caller(a, r)
            | Ty::LatencyCaller(a, r)
            | Ty::Result(a, r)
            | Ty::HashMap(a, r) => {
                walk(a, enums, out, seen);
                walk(r, enums, out, seen);
            }
            Ty::StructInst(_, type_args, _) => {
                for t in type_args {
                    walk(t, enums, out, seen);
                }
            }
            _ => {}
        }
    }
    let mut seen: FastSet<String> =
        out.iter().map(|i| i.mangled.clone()).collect();
    for sd in structs.values() {
        if sd.is_generic {
            continue;
        }
        for f in &sd.fields {
            walk(&f.ty, enums, out, &mut seen);
        }
    }
    for comp in components.values() {
        if comp.is_generic {
            continue;
        }
        for f in &comp.fields {
            walk(&f.ty, enums, out, &mut seen);
        }
        for a in &comp.actions {
            for (_, t) in &a.args {
                walk(t, enums, out, &mut seen);
            }
            walk(&a.ret, enums, out, &mut seen);
        }
    }
    for pm in plain_methods.values().chain(generic_plain_methods.values()) {
        for (_, t) in &pm.args {
            walk(t, enums, out, &mut seen);
        }
        walk(&pm.ret, enums, out, &mut seen);
    }
    for h in helper_fns.values() {
        if h.is_generic {
            continue;
        }
        for (_, t) in &h.args {
            walk(t, enums, out, &mut seen);
        }
        walk(&h.ret, enums, out, &mut seen);
    }
    // Generic composite structs at collected instantiations
    // and at their default instantiation: an enum field
    // (`FrontendV2::l1_cpred`) is concrete under either,
    // even when no specialized StructDef was materialized
    // (unseeded TB reaches FrontendV2 only through
    // plaincall monomorphization). Extra copies are
    // harmless: dispatch keys on exact arguments.
    let walk_struct_fields = |sd: &StructDef,
                              type_map: &FastMap<String, Ty>,
                              const_map: &FastMap<String, i128>,
                              out: &mut Vec<EnumInstantiation>,
                              seen: &mut FastSet<String>| {
        for f in &sd.fields {
            let ty = subst_ty(&f.ty, type_map, const_map);
            walk(&ty, enums, out, seen);
        }
    };
    for si in struct_instantiations {
        if let Some(sd) = structs.get(&si.base) {
            if sd.is_generic
                && si.type_args.len() == sd.type_params.len()
                && si.const_args.len() == sd.const_params.len()
            {
                let type_map: FastMap<String, Ty> = sd
                    .type_params
                    .iter()
                    .cloned()
                    .zip(si.type_args.iter().cloned())
                    .collect();
                let const_map: FastMap<String, i128> = sd
                    .const_params
                    .iter()
                    .cloned()
                    .zip(si.const_args.iter().copied())
                    .collect();
                walk_struct_fields(sd, &type_map, &const_map, out, &mut seen);
            }
        }
    }
    for sd in structs.values() {
        if !sd.is_generic {
            continue;
        }
        let mut type_map: FastMap<String, Ty> = FastMap::default();
        let mut const_map: FastMap<String, i128> = FastMap::default();
        let mut ok = true;
        for param in &sd.generics.params {
            match param {
                syn::GenericParam::Const(cp) => match &cp.default {
                    Some(d) => match eval_const_int(d, const_vals) {
                        Ok(v) => {
                            const_map.insert(cp.ident.to_string(), v);
                        }
                        Err(_) => {
                            ok = false;
                            break;
                        }
                    },
                    None => {
                        ok = false;
                        break;
                    }
                },
                syn::GenericParam::Type(tp) => match &tp.default {
                    Some(dty) => {
                        let struct_names: FastSet<String> =
                            structs.keys().cloned().collect();
                        let enum_names: FastSet<String> =
                            enums.keys().cloned().collect();
                        match resolve_type_with_generics(
                            dty,
                            const_vals,
                            &struct_names,
                            &enum_names,
                            None,
                            &FastSet::default(),
                            &FastSet::default(),
                            generic_structs,
                        ) {
                            Ok(t) => {
                                type_map.insert(tp.ident.to_string(), t);
                            }
                            Err(_) => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    None => {
                        ok = false;
                        break;
                    }
                },
                _ => {}
            }
        }
        if ok {
            walk_struct_fields(sd, &type_map, &const_map, out, &mut seen);
        }
    }
    // Concrete type aliases (`type FeT = FrontendV2<1, 8,
    // ..>`, `type Handle = L1CPredHandle<..>`): walk the
    // resolved target, expanding one level of generic
    // struct fields.
    {
        let struct_names: FastSet<String> = structs.keys().cloned().collect();
        let enum_names: FastSet<String> = enums.keys().cloned().collect();
        for (_, item) in type_items {
            if !item.generics.params.is_empty() {
                continue;
            }
            let Ok(ty) = resolve_type_with_generics(
                &item.ty,
                const_vals,
                &struct_names,
                &enum_names,
                None,
                &FastSet::default(),
                &FastSet::default(),
                generic_structs,
            ) else {
                continue;
            };
            walk(&ty, enums, out, &mut seen);
            if let Ty::StructInst(name, type_args, const_args) = &ty {
                if let Some(sd) = structs.get(name) {
                    if sd.is_generic
                        && type_args.len() == sd.type_params.len()
                        && const_args.len() == sd.const_params.len()
                    {
                        let vals: Option<Vec<i128>> = const_args
                            .iter()
                            .map(|c| match c {
                                crate::types::ArrayLen::Const(v) => {
                                    Some(*v as i128)
                                }
                                _ => None,
                            })
                            .collect();
                        if let Some(vals) = vals {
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
                                .zip(vals.iter().copied())
                                .collect();
                            walk_struct_fields(
                                sd,
                                &type_map,
                                &const_map,
                                out,
                                &mut seen,
                            );
                        }
                    }
                }
            }
        }
    }
}

fn specialize_enum_plain_methods(
    enums: &BTreeMap<String, EnumDef>,
    enum_instantiations: &[EnumInstantiation],
    plain_methods: &mut BTreeMap<(String, String), PlainMethodDef>,
) {
    let mut additions: Vec<((String, String), PlainMethodDef)> = Vec::new();
    for inst in enum_instantiations {
        let Some(ed) = enums.get(&inst.base) else {
            continue;
        };
        if !ed.is_generic {
            continue;
        }
        let type_map: FastMap<String, Ty> = ed
            .type_params
            .iter()
            .cloned()
            .zip(inst.type_args.iter().cloned())
            .collect();
        let const_map: FastMap<String, i128> = inst
            .const_args
            .iter()
            .map(|(n, _, v)| (n.clone(), *v))
            .collect();
        let existing: Vec<((String, String), PlainMethodDef)> = plain_methods
            .iter()
            .filter(|((c, _), _)| c == &inst.base)
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        for ((_, mname), pm) in existing {
            let args = pm
                .args
                .iter()
                .map(|(n, t)| {
                    (
                        n.clone(),
                        rewrite_self_ty(
                            &subst_ty(t, &type_map, &const_map),
                            &inst.base,
                            &inst.mangled,
                        ),
                    )
                })
                .collect();
            let ret = rewrite_self_ty(
                &subst_ty(&pm.ret, &type_map, &const_map),
                &inst.base,
                &inst.mangled,
            );
            additions.push((
                (inst.mangled.clone(), mname.clone()),
                PlainMethodDef {
                    comp: inst.mangled.clone(),
                    base_comp: inst.base.clone(),
                    const_args: inst.const_args.clone(),
                    type_args: ed
                        .type_params
                        .iter()
                        .cloned()
                        .zip(inst.type_args.iter().cloned())
                        .collect(),
                    name: mname,
                    self_kind: pm.self_kind,
                    args,
                    ret,
                    body: pm.body.clone(),
                    body_info: pm.body_info.clone(),
                    vis: pm.vis.clone(),
                    sig: pm.sig.clone(),
                    line: pm.line,
                    col: pm.col,
                    file: pm.file.clone(),
                },
            ));
        }
    }
    for (k, v) in additions {
        plain_methods.entry(k).or_insert(v);
    }
}

fn resolve_use_module(path: &[String], current: &[String]) -> Option<(Vec<String>, String)> {
    if path.is_empty() {
        return None;
    }
    let mut segs = path.to_vec();
    let name = segs.pop()?;
    let mut module: Vec<String> = Vec::new();
    let mut i = 0usize;
    match segs.get(0).map(|s| s.as_str()) {
        Some("crate") => {
            i = 1;
        }
        Some("self") => {
            module = current.to_vec();
            i = 1;
        }
        Some("super") => {
            module = current.to_vec();
            while segs.get(i).map(|s| s.as_str()) == Some("super") {
                module.pop();
                i += 1;
            }
        }
        _ => return None,
    }
    module.extend(segs[i..].iter().cloned());
    Some((module, name))
}

fn collect_use_names(
    tree: &syn::UseTree,
    prefix: &[String],
    current: &[String],
    def_keys: &FastMap<(Vec<String>, String), String>,
    module_defs: &FastMap<Vec<String>, FastMap<String, String>>,
    imports: &FastMap<Vec<String>, FastMap<String, String>>,
    out: &mut FastMap<String, String>,
) {
    match tree {
        syn::UseTree::Path(p) => {
            let mut next = prefix.to_vec();
            next.push(p.ident.to_string());
            collect_use_names(&p.tree, &next, current, def_keys, module_defs, imports, out);
        }
        syn::UseTree::Name(n) => {
            let mut full = prefix.to_vec();
            full.push(n.ident.to_string());
            if let Some((module, name)) = resolve_use_module(&full, current) {
                if let Some(key) = def_keys.get(&(module.clone(), name.clone())) {
                    out.insert(name, key.clone());
                } else if let Some(key) = module_defs
                    .get(&module)
                    .and_then(|defs| defs.get(&name))
                    .or_else(|| imports.get(&module).and_then(|m| m.get(&name)))
                {
                    // Direct definition, or re-export through the
                    // target module's own imports (`use super::X`
                    // where X was imported by the parent).
                    out.insert(name, key.clone());
                }
            }
        }
        syn::UseTree::Rename(r) => {
            let mut full = prefix.to_vec();
            full.push(r.ident.to_string());
            if let Some((module, name)) = resolve_use_module(&full, current) {
                if let Some(key) = def_keys.get(&(module.clone(), name.clone())) {
                    out.insert(r.rename.to_string(), key.clone());
                } else if let Some(key) = module_defs
                    .get(&module)
                    .and_then(|defs| defs.get(&name))
                    .or_else(|| imports.get(&module).and_then(|m| m.get(&name)))
                {
                    out.insert(r.rename.to_string(), key.clone());
                }
            }
        }
        syn::UseTree::Glob(_) => {
            // `prefix` is the module path itself (not module +
            // name), so resolve it directly: strip crate, or
            // anchor self/super at the current module.
            let module: Option<Vec<String>> = match prefix.first().map(|s| s.as_str()) {
                Some("crate") => Some(prefix[1..].to_vec()),
                Some("self") => {
                    let mut m = current.to_vec();
                    m.extend(prefix[1..].iter().cloned());
                    Some(m)
                }
                Some("super") => {
                    let mut m = current.to_vec();
                    let mut i = 0;
                    while prefix.get(i).map(|s| s.as_str()) == Some("super") {
                        m.pop();
                        i += 1;
                    }
                    m.extend(prefix[i..].iter().cloned());
                    Some(m)
                }
                _ => None,
            };
            if let Some(module) = module {
                if let Some(defs) = module_defs.get(&module) {
                    for (k, v) in defs {
                        out.insert(k.clone(), v.clone());
                    }
                }
                if let Some(re) = imports.get(&module) {
                    for (k, v) in re {
                        out.entry(k.clone()).or_insert_with(|| v.clone());
                    }
                }
            }
        }
        syn::UseTree::Group(g) => {
            for t in &g.items {
                collect_use_names(t, prefix, current, def_keys, module_defs, imports, out);
            }
        }
    }
}

fn set_module_map(module_maps: &FastMap<Vec<String>, std::rc::Rc<FastMap<String, String>>>, path: &[String]) {
    // Rc clone: this is called per item during model build,
    // cloning the whole map each time was measurable.
    let map = module_maps
        .get(path)
        .cloned()
        .unwrap_or_else(|| std::rc::Rc::new(FastMap::default()));
    crate::types::set_name_map(map);
}

/// Name map for a free helper's module, mirroring codegen's
/// merged_name_map: a `pure` submodule sees its parent
/// module's names overlaid with its own imports (which win).
/// Helper signatures must resolve in this map — without it a
/// duplicate-named type imported by the pure module (Nova
/// `cl::types::TranslateReq`, also defined in
/// `cl::dtlb_probe`) resolved to `Ty::Opaque` and every
/// field access in the body fell back. Foreign
/// ratchet-stdlib helpers get an empty map.
fn set_helper_module_map(
    module_maps: &FastMap<Vec<String>, std::rc::Rc<FastMap<String, String>>>,
    module: Option<&str>,
) {
    let path: Vec<String> = match module {
        None => Vec::new(),
        Some(m) if m.starts_with("ratchet_stdlib") => {
            crate::types::set_name_map(std::rc::Rc::new(FastMap::default()));
            return;
        }
        Some(m) => m
            .trim_start_matches("crate::")
            .split("::")
            .filter(|x| !x.is_empty())
            .map(|x| x.to_string())
            .collect(),
    };
    if path.last().map(|x| x.as_str()) != Some("pure") {
        set_module_map(module_maps, &path);
        return;
    }
    let mut merged: FastMap<String, String> = FastMap::default();
    if let Some(parent) = module_maps.get(&path[..path.len() - 1]) {
        for (k, v) in parent.iter() {
            merged.insert(k.clone(), v.clone());
        }
    }
    if let Some(own) = module_maps.get(&path) {
        for (k, v) in own.iter() {
            merged.insert(k.clone(), v.clone());
        }
    }
    crate::types::set_name_map(std::rc::Rc::new(merged));
}

/// Full parse (no fragment cache, bodies present) but with
/// the instantiation-collection cache in `cache_dir`: the
/// signature-miss stub render re-parses fully, and collect
/// is its largest model-build phase.
pub fn parse_model_full_cached(
    paths: &[&Path],
    tree: bool,
    compile_plain_methods: bool,
    cache_dir: &Path,
) -> Result<Model, String> {
    parse_model_inner(paths, tree, compile_plain_methods, None, Some(cache_dir))
}

/// Locate the foreign ratchet-stdlib helpers source folded
/// into the model (pure helpers callable from CL bodies).
fn foreign_helpers_file(paths: &[&Path]) -> Option<PathBuf> {
    let mut roots: Vec<PathBuf> = Vec::new();
    for p in paths {
        let mut cur = p.parent().map(|x| x.to_path_buf());
        while let Some(c) = cur {
            roots.push(c.clone());
            cur = c.parent().map(|x| x.to_path_buf());
        }
    }
    if let Ok(cwd) = std::env::current_dir() {
        let mut cur = Some(cwd);
        while let Some(c) = cur {
            roots.push(c.clone());
            cur = c.parent().map(|x| x.to_path_buf());
        }
    }
    for r in roots {
        let cand = r.join("crates/ratchet-stdlib/src/helpers.rs");
        if cand.exists() {
            return Some(cand);
        }
    }
    None
}

/// Content hash of the foreign helpers source (0 when
/// none): model-build input not covered by header_hash.
fn foreign_helpers_hash(paths: &[&Path]) -> u64 {
    match foreign_helpers_file(paths) {
        Some(hp) => std::fs::read(&hp)
            .map(|b| crate::hash::fast_hash(&b))
            .unwrap_or(0),
        None => 0,
    }
}

/// Resident model reuse across body-only edits.
///
/// Model build (~0.14s of a warm Nova session emit) derives
/// everything from header tokens, the foreign helpers
/// source, and one body-derived input: generic-const
/// turbofish exprs in helper/action bodies, which feed
/// concrete-const specialization. So when a resident
/// session re-emits with an identical header_hash,
/// identical foreign_hash, identical body identity set
/// (name+position+container per body), and identical
/// turbofish exprs per body, the previous Model is exact
/// after refreshing its body references (bodies map, body
/// hashes, per-def body_info, source hash/files) and
/// blanking any real bodies it retained from a
/// fragment-miss parse (materialization then serves the
/// new body text, exactly as a fragment-hit parse does).
/// Anything else — header edit, span shift (body identity
/// change), turbofish change, ambiguous lookup, config
/// change — falls back to a full model build.
/// Disable with RATCHET_FRONTEND_NO_MODEL_REUSE=1.
#[derive(Clone, PartialEq, Eq)]
struct ResidentModelKey {
    roots: Vec<PathBuf>,
    recurse_mods: bool,
    compile_plain_methods: bool,
    cache_dir: PathBuf,
    header_hash: u64,
    foreign_hash: u64,
}

thread_local! {
    /// (key, model) for the last resident emit; the model
    /// is taken out while an emit owns it and stashed back
    /// by `stash_resident_model` on success.
    static RESIDENT_MODEL: std::cell::RefCell<Option<(ResidentModelKey, Option<Model>)>> =
        const { std::cell::RefCell::new(None) };
}

/// Return a model to the resident memo after a successful
/// emit. Rejected (dropped) when it is not the lazy model
/// the memo slot is waiting for (e.g. a full reparse).
pub fn stash_resident_model(model: Model) {
    if !crate::resident::enabled() || !model.lazy_bodies || model.body_lookup_failed {
        return;
    }
    RESIDENT_MODEL.with(|slot| {
        let mut slot = slot.borrow_mut();
        if let Some((key, held)) = slot.as_mut() {
            if held.is_none()
                && key.header_hash == model.header_hash
                && key.foreign_hash == model.foreign_hash
            {
                *held = Some(model);
            }
        }
    });
}

fn lookup_new_body(
    bodies: &FastMap<BodyKey, Vec<BodyEntry>>,
    container: &str,
    name: &str,
    line: usize,
    col: usize,
) -> Option<BodyInfo> {
    let entries = bodies.get(&(name.to_string(), line, col))?;
    let mut matching = entries.iter().filter(|e| e.container == container);
    if let Some(e) = matching.next() {
        if matching.next().is_none() {
            return Some(e.info.clone());
        }
        return None;
    }
    if entries.len() == 1 {
        return Some(entries[0].info.clone());
    }
    None
}

/// Body identity + turbofish equivalence between the
/// previous model's bodies and the new collect's. Hashes
/// and idents may differ (that is the edit); identities,
/// containers, and turbofish exprs may not.
fn bodies_equivalent(
    old: &FastMap<BodyKey, Vec<BodyEntry>>,
    new: &FastMap<BodyKey, Vec<BodyEntry>>,
) -> bool {
    if old.len() != new.len() {
        return false;
    }
    for (key, old_entries) in old {
        let Some(new_entries) = new.get(key) else {
            return false;
        };
        if old_entries.len() != new_entries.len() {
            return false;
        }
        for oe in old_entries {
            match new_entries.iter().find(|e| e.container == oe.container) {
                Some(ne) if ne.info.turbo == oe.info.turbo => {}
                _ => return false,
            }
        }
    }
    true
}

fn blank_one_body(
    container: &str,
    sig: &syn::Signature,
    block: &mut syn::Block,
    bodies: &FastMap<BodyKey, Vec<BodyEntry>>,
) {
    if block.stmts.is_empty() {
        return;
    }
    let pos = sig.ident.span().start();
    if lookup_new_body(bodies, container, &sig.ident.to_string(), pos.line, pos.column)
        .is_some()
    {
        block.stmts.clear();
    }
}

fn blank_impl_bodies(imp: &mut syn::ItemImpl, bodies: &FastMap<BodyKey, Vec<BodyEntry>>) {
    let container = impl_container(imp);
    for ii in &mut imp.items {
        if let syn::ImplItem::Fn(f) = ii {
            blank_one_body(&container, &f.sig, &mut f.block, bodies);
        }
    }
}

fn blank_trait_bodies(tr: &mut syn::ItemTrait, bodies: &FastMap<BodyKey, Vec<BodyEntry>>) {
    let container = tr.ident.to_string();
    for ti in &mut tr.items {
        if let syn::TraitItem::Fn(f) = ti {
            if let Some(b) = &mut f.default {
                blank_one_body(&container, &f.sig, b, bodies);
            }
        }
    }
}

fn blank_registered_bodies(
    item: &mut syn::Item,
    bodies: &FastMap<BodyKey, Vec<BodyEntry>>,
) {
    match item {
        syn::Item::Fn(f) => blank_one_body("", &f.sig, &mut f.block, bodies),
        syn::Item::Impl(imp) => blank_impl_bodies(imp, bodies),
        syn::Item::Trait(tr) => blank_trait_bodies(tr, bodies),
        syn::Item::Mod(m) => {
            if let Some((_, items)) = &mut m.content {
                for it in items {
                    blank_registered_bodies(it, bodies);
                }
            }
        }
        _ => {}
    }
}

fn is_param_let(stmt: &syn::Stmt) -> bool {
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
}

/// Validate that every per-def body_info in `model` can be
/// refreshed from `new_bodies`, then refresh in place and
/// blank retained real bodies. Returns false (model
/// unmutated in any way that matters: validation runs
/// before mutation) when a refresh lookup fails.
fn refresh_model_bodies(
    model: &mut Model,
    new_bodies: &FastMap<BodyKey, Vec<BodyEntry>>,
) -> bool {
    let base_of: FastMap<String, String> = model
        .instantiations
        .iter()
        .map(|i| (i.mangled.clone(), i.comp_name.clone()))
        .collect();
    let container_of = |comp: &str| -> String {
        base_of.get(comp).cloned().unwrap_or_else(|| comp.to_string())
    };
    // Validation pass.
    for comp in model.components.values() {
        let container = container_of(&comp.name);
        for a in &comp.actions {
            if a.body_info.is_some() {
                let pos = a.sig.ident.span().start();
                if lookup_new_body(
                    new_bodies,
                    &container,
                    &a.sig.ident.to_string(),
                    pos.line,
                    pos.column,
                )
                .is_none()
                {
                    return false;
                }
            }
        }
    }
    for pm in model
        .plain_methods
        .values()
        .chain(model.generic_plain_methods.values())
    {
        if pm.body_info.is_some() {
            let pos = pm.sig.ident.span().start();
            if lookup_new_body(
                new_bodies,
                &container_of(&pm.base_comp),
                &pm.sig.ident.to_string(),
                pos.line,
                pos.column,
            )
            .is_none()
            {
                return false;
            }
        }
    }
    let helper_container = |h: &HelperDef| -> String {
        match &h.module {
            Some(m) if m.starts_with("impl::") => m["impl::".len()..].to_string(),
            _ => String::new(),
        }
    };
    for h in model
        .helper_fns
        .values()
        .chain(model.helper_overloads.values().flatten())
    {
        if h.body_info.is_some()
            && lookup_new_body(
                new_bodies,
                &helper_container(h),
                &h.name,
                h.line,
                h.col.saturating_sub(1),
            )
            .is_none()
        {
            return false;
        }
    }
    // Mutation pass.
    for comp in model.components.values_mut() {
        let container = container_of(&comp.name);
        let method_kinds = comp.method_kinds.clone();
        for a in &mut comp.actions {
            if a.body_info.is_some() {
                let pos = a.sig.ident.span().start();
                let old_hash = a.body_info.as_ref().map(|i| i.hash);
                a.body_info = lookup_new_body(
                    new_bodies,
                    &container,
                    &a.sig.ident.to_string(),
                    pos.line,
                    pos.column,
                );
                a.body.stmts.clear();
                // Batch 5b: a body edit under resident reuse
                // re-derives the action summary (guard/family
                // are header data, unchanged by construction).
                let new_hash = a.body_info.as_ref().map(|i| i.hash);
                if new_hash != old_hash && a.kind != ActionKind::Probe {
                    let kind_str = match a.kind {
                        ActionKind::Callee => "callee",
                        ActionKind::Once => "once",
                        ActionKind::Commit => "commit",
                        ActionKind::Latency => "latency",
                        ActionKind::Probe => "pure",
                    };
                    let family_param = if a.family {
                        a.args.first().map(|(n, _)| n.clone())
                    } else {
                        None
                    };
                    let body = a
                        .body_info
                        .as_ref()
                        .and_then(|i| i.materialize().ok());
                    match body {
                        Some(body) => {
                            match ratchet_derive::derive_action_summary(
                                &a.name,
                                kind_str,
                                a.guard.as_ref(),
                                family_param.as_deref(),
                                &body,
                                &method_kinds,
                            ) {
                                Ok((summary, guard_summary)) => {
                                    a.summary = summary;
                                    a.guard_summary = guard_summary;
                                    a.summary_error = None;
                                }
                                Err(e) => {
                                    a.summary = Default::default();
                                    a.guard_summary = Default::default();
                                    a.summary_error = Some(e.to_string());
                                }
                            }
                        }
                        None => {
                            a.summary_error =
                                Some("summary re-derivation: body unavailable".to_string());
                        }
                    }
                }
            }
        }
    }
    for pm in model
        .plain_methods
        .values_mut()
        .chain(model.generic_plain_methods.values_mut())
    {
        if pm.body_info.is_some() {
            let pos = pm.sig.ident.span().start();
            pm.body_info = lookup_new_body(
                new_bodies,
                &container_of(&pm.base_comp),
                &pm.sig.ident.to_string(),
                pos.line,
                pos.column,
            );
            pm.body.stmts.clear();
        }
    }
    for h in model
        .helper_fns
        .values_mut()
        .chain(model.helper_overloads.values_mut().flatten())
    {
        if h.body_info.is_some() {
            h.body_info = lookup_new_body(
                new_bodies,
                &helper_container(h),
                &h.name,
                h.line,
                h.col.saturating_sub(1),
            );
            if let Some(body) = &mut h.body {
                // Keep only the synthesized param-pattern
                // prologue; codegen prepends it to the
                // materialized body.
                body.stmts.retain(|s| is_param_let(s));
            }
        }
    }
    for (_, item) in &mut model.module_items {
        blank_registered_bodies(item, new_bodies);
    }
    for imp in model
        .inherent_impls
        .iter_mut()
        .chain(model.trait_impls.iter_mut())
        .chain(model.cl_impls.iter_mut())
    {
        blank_impl_bodies(imp, new_bodies);
    }
    for tr in model
        .interface_traits
        .iter_mut()
        .chain(model.plain_traits.iter_mut())
    {
        blank_trait_bodies(tr, new_bodies);
    }
    for f in &mut model.spec_fns {
        blank_one_body("", &f.sig, &mut f.block, new_bodies);
    }
    true
}

fn parse_model_inner(
    paths: &[&Path],
    recurse_mods: bool,
    compile_plain_methods: bool,
    cache_dir: Option<&Path>,
    inst_cache_dir: Option<&Path>,
) -> Result<Model, String> {
    crate::types::set_allow_opaque(compile_plain_methods);
    let timing = std::env::var_os("RATCHET_FRONTEND_TIMING").is_some();
    let t_collect = std::time::Instant::now();
    // Collect, with header/body fragment cache when a cache
    // dir is given. Duplicate fn identity (name+position)
    // with different bodies makes lazy lookup ambiguous:
    // redo the collect with full parses (honest fallback).
    let collect_all = |cache_dir: Option<&Path>| -> Result<
        (
            Vec<(Vec<String>, syn::Item)>,
            Vec<u32>,
            FastSet<Vec<String>>,
            crate::hash::FastHasher,
            crate::hash::FastHasher,
            Vec<(String, u64)>,
            CollectCtx,
        ),
        String,
    > {
        let mut module_items: Vec<(Vec<String>, syn::Item)> = Vec::new();
        let mut item_files: Vec<u32> = Vec::new();
        let mut pure_paths: FastSet<Vec<String>> = FastSet::default();
        let mut seen: FastSet<PathBuf> = FastSet::default();
        let mut source_hash = crate::hash::FastHasher::new();
        let mut header_hash = crate::hash::FastHasher::new();
        let mut source_files: Vec<(String, u64)> = Vec::new();
        let mut ctx = CollectCtx {
            cache_dir: cache_dir.map(|d| d.to_path_buf()),
            bodies: FastMap::default(),
            lazy_bodies: false,
            ambiguous: false,
            lookup_failed: false,
            hits: 0,
            misses: 0,
        };
        for p in paths {
            collect_items(p, recurse_mods, &mut seen, &[], &mut module_items, &mut item_files, &mut pure_paths, &mut source_hash, &mut header_hash, &mut source_files, &mut ctx)?;
        }
        Ok((module_items, item_files, pure_paths, source_hash, header_hash, source_files, ctx))
    };
    let (module_items, item_files, pure_paths, source_hash, header_hash, source_files, mut ctx) =
        collect_all(cache_dir)?;
    let (module_items, item_files, pure_paths, source_hash, header_hash, source_files, ctx) =
        if ctx.ambiguous && ctx.lazy_bodies {
            if timing {
                eprintln!("timing parse cache: ambiguous fn identity, full reparse");
            }
            collect_all(None)?
        } else {
            if ctx.ambiguous {
                // Full bodies present; just don't trust lookup.
                ctx.bodies.clear();
            }
            (module_items, item_files, pure_paths, source_hash, header_hash, source_files, ctx)
        };
    let mut body_ctx = ctx;

    if timing {
        eprintln!(
            "timing parse collect(syn): {:.3}s (fragment hits {} misses {} lazy {})",
            t_collect.elapsed().as_secs_f64(),
            body_ctx.hits,
            body_ctx.misses,
            body_ctx.lazy_bodies
        );
    }
    let foreign_hash = foreign_helpers_hash(paths);
    // Resident model reuse (see ResidentModelKey): exact
    // when headers, foreign helpers, body identities, and
    // turbofish exprs are unchanged; refresh body refs and
    // skip model build entirely.
    let resident_key = if crate::resident::enabled()
        && cache_dir.is_some()
        && crate::parse_cache::cache_enabled()
        && std::env::var_os("RATCHET_FRONTEND_NO_MODEL_REUSE").is_none()
    {
        let roots: Option<Vec<PathBuf>> =
            paths.iter().map(|p| p.canonicalize().ok()).collect();
        roots.map(|roots| ResidentModelKey {
            roots,
            recurse_mods,
            compile_plain_methods,
            cache_dir: cache_dir.unwrap().to_path_buf(),
            header_hash: header_hash.finish(),
            foreign_hash,
        })
    } else {
        None
    };
    if let Some(key) = &resident_key {
        if body_ctx.lazy_bodies && !body_ctx.ambiguous && !body_ctx.lookup_failed {
            let held = RESIDENT_MODEL.with(|slot| {
                let mut slot = slot.borrow_mut();
                match slot.as_mut() {
                    Some((k, held)) if k == key => held.take(),
                    _ => None,
                }
            });
            if let Some(mut model) = held {
                let same_files = model.source_files.len() == source_files.len()
                    && model
                        .source_files
                        .iter()
                        .zip(source_files.iter())
                        .all(|(a, b)| a.0 == b.0);
                if model.lazy_bodies
                    && !model.body_lookup_failed
                    && same_files
                    && bodies_equivalent(&model.bodies, &body_ctx.bodies)
                    && refresh_model_bodies(&mut model, &body_ctx.bodies)
                {
                    model.body_hashes = body_ctx
                        .bodies
                        .iter()
                        .map(|(k, es)| {
                            (
                                k.clone(),
                                es.iter()
                                    .map(|e| (e.container.clone(), e.info.hash))
                                    .collect(),
                            )
                        })
                        .collect();
                    model.bodies = body_ctx.bodies;
                    model.source_hash = source_hash.finish();
                    model.source_files = source_files;
                    crate::types::set_type_aliases(&model.type_items);
                    RESIDENT_MODEL.with(|slot| {
                        *slot.borrow_mut() = Some((key.clone(), None));
                    });
                    if timing {
                        eprintln!("timing parse model-build: 0.000s (reused)");
                    }
                    return Ok(model);
                }
                // Not reusable for this state; drop it. The
                // fresh build below re-registers the slot.
            }
        }
    }
    let t_model = std::time::Instant::now();
    #[allow(unused_assignments)]
    let mut t_phase = std::time::Instant::now();
    macro_rules! phase {
        ($name:expr) => {
            if timing {
                eprintln!("timing model {}: {:.3}s", $name, t_phase.elapsed().as_secs_f64());
            }
            let _ = std::mem::replace(&mut t_phase, std::time::Instant::now());
        };
    }
    let mut struct_items: Vec<(Vec<String>, syn::ItemStruct)> = Vec::new();
    let mut enum_items: Vec<(Vec<String>, syn::ItemEnum)> = Vec::new();
    let mut const_items: Vec<(Vec<String>, syn::ItemConst)> = Vec::new();
    let mut const_paths: BTreeMap<String, String> = BTreeMap::new();
    let mut type_items: Vec<(Vec<String>, syn::ItemType)> = Vec::new();
    let mut plain_fns: Vec<String> = Vec::new();
    let inline_mods: Vec<syn::ItemMod> = Vec::new();
    let mut raw_helpers: Vec<(Option<String>, syn::ItemFn)> = Vec::new();
    let mut spec_fns: Vec<syn::ItemFn> = Vec::new();
    let mut interface_traits: Vec<syn::ItemTrait> = Vec::new();
    let mut plain_traits: Vec<syn::ItemTrait> = Vec::new();
    let mut inherent_impls: Vec<syn::ItemImpl> = Vec::new();
    let mut trait_impls: Vec<syn::ItemImpl> = Vec::new();
    let mut cl_impls: Vec<syn::ItemImpl> = Vec::new();
    let mut struct_names: FastSet<String> = FastSet::default();
    let mut enum_names: FastSet<String> = FastSet::default();

    let mut item_paths: FastMap<String, Vec<String>> = FastMap::default();
    // Definition-site files for KDB source locations:
    // (module path, type name) -> parsed file, and
    // (owner type, method name) -> impl file.
    let mut type_files: FastMap<(Vec<String>, String), String> = FastMap::default();
    let mut method_files: FastMap<(String, String), String> = FastMap::default();
    for (idx, (path, item)) in module_items.iter().enumerate() {
        let item_file = item_files
            .get(idx)
            .and_then(|&fi| source_files.get(fi as usize))
            .map(|(p, _)| p.clone())
            .unwrap_or_default();
        match item {
            syn::Item::Struct(s) => {
                let name = s.ident.to_string();
                type_files.insert((path.clone(), name.clone()), item_file.clone());
                struct_names.insert(name.clone());
                item_paths.entry(name).or_insert_with(|| path.clone());
                struct_items.push((path.clone(), s.clone()));
            }
            syn::Item::Enum(e) => {
                let name = e.ident.to_string();
                type_files.insert((path.clone(), name.clone()), item_file.clone());
                enum_names.insert(name.clone());
                item_paths.entry(name).or_insert_with(|| path.clone());
                enum_items.push((path.clone(), e.clone()));
            }
            syn::Item::Const(c) => {
                let cname = c.ident.to_string();
                let cpath = if path.is_empty() {
                    cname.clone()
                } else {
                    format!("crate::{}::{}", path.join("::"), cname)
                };
                const_paths.insert(cname, cpath);
                const_items.push((path.clone(), c.clone()));
            }
            syn::Item::Type(t) => type_items.push((path.clone(), t.clone())),
            syn::Item::Fn(f) => {
                if has_attr(&f.attrs, "spec") {
                    spec_fns.push(f.clone());
                } else {
                    let module = if path.is_empty() {
                        None
                    } else {
                        Some(format!("crate::{}", path.join("::")))
                    };
                    raw_helpers.push((module, f.clone()));
                    plain_fns.push(f.sig.ident.to_string());
                }
            }
            syn::Item::Trait(t) => {
                if has_attr(&t.attrs, "cl_interface") {
                    interface_traits.push(t.clone());
                } else {
                    plain_traits.push(t.clone());
                }
            }
            syn::Item::Impl(imp) => {
                if let Some(owner) = type_name(&imp.self_ty) {
                    for ii in &imp.items {
                        if let syn::ImplItem::Fn(f) = ii {
                            method_files.insert(
                                (owner.clone(), f.sig.ident.to_string()),
                                item_file.clone(),
                            );
                        }
                    }
                }
                if has_attr(&imp.attrs, "cl_impl") {
                    cl_impls.push(imp.clone());
                } else if imp.trait_.is_none() {
                    inherent_impls.push(imp.clone());
                } else {
                    trait_impls.push(imp.clone());
                }
            }
            _ => {}
        }
    }

    phase!("classify");
    let plain_type_items: Vec<syn::ItemType> = type_items.iter().map(|(_, t)| t.clone()).collect();
    crate::types::set_type_aliases(&plain_type_items);
    let mut type_aliases: FastMap<String, String> = FastMap::default();
    for (_, t) in &type_items {
        if let syn::Type::Path(tp) = &*t.ty {
            if let Some(seg) = tp.path.segments.last() {
                type_aliases.insert(t.ident.to_string(), seg.ident.to_string());
            }
        }
    }

    let mut alias_defs: BTreeMap<String, AliasDef> = BTreeMap::new();
    for (path, t) in &type_items {
        let name = t.ident.to_string();
        let target_name = match &*t.ty {
            syn::Type::Path(tp) => tp
                .path
                .segments
                .last()
                .map(|seg| seg.ident.to_string())
                .unwrap_or_default(),
            _ => String::new(),
        };
        let params: Vec<(bool, String)> = t
            .generics
            .params
            .iter()
            .filter_map(|p| match p {
                syn::GenericParam::Type(tp) => Some((false, tp.ident.to_string())),
                syn::GenericParam::Const(cp) => Some((true, cp.ident.to_string())),
                _ => None,
            })
            .collect();
        let rust_path = if path.is_empty() {
            name.clone()
        } else {
            format!("crate::{}::{}", path.join("::"), name)
        };
        match alias_defs.get_mut(&name) {
            Some(existing) => {
                existing.ambiguous = true;
            }
            None => {
                alias_defs.insert(
                    name.clone(),
                    AliasDef {
                        name,
                        module_path: path.clone(),
                        rust_path,
                        target_name,
                        params,
                        ambiguous: false,
                    },
                );
            }
        }
    }

    // Module-aware name resolution: qualify struct/enum names that are
    // defined in more than one module, and map each module's local names
    // (definitions + `use` imports) to those unique keys.
    let mut def_counts: FastMap<String, usize> = FastMap::default();
    for (_, s) in &struct_items {
        *def_counts.entry(s.ident.to_string()).or_default() += 1;
    }
    for (_, e) in &enum_items {
        *def_counts.entry(e.ident.to_string()).or_default() += 1;
    }
    let mut def_keys: FastMap<(Vec<String>, String), String> = FastMap::default();
    let mut module_defs: FastMap<Vec<String>, FastMap<String, String>> = FastMap::default();
    for (path, s) in &struct_items {
        let name = s.ident.to_string();
        let key = if def_counts.get(&name).copied().unwrap_or(0) > 1 {
            if path.is_empty() { name.clone() } else { format!("{}::{}", path.join("::"), name) }
        } else {
            name.clone()
        };
        def_keys.insert((path.clone(), name.clone()), key.clone());
        module_defs.entry(path.clone()).or_default().insert(name, key);
    }
    for (path, e) in &enum_items {
        let name = e.ident.to_string();
        let key = if def_counts.get(&name).copied().unwrap_or(0) > 1 {
            if path.is_empty() { name.clone() } else { format!("{}::{}", path.join("::"), name) }
        } else {
            name.clone()
        };
        def_keys.insert((path.clone(), name.clone()), key.clone());
        module_defs.entry(path.clone()).or_default().insert(name, key);
    }
    for (path, c) in &const_items {
        module_defs.entry(path.clone()).or_default().insert(c.ident.to_string(), c.ident.to_string());
    }
    for (path, t) in &type_items {
        module_defs.entry(path.clone()).or_default().insert(t.ident.to_string(), t.ident.to_string());
    }
    let mut module_imports: FastMap<Vec<String>, FastMap<String, String>> = FastMap::default();
    for (path, item) in &module_items {
        if let syn::Item::Use(u) = item {
            let mut out = FastMap::default();
            collect_use_names(&u.tree, &[], path, &def_keys, &module_defs, &FastMap::default(), &mut out);
            let entry = module_imports.entry(path.clone()).or_default();
            for (k, v) in out {
                entry.insert(k, v);
            }
        }
    }
    let mut module_maps: FastMap<Vec<String>, std::rc::Rc<FastMap<String, String>>> = FastMap::default();
    let mut all_paths: FastSet<Vec<String>> = FastSet::default();
    for (path, _) in &module_items {
        all_paths.insert(path.clone());
    }
    for path in all_paths {
        let mut map: FastMap<String, String> = FastMap::default();
        if let Some(imports) = module_imports.get(&path) {
            for (k, v) in imports {
                map.insert(k.clone(), v.clone());
            }
        }
        if let Some(defs) = module_defs.get(&path) {
            for (k, v) in defs {
                map.insert(k.clone(), v.clone());
            }
        }
        module_maps.insert(path, std::rc::Rc::new(map));
    }

    let mut struct_names: FastSet<String> = FastSet::default();
    let mut enum_names: FastSet<String> = FastSet::default();
    for (path, s) in &struct_items {
        if let Some(k) = def_keys.get(&(path.clone(), s.ident.to_string())) {
            struct_names.insert(k.clone());
        }
    }
    for (path, e) in &enum_items {
        if let Some(k) = def_keys.get(&(path.clone(), e.ident.to_string())) {
            enum_names.insert(k.clone());
        }
    }

    phase!("module-maps");
    let mut generic_structs: BTreeMap<String, GenericStructInfo> = BTreeMap::new();
    for (path, s) in &struct_items {
        if has_attr(&s.attrs, "cl_component") {
            continue;
        }
        let (tps, cps) = generic_params(&s.generics);
        if tps.is_empty() && cps.is_empty() {
            continue;
        }
        let mut params = Vec::new();
        let mut defaults = Vec::new();
        let mut type_defaults = Vec::new();
        for p in &s.generics.params {
            match p {
                syn::GenericParam::Type(t) => {
                    params.push((false, t.ident.to_string()));
                    defaults.push(None);
                    type_defaults.push(t.default.clone());
                }
                syn::GenericParam::Const(c) => {
                    params.push((true, c.ident.to_string()));
                    defaults.push(c.default.clone());
                    type_defaults.push(None);
                }
                _ => {}
            }
        }
        let key = def_keys
            .get(&(path.clone(), s.ident.to_string()))
            .cloned()
            .unwrap_or_else(|| s.ident.to_string());
        generic_structs.insert(
            key,
            GenericStructInfo { params, defaults, type_defaults, is_enum: false },
        );
    }

    let mut consts: BTreeMap<String, ConstDef> = BTreeMap::new();
    // Evaluate each const definition separately: the same name
    // can be defined in several modules with different values
    // (Nova `AMO_OP_ADD` is 0 in cl::types, 1 in
    // cl::lsq_v2::store_unit), and a bare-name value map
    // silently conflates them. Env per definition: qualified
    // keys for every valued def, bare names for defs in the
    // same module and for unambiguous names.
    let mut const_counts: FastMap<String, usize> = FastMap::default();
    for (_, c) in &const_items {
        *const_counts.entry(c.ident.to_string()).or_default() += 1;
    }
    let qualified_key = |path: &[String], name: &str| -> String {
        if path.is_empty() {
            name.to_string()
        } else {
            format!("{}::{}", path.join("::"), name)
        }
    };
    // Declared const types for the typed const evaluator:
    // width-sensitive methods (next_power_of_two,
    // leading_zeros, checked_*, ...) need the receiver
    // width, which the i128 value map alone does not carry.
    // Types are known before values resolve. Qualified keys
    // for every def; a bare name only when every def of that
    // name agrees on the type, so a bare lookup can never
    // pick a wrong width. Scalar types resolve without
    // const values; a type that needs them (array length)
    // stays Unknown and simply gives no width information.
    let mut const_decl_tys: FastMap<(Vec<String>, String), Ty> = FastMap::default();
    let mut const_types_env: FastMap<String, Ty> = FastMap::default();
    {
        let mut bare_tys: FastMap<String, Option<Ty>> = FastMap::default();
        for (path, c) in &const_items {
            set_module_map(&module_maps, path);
            let name = c.ident.to_string();
            let ty = resolve_type_with_generics(
                &c.ty,
                &FastMap::default(),
                &struct_names,
                &enum_names,
                None,
                &FastSet::default(),
                &FastSet::default(),
                &generic_structs,
            )
            .unwrap_or(Ty::Unknown);
            const_types_env.insert(qualified_key(path, &name), ty.clone());
            match bare_tys.get(&name) {
                None => {
                    bare_tys.insert(name.clone(), Some(ty.clone()));
                }
                Some(Some(prev)) if *prev != ty => {
                    bare_tys.insert(name.clone(), None);
                }
                _ => {}
            }
            const_decl_tys.insert((path.clone(), name), ty);
        }
        for (name, ty) in bare_tys {
            if let Some(ty) = ty {
                const_types_env.insert(name, ty);
            }
        }
    }
    let mut const_def_vals: FastMap<(Vec<String>, String), i128> = FastMap::default();
    // Incremental per-module eval envs. Rebuilding the env
    // (and bare-agree map) for every unresolved const was
    // O(consts^2) hash inserts (~0.5s on Nova warm emit).
    // Envs are built lazily per module from current values,
    // then updated in place on each resolution, so env
    // contents at each eval match the rebuild semantics:
    // qualified keys for every valued def; bare name when
    // same-module, unambiguous, or all valued defs agree.
    let mut const_envs: FastMap<Vec<String>, FastMap<String, i128>> = FastMap::default();
    let bare_agree_of = |vals: &FastMap<(Vec<String>, String), i128>,
                         name: &str|
     -> Option<i128> {
        let mut agree: Option<Option<i128>> = None;
        for ((_, n), v) in vals {
            if n == name {
                match agree {
                    None => agree = Some(Some(*v)),
                    Some(Some(prev)) if prev != *v => agree = Some(None),
                    _ => {}
                }
            }
        }
        agree.flatten()
    };
    for _ in 0..const_items.len().max(1) {
        let mut changed = false;
        for (path, c) in &const_items {
            let name = c.ident.to_string();
            if const_def_vals.contains_key(&(path.clone(), name.clone())) {
                continue;
            }
            if !const_envs.contains_key(path) {
                let mut bare_agree: FastMap<String, Option<i128>> = FastMap::default();
                for ((_, n), v) in &const_def_vals {
                    match bare_agree.get(n) {
                        None => {
                            bare_agree.insert(n.clone(), Some(*v));
                        }
                        Some(Some(prev)) if *prev != *v => {
                            bare_agree.insert(n.clone(), None);
                        }
                        _ => {}
                    }
                }
                let mut env: FastMap<String, i128> = FastMap::default();
                for ((p, n), v) in &const_def_vals {
                    env.insert(qualified_key(p, n), *v);
                    if p == path
                        || const_counts.get(n).copied().unwrap_or(0) <= 1
                        || bare_agree.get(n).copied().flatten() == Some(*v)
                    {
                        env.insert(n.clone(), *v);
                    }
                }
                const_envs.insert(path.clone(), env);
            }
            set_module_map(&module_maps, path);
            let decl_ty = const_decl_tys.get(&(path.clone(), name.clone()));
            let expected = decl_ty.filter(|t| **t != Ty::Unknown);
            let resolved = {
                let env = const_envs.get(path).unwrap();
                eval_const_int_typed(&c.expr, env, Some(&const_types_env), expected)
                    .ok()
                    .map(|(v, _)| v)
            }
            .or_else(|| {
                // Struct-const field projection:
                // `NODE_ID_BITS = PRODUCTION_PROFILE.node_id_bits`
                // where PRODUCTION_PROFILE is a struct-literal
                // const. The i128 const env cannot hold the
                // struct value, so project the field
                // initializer out of the defining const and
                // evaluate it in its defining module's env.
                // Chains through other struct consts and
                // `..REST` update syntax follow; ambiguous
                // base names stay unresolved.
                fn strip(e: &syn::Expr) -> &syn::Expr {
                    match e {
                        syn::Expr::Paren(p) => strip(&p.expr),
                        syn::Expr::Group(g) => strip(&g.expr),
                        e => e,
                    }
                }
                let syn::Expr::Field(f) = strip(&c.expr) else {
                    return None;
                };
                let syn::Member::Named(field) = &f.member else {
                    return None;
                };
                let field = field.to_string();
                // (defining path, initializer expr) to search
                // for `field`, following const-to-const chains.
                let mut search: Vec<(Vec<String>, syn::Expr)> = Vec::new();
                {
                    let syn::Expr::Path(p) = strip(&f.base) else {
                        return None;
                    };
                    let segs: Vec<String> = p
                        .path
                        .segments
                        .iter()
                        .map(|s| s.ident.to_string())
                        .collect();
                    let base_name = segs.last()?.clone();
                    let mut cands: Vec<&(Vec<String>, syn::ItemConst)> = const_items
                        .iter()
                        .filter(|(_, cc)| cc.ident == base_name)
                        .collect();
                    if segs.len() > 1 {
                        let want: Vec<&str> = segs[..segs.len() - 1]
                            .iter()
                            .map(|s| s.as_str())
                            .filter(|s| *s != "crate")
                            .collect();
                        cands.retain(|(pp, _)| {
                            pp.len() >= want.len()
                                && pp[pp.len() - want.len()..]
                                    .iter()
                                    .map(|s| s.as_str())
                                    .eq(want.iter().copied())
                        });
                    } else if cands.iter().any(|(pp, _)| pp == path) {
                        cands.retain(|(pp, _)| pp == path);
                    } else {
                        let resolved = crate::types::resolve_name(&base_name);
                        let matching: Vec<_> = cands
                            .iter()
                            .filter(|(pp, _)| {
                                qualified_key(pp, &base_name) == resolved
                            })
                            .cloned()
                            .collect();
                        if !matching.is_empty() {
                            cands = matching;
                        }
                    }
                    if cands.len() != 1 {
                        return None;
                    }
                    let (pp, cc) = cands[0];
                    search.push((pp.clone(), (*cc.expr).clone()));
                }
                for _ in 0..8 {
                    let (def_path, init) = search.pop()?;
                    match strip(&init) {
                        syn::Expr::Struct(s) => {
                            for fv in &s.fields {
                                if let syn::Member::Named(id) = &fv.member {
                                    if id == &field {
                                        let env = const_envs
                                            .get(&def_path)
                                            .unwrap_or_else(|| {
                                                const_envs.get(path).unwrap()
                                            });
                                        set_module_map(&module_maps, &def_path);
                                        let v = eval_const_int_typed(
                                            &fv.expr,
                                            env,
                                            Some(&const_types_env),
                                            expected,
                                        )
                                        .ok()
                                        .map(|(v, _)| v);
                                        set_module_map(&module_maps, path);
                                        return v;
                                    }
                                }
                            }
                            // `..REST`: field may come from rest.
                            if let Some(rest) = &s.rest {
                                search.push((def_path, (**rest).clone()));
                                continue;
                            }
                            return None;
                        }
                        syn::Expr::Path(p) => {
                            // Chain: `const B: S = A;` then B.field.
                            let base_name =
                                p.path.segments.last()?.ident.to_string();
                            let mut cands: Vec<&(Vec<String>, syn::ItemConst)> =
                                const_items
                                    .iter()
                                    .filter(|(_, cc)| cc.ident == base_name)
                                    .collect();
                            if cands.iter().any(|(pp, _)| *pp == def_path) {
                                cands.retain(|(pp, _)| *pp == def_path);
                            }
                            if cands.len() != 1 {
                                return None;
                            }
                            let (pp, cc) = cands[0];
                            search.push((pp.clone(), (*cc.expr).clone()));
                        }
                        _ => return None,
                    }
                }
                None
            });
            if let Some(v) = resolved {
                const_def_vals.insert((path.clone(), name.clone()), v);
                changed = true;
                // Update every live env with the new def.
                let agree = bare_agree_of(&const_def_vals, &name);
                let unambiguous = const_counts.get(&name).copied().unwrap_or(0) <= 1;
                for (epath, env) in const_envs.iter_mut() {
                    env.insert(qualified_key(path, &name), v);
                    if epath == path || unambiguous {
                        env.insert(name.clone(), v);
                    } else if let Some(av) = agree {
                        env.insert(name.clone(), av);
                    } else if env.get(&name).is_some()
                        && !const_def_vals.contains_key(&(epath.clone(), name.clone()))
                    {
                        // Valued defs now disagree: bare name
                        // no longer resolves in other modules
                        // (unless it is that module's own def,
                        // handled by epath == path / own-def
                        // check above).
                        env.remove(&name);
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    // Value map for later type resolution: qualified keys for
    // every def, bare names only when unambiguous (or all
    // defs agree). Bare references resolve through the
    // module name map to the qualified key.
    let mut const_vals: FastMap<String, i128> = FastMap::default();
    {
        let mut bare_vals: FastMap<String, Option<i128>> = FastMap::default();
        for ((path, name), v) in &const_def_vals {
            const_vals.insert(qualified_key(path, name), *v);
            match bare_vals.get(name) {
                None => {
                    bare_vals.insert(name.clone(), Some(*v));
                }
                Some(Some(prev)) if *prev != *v => {
                    bare_vals.insert(name.clone(), None);
                }
                _ => {}
            }
        }
        for (name, v) in bare_vals {
            if let Some(v) = v {
                const_vals.insert(name, v);
            }
        }
    }
    let mut const_defs: Vec<(Vec<String>, String, ConstDef)> = Vec::new();
    for (path, c) in &const_items {
        set_module_map(&module_maps, path);
        let name = c.ident.to_string();
        let ty = resolve_type_with_generics(
            &c.ty,
            &const_vals,
            &struct_names,
            &enum_names,
            None,
            &FastSet::default(),
            &FastSet::default(),
            &generic_structs,
        )
        .unwrap_or(Ty::Unknown);
        let value_known = const_def_vals.contains_key(&(path.clone(), name.clone()));
        let value = const_def_vals
            .get(&(path.clone(), name.clone()))
            .copied()
            .unwrap_or(0);
        const_defs.push((path.clone(), name.clone(), ConstDef { name: name.clone(), ty: ty.clone(), value, value_known }));
        consts.insert(name.clone(), ConstDef { name, ty, value, value_known });
    }

    // Qualify duplicate consts that differ (non-scalar values
    // with different types, e.g. two `TRANSLATE_REQ_EMPTY`, or
    // scalar values/types that disagree, e.g. `AMO_OP_ADD`)
    // so each module gets its own key; identical duplicates
    // keep the bare key.
    let mut const_differ: FastSet<String> = FastSet::default();
    {
        let mut first: FastMap<String, (Ty, i128)> = FastMap::default();
        for (_, name, cd) in &const_defs {
            if !cd.ty.is_scalar() || !cd.value_known {
                // Unknown-value consts are read through a
                // per-definition stub shim, so duplicates
                // must not share a key even when their
                // placeholder values agree.
                const_differ.insert(name.clone());
            }
            match first.get(name) {
                None => {
                    first.insert(name.clone(), (cd.ty.clone(), cd.value));
                }
                Some((t, v)) if *t != cd.ty || *v != cd.value => {
                    const_differ.insert(name.clone());
                }
                _ => {}
            }
        }
    }
    let mut const_keys: FastMap<(Vec<String>, String), String> = FastMap::default();
    for (path, c) in &const_items {
        let name = c.ident.to_string();
        let key = if const_counts.get(&name).copied().unwrap_or(0) > 1
            && const_differ.contains(&name)
            && !path.is_empty()
        {
            format!("{}::{}", path.join("::"), name)
        } else {
            name.clone()
        };
        const_keys.insert((path.clone(), name), key);
    }
    let mut new_consts: BTreeMap<String, ConstDef> = BTreeMap::new();
    let mut new_const_paths: BTreeMap<String, String> = BTreeMap::new();
    for (path, name, cd) in &const_defs {
        let key = const_keys
            .get(&(path.clone(), name.clone()))
            .cloned()
            .unwrap_or_else(|| name.clone());
        let mut cd2 = cd.clone();
        cd2.name = key.clone();
        new_consts.insert(key.clone(), cd2);
        let cpath = if path.is_empty() {
            key.clone()
        } else {
            format!("crate::{}::{}", path.join("::"), name)
        };
        new_const_paths.insert(key.clone(), cpath);
        module_defs
            .entry(path.clone())
            .or_default()
            .insert(name.clone(), key);
    }
    consts = new_consts;
    const_paths = new_const_paths;
    let consts_by_module: BTreeMap<(Vec<String>, String), ConstDef> = const_defs
        .iter()
        .map(|(path, name, cd)| ((path.clone(), name.clone()), cd.clone()))
        .collect();
    // Rebuild imports/maps so references to qualified consts resolve.
    module_imports.clear();
    // Fixpoint: re-exports (`use super::X`, glob of a module
    // that itself imports) resolve through the target
    // module's imports, which may be collected later.
    for _ in 0..8 {
        let mut changed = false;
        for (path, item) in &module_items {
            if let syn::Item::Use(u) = item {
                let mut out = FastMap::default();
                collect_use_names(
                    &u.tree,
                    &[],
                    path,
                    &def_keys,
                    &module_defs,
                    &module_imports,
                    &mut out,
                );
                let entry = module_imports.entry(path.clone()).or_default();
                for (k, v) in out {
                    if entry.get(&k) != Some(&v) {
                        entry.insert(k, v);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    module_maps.clear();
    let mut all_paths2: FastSet<Vec<String>> = FastSet::default();
    for (path, _) in &module_items {
        all_paths2.insert(path.clone());
    }
    for path in all_paths2 {
        let mut map: FastMap<String, String> = FastMap::default();
        if let Some(imports) = module_imports.get(&path) {
            for (k, v) in imports {
                map.insert(k.clone(), v.clone());
            }
        }
        if let Some(defs) = module_defs.get(&path) {
            for (k, v) in defs {
                map.insert(k.clone(), v.clone());
            }
        }
        module_maps.insert(path, std::rc::Rc::new(map));
    }

    phase!("consts");
    let mut enums: BTreeMap<String, EnumDef> = BTreeMap::new();
    for (path, e) in &enum_items {
        set_module_map(&module_maps, path);
        let name = e.ident.to_string();
        let key = def_keys
            .get(&(path.clone(), name.clone()))
            .cloned()
            .unwrap_or_else(|| name.clone());
        let (type_params, const_params) = generic_params(&e.generics);
        let tp_set: FastSet<String> = type_params.iter().cloned().collect();
        let cp_set: FastSet<String> = const_params.iter().cloned().collect();
        let is_generic = !type_params.is_empty() || !const_params.is_empty();
        let mut variants = Vec::new();
        let mut discriminants: Vec<Option<i128>> = Vec::new();
        let mut prev_disc: Option<i128> = Some(-1);
        let mut variant_fields: BTreeMap<String, Vec<Ty>> = BTreeMap::new();
        let mut variant_field_tys_syn: BTreeMap<String, Vec<syn::Type>> =
            BTreeMap::new();
        let mut variant_named: BTreeMap<String, bool> = BTreeMap::new();
        let mut variant_field_names: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let enum_file = type_files
            .get(&(path.clone(), name.clone()))
            .cloned()
            .unwrap_or_default();
        let mut variant_locs: BTreeMap<String, Option<SrcLoc>> = BTreeMap::new();
        let mut variant_field_locs: BTreeMap<String, Vec<Option<SrcLoc>>> = BTreeMap::new();
        let mut default_variant: Option<String> = None;
        let mut ok = true;
        for v in &e.variants {
            if has_attr(&v.attrs, "default") {
                default_variant = Some(v.ident.to_string());
            }
            let vname = v.ident.to_string();
            let mut fields = Vec::new();
            let named = matches!(v.fields, syn::Fields::Named(_));
            let field_iter: Vec<&syn::Field> = match &v.fields {
                syn::Fields::Unit => Vec::new(),
                syn::Fields::Unnamed(fs) => fs.unnamed.iter().collect(),
                syn::Fields::Named(fs) => fs.named.iter().collect(),
            };
            let field_names: Vec<String> = field_iter
                .iter()
                .map(|f| f.ident.as_ref().map(|i| i.to_string()).unwrap_or_default())
                .collect();
            for f in &field_iter {
                match resolve_type_with_generics(
                    &f.ty,
                    &const_vals,
                    &struct_names,
                    &enum_names,
                    Some(&name),
                    &tp_set,
                    &cp_set,
                    &generic_structs,
                ) {
                    Ok(t) => fields.push(t),
                    Err(_) => {
                        ok = false;
                        break;
                    }
                }
            }
            if !ok {
                break;
            }
            let disc = match &v.discriminant {
                Some((_, expr)) => eval_const_int(expr, &const_vals).ok(),
                None => prev_disc.map(|d| d + 1),
            };
            prev_disc = disc;
            variants.push(vname.clone());
            discriminants.push(disc);
            variant_field_tys_syn.insert(
                vname.clone(),
                field_iter.iter().map(|f| f.ty.clone()).collect(),
            );
            variant_fields.insert(vname.clone(), fields);
            variant_locs.insert(vname.clone(), SrcLoc::at(&enum_file, v.ident.span()));
            variant_field_locs.insert(
                vname.clone(),
                field_iter
                    .iter()
                    .map(|f| {
                        f.ident
                            .as_ref()
                            .and_then(|id| SrcLoc::at(&enum_file, id.span()))
                    })
                    .collect(),
            );
            variant_field_names.insert(vname.clone(), field_names);
            variant_named.insert(vname, named);
        }
        if ok {
            let rust_path = if path.is_empty() {
                name.clone()
            } else {
                format!("crate::{}::{}", path.join("::"), name)
            };
            enums.insert(
                key.clone(),
                EnumDef {
                    name: key.clone(),
                    cl_trace: has_cl_trace_derive(&e.attrs),
                    derive_default: has_derive(&e.attrs, "Default"),
                    default_variant,
                    variants,
                    discriminants,
                    variant_fields,
                    variant_named,
                    variant_field_names,
                    rust_path,
                    is_generic,
                    type_params: type_params.clone(),
                    const_params: e
                        .generics
                        .params
                        .iter()
                        .filter_map(|p| match p {
                            syn::GenericParam::Const(c) => Some((
                                c.ident.to_string(),
                                resolve_type_with_generics(
                                    &c.ty,
                                    &const_vals,
                                    &struct_names,
                                    &enum_names,
                                    None,
                                    &FastSet::default(),
                                    &FastSet::default(),
                                    &generic_structs,
                                )
                                .unwrap_or(Ty::Int(
                                    crate::types::IntTy::usize(),
                                )),
                            )),
                            _ => None,
                        })
                        .collect(),
                    variant_field_tys_syn,
                    loc: SrcLoc::at(&enum_file, e.ident.span()),
                    variant_locs,
                    variant_field_locs,
                },
            );
            if is_generic {
                let mut params = Vec::new();
                let mut defaults = Vec::new();
                let mut type_defaults = Vec::new();
                for p in &e.generics.params {
                    match p {
                        syn::GenericParam::Type(t) => {
                            params.push((false, t.ident.to_string()));
                            defaults.push(None);
                            type_defaults.push(t.default.clone());
                        }
                        syn::GenericParam::Const(c) => {
                            params.push((true, c.ident.to_string()));
                            defaults.push(c.default.clone());
                            type_defaults.push(None);
                        }
                        _ => {}
                    }
                }
                generic_structs.insert(
                    name,
                    GenericStructInfo { params, defaults, type_defaults, is_enum: true },
                );
            }
        }
    }

    let mut structs: BTreeMap<String, StructDef> = BTreeMap::new();
    let mut supported_struct_items: Vec<syn::ItemStruct> = Vec::new();
    let mut supported_enum_items: Vec<syn::ItemEnum> = Vec::new();
    let mut skipped: Vec<String> = Vec::new();
    // Named probe-construct errors: an unsupported or
    // malformed probe/ProbeVal form must fail the emit
    // by name, never silently skip the component (rc=0
    // with a stub that does not compile).
    let mut probe_errors: Vec<String> = Vec::new();

    for (path, s) in &struct_items {
        set_module_map(&module_maps, path);
        let name = s.ident.to_string();
        let key = def_keys
            .get(&(path.clone(), name.clone()))
            .cloned()
            .unwrap_or_else(|| name.clone());
        let is_component = has_attr(&s.attrs, "cl_component");
        let (type_params, const_params) = generic_params(&s.generics);
        let tp_set: FastSet<String> = type_params.iter().cloned().collect();
        let cp_set: FastSet<String> = const_params.iter().cloned().collect();
        let is_generic = !type_params.is_empty() || !const_params.is_empty();
        let mut fields = Vec::new();
        let mut ok = true;
        for (fi, f) in s.fields.iter().enumerate() {
            let fname = match &f.ident {
                Some(id) => id.to_string(),
                None => fi.to_string(),
            };
            let ty = match resolve_type_with_generics(
                &f.ty,
                &const_vals,
                &struct_names,
                &enum_names,
                Some(&key),
                &tp_set,
                &cp_set,
                &generic_structs,
            ) {
                Ok(t) => t,
                Err(e) => {
                    if type_mentions_probe(&f.ty) || has_attr(&f.attrs, "probe") {
                        probe_errors.push(format!(
                            "probe: {name} field {fname}: unsupported probe type: {e}"
                        ));
                    }
                    ok = false;
                    break;
                }
            };
            let (probe_expr, probe_target, probe_state, probe_default) = parse_probe_attrs(&f.attrs);
            let struct_file = type_files
                .get(&(path.clone(), name.clone()))
                .cloned()
                .unwrap_or_default();
            fields.push(FieldDef {
                name: fname,
                ty,
                class: field_class(&f.attrs),
                probe_expr,
                probe_target,
                probe_state,
                probe_default,
                loc: f
                    .ident
                    .as_ref()
                    .and_then(|id| SrcLoc::at(&struct_file, id.span())),
            });
        }
        if !ok {
            skipped.push(name);
            continue;
        }
        let rust_path = if path.is_empty() {
            name.clone()
        } else {
            format!("crate::{}::{}", path.join("::"), name)
        };
        item_paths.insert(key.clone(), path.clone());
        structs.insert(
            key.clone(),
            StructDef {
                name: key.clone(),
                is_component,
                cl_trace: has_cl_trace_derive(&s.attrs),
                derive_default: has_derive(&s.attrs, "Default"),
                fields,
                rust_name: rust_name_for(&name, &s.generics),
                rust_path,
                is_generic,
                generics: s.generics.clone(),
                type_params,
                const_params,
                loc: SrcLoc::at(
                    type_files
                        .get(&(path.clone(), name.clone()))
                        .map(|s| s.as_str())
                        .unwrap_or(""),
                    s.ident.span(),
                ),
            },
        );
        if !is_component && path.is_empty() {
            supported_struct_items.push(s.clone());
        }
    }

    for (path, e) in &enum_items {
        let key = def_keys
            .get(&(path.clone(), e.ident.to_string()))
            .cloned()
            .unwrap_or_else(|| e.ident.to_string());
        if enums.contains_key(&key) {
            supported_enum_items.push(e.clone());
        }
    }


    let supported_struct_names: FastSet<String> = structs.keys().cloned().collect();
    let mut component_skipped: Vec<String> = Vec::new();
    for (path, s) in &struct_items {
        set_module_map(&module_maps, path);
        let name = s.ident.to_string();
        let key = def_keys
            .get(&(path.clone(), name.clone()))
            .cloned()
            .unwrap_or_else(|| name.clone());
        if !structs.get(&key).map(|d| d.is_component).unwrap_or(false) {
            continue;
        }
        let (type_params, const_params) = generic_params(&s.generics);
        let tp_set: FastSet<String> = type_params.iter().cloned().collect();
        let cp_set: FastSet<String> = const_params.iter().cloned().collect();
        let mut ok = true;
        let mut fields = Vec::new();
        for f in &s.fields {
            let fname = match &f.ident {
                Some(id) => id.to_string(),
                None => {
                    ok = false;
                    break;
                }
            };
            let ty = match resolve_type_with_generics(
                &f.ty,
                &const_vals,
                &supported_struct_names,
                &enum_names,
                Some(&key),
                &tp_set,
                &cp_set,
                &generic_structs,
            ) {
                Ok(t) => t,
                Err(e) => {
                    if type_mentions_probe(&f.ty) || has_attr(&f.attrs, "probe") {
                        probe_errors.push(format!(
                            "probe: {name} field {fname}: unsupported probe type: {e}"
                        ));
                    }
                    ok = false;
                    break;
                }
            };
            let (probe_expr, probe_target, probe_state, probe_default) = parse_probe_attrs(&f.attrs);
            let comp_file = type_files
                .get(&(path.clone(), name.clone()))
                .cloned()
                .unwrap_or_default();
            fields.push(FieldDef {
                name: fname,
                ty,
                class: field_class(&f.attrs),
                probe_expr,
                probe_target,
                probe_state,
                probe_default,
                loc: f
                    .ident
                    .as_ref()
                    .and_then(|id| SrcLoc::at(&comp_file, id.span())),
            });
        }
        if !ok {
            component_skipped.push(key);
        } else if let Some(sd) = structs.get_mut(&key) {
            sd.fields = fields;
        }
    }
    for name in &component_skipped {
        structs.remove(name);
        skipped.push(name.clone());
    }
    let supported_struct_names: FastSet<String> = structs.keys().cloned().collect();
    let mut payload_skipped: Vec<String> = Vec::new();
    for (name, sd) in &structs {
        if sd.is_component {
            continue;
        }
        if sd
            .fields
            .iter()
            .any(|f| ty_refs_missing(&f.ty, &supported_struct_names))
        {
            payload_skipped.push(name.clone());
        }
    }
    for name in &payload_skipped {
        structs.remove(name);
        skipped.push(name.clone());
    }
    supported_struct_items.retain(|s| {
        let n = s.ident.to_string();
        structs.contains_key(&n) && !structs.get(&n).map(|d| d.is_component).unwrap_or(false)
    });

    phase!("structs-enums");
    let mut components: BTreeMap<String, ComponentDef> = BTreeMap::new();
    let mut component_struct_items: Vec<syn::ItemStruct> = Vec::new();
    let mut supported_cl_impls: Vec<syn::ItemImpl> = Vec::new();
    let mut supported_inherent_impls: Vec<syn::ItemImpl> = Vec::new();
    let mut supported_names: FastSet<String> = FastSet::default();
    for (name, sd) in &structs {
        if sd.is_component {
            supported_names.insert(name.clone());
        }
    }
    for (path, s) in &struct_items {
        let name = s.ident.to_string();
        let key = def_keys
            .get(&(path.clone(), name))
            .cloned()
            .unwrap_or_else(|| s.ident.to_string());
        if structs.get(&key).map(|d| d.is_component).unwrap_or(false) {
            component_struct_items.push(s.clone());
        }
    }

    for (name, sd) in &structs {
        if !sd.is_component {
            continue;
        }
        let comp_map_path = item_paths.get(name).cloned().unwrap_or_default();
        set_module_map(&module_maps, &comp_map_path);
        let (type_params, const_params) = generic_params(&sd.generics);
        let tp_set: FastSet<String> = type_params.iter().cloned().collect();
        let cp_set: FastSet<String> = const_params.iter().cloned().collect();
        let mut const_param_types = Vec::new();
        for p in &sd.generics.params {
            if let syn::GenericParam::Const(c) = p {
                let cname = c.ident.to_string();
                let cty = resolve_type_with_generics(
                    &c.ty,
                    &const_vals,
                    &supported_struct_names,
                    &enum_names,
                    Some(name),
                    &FastSet::default(),
                    &FastSet::default(),
                    &generic_structs,
                )
                .unwrap_or(Ty::Int(crate::types::IntTy::usize()));
                const_param_types.push((cname, cty));
            }
        }
        let comp_impl = cl_impls
            .iter()
            .find(|imp| type_name(&imp.self_ty).as_deref() == Some(name.as_str()));
        let mut actions = Vec::new();
        if let Some(imp) = comp_impl {
            for ii in &imp.items {
                let syn::ImplItem::Fn(f) = ii else {
                    continue;
                };
                let Some(kind) = parse_action_kind(&f.attrs) else {
                    continue;
                };
                let is_generic_comp = !tp_set.is_empty() || !cp_set.is_empty();
                if kind == ActionKind::Latency && is_generic_comp {
                    continue;
                }
                let self_kind = parse_self_kind(&f.sig);
                let args = match parse_args(
                    &f.sig,
                    &const_vals,
                    &supported_struct_names,
                    &enum_names,
                    name,
                    &tp_set,
                    &cp_set,
                    &generic_structs,
                ) {
                    Ok(a) => a,
                    Err(e) => {
                        if kind == ActionKind::Latency {
                            continue;
                        }
                        return Err(format!("component {name} action {}: {e}", f.sig.ident));
                    }
                };
                let ret = match parse_ret(
                    &f.sig,
                    &const_vals,
                    &supported_struct_names,
                    &enum_names,
                    name,
                    &tp_set,
                    &cp_set,
                    &generic_structs,
                ) {
                    Ok(r) => r,
                    Err(e) => {
                        if kind == ActionKind::Latency {
                            continue;
                        }
                        return Err(format!("component {name} action {}: {e}", f.sig.ident));
                    }
                };
                let pos = f.sig.ident.span().start();
                actions.push(ActionDef {
                    name: f.sig.ident.to_string(),
                    kind,
                    self_kind,
                    args,
                    ret,
                    body: f.block.clone(),
                    body_info: body_ctx.lookup(name, &f.sig.ident.to_string(), pos.line, pos.column),
                    vis: f.vis.clone(),
                    sig: f.sig.clone(),
                    line: pos.line,
                    col: pos.column + 1,
                    file: method_files
                        .get(&(name.clone(), f.sig.ident.to_string()))
                        .cloned()
                        .filter(|s| !s.is_empty()),
                    guard: None,
                    summary: Default::default(),
                    guard_summary: Default::default(),
                    callee_vis: None,
                    family: false,
                    latency: None,
                    summary_error: None,
                });
            }
        }
        // Batch 5b: derive guard/summary per action with
        // ratchet-derive's Deriver over materialized bodies
        // (pure-method bodies stay blank: only their kind is
        // consulted). Derivation failure is recorded per
        // action, not fatal here: stub derive expansion
        // reports the same error when it runs.
        let mut method_kinds: Vec<(String, String)> = Vec::new();
        if let Some(imp) = comp_impl {
            let mut synth_imp = imp.clone();
            for ii in &mut synth_imp.items {
                let syn::ImplItem::Fn(f) = ii else { continue };
                let kind_str = match parse_action_kind(&f.attrs) {
                    Some(ActionKind::Callee) => "callee",
                    Some(ActionKind::Once) => "once",
                    Some(ActionKind::Commit) => "commit",
                    Some(ActionKind::Latency) => "latency",
                    _ => "pure",
                };
                method_kinds.push((f.sig.ident.to_string(), kind_str.to_string()));
                if kind_str != "pure" && f.block.stmts.is_empty() {
                    let pos = f.sig.ident.span().start();
                    if let Some(info) =
                        body_ctx.lookup(name, &f.sig.ident.to_string(), pos.line, pos.column)
                    {
                        if let Ok(block) = info.materialize() {
                            f.block = block;
                        }
                    }
                }
            }
            match ratchet_derive::derive_impl_summaries(&synth_imp) {
                Ok(summaries) => {
                    for a in &mut actions {
                        if let Some(sm) = summaries.iter().find(|x| x.name == a.name) {
                            a.guard = sm.guard.clone();
                            a.summary = sm.summary.clone();
                            a.guard_summary = sm.guard_summary.clone();
                            a.callee_vis = sm.vis.clone();
                            a.family = sm.family;
                            a.latency = sm.latency.clone();
                        }
                    }
                }
                Err(e) => {
                    let msg = e.to_string();
                    for a in &mut actions {
                        a.summary_error = Some(msg.clone());
                    }
                }
            }
        }
        let is_generic_comp = !tp_set.is_empty() || !cp_set.is_empty();
        {
            for f in &sd.fields {
                if f.class != FieldClass::Probe {
                    if matches!(f.ty, Ty::Probe(_) | Ty::ProbeState(_)) {
                        probe_errors.push(format!(
                            "probe: {name} field {}: Probe/ProbeState field without a #[probe(..)] attribute",
                            f.name
                        ));
                    }
                    continue;
                }
                if f.probe_state {
                    if !matches!(f.ty, Ty::ProbeState(_)) {
                        probe_errors.push(format!(
                            "probe: {name} field {}: #[probe(state, ..)] requires a ProbeState<T> field",
                            f.name
                        ));
                    }
                    if f.probe_default.is_none() {
                        probe_errors.push(format!(
                            "probe: {name} field {}: stateful probe requires default = ..",
                            f.name
                        ));
                    }
                    if f.probe_expr.is_some() || f.probe_target.is_some() {
                        probe_errors.push(format!(
                            "probe: {name} field {}: stateful probe takes no expr/target",
                            f.name
                        ));
                    }
                    // Stateful probes maintain their cell via
                    // probe! updates; no evaluator action.
                    continue;
                }
                let Ty::Probe(inner) = &f.ty else {
                    probe_errors.push(format!(
                        "probe: {name} field {}: probe field must be Probe<T> (computed/rw) or ProbeState<T> with #[probe(state, ..)]",
                        f.name
                    ));
                    continue;
                };
                if f.probe_expr.is_none() && f.probe_target.is_none() {
                    probe_errors.push(format!(
                        "probe: {name} field {}: probe requires expr = .., target = .. with rw, or state with default = ..",
                        f.name
                    ));
                    continue;
                }
                if is_generic_comp {
                    continue;
                }
                let aname = format!("__cl_probe_{}", f.name);
                let ident = syn::Ident::new(&aname, proc_macro2::Span::call_site());
                let sig: syn::Signature = syn::parse_quote!(fn #ident(&self));
                if let Some(expr) = &f.probe_expr {
                    let body: syn::Block = syn::parse_quote!({ #expr });
                    let pos = expr.span().start();
                    actions.push(ActionDef {
                        name: aname,
                        kind: ActionKind::Probe,
                        self_kind: SelfKind::Ref,
                        args: Vec::new(),
                        ret: (**inner).clone(),
                        body,
                        body_info: None,
                        vis: syn::Visibility::Inherited,
                        sig,
                        line: pos.line,
                        col: pos.column + 1,
                        file: f.loc.as_ref().map(|l| l.file.clone()),
                        guard: None,
                        summary: Default::default(),
                        guard_summary: Default::default(),
                        callee_vis: None,
                        family: false,
                        latency: None,
                        summary_error: None,
                    });
                } else if let Some(target) = &f.probe_target {
                    let parsed = match target {
                        syn::Expr::Field(fe) => match (&*fe.base, &fe.member) {
                            (syn::Expr::Path(p), syn::Member::Named(n))
                                if p.path.is_ident("self") =>
                            {
                                Some((n.to_string(), None))
                            }
                            _ => None,
                        },
                        syn::Expr::Index(ie) => {
                            let idx = match &*ie.index {
                                syn::Expr::Lit(l) => match &l.lit {
                                    syn::Lit::Int(i) => i.base10_parse::<usize>().ok(),
                                    _ => None,
                                },
                                _ => None,
                            };
                            match (&*ie.expr, idx) {
                                (syn::Expr::Field(fe), Some(idx)) => match (&*fe.base, &fe.member) {
                                    (syn::Expr::Path(p), syn::Member::Named(n))
                                        if p.path.is_ident("self") =>
                                    {
                                        Some((n.to_string(), Some(idx)))
                                    }
                                    _ => None,
                                },
                                _ => None,
                            }
                        }
                        _ => None,
                    };
                    let Some((tname, tidx)) = parsed else {
                        probe_errors.push(format!(
                            "probe: {name} field {}: rw probe target must be self.<field> or self.<field>[<index>]",
                            f.name
                        ));
                        continue;
                    };
                    let Some(tf) = sd.fields.iter().find(|x| x.name == tname) else {
                        probe_errors.push(format!(
                            "probe: {name} field {}: rw probe target field {tname} does not exist",
                            f.name
                        ));
                        continue;
                    };
                    let tident = syn::Ident::new(&tname, proc_macro2::Span::call_site());
                    let elem_ty = if let Some(idx) = tidx {
                        match &tf.ty {
                            Ty::Array(elem, _) => {
                                let lit = syn::LitInt::new(&idx.to_string(), proc_macro2::Span::call_site());
                                let place: syn::Expr = syn::parse_quote!(self.#tident[#lit]);
                                let (body, ret) = match &**elem {
                                    Ty::Poison(inner) => (
                                        syn::parse_quote!({
                                            if #place.is_init() {
                                                Some(#place.get())
                                            } else {
                                                None
                                            }
                                        }),
                                        Ty::Option(inner.clone()),
                                    ),
                                    Ty::Pending(inner) | Ty::Next(inner) => (
                                        syn::parse_quote!({
                                            if #place.valid() {
                                                Some(#place.peek())
                                            } else {
                                                None
                                            }
                                        }),
                                        Ty::Option(inner.clone()),
                                    ),
                                    Ty::Probe(_) | Ty::ProbeState(_) | Ty::ProbeVal(_) | Ty::Caller(_, _) | Ty::LatencyCaller(_, _) | Ty::CompHandle(_) => {
                                        probe_errors.push(format!(
                                            "probe: {name} field {}: rw probe target may not be a probe/probe-payload/caller/handle field",
                                            f.name
                                        ));
                                        continue;
                                    }
                                    other => (
                                        syn::parse_quote!({ Some(#place) }),
                                        Ty::Option(Box::new(other.clone())),
                                    ),
                                };
                                let pos = target.span().start();
                                actions.push(ActionDef {
                                    name: aname,
                                    kind: ActionKind::Probe,
                                    self_kind: SelfKind::Ref,
                                    args: Vec::new(),
                                    ret,
                                    body,
                                    body_info: None,
                                    vis: syn::Visibility::Inherited,
                                    sig,
                                    line: pos.line,
                                    col: pos.column + 1,
                                    file: f.loc.as_ref().map(|l| l.file.clone()),
                                    guard: None,
                                    summary: Default::default(),
                                    guard_summary: Default::default(),
                                    callee_vis: None,
                                    family: false,
                                    latency: None,
                                    summary_error: None,
                                });
                                continue;
                            }
                            _ => {
                                probe_errors.push(format!(
                                    "probe: {name} field {}: rw probe target index on a non-array field",
                                    f.name
                                ));
                                continue;
                            }
                        }
                    } else {
                        tf.ty.clone()
                    };
                    let (body, ret) = match &elem_ty {
                        Ty::Poison(inner) => (
                            syn::parse_quote!({
                                if self.#tident.is_init() {
                                    Some(self.#tident.get())
                                } else {
                                    None
                                }
                            }),
                            Ty::Option(inner.clone()),
                        ),
                        Ty::Pending(inner) | Ty::Next(inner) => (
                            syn::parse_quote!({
                                if self.#tident.valid() {
                                    Some(self.#tident.peek())
                                } else {
                                    None
                                }
                            }),
                            Ty::Option(inner.clone()),
                        ),
                        Ty::Probe(_) | Ty::ProbeState(_) | Ty::ProbeVal(_) | Ty::Caller(_, _) | Ty::LatencyCaller(_, _) | Ty::CompHandle(_) => {
                            probe_errors.push(format!(
                                "probe: {name} field {}: rw probe target may not be a probe/probe-payload/caller/handle field",
                                f.name
                            ));
                            continue;
                        }
                        other => (
                            syn::parse_quote!({ Some(self.#tident) }),
                            Ty::Option(Box::new(other.clone())),
                        ),
                    };
                    let pos = target.span().start();
                    actions.push(ActionDef {
                        name: aname,
                        kind: ActionKind::Probe,
                        self_kind: SelfKind::Ref,
                        args: Vec::new(),
                        ret,
                        body,
                        body_info: None,
                        vis: syn::Visibility::Inherited,
                        sig,
                        line: pos.line,
                        col: pos.column + 1,
                        file: f.loc.as_ref().map(|l| l.file.clone()),
                        guard: None,
                        summary: Default::default(),
                        guard_summary: Default::default(),
                        callee_vis: None,
                        family: false,
                        latency: None,
                        summary_error: None,
                    });
                }
            }
        }
        let synth = s_has_synth(&component_struct_items, name);
        let (registration, registration_error) = {
            let item = struct_items.iter().find_map(|(path, s)| {
                let key = def_keys
                    .get(&(path.clone(), s.ident.to_string()))
                    .cloned()
                    .unwrap_or_else(|| s.ident.to_string());
                if &key == name {
                    Some(s)
                } else {
                    None
                }
            });
            match item {
                Some(s) => {
                    let attr = s
                        .attrs
                        .iter()
                        .find(|a| {
                            a.path()
                                .segments
                                .last()
                                .map(|seg| seg.ident == "cl_component")
                                .unwrap_or(false)
                        })
                        .map(attr_tokens)
                        .unwrap_or_default();
                    match ratchet_derive::derive_component_registration(
                        attr,
                        quote::ToTokens::to_token_stream(s),
                    ) {
                        Ok(r) => (Some(r), None),
                        Err(e) => (None, Some(e.to_string())),
                    }
                }
                None => (None, Some("no component struct item".to_string())),
            }
        };
        let comp_path = item_paths.get(name).cloned().unwrap_or_default();
        let comp_rust_path = if comp_path.is_empty() {
            name.clone()
        } else {
            format!("crate::{}::{}", comp_path.join("::"), name)
        };
        components.insert(
            name.clone(),
            ComponentDef {
                name: name.clone(),
                module_path: comp_path,
                rust_path: comp_rust_path,
                fields: sd.fields.clone(),
                actions,
                synth,
                rust_name: sd.rust_name.clone(),
                is_generic: sd.is_generic,
                generics: sd.generics.clone(),
                type_params,
                const_params,
                const_param_types,
                const_args: Vec::new(),
                type_args: Vec::new(),
                method_kinds,
                registration,
                registration_error,
                loc: sd.loc.clone(),
            },
        );
    }

    phase!("components");
    // Collect generic component instantiations from concrete struct fields,
    // including nested composite structs and generic components.
    let inst_cache_key = inst_cache_dir.map(|_| {
        instantiations_cache_key(
            &struct_items,
            &type_items,
            &def_keys,
            &module_maps,
            &const_vals,
            &struct_names,
            &enum_names,
            &generic_structs,
            &components,
            &alias_defs,
            compile_plain_methods,
            seed_tb_enabled(compile_plain_methods),
        )
    });
    let (mut instantiations, mut enum_instantiations): (
        Vec<Instantiation>,
        Vec<EnumInstantiation>,
    ) = match (inst_cache_dir, inst_cache_key) {
        (Some(dir), Some(key)) => match load_instantiations_cache(dir, key) {
            Some(pair) => pair,
            None => {
                let pair = collect_generic_instantiations(
                    &struct_items,
                    &enum_items,
                    &def_keys,
                    &module_maps,
                    &const_vals,
                    &struct_names,
                    &enum_names,
                    &generic_structs,
                    &components,
                    &alias_defs,
                    seed_tb_enabled(compile_plain_methods),
                    compile_plain_methods,
                );
                store_instantiations_cache(dir, key, &pair.0, &pair.1);
                pair
            }
        },
        _ => collect_generic_instantiations(
            &struct_items,
            &enum_items,
            &def_keys,
            &module_maps,
            &const_vals,
            &struct_names,
            &enum_names,
            &generic_structs,
            &components,
            &alias_defs,
            seed_tb_enabled(compile_plain_methods),
            compile_plain_methods,
        ),
    };
    phase!("collect-instantiations");

    // Create specialized component definitions for each instantiation.
    for inst in &instantiations {
        let Some(gcomp) = components.get(&inst.comp_name).cloned() else {
            continue;
        };
        let type_map: FastMap<String, Ty> = gcomp
            .type_params
            .iter()
            .cloned()
            .zip(inst.type_args.iter().cloned())
            .collect();
        let const_map: FastMap<String, i128> = gcomp
            .const_params
            .iter()
            .cloned()
            .zip(inst.const_args.iter().map(|(_, _, v)| *v))
            .collect();
        let fields: Vec<FieldDef> = gcomp
            .fields
            .iter()
            .map(|f| FieldDef {
                name: f.name.clone(),
                ty: subst_ty(&f.ty, &type_map, &const_map),
                class: f.class,
                probe_expr: f.probe_expr.clone(),
                probe_target: f.probe_target.clone(),
                probe_state: f.probe_state,
                probe_default: f.probe_default.clone(),
                loc: f.loc.clone(),
            })
            .collect();
        let actions: Vec<ActionDef> = gcomp
            .actions
            .iter()
            .map(|a| ActionDef {
                name: a.name.clone(),
                kind: a.kind,
                self_kind: a.self_kind,
                args: a
                    .args
                    .iter()
                    .map(|(n, t)| (n.clone(), subst_ty(t, &type_map, &const_map)))
                    .collect(),
                ret: subst_ty(&a.ret, &type_map, &const_map),
                body: a.body.clone(),
                body_info: a.body_info.clone(),
                vis: a.vis.clone(),
                sig: a.sig.clone(),
                line: a.line,
                col: a.col,
                file: a.file.clone(),
                guard: a.guard.clone(),
                summary: a.summary.clone(),
                guard_summary: a.guard_summary.clone(),
                callee_vis: a.callee_vis.clone(),
                family: a.family,
                latency: a.latency.clone(),
                summary_error: a.summary_error.clone(),
            })
            .collect();
        let mut arg_strs: Vec<String> = inst
            .type_args
            .iter()
            .map(|t| rust_type(t, &structs))
            .collect();
        for (cname, cty, v) in &inst.const_args {
            if matches!(cty, Ty::Bool) {
                arg_strs.push(if *v != 0 { "true".to_string() } else { "false".to_string() });
            } else {
                let _ = cname;
                arg_strs.push(v.to_string());
            }
        }
        let rust_name = format!("{}<{}>", inst.comp_name, arg_strs.join(", "));
        let scomp = ComponentDef {
            name: inst.mangled.clone(),
            module_path: gcomp.module_path.clone(),
            rust_path: if gcomp.module_path.is_empty() {
                rust_name.clone()
            } else {
                format!("crate::{}::{}", gcomp.module_path.join("::"), rust_name)
            },
            fields: fields.clone(),
            actions,
            synth: gcomp.synth,
            rust_name: rust_name.clone(),
            is_generic: false,
            generics: syn::Generics::default(),
            type_params: Vec::new(),
            const_params: Vec::new(),
            const_param_types: Vec::new(),
            const_args: inst.const_args.clone(),
            method_kinds: gcomp.method_kinds.clone(),
            registration: gcomp.registration.clone(),
            registration_error: gcomp.registration_error.clone(),
            loc: gcomp.loc.clone(),
            type_args: gcomp
                .type_params
                .iter()
                .cloned()
                .zip(inst.type_args.iter().cloned())
                .collect(),
        };
        let sdef_rust_path = if gcomp.module_path.is_empty() {
            rust_name.clone()
        } else {
            format!("crate::{}::{}", gcomp.module_path.join("::"), rust_name)
        };
        let sdef = StructDef {
            name: inst.mangled.clone(),
            is_component: true,
            cl_trace: false,
            derive_default: false,
            fields,
            rust_name,
            rust_path: sdef_rust_path,
            is_generic: false,
            generics: syn::Generics::default(),
            type_params: Vec::new(),
            const_params: Vec::new(),
            loc: gcomp.loc.clone(),
        };
        structs.insert(inst.mangled.clone(), sdef);
        components.insert(inst.mangled.clone(), scomp);
    }

    for imp in &cl_impls {
        if let Some(n) = type_name(&imp.self_ty) {
            if components.contains_key(&n) {
                supported_cl_impls.push(imp.clone());
            }
        }
    }
    for imp in &inherent_impls {
        if let Some(n) = type_name(&imp.self_ty) {
            if components.contains_key(&n) {
                supported_inherent_impls.push(imp.clone());
            }
        }
    }

    phase!("instantiations+specialize-comps");
    let mut plain_methods: BTreeMap<(String, String), PlainMethodDef> = BTreeMap::new();
    for imp in supported_cl_impls.iter().chain(supported_inherent_impls.iter()) {
        let Some(cname) = type_name(&imp.self_ty) else {
            continue;
        };
        let Some(comp) = components.get(&cname) else {
            continue;
        };
        set_module_map(&module_maps, &comp.module_path);
        let base_tp_set: FastSet<String> = comp.type_params.iter().cloned().collect();
        let base_cp_set: FastSet<String> = comp.const_params.iter().cloned().collect();
        for ii in &imp.items {
            let syn::ImplItem::Fn(f) = ii else {
                continue;
            };
            let mname = f.sig.ident.to_string();
            if comp.actions.iter().any(|a| a.name == mname) {
                continue;
            }
            if f.attrs.iter().any(|a| a.path().is_ident("latency")) {
                continue;
            }
            // A generic plain method's own type/const
            // parameters are in scope for its signature
            // (Nova BTBTargetedClearPair::build/bind_bank);
            // the method is monomorphized per call site.
            let (mtp, mcp) = generic_params(&f.sig.generics);
            let tp_set: FastSet<String> =
                base_tp_set.iter().cloned().chain(mtp).collect();
            let cp_set: FastSet<String> =
                base_cp_set.iter().cloned().chain(mcp).collect();
            let self_kind = parse_self_kind(&f.sig);
            let args = match parse_args(
                &f.sig,
                &const_vals,
                &supported_struct_names,
                &enum_names,
                &cname,
                &tp_set,
                &cp_set,
                &generic_structs,
            ) {
                Ok(a) => a,
                Err(_) => continue,
            };
            let ret = match parse_ret(
                &f.sig,
                &const_vals,
                &supported_struct_names,
                &enum_names,
                &cname,
                &tp_set,
                &cp_set,
                &generic_structs,
            ) {
                Ok(r) => r,
                Err(_) => continue,
            };
            plain_methods.insert(
                (cname.clone(), mname.clone()),
                PlainMethodDef {
                    comp: cname.clone(),
                    base_comp: cname.clone(),
                    const_args: Vec::new(),
                    type_args: Vec::new(),
                    name: mname,
                    self_kind,
                    args,
                    ret,
                    body: f.block.clone(),
                    body_info: body_ctx.lookup(&cname, &f.sig.ident.to_string(), f.sig.ident.span().start().line, f.sig.ident.span().start().column),
                    vis: f.vis.clone(),
                    sig: f.sig.clone(),
                    line: f.sig.ident.span().start().line,
                    col: f.sig.ident.span().start().column,
                    file: method_files
                        .get(&(cname.clone(), f.sig.ident.to_string()))
                        .cloned()
                        .filter(|s| !s.is_empty()),
                },
            );
        }
    }

    let mut generic_plain_methods: BTreeMap<(String, String), PlainMethodDef> = BTreeMap::new();
    {
    // TB mode collects every non-component plain method.
    // Core mode collects only `#[cl_pure]` impls: those are
    // the plain methods a CL body may call (Nova CHI
    // flit/wire `pure::Type::step(w, ..)`), and the helper
    // collection only covers their associated functions, so
    // receiver methods need the plain-method / plaincall
    // path in core emit too.
    for imp in &inherent_impls {
        if !compile_plain_methods && !has_attr(&imp.attrs, "cl_pure") {
            continue;
        }
        let Some(cname) = type_name(&imp.self_ty) else {
            continue;
        };
        if components.contains_key(&cname) {
            continue;
        }
        // Enum inherent impls (e.g. CPredEngine::from_u8)
        // collect as plain methods too; Self resolves to
        // the enum type in parse_args/parse_ret.
        let sd = structs.get(&cname);
        if sd.is_none() && !enum_names.contains(&cname) {
            continue;
        }
        let sd_generic = sd.map(|s| s.is_generic).unwrap_or(false);
        if let Some(p) = item_paths.get(&cname) {
            set_module_map(&module_maps, p);
        }
        let base_tp_set: FastSet<String> = sd
            .map(|s| s.type_params.iter().cloned().collect())
            .unwrap_or_default();
        let base_cp_set: FastSet<String> = sd
            .map(|s| s.const_params.iter().cloned().collect())
            .unwrap_or_default();
        for ii in &imp.items {
            let syn::ImplItem::Fn(f) = ii else {
                continue;
            };
            let mname = f.sig.ident.to_string();
            let (mtp, mcp) = generic_params(&f.sig.generics);
            if sd_generic && (!mtp.is_empty() || !mcp.is_empty()) {
                // Generic struct + generic method: two
                // instantiation axes; not collected (the
                // caller falls back honestly).
                continue;
            }
            let tp_set: FastSet<String> =
                base_tp_set.iter().cloned().chain(mtp).collect();
            let cp_set: FastSet<String> =
                base_cp_set.iter().cloned().chain(mcp).collect();
            let self_kind = parse_self_kind(&f.sig);
            let args = match parse_args(
                &f.sig,
                &const_vals,
                &supported_struct_names,
                &enum_names,
                &cname,
                &tp_set,
                &cp_set,
                &generic_structs,
            ) {
                Ok(a) => a,
                Err(_) => continue,
            };
            let ret = match parse_ret(
                &f.sig,
                &const_vals,
                &supported_struct_names,
                &enum_names,
                &cname,
                &tp_set,
                &cp_set,
                &generic_structs,
            ) {
                Ok(r) => r,
                Err(_) => continue,
            };
            let def = PlainMethodDef {
                comp: cname.clone(),
                base_comp: cname.clone(),
                const_args: Vec::new(),
                type_args: Vec::new(),
                name: mname.clone(),
                self_kind,
                args,
                ret,
                body: f.block.clone(),
                body_info: body_ctx.lookup(&cname, &f.sig.ident.to_string(), f.sig.ident.span().start().line, f.sig.ident.span().start().column),
                vis: f.vis.clone(),
                sig: f.sig.clone(),
                line: f.sig.ident.span().start().line,
                col: f.sig.ident.span().start().column,
                file: method_files
                    .get(&(cname.clone(), f.sig.ident.to_string()))
                    .cloned()
                    .filter(|s| !s.is_empty()),
            };
            if sd_generic {
                // Generic composite struct (e.g. O3Core): not
                // frontend-compiled per instantiation; associated
                // calls resolve to an exact-instantiation shim.
                generic_plain_methods.entry((cname.clone(), mname)).or_insert(def);
            } else {
                plain_methods.entry((cname.clone(), mname)).or_insert(def);
            }
        }
    }
    for imp in &trait_impls {
        if !compile_plain_methods {
            continue;
        }
        let Some(cname) = type_name(&imp.self_ty) else {
            continue;
        };
        if components.contains_key(&cname) {
            continue;
        }
        let Some(sd) = structs.get(&cname) else {
            continue;
        };
        if sd.is_generic {
            continue;
        }
        let trait_name = imp
            .trait_
            .as_ref()
            .and_then(|(_, path, _)| path.segments.last())
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        if trait_name != "Default" {
            continue;
        }
        let tp_set: FastSet<String> = sd.type_params.iter().cloned().collect();
        let cp_set: FastSet<String> = sd.const_params.iter().cloned().collect();
        for ii in &imp.items {
            let syn::ImplItem::Fn(f) = ii else {
                continue;
            };
            if f.sig.ident != "default" {
                continue;
            }
            let args = match parse_args(
                &f.sig,
                &const_vals,
                &supported_struct_names,
                &enum_names,
                &cname,
                &tp_set,
                &cp_set,
                &generic_structs,
            ) {
                Ok(a) => a,
                Err(_) => continue,
            };
            let ret = match parse_ret(
                &f.sig,
                &const_vals,
                &supported_struct_names,
                &enum_names,
                &cname,
                &tp_set,
                &cp_set,
                &generic_structs,
            ) {
                Ok(r) => r,
                Err(_) => continue,
            };
            plain_methods.entry((cname.clone(), "default".to_string())).or_insert(PlainMethodDef {
                comp: cname.clone(),
                base_comp: cname.clone(),
                const_args: Vec::new(),
                type_args: Vec::new(),
                name: "default".to_string(),
                self_kind: SelfKind::None,
                args,
                ret,
                body: f.block.clone(),
                body_info: body_ctx.lookup(&cname, "default", f.sig.ident.span().start().line, f.sig.ident.span().start().column),
                vis: f.vis.clone(),
                sig: f.sig.clone(),
                line: f.sig.ident.span().start().line,
                col: f.sig.ident.span().start().column,
                file: method_files
                    .get(&(cname.clone(), f.sig.ident.to_string()))
                    .cloned()
                    .filter(|s| !s.is_empty()),
            });
        }
    }
    }

    let mut foreign_helpers: Vec<(Option<String>, syn::ItemFn)> = Vec::new();
    {
        if let Some(hp) = foreign_helpers_file(paths) {
            if let Ok(src) = std::fs::read_to_string(&hp) {
                if let Ok(file) = syn::parse_file(&src) {
                    for it in file.items {
                        if let syn::Item::Mod(m) = it {
                            if m.ident == "pure" {
                                if let Some((_, items)) = m.content {
                                    for sub in items {
                                        if let syn::Item::Fn(f) = sub {
                                            foreign_helpers.push((
                                                Some("ratchet_stdlib::helpers::pure".to_string()),
                                                f,
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    raw_helpers.extend(foreign_helpers);

    let mut helper_fns: BTreeMap<String, HelperDef> = BTreeMap::new();
    let mut helper_overloads: BTreeMap<String, Vec<HelperDef>> = BTreeMap::new();
    for (module, f) in &raw_helpers {
        set_helper_module_map(&module_maps, module.as_deref());
        let name = f.sig.ident.to_string();
        let (tps, cps) = generic_params(&f.sig.generics);
        let tp_set: FastSet<String> = tps.iter().cloned().collect();
        let cp_set: FastSet<String> = cps.iter().cloned().collect();
        let mut generic_order = Vec::new();
        let mut const_param_types = Vec::new();
        for p in &f.sig.generics.params {
            match p {
                syn::GenericParam::Type(t) => {
                    generic_order.push((false, t.ident.to_string()));
                }
                syn::GenericParam::Const(c) => {
                    let cname = c.ident.to_string();
                    let cty = resolve_type_with_generics(
                        &c.ty,
                        &const_vals,
                        &supported_struct_names,
                        &enum_names,
                        None,
                        &FastSet::default(),
                        &FastSet::default(),
                        &generic_structs,
                    )
                    .unwrap_or(Ty::Int(crate::types::IntTy::usize()));
                    generic_order.push((true, cname.clone()));
                    const_param_types.push((cname, cty));
                }
                _ => {}
            }
        }
        let mut args = Vec::new();
        // Non-identifier parameter patterns (destructuring
        // `Regidx::Regidx { value: i }: Regidx`, `_`, `x @ pat`):
        // bind a synthesized arg name and prepend a `let <pat> =
        // __argN;` to the body, so the helper is collectable
        // instead of every caller falling back.
        let mut param_pats: Vec<Option<syn::Pat>> = Vec::new();
        let mut ok = true;
        for input in &f.sig.inputs {
            match input {
                syn::FnArg::Receiver(_) => {
                    ok = false;
                    break;
                }
                syn::FnArg::Typed(pt) => {
                    let aname = match &*pt.pat {
                        syn::Pat::Ident(pi) if pi.subpat.is_none() => {
                            param_pats.push(None);
                            pi.ident.to_string()
                        }
                        pat => {
                            param_pats.push(Some(pat.clone()));
                            format!("__arg{}", args.len())
                        }
                    };
                    match resolve_type_with_generics(
                        &pt.ty,
                        &const_vals,
                        &supported_struct_names,
                        &enum_names,
                        None,
                        &tp_set,
                        &cp_set,
                        &generic_structs,
                    ) {
                        Ok(t) => args.push((aname, t)),
                        Err(_) => {
                            ok = false;
                            break;
                        }
                    }
                }
            }
        }
        if !ok {
            continue;
        }
        let ret = match &f.sig.output {
            syn::ReturnType::Default => Ty::Unit,
            syn::ReturnType::Type(_, t) => match resolve_type_with_generics(
                t,
                &const_vals,
                &supported_struct_names,
                &enum_names,
                None,
                &tp_set,
                &cp_set,
                &generic_structs,
            ) {
                Ok(t) => t,
                Err(_) => continue,
            },
        };
        let pos = f.sig.ident.span().start();
        let arg_tys_syn: Vec<syn::Type> = f
            .sig
            .inputs
            .iter()
            .filter_map(|i| match i {
                syn::FnArg::Typed(pt) => Some((*pt.ty).clone()),
                _ => None,
            })
            .collect();
        let ret_ty_syn = match &f.sig.output {
            syn::ReturnType::Type(_, t) => Some((**t).clone()),
            syn::ReturnType::Default => None,
        };
        let is_pure = match &module {
            Some(m) if m.starts_with("ratchet_stdlib") => true,
            Some(m) => {
                let segs: Vec<String> = m
                    .trim_start_matches("crate::")
                    .split("::")
                    .filter(|x| !x.is_empty())
                    .map(|x| x.to_string())
                    .collect();
                pure_paths.contains(&segs)
            }
            None => false,
        };
        let hdef = HelperDef {
            name: name.clone(),
            module: module.clone(),
            args,
            ret,
            arg_tys_syn,
            ret_ty_syn,
            is_generic: !tps.is_empty() || !cps.is_empty(),
            generic_order,
            const_param_types,
            body: if module.as_deref().map(|m| m.starts_with("ratchet_stdlib")).unwrap_or(false) {
                None
            } else {
                let mut block = (*f.block).clone();
                if param_pats.iter().any(|p| p.is_some()) {
                    let mut stmts: Vec<syn::Stmt> = Vec::new();
                    for (i, pat) in param_pats.iter().enumerate() {
                        if let Some(pat) = pat {
                            let arg = syn::Ident::new(
                                &format!("__arg{i}"),
                                proc_macro2::Span::call_site(),
                            );
                            stmts.push(syn::parse_quote! { let #pat = #arg; });
                        }
                    }
                    stmts.extend(block.stmts);
                    block.stmts = stmts;
                }
                Some(block)
            },
            body_info: if module.as_deref().map(|m| m.starts_with("ratchet_stdlib")).unwrap_or(false) {
                None
            } else {
                body_ctx.lookup("", &name, pos.line, pos.column)
            },
            line: pos.line,
            col: pos.column + 1,
            is_pure,
        };
        helper_overloads.entry(name.clone()).or_default().push(hdef.clone());
        helper_fns.entry(name).or_insert(hdef);
    }

    for imp in &inherent_impls {
        if !has_attr(&imp.attrs, "cl_pure") || imp.trait_.is_some() {
            continue;
        }
        let Some(tname) = type_name(&imp.self_ty) else {
            continue;
        };
        let (itps, icps) = generic_params(&imp.generics);
        if !itps.is_empty() || !icps.is_empty() {
            continue;
        }
        if let Some(p) = item_paths.get(&tname) {
            set_module_map(&module_maps, p);
        }
        for ii in &imp.items {
            let syn::ImplItem::Fn(f) = ii else {
                continue;
            };
            if !f.sig.generics.params.is_empty() {
                continue;
            }
            if f.sig.inputs.iter().any(|i| matches!(i, syn::FnArg::Receiver(_))) {
                continue;
            }
            let name = f.sig.ident.to_string();
            let args = match parse_args(
                &f.sig,
                &const_vals,
                &supported_struct_names,
                &enum_names,
                &tname,
                &FastSet::default(),
                &FastSet::default(),
                &generic_structs,
            ) {
                Ok(a) => a,
                Err(_) => continue,
            };
            let ret = match parse_ret(
                &f.sig,
                &const_vals,
                &supported_struct_names,
                &enum_names,
                &tname,
                &FastSet::default(),
                &FastSet::default(),
                &generic_structs,
            ) {
                Ok(r) => r,
                Err(_) => continue,
            };
            let pos = f.sig.ident.span().start();
            let hdef = HelperDef {
                name: name.clone(),
                module: Some(format!("impl::{tname}")),
                args,
                ret,
                arg_tys_syn: f
                    .sig
                    .inputs
                    .iter()
                    .filter_map(|i| match i {
                        syn::FnArg::Typed(pt) => Some((*pt.ty).clone()),
                        _ => None,
                    })
                    .collect(),
                ret_ty_syn: match &f.sig.output {
                    syn::ReturnType::Type(_, t) => Some((**t).clone()),
                    syn::ReturnType::Default => None,
                },
                is_generic: false,
                generic_order: Vec::new(),
                const_param_types: Vec::new(),
                body: Some(f.block.clone()),
                body_info: body_ctx.lookup(&tname, &name, pos.line, pos.column),
                line: pos.line,
                col: pos.column + 1,
                is_pure: true,
            };
            helper_overloads.entry(name.clone()).or_default().push(hdef.clone());
            helper_fns.entry(name).or_insert(hdef);
        }
    }

    let mut assoc_consts: BTreeMap<(String, String), (Ty, syn::Expr)> = BTreeMap::new();
    for imp in &inherent_impls {
        let Some(tname) = type_name(&imp.self_ty) else {
            continue;
        };
        if let Some(p) = item_paths.get(&tname) {
            set_module_map(&module_maps, p);
        }
        let tp_set: FastSet<String> = generic_params(&imp.generics).0.into_iter().collect();
        let cp_set: FastSet<String> = generic_params(&imp.generics).1.into_iter().collect();
        for ii in &imp.items {
            if let syn::ImplItem::Const(c) = ii {
                let cname = c.ident.to_string();
                if let Ok(ty) = resolve_type_with_generics(
                    &c.ty,
                    &const_vals,
                    &supported_struct_names,
                    &enum_names,
                    Some(&tname),
                    &tp_set,
                    &cp_set,
                    &generic_structs,
                ) {
                    assoc_consts.insert((tname.clone(), cname), (ty, c.expr.clone()));
                }
            }
        }
    }

    phase!("plain-methods+helpers");
    // Plain methods first: specialization substitutes concrete
    // args into generic composite struct types (IEW<NT,..> ->
    // IEW<1,16,16>); generic-struct specialization then creates
    // their StructDefs and rewrites to mangled names.
    specialize_plain_methods(&structs, &components, &instantiations, &mut plain_methods);
    specialize_enum_plain_methods(&enums, &enum_instantiations, &mut plain_methods);
    let mut struct_instantiations: Vec<StructInstantiation> = Vec::new();
    specialize_generic_structs(
        &mut structs,
        &mut components,
        &mut helper_fns,
        &mut plain_methods,
        &generic_plain_methods,
        &generic_structs,
        &enum_names,
        &mut instantiations,
        &const_vals,
        &mut struct_instantiations,
        seed_tb_enabled(compile_plain_methods),
    );
    // Generic-enum instantiations that only become concrete
    // through generic-struct specialization, then their
    // plain-method copies.
    collect_enum_instantiations_from_types(
        &enums,
        &structs,
        &components,
        &plain_methods,
        &generic_plain_methods,
        &helper_fns,
        &struct_instantiations,
        &type_items,
        &generic_structs,
        &const_vals,
        &mut enum_instantiations,
    );
    specialize_enum_plain_methods(&enums, &enum_instantiations, &mut plain_methods);

    phase!("specialize-plain+generic");
    // Rewrite CompHandle<Alias<..>> / CompHandle<Generic<..>>
    // field types on specialized owners to the exact mangled
    // instantiation, including handles nested in containers
    // (Option<CompHandle<BtbL2T<64>>> in Nova's FrontendV2:
    // left bare, the alias name is unqualified in the split
    // stub's layout chunks and the stub does not compile).
    // Ty::CompHandle keeps only a name, so without this the
    // cl_new shim for e.g. IQCL__1 would render
    // CompHandle<IntCluster> (alias, no arguments) instead of
    // CompHandle<IntIQCL<24, 0, 4, false, 1>>. Resolution uses
    // the original field type, expands the alias, evaluates
    // generic arguments against the owner's exact const/type
    // arguments, and requires a matching collected
    // instantiation; otherwise the field is left unchanged.
    {
        // (base struct name, field name) -> original syn type
        let mut field_syn: FastMap<(String, String), syn::Type> = FastMap::default();
        for (path, item) in &struct_items {
            let key = def_keys
                .get(&(path.clone(), item.ident.to_string()))
                .cloned()
                .unwrap_or_else(|| item.ident.to_string());
            for f in &item.fields {
                if let Some(id) = &f.ident {
                    field_syn.insert((key.clone(), id.to_string()), f.ty.clone());
                }
            }
        }
        // `base_fallback` (nested handles only): when no exact
        // instantiation was collected (e.g. an L2 bank handle
        // in a default-L2-off composite), fall back to the
        // base component name if its generics all have
        // defaults, so the layout expr renders the qualified
        // `CompHandle<crate::...::BTBBankV2>` instead of the
        // unqualified alias. Handle layout is name-independent.
        let resolve_handle = |syn_ty: &syn::Type,
                              const_env: &FastMap<String, i128>,
                              type_env: &FastMap<String, Ty>,
                              base_fallback: bool|
         -> Option<String> {
            let syn::Type::Path(tp) = syn_ty else { return None };
            let seg = tp.path.segments.last()?;
            if seg.ident != "CompHandle" {
                return None;
            }
            let syn::PathArguments::AngleBracketed(ab) = &seg.arguments else {
                return None;
            };
            let inner = ab.args.iter().find_map(|a| match a {
                syn::GenericArgument::Type(t) => Some(t.clone()),
                _ => None,
            })?;
            // Expand alias (refuse ambiguous aliases).
            let inner_name = match &inner {
                syn::Type::Path(tp) => tp
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default(),
                _ => return None,
            };
            let expanded = if let Some(ad) = alias_defs.get(&inner_name) {
                if ad.ambiguous {
                    return None;
                }
                crate::types::expand_alias_type(&inner, 0)?
            } else {
                inner
            };
            let syn::Type::Path(tp) = &expanded else { return None };
            let tseg = tp.path.segments.last()?;
            let tname = tseg.ident.to_string();
            let comp = components.get(&tname)?;
            if !comp.is_generic {
                // Alias to a plain component: the base name is
                // the exact name (nested layout exprs need it
                // qualified, which the alias is not).
                return (base_fallback && inner_name != tname).then(|| tname.clone());
            }
            let base_name = (base_fallback
                && comp.generics.params.iter().all(|p| match p {
                    syn::GenericParam::Const(c) => c.default.is_some(),
                    syn::GenericParam::Type(t) => t.default.is_some(),
                    syn::GenericParam::Lifetime(_) => true,
                }))
            .then(|| tname.clone());
            // Evaluate generic arguments exactly.
            let provided: Vec<&syn::GenericArgument> = match &tseg.arguments {
                syn::PathArguments::None => Vec::new(),
                syn::PathArguments::AngleBracketed(ab) => ab.args.iter().collect(),
                _ => return None,
            };
            let params: Vec<&syn::GenericParam> = comp.generics.params.iter().collect();
            if provided.len() > params.len() {
                return base_name;
            }
            let mut consts = const_vals.clone();
            for (k, v) in const_env {
                consts.insert(k.clone(), *v);
            }
            let mut type_args: Vec<Ty> = Vec::new();
            let mut const_args: Vec<i128> = Vec::new();
            for (i, param) in params.iter().enumerate() {
                match param {
                    syn::GenericParam::Type(tpar) => {
                        let ty = match provided.get(i) {
                            Some(syn::GenericArgument::Type(t)) => {
                                let resolved = resolve_type_with_generics(
                                    t,
                                    &consts,
                                    &supported_struct_names,
                                    &enum_names,
                                    None,
                                    &type_env.keys().cloned().collect(),
                                    &const_env.keys().cloned().collect(),
                                    &generic_structs,
                                )
                                .ok()?;
                                subst_ty(&resolved, type_env, const_env)
                            }
                            Some(_) => return None,
                            None => {
                                let d = tpar.default.as_ref()?;
                                resolve_type_with_generics(
                                    d,
                                    &consts,
                                    &supported_struct_names,
                                    &enum_names,
                                    None,
                                    &FastSet::default(),
                                    &FastSet::default(),
                                    &generic_structs,
                                )
                                .ok()?
                            }
                        };
                        if ty_has_param(&ty) {
                            return None;
                        }
                        type_args.push(ty);
                    }
                    syn::GenericParam::Const(cpar) => {
                        let v = match provided.get(i) {
                            Some(syn::GenericArgument::Const(e)) => {
                                eval_const_int(e, &consts).ok()?
                            }
                            Some(syn::GenericArgument::Type(syn::Type::Path(p)))
                                if p.qself.is_none() && p.path.segments.len() == 1 =>
                            {
                                let n = p.path.segments[0].ident.to_string();
                                *consts.get(&crate::types::resolve_name(&n)).or_else(|| consts.get(&n))?
                            }
                            Some(_) => return None,
                            None => eval_const_int(cpar.default.as_ref()?, &consts).ok()?,
                        };
                        const_args.push(v);
                    }
                    _ => return None,
                }
            }
            let matches: Vec<&Instantiation> = instantiations
                .iter()
                .filter(|inst| {
                    inst.comp_name == tname
                        && inst.type_args == type_args
                        && inst.const_args.iter().map(|(_, _, v)| *v).collect::<Vec<_>>()
                            == const_args
                })
                .collect();
            match matches.as_slice() {
                [one] => Some(one.mangled.clone()),
                _ => base_name,
            }
        };
        // Nested-handle rewrite: walk the model type and the
        // original syn type in parallel, resolving every
        // CompHandle leaf against its own syn form (so a
        // tuple of two distinct handles resolves each).
        fn contains_handle(ty: &Ty) -> bool {
            match ty {
                Ty::CompHandle(_) => true,
                Ty::Array(e, _)
                | Ty::Slice(e)
                | Ty::Vec(e)
                | Ty::VecDeque(e)
                | Ty::PendingBatch(e, _)
                | Ty::Option(e)
                | Ty::Pending(e)
                | Ty::Next(e)
                | Ty::Poison(e)
                | Ty::Probe(e) | Ty::ProbeState(e) | Ty::ProbeVal(e)
                | Ty::Box(e)
                | Ty::Ref(e)
                | Ty::RefMut(e) => contains_handle(e),
                Ty::HashMap(k, v)
                | Ty::Result(k, v)
                | Ty::Caller(k, v)
                | Ty::LatencyCaller(k, v) => {
                    contains_handle(k) || contains_handle(v)
                }
                Ty::Tuple(es) => es.iter().any(contains_handle),
                Ty::StructInst(_, ts, _) | Ty::EnumInst(_, ts, _) => {
                    ts.iter().any(contains_handle)
                }
                _ => false,
            }
        }
        fn syn_type_args(syn_ty: &syn::Type) -> Vec<syn::Type> {
            match syn_ty {
                syn::Type::Path(tp) => match tp.path.segments.last() {
                    Some(seg) => match &seg.arguments {
                        syn::PathArguments::AngleBracketed(ab) => ab
                            .args
                            .iter()
                            .filter_map(|a| match a {
                                syn::GenericArgument::Type(t) => Some(t.clone()),
                                _ => None,
                            })
                            .collect(),
                        _ => Vec::new(),
                    },
                    None => Vec::new(),
                },
                syn::Type::Reference(r) => vec![(*r.elem).clone()],
                syn::Type::Tuple(t) => t.elems.iter().cloned().collect(),
                syn::Type::Array(a) => vec![(*a.elem).clone()],
                syn::Type::Slice(s) => vec![(*s.elem).clone()],
                syn::Type::Paren(p) => vec![(*p.elem).clone()],
                syn::Type::Group(g) => vec![(*g.elem).clone()],
                _ => Vec::new(),
            }
        }
        fn rewrite_handle_ty(
            ty: &Ty,
            syn_ty: &syn::Type,
            nested: bool,
            resolve: &dyn Fn(&syn::Type, bool) -> Option<String>,
        ) -> Ty {
            let args = syn_type_args(syn_ty);
            let arg = |i: usize| args.get(i).unwrap_or(syn_ty);
            match ty {
                Ty::CompHandle(_) => match resolve(syn_ty, nested) {
                    Some(mangled) => Ty::CompHandle(mangled),
                    None => ty.clone(),
                },
                Ty::Array(e, n) => {
                    Ty::Array(Box::new(rewrite_handle_ty(e, arg(0), true, resolve)), n.clone())
                }
                Ty::Slice(e) => Ty::Slice(Box::new(rewrite_handle_ty(e, arg(0), true, resolve))),
                Ty::Vec(e) => Ty::Vec(Box::new(rewrite_handle_ty(e, arg(0), true, resolve))),
                Ty::VecDeque(e) => {
                    Ty::VecDeque(Box::new(rewrite_handle_ty(e, arg(0), true, resolve)))
                }
                Ty::PendingBatch(e, n) => Ty::PendingBatch(
                    Box::new(rewrite_handle_ty(e, arg(0), true, resolve)),
                    n.clone(),
                ),
                Ty::Option(e) => {
                    Ty::Option(Box::new(rewrite_handle_ty(e, arg(0), true, resolve)))
                }
                Ty::Pending(e) => {
                    Ty::Pending(Box::new(rewrite_handle_ty(e, arg(0), true, resolve)))
                }
                Ty::Next(e) => Ty::Next(Box::new(rewrite_handle_ty(e, arg(0), true, resolve))),
                Ty::Poison(e) => {
                    Ty::Poison(Box::new(rewrite_handle_ty(e, arg(0), true, resolve)))
                }
                Ty::Probe(e) => {
                    Ty::Probe(Box::new(rewrite_handle_ty(e, arg(0), true, resolve)))
                }
                Ty::ProbeState(e) => {
                    Ty::ProbeState(Box::new(rewrite_handle_ty(e, arg(0), true, resolve)))
                }
                Ty::ProbeVal(e) => {
                    Ty::ProbeVal(Box::new(rewrite_handle_ty(e, arg(0), true, resolve)))
                }
                Ty::Box(e) => Ty::Box(Box::new(rewrite_handle_ty(e, arg(0), true, resolve))),
                Ty::Ref(e) => Ty::Ref(Box::new(rewrite_handle_ty(e, arg(0), true, resolve))),
                Ty::RefMut(e) => {
                    Ty::RefMut(Box::new(rewrite_handle_ty(e, arg(0), true, resolve)))
                }
                Ty::HashMap(k, v) => Ty::HashMap(
                    Box::new(rewrite_handle_ty(k, arg(0), true, resolve)),
                    Box::new(rewrite_handle_ty(v, arg(1), true, resolve)),
                ),
                Ty::Result(o, e) => Ty::Result(
                    Box::new(rewrite_handle_ty(o, arg(0), true, resolve)),
                    Box::new(rewrite_handle_ty(e, arg(1), true, resolve)),
                ),
                Ty::Caller(a, r) => Ty::Caller(
                    Box::new(rewrite_handle_ty(a, arg(0), true, resolve)),
                    Box::new(rewrite_handle_ty(r, arg(1), true, resolve)),
                ),
                Ty::LatencyCaller(a, r) => Ty::LatencyCaller(
                    Box::new(rewrite_handle_ty(a, arg(0), true, resolve)),
                    Box::new(rewrite_handle_ty(r, arg(1), true, resolve)),
                ),
                Ty::Tuple(es) => Ty::Tuple(
                    es.iter()
                        .enumerate()
                        .map(|(i, e)| rewrite_handle_ty(e, arg(i), true, resolve))
                        .collect(),
                ),
                Ty::StructInst(n, ts, cs) => Ty::StructInst(
                    n.clone(),
                    ts.iter()
                        .enumerate()
                        .map(|(i, t)| rewrite_handle_ty(t, arg(i), true, resolve))
                        .collect(),
                    cs.clone(),
                ),
                Ty::EnumInst(n, ts, cs) => Ty::EnumInst(
                    n.clone(),
                    ts.iter()
                        .enumerate()
                        .map(|(i, t)| rewrite_handle_ty(t, arg(i), true, resolve))
                        .collect(),
                    cs.clone(),
                ),
                _ => ty.clone(),
            }
        }
        // Owners: specialized components/structs (exact env,
        // direct + nested handles) plus every other
        // layout-relevant owner — plain structs and
        // generic-with-defaults composites like FrontendV2,
        // which are never struct instantiations yet whose
        // fields enter the layout plan (nested handles only;
        // direct handle types never reach a layout expr, and
        // their existing names are left alone). Env for the
        // latter is the generic defaults, best effort.
        fn all_defaults(g: &syn::Generics) -> bool {
            g.params.iter().all(|p| match p {
                syn::GenericParam::Const(c) => c.default.is_some(),
                syn::GenericParam::Type(t) => t.default.is_some(),
                syn::GenericParam::Lifetime(_) => true,
            })
        }
        let default_env = |g: &syn::Generics| {
            let mut const_env: FastMap<String, i128> = FastMap::default();
            let mut type_env: FastMap<String, Ty> = FastMap::default();
            for param in &g.params {
                match param {
                    syn::GenericParam::Const(c) => {
                        if let Some(d) = &c.default {
                            if let Ok(v) = eval_const_int(d, &const_vals) {
                                const_env.insert(c.ident.to_string(), v);
                            }
                        }
                    }
                    syn::GenericParam::Type(t) => {
                        if let Some(d) = &t.default {
                            if let Ok(ty) = resolve_type_with_generics(
                                d,
                                &const_vals,
                                &supported_struct_names,
                                &enum_names,
                                None,
                                &FastSet::default(),
                                &FastSet::default(),
                                &generic_structs,
                            ) {
                                type_env.insert(t.ident.to_string(), ty);
                            }
                        }
                    }
                    syn::GenericParam::Lifetime(_) => {}
                }
            }
            (const_env, type_env)
        };
        // (owner, base, const_env, type_env, nested_only)
        type Owner = (String, String, FastMap<String, i128>, FastMap<String, Ty>, bool);
        let mut comp_owners: Vec<Owner> = components
            .values()
            .filter(|c| !c.is_generic)
            .filter_map(|c| {
                let inst = instantiations.iter().find(|i| i.mangled == c.name)?;
                Some((
                    c.name.clone(),
                    inst.comp_name.clone(),
                    c.const_args.iter().map(|(n, _, v)| (n.clone(), *v)).collect(),
                    c.type_args.iter().cloned().collect(),
                    false,
                ))
            })
            .collect();
        for c in components.values() {
            if (!c.is_generic || all_defaults(&c.generics))
                && !instantiations.iter().any(|i| i.mangled == c.name)
            {
                let (const_env, type_env) = default_env(&c.generics);
                comp_owners.push((c.name.clone(), c.name.clone(), const_env, type_env, true));
            }
        }
        let comp_rewrites: Vec<(String, Vec<(String, Ty)>)> = comp_owners
            .iter()
            .map(|(owner, base, const_env, type_env, nested_only)| {
                let rewrites: Vec<(String, Ty)> = components
                .get(owner)
                .map(|c| {
                    c.fields
                        .iter()
                        .filter(|f| {
                            contains_handle(&f.ty)
                                && (!nested_only
                                    || !matches!(f.ty, Ty::CompHandle(_)))
                        })
                        .filter_map(|f| {
                            let syn_ty = field_syn.get(&(base.clone(), f.name.clone()))?;
                            let rewritten =
                                rewrite_handle_ty(&f.ty, syn_ty, false, &|s, nested| {
                                    resolve_handle(s, const_env, type_env, nested)
                                });
                            (rewritten != f.ty).then(|| (f.name.clone(), rewritten))
                        })
                        .collect()
                })
                .unwrap_or_default();
                (owner.clone(), rewrites)
            })
            .collect();
        let mut struct_owners: Vec<Owner> = struct_instantiations
            .iter()
            .filter_map(|si| {
                let base_sd = structs.get(&si.base)?;
                Some((
                    si.mangled.clone(),
                    si.base.clone(),
                    base_sd
                        .const_params
                        .iter()
                        .cloned()
                        .zip(si.const_args.iter().copied())
                        .collect(),
                    base_sd
                        .type_params
                        .iter()
                        .cloned()
                        .zip(si.type_args.iter().cloned())
                        .collect(),
                    false,
                ))
            })
            .collect();
        for sd in structs.values() {
            if (!sd.is_generic || all_defaults(&sd.generics))
                && !struct_instantiations.iter().any(|si| si.mangled == sd.name)
            {
                let (const_env, type_env) = default_env(&sd.generics);
                struct_owners.push((
                    sd.name.clone(),
                    sd.name.clone(),
                    const_env,
                    type_env,
                    true,
                ));
            }
        }
        let struct_rewrites: Vec<(String, Vec<(String, Ty)>)> = struct_owners
            .iter()
            .map(|(owner, base, const_env, type_env, nested_only)| {
                let rewrites: Vec<(String, Ty)> = structs
                .get(owner)
                .map(|sd| {
                    sd.fields
                        .iter()
                        .filter(|f| {
                            contains_handle(&f.ty)
                                && (!nested_only
                                    || !matches!(f.ty, Ty::CompHandle(_)))
                        })
                        .filter_map(|f| {
                            let syn_ty = field_syn.get(&(base.clone(), f.name.clone()))?;
                            let rewritten =
                                rewrite_handle_ty(&f.ty, syn_ty, false, &|s, nested| {
                                    resolve_handle(s, const_env, type_env, nested)
                                });
                            (rewritten != f.ty).then(|| (f.name.clone(), rewritten))
                        })
                        .collect()
                })
                .unwrap_or_default();
                (owner.clone(), rewrites)
            })
            .collect();
        for (owner, rewrites) in &comp_rewrites {
            if let Some(c) = components.get_mut(owner) {
                for f in &mut c.fields {
                    if let Some((_, rewritten)) =
                        rewrites.iter().find(|(n, _)| n == &f.name)
                    {
                        f.ty = rewritten.clone();
                    }
                }
            }
            if let Some(sd) = structs.get_mut(owner) {
                for f in &mut sd.fields {
                    if let Some((_, rewritten)) =
                        rewrites.iter().find(|(n, _)| n == &f.name)
                    {
                        f.ty = rewritten.clone();
                    }
                }
            }
        }
        for (owner, rewrites) in &struct_rewrites {
            if let Some(sd) = structs.get_mut(owner) {
                for f in &mut sd.fields {
                    if let Some((_, rewritten)) =
                        rewrites.iter().find(|(n, _)| n == &f.name)
                    {
                        f.ty = rewritten.clone();
                    }
                }
            }
        }
    }

    // Synthetic TapEvent<A, R> definition (ratchet::tap):
    // canonical layout {cycle: u64, args: A, ret: R} for
    // host tap drain results.
    structs.entry("TapEvent".to_string()).or_insert_with(|| StructDef {
        name: "TapEvent".to_string(),
        is_component: false,
        cl_trace: false,
        derive_default: false,
        fields: vec![
            FieldDef {
                name: "cycle".to_string(),
                ty: Ty::Int(crate::types::IntTy::new(false, 64)),
                class: FieldClass::Plain,
                probe_expr: None,
                probe_target: None,
                probe_state: false,
                probe_default: None,
                loc: None,
            },
            FieldDef {
                name: "args".to_string(),
                ty: Ty::Param("A".to_string()),
                class: FieldClass::Plain,
                probe_expr: None,
                probe_target: None,
                probe_state: false,
                probe_default: None,
                loc: None,
            },
            FieldDef {
                name: "ret".to_string(),
                ty: Ty::Param("R".to_string()),
                class: FieldClass::Plain,
                probe_expr: None,
                probe_target: None,
                probe_state: false,
                probe_default: None,
                loc: None,
            },
        ],
        rust_name: "TapEvent<A, R>".to_string(),
        rust_path: "::ratchet::TapEvent".to_string(),
        is_generic: true,
        generics: syn::parse_quote!(<A, R>),
        type_params: vec!["A".to_string(), "R".to_string()],
        const_params: Vec::new(),
        loc: None,
    });

    if !probe_errors.is_empty() {
        return Err(probe_errors.join("\n"));
    }
    phase!("final");
    if timing {
        eprintln!("timing parse model-build: {:.3}s", t_model.elapsed().as_secs_f64());
    }
    let mut handwritten_default_owners: BTreeSet<String> = BTreeSet::new();
    for imp in &trait_impls {
        let is_default = imp
            .trait_
            .as_ref()
            .and_then(|(_, path, _)| path.segments.last())
            .map(|s| s.ident == "Default")
            .unwrap_or(false);
        if is_default {
            if let Some(owner) = type_name(&imp.self_ty) {
                handwritten_default_owners.insert(owner);
            }
        }
    }
    let mut inherent_default_owners: BTreeSet<String> = BTreeSet::new();
    let mut pure_inherent_default_owners: BTreeSet<String> = BTreeSet::new();
    for imp in &inherent_impls {
        let Some(owner) = type_name(&imp.self_ty) else {
            continue;
        };
        for ii in &imp.items {
            let syn::ImplItem::Fn(f) = ii else { continue };
            if f.sig.ident == "default" && f.sig.inputs.is_empty() {
                inherent_default_owners.insert(owner.clone());
                if has_attr(&imp.attrs, "cl_pure") || has_attr(&f.attrs, "cl_pure") {
                    pure_inherent_default_owners.insert(owner.clone());
                }
            }
        }
    }
    let model = Model {
        structs,
        enums,
        consts,
        consts_by_module,
        const_paths,
        const_modules: const_items
            .iter()
            .map(|(path, c)| {
                let key = const_keys
                    .get(&(path.clone(), c.ident.to_string()))
                    .cloned()
                    .unwrap_or_else(|| c.ident.to_string());
                (key, path.clone())
            })
            .collect(),
        components,
        instantiations,
        enum_instantiations,
        payload_struct_items: supported_struct_items,
        payload_enum_items: supported_enum_items,
        component_struct_items,
        const_items: const_items
            .iter()
            .map(|(path, c)| {
                let key = const_keys
                    .get(&(path.clone(), c.ident.to_string()))
                    .cloned()
                    .unwrap_or_else(|| c.ident.to_string());
                (key, c.clone())
            })
            .collect(),
        type_items: type_items.iter().map(|(_, t)| t.clone()).collect(),
        plain_fns,
        inline_mods,
        helper_fns,
        helper_overloads,
        module_items,
        item_files,
        module_maps,
        pure_paths,
        generic_structs,
        type_aliases,
        alias_defs,
        generic_plain_methods,
        struct_instantiations,
        spec_fns,
        interface_traits,
        plain_traits,
        inherent_impls: supported_inherent_impls,
        trait_impls,
        handwritten_default_owners,
        inherent_default_owners,
        pure_inherent_default_owners,
        cl_impls: supported_cl_impls,
        plain_methods,
        assoc_consts,
        skipped,
        body_hashes: body_ctx
            .bodies
            .iter()
            .map(|(k, es)| {
                (
                    k.clone(),
                    es.iter().map(|e| (e.container.clone(), e.info.hash)).collect(),
                )
            })
            .collect(),
        bodies: body_ctx.bodies,
        lazy_bodies: body_ctx.lazy_bodies,
        body_lookup_failed: body_ctx.lookup_failed,
        source_hash: source_hash.finish(),
        header_hash: header_hash.finish(),
        foreign_hash,
        source_files,
    };
    if let Some(key) = resident_key {
        RESIDENT_MODEL.with(|slot| {
            *slot.borrow_mut() = Some((key, None));
        });
    }
    Ok(model)
}

fn s_has_synth(items: &[syn::ItemStruct], name: &str) -> bool {
    for s in items {
        if s.ident == name {
            for a in &s.attrs {
                if a.path().segments.last().map(|s| s.ident == "cl_component").unwrap_or(false) {
                    let toks = attr_tokens(a).to_string();
                    if toks.contains("synth") {
                        return true;
                    }
                }
            }
        }
    }
    false
}

pub fn impl_container(imp: &syn::ItemImpl) -> String {
    match &*imp.self_ty {
        syn::Type::Path(tp) => tp
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default(),
        _ => String::new(),
    }
}

impl Model {
    /// Unique lazy body for a fn identity, matching
    /// CollectCtx::lookup semantics without the failure
    /// flag: container match wins, else sole entry.
    pub fn lookup_body(
        &self,
        container: &str,
        name: &str,
        line: usize,
        col: usize,
    ) -> Option<&BodyInfo> {
        let entries = self.bodies.get(&(name.to_string(), line, col))?;
        let mut matching = entries.iter().filter(|e| e.container == container);
        if let Some(e) = matching.next() {
            if matching.next().is_none() {
                return Some(&e.info);
            }
            return None;
        }
        if entries.len() == 1 {
            return Some(&entries[0].info);
        }
        None
    }

    /// Whether every blank body in module_items can be
    /// materialized unambiguously. Stub render checks
    /// this on signature miss; false = full re-parse.
    pub fn bodies_fillable(&self) -> bool {
        fn block_ok(
            model: &Model,
            container: &str,
            sig: &syn::Signature,
            block: &syn::Block,
        ) -> bool {
            if !block.stmts.is_empty() {
                return true;
            }
            let pos = sig.ident.span().start();
            model
                .lookup_body(container, &sig.ident.to_string(), pos.line, pos.column)
                .is_some()
        }
        fn item_ok(model: &Model, item: &syn::Item) -> bool {
            match item {
                syn::Item::Fn(f) => block_ok(model, "", &f.sig, &f.block),
                syn::Item::Impl(imp) => {
                    let container = impl_container(imp);
                    imp.items.iter().all(|ii| match ii {
                        syn::ImplItem::Fn(f) => block_ok(model, &container, &f.sig, &f.block),
                        _ => true,
                    })
                }
                syn::Item::Trait(tr) => tr.items.iter().all(|ti| match ti {
                    syn::TraitItem::Fn(f) => match &f.default {
                        Some(b) => block_ok(model, &tr.ident.to_string(), &f.sig, b),
                        None => true,
                    },
                    _ => true,
                }),
                syn::Item::Mod(m) => match &m.content {
                    Some((_, items)) => items.iter().all(|it| item_ok(model, it)),
                    None => true,
                },
                _ => true,
            }
        }
        !self.lazy_bodies
            || self.module_items.iter().all(|(_, item)| item_ok(self, item))
    }

    /// Fill blank fn bodies in a cloned item from the
    /// lazy body store. Non-empty bodies (full-parse
    /// files in a mixed collect) are left exact.
    pub fn fill_item_bodies(&self, item: &mut syn::Item) -> Result<(), String> {
        fn fill_block(
            model: &Model,
            container: &str,
            sig: &syn::Signature,
            block: &mut syn::Block,
        ) -> Result<(), String> {
            if !block.stmts.is_empty() {
                return Ok(());
            }
            let pos = sig.ident.span().start();
            let info = model
                .lookup_body(container, &sig.ident.to_string(), pos.line, pos.column)
                .ok_or_else(|| {
                    format!("lazy body lookup failed for {}", sig.ident)
                })?;
            *block = info.materialize()?;
            Ok(())
        }
        match item {
            syn::Item::Fn(f) => fill_block(self, "", &f.sig, &mut f.block),
            syn::Item::Impl(imp) => {
                let container = impl_container(imp);
                for ii in &mut imp.items {
                    if let syn::ImplItem::Fn(f) = ii {
                        fill_block(self, &container, &f.sig, &mut f.block)?;
                    }
                }
                Ok(())
            }
            syn::Item::Trait(tr) => {
                let container = tr.ident.to_string();
                for ti in &mut tr.items {
                    if let syn::TraitItem::Fn(f) = ti {
                        if let Some(b) = &mut f.default {
                            fill_block(self, &container, &f.sig, b)?;
                        }
                    }
                }
                Ok(())
            }
            syn::Item::Mod(m) => {
                if let Some((_, items)) = &mut m.content {
                    for it in items {
                        self.fill_item_bodies(it)?;
                    }
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// Hash of the instantiation sets (component + struct).
    /// Together with header_hash this keys resident memos
    /// of layouts/dep-ctx: everything else those derive
    /// from is header text, but turbofish in bodies can
    /// add instantiations without touching headers.
    pub fn instantiation_hash(&self) -> u64 {
        let mut h = crate::hash::FastHasher::new();
        for inst in &self.instantiations {
            h.write_str(&inst.mangled);
            for t in &inst.type_args {
                h.write_str(&t.key());
            }
            for (n, t, v) in &inst.const_args {
                h.write_str(n);
                h.write_str(&t.key());
                h.write_u64(*v as u64);
            }
        }
        for inst in &self.enum_instantiations {
            h.write_str(&inst.mangled);
            for t in &inst.type_args {
                h.write_str(&t.key());
            }
            for (n, t, v) in &inst.const_args {
                h.write_str(n);
                h.write_str(&t.key());
                h.write_u64(*v as u64);
            }
        }
        for inst in &self.struct_instantiations {
            h.write_str(&inst.mangled);
            for t in &inst.type_args {
                h.write_str(&t.key());
            }
            for v in &inst.const_args {
                h.write_u64(*v as u64);
            }
        }
        h.finish()
    }

    pub fn const_vals(&self) -> FastMap<String, i128> {
        // Only consts the frontend evaluator resolved: an
        // unevaluated initializer's placeholder 0 must not
        // leak into const-generic arguments or const
        // expressions (those fall back honestly instead).
        // Ordinary expression uses read the real value
        // through the `__cl_const_*` stub shim.
        self.consts
            .iter()
            .filter(|(_, v)| v.value_known)
            .map(|(k, v)| (k.clone(), v.value))
            .collect()
    }

    pub fn struct_names(&self) -> FastSet<String> {
        self.structs.keys().cloned().collect()
    }

    pub fn enum_names(&self) -> FastSet<String> {
        self.enums.keys().cloned().collect()
    }
}


#[cfg(test)]
mod enum_inst_tests {
    use super::enum_inst_mangled;
    use crate::types::{IntTy, Ty};

    #[test]
    fn mangled_const_args() {
        assert_eq!(
            enum_inst_mangled("L1CPredHandle", &[], &[4096, 20, 64]),
            "L1CPredHandle__4096__20__64"
        );
    }

    #[test]
    fn mangled_type_and_const_args() {
        assert_eq!(
            enum_inst_mangled(
                "E",
                &[Ty::Int(IntTy::new(false, 64))],
                &[3]
            ),
            "E__u64__3"
        );
    }

    #[test]
    fn mangled_no_args_is_base() {
        assert_eq!(enum_inst_mangled("E", &[], &[]), "E");
    }
}
