//! Bounded unroll (SPEC §13, v0.27): recursion and
//! data-dependent loops to synth CL, opt-in via
//! `AutoConfig::unroll` (default off; existing behavior
//! unchanged).
//!
//! Mechanism:
//! - **Recursion** (direct and mutual): each strongly
//!   connected component of the name-based call graph
//!   becomes a clone chain. For bound `B` (maximum
//!   recursive re-entries beyond the entry call, so `B + 1`
//!   nested activations), each member gets body clones at
//!   levels `0..=B` — level 0 keeps the original name and
//!   interface attributes, calls inside the SCC retarget
//!   to level+1 — plus a fault stub at level `B + 1` that
//!   panics with the named bound-exceed fault. The call
//!   graph of the output is acyclic; combinational and
//!   cycle-exact within the bound, faulting by name at the
//!   exceed call (prefix side effects match the original;
//!   the original would diverge or compute past the bound
//!   under a violated obligation — that delta is ledgered,
//!   never silent truncation). Saturate is opt-in and only
//!   for unit-return recursion (the stub drops the deeper
//!   recursion); a value-returning saturate has no value
//!   to invent and is a named error.
//! - **Data-dependent loops** (`loop`, `while` without a
//!   const comparison bound, `while`/`for` over a runtime
//!   bound): a bounded `for _ in 0..BOUND` with a done
//!   flag. `while`/`loop` re-test the original condition /
//!   break state after the bounded loop and fault by name
//!   if another iteration would run (check at exceed;
//!   condition evaluation count matches the original,
//!   including the final check). Runtime-range `for`
//!   pre-checks the iteration count on the original
//!   start/end values before any body execution
//!   (fault before side effects, matching a contract
//!   assert on the count). `break` at the loop's own level
//!   sets the done flag; `break value` rides an `Option`
//!   result. Already-synth loops (const range, comparison
//!   against a const bound) are left untouched.
//!
//! Bound resolution, priority order: config bound
//! (`UnrollConfig::bounds`) -> `#[autosynth_unroll(bound =
//! ...)]` annotation -> construction (fixed-array
//! `len()`) -> `requires` -> `invariant` (function or
//! owner struct) -> in-body `assert!` -> `ensures` ->
//! bound facts (`AutoConfig::bound_facts`, contract
//! carry-over supplied by the caller). A predicate
//! `x <= E` / `x < E` on a relevant name (recursive
//! parameter, range end, loop-condition name) gives bound
//! `E` / `E - 1`: the maximum relevant value, used as the
//! iteration / re-entry cap. The predicate is a bound
//! *source*, not a termination proof — the obligation
//! (iterations / depth <= bound) is enforced by the
//! emitted fault on the runtime-assert rung, discharged
//! externally on the formal rung (loop assert omitted;
//! recursion stub kept as unreachable guard), truncated
//! only on the saturate opt-in rung, and proven on the
//! construction rung (no check emitted). Symbolic bounds
//! (`DEPTH`, `DEPTH - 1`) stay symbolic for loops (const
//! range + code-size cap assert); recursion clone counts
//! need a literal, resolved through
//! `UnrollConfig::param_values` or file consts, else a
//! named error. Plain-config field bounds
//! (`self.capacity`) resolve through `param_values`.
//!
//! Named errors, never silent skips: no bound source,
//! bound over the code-size cap (`max_unroll` /
//! `max_total_clones`), non-const bound expression,
//! symbolic recursion bound without a value, recursion
//! through `#[latency]` / trait impl / caller effects
//! (unique call site) / state writes / fn-value reference
//! / macro tokens / nested fn, saturate on value-returning
//! recursion, `while let` over a non-place scrutinee.
//! Recursion inside blackbox components and `#[cfg(test)]`
//! is untouched (blackbox is the sim model), ledgered as
//! an obligation. `dyn`/fn-pointer/heap surface is the
//! pre-scan's named rejection, before this pass.

use crate::census::{range_bound_is_const, while_is_bounded};
use crate::narrow::Rung;
use crate::transform::type_head;
use crate::{AutoError, AutoReport, BoundFact, BoundSource, Location, UnrollConfig};
use quote::{format_ident, quote, ToTokens};
use std::collections::{BTreeSet, HashMap, HashSet};
use syn::visit::{self, Visit};
use syn::visit_mut::{self, VisitMut};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnrollKind {
    Recursion,
    MutualRecursion,
    WhileLoop,
    BareLoop,
    ForLoop,
}

impl UnrollKind {
    pub fn name(&self) -> &'static str {
        match self {
            UnrollKind::Recursion => "recursion",
            UnrollKind::MutualRecursion => "mutual-recursion",
            UnrollKind::WhileLoop => "while-loop",
            UnrollKind::BareLoop => "bare-loop",
            UnrollKind::ForLoop => "for-loop",
        }
    }
}

/// One ledgered unroll site: bound source, bound
/// value/expression, obligation rung, code-size blowup.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnrollSite {
    /// Site name: qualified function (SCC members joined
    /// with ` + `) or `qualified#loopN`.
    pub name: String,
    pub kind: UnrollKind,
    pub location: Location,
    /// Bound expression as emitted (`8`, `DEPTH - 1`).
    pub bound_expr: String,
    /// Literal bound when resolved (iterations /
    /// recursion re-entries).
    pub bound_value: Option<u64>,
    pub bound_source: BoundSource,
    /// Provenance text (predicate / config target / ...).
    pub provenance: String,
    pub rung: Rung,
    /// Code-size blowup, stated for source and SV unroll
    /// (e.g. `9 body clones + fault stub per member (x10
    /// fns)`, `bounded for, SV unrolls <= 8 body copies`).
    pub blowup: String,
    /// The obligation carried by the transformed code.
    pub obligation: String,
    /// Named fault message emitted at the exceed point
    /// (empty on construction / saturate rungs).
    pub fault: String,
}

// ---------- collected file facts ----------

#[derive(Clone)]
struct FnInfo {
    qualified: String,
    bare: String,
    owner: Option<String>,
    module: Vec<String>,
    attrs: Vec<syn::Attribute>,
    sig: syn::Signature,
    body: syn::Block,
    location: Location,
    latency: bool,
    trait_impl: bool,
    params: Vec<String>,
}

#[derive(Clone, Default)]
struct StructInfo {
    invariants: Vec<syn::Expr>,
    array_fields: HashMap<String, syn::Expr>,
}

#[derive(Default)]
struct Facts {
    fns: Vec<FnInfo>,
    structs: HashMap<String, StructInfo>,
    const_items: HashMap<String, syn::Expr>,
    blackbox: HashSet<String>,
}

fn is_cfg_test(attrs: &[syn::Attribute]) -> bool {
    attrs
        .iter()
        .any(|a| a.path().is_ident("cfg") && a.to_token_stream().to_string().contains("test"))
}

fn attr_name(attr: &syn::Attribute) -> String {
    attr.path()
        .segments
        .last()
        .map(|s| s.ident.to_string())
        .unwrap_or_default()
}

/// `#[requires(pred)]` etc: first expression in the list.
fn contract_exprs(attrs: &[syn::Attribute], names: &[&str]) -> Vec<(String, syn::Expr)> {
    let mut out = Vec::new();
    for attr in attrs {
        let name = attr_name(attr);
        if !names.contains(&name.as_str()) {
            continue;
        }
        if let syn::Meta::List(list) = &attr.meta {
            if let Ok(expr) = syn::parse2::<syn::Expr>(list.tokens.clone()) {
                out.push((name, expr));
            }
        }
    }
    out
}

struct Annotation {
    bound: Option<syn::Expr>,
    formal: bool,
    saturate: bool,
}

/// `#[autosynth_unroll(8)]` / `(bound = DEPTH)` /
/// `(bound = 8, formal)` / `(bound = 8, saturate)`.
fn unroll_annotation(attrs: &[syn::Attribute]) -> Option<Annotation> {
    for attr in attrs {
        if attr_name(attr) != "autosynth_unroll" {
            continue;
        }
        let mut ann = Annotation {
            bound: None,
            formal: false,
            saturate: false,
        };
        if let syn::Meta::List(list) = &attr.meta {
            use syn::parse::Parser;
            if let Ok(metas) =
                syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated
                    .parse2(list.tokens.clone())
            {
                for meta in metas {
                    match meta {
                        syn::Meta::NameValue(nv) if nv.path.is_ident("bound") => {
                            ann.bound = Some(nv.value.clone());
                        }
                        syn::Meta::Path(p) if p.is_ident("formal") => ann.formal = true,
                        syn::Meta::Path(p) if p.is_ident("saturate") => ann.saturate = true,
                        _ => {}
                    }
                }
            }
            if ann.bound.is_none() {
                if let Ok(expr) = syn::parse2::<syn::Expr>(list.tokens.clone()) {
                    ann.bound = Some(expr);
                }
            }
        }
        return Some(ann);
    }
    None
}

fn collect_facts(file_name: &str, file: &syn::File) -> Facts {
    let mut facts = Facts::default();
    // Blackbox owners first (struct scan, top + mods).
    fn scan_blackbox(items: &[syn::Item], facts: &mut Facts) {
        for item in items {
            match item {
                syn::Item::Struct(s) => {
                    for attr in &s.attrs {
                        if attr.path().is_ident("cl_component")
                            && attr.to_token_stream().to_string().contains("blackbox")
                        {
                            facts.blackbox.insert(s.ident.to_string());
                        }
                    }
                }
                syn::Item::Mod(m) => {
                    if let Some((_, items)) = &m.content {
                        scan_blackbox(items, facts);
                    }
                }
                _ => {}
            }
        }
    }
    scan_blackbox(&file.items, &mut facts);
    collect_items(file_name, &file.items, &[], &mut facts);
    facts
}

fn collect_items(file_name: &str, items: &[syn::Item], module: &[String], facts: &mut Facts) {
    for item in items {
        match item {
            syn::Item::Mod(m) => {
                if is_cfg_test(&m.attrs) {
                    continue;
                }
                if let Some((_, items)) = &m.content {
                    let mut module = module.to_vec();
                    module.push(m.ident.to_string());
                    collect_items(file_name, items, &module, facts);
                }
            }
            syn::Item::Struct(s) => {
                let mut info = StructInfo::default();
                for (_, expr) in contract_exprs(&s.attrs, &["invariant"]) {
                    info.invariants.push(expr);
                }
                for field in &s.fields {
                    if let (Some(ident), syn::Type::Array(arr)) = (&field.ident, &field.ty) {
                        info.array_fields.insert(ident.to_string(), arr.len.clone());
                    }
                }
                facts.structs.insert(s.ident.to_string(), info);
            }
            syn::Item::Const(c) => {
                facts
                    .const_items
                    .insert(c.ident.to_string(), (*c.expr).clone());
            }
            syn::Item::Fn(f) => {
                if is_cfg_test(&f.attrs) {
                    continue;
                }
                let bare = f.sig.ident.to_string();
                let qualified = if module.is_empty() {
                    bare.clone()
                } else {
                    format!("{}::{bare}", module.join("::"))
                };
                facts.fns.push(FnInfo {
                    qualified,
                    bare,
                    owner: None,
                    module: module.to_vec(),
                    attrs: f.attrs.clone(),
                    sig: f.sig.clone(),
                    body: (*f.block).clone(),
                    location: Location::from_span(file_name, f.sig.ident.span()),
                    latency: f.attrs.iter().any(|a| attr_name(a) == "latency"),
                    trait_impl: false,
                    params: param_names(&f.sig),
                });
            }
            syn::Item::Impl(im) => {
                let owner = type_head(&im.self_ty).unwrap_or_default();
                if facts.blackbox.contains(&owner) {
                    continue;
                }
                for it in &im.items {
                    if let syn::ImplItem::Fn(m) = it {
                        if is_cfg_test(&m.attrs) {
                            continue;
                        }
                        let bare = m.sig.ident.to_string();
                        facts.fns.push(FnInfo {
                            qualified: format!("{owner}::{bare}"),
                            bare,
                            owner: Some(owner.clone()),
                            module: module.to_vec(),
                            attrs: m.attrs.clone(),
                            sig: m.sig.clone(),
                            body: m.block.clone(),
                            location: Location::from_span(file_name, m.sig.ident.span()),
                            latency: m.attrs.iter().any(|a| attr_name(a) == "latency"),
                            trait_impl: im.trait_.is_some(),
                            params: param_names(&m.sig),
                        });
                    }
                }
            }
            _ => {}
        }
    }
}

fn param_names(sig: &syn::Signature) -> Vec<String> {
    let mut out = Vec::new();
    for input in &sig.inputs {
        if let syn::FnArg::Typed(t) = input {
            if let syn::Pat::Ident(p) = &*t.pat {
                out.push(p.ident.to_string());
            }
        }
    }
    out
}

/// Local array lengths in a function body: `let a: [T; N]`,
/// `let a = [x; N]`, `let a = [x, y, z]`.
fn local_array_lens(body: &syn::Block) -> HashMap<String, syn::Expr> {
    struct Collect(HashMap<String, syn::Expr>);
    impl<'ast> Visit<'ast> for Collect {
        fn visit_local(&mut self, node: &'ast syn::Local) {
            let (name, ty) = match &node.pat {
                syn::Pat::Ident(p) => (Some(p.ident.to_string()), None),
                syn::Pat::Type(t) => match &*t.pat {
                    syn::Pat::Ident(p) => (Some(p.ident.to_string()), Some(&*t.ty)),
                    _ => (None, None),
                },
                _ => (None, None),
            };
            if let Some(name) = name {
                if let Some(syn::Type::Array(arr)) = ty {
                    self.0.insert(name.clone(), arr.len.clone());
                } else if let Some(init) = &node.init {
                    if let syn::Expr::Array(arr) = &*init.expr {
                        let n = arr.elems.len();
                        self.0.insert(name.clone(), syn::parse_quote!(#n));
                    } else if let syn::Expr::Repeat(rep) = &*init.expr {
                        self.0.insert(name.clone(), (*rep.len).clone());
                    }
                }
            }
            visit::visit_local(self, node);
        }
    }
    let mut collect = Collect(HashMap::new());
    collect.visit_block(body);
    collect.0
}

// ---------- bound candidates and resolution ----------

#[derive(Clone)]
struct Candidate {
    rank: u8,
    bound: syn::Expr,
    source: BoundSource,
    provenance: String,
    construction: bool,
}

const RANK_CONFIG: u8 = 0;
const RANK_ANNOTATION: u8 = 1;
const RANK_CONSTRUCTION: u8 = 2;
const RANK_REQUIRES: u8 = 3;
const RANK_INVARIANT: u8 = 4;
const RANK_ASSERT: u8 = 5;
const RANK_ENSURES: u8 = 6;
const RANK_BOUND_FACT: u8 = 7;

fn expr_text(expr: &syn::Expr) -> String {
    expr.to_token_stream().to_string()
}

/// Last-segment name of a place expression (`n`,
/// `self.count`, `req.count` -> `count`).
fn place_name(expr: &syn::Expr) -> Option<String> {
    match expr {
        syn::Expr::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()),
        syn::Expr::Field(f) => match &f.member {
            syn::Member::Named(id) => Some(id.to_string()),
            syn::Member::Unnamed(_) => None,
        },
        syn::Expr::Paren(p) => place_name(&p.expr),
        syn::Expr::Group(g) => place_name(&g.expr),
        _ => None,
    }
}

/// Affine place: `x`, `x + c`, `x - c`, `c + x` ->
/// (name, offset).
fn affine_place(expr: &syn::Expr) -> Option<(String, i128)> {
    if let Some(name) = place_name(expr) {
        return Some((name, 0));
    }
    if let syn::Expr::Binary(b) = expr {
        let lit = |e: &syn::Expr| -> Option<i128> {
            if let syn::Expr::Lit(l) = e {
                if let syn::Lit::Int(i) = &l.lit {
                    return i.base10_parse::<i128>().ok();
                }
            }
            None
        };
        match b.op {
            syn::BinOp::Add(_) => {
                if let (Some(name), Some(c)) = (place_name(&b.left), lit(&b.right)) {
                    return Some((name, c));
                }
                if let (Some(c), Some(name)) = (lit(&b.left), place_name(&b.right)) {
                    return Some((name, c));
                }
            }
            syn::BinOp::Sub(_) => {
                if let (Some(name), Some(c)) = (place_name(&b.left), lit(&b.right)) {
                    return Some((name, -c));
                }
            }
            _ => {}
        }
    }
    None
}

/// Candidates from a predicate `x <= E` / `x < E` (and
/// flipped forms, conjunctions). Bound is the maximum
/// relevant value: `E - offset` for `<=`, one less for
/// `<`. With `allow_any`, predicates on any name count
/// (owner invariant / function contract for a loop whose
/// condition does not name the bounded value).
fn predicate_candidates(
    expr: &syn::Expr,
    relevant: &[String],
    allow_any: bool,
    rank: u8,
    source: BoundSource,
    label: &str,
    out: &mut Vec<Candidate>,
) {
    match expr {
        syn::Expr::Binary(b) if matches!(b.op, syn::BinOp::And(_)) => {
            predicate_candidates(&b.left, relevant, allow_any, rank, source, label, out);
            predicate_candidates(&b.right, relevant, allow_any, rank, source, label, out);
        }
        syn::Expr::Binary(b)
            if matches!(
                b.op,
                syn::BinOp::Lt(_) | syn::BinOp::Le(_) | syn::BinOp::Gt(_) | syn::BinOp::Ge(_)
            ) =>
        {
            let (target, bound_expr, strict) = match b.op {
                syn::BinOp::Lt(_) => (&*b.left, &*b.right, true),
                syn::BinOp::Le(_) => (&*b.left, &*b.right, false),
                syn::BinOp::Gt(_) => (&*b.right, &*b.left, true),
                _ => (&*b.right, &*b.left, false),
            };
            if let Some((name, offset)) = affine_place(target) {
                if allow_any || relevant.iter().any(|r| r == &name) {
                    let adj = offset + if strict { 1 } else { 0 };
                    let bound: syn::Expr = if adj == 0 {
                        bound_expr.clone()
                    } else if adj > 0 {
                        let adj = adj as u64;
                        syn::parse_quote!((#bound_expr) - #adj)
                    } else {
                        let adj = (-adj) as u64;
                        syn::parse_quote!((#bound_expr) + #adj)
                    };
                    out.push(Candidate {
                        rank,
                        bound,
                        source,
                        provenance: format!("{label} `{}`", expr_text(expr)),
                        construction: false,
                    });
                }
            }
        }
        syn::Expr::Paren(p) => {
            predicate_candidates(&p.expr, relevant, allow_any, rank, source, label, out)
        }
        syn::Expr::Group(g) => {
            predicate_candidates(&g.expr, relevant, allow_any, rank, source, label, out)
        }
        _ => {}
    }
}

/// `assert!(pred, ...)` predicates in a body (any depth;
/// the assert is a bound source, its own fault stays).
fn assert_predicates(body: &syn::Block) -> Vec<syn::Expr> {
    struct Collect(Vec<syn::Expr>);
    impl<'ast> Visit<'ast> for Collect {
        fn visit_macro(&mut self, node: &'ast syn::Macro) {
            let name = node
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default();
            if name == "assert" || name == "debug_assert" {
                use syn::parse::Parser;
                if let Ok(exprs) =
                    syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated
                        .parse2(node.tokens.clone())
                {
                    if let Some(first) = exprs.into_iter().next() {
                        self.0.push(first);
                    }
                }
            }
        }
    }
    let mut collect = Collect(Vec::new());
    collect.visit_block(body);
    collect.0
}

struct Resolved {
    expr: syn::Expr,
    text: String,
    value: Option<u64>,
    source: BoundSource,
    provenance: String,
    construction: bool,
}

/// Substitute configured param/plain-config values into a
/// bound expression (`DEPTH` -> literal when valued,
/// `self.capacity` -> literal when `capacity` is valued).
fn substitute_values(expr: &syn::Expr, values: &HashMap<String, u64>) -> syn::Expr {
    struct Subst<'a>(&'a HashMap<String, u64>);
    impl VisitMut for Subst<'_> {
        fn visit_expr_mut(&mut self, node: &mut syn::Expr) {
            let replacement = match &*node {
                syn::Expr::Path(p) if p.path.segments.len() == 1 => {
                    let name = p.path.segments[0].ident.to_string();
                    self.0.get(&name).copied()
                }
                syn::Expr::Field(f) => match &f.member {
                    syn::Member::Named(id) => self.0.get(&id.to_string()).copied(),
                    syn::Member::Unnamed(_) => None,
                },
                _ => None,
            };
            if let Some(v) = replacement {
                *node = syn::parse_quote!(#v);
                return;
            }
            visit_mut::visit_expr_mut(self, node);
        }
    }
    let mut expr = expr.clone();
    Subst(values).visit_expr_mut(&mut expr);
    expr
}

fn eval_bound(
    expr: &syn::Expr,
    const_items: &HashMap<String, syn::Expr>,
    depth: usize,
) -> Option<i128> {
    if depth > 16 {
        return None;
    }
    match expr {
        syn::Expr::Lit(l) => match &l.lit {
            syn::Lit::Int(i) => i.base10_parse::<i128>().ok(),
            _ => None,
        },
        syn::Expr::Path(p) => {
            let name = p.path.segments.last()?.ident.to_string();
            let inner = const_items.get(&name)?;
            eval_bound(inner, const_items, depth + 1)
        }
        syn::Expr::Paren(p) => eval_bound(&p.expr, const_items, depth + 1),
        syn::Expr::Group(g) => eval_bound(&g.expr, const_items, depth + 1),
        syn::Expr::Cast(c) => eval_bound(&c.expr, const_items, depth + 1),
        syn::Expr::Unary(u) => {
            let v = eval_bound(&u.expr, const_items, depth + 1)?;
            match u.op {
                syn::UnOp::Neg(_) => v.checked_neg(),
                _ => None,
            }
        }
        syn::Expr::Binary(b) => {
            let l = eval_bound(&b.left, const_items, depth + 1)?;
            let r = eval_bound(&b.right, const_items, depth + 1)?;
            match b.op {
                syn::BinOp::Add(_) => l.checked_add(r),
                syn::BinOp::Sub(_) => l.checked_sub(r),
                syn::BinOp::Mul(_) => l.checked_mul(r),
                syn::BinOp::Div(_) => l.checked_div(r),
                syn::BinOp::Rem(_) => l.checked_rem(r),
                syn::BinOp::Shl(_) => u32::try_from(r).ok().and_then(|r| l.checked_shl(r)),
                syn::BinOp::Shr(_) => u32::try_from(r).ok().and_then(|r| l.checked_shr(r)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn resolve_candidate(
    cand: &Candidate,
    config: &UnrollConfig,
    facts: &Facts,
    site: &str,
    location: &Location,
) -> Result<Resolved, AutoError> {
    let values: HashMap<String, u64> = config.param_values.iter().cloned().collect();
    let expr = substitute_values(&cand.bound, &values);
    if !range_bound_is_const(&expr) {
        return Err(AutoError::new(
            "UnrollBoundNotConst",
            format!(
                "unroll bound `{}` for `{site}` ({}) is not a const expression; \
                 spell it over a literal / const generic, or supply the \
                 plain-config value via UnrollConfig::param_values",
                expr_text(&expr),
                cand.provenance
            ),
            location.clone(),
        ));
    }
    let value = match eval_bound(&expr, &facts.const_items, 0) {
        Some(v) if v < 0 => {
            return Err(AutoError::new(
                "UnrollBoundNegative",
                format!(
                    "unroll bound `{}` for `{site}` evaluates to {v}; \
                     a bound is an iteration / re-entry count",
                    expr_text(&expr)
                ),
                location.clone(),
            ));
        }
        Some(v) => Some(v as u64),
        None => None,
    };
    if let Some(v) = value {
        if v > config.max_unroll {
            return Err(AutoError::new(
                "UnrollBoundTooLarge",
                format!(
                    "unroll bound {v} for `{site}` ({}) exceeds the code-size \
                     cap max_unroll = {}; raise the cap explicitly or tighten \
                     the bound — the unroll is never silently truncated",
                    cand.provenance, config.max_unroll
                ),
                location.clone(),
            ));
        }
    }
    Ok(Resolved {
        text: expr_text(&expr),
        expr,
        value,
        source: cand.source,
        provenance: cand.provenance.clone(),
        construction: cand.construction,
    })
}

/// Pick the highest-priority resolvable candidate. An
/// unresolvable higher-priority candidate (non-const
/// bound) falls through to the next source; if none
/// resolve, the highest-priority error is reported. A
/// bound over the code-size cap does not fall through:
/// silently taking a smaller bound would fault earlier
/// than the stated source.
fn pick_bound(
    mut candidates: Vec<Candidate>,
    config: &UnrollConfig,
    facts: &Facts,
    site: &str,
    location: &Location,
    remedy: &str,
) -> Result<Resolved, AutoError> {
    candidates.sort_by(|a, b| {
        a.rank
            .cmp(&b.rank)
            .then_with(|| a.provenance.cmp(&b.provenance))
    });
    let mut first_err: Option<AutoError> = None;
    for cand in &candidates {
        match resolve_candidate(cand, config, facts, site, location) {
            Ok(resolved) => return Ok(resolved),
            Err(e) => {
                if e.name == "UnrollBoundTooLarge" || e.name == "UnrollBoundNegative" {
                    return Err(e);
                }
                if first_err.is_none() {
                    first_err = Some(e);
                }
            }
        }
    }
    if let Some(e) = first_err {
        return Err(e);
    }
    Err(AutoError::new(
        "UnrollNoBound",
        format!(
            "no unroll bound source for `{site}`: {remedy}; bounded unroll \
             needs a bound (config, #[autosynth_unroll(bound = ...)], \
             requires/invariant/assert/ensures, or a bound fact) and faults \
             on exceed — it never truncates silently"
        ),
        location.clone(),
    ))
}

fn name_matches(names: &[String], list: &[String]) -> bool {
    names.iter().any(|n| list.iter().any(|m| m == n))
}

/// Candidates shared by loop and recursion sites in one
/// function: config, annotation, contracts, asserts,
/// bound facts. `site_names` are the names a config /
/// formal / saturate entry may target; `relevant` are the
/// value names a predicate may bound.
#[allow(clippy::too_many_arguments)]
fn fn_candidates(
    info: &FnInfo,
    facts: &Facts,
    config: &UnrollConfig,
    bound_facts: &[BoundFact],
    site_names: &[String],
    relevant: &[String],
    allow_any_predicate: bool,
    location: &Location,
) -> Result<Vec<Candidate>, AutoError> {
    let mut out = Vec::new();
    for bound in &config.bounds {
        if site_names.iter().any(|n| n == &bound.target) {
            let expr: syn::Expr = syn::parse_str(&bound.bound).map_err(|e| {
                AutoError::new(
                    "UnrollBoundParse",
                    format!(
                        "config unroll bound `{}` for `{}` does not parse: {e}",
                        bound.bound, bound.target
                    ),
                    location.clone(),
                )
            })?;
            out.push(Candidate {
                rank: RANK_CONFIG,
                bound: expr,
                source: bound.source,
                provenance: format!("config bound for `{}`", bound.target),
                construction: false,
            });
        }
    }
    if let Some(ann) = unroll_annotation(&info.attrs) {
        if let Some(bound) = ann.bound {
            out.push(Candidate {
                rank: RANK_ANNOTATION,
                bound,
                source: BoundSource::Annotation,
                provenance: format!("#[autosynth_unroll] on `{}`", info.qualified),
                construction: false,
            });
        }
    }
    for (name, expr) in contract_exprs(&info.attrs, &["requires", "invariant", "ensures"]) {
        let (rank, source) = match name.as_str() {
            "requires" => (RANK_REQUIRES, BoundSource::Requires),
            "invariant" => (RANK_INVARIANT, BoundSource::Invariant),
            _ => (RANK_ENSURES, BoundSource::Ensures),
        };
        predicate_candidates(
            &expr,
            relevant,
            allow_any_predicate,
            rank,
            source,
            &format!("#[{name}] on `{}`", info.qualified),
            &mut out,
        );
    }
    if let Some(owner) = &info.owner {
        if let Some(struct_info) = facts.structs.get(owner) {
            for expr in &struct_info.invariants {
                predicate_candidates(
                    expr,
                    relevant,
                    allow_any_predicate,
                    RANK_INVARIANT,
                    BoundSource::Invariant,
                    &format!("#[invariant] on `{owner}`"),
                    &mut out,
                );
            }
        }
    }
    for pred in assert_predicates(&info.body) {
        predicate_candidates(
            &pred,
            relevant,
            false,
            RANK_ASSERT,
            BoundSource::Assert,
            &format!("assert! in `{}`", info.qualified),
            &mut out,
        );
    }
    for fact in bound_facts {
        if relevant.iter().any(|r| r == &fact.target)
            || site_names.iter().any(|n| n == &fact.target)
        {
            if let Ok(pred) = syn::parse_str::<syn::Expr>(&fact.predicate) {
                let before = out.len();
                predicate_candidates(
                    &pred,
                    relevant,
                    true,
                    RANK_BOUND_FACT,
                    fact.source,
                    &format!("bound fact on `{}`", fact.target),
                    &mut out,
                );
                if out.len() == before {
                    // Predicate form not `x <= E`; try the
                    // predicate itself as a bound expression
                    // only when it is a plain const expr.
                    if range_bound_is_const(&pred) {
                        out.push(Candidate {
                            rank: RANK_BOUND_FACT,
                            bound: pred,
                            source: fact.source,
                            provenance: format!("bound fact on `{}`", fact.target),
                            construction: false,
                        });
                    }
                }
            }
        }
    }
    Ok(out)
}

fn fault_message(site: &str, what: &str, resolved: &Resolved) -> String {
    let provenance = resolved.provenance.replace('"', "'");
    format!(
        "autosynth unroll bound-exceed fault: {site} {what} exceeds bound {} \
         ({} bound; {provenance})",
        resolved.text,
        resolved.source.name()
    )
}

// ---------- loops ----------

#[derive(Clone)]
struct LoopDecision {
    site: UnrollSite,
    bound_expr: syn::Expr,
    bound_value: Option<u64>,
    rung: Rung,
    fault: String,
    fresh: usize,
}

fn cond_names(expr: &syn::Expr) -> Vec<String> {
    struct Collect(Vec<String>);
    impl<'ast> Visit<'ast> for Collect {
        fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
            if let Some(seg) = node.path.segments.last() {
                let name = seg.ident.to_string();
                if !self.0.contains(&name) {
                    self.0.push(name);
                }
            }
            visit::visit_expr_path(self, node);
        }
        fn visit_expr_field(&mut self, node: &'ast syn::ExprField) {
            if let syn::Member::Named(id) = &node.member {
                let name = id.to_string();
                if !self.0.contains(&name) {
                    self.0.push(name);
                }
            }
            visit::visit_expr_field(self, node);
        }
    }
    let mut collect = Collect(Vec::new());
    collect.visit_expr(expr);
    collect.0
}

/// Fixed-array `len()` construction bound: receiver is a
/// local array or `self.<array field>`.
fn array_len_bound(expr: &syn::Expr, info: &FnInfo, facts: &Facts) -> Option<(syn::Expr, String)> {
    let syn::Expr::MethodCall(call) = expr else {
        return None;
    };
    if call.method != "len" || !call.args.is_empty() {
        return None;
    }
    match &*call.receiver {
        syn::Expr::Path(p) if p.path.segments.len() == 1 => {
            let name = p.path.segments[0].ident.to_string();
            let lens = local_array_lens(&info.body);
            lens.get(&name)
                .cloned()
                .map(|len| (len, format!("fixed-array local `{name}` length")))
        }
        syn::Expr::Field(f) => {
            let syn::Member::Named(id) = &f.member else {
                return None;
            };
            let is_self = matches!(&*f.base, syn::Expr::Path(p) if p.path.is_ident("self"));
            if !is_self {
                return None;
            }
            let owner = info.owner.as_ref()?;
            let struct_info = facts.structs.get(owner)?;
            struct_info
                .array_fields
                .get(&id.to_string())
                .cloned()
                .map(|len| (len, format!("fixed-array field `{owner}.{id}` length")))
        }
        _ => None,
    }
}

/// Is this `while` already synth (comparison against a
/// const bound)? `while i < DEPTH`, `while i > 0` stay;
/// `while i < n`, `while flag` are data-dependent sites.
fn while_already_synth(cond: &syn::Expr) -> bool {
    if !while_is_bounded(cond) {
        return false;
    }
    fn comparison_const_side(expr: &syn::Expr) -> bool {
        match expr {
            syn::Expr::Binary(b)
                if matches!(
                    b.op,
                    syn::BinOp::Lt(_)
                        | syn::BinOp::Le(_)
                        | syn::BinOp::Gt(_)
                        | syn::BinOp::Ge(_)
                        | syn::BinOp::Ne(_)
                ) =>
            {
                range_bound_is_const(&b.left) || range_bound_is_const(&b.right)
            }
            syn::Expr::Binary(b) if matches!(b.op, syn::BinOp::And(_)) => {
                comparison_const_side(&b.left) || comparison_const_side(&b.right)
            }
            syn::Expr::Paren(p) => comparison_const_side(&p.expr),
            syn::Expr::Group(g) => comparison_const_side(&g.expr),
            _ => false,
        }
    }
    comparison_const_side(cond)
}

struct LoopAnalyzer<'a> {
    file_name: &'a str,
    facts: &'a Facts,
    config: &'a UnrollConfig,
    bound_facts: &'a [BoundFact],
    decisions: HashMap<(usize, usize), LoopDecision>,
    errors: Vec<AutoError>,
    fn_stack: Vec<Option<usize>>,
    impl_stack: Vec<String>,
    module_stack: Vec<String>,
    loop_counter: HashMap<String, usize>,
    fresh: usize,
    skip_depth: usize,
}

impl LoopAnalyzer<'_> {
    fn current_fn(&self) -> Option<&FnInfo> {
        self.fn_stack
            .last()
            .copied()
            .flatten()
            .map(|i| &self.facts.fns[i])
    }

    fn decide(
        &mut self,
        kind: UnrollKind,
        span: proc_macro2::Span,
        relevant: Vec<String>,
        construction: Option<(syn::Expr, String)>,
        remedy: &str,
    ) {
        if self.skip_depth > 0 {
            return;
        }
        let location = Location::from_span(self.file_name, span);
        let Some(info) = self.current_fn().cloned() else {
            self.errors.push(AutoError::new(
                "UnrollNoBound",
                "data-dependent loop outside a collected function (nested fn / \
                 const context): bound it with a const range or move it into a \
                 method with a bound source"
                    .to_string(),
                location,
            ));
            return;
        };
        let idx = {
            let counter = self.loop_counter.entry(info.qualified.clone()).or_insert(0);
            let idx = *counter;
            *counter += 1;
            idx
        };
        let site_name = format!("{}#loop{idx}", info.qualified);
        let site_names = vec![site_name.clone(), info.qualified.clone(), info.bare.clone()];
        let mut candidates = match fn_candidates(
            &info,
            self.facts,
            self.config,
            self.bound_facts,
            &site_names,
            &relevant,
            true,
            &location,
        ) {
            Ok(c) => c,
            Err(e) => {
                self.errors.push(e);
                return;
            }
        };
        if let Some((len, provenance)) = construction {
            candidates.push(Candidate {
                rank: RANK_CONSTRUCTION,
                bound: len,
                source: BoundSource::Construction,
                provenance,
                construction: true,
            });
        }
        let resolved = match pick_bound(
            candidates,
            self.config,
            self.facts,
            &site_name,
            &location,
            remedy,
        ) {
            Ok(r) => r,
            Err(e) => {
                self.errors.push(e);
                return;
            }
        };
        let ann = unroll_annotation(&info.attrs);
        let formal = name_matches(&site_names, &self.config.formal_sites)
            || ann.as_ref().is_some_and(|a| a.formal);
        let saturate = name_matches(&site_names, &self.config.saturate_sites)
            || ann.as_ref().is_some_and(|a| a.saturate);
        if formal && saturate && !resolved.construction {
            self.errors.push(AutoError::new(
                "UnrollConfigConflict",
                format!(
                    "loop site `{site_name}` is named both formal and saturate; \
                     pick one discharge rung"
                ),
                location,
            ));
            return;
        }
        let rung = if resolved.construction {
            Rung::Construction
        } else if saturate {
            Rung::Saturate
        } else if formal {
            Rung::Formal
        } else {
            Rung::RuntimeAssert
        };
        let fault = if rung == Rung::RuntimeAssert {
            fault_message(&site_name, "iteration count", &resolved)
        } else {
            String::new()
        };
        let obligation = match rung {
            Rung::Construction => format!(
                "iterations <= {} proven by construction ({}); no bound check                  (symbolic bound still carries the code-size cap assert)",
                resolved.text, resolved.provenance
            ),
            Rung::Formal => format!(
                "formal obligation: iterations of {site_name} <= {} ({}); \
                 discharge externally, bounded for truncates if violated",
                resolved.text, resolved.provenance
            ),
            Rung::Saturate => format!(
                "saturate opt-in: iterations of {site_name} truncate at {} \
                 instead of faulting ({})",
                resolved.text, resolved.provenance
            ),
            _ => format!(
                "iterations of {site_name} <= {} ({}); bound-exceed faults by name",
                resolved.text, resolved.provenance
            ),
        };
        self.fresh += 1;
        let blowup = match resolved.value {
            Some(v) => format!("bounded for in source (body x1), SV unrolls <= {v} body copies"),
            None => format!(
                "bounded for in source (body x1), SV unrolls <= {} body copies \
                 (symbolic; cap assert at max_unroll = {})",
                resolved.text, self.config.max_unroll
            ),
        };
        let site = UnrollSite {
            name: site_name,
            kind,
            location: location.clone(),
            bound_expr: resolved.text.clone(),
            bound_value: resolved.value,
            bound_source: resolved.source,
            provenance: resolved.provenance.clone(),
            rung,
            blowup,
            obligation,
            fault: fault.clone(),
        };
        self.decisions.insert(
            (location.line, location.col),
            LoopDecision {
                site,
                bound_expr: resolved.expr,
                bound_value: resolved.value,
                rung,
                fault,
                fresh: self.fresh,
            },
        );
    }
}

impl<'ast> Visit<'ast> for LoopAnalyzer<'_> {
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        if is_cfg_test(&node.attrs) {
            self.skip_depth += 1;
            visit::visit_item_mod(self, node);
            self.skip_depth -= 1;
        } else {
            self.module_stack.push(node.ident.to_string());
            visit::visit_item_mod(self, node);
            self.module_stack.pop();
        }
    }

    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        let owner = type_head(&node.self_ty).unwrap_or_default();
        let blackbox = self.facts.blackbox.contains(&owner);
        self.impl_stack.push(owner);
        if blackbox {
            self.skip_depth += 1;
            visit::visit_item_impl(self, node);
            self.skip_depth -= 1;
        } else {
            visit::visit_item_impl(self, node);
        }
        self.impl_stack.pop();
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        if is_cfg_test(&node.attrs) {
            self.skip_depth += 1;
            visit::visit_item_fn(self, node);
            self.skip_depth -= 1;
            return;
        }
        let bare = node.sig.ident.to_string();
        let qualified = if self.module_stack.is_empty() {
            bare.clone()
        } else {
            format!("{}::{bare}", self.module_stack.join("::"))
        };
        let idx = self
            .facts
            .fns
            .iter()
            .position(|f| f.qualified == qualified && f.owner.is_none());
        self.fn_stack.push(idx);
        visit::visit_item_fn(self, node);
        self.fn_stack.pop();
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        if is_cfg_test(&node.attrs) {
            self.skip_depth += 1;
            visit::visit_impl_item_fn(self, node);
            self.skip_depth -= 1;
            return;
        }
        let bare = node.sig.ident.to_string();
        let qualified = format!(
            "{}::{bare}",
            self.impl_stack.last().cloned().unwrap_or_default()
        );
        let idx = self.facts.fns.iter().position(|f| f.qualified == qualified);
        self.fn_stack.push(idx);
        visit::visit_impl_item_fn(self, node);
        self.fn_stack.pop();
    }

    fn visit_expr_loop(&mut self, node: &'ast syn::ExprLoop) {
        self.decide(
            UnrollKind::BareLoop,
            node.loop_token.span,
            Vec::new(),
            None,
            "unbounded `loop` needs an iteration bound",
        );
        visit::visit_expr_loop(self, node);
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        if !while_already_synth(&node.cond) {
            let info = self.current_fn().cloned();
            let mut construction = None;
            let mut relevant = cond_names(&node.cond);
            // `while i < arr.len()`: construction bound.
            if let (Some(info), syn::Expr::Binary(b)) = (&info, &*node.cond) {
                for side in [&*b.left, &*b.right] {
                    if let Some(found) = array_len_bound(side, info, self.facts) {
                        construction = Some(found);
                    }
                }
            }
            if let syn::Expr::Let(let_expr) = &*node.cond {
                relevant = cond_names(&let_expr.expr);
                let place = matches!(
                    &*let_expr.expr,
                    syn::Expr::Path(_) | syn::Expr::Field(_) | syn::Expr::Index(_)
                );
                if !place && self.skip_depth == 0 {
                    self.errors.push(AutoError::new(
                        "UnrollWhileLetSideEffect",
                        "`while let` over a non-place scrutinee: the exceed check \
                         re-tests the pattern, so the scrutinee must be a place \
                         (path/field/index); bind the producer to a place first"
                            .to_string(),
                        Location::from_span(self.file_name, node.while_token.span),
                    ));
                }
            }
            self.decide(
                UnrollKind::WhileLoop,
                node.while_token.span,
                relevant,
                construction,
                "data-dependent `while` needs an iteration bound",
            );
        }
        visit::visit_expr_while(self, node);
    }

    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        if let syn::Expr::Range(range) = &*node.expr {
            let start_ok = range
                .start
                .as_deref()
                .map(range_bound_is_const)
                .unwrap_or(true);
            let end_ok = range
                .end
                .as_deref()
                .map(range_bound_is_const)
                .unwrap_or(false);
            if !start_ok || !end_ok {
                let info = self.current_fn().cloned();
                let mut relevant = Vec::new();
                let mut construction = None;
                if let Some(end) = &range.end {
                    relevant = cond_names(end);
                    if let Some(info) = &info {
                        construction = array_len_bound(end, info, self.facts);
                    }
                }
                self.decide(
                    UnrollKind::ForLoop,
                    node.for_token.span,
                    relevant,
                    construction,
                    "runtime-range `for` needs an iteration bound",
                );
            }
        }
        visit::visit_expr_for_loop(self, node);
    }
}

/// Rewrite own-level `break` in a loop body to set the
/// done flag (and result) before breaking the bounded
/// `for`. Nested loops / closures / nested fns keep their
/// own breaks.
struct BreakRewrite {
    done: syn::Ident,
    result: Option<syn::Ident>,
    label: Option<String>,
    depth: usize,
}

impl VisitMut for BreakRewrite {
    fn visit_expr_mut(&mut self, node: &mut syn::Expr) {
        match node {
            syn::Expr::Loop(_) | syn::Expr::While(_) | syn::Expr::ForLoop(_) => {
                self.depth += 1;
                visit_mut::visit_expr_mut(self, node);
                self.depth -= 1;
            }
            syn::Expr::Closure(_) => {
                // Break cannot target the outer loop from a
                // closure; do not rewrite inside.
            }
            syn::Expr::Break(brk) if self.depth == 0 => {
                let own_label = match (&brk.label, &self.label) {
                    (None, _) => true,
                    (Some(l), Some(own)) => l.ident.to_string() == *own,
                    (Some(_), None) => false,
                };
                if own_label {
                    let done = &self.done;
                    let label = &brk.label;
                    *node = match (&brk.expr, &self.result) {
                        (Some(value), Some(result)) => {
                            let value = (**value).clone();
                            syn::parse_quote!({
                                #result = Some(#value);
                                #done = true;
                                break #label;
                            })
                        }
                        _ => syn::parse_quote!({
                            #done = true;
                            break #label;
                        }),
                    };
                }
            }
            _ => visit_mut::visit_expr_mut(self, node),
        }
    }
    fn visit_item_fn_mut(&mut self, _node: &mut syn::ItemFn) {
        // Nested fn: its breaks are its own.
    }
}

fn body_has_break_value(body: &syn::Block, label: &Option<String>) -> bool {
    struct Scan {
        label: Option<String>,
        depth: usize,
        found: bool,
    }
    impl<'ast> Visit<'ast> for Scan {
        fn visit_expr(&mut self, node: &'ast syn::Expr) {
            match node {
                syn::Expr::Loop(_) | syn::Expr::While(_) | syn::Expr::ForLoop(_) => {
                    self.depth += 1;
                    visit::visit_expr(self, node);
                    self.depth -= 1;
                }
                syn::Expr::Closure(_) => {}
                syn::Expr::Break(brk) if self.depth == 0 => {
                    let own = match (&brk.label, &self.label) {
                        (None, _) => true,
                        (Some(l), Some(own)) => l.ident.to_string() == *own,
                        (Some(_), None) => false,
                    };
                    if own && brk.expr.is_some() {
                        self.found = true;
                    }
                }
                _ => visit::visit_expr(self, node),
            }
        }
        fn visit_item_fn(&mut self, _node: &'ast syn::ItemFn) {}
    }
    let mut scan = Scan {
        label: label.clone(),
        depth: 0,
        found: false,
    };
    scan.visit_block(body);
    scan.found
}

struct LoopTransformer<'a> {
    file_name: &'a str,
    decisions: &'a HashMap<(usize, usize), LoopDecision>,
    config: &'a UnrollConfig,
    blackbox: &'a HashSet<String>,
    skip_depth: usize,
    errors: Vec<AutoError>,
}

impl LoopTransformer<'_> {
    fn decision(&self, span: proc_macro2::Span) -> Option<LoopDecision> {
        let loc = Location::from_span(self.file_name, span);
        self.decisions.get(&(loc.line, loc.col)).cloned()
    }

    fn cap_assert(&self, decision: &LoopDecision) -> proc_macro2::TokenStream {
        if decision.bound_value.is_some() {
            return quote!();
        }
        let bound = &decision.bound_expr;
        let cap = self.config.max_unroll;
        let msg = format!(
            "autosynth unroll code-size cap fault: {} bound {} exceeds \
             max_unroll = {cap}",
            decision.site.name, decision.site.bound_expr
        );
        quote!(assert!((#bound) <= #cap, #msg);)
    }

    fn exceed_assert(
        &self,
        decision: &LoopDecision,
        cond: proc_macro2::TokenStream,
    ) -> proc_macro2::TokenStream {
        if decision.rung != Rung::RuntimeAssert {
            return quote!();
        }
        let fault = &decision.fault;
        quote!(assert!(#cond, #fault);)
    }
}

impl VisitMut for LoopTransformer<'_> {
    fn visit_item_mod_mut(&mut self, node: &mut syn::ItemMod) {
        if is_cfg_test(&node.attrs) {
            self.skip_depth += 1;
            visit_mut::visit_item_mod_mut(self, node);
            self.skip_depth -= 1;
        } else {
            visit_mut::visit_item_mod_mut(self, node);
        }
    }

    fn visit_item_impl_mut(&mut self, node: &mut syn::ItemImpl) {
        let blackbox = type_head(&node.self_ty).is_some_and(|n| self.blackbox.contains(&n));
        if blackbox {
            self.skip_depth += 1;
            visit_mut::visit_item_impl_mut(self, node);
            self.skip_depth -= 1;
        } else {
            visit_mut::visit_item_impl_mut(self, node);
        }
    }

    fn visit_item_fn_mut(&mut self, node: &mut syn::ItemFn) {
        if is_cfg_test(&node.attrs) {
            self.skip_depth += 1;
            visit_mut::visit_item_fn_mut(self, node);
            self.skip_depth -= 1;
        } else {
            visit_mut::visit_item_fn_mut(self, node);
        }
    }

    fn visit_expr_mut(&mut self, node: &mut syn::Expr) {
        if self.skip_depth > 0 {
            visit_mut::visit_expr_mut(self, node);
            return;
        }
        match node {
            syn::Expr::While(w) => {
                let Some(decision) = self.decision(w.while_token.span) else {
                    visit_mut::visit_expr_mut(self, node);
                    return;
                };
                // Inner loops first.
                self.visit_expr_mut(&mut w.cond);
                for stmt in &mut w.body.stmts {
                    self.visit_stmt_mut(stmt);
                }
                let fresh = decision.fresh;
                let done = format_ident!("__autosynth_unroll_done{fresh}");
                let iter = format_ident!("__autosynth_unroll_i{fresh}");
                let label_name = w.label.as_ref().map(|l| l.name.ident.to_string());
                let mut body = w.body.clone();
                BreakRewrite {
                    done: done.clone(),
                    result: None,
                    label: label_name,
                    depth: 0,
                }
                .visit_block_mut(&mut body);
                let bound = &decision.bound_expr;
                let cap = self.cap_assert(&decision);
                let label = &w.label;
                *node = if let syn::Expr::Let(let_expr) = &*w.cond {
                    let pat = &let_expr.pat;
                    let scrut = &let_expr.expr;
                    let exceed =
                        self.exceed_assert(&decision, quote!(#done || !matches!(#scrut, #pat)));
                    syn::parse_quote!({
                        #cap
                        let mut #done = false;
                        #label for #iter in 0..(#bound) {
                            if !#done {
                                if let #pat = #scrut {
                                    #body
                                } else {
                                    #done = true;
                                }
                            }
                        }
                        #exceed
                    })
                } else {
                    let cond = &w.cond;
                    let exceed = self.exceed_assert(&decision, quote!(#done || !(#cond)));
                    syn::parse_quote!({
                        #cap
                        let mut #done = false;
                        #label for #iter in 0..(#bound) {
                            if !#done {
                                if #cond {
                                    #body
                                } else {
                                    #done = true;
                                }
                            }
                        }
                        #exceed
                    })
                };
            }
            syn::Expr::Loop(l) => {
                let Some(decision) = self.decision(l.loop_token.span) else {
                    visit_mut::visit_expr_mut(self, node);
                    return;
                };
                for stmt in &mut l.body.stmts {
                    self.visit_stmt_mut(stmt);
                }
                let fresh = decision.fresh;
                let done = format_ident!("__autosynth_unroll_done{fresh}");
                let iter = format_ident!("__autosynth_unroll_i{fresh}");
                let result = format_ident!("__autosynth_unroll_result{fresh}");
                let label_name = l.label.as_ref().map(|lb| lb.name.ident.to_string());
                let has_value = body_has_break_value(&l.body, &label_name);
                if has_value && decision.rung == Rung::Saturate {
                    self.errors.push(AutoError::new(
                        "UnrollSaturateLoopValue",
                        format!(
                            "saturate opt-in on `{}`: a `loop` with `break value` \
                             has no value to truncate to; use the fault default \
                             or a formal discharge",
                            decision.site.name
                        ),
                        decision.site.location.clone(),
                    ));
                    return;
                }
                let mut body = l.body.clone();
                BreakRewrite {
                    done: done.clone(),
                    result: has_value.then(|| result.clone()),
                    label: label_name,
                    depth: 0,
                }
                .visit_block_mut(&mut body);
                let bound = &decision.bound_expr;
                let cap = self.cap_assert(&decision);
                let label = &l.label;
                let exceed = self.exceed_assert(&decision, quote!(#done));
                *node = if has_value {
                    let fault = if decision.fault.is_empty() {
                        format!(
                            "autosynth unroll bound-exceed fault: {} iteration \
                             count exceeds bound {} (formal obligation violated)",
                            decision.site.name, decision.site.bound_expr
                        )
                    } else {
                        decision.fault.clone()
                    };
                    syn::parse_quote!({
                        #cap
                        let mut #done = false;
                        let mut #result = None;
                        #label for #iter in 0..(#bound) {
                            if !#done {
                                #body
                            }
                        }
                        #exceed
                        match #result {
                            Some(__autosynth_unroll_v) => __autosynth_unroll_v,
                            None => panic!(#fault),
                        }
                    })
                } else {
                    syn::parse_quote!({
                        #cap
                        let mut #done = false;
                        #label for #iter in 0..(#bound) {
                            if !#done {
                                #body
                            }
                        }
                        #exceed
                    })
                };
            }
            syn::Expr::ForLoop(f) => {
                let Some(decision) = self.decision(f.for_token.span) else {
                    visit_mut::visit_expr_mut(self, node);
                    return;
                };
                self.visit_expr_mut(&mut f.expr);
                for stmt in &mut f.body.stmts {
                    self.visit_stmt_mut(stmt);
                }
                let syn::Expr::Range(range) = &*f.expr else {
                    visit_mut::visit_expr_mut(self, node);
                    return;
                };
                let fresh = decision.fresh;
                let done = format_ident!("__autosynth_unroll_done{fresh}");
                let iter = format_ident!("__autosynth_unroll_i{fresh}");
                let start_v = format_ident!("__autosynth_unroll_start{fresh}");
                let end_v = format_ident!("__autosynth_unroll_end{fresh}");
                let cur = format_ident!("__autosynth_unroll_cur{fresh}");
                let label_name = f.label.as_ref().map(|l| l.name.ident.to_string());
                let mut body = f.body.clone();
                BreakRewrite {
                    done: done.clone(),
                    result: None,
                    label: label_name,
                    depth: 0,
                }
                .visit_block_mut(&mut body);
                let bound = &decision.bound_expr;
                let cap = self.cap_assert(&decision);
                let label = &f.label;
                let pat = &f.pat;
                let start = range.start.clone().unwrap_or_else(|| syn::parse_quote!(0));
                match &range.end {
                    Some(end) => {
                        let inclusive = matches!(range.limits, syn::RangeLimits::Closed(_));
                        // Pre-check on the original values,
                        // before any body execution. Signed
                        // spans wider than the element type
                        // overflow here (overflow pin fault,
                        // ledgered obligation).
                        let precheck = if decision.rung == Rung::RuntimeAssert {
                            let fault = &decision.fault;
                            if inclusive {
                                quote!(assert!(
                                    #end_v < #start_v
                                        || #end_v - #start_v < ((#bound) as _),
                                    #fault
                                );)
                            } else {
                                quote!(assert!(
                                    #end_v <= #start_v
                                        || #end_v - #start_v <= ((#bound) as _),
                                    #fault
                                );)
                            }
                        } else {
                            quote!()
                        };
                        let guard = if inclusive {
                            quote!(#cur <= #end_v)
                        } else {
                            quote!(#cur < #end_v)
                        };
                        *node = syn::parse_quote!({
                            #cap
                            let #start_v = #start;
                            let #end_v = #end;
                            #precheck
                            let mut #done = false;
                            #label for #iter in 0..((#bound) as _) {
                                if !#done {
                                    let #cur = #start_v + #iter;
                                    if #guard {
                                        let #pat = #cur;
                                        #body
                                    } else {
                                        #done = true;
                                    }
                                }
                            }
                        });
                    }
                    None => {
                        // `for pat in start..`: no end
                        // condition; exceed is not breaking
                        // within the bound.
                        let exceed = self.exceed_assert(&decision, quote!(#done));
                        *node = syn::parse_quote!({
                            #cap
                            let #start_v = #start;
                            let mut #done = false;
                            #label for #iter in 0..((#bound) as _) {
                                if !#done {
                                    let #pat = #start_v + #iter;
                                    #body
                                }
                            }
                            #exceed
                        });
                    }
                }
            }
            _ => visit_mut::visit_expr_mut(self, node),
        }
    }
}

// ---------- recursion ----------

/// Call edges by qualified name, mirroring the pre-scan:
/// free path call, `Self::f` / `Owner::f`, `self.f()`.
fn call_edges(info: &FnInfo, defined: &HashSet<String>) -> Vec<String> {
    struct Collect<'a> {
        owner: Option<String>,
        defined: &'a HashSet<String>,
        edges: Vec<String>,
    }
    impl<'ast> Visit<'ast> for Collect<'_> {
        fn visit_expr_call(&mut self, node: &'ast syn::ExprCall) {
            if let syn::Expr::Path(p) = &*node.func {
                let segs: Vec<String> = p
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect();
                if let Some(last) = segs.last() {
                    let callee = if segs.len() >= 2 {
                        let owner = if segs[segs.len() - 2] == "Self" {
                            self.owner.clone().unwrap_or_default()
                        } else {
                            segs[segs.len() - 2].clone()
                        };
                        format!("{owner}::{last}")
                    } else {
                        last.clone()
                    };
                    if self.defined.contains(&callee) && !self.edges.contains(&callee) {
                        self.edges.push(callee);
                    }
                }
            }
            visit::visit_expr_call(self, node);
        }
        fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
            if let syn::Expr::Path(p) = &*node.receiver {
                if p.path.is_ident("self") {
                    if let Some(owner) = &self.owner {
                        let callee = format!("{owner}::{}", node.method);
                        if self.defined.contains(&callee) && !self.edges.contains(&callee) {
                            self.edges.push(callee);
                        }
                    }
                }
            }
            visit::visit_expr_method_call(self, node);
        }
    }
    let mut collect = Collect {
        owner: info.owner.clone(),
        defined,
        edges: Vec::new(),
    };
    collect.visit_block(&info.body);
    collect.edges
}

/// SCCs that contain a cycle (direct or mutual recursion).
fn recursive_sccs(facts: &Facts) -> Vec<Vec<usize>> {
    let defined: HashSet<String> = facts.fns.iter().map(|f| f.qualified.clone()).collect();
    let index: HashMap<String, usize> = facts
        .fns
        .iter()
        .enumerate()
        .map(|(i, f)| (f.qualified.clone(), i))
        .collect();
    let edges: Vec<Vec<usize>> = facts
        .fns
        .iter()
        .map(|info| {
            call_edges(info, &defined)
                .iter()
                .filter_map(|c| index.get(c).copied())
                .collect()
        })
        .collect();
    fn reaches(edges: &[Vec<usize>], from: usize, to: usize) -> bool {
        let mut seen = HashSet::new();
        let mut stack = vec![from];
        while let Some(n) = stack.pop() {
            if n == to {
                return true;
            }
            if seen.insert(n) {
                stack.extend(edges[n].iter().copied());
            }
        }
        false
    }
    let mut assigned = vec![false; facts.fns.len()];
    let mut sccs = Vec::new();
    for i in 0..facts.fns.len() {
        if assigned[i] {
            continue;
        }
        // In a cycle iff some successor reaches back.
        let in_cycle = edges[i].iter().any(|&j| reaches(&edges, j, i));
        if !in_cycle {
            assigned[i] = true;
            continue;
        }
        let mut scc = vec![i];
        assigned[i] = true;
        for j in (i + 1)..facts.fns.len() {
            if !assigned[j] && reaches(&edges, i, j) && reaches(&edges, j, i) {
                assigned[j] = true;
                scc.push(j);
            }
        }
        sccs.push(scc);
    }
    sccs
}

fn clone_name(bare: &str, level: u64) -> String {
    format!("{bare}__autosynth_unroll{level}")
}

/// Restriction scan for one SCC member. Returns a named
/// error when cloning would break a ruling / invariant.
fn check_recursion_member(info: &FnInfo, scc_bare: &HashSet<String>) -> Result<(), AutoError> {
    let loc = info.location.clone();
    if info.latency {
        return Err(AutoError::new(
            "UnrollLatencyRecursion",
            format!(
                "recursion through #[latency] method `{}`: latency is the only \
                 latency-changing surface and a clone chain would multiply \
                 latency units; make the recursive helper combinational and \
                 annotate the entry",
                info.qualified
            ),
            loc,
        ));
    }
    if info.trait_impl {
        return Err(AutoError::new(
            "UnrollTraitRecursion",
            format!(
                "recursion in trait impl method `{}`: clones are not trait \
                 methods; move the recursion to an inherent helper",
                info.qualified
            ),
            loc,
        ));
    }
    if info.sig.asyncness.is_some() || info.sig.unsafety.is_some() || info.sig.constness.is_some() {
        return Err(AutoError::new(
            "UnrollRecursionFnKind",
            format!(
                "recursive function `{}` is async/unsafe/const: clone-chain \
                 unroll is combinational CL only",
                info.qualified
            ),
            loc,
        ));
    }
    struct Scan<'a> {
        scc_bare: &'a HashSet<String>,
        qualified: String,
        error: Option<AutoError>,
        loc: Location,
    }
    impl Scan<'_> {
        fn fail(&mut self, name: &str, message: String) {
            if self.error.is_none() {
                self.error = Some(AutoError::new(name, message, self.loc.clone()));
            }
        }
    }
    impl<'ast> Visit<'ast> for Scan<'_> {
        fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
            let method = node.method.to_string();
            if ["call", "try_call", "consume"].contains(&method.as_str()) {
                self.fail(
                    "UnrollCallerRecursion",
                    format!(
                        "recursion in `{}` through caller effect `{method}`: \
                         cloning would multiply the unique call site; hoist the \
                         caller effect out of the recursive helper",
                        self.qualified
                    ),
                );
            }
            visit::visit_expr_method_call(self, node);
        }
        fn visit_expr_assign(&mut self, node: &'ast syn::ExprAssign) {
            if let syn::Expr::Field(f) = &*node.left {
                if matches!(&*f.base, syn::Expr::Path(p) if p.path.is_ident("self")) {
                    self.fail(
                        "UnrollStatefulRecursion",
                        format!(
                            "recursion in `{}` writes state (`self.` field \
                             assignment): clone levels would be multiple state \
                             writers; thread the value through parameters/return \
                             or use a bounded loop in the action",
                            self.qualified
                        ),
                    );
                }
            }
            visit::visit_expr_assign(self, node);
        }
        fn visit_expr_binary(&mut self, node: &'ast syn::ExprBinary) {
            let compound = matches!(
                node.op,
                syn::BinOp::AddAssign(_)
                    | syn::BinOp::SubAssign(_)
                    | syn::BinOp::MulAssign(_)
                    | syn::BinOp::DivAssign(_)
                    | syn::BinOp::RemAssign(_)
                    | syn::BinOp::BitAndAssign(_)
                    | syn::BinOp::BitOrAssign(_)
                    | syn::BinOp::BitXorAssign(_)
                    | syn::BinOp::ShlAssign(_)
                    | syn::BinOp::ShrAssign(_)
            );
            if compound {
                if let syn::Expr::Field(f) = &*node.left {
                    if matches!(&*f.base, syn::Expr::Path(p) if p.path.is_ident("self")) {
                        self.fail(
                            "UnrollStatefulRecursion",
                            format!(
                                "recursion in `{}` writes state (`self.` compound \
                                 assignment): clone levels would be multiple state \
                                 writers; thread the value through \
                                 parameters/return or use a bounded loop",
                                self.qualified
                            ),
                        );
                    }
                }
            }
            visit::visit_expr_binary(self, node);
        }
        fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
            // A path reference to an SCC member that is not
            // a call callee (call callees are visited here
            // too, so this is checked by the caller of the
            // scan via macro/value detection below).
            let _ = node;
        }
        fn visit_macro(&mut self, node: &'ast syn::Macro) {
            let mut toks = Vec::new();
            fn flatten(ts: proc_macro2::TokenStream, out: &mut Vec<String>) {
                for tt in ts {
                    match tt {
                        proc_macro2::TokenTree::Group(g) => flatten(g.stream(), out),
                        proc_macro2::TokenTree::Ident(id) => out.push(id.to_string()),
                        _ => {}
                    }
                }
            }
            flatten(node.tokens.clone(), &mut toks);
            if toks.iter().any(|t| self.scc_bare.contains(t)) {
                self.fail(
                    "UnrollRecursionInMacro",
                    format!(
                        "recursion in `{}` inside macro tokens: clone retargeting \
                         cannot rewrite macro contents; spell the recursive call \
                         outside the macro",
                        self.qualified
                    ),
                );
            }
        }
        fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
            self.fail(
                "UnrollNestedFnRecursion",
                format!(
                    "nested fn `{}` inside recursive `{}`: nested-function \
                     recursion is not clone-chained; lift it to a helper",
                    node.sig.ident, self.qualified
                ),
            );
        }
    }
    let mut scan = Scan {
        scc_bare,
        qualified: info.qualified.clone(),
        error: None,
        loc: loc.clone(),
    };
    scan.visit_block(&info.body);
    if let Some(e) = scan.error {
        return Err(e);
    }
    // Fn-value reference: an SCC name used as a value
    // (not as a call callee) would reset the depth.
    struct ValueScan<'a> {
        scc_bare: &'a HashSet<String>,
        found: bool,
    }
    impl<'ast> Visit<'ast> for ValueScan<'_> {
        fn visit_expr_call(&mut self, node: &'ast syn::ExprCall) {
            // Callee path is fine; arguments are values.
            for arg in &node.args {
                self.visit_expr(arg);
            }
            if !matches!(&*node.func, syn::Expr::Path(_)) {
                self.visit_expr(&node.func);
            }
        }
        fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
            if let Some(seg) = node.path.segments.last() {
                if self.scc_bare.contains(&seg.ident.to_string()) && node.path.segments.len() <= 2 {
                    self.found = true;
                }
            }
        }
        fn visit_expr_field(&mut self, node: &'ast syn::ExprField) {
            if let syn::Member::Named(id) = &node.member {
                if self.scc_bare.contains(&id.to_string())
                    && matches!(&*node.base, syn::Expr::Path(p) if p.path.is_ident("self"))
                {
                    self.found = true;
                }
            }
            visit::visit_expr_field(self, node);
        }
    }
    let mut value_scan = ValueScan {
        scc_bare,
        found: false,
    };
    value_scan.visit_block(&info.body);
    if value_scan.found {
        return Err(AutoError::new(
            "UnrollRecursionFnValue",
            format!(
                "recursive function `{}` referenced as a value: a fn-value call \
                 would reset the unroll depth; call it directly",
                info.qualified
            ),
            loc,
        ));
    }
    Ok(())
}

/// Retarget SCC calls in a cloned body to `level + 1`.
struct Retarget<'a> {
    /// qualified -> bare clone base name
    scc: &'a HashMap<String, String>,
    owner: Option<String>,
    level: u64,
}

impl VisitMut for Retarget<'_> {
    fn visit_expr_call_mut(&mut self, node: &mut syn::ExprCall) {
        if let syn::Expr::Path(p) = &mut *node.func {
            let segs: Vec<String> = p
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect();
            if let Some(last) = segs.last() {
                let qualified = if segs.len() >= 2 {
                    let owner = if segs[segs.len() - 2] == "Self" {
                        self.owner.clone().unwrap_or_default()
                    } else {
                        segs[segs.len() - 2].clone()
                    };
                    format!("{owner}::{last}")
                } else {
                    // Free call: bare name, or module-qualified
                    // name whose tail matches an SCC member.
                    self.scc
                        .keys()
                        .find(|q| {
                            q.as_str() == last || q.rsplit("::").next() == Some(last.as_str())
                        })
                        .cloned()
                        .unwrap_or_else(|| last.clone())
                };
                if let Some(bare) = self.scc.get(&qualified) {
                    let name = clone_name(bare, self.level + 1);
                    if let Some(seg) = p.path.segments.last_mut() {
                        seg.ident = format_ident!("{name}");
                    }
                }
            }
        }
        visit_mut::visit_expr_call_mut(self, node);
    }

    fn visit_expr_method_call_mut(&mut self, node: &mut syn::ExprMethodCall) {
        if let syn::Expr::Path(p) = &*node.receiver {
            if p.path.is_ident("self") {
                if let Some(owner) = &self.owner {
                    let qualified = format!("{owner}::{}", node.method);
                    if let Some(bare) = self.scc.get(&qualified) {
                        node.method = format_ident!("{}", clone_name(bare, self.level + 1));
                    }
                }
            }
        }
        visit_mut::visit_expr_method_call_mut(self, node);
    }
}

fn is_unit_return(sig: &syn::Signature) -> bool {
    match &sig.output {
        syn::ReturnType::Default => true,
        syn::ReturnType::Type(_, ty) => {
            matches!(&**ty, syn::Type::Tuple(t) if t.elems.is_empty())
        }
    }
}

struct SccPlan {
    members: Vec<usize>,
    bound: u64,
    site: UnrollSite,
    saturate: bool,
    /// Clones keep the original visibility only when the
    /// SCC spans modules (a private clone would be
    /// unreachable from the other module); otherwise
    /// clones are private helpers.
    keep_visibility: bool,
}

fn plan_scc(
    facts: &Facts,
    members: &[usize],
    config: &UnrollConfig,
    bound_facts: &[BoundFact],
) -> Result<SccPlan, AutoError> {
    let infos: Vec<&FnInfo> = members.iter().map(|&i| &facts.fns[i]).collect();
    let site_name = infos
        .iter()
        .map(|f| f.qualified.clone())
        .collect::<Vec<_>>()
        .join(" + ");
    let location = infos[0].location.clone();
    let scc_bare: HashSet<String> = infos.iter().map(|f| f.bare.clone()).collect();
    for info in &infos {
        check_recursion_member(info, &scc_bare)?;
    }
    // Name collisions with generated clone names.
    let defined_bare: HashSet<String> = facts.fns.iter().map(|f| f.bare.clone()).collect();
    for info in &infos {
        for level in 1..=2u64 {
            let name = clone_name(&info.bare, level);
            if defined_bare.contains(&name) {
                return Err(AutoError::new(
                    "UnrollNameCollision",
                    format!(
                        "generated clone name `{name}` already exists; rename the \
                         existing function"
                    ),
                    location.clone(),
                ));
            }
        }
    }
    let mut relevant: Vec<String> = Vec::new();
    for info in &infos {
        for param in &info.params {
            if !relevant.contains(param) {
                relevant.push(param.clone());
            }
        }
    }
    let mut site_names: Vec<String> = vec![site_name.clone()];
    for info in &infos {
        site_names.push(info.qualified.clone());
        site_names.push(info.bare.clone());
    }
    let mut candidates = Vec::new();
    for info in &infos {
        candidates.extend(fn_candidates(
            info,
            facts,
            config,
            bound_facts,
            &site_names,
            &relevant,
            true,
            &location,
        )?);
    }
    let resolved = pick_bound(
        candidates,
        config,
        facts,
        &site_name,
        &location,
        "recursion needs a depth bound on a parameter or the function",
    )?;
    let Some(bound) = resolved.value else {
        return Err(AutoError::new(
            "UnrollSymbolicRecursionBound",
            format!(
                "recursion bound `{}` for `{site_name}` ({}) is symbolic: clone \
                 counts need a literal; supply its value via \
                 UnrollConfig::param_values",
                resolved.text, resolved.provenance
            ),
            location.clone(),
        ));
    };
    let formal = name_matches(&site_names, &config.formal_sites)
        || infos
            .iter()
            .any(|f| unroll_annotation(&f.attrs).is_some_and(|a| a.formal));
    let saturate = name_matches(&site_names, &config.saturate_sites)
        || infos
            .iter()
            .any(|f| unroll_annotation(&f.attrs).is_some_and(|a| a.saturate));
    if formal && saturate {
        return Err(AutoError::new(
            "UnrollConfigConflict",
            format!(
                "recursion site `{site_name}` is named both formal and saturate; \
                 pick one discharge rung"
            ),
            location.clone(),
        ));
    }
    if saturate && infos.iter().any(|f| !is_unit_return(&f.sig)) {
        return Err(AutoError::new(
            "UnrollSaturateRecursionValue",
            format!(
                "saturate opt-in on value-returning recursion `{site_name}`: \
                 truncating the depth has no value to return; use the fault \
                 default, a formal discharge, or thread an explicit default"
            ),
            location.clone(),
        ));
    }
    let rung = if saturate {
        Rung::Saturate
    } else if formal {
        Rung::Formal
    } else {
        Rung::RuntimeAssert
    };
    let fault = if rung == Rung::Saturate {
        String::new()
    } else {
        fault_message(&site_name, "recursion depth", &resolved)
    };
    let obligation = match rung {
        Rung::Formal => format!(
            "formal obligation: recursion depth of {site_name} <= {bound} \
             re-entries ({}); fault stub kept as unreachable guard",
            resolved.provenance
        ),
        Rung::Saturate => format!(
            "saturate opt-in: recursion of {site_name} truncates at {bound} \
             re-entries instead of faulting ({})",
            resolved.provenance
        ),
        _ => format!(
            "recursion depth of {site_name} <= {bound} re-entries ({}); \
             bound-exceed faults by name at the exceed call",
            resolved.provenance
        ),
    };
    let kind = if infos.len() > 1 {
        UnrollKind::MutualRecursion
    } else {
        UnrollKind::Recursion
    };
    let site = UnrollSite {
        name: site_name,
        kind,
        location,
        bound_expr: resolved.text.clone(),
        bound_value: Some(bound),
        bound_source: resolved.source,
        provenance: resolved.provenance.clone(),
        rung,
        blowup: format!(
            "{} body clones + fault stub per member (x{} fns, {} members)",
            bound + 1,
            bound + 2,
            infos.len()
        ),
        obligation,
        fault,
    };
    let keep_visibility = infos.iter().any(|f| f.module != infos[0].module);
    Ok(SccPlan {
        members: members.to_vec(),
        bound,
        site,
        saturate,
        keep_visibility,
    })
}

/// Strip interface/contract/annotation attributes from a
/// clone; entry (level 0) keeps everything except the
/// transformer annotation.
fn clone_attrs(attrs: &[syn::Attribute], entry: bool) -> Vec<syn::Attribute> {
    attrs
        .iter()
        .filter(|attr| {
            let name = attr_name(attr);
            if name == "autosynth_unroll" {
                return false;
            }
            if entry {
                return true;
            }
            // Clones are plain helpers: no interface,
            // contract, or latency surface of their own.
            ![
                "callee",
                "commit",
                "next",
                "once",
                "latency",
                "requires",
                "ensures",
                "invariant",
                "spec",
                "never_panics",
                "total",
                "axiom",
            ]
            .contains(&name.as_str())
        })
        .cloned()
        .collect()
}

fn make_clone_block(
    body: &syn::Block,
    scc: &HashMap<String, String>,
    owner: &Option<String>,
    level: u64,
) -> syn::Block {
    let mut block = body.clone();
    Retarget {
        scc,
        owner: owner.clone(),
        level,
    }
    .visit_block_mut(&mut block);
    block
}

fn stub_block(plan: &SccPlan) -> syn::Block {
    if plan.saturate {
        syn::parse_quote!({})
    } else {
        let fault = &plan.site.fault;
        syn::parse_quote!({
            panic!(#fault);
        })
    }
}

fn insert_clones_items(
    items: &mut Vec<syn::Item>,
    module: &[String],
    plans: &HashMap<String, (usize, String, Option<String>)>,
    plan_list: &[SccPlan],
    scc_maps: &[HashMap<String, String>],
) {
    let mut out: Vec<syn::Item> = Vec::new();
    for item in items.drain(..) {
        match item {
            syn::Item::Mod(mut m) => {
                if let Some((_, inner)) = &mut m.content {
                    let mut module = module.to_vec();
                    module.push(m.ident.to_string());
                    insert_clones_items(inner, &module, plans, plan_list, scc_maps);
                }
                out.push(syn::Item::Mod(m));
            }
            syn::Item::Fn(f) => {
                let bare = f.sig.ident.to_string();
                let qualified = if module.is_empty() {
                    bare.clone()
                } else {
                    format!("{}::{bare}", module.join("::"))
                };
                if let Some((plan_idx, _, owner)) = plans.get(&qualified) {
                    let plan = &plan_list[*plan_idx];
                    let scc = &scc_maps[*plan_idx];
                    for level in 0..=plan.bound {
                        let mut clone = f.clone();
                        clone.attrs = clone_attrs(&f.attrs, level == 0);
                        if level > 0 {
                            clone.sig.ident = format_ident!("{}", clone_name(&bare, level));
                            clone
                                .attrs
                                .push(syn::parse_quote!(#[allow(unused, non_snake_case)]));
                            if !plan.keep_visibility {
                                clone.vis = syn::Visibility::Inherited;
                            }
                        }
                        clone.block = Box::new(make_clone_block(&f.block, scc, owner, level));
                        out.push(syn::Item::Fn(clone));
                    }
                    let mut stub = f.clone();
                    stub.attrs = clone_attrs(&f.attrs, false);
                    stub.attrs
                        .push(syn::parse_quote!(#[allow(unused, non_snake_case)]));
                    stub.sig.ident = format_ident!("{}", clone_name(&bare, plan.bound + 1));
                    if !plan.keep_visibility {
                        stub.vis = syn::Visibility::Inherited;
                    }
                    stub.block = Box::new(stub_block(plan));
                    out.push(syn::Item::Fn(stub));
                } else {
                    // Strip transformer annotation from
                    // non-recursive functions too.
                    let mut f = f;
                    f.attrs = clone_attrs(&f.attrs, true);
                    out.push(syn::Item::Fn(f));
                }
            }
            syn::Item::Impl(mut im) => {
                let owner = type_head(&im.self_ty).unwrap_or_default();
                let mut new_items: Vec<syn::ImplItem> = Vec::new();
                for it in im.items.drain(..) {
                    if let syn::ImplItem::Fn(m) = it {
                        let bare = m.sig.ident.to_string();
                        let qualified = format!("{owner}::{bare}");
                        if let Some((plan_idx, _, member_owner)) = plans.get(&qualified) {
                            let plan = &plan_list[*plan_idx];
                            let scc = &scc_maps[*plan_idx];
                            for level in 0..=plan.bound {
                                let mut clone = m.clone();
                                clone.attrs = clone_attrs(&m.attrs, level == 0);
                                if level > 0 {
                                    clone.sig.ident = format_ident!("{}", clone_name(&bare, level));
                                    clone
                                        .attrs
                                        .push(syn::parse_quote!(#[allow(unused, non_snake_case)]));
                                    if !plan.keep_visibility {
                                        clone.vis = syn::Visibility::Inherited;
                                    }
                                }
                                clone.block = make_clone_block(&m.block, scc, member_owner, level);
                                new_items.push(syn::ImplItem::Fn(clone));
                            }
                            let mut stub = m.clone();
                            stub.attrs = clone_attrs(&m.attrs, false);
                            stub.attrs
                                .push(syn::parse_quote!(#[allow(unused, non_snake_case)]));
                            stub.sig.ident = format_ident!("{}", clone_name(&bare, plan.bound + 1));
                            if !plan.keep_visibility {
                                stub.vis = syn::Visibility::Inherited;
                            }
                            stub.block = stub_block(plan);
                            new_items.push(syn::ImplItem::Fn(stub));
                        } else {
                            let mut m = m;
                            m.attrs = clone_attrs(&m.attrs, true);
                            new_items.push(syn::ImplItem::Fn(m));
                        }
                    } else {
                        new_items.push(it);
                    }
                }
                im.items = new_items;
                out.push(syn::Item::Impl(im));
            }
            other => out.push(other),
        }
    }
    *items = out;
}

// ---------- top-level pass ----------

/// Apply bounded unroll to a parsed file: loops first
/// (clones copy the bounded form), then recursion clone
/// chains. Ledgered into `report`.
pub fn apply_unroll(
    file_name: &str,
    file: &mut syn::File,
    config: &UnrollConfig,
    bound_facts: &[BoundFact],
    report: &mut AutoReport,
) -> Result<(), AutoError> {
    let facts = collect_facts(file_name, file);

    // Blackbox recursion: untouched, ledgered obligation.
    if !facts.blackbox.is_empty() {
        report.obligation(
            "unroll-blackbox-untouched",
            Location::new(file_name, 0, 0),
            format!(
                "blackbox component(s) {} are the sim model: any recursion / \
                 data-dependent loop inside is untouched by bounded unroll \
                 and remains a blackbox boundary obligation",
                facts
                    .blackbox
                    .iter()
                    .cloned()
                    .collect::<BTreeSet<_>>()
                    .into_iter()
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            None,
        );
    }

    // Loops.
    let mut analyzer = LoopAnalyzer {
        file_name,
        facts: &facts,
        config,
        bound_facts,
        decisions: HashMap::new(),
        errors: Vec::new(),
        fn_stack: Vec::new(),
        impl_stack: Vec::new(),
        module_stack: Vec::new(),
        loop_counter: HashMap::new(),
        fresh: 0,
        skip_depth: 0,
    };
    analyzer.visit_file(file);
    if let Some(e) = analyzer.errors.into_iter().next() {
        return Err(e);
    }
    let decisions = analyzer.decisions;
    let mut loop_sites: Vec<UnrollSite> = decisions.values().map(|d| d.site.clone()).collect();
    loop_sites
        .sort_by(|a, b| (a.location.line, a.location.col).cmp(&(b.location.line, b.location.col)));
    if !decisions.is_empty() {
        let mut transformer = LoopTransformer {
            file_name,
            decisions: &decisions,
            config,
            blackbox: &facts.blackbox,
            skip_depth: 0,
            errors: Vec::new(),
        };
        transformer.visit_file_mut(file);
        if let Some(e) = transformer.errors.into_iter().next() {
            return Err(e);
        }
    }

    // Recursion.
    let sccs = recursive_sccs(&facts);
    let mut plans: Vec<SccPlan> = Vec::new();
    let mut total_clones: usize = 0;
    for members in &sccs {
        let plan = plan_scc(&facts, members, config, bound_facts)?;
        total_clones += members.len() * (plan.bound as usize + 2);
        if total_clones > config.max_total_clones {
            return Err(AutoError::new(
                "UnrollBoundTooLarge",
                format!(
                    "recursion clone chains would generate {total_clones} \
                     functions, over the code-size cap max_total_clones = {}; \
                     raise the cap explicitly or tighten bounds",
                    config.max_total_clones
                ),
                plan.site.location.clone(),
            ));
        }
        plans.push(plan);
    }
    if !plans.is_empty() {
        let mut plan_map: HashMap<String, (usize, String, Option<String>)> = HashMap::new();
        let mut scc_maps: Vec<HashMap<String, String>> = Vec::new();
        for (idx, plan) in plans.iter().enumerate() {
            let mut scc_map = HashMap::new();
            for &member in &plan.members {
                let info = &facts.fns[member];
                plan_map.insert(
                    info.qualified.clone(),
                    (idx, info.bare.clone(), info.owner.clone()),
                );
                scc_map.insert(info.qualified.clone(), info.bare.clone());
            }
            scc_maps.push(scc_map);
        }
        insert_clones_items(&mut file.items, &[], &plan_map, &plans, &scc_maps);
    } else {
        // Still strip transformer annotations.
        let empty_map = HashMap::new();
        insert_clones_items(&mut file.items, &[], &empty_map, &[], &[]);
    }

    // Ledger.
    let mut sites = loop_sites;
    sites.extend(plans.iter().map(|p| p.site.clone()));
    for site in &sites {
        report.site(
            &format!("unroll-{}", site.kind.name()),
            site.location.clone(),
            format!(
                "{} bound {} ({}, {}) rung {} blowup {}",
                site.name,
                site.bound_expr,
                site.bound_source.name(),
                site.provenance,
                site.rung.name(),
                site.blowup
            ),
        );
        report.obligation(
            "unroll-bound",
            site.location.clone(),
            site.obligation.clone(),
            Some(site.bound_source),
        );
        match site.rung {
            Rung::Saturate => report.delta(format!(
                "saturate opt-in at {}: exceed truncates at bound {} instead \
                 of faulting",
                site.name, site.bound_expr
            )),
            Rung::Formal => report.delta(format!(
                "formal rung at {}: bound {} discharged externally; if the \
                 obligation is violated the bounded form truncates (loops) \
                 or faults at the stub (recursion)",
                site.name, site.bound_expr
            )),
            Rung::RuntimeAssert => report.delta(format!(
                "bound-exceed at {} faults by name (`{}`) where the original \
                 would diverge or compute past the bound under a violated \
                 obligation; within the bound the transform is exact",
                site.name, site.fault
            )),
            _ => {}
        }
        if matches!(
            site.kind,
            UnrollKind::Recursion | UnrollKind::MutualRecursion
        ) {
            report.delta(format!(
                "recursion clone chain for {}: generated \
                 `__autosynth_unroll<level>` helpers are plain functions \
                 (interface/contract attributes stay on the entry only); \
                 clones are private unless the SCC spans modules",
                site.name
            ));
        }
    }
    report.unrolling = sites;
    Ok(())
}
