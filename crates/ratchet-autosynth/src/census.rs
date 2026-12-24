//! Phase 0 census: syntactic detection of non-synth constructs
//! over a corpus, counted per pricing class per corpus.
//!
//! Counting rules (stated so numbers are reproducible):
//! - Types are counted in type position only. Const-generic
//!   declarations (`const N: usize`), associated/item const
//!   types, and cast targets (`x as usize`) are elaboration or
//!   index positions where `usize` is synth-legal, and are not
//!   counted as the `usize` domain. Casts *to* float/`char`
//!   are counted under those classes.
//! - `Vec<Pending|PendingBatch|Next|Caller|...>` frozen
//!   shapes are sanctioned and counted separately from heap
//!   `Vec`, so the heap number means something.
//! - Recursion is name-based call-graph analysis over the
//!   corpus (direct and mutual cycles); alias/trait-hidden
//!   recursion is the driver layer's fact, not visible here.
//! - Constructs inside macro invocation tokens are not
//!   counted (syn does not parse them); macro names beyond
//!   the synth whitelist are counted instead.
//! - Test/host code is not model code: census the model
//!   sources (`src/`), and read test-tree numbers as harness,
//!   not datapath.

use crate::{AutoError, Location};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use syn::visit::{self, Visit};

/// Non-synth construct classes, following the pricing census.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CensusClass {
    UsizeDomain,
    IsizeDomain,
    Float,
    Char,
    MatchGuard,
    TryOperator,
    LetElse,
    OrPattern,
    AtBinding,
    NestedPattern,
    RangePattern,
    SlicePattern,
    Recursion,
    DataDependentLoop,
    ResultType,
    HeapType,
    SanctionedFrozenVec,
    StringLiteral,
    DynTrait,
    FnPointer,
    InteriorMutability,
    StaticGlobal,
    MacroBeyondWhitelist,
    LatencyAnnotation,
}

impl CensusClass {
    pub fn name(&self) -> &'static str {
        match self {
            CensusClass::UsizeDomain => "usize-domain",
            CensusClass::IsizeDomain => "isize-domain",
            CensusClass::Float => "float",
            CensusClass::Char => "char",
            CensusClass::MatchGuard => "match-guard",
            CensusClass::TryOperator => "try-operator",
            CensusClass::LetElse => "let-else",
            CensusClass::OrPattern => "or-pattern",
            CensusClass::AtBinding => "at-binding",
            CensusClass::NestedPattern => "nested-pattern",
            CensusClass::RangePattern => "range-pattern",
            CensusClass::SlicePattern => "slice-pattern",
            CensusClass::Recursion => "recursion",
            CensusClass::DataDependentLoop => "data-dependent-loop",
            CensusClass::ResultType => "result-type",
            CensusClass::HeapType => "heap-type",
            CensusClass::SanctionedFrozenVec => "sanctioned-frozen-vec",
            CensusClass::StringLiteral => "string-literal",
            CensusClass::DynTrait => "dyn-trait",
            CensusClass::FnPointer => "fn-pointer",
            CensusClass::InteriorMutability => "interior-mutability",
            CensusClass::StaticGlobal => "static-global",
            CensusClass::MacroBeyondWhitelist => "macro-beyond-whitelist",
            CensusClass::LatencyAnnotation => "latency-annotation",
        }
    }
    /// Tier by ruling: tier-3 is CL-legal/synth-illegal (in
    /// scope); heap/dyn/general-Rust is out of scope.
    pub fn tier(&self) -> &'static str {
        match self {
            CensusClass::HeapType
            | CensusClass::StringLiteral
            | CensusClass::DynTrait
            | CensusClass::FnPointer
            | CensusClass::InteriorMutability
            | CensusClass::StaticGlobal => "out-of-scope (not tier-3)",
            CensusClass::SanctionedFrozenVec | CensusClass::LatencyAnnotation => {
                "already synth / annotated"
            }
            _ => "tier-3",
        }
    }
    /// Phase that addresses the class, per the phased plan.
    pub fn phase(&self) -> &'static str {
        match self {
            CensusClass::MatchGuard
            | CensusClass::TryOperator
            | CensusClass::LetElse
            | CensusClass::OrPattern
            | CensusClass::AtBinding
            | CensusClass::NestedPattern
            | CensusClass::RangePattern
            | CensusClass::SlicePattern
            | CensusClass::UsizeDomain
            | CensusClass::IsizeDomain
            | CensusClass::Char
            | CensusClass::ResultType => "Phase 1 (this landing)",
            CensusClass::Float => "float phase (registry skeleton in Phase 1)",
            CensusClass::Recursion | CensusClass::DataDependentLoop => {
                "bounded-unroll phase (v0.27, opt-in)"
            }
            CensusClass::MacroBeyondWhitelist => "per-macro desugar / named reject",
            _ => "named reject (out of scope)",
        }
    }
    pub fn all() -> &'static [CensusClass] {
        &[
            CensusClass::UsizeDomain,
            CensusClass::IsizeDomain,
            CensusClass::Float,
            CensusClass::Char,
            CensusClass::MatchGuard,
            CensusClass::TryOperator,
            CensusClass::LetElse,
            CensusClass::OrPattern,
            CensusClass::AtBinding,
            CensusClass::NestedPattern,
            CensusClass::RangePattern,
            CensusClass::SlicePattern,
            CensusClass::Recursion,
            CensusClass::DataDependentLoop,
            CensusClass::ResultType,
            CensusClass::HeapType,
            CensusClass::SanctionedFrozenVec,
            CensusClass::StringLiteral,
            CensusClass::DynTrait,
            CensusClass::FnPointer,
            CensusClass::InteriorMutability,
            CensusClass::StaticGlobal,
            CensusClass::MacroBeyondWhitelist,
            CensusClass::LatencyAnnotation,
        ]
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CensusSite {
    pub class: CensusClass,
    pub location: Location,
    /// Enclosing function/method when known.
    pub context: String,
    pub detail: String,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CensusReport {
    pub corpus: String,
    pub files: usize,
    pub lines: usize,
    pub components: usize,
    pub synth_components: usize,
    pub blackbox_components: usize,
    pub counts: BTreeMap<String, usize>,
    pub sites: Vec<CensusSite>,
}

impl CensusReport {
    pub fn count(&self, class: CensusClass) -> usize {
        self.counts.get(class.name()).copied().unwrap_or(0)
    }
    pub fn render_markdown(&self) -> String {
        let mut out = format!(
            "## Census: {} ({} files, {} lines, {} components, {} synth, {} blackbox)\n\n\
             | class | count | tier | phase |\n|---|---:|---|---|\n",
            self.corpus,
            self.files,
            self.lines,
            self.components,
            self.synth_components,
            self.blackbox_components
        );
        for class in CensusClass::all() {
            out.push_str(&format!(
                "| {} | {} | {} | {} |\n",
                class.name(),
                self.count(*class),
                class.tier(),
                class.phase()
            ));
        }
        out
    }
}

const HEAP_TYPES: &[&str] = &[
    "Vec", "String", "Box", "HashMap", "HashSet", "BTreeMap", "BTreeSet", "VecDeque", "Rc",
    "Arc", "Cow", "LinkedList", "BinaryHeap",
];
const INTERIOR_TYPES: &[&str] = &[
    "RefCell", "Cell", "UnsafeCell", "OnceCell", "Mutex", "RwLock", "AtomicBool", "AtomicU64",
    "AtomicUsize",
];
const FROZEN_VEC_INNER: &[&str] = &[
    "Pending", "PendingBatch", "Next", "Caller", "LatencyCaller", "ContractCaller",
    "CompHandle",
];
const MACRO_BEYOND: &[&str] = &[
    "format", "vec", "matches", "debug_assert", "println", "eprintln", "print", "eprint",
    "todo", "unimplemented",
];

fn type_head(ty: &syn::Type) -> Option<String> {
    if let syn::Type::Path(p) = ty {
        p.path.segments.last().map(|s| s.ident.to_string())
    } else {
        None
    }
}

fn vec_inner_head(ty: &syn::Type) -> Option<String> {
    if let syn::Type::Path(p) = ty {
        if let Some(seg) = p.path.segments.last() {
            if seg.ident == "Vec" {
                if let syn::PathArguments::AngleBracketed(args) = &seg.arguments {
                    for arg in &args.args {
                        if let syn::GenericArgument::Type(inner) = arg {
                            return type_head(inner);
                        }
                    }
                }
            }
        }
    }
    None
}

/// A `while` condition with a statically evident bound
/// (comparison), mirroring the derive synth scan.
pub(crate) fn while_is_bounded(cond: &syn::Expr) -> bool {
    match cond {
        syn::Expr::Binary(b) => {
            matches!(
                b.op,
                syn::BinOp::Lt(_)
                    | syn::BinOp::Le(_)
                    | syn::BinOp::Gt(_)
                    | syn::BinOp::Ge(_)
                    | syn::BinOp::Ne(_)
            ) || (matches!(b.op, syn::BinOp::And(_))
                && (while_is_bounded(&b.left) || while_is_bounded(&b.right)))
        }
        syn::Expr::Paren(p) => while_is_bounded(&p.expr),
        syn::Expr::Group(g) => while_is_bounded(&g.expr),
        _ => false,
    }
}

/// A range bound with a statically evident value, mirroring
/// the derive synth scan.
pub(crate) fn range_bound_is_const(expr: &syn::Expr) -> bool {
    match expr {
        syn::Expr::Lit(_) => true,
        syn::Expr::Path(p) => match p.path.segments.last() {
            Some(seg) => {
                let n = seg.ident.to_string();
                is_screaming(&n)
                    || (n.len() == 1 && n.chars().next().is_some_and(|c| c.is_ascii_uppercase()))
                    || (p.path.segments.len() >= 2
                        && n.chars().next().is_some_and(|c| c.is_ascii_uppercase()))
            }
            None => false,
        },
        syn::Expr::Paren(p) => range_bound_is_const(&p.expr),
        syn::Expr::Group(g) => range_bound_is_const(&g.expr),
        syn::Expr::Unary(u) => range_bound_is_const(&u.expr),
        syn::Expr::Binary(b) => {
            range_bound_is_const(&b.left) && range_bound_is_const(&b.right)
        }
        syn::Expr::Cast(c) => range_bound_is_const(&c.expr),
        _ => false,
    }
}

pub(crate) fn is_screaming(n: &str) -> bool {
    n.len() > 1
        && n.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
        && n.chars().any(|c| c.is_ascii_uppercase())
}

fn is_composite_pat(pat: &syn::Pat) -> bool {
    matches!(
        pat,
        syn::Pat::Tuple(_)
            | syn::Pat::TupleStruct(_)
            | syn::Pat::Struct(_)
            | syn::Pat::Slice(_)
            | syn::Pat::Or(_)
            | syn::Pat::Range(_)
    )
}

struct CensusVisitor {
    file: String,
    sites: Vec<CensusSite>,
    fn_stack: Vec<String>,
    impl_stack: Vec<String>,
    defined: HashSet<String>,
    /// (caller, callee, location)
    calls: Vec<(String, String, Location)>,
    components: usize,
    synth_components: usize,
    blackbox_components: usize,
}

impl CensusVisitor {
    fn site(&mut self, class: CensusClass, span: proc_macro2::Span, detail: impl Into<String>) {
        self.sites.push(CensusSite {
            class,
            location: Location::from_span(&self.file, span),
            context: self.fn_stack.last().cloned().unwrap_or_default(),
            detail: detail.into(),
        });
    }
    fn in_fn(&mut self, name: String, f: impl FnOnce(&mut Self)) {
        self.defined.insert(name.clone());
        self.fn_stack.push(name);
        f(self);
        self.fn_stack.pop();
    }
}

impl<'ast> Visit<'ast> for CensusVisitor {
    fn visit_item_struct(&mut self, node: &'ast syn::ItemStruct) {
        for attr in &node.attrs {
            if attr.path().is_ident("cl_component") {
                self.components += 1;
                let toks = attr.to_token_stream_string();
                if toks.contains("synth") {
                    self.synth_components += 1;
                }
                if toks.contains("blackbox") {
                    self.blackbox_components += 1;
                }
            }
        }
        visit::visit_item_struct(self, node);
    }

    fn visit_attribute(&mut self, node: &'ast syn::Attribute) {
        if node.path().is_ident("doc") {
            return;
        }
        visit::visit_attribute(self, node);
    }

    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        let ty = type_head(&node.self_ty).unwrap_or_default();
        self.impl_stack.push(ty);
        visit::visit_item_impl(self, node);
        self.impl_stack.pop();
    }

    fn visit_item_trait(&mut self, node: &'ast syn::ItemTrait) {
        self.impl_stack.push(node.ident.to_string());
        visit::visit_item_trait(self, node);
        self.impl_stack.pop();
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        let name = node.sig.ident.to_string();
        self.in_fn(name, |v| visit::visit_item_fn(v, node));
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        for attr in &node.attrs {
            if attr.path().is_ident("latency") {
                self.site(
                    CensusClass::LatencyAnnotation,
                    attr.path().get_ident().map(|i| i.span()).unwrap_or_else(proc_macro2::Span::call_site),
                    format!("{} {}", node.sig.ident, attr.to_token_stream_string()),
                );
            }
        }
        let name = match self.impl_stack.last() {
            Some(ty) if !ty.is_empty() => format!("{ty}::{}", node.sig.ident),
            _ => node.sig.ident.to_string(),
        };
        self.in_fn(name, |v| visit::visit_impl_item_fn(v, node));
    }

    fn visit_trait_item_fn(&mut self, node: &'ast syn::TraitItemFn) {
        let name = match self.impl_stack.last() {
            Some(ty) if !ty.is_empty() => format!("{ty}::{}", node.sig.ident),
            _ => node.sig.ident.to_string(),
        };
        self.in_fn(name, |v| visit::visit_trait_item_fn(v, node));
    }

    // Const declarations: elaboration positions, type not counted.
    fn visit_item_const(&mut self, node: &'ast syn::ItemConst) {
        self.visit_expr(&node.expr);
    }
    fn visit_trait_item_const(&mut self, node: &'ast syn::TraitItemConst) {
        if let Some((_, expr)) = &node.default {
            self.visit_expr(expr);
        }
    }
    fn visit_impl_item_const(&mut self, node: &'ast syn::ImplItemConst) {
        self.visit_expr(&node.expr);
    }
    fn visit_generic_param(&mut self, node: &'ast syn::GenericParam) {
        match node {
            // `const N: usize` is a const generic, not the
            // usize data domain.
            syn::GenericParam::Const(c) => {
                if let Some(default) = &c.default {
                    self.visit_expr(default);
                }
            }
            _ => visit::visit_generic_param(self, node),
        }
    }

    fn visit_item_static(&mut self, node: &'ast syn::ItemStatic) {
        self.site(
            CensusClass::StaticGlobal,
            node.ident.span(),
            format!("static {}", node.ident),
        );
        self.visit_expr(&node.expr);
    }

    fn visit_type(&mut self, node: &'ast syn::Type) {
        match node {
            syn::Type::TraitObject(_) => {
                self.site(CensusClass::DynTrait, syn::spanned::Spanned::span(node), "dyn trait object")
            }
            syn::Type::BareFn(_) => {
                self.site(CensusClass::FnPointer, syn::spanned::Spanned::span(node), "fn pointer type")
            }
            syn::Type::Path(p) => {
                if let Some(seg) = p.path.segments.last() {
                    let name = seg.ident.to_string();
                    let span = seg.ident.span();
                    match name.as_str() {
                        "usize" => self.site(CensusClass::UsizeDomain, span, "usize in type position"),
                        "isize" => self.site(CensusClass::IsizeDomain, span, "isize in type position"),
                        "f32" | "f64" => {
                            self.site(CensusClass::Float, span, format!("{name} in type position"))
                        }
                        "char" => self.site(CensusClass::Char, span, "char in type position"),
                        "Result" => {
                            self.site(CensusClass::ResultType, span, "Result<T, E> type")
                        }
                        "Vec" => {
                            if let Some(inner) = vec_inner_head(node) {
                                if FROZEN_VEC_INNER.contains(&inner.as_str()) {
                                    self.site(
                                        CensusClass::SanctionedFrozenVec,
                                        span,
                                        format!("Vec<{inner}> frozen shape"),
                                    );
                                } else {
                                    self.site(CensusClass::HeapType, span, format!("Vec<{inner}>"));
                                }
                            } else {
                                self.site(CensusClass::HeapType, span, "Vec");
                            }
                        }
                        _ if HEAP_TYPES.contains(&name.as_str()) => {
                            self.site(CensusClass::HeapType, span, name.clone())
                        }
                        _ if INTERIOR_TYPES.contains(&name.as_str()) => {
                            self.site(CensusClass::InteriorMutability, span, name.clone())
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
        visit::visit_type(self, node);
    }

    fn visit_expr_cast(&mut self, node: &'ast syn::ExprCast) {
        // Index/cast positions: `as usize` is synth-legal and
        // not the usize domain; casts to float/char are.
        if let Some(head) = type_head(&node.ty) {
            match head.as_str() {
                "f32" | "f64" => self.site(
                    CensusClass::Float,
                    syn::spanned::Spanned::span(&*node.ty),
                    format!("cast to {head}"),
                ),
                "char" => self.site(
                    CensusClass::Char,
                    syn::spanned::Spanned::span(&*node.ty),
                    "cast to char",
                ),
                _ => {}
            }
        }
        self.visit_expr(&node.expr);
    }

    fn visit_expr_lit(&mut self, node: &'ast syn::ExprLit) {
        match &node.lit {
            syn::Lit::Char(_) => self.site(CensusClass::Char, node.lit.span(), "char literal"),
            syn::Lit::Float(_) => {
                self.site(CensusClass::Float, node.lit.span(), "float literal")
            }
            syn::Lit::Str(_) => {
                let elaboration = self.fn_stack.last().is_some_and(|f| {
                    f.ends_with("::construct") || f.ends_with("::declare_schedule")
                });
                self.site(
                    CensusClass::StringLiteral,
                    node.lit.span(),
                    if elaboration {
                        "string literal (elaboration: construct/schedule name)"
                    } else {
                        "string literal"
                    },
                )
            }
            syn::Lit::ByteStr(_) => {
                self.site(CensusClass::StringLiteral, node.lit.span(), "byte-string literal")
            }
            _ => {}
        }
        visit::visit_expr_lit(self, node);
    }

    fn visit_arm(&mut self, node: &'ast syn::Arm) {
        if let Some((_, guard)) = &node.guard {
            self.site(
                CensusClass::MatchGuard,
                syn::spanned::Spanned::span(&**guard),
                "match guard",
            );
        }
        visit::visit_arm(self, node);
    }

    fn visit_expr_try(&mut self, node: &'ast syn::ExprTry) {
        self.site(
            CensusClass::TryOperator,
            node.question_token.span,
            "`?` operator",
        );
        visit::visit_expr_try(self, node);
    }

    fn visit_local(&mut self, node: &'ast syn::Local) {
        if let Some(init) = &node.init {
            if init.diverge.is_some() {
                self.site(
                    CensusClass::LetElse,
                    node.let_token.span,
                    "let-else",
                );
            }
        }
        visit::visit_local(self, node);
    }

    fn visit_pat(&mut self, node: &'ast syn::Pat) {
        match node {
            syn::Pat::Or(_) => {
                self.site(CensusClass::OrPattern, syn::spanned::Spanned::span(node), "or-pattern")
            }
            syn::Pat::Ident(id) if id.subpat.is_some() => {
                self.site(CensusClass::AtBinding, id.ident.span(), format!("{} @ ..", id.ident))
            }
            syn::Pat::Range(_) => self.site(
                CensusClass::RangePattern,
                syn::spanned::Spanned::span(node),
                "range pattern",
            ),
            syn::Pat::Slice(_) => self.site(
                CensusClass::SlicePattern,
                syn::spanned::Spanned::span(node),
                "slice pattern",
            ),
            syn::Pat::Lit(l) => match &l.lit {
                syn::Lit::Char(_) => {
                    self.site(CensusClass::Char, l.lit.span(), "char pattern literal")
                }
                syn::Lit::Float(_) => {
                    self.site(CensusClass::Float, l.lit.span(), "float pattern literal")
                }
                _ => {}
            },
            syn::Pat::Tuple(t) => {
                for elem in &t.elems {
                    if is_composite_pat(elem) {
                        self.site(
                            CensusClass::NestedPattern,
                            syn::spanned::Spanned::span(elem),
                            "composite pattern nested in tuple pattern",
                        );
                    }
                }
            }
            syn::Pat::TupleStruct(t) => {
                for elem in &t.elems {
                    if is_composite_pat(elem) {
                        self.site(
                            CensusClass::NestedPattern,
                            syn::spanned::Spanned::span(elem),
                            "composite pattern nested in tuple-struct pattern",
                        );
                    }
                }
            }
            syn::Pat::Struct(s) => {
                for field in &s.fields {
                    if is_composite_pat(&field.pat) {
                        self.site(
                            CensusClass::NestedPattern,
                            syn::spanned::Spanned::span(&field.pat),
                            "composite pattern nested in struct pattern",
                        );
                    }
                }
            }
            _ => {}
        }
        visit::visit_pat(self, node);
    }

    fn visit_expr_loop(&mut self, node: &'ast syn::ExprLoop) {
        self.site(
            CensusClass::DataDependentLoop,
            node.loop_token.span,
            "unbounded `loop`",
        );
        visit::visit_expr_loop(self, node);
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        if !while_is_bounded(&node.cond) {
            self.site(
                CensusClass::DataDependentLoop,
                node.while_token.span,
                "`while` without a comparison bound",
            );
        }
        visit::visit_expr_while(self, node);
    }

    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        if let syn::Expr::Range(r) = &*node.expr {
            let start_ok = r.start.as_deref().map(range_bound_is_const).unwrap_or(true);
            let end_ok = r.end.as_deref().map(range_bound_is_const).unwrap_or(false);
            if !start_ok || !end_ok {
                self.site(
                    CensusClass::DataDependentLoop,
                    node.for_token.span,
                    "data-dependent `for` range bound",
                );
            }
        }
        visit::visit_expr_for_loop(self, node);
    }

    fn visit_expr_call(&mut self, node: &'ast syn::ExprCall) {
        if let syn::Expr::Path(p) = &*node.func {
            if let Some(seg) = p.path.segments.last() {
                if let Some(caller) = self.fn_stack.last() {
                    let segs: Vec<String> =
                        p.path.segments.iter().map(|s| s.ident.to_string()).collect();
                    let callee = if segs.len() >= 2 {
                        let owner = if segs[segs.len() - 2] == "Self" {
                            self.impl_stack.last().cloned().unwrap_or_default()
                        } else {
                            segs[segs.len() - 2].clone()
                        };
                        format!("{owner}::{}", seg.ident)
                    } else {
                        seg.ident.to_string()
                    };
                    self.calls.push((
                        caller.clone(),
                        callee,
                        Location::from_span(&self.file, seg.ident.span()),
                    ));
                }
            }
        }
        visit::visit_expr_call(self, node);
    }

    fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
        // Only `self.m()` counts toward the name-based call
        // graph; other receivers are other types' methods.
        if let syn::Expr::Path(p) = &*node.receiver {
            if p.path.is_ident("self") {
                if let Some(caller) = self.fn_stack.last() {
                    let callee = match self.impl_stack.last() {
                        Some(ty) if !ty.is_empty() => {
                            format!("{ty}::{}", node.method)
                        }
                        _ => node.method.to_string(),
                    };
                    self.calls.push((
                        caller.clone(),
                        callee,
                        Location::from_span(&self.file, node.method.span()),
                    ));
                }
            }
        }
        visit::visit_expr_method_call(self, node);
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        if let Some(seg) = node.path.segments.last() {
            let name = seg.ident.to_string();
            if MACRO_BEYOND.contains(&name.as_str()) {
                self.site(
                    CensusClass::MacroBeyondWhitelist,
                    seg.ident.span(),
                    format!("{name}! macro"),
                );
            }
        }
        // Macro tokens are not parsed; constructs inside are
        // not counted (stated counting rule).
    }
}

trait ToTokenStreamString {
    fn to_token_stream_string(&self) -> String;
}
impl ToTokenStreamString for syn::Attribute {
    fn to_token_stream_string(&self) -> String {
        use quote::ToTokens;
        self.to_token_stream().to_string()
    }
}

/// Call sites that participate in a recursion cycle (direct
/// or mutual), by name over the defined-function set.
fn recursion_sites(
    defined: &HashSet<String>,
    calls: &[(String, String, Location)],
) -> Vec<CensusSite> {
    let mut graph: HashMap<String, BTreeSet<String>> = HashMap::new();
    for (caller, callee, _) in calls {
        if defined.contains(callee) {
            graph.entry(caller.clone()).or_default().insert(callee.clone());
        }
    }
    // A callee is recursive-reachable from a caller if the
    // caller is reachable from the callee.
    fn reaches(
        graph: &HashMap<String, BTreeSet<String>>,
        from: &str,
        to: &str,
    ) -> bool {
        let mut seen: HashSet<String> = HashSet::new();
        let mut stack = vec![from.to_string()];
        while let Some(n) = stack.pop() {
            if n == to {
                return true;
            }
            if seen.insert(n.clone()) {
                if let Some(next) = graph.get(&n) {
                    stack.extend(next.iter().cloned());
                }
            }
        }
        false
    }
    let mut sites = Vec::new();
    for (caller, callee, loc) in calls {
        if defined.contains(callee) && reaches(&graph, callee, caller) {
            sites.push(CensusSite {
                class: CensusClass::Recursion,
                location: loc.clone(),
                context: caller.clone(),
                detail: format!("{caller} -> {callee} (recursion cycle)"),
            });
        }
    }
    sites
}

/// Census a set of `(name, source)` pairs as one corpus.
pub fn census_sources(
    corpus: &str,
    sources: &[(String, String)],
) -> Result<CensusReport, AutoError> {
    let mut report = CensusReport { corpus: corpus.to_string(), ..Default::default() };
    let mut defined: HashSet<String> = HashSet::new();
    let mut calls: Vec<(String, String, Location)> = Vec::new();
    for (name, src) in sources {
        let file = syn::parse_file(src).map_err(|e| {
            AutoError::new(
                "CensusParseError",
                format!("{name}: {e}"),
                Location::new(name.clone(), 0, 0),
            )
        })?;
        report.files += 1;
        report.lines += src.lines().count();
        let mut visitor = CensusVisitor {
            file: name.clone(),
            sites: Vec::new(),
            fn_stack: Vec::new(),
            impl_stack: Vec::new(),
            defined: HashSet::new(),
            calls: Vec::new(),
            components: 0,
            synth_components: 0,
            blackbox_components: 0,
        };
        visitor.visit_file(&file);
        report.components += visitor.components;
        report.synth_components += visitor.synth_components;
        report.blackbox_components += visitor.blackbox_components;
        defined.extend(visitor.defined);
        calls.extend(visitor.calls);
        report.sites.extend(visitor.sites);
    }
    report.sites.extend(recursion_sites(&defined, &calls));
    report.sites.sort_by(|a, b| {
        a.location
            .file
            .cmp(&b.location.file)
            .then(a.location.line.cmp(&b.location.line))
            .then(a.class.name().cmp(b.class.name()))
    });
    for site in &report.sites {
        *report.counts.entry(site.class.name().to_string()).or_insert(0) += 1;
    }
    Ok(report)
}

/// Census files by path.
pub fn census_paths(corpus: &str, paths: &[PathBuf]) -> Result<CensusReport, AutoError> {
    let mut sources = Vec::new();
    for path in paths {
        let src = std::fs::read_to_string(path).map_err(|e| {
            AutoError::new(
                "CensusReadError",
                format!("{}: {e}", path.display()),
                Location::new(path.display().to_string(), 0, 0),
            )
        })?;
        sources.push((path.display().to_string(), src));
    }
    census_sources(corpus, &sources)
}

/// Census every `.rs` file under a directory, recursively,
/// in sorted path order.
pub fn census_dir(corpus: &str, dir: &Path) -> Result<CensusReport, AutoError> {
    fn collect(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), AutoError> {
        let entries = std::fs::read_dir(dir).map_err(|e| {
            AutoError::new(
                "CensusReadError",
                format!("{}: {e}", dir.display()),
                Location::new(dir.display().to_string(), 0, 0),
            )
        })?;
        for entry in entries {
            let entry = entry.map_err(|e| {
                AutoError::new("CensusReadError", e.to_string(), Location::default())
            })?;
            let path = entry.path();
            if path.is_dir() {
                collect(&path, out)?;
            } else if path.extension().is_some_and(|x| x == "rs") {
                out.push(path);
            }
        }
        Ok(())
    }
    let mut paths = Vec::new();
    collect(dir, &mut paths)?;
    paths.sort();
    census_paths(corpus, &paths)
}
