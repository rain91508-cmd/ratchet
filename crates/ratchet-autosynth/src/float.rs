//! Float phase (SPEC v0.25): syntactic `f32`/`f64` tracking
//! and rewriting to `Bits<32>`/`Bits<64>` plus stdlib helper
//! calls, resolved through the substitution registry.
//!
//! Type tracking is syntactic (no rustc typeck): fields,
//! arguments, returns, locals, type aliases, and struct-field
//! / known-function signatures are collected from the source
//! file; expression types are inferred from those bindings,
//! literals, casts, and float operations. Where a float-only
//! operation's operand type cannot be tracked (a value from
//! another file), the width is assumed (`f64`, or the
//! annotated context) and the assumption is ledgered as an
//! obligation — never silent.
//!
//! Semantics: Rust float semantics with RNE (`rm = 0`), the
//! Rust default rounding. NaN results are canonicalized by
//! the stdlib helpers (RISC-V canonical NaN); that delta is
//! ledgered per site through the registry entry. Exception
//! flags are unobservable in Rust and discarded. Float->int
//! casts preserve Rust saturating semantics (truncate, NaN
//! -> 0, out-of-range saturates), which differs from raw
//! RISC-V `fcvt` on NaN (largest positive); the wrapper
//! check and the delta are both emitted/ledgered per site.

use crate::registry::{Latency, RegistryKey, SubstitutionRequest, Throughput};
use crate::transform::Transformer;
use quote::format_ident;
use std::collections::{HashMap, HashSet};
use syn::visit::{self, Visit};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FTy {
    F32,
    F64,
}

impl FTy {
    pub(crate) fn name(self) -> &'static str {
        match self {
            FTy::F32 => "f32",
            FTy::F64 => "f64",
        }
    }
    pub(crate) fn width(self) -> usize {
        match self {
            FTy::F32 => 32,
            FTy::F64 => 64,
        }
    }
    pub(crate) fn bits_type(self) -> syn::Type {
        match self {
            FTy::F32 => syn::parse_quote!(Bits<32>),
            FTy::F64 => syn::parse_quote!(Bits<64>),
        }
    }
    pub(crate) fn exp_mask(self) -> u64 {
        match self {
            FTy::F32 => 0x7f80_0000,
            FTy::F64 => 0x7ff0_0000_0000_0000,
        }
    }
    pub(crate) fn frac_mask(self) -> u64 {
        match self {
            FTy::F32 => 0x007f_ffff,
            FTy::F64 => 0x000f_ffff_ffff_ffff,
        }
    }
    pub(crate) fn from_name(name: &str) -> Option<FTy> {
        match name {
            "f32" => Some(FTy::F32),
            "f64" => Some(FTy::F64),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum IntTy {
    I8,
    I16,
    I32,
    I64,
    I128,
    U8,
    U16,
    U32,
    U64,
    U128,
    Usize,
    Isize,
}

impl IntTy {
    pub(crate) fn from_name(name: &str) -> Option<IntTy> {
        Some(match name {
            "i8" => IntTy::I8,
            "i16" => IntTy::I16,
            "i32" => IntTy::I32,
            "i64" => IntTy::I64,
            "i128" => IntTy::I128,
            "u8" => IntTy::U8,
            "u16" => IntTy::U16,
            "u32" => IntTy::U32,
            "u64" => IntTy::U64,
            "u128" => IntTy::U128,
            "usize" => IntTy::Usize,
            "isize" => IntTy::Isize,
            _ => return None,
        })
    }
    pub(crate) fn name(self) -> &'static str {
        match self {
            IntTy::I8 => "i8",
            IntTy::I16 => "i16",
            IntTy::I32 => "i32",
            IntTy::I64 => "i64",
            IntTy::I128 => "i128",
            IntTy::U8 => "u8",
            IntTy::U16 => "u16",
            IntTy::U32 => "u32",
            IntTy::U64 => "u64",
            IntTy::U128 => "u128",
            IntTy::Usize => "usize",
            IntTy::Isize => "isize",
        }
    }
    pub(crate) fn signed(self) -> bool {
        matches!(
            self,
            IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::I128 | IntTy::Isize
        )
    }
    pub(crate) fn width(self) -> u32 {
        match self {
            IntTy::I8 | IntTy::U8 => 8,
            IntTy::I16 | IntTy::U16 => 16,
            IntTy::I32 | IntTy::U32 => 32,
            IntTy::I64 | IntTy::U64 | IntTy::Usize | IntTy::Isize => 64,
            IntTy::I128 | IntTy::U128 => 128,
        }
    }
    /// The 32/64-bit helper width this type converts through
    /// (fcvt W/L forms). `None` for 128-bit: no helper.
    pub(crate) fn helper(self) -> Option<(u32, &'static str)> {
        if self.width() > 64 {
            return None;
        }
        if self.width() <= 32 {
            Some((32, if self.signed() { "i32" } else { "u32" }))
        } else {
            Some((64, if self.signed() { "i64" } else { "u64" }))
        }
    }
}

/// Syntactically tracked type, only as precise as float
/// rewriting needs.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum SynTy {
    Float(FTy),
    Int(IntTy),
    Bool,
    Struct(String),
    Array(Box<SynTy>),
    Tuple(Vec<SynTy>),
    Other,
}

impl SynTy {
    pub(crate) fn float(&self) -> Option<FTy> {
        match self {
            SynTy::Float(f) => Some(*f),
            _ => None,
        }
    }
}

pub(crate) fn syn_ty(ty: &syn::Type, aliases: &HashMap<String, SynTy>) -> SynTy {
    match ty {
        syn::Type::Path(p) => {
            let Some(seg) = p.path.segments.last() else {
                return SynTy::Other;
            };
            let name = seg.ident.to_string();
            if let Some(f) = FTy::from_name(&name) {
                return SynTy::Float(f);
            }
            if let Some(i) = IntTy::from_name(&name) {
                return SynTy::Int(i);
            }
            match name.as_str() {
                "bool" => SynTy::Bool,
                "char" => SynTy::Int(IntTy::U32),
                _ => aliases
                    .get(&name)
                    .cloned()
                    .unwrap_or_else(|| SynTy::Struct(name)),
            }
        }
        syn::Type::Tuple(t) => SynTy::Tuple(t.elems.iter().map(|e| syn_ty(e, aliases)).collect()),
        syn::Type::Array(a) => SynTy::Array(Box::new(syn_ty(&a.elem, aliases))),
        syn::Type::Slice(s) => SynTy::Array(Box::new(syn_ty(&s.elem, aliases))),
        syn::Type::Reference(r) => syn_ty(&r.elem, aliases),
        syn::Type::Paren(p) => syn_ty(&p.elem, aliases),
        syn::Type::Group(g) => syn_ty(&g.elem, aliases),
        _ => SynTy::Other,
    }
}

pub(crate) type FnSig = (Vec<Option<SynTy>>, Option<SynTy>);

/// Collected syntactic type facts for one source file.
#[derive(Default)]
pub(crate) struct FloatFacts {
    pub(crate) aliases: HashMap<String, SynTy>,
    pub(crate) struct_fields: HashMap<(String, String), SynTy>,
    pub(crate) fn_sigs: HashMap<String, FnSig>,
}

pub(crate) fn collect_float_facts(file: &syn::File, blackbox: &HashSet<String>) -> FloatFacts {
    // Pass 1: type aliases (may alias float/int/tuple).
    struct Aliases(HashMap<String, SynTy>);
    impl<'ast> Visit<'ast> for Aliases {
        fn visit_item_type(&mut self, node: &'ast syn::ItemType) {
            let ty = syn_ty(&node.ty, &self.0);
            self.0.insert(node.ident.to_string(), ty);
            visit::visit_item_type(self, node);
        }
    }
    let mut aliases = Aliases(HashMap::new());
    aliases.visit_file(file);

    struct Collect<'a> {
        blackbox: &'a HashSet<String>,
        facts: FloatFacts,
        ambiguous: HashSet<String>,
        impl_stack: Vec<String>,
    }
    impl Collect<'_> {
        fn add_sig(&mut self, name: String, sig: &syn::Signature) {
            let args: Vec<Option<SynTy>> = sig
                .inputs
                .iter()
                .filter_map(|input| match input {
                    syn::FnArg::Typed(pt) => Some(Some(syn_ty(&pt.ty, &self.facts.aliases))),
                    syn::FnArg::Receiver(_) => None,
                })
                .collect();
            let ret = match &sig.output {
                syn::ReturnType::Type(_, ty) => Some(syn_ty(ty, &self.facts.aliases)),
                syn::ReturnType::Default => None,
            };
            let entry = (args, ret);
            match self.facts.fn_sigs.get(&name) {
                Some(existing) if *existing != entry => {
                    self.facts.fn_sigs.remove(&name);
                    self.ambiguous.insert(name);
                }
                _ => {
                    if !self.ambiguous.contains(&name) {
                        self.facts.fn_sigs.insert(name, entry);
                    }
                }
            }
        }
    }
    impl<'ast> Visit<'ast> for Collect<'_> {
        fn visit_item_struct(&mut self, node: &'ast syn::ItemStruct) {
            if !self.blackbox.contains(&node.ident.to_string()) {
                if let syn::Fields::Named(fields) = &node.fields {
                    for field in &fields.named {
                        if let Some(ident) = &field.ident {
                            self.facts.struct_fields.insert(
                                (node.ident.to_string(), ident.to_string()),
                                syn_ty(&field.ty, &self.facts.aliases),
                            );
                        }
                    }
                }
            }
            visit::visit_item_struct(self, node);
        }
        fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
            let head = crate::transform::type_head(&node.self_ty).unwrap_or_default();
            self.impl_stack.push(head);
            visit::visit_item_impl(self, node);
            self.impl_stack.pop();
        }
        fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
            let owner = self.impl_stack.last().cloned().unwrap_or_default();
            if !self.blackbox.contains(&owner) {
                self.add_sig(node.sig.ident.to_string(), &node.sig);
            }
            visit::visit_impl_item_fn(self, node);
        }
        fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
            self.add_sig(node.sig.ident.to_string(), &node.sig);
            visit::visit_item_fn(self, node);
        }
        fn visit_trait_item_fn(&mut self, node: &'ast syn::TraitItemFn) {
            self.add_sig(node.sig.ident.to_string(), &node.sig);
            visit::visit_trait_item_fn(self, node);
        }
    }
    let mut collect = Collect {
        blackbox,
        facts: FloatFacts {
            aliases: aliases.0,
            ..Default::default()
        },
        ambiguous: HashSet::new(),
        impl_stack: Vec::new(),
    };
    collect.visit_file(file);
    collect.facts
}

/// Parse `#[latency(N, pipelined|multicycle)]`.
pub(crate) fn parse_latency_attr(
    attrs: &[syn::Attribute],
) -> Option<Result<(u32, Throughput), String>> {
    let attr = attrs.iter().find(|a| a.path().is_ident("latency"))?;
    let toks = match &attr.meta {
        syn::Meta::List(list) => list.tokens.to_string(),
        _ => return Some(Err("latency attribute has no (N, kind) list".to_string())),
    };
    let parts: Vec<&str> = toks.split(',').map(|p| p.trim()).collect();
    let cycles: u32 = match parts.first().and_then(|p| p.parse().ok()) {
        Some(n) => n,
        None => return Some(Err(format!("cannot parse latency cycles from `{toks}`"))),
    };
    let tp = match parts.get(1).copied() {
        Some("pipelined") => Throughput::Pipelined,
        Some("multicycle") => Throughput::Multicycle,
        other => {
            return Some(Err(format!(
                "cannot parse latency throughput {other:?} from `{toks}`"
            )))
        }
    };
    Some(Ok((cycles, tp)))
}

/// `f32::NAN`-style associated constants -> bit pattern.
pub(crate) fn float_const_bits(fty: FTy, name: &str) -> Option<u64> {
    macro_rules! c32 {
        ($v:expr) => {
            Some($v.to_bits() as u64)
        };
    }
    macro_rules! c64 {
        ($v:expr) => {
            Some($v.to_bits())
        };
    }
    match (fty, name) {
        (FTy::F32, "NAN") => c32!(f32::NAN),
        (FTy::F32, "INFINITY") => c32!(f32::INFINITY),
        (FTy::F32, "NEG_INFINITY") => c32!(f32::NEG_INFINITY),
        (FTy::F32, "MIN") => c32!(f32::MIN),
        (FTy::F32, "MAX") => c32!(f32::MAX),
        (FTy::F32, "MIN_POSITIVE") => c32!(f32::MIN_POSITIVE),
        (FTy::F32, "EPSILON") => c32!(f32::EPSILON),
        (FTy::F32, "PI") => c32!(std::f32::consts::PI),
        (FTy::F32, "TAU") => c32!(std::f32::consts::TAU),
        (FTy::F32, "E") => c32!(std::f32::consts::E),
        (FTy::F64, "NAN") => c64!(f64::NAN),
        (FTy::F64, "INFINITY") => c64!(f64::INFINITY),
        (FTy::F64, "NEG_INFINITY") => c64!(f64::NEG_INFINITY),
        (FTy::F64, "MIN") => c64!(f64::MIN),
        (FTy::F64, "MAX") => c64!(f64::MAX),
        (FTy::F64, "MIN_POSITIVE") => c64!(f64::MIN_POSITIVE),
        (FTy::F64, "EPSILON") => c64!(f64::EPSILON),
        (FTy::F64, "PI") => c64!(std::f64::consts::PI),
        (FTy::F64, "TAU") => c64!(std::f64::consts::TAU),
        (FTy::F64, "E") => c64!(std::f64::consts::E),
        _ => None,
    }
}

/// Bits pattern as a state-default-legal expression: the
/// purity rule allows value construction and arithmetic in
/// `#[state(default = ..)]`, not calls, so a nonzero pattern
/// is built from `Bits::<W>::ONES` shifts/ors.
pub(crate) fn const_bits_expr(fty: FTy, bits: u64) -> syn::Expr {
    let w = fty.width();
    let w_lit = syn::LitInt::new(&w.to_string(), proc_macro2::Span::call_site());
    if bits == 0 {
        return syn::parse_quote!(Bits::<#w_lit>::ZERO);
    }
    let mask = if w == 64 { u64::MAX } else { (1u64 << w) - 1 };
    if bits & mask == mask {
        return syn::parse_quote!(Bits::<#w_lit>::ONES);
    }
    let shift = syn::LitInt::new(&(w - 1).to_string(), proc_macro2::Span::call_site());
    let mut terms: Vec<syn::Expr> = Vec::new();
    for i in 0..w {
        if bits >> i & 1 == 1 {
            let i_lit = syn::LitInt::new(&i.to_string(), proc_macro2::Span::call_site());
            terms.push(syn::parse_quote!(
                (Bits::<#w_lit>::ONES >> #shift << #i_lit)
            ));
        }
    }
    let mut expr = terms.remove(0);
    for term in terms {
        expr = syn::parse_quote!(#expr | #term);
    }
    expr
}

pub(crate) fn bits_lit_expr(fty: FTy, bits: u64) -> syn::Expr {
    let lit = syn::LitInt::new(&format!("{bits:#x}u64"), proc_macro2::Span::call_site());
    match fty {
        FTy::F32 => syn::parse_quote!(Bits::<32>::from_u64(#lit)),
        FTy::F64 => syn::parse_quote!(Bits::<64>::from_u64(#lit)),
    }
}

/// What float rewrite (if any) an expression needs, captured
/// from the original (pre-visit) children.
#[derive(Clone, Debug)]
pub(crate) enum FloatRewrite {
    None,
    Binary {
        op: &'static str,
        fty: FTy,
        compound: bool,
    },
    Compare {
        op: &'static str,
        fty: FTy,
    },
    Neg {
        fty: FTy,
    },
    CastFloatToFloat {
        from: FTy,
        to: FTy,
    },
    CastIntToFloat {
        from: IntTy,
        to: FTy,
    },
    CastFloatToInt {
        from: FTy,
        to: IntTy,
    },
    Method {
        name: String,
        fty: FTy,
    },
    AssocCall {
        name: String,
        fty: FTy,
    },
    Literal {
        fty: FTy,
        bits: u64,
        defaulted: bool,
        text: String,
    },
    Const {
        fty: FTy,
        bits: u64,
        text: String,
    },
}

const FLOAT_METHODS: &[&str] = &[
    "sqrt",
    "abs",
    "min",
    "max",
    "is_nan",
    "is_infinite",
    "is_finite",
    "to_bits",
];
/// Methods that only exist on floats (an untracked receiver
/// is assumed float, ledgered). `abs`/`min`/`max` also exist
/// on integers, so they require a tracked float receiver.
const FLOAT_ONLY_METHODS: &[&str] = &["sqrt", "is_nan", "is_infinite", "is_finite", "to_bits"];

impl Transformer {
    pub(crate) fn lookup_var(&self, name: &str) -> Option<SynTy> {
        self.scopes.iter().rev().find_map(|s| s.get(name).cloned())
    }

    pub(crate) fn bind_var(&mut self, name: String, ty: SynTy) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name, ty);
        }
    }

    pub(crate) fn register_pat(&mut self, pat: &syn::Pat, ty: Option<&SynTy>) {
        match pat {
            syn::Pat::Ident(id) => {
                if let Some(ty) = ty {
                    self.bind_var(id.ident.to_string(), ty.clone());
                }
                if let Some((_, sub)) = &id.subpat {
                    self.register_pat(sub, ty);
                }
            }
            syn::Pat::Tuple(t) => {
                let elems = match ty {
                    Some(SynTy::Tuple(elems)) => Some(elems.clone()),
                    _ => None,
                };
                for (i, elem) in t.elems.iter().enumerate() {
                    self.register_pat(elem, elems.as_ref().and_then(|e| e.get(i)));
                }
            }
            syn::Pat::TupleStruct(t) => {
                // Variant payload types are not tracked; the
                // float-only-operation assumption covers uses.
                for elem in &t.elems {
                    self.register_pat(elem, None);
                }
            }
            syn::Pat::Struct(s) => {
                let owner = s.path.segments.last().map(|seg| seg.ident.to_string());
                for field in &s.fields {
                    let member = match &field.member {
                        syn::Member::Named(ident) => Some(ident.to_string()),
                        syn::Member::Unnamed(_) => None,
                    };
                    let field_ty = match (&owner, &member) {
                        (Some(o), Some(m)) => self
                            .float_facts
                            .struct_fields
                            .get(&(o.clone(), m.clone()))
                            .cloned(),
                        _ => None,
                    };
                    self.register_pat(&field.pat, field_ty.as_ref());
                }
            }
            syn::Pat::Slice(s) => {
                let elem = match ty {
                    Some(SynTy::Array(elem)) => Some((**elem).clone()),
                    _ => None,
                };
                for pat in &s.elems {
                    self.register_pat(pat, elem.as_ref());
                }
            }
            syn::Pat::Type(t) => {
                // Prefer the caller's type: the annotation may
                // already have been rewritten (f32 -> Bits<32>).
                let annot = match ty {
                    Some(ty) => ty.clone(),
                    None => syn_ty(&t.ty, &self.float_facts.aliases),
                };
                self.register_pat(&t.pat, Some(&annot));
            }
            syn::Pat::Reference(r) => self.register_pat(&r.pat, ty),
            syn::Pat::Paren(p) => self.register_pat(&p.pat, ty),
            syn::Pat::Or(o) => {
                if let Some(first) = o.cases.first() {
                    self.register_pat(first, ty);
                }
            }
            _ => {}
        }
    }

    /// Syntactic type inference. Unsuffixed float literals
    /// infer as `f64` (the Rust default); context capture
    /// overrides that where a tracked type says otherwise.
    pub(crate) fn infer(&self, expr: &syn::Expr) -> Option<SynTy> {
        match expr {
            syn::Expr::Paren(p) => self.infer(&p.expr),
            syn::Expr::Group(g) => self.infer(&g.expr),
            syn::Expr::Reference(r) => self.infer(&r.expr),
            syn::Expr::Path(p) => {
                let segs: Vec<String> = p
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect();
                if segs.len() == 1 {
                    return self.lookup_var(&segs[0]);
                }
                // f32::NAN, core::f64::consts::PI, ...
                for (i, seg) in segs.iter().enumerate() {
                    if let Some(fty) = FTy::from_name(seg) {
                        if float_const_bits(fty, segs.last().unwrap()).is_some()
                            && i + 1 < segs.len()
                        {
                            return Some(SynTy::Float(fty));
                        }
                    }
                }
                None
            }
            syn::Expr::Field(f) => {
                let base = self.infer(&f.base);
                match (&f.member, &base) {
                    (syn::Member::Named(ident), Some(SynTy::Struct(owner))) => self
                        .float_facts
                        .struct_fields
                        .get(&(owner.clone(), ident.to_string()))
                        .cloned(),
                    (syn::Member::Named(ident), None) if matches!(&*f.base, syn::Expr::Path(p) if p.path.is_ident("self")) =>
                    {
                        let owner = self.impl_stack.last()?;
                        self.float_facts
                            .struct_fields
                            .get(&(owner.clone(), ident.to_string()))
                            .cloned()
                    }
                    (syn::Member::Unnamed(idx), Some(SynTy::Tuple(elems))) => {
                        elems.get(idx.index as usize).cloned()
                    }
                    _ => None,
                }
            }
            syn::Expr::Index(idx) => match self.infer(&idx.expr) {
                Some(SynTy::Array(elem)) => Some(*elem),
                _ => None,
            },
            syn::Expr::Lit(lit) => match &lit.lit {
                syn::Lit::Float(f) => {
                    Some(SynTy::Float(FTy::from_name(f.suffix()).unwrap_or(FTy::F64)))
                }
                syn::Lit::Int(i) => IntTy::from_name(i.suffix()).map(SynTy::Int),
                syn::Lit::Bool(_) => Some(SynTy::Bool),
                _ => None,
            },
            syn::Expr::Binary(b) => {
                use syn::BinOp::*;
                match b.op {
                    Add(_) | Sub(_) | Mul(_) | Div(_) | Rem(_) => {
                        let l = self.infer(&b.left);
                        let r = self.infer(&b.right);
                        match (l, r) {
                            (Some(SynTy::Float(f)), _) => Some(SynTy::Float(f)),
                            (_, Some(SynTy::Float(f))) => Some(SynTy::Float(f)),
                            (Some(SynTy::Int(i)), _) => Some(SynTy::Int(i)),
                            (_, Some(SynTy::Int(i))) => Some(SynTy::Int(i)),
                            _ => None,
                        }
                    }
                    Eq(_) | Ne(_) | Lt(_) | Le(_) | Gt(_) | Ge(_) | And(_) | Or(_) => {
                        Some(SynTy::Bool)
                    }
                    AddAssign(_) | SubAssign(_) | MulAssign(_) | DivAssign(_) | RemAssign(_) => {
                        self.infer(&b.left)
                    }
                    _ => None,
                }
            }
            syn::Expr::Unary(u) => match u.op {
                syn::UnOp::Neg(_) | syn::UnOp::Deref(_) => self.infer(&u.expr),
                syn::UnOp::Not(_) => Some(SynTy::Bool),
                _ => None,
            },
            syn::Expr::Cast(c) => Some(syn_ty(&c.ty, &self.float_facts.aliases)),
            syn::Expr::MethodCall(call) => {
                let name = call.method.to_string();
                let recv = self.infer(&call.receiver);
                match name.as_str() {
                    "sqrt" | "abs" | "min" | "max" | "clone" => recv,
                    "is_nan" | "is_infinite" | "is_finite" => Some(SynTy::Bool),
                    "to_bits" => match recv {
                        Some(SynTy::Float(FTy::F32)) => Some(SynTy::Int(IntTy::U32)),
                        _ => Some(SynTy::Int(IntTy::U64)),
                    },
                    "len" | "count" | "capacity" => Some(SynTy::Int(IntTy::Usize)),
                    _ => self
                        .float_facts
                        .fn_sigs
                        .get(&name)
                        .and_then(|(_, ret)| ret.clone()),
                }
            }
            syn::Expr::Call(call) => {
                if let syn::Expr::Path(p) = &*call.func {
                    let segs: Vec<String> = p
                        .path
                        .segments
                        .iter()
                        .map(|s| s.ident.to_string())
                        .collect();
                    if segs.len() >= 2 {
                        if let Some(fty) = FTy::from_name(&segs[segs.len() - 2]) {
                            return match segs.last().unwrap().as_str() {
                                "from_bits" | "min" | "max" | "sqrt" | "abs" | "default" => {
                                    Some(SynTy::Float(fty))
                                }
                                "is_nan" | "is_infinite" | "is_finite" => Some(SynTy::Bool),
                                "to_bits" => Some(SynTy::Int(match fty {
                                    FTy::F32 => IntTy::U32,
                                    FTy::F64 => IntTy::U64,
                                })),
                                _ => None,
                            };
                        }
                    }
                    if let Some(last) = segs.last() {
                        if let Some((_, ret)) = self.float_facts.fn_sigs.get(last) {
                            return ret.clone();
                        }
                        // Tuple-struct / struct constructor.
                        return Some(SynTy::Struct(last.clone()));
                    }
                }
                None
            }
            syn::Expr::Struct(s) => s
                .path
                .segments
                .last()
                .map(|seg| SynTy::Struct(seg.ident.to_string())),
            syn::Expr::Tuple(t) => Some(SynTy::Tuple(
                t.elems
                    .iter()
                    .map(|e| self.infer(e).unwrap_or(SynTy::Other))
                    .collect(),
            )),
            syn::Expr::Array(a) => a
                .elems
                .first()
                .and_then(|e| self.infer(e))
                .map(|e| SynTy::Array(Box::new(e))),
            syn::Expr::Repeat(r) => self.infer(&r.expr).map(|e| SynTy::Array(Box::new(e))),
            syn::Expr::If(i) => self
                .infer_block_tail(&i.then_branch)
                .or_else(|| i.else_branch.as_ref().and_then(|(_, e)| self.infer(e))),
            syn::Expr::Match(m) => m.arms.iter().find_map(|arm| self.infer(&arm.body)),
            syn::Expr::Block(b) => self.infer_block_tail(&b.block),
            syn::Expr::Assign(a) => self.infer(&a.left),
            syn::Expr::Try(t) => self.infer(&t.expr),
            syn::Expr::Await(a) => self.infer(&a.base),
            _ => None,
        }
    }

    fn infer_block_tail(&self, block: &syn::Block) -> Option<SynTy> {
        match block.stmts.last() {
            Some(syn::Stmt::Expr(expr, None)) => self.infer(expr),
            _ => None,
        }
    }

    pub(crate) fn infer_float(&self, expr: &syn::Expr) -> Option<FTy> {
        self.infer(expr).and_then(|t| t.float())
    }

    fn is_float_lit(expr: &syn::Expr) -> bool {
        match expr {
            syn::Expr::Lit(lit) => matches!(lit.lit, syn::Lit::Float(_)),
            syn::Expr::Paren(p) => Self::is_float_lit(&p.expr),
            syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Neg(_)) => Self::is_float_lit(&u.expr),
            _ => false,
        }
    }

    /// Float type of a binary operation: prefer the tracked
    /// (non-literal) side; an unsuffixed literal takes the
    /// other side's width, as Rust inference would.
    fn binary_float_ty(&self, left: &syn::Expr, right: &syn::Expr) -> Option<FTy> {
        let l = self.infer_float(left);
        let r = self.infer_float(right);
        match (l, r) {
            (Some(f), Some(_)) => {
                if Self::is_float_lit(left) && !Self::is_float_lit(right) {
                    r
                } else {
                    Some(f)
                }
            }
            (Some(f), None) => Some(f),
            (None, Some(f)) => Some(f),
            (None, None) => None,
        }
    }

    /// Constant-fold a float literal/const expression (for
    /// attribute defaults, where helper calls are illegal):
    /// literals, associated constants, unary neg, and
    /// arithmetic over folded operands.
    fn const_float_eval(&self, expr: &syn::Expr) -> Option<(FTy, u64)> {
        match expr {
            syn::Expr::Paren(p) => self.const_float_eval(&p.expr),
            syn::Expr::Lit(lit) => match &lit.lit {
                syn::Lit::Float(f) => {
                    let fty = FTy::from_name(f.suffix()).unwrap_or(FTy::F64);
                    let digits = f.base10_digits().replace('_', "");
                    let bits = match fty {
                        FTy::F32 => digits.parse::<f32>().ok()?.to_bits() as u64,
                        FTy::F64 => digits.parse::<f64>().ok()?.to_bits(),
                    };
                    Some((fty, bits))
                }
                _ => None,
            },
            syn::Expr::Path(p) => {
                let segs: Vec<String> = p
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect();
                if segs.len() >= 2 {
                    for seg in &segs[..segs.len() - 1] {
                        if let Some(fty) = FTy::from_name(seg) {
                            if let Some(bits) = float_const_bits(fty, segs.last().unwrap()) {
                                return Some((fty, bits));
                            }
                        }
                    }
                }
                None
            }
            syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Neg(_)) => {
                let (fty, bits) = self.const_float_eval(&u.expr)?;
                Some((fty, bits ^ (1u64 << (fty.width() - 1))))
            }
            syn::Expr::Binary(b) => {
                use syn::BinOp::*;
                let (fty, lb) = self.const_float_eval(&b.left)?;
                let (rfty, rb) = self.const_float_eval(&b.right)?;
                if fty != rfty {
                    return None;
                }
                let bits = match (fty, b.op) {
                    (FTy::F32, Add(_)) => {
                        (f32::from_bits(lb as u32) + f32::from_bits(rb as u32)).to_bits() as u64
                    }
                    (FTy::F32, Sub(_)) => {
                        (f32::from_bits(lb as u32) - f32::from_bits(rb as u32)).to_bits() as u64
                    }
                    (FTy::F32, Mul(_)) => {
                        (f32::from_bits(lb as u32) * f32::from_bits(rb as u32)).to_bits() as u64
                    }
                    (FTy::F32, Div(_)) => {
                        (f32::from_bits(lb as u32) / f32::from_bits(rb as u32)).to_bits() as u64
                    }
                    (FTy::F64, Add(_)) => (f64::from_bits(lb) + f64::from_bits(rb)).to_bits(),
                    (FTy::F64, Sub(_)) => (f64::from_bits(lb) - f64::from_bits(rb)).to_bits(),
                    (FTy::F64, Mul(_)) => (f64::from_bits(lb) * f64::from_bits(rb)).to_bits(),
                    (FTy::F64, Div(_)) => (f64::from_bits(lb) / f64::from_bits(rb)).to_bits(),
                    _ => return None,
                };
                Some((fty, bits))
            }
            _ => None,
        }
    }

    /// Capture the float rewrite for an expression from its
    /// original children. Errors are recorded for unsupported
    /// float constructs; `expected` is the annotated context
    /// type, when known.
    pub(crate) fn capture_float(
        &mut self,
        node: &syn::Expr,
        expected: &Option<SynTy>,
    ) -> FloatRewrite {
        use syn::BinOp::*;
        if self.in_attribute {
            if let Some((fty, bits)) = self.const_float_eval(node) {
                // Width from context when the folded value is
                // an unsuffixed literal expression: re-fold at
                // the expected width if it differs.
                let fty = expected.as_ref().and_then(|t| t.float()).unwrap_or(fty);
                let bits = if fty == FTy::F32 && bits > u32::MAX as u64 {
                    (f64::from_bits(bits) as f32).to_bits() as u64
                } else if fty == FTy::F64 && self.infer_float(node) == Some(FTy::F32) {
                    (f32::from_bits(bits as u32) as f64).to_bits()
                } else {
                    bits
                };
                return FloatRewrite::Literal {
                    fty,
                    bits,
                    defaulted: false,
                    text: "constant float expression".to_string(),
                };
            }
        }
        match node {
            syn::Expr::Binary(b) => {
                let (op, compound, compare): (Option<&'static str>, bool, bool) = match b.op {
                    Add(_) => (Some("add"), false, false),
                    Sub(_) => (Some("sub"), false, false),
                    Mul(_) => (Some("mul"), false, false),
                    Div(_) => (Some("div"), false, false),
                    AddAssign(_) => (Some("add"), true, false),
                    SubAssign(_) => (Some("sub"), true, false),
                    MulAssign(_) => (Some("mul"), true, false),
                    DivAssign(_) => (Some("div"), true, false),
                    Eq(_) => (Some("eq"), false, true),
                    Ne(_) => (Some("ne"), false, true),
                    Lt(_) => (Some("lt"), false, true),
                    Le(_) => (Some("le"), false, true),
                    Gt(_) => (Some("gt"), false, true),
                    Ge(_) => (Some("ge"), false, true),
                    Rem(_) | RemAssign(_) => {
                        if self.binary_float_ty(&b.left, &b.right).is_some() {
                            self.error(
                                "FloatRemUnsupported",
                                syn::spanned::Spanned::span(&b.op),
                                "float `%` (remainder) has no stdlib helper; \
                                     spell it via trunc/div explicitly or use a \
                                     blackbox"
                                    .to_string(),
                            );
                        }
                        (None, false, false)
                    }
                    _ => (None, false, false),
                };
                let Some(op) = op else {
                    return FloatRewrite::None;
                };
                let Some(fty) = self.binary_float_ty(&b.left, &b.right) else {
                    return FloatRewrite::None;
                };
                if compare {
                    FloatRewrite::Compare { op, fty }
                } else {
                    FloatRewrite::Binary { op, fty, compound }
                }
            }
            syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Neg(_)) => {
                match self.infer_float(&u.expr) {
                    Some(fty) => FloatRewrite::Neg { fty },
                    None => FloatRewrite::None,
                }
            }
            syn::Expr::Cast(cast) => {
                let span = syn::spanned::Spanned::span(&*cast.ty);
                let target = syn_ty(&cast.ty, &self.float_facts.aliases);
                let source_float = self.infer_float(&cast.expr);
                match (source_float, &target) {
                    (Some(from), SynTy::Float(to)) => {
                        FloatRewrite::CastFloatToFloat { from, to: *to }
                    }
                    (Some(from), SynTy::Int(to)) => {
                        if to.helper().is_none() {
                            self.error(
                                "FloatCastUnsupported",
                                span,
                                format!(
                                    "float -> {} cast: no 128-bit fcvt helper; \
                                     convert via i64/u64 and widen",
                                    to.name()
                                ),
                            );
                            FloatRewrite::None
                        } else {
                            FloatRewrite::CastFloatToInt { from, to: *to }
                        }
                    }
                    (Some(_), _) => {
                        self.error(
                            "FloatCastUnsupported",
                            span,
                            "float cast to a non-numeric type has no synth \
                             equivalent"
                                .to_string(),
                        );
                        FloatRewrite::None
                    }
                    (None, SynTy::Float(to)) => {
                        let from = match self.infer(&cast.expr) {
                            Some(SynTy::Int(i)) => Some(i),
                            _ if matches!(&*cast.expr, syn::Expr::Lit(l) if matches!(l.lit, syn::Lit::Int(_))) => {
                                Some(IntTy::I32)
                            }
                            _ => None,
                        };
                        match from {
                            Some(from) if from.helper().is_some() => {
                                FloatRewrite::CastIntToFloat { from, to: *to }
                            }
                            Some(from) => {
                                self.error(
                                    "FloatCastUnsupported",
                                    span,
                                    format!(
                                        "{} -> float cast: no 128-bit fcvt \
                                         helper; narrow via i64/u64 first",
                                        from.name()
                                    ),
                                );
                                FloatRewrite::None
                            }
                            None => {
                                self.error(
                                    "FloatCastSourceUnknown",
                                    span,
                                    "cast to float from a value whose integer \
                                     type is not syntactically tracked; \
                                     annotate the source binding so the fcvt \
                                     width is known"
                                        .to_string(),
                                );
                                FloatRewrite::None
                            }
                        }
                    }
                    _ => FloatRewrite::None,
                }
            }
            syn::Expr::MethodCall(call) => {
                let name = call.method.to_string();
                let recv_float = self.infer_float(&call.receiver);
                if FLOAT_METHODS.contains(&name.as_str()) {
                    let arity_ok = match name.as_str() {
                        "min" | "max" => call.args.len() == 1,
                        _ => call.args.is_empty(),
                    };
                    if !arity_ok {
                        self.error(
                            "FloatMethodUnsupported",
                            call.method.span(),
                            format!("float method `{name}` with unexpected arity"),
                        );
                        return FloatRewrite::None;
                    }
                    match recv_float {
                        Some(fty) => FloatRewrite::Method { name, fty },
                        None if FLOAT_ONLY_METHODS.contains(&name.as_str()) => {
                            let fty = expected
                                .as_ref()
                                .and_then(|t| t.float())
                                .unwrap_or(FTy::F64);
                            self.report.obligation(
                                "float-type-assumed",
                                self.loc(call.method.span()),
                                format!(
                                    "`{name}` receiver type not syntactically \
                                     tracked; assumed {} (annotate the binding \
                                     to pin the width)",
                                    fty.name()
                                ),
                                None,
                            );
                            FloatRewrite::Method { name, fty }
                        }
                        None => FloatRewrite::None,
                    }
                } else if recv_float.is_some() && name != "clone" {
                    self.error(
                        "FloatMethodUnsupported",
                        call.method.span(),
                        format!(
                            "float method `{name}` has no stdlib helper in the \
                             float phase (supported: {}); spell it from the \
                             supported ops or use a blackbox",
                            FLOAT_METHODS.join(", ")
                        ),
                    );
                    FloatRewrite::None
                } else {
                    FloatRewrite::None
                }
            }
            syn::Expr::Call(call) => {
                if let syn::Expr::Path(p) = &*call.func {
                    let segs: Vec<String> = p
                        .path
                        .segments
                        .iter()
                        .map(|s| s.ident.to_string())
                        .collect();
                    if segs.len() >= 2 {
                        if let Some(fty) = FTy::from_name(&segs[segs.len() - 2]) {
                            let name = segs.last().unwrap().clone();
                            if ["from_bits", "min", "max", "sqrt", "abs", "default"]
                                .contains(&name.as_str())
                            {
                                return FloatRewrite::AssocCall { name, fty };
                            }
                            self.error(
                                "FloatAssocUnsupported",
                                p.path.segments.last().unwrap().ident.span(),
                                format!(
                                    "{}::{name} has no stdlib helper in the \
                                     float phase",
                                    fty.name()
                                ),
                            );
                        }
                    }
                }
                FloatRewrite::None
            }
            syn::Expr::Lit(lit) => {
                if let syn::Lit::Float(f) = &lit.lit {
                    let suffix = FTy::from_name(f.suffix());
                    let expected_fty = expected.as_ref().and_then(|t| t.float());
                    let (fty, defaulted) = match (suffix, expected_fty) {
                        (Some(s), _) => (s, false),
                        (None, Some(e)) => (e, false),
                        (None, None) => (FTy::F64, true),
                    };
                    let digits = f.base10_digits().replace('_', "");
                    let bits = match fty {
                        FTy::F32 => digits
                            .parse::<f32>()
                            .map(|v| v.to_bits() as u64)
                            .unwrap_or(0x7fc0_0000),
                        FTy::F64 => digits
                            .parse::<f64>()
                            .map(|v| v.to_bits())
                            .unwrap_or(0x7ff8_0000_0000_0000),
                    };
                    FloatRewrite::Literal {
                        fty,
                        bits,
                        defaulted,
                        text: f.to_token_stream_text(),
                    }
                } else {
                    FloatRewrite::None
                }
            }
            syn::Expr::Path(p) => {
                let segs: Vec<String> = p
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect();
                if segs.len() >= 2 {
                    for seg in &segs[..segs.len() - 1] {
                        if let Some(fty) = FTy::from_name(seg) {
                            if let Some(bits) = float_const_bits(fty, segs.last().unwrap()) {
                                return FloatRewrite::Const {
                                    fty,
                                    bits,
                                    text: segs.join("::"),
                                };
                            }
                        }
                    }
                }
                FloatRewrite::None
            }
            _ => FloatRewrite::None,
        }
    }

    /// Resolve a float op through the registry and return the
    /// implementation path to emit for the (combinational)
    /// body. Inside a `#[latency]` method, arithmetic ops
    /// additionally resolve at the annotated
    /// `(latency, throughput)` contract: an exact unit entry
    /// (FpDivSqrtCL) or the opt-in comb+delay fallback, else
    /// a named no-match error. The body itself is always
    /// rewritten combinationally, so simulation stays exact.
    pub(crate) fn resolve_float_op(
        &mut self,
        op: &str,
        types: &[&str],
        span: proc_macro2::Span,
        site: &str,
    ) -> Option<syn::Path> {
        self.saw_float = true;
        let loc = self.loc(span);
        if let Some(Some((cycles, throughput))) = self.latency_stack.last().copied() {
            let base_op = op.rsplit('_').next().unwrap_or(op);
            if ["add", "sub", "mul", "div", "sqrt"].contains(&base_op) {
                let request = SubstitutionRequest {
                    key: RegistryKey::new(op, types, Latency::Cycles(cycles), throughput),
                    site: format!("{site} at #[latency({cycles}, {throughput})]"),
                };
                if let Err(e) = self.config.registry.resolve_into(
                    &request,
                    self.config.allow_comb_delay_fallback,
                    loc.clone(),
                    &mut self.report,
                ) {
                    self.errors.push(e);
                }
            }
        }
        let request = SubstitutionRequest {
            key: RegistryKey::combinational(op, types),
            site: site.to_string(),
        };
        match self
            .config
            .registry
            .resolve_into(&request, false, loc, &mut self.report)
        {
            Ok(resolution) => {
                let imp = resolution.entry().implementation.clone();
                match syn::parse_str::<syn::Path>(&imp) {
                    Ok(path) => Some(path),
                    Err(_) => {
                        self.error(
                            "RegistryImplementationNotPath",
                            span,
                            format!(
                                "registry implementation `{imp}` for {op} is \
                                 not an emittable path"
                            ),
                        );
                        None
                    }
                }
            }
            Err(e) => {
                self.errors.push(e);
                None
            }
        }
    }

    /// Apply a captured float rewrite to the visited node.
    /// Returns true when the node was rewritten.
    pub(crate) fn apply_float(&mut self, node: &mut syn::Expr, rewrite: &FloatRewrite) -> bool {
        match rewrite {
            FloatRewrite::None => false,
            FloatRewrite::Binary { op, fty, compound } => {
                let syn::Expr::Binary(b) = node else {
                    return false;
                };
                let span = syn::spanned::Spanned::span(&b.op);
                let reg_op = format!("{}_{op}", fty.name());
                let Some(path) = self.resolve_float_op(
                    &reg_op,
                    &[fty.name(), fty.name()],
                    span,
                    &format!("{} {op}", fty.name()),
                ) else {
                    return true;
                };
                let left = std::mem::replace(&mut *b.left, syn::parse_quote!(()));
                let right = std::mem::replace(&mut *b.right, syn::parse_quote!(()));
                self.report.site(
                    if *compound {
                        "float-compound-assign"
                    } else {
                        "float-arith"
                    },
                    self.loc(span),
                    format!(
                        "{} {op}{} -> {path} (rm=0 RNE, flags discarded)",
                        fty.name(),
                        if *compound { " (compound assign)" } else { "" },
                        path = path_to_string(&path),
                    ),
                );
                *node = if *compound {
                    let place = left.clone();
                    syn::parse_quote!(#place = #path(#left, #right, 0).0)
                } else {
                    syn::parse_quote!(#path(#left, #right, 0).0)
                };
                true
            }
            FloatRewrite::Compare { op, fty } => {
                let syn::Expr::Binary(b) = node else {
                    return false;
                };
                let span = syn::spanned::Spanned::span(&b.op);
                let helper = match *op {
                    "eq" | "ne" => "cmp_eq",
                    "lt" | "gt" => "cmp_lt",
                    _ => "cmp_le",
                };
                let reg_op = format!("{}_{helper}", fty.name());
                let Some(path) = self.resolve_float_op(
                    &reg_op,
                    &[fty.name(), fty.name()],
                    span,
                    &format!("{} compare {op}", fty.name()),
                ) else {
                    return true;
                };
                let left = std::mem::replace(&mut *b.left, syn::parse_quote!(()));
                let right = std::mem::replace(&mut *b.right, syn::parse_quote!(()));
                self.report.site(
                    "float-compare",
                    self.loc(span),
                    format!(
                        "{} {op} -> {}{} (NaN compares {}, flags discarded)",
                        fty.name(),
                        path_to_string(&path),
                        if matches!(*op, "gt" | "ge") {
                            " with operands swapped"
                        } else {
                            ""
                        },
                        if *op == "ne" { "true" } else { "false" },
                    ),
                );
                *node = match *op {
                    "ne" => syn::parse_quote!(!#path(#left, #right).0),
                    "gt" | "ge" => syn::parse_quote!(#path(#right, #left).0),
                    _ => syn::parse_quote!(#path(#left, #right).0),
                };
                true
            }
            FloatRewrite::Neg { fty } => {
                let syn::Expr::Unary(u) = node else {
                    return false;
                };
                let span = syn::spanned::Spanned::span(&u.op);
                let reg_op = format!("{}_neg", fty.name());
                let Some(path) = self.resolve_float_op(
                    &reg_op,
                    &[fty.name()],
                    span,
                    &format!("{} unary neg", fty.name()),
                ) else {
                    return true;
                };
                let inner = std::mem::replace(&mut *u.expr, syn::parse_quote!(()));
                let temp = self.fresh("fneg");
                self.report.site(
                    "float-neg",
                    self.loc(span),
                    format!(
                        "-{} -> {}(a, a) sign flip (NaN payload preserved)",
                        fty.name(),
                        path_to_string(&path)
                    ),
                );
                *node = syn::parse_quote!({
                    let #temp = #inner;
                    #path(#temp, #temp)
                });
                true
            }
            FloatRewrite::CastFloatToFloat { from, to } => {
                let syn::Expr::Cast(cast) = node else {
                    return false;
                };
                let span = syn::spanned::Spanned::span(&*cast.ty);
                let inner = std::mem::replace(&mut *cast.expr, syn::parse_quote!(()));
                if from == to {
                    self.report.site(
                        "float-cast",
                        self.loc(span),
                        format!("{} as {} identity cast dropped", from.name(), to.name()),
                    );
                    *node = inner;
                    return true;
                }
                let reg_op = format!("{}_to_{}", from.name(), to.name());
                let Some(path) = self.resolve_float_op(
                    &reg_op,
                    &[from.name()],
                    span,
                    &format!("{} as {} cast", from.name(), to.name()),
                ) else {
                    return true;
                };
                self.report.site(
                    "float-cast",
                    self.loc(span),
                    format!(
                        "{} as {} -> {} (NaN canonicalized, flags discarded)",
                        from.name(),
                        to.name(),
                        path_to_string(&path)
                    ),
                );
                // fcvt_d_s (widening) takes no rm; fcvt_s_d does.
                *node = if *from == FTy::F32 {
                    syn::parse_quote!(#path(#inner).0)
                } else {
                    syn::parse_quote!(#path(#inner, 0).0)
                };
                true
            }
            FloatRewrite::CastIntToFloat { from, to } => {
                let syn::Expr::Cast(cast) = node else {
                    return false;
                };
                let span = syn::spanned::Spanned::span(&*cast.ty);
                let (helper_w, helper_name) = from.helper().expect("checked at capture");
                let reg_op = format!("{helper_name}_to_{}", to.name());
                let Some(path) = self.resolve_float_op(
                    &reg_op,
                    &[helper_name],
                    span,
                    &format!("{} as {} cast", from.name(), to.name()),
                ) else {
                    return true;
                };
                let inner = std::mem::replace(&mut *cast.expr, syn::parse_quote!(()));
                self.report.site(
                    "float-cast",
                    self.loc(span),
                    format!(
                        "{} as {} -> {} via Bits<{helper_w}> pattern \
                         (rm=0 RNE, flags discarded)",
                        from.name(),
                        to.name(),
                        path_to_string(&path)
                    ),
                );
                let bits = format_ident!("Bits");
                let helper_w_lit =
                    syn::LitInt::new(&helper_w.to_string(), proc_macro2::Span::call_site());
                *node = syn::parse_quote!(
                    #path(#bits::<#helper_w_lit>::from_u64((#inner) as u64), 0).0
                );
                true
            }
            FloatRewrite::CastFloatToInt { from, to } => {
                let syn::Expr::Cast(cast) = node else {
                    return false;
                };
                let span = syn::spanned::Spanned::span(&*cast.ty);
                let (_helper_w, helper_name) = to.helper().expect("checked at capture");
                let reg_op = format!("{}_to_{helper_name}", from.name());
                let Some(path) = self.resolve_float_op(
                    &reg_op,
                    &[from.name()],
                    span,
                    &format!("{} as {} cast", from.name(), to.name()),
                ) else {
                    return true;
                };
                let inner = std::mem::replace(&mut *cast.expr, syn::parse_quote!(()));
                let temp = self.fresh("fcvt");
                let exp_mask = syn::LitInt::new(
                    &format!("{:#x}u64", from.exp_mask()),
                    proc_macro2::Span::call_site(),
                );
                let frac_mask = syn::LitInt::new(
                    &format!("{:#x}u64", from.frac_mask()),
                    proc_macro2::Span::call_site(),
                );
                // Helper result pattern -> helper-width integer.
                let raw: syn::Expr = match helper_name {
                    "i32" => syn::parse_quote!((#path(#temp, 1).0.to_u64() as u32) as i32),
                    "u32" => syn::parse_quote!(#path(#temp, 1).0.to_u64() as u32),
                    "i64" => syn::parse_quote!(#path(#temp, 1).0.to_u64() as i64),
                    _ => syn::parse_quote!(#path(#temp, 1).0.to_u64()),
                };
                // Narrow targets clamp after the helper, as
                // Rust saturating `as` does.
                let value: syn::Expr = if to.width() < 32 {
                    let v = self.fresh("fcvtv");
                    if to.signed() {
                        let (lo, hi) = match to {
                            IntTy::I8 => (-128i32, 127i32),
                            _ => (-32768, 32767),
                        };
                        let lo = syn::LitInt::new(&lo.to_string(), proc_macro2::Span::call_site());
                        let hi = syn::LitInt::new(&hi.to_string(), proc_macro2::Span::call_site());
                        let to_ident = format_ident!("{}", to.name());
                        syn::parse_quote!({
                            let #v = #raw;
                            if #v > #hi { #hi as #to_ident }
                            else if #v < #lo { #lo as #to_ident }
                            else { #v as #to_ident }
                        })
                    } else {
                        let hi = match to {
                            IntTy::U8 => 255u32,
                            _ => 65535,
                        };
                        let hi = syn::LitInt::new(&hi.to_string(), proc_macro2::Span::call_site());
                        let to_ident = format_ident!("{}", to.name());
                        syn::parse_quote!({
                            let #v = #raw;
                            if #v > #hi { #hi as #to_ident }
                            else { #v as #to_ident }
                        })
                    }
                } else if matches!(to, IntTy::Usize | IntTy::Isize) {
                    // Carrier domain: usize -> u64, isize -> i64.
                    raw
                } else {
                    raw
                };
                self.report.site(
                    "float-cast",
                    self.loc(span),
                    format!(
                        "{} as {} -> {} with Rust saturating wrapper \
                         (NaN -> 0, rm=1 RTZ truncation, saturate; \
                         flags discarded)",
                        from.name(),
                        to.name(),
                        path_to_string(&path)
                    ),
                );
                self.report.delta(format!(
                    "{} as {} cast at {}: Rust saturating semantics \
                     preserved by an explicit NaN check (NaN -> 0); \
                     delta vs raw RISC-V fcvt, which gives the \
                     largest positive value with NV on NaN — the \
                     wrapper overrides exactly that case; \
                     out-of-range saturation and truncation match",
                    from.name(),
                    to.name(),
                    self.loc(span)
                ));
                *node = syn::parse_quote!({
                    let #temp = #inner;
                    if (#temp.to_u64() & #exp_mask) == #exp_mask
                        && (#temp.to_u64() & #frac_mask) != 0
                    {
                        0
                    } else {
                        #value
                    }
                });
                true
            }
            FloatRewrite::Method { name, fty } => {
                let syn::Expr::MethodCall(call) = node else {
                    return false;
                };
                let span = call.method.span();
                let reg_op = format!("{}_{name}", fty.name());
                let types: &[&str] = if matches!(name.as_str(), "min" | "max") {
                    &[fty.name(), fty.name()]
                } else {
                    &[fty.name()]
                };
                // to_bits registers under f32_to_bits/f64_to_bits.
                let Some(path) = self.resolve_float_op(
                    &reg_op,
                    types,
                    span,
                    &format!("{}.{name}()", fty.name()),
                ) else {
                    return true;
                };
                let recv = std::mem::replace(&mut *call.receiver, syn::parse_quote!(()));
                let arg = call.args.first().cloned();
                self.report.site(
                    "float-method",
                    self.loc(span),
                    format!("{}.{name}() -> {}", fty.name(), path_to_string(&path)),
                );
                *node = match name.as_str() {
                    "sqrt" => syn::parse_quote!(#path(#recv, 0).0),
                    "abs" => {
                        let zero = bits_lit_expr(*fty, 0);
                        syn::parse_quote!(#path(#recv, #zero))
                    }
                    "min" | "max" => {
                        let arg = arg.expect("arity checked at capture");
                        syn::parse_quote!(#path(#recv, #arg).0)
                    }
                    "is_nan" => syn::parse_quote!((#path(#recv) & 0x300u32) != 0),
                    "is_infinite" => {
                        syn::parse_quote!((#path(#recv) & 0x81u32) != 0)
                    }
                    "is_finite" => {
                        syn::parse_quote!((#path(#recv) & 0x381u32) == 0)
                    }
                    "to_bits" => match fty {
                        // fmv_x_w sign-extends; mask to 32 bits.
                        FTy::F32 => {
                            syn::parse_quote!((#path(#recv) & 0xffff_ffffu64) as u32)
                        }
                        FTy::F64 => syn::parse_quote!(#path(#recv)),
                    },
                    _ => unreachable!("capture restricts methods"),
                };
                true
            }
            FloatRewrite::AssocCall { name, fty } => {
                let syn::Expr::Call(call) = node else {
                    return false;
                };
                let span = syn::spanned::Spanned::span(&*call.func);
                if name == "default" {
                    self.saw_float = true;
                    self.report.site(
                        "float-const",
                        self.loc(span),
                        format!("{}::default() -> Bits<{}> zero", fty.name(), fty.width()),
                    );
                    *node = bits_lit_expr(*fty, 0);
                    return true;
                }
                let reg_op = format!("{}_{name}", fty.name());
                let types: &[&str] = if matches!(name.as_str(), "min" | "max") {
                    &[fty.name(), fty.name()]
                } else {
                    &[fty.name()]
                };
                let Some(path) = self.resolve_float_op(
                    &reg_op,
                    types,
                    span,
                    &format!("{}::{name}()", fty.name()),
                ) else {
                    return true;
                };
                let args: Vec<syn::Expr> = call.args.iter().cloned().collect();
                self.report.site(
                    "float-method",
                    self.loc(span),
                    format!("{}::{name}() -> {}", fty.name(), path_to_string(&path)),
                );
                *node = match (name.as_str(), args.len()) {
                    ("from_bits", 1) => {
                        let arg = &args[0];
                        match fty {
                            // fmv_w_x takes the low 32 bits of u64.
                            FTy::F32 => syn::parse_quote!(#path((#arg) as u64)),
                            FTy::F64 => syn::parse_quote!(#path(#arg)),
                        }
                    }
                    ("sqrt", 1) => {
                        let arg = &args[0];
                        syn::parse_quote!(#path(#arg, 0).0)
                    }
                    ("abs", 1) => {
                        let arg = &args[0];
                        let zero = bits_lit_expr(*fty, 0);
                        syn::parse_quote!(#path(#arg, #zero))
                    }
                    ("min" | "max", 2) => {
                        let (a, b) = (&args[0], &args[1]);
                        syn::parse_quote!(#path(#a, #b).0)
                    }
                    _ => {
                        self.error(
                            "FloatAssocUnsupported",
                            span,
                            format!("{}::{name} with unexpected arity", fty.name()),
                        );
                        syn::parse_quote!(panic!("autosynth: float assoc arity"))
                    }
                };
                true
            }
            FloatRewrite::Literal {
                fty,
                bits,
                defaulted,
                text,
            } => {
                let in_attribute = self.in_attribute;
                self.saw_float = true;
                let span = syn::spanned::Spanned::span(&*node);
                self.report.site(
                    "float-literal",
                    self.loc(span),
                    format!(
                        "{text} -> Bits<{}>::from_u64({bits:#x}){}",
                        fty.width(),
                        if *defaulted {
                            " (width defaulted to f64, the Rust default)"
                        } else {
                            ""
                        }
                    ),
                );
                if *defaulted {
                    self.report.obligation(
                        "float-literal-default",
                        self.loc(span),
                        format!(
                            "unsuffixed float literal {text} with no tracked \
                             context: width defaulted to f64 (Rust default); \
                             if Rust inference would pick f32 here, annotate \
                             the binding"
                        ),
                        None,
                    );
                }
                *node = if in_attribute {
                    const_bits_expr(*fty, *bits)
                } else {
                    bits_lit_expr(*fty, *bits)
                };
                true
            }
            FloatRewrite::Const { fty, bits, text } => {
                self.saw_float = true;
                let span = syn::spanned::Spanned::span(&*node);
                self.report.site(
                    "float-const",
                    self.loc(span),
                    format!("{text} -> Bits<{}>::from_u64({bits:#x})", fty.width()),
                );
                *node = if self.in_attribute {
                    const_bits_expr(*fty, *bits)
                } else {
                    bits_lit_expr(*fty, *bits)
                };
                true
            }
        }
    }
}

fn path_to_string(path: &syn::Path) -> String {
    path.segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect::<Vec<_>>()
        .join("::")
}

/// `LitFloat` original text (digits + suffix).
trait LitFloatText {
    fn to_token_stream_text(&self) -> String;
}
impl LitFloatText for syn::LitFloat {
    fn to_token_stream_text(&self) -> String {
        format!("{}{}", self.base10_digits(), self.suffix())
    }
}
