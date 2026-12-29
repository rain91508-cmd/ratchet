#![allow(dead_code)]
use serde::{Deserialize, Serialize};
use crate::hash::{FastMap, FastSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct IntTy {
    pub signed: bool,
    pub bits: u16,
    pub size: bool,
}

impl IntTy {
    pub fn new(signed: bool, bits: u16) -> Self {
        IntTy { signed, bits, size: false }
    }
    pub fn isize() -> Self {
        IntTy { signed: true, bits: 64, size: true }
    }
    pub fn usize() -> Self {
        IntTy { signed: false, bits: 64, size: true }
    }
    pub fn name(&self) -> String {
        if self.size {
            return if self.signed { "isize".to_string() } else { "usize".to_string() };
        }
        let p = if self.signed { "i" } else { "u" };
        format!("{p}{}", self.bits)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ArrayLen {
    Const(usize),
    Param(String),
}

impl ArrayLen {
    pub fn key(&self) -> String {
        match self {
            ArrayLen::Const(n) => n.to_string(),
            ArrayLen::Param(p) => p.clone(),
        }
    }
    pub fn const_val(&self) -> Option<usize> {
        match self {
            ArrayLen::Const(n) => Some(*n),
            ArrayLen::Param(_) => None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct GenericStructInfo {
    pub params: Vec<(bool, String)>,
    pub defaults: Vec<Option<syn::Expr>>,
    pub type_defaults: Vec<Option<syn::Type>>,
    pub is_enum: bool,
}

thread_local! {
    static ALLOW_OPAQUE: std::cell::Cell<bool> = std::cell::Cell::new(false);
}

pub fn set_allow_opaque(v: bool) {
    ALLOW_OPAQUE.with(|f| f.set(v));
}

fn allow_opaque() -> bool {
    ALLOW_OPAQUE.with(|f| f.get())
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Ty {
    Unit,
    Bool,
    Int(IntTy),
    Float(u16),
    Struct(String),
    StructInst(String, Vec<Ty>, Vec<ArrayLen>),
    Enum(String),
    EnumInst(String, Vec<Ty>),
    Param(String),
    Array(Box<Ty>, ArrayLen),
    Slice(Box<Ty>),
    Vec(Box<Ty>),
    PendingBatch(Box<Ty>, ArrayLen),
    Bits(ArrayLen),
    Tuple(Vec<Ty>),
    Option(Box<Ty>),
    Pending(Box<Ty>),
    Next(Box<Ty>),
    Poison(Box<Ty>),
    Probe(Box<Ty>),
    Caller(Box<Ty>, Box<Ty>),
    LatencyCaller(Box<Ty>, Box<Ty>),
    CompHandle(String),
    Str,
    String,
    Box(Box<Ty>),
    HashMap(Box<Ty>, Box<Ty>),
    VecDeque(Box<Ty>),
    Result(Box<Ty>, Box<Ty>),
    Opaque(String),
    Ref(Box<Ty>),
    RefMut(Box<Ty>),
    Unknown,
}

impl Ty {
    pub fn key(&self) -> String {
        self.key_raw().replace("::", "__")
    }

    fn key_raw(&self) -> String {
        match self {
            Ty::Unit => "unit".to_string(),
            Ty::Bool => "bool".to_string(),
            Ty::Int(i) => i.name(),
            Ty::Float(b) => format!("f{b}"),
            Ty::Struct(n) => format!("s_{n}"),
            Ty::StructInst(n, ts, cs) => {
                let mut parts: Vec<String> = ts.iter().map(|t| t.key()).collect();
                for c in cs {
                    parts.push(c.key());
                }
                format!("s_{n}__{}", parts.join("__"))
            }
            Ty::Enum(n) => format!("e_{n}"),
            Ty::EnumInst(n, ts) => {
                let parts: Vec<String> = ts.iter().map(|t| t.key()).collect();
                format!("e_{n}__{}", parts.join("__"))
            }
            Ty::Param(n) => format!("param_{n}"),
            Ty::Array(e, n) => format!("a_{}_{}", e.key(), n.key()),
            Ty::Slice(e) => format!("sl_{}", e.key()),
            Ty::Vec(e) => format!("v_{}", e.key()),
            Ty::PendingBatch(e, n) => format!("b_{}_{}", e.key(), n.key()),
            Ty::Bits(n) => format!("bits_{}", n.key()),
            Ty::Tuple(es) => {
                let parts: Vec<String> = es.iter().map(|e| e.key()).collect();
                format!("t_{}", parts.join("_"))
            }
            Ty::Option(e) => format!("o_{}", e.key()),
            Ty::Pending(e) => format!("p_{}", e.key()),
            Ty::Next(e) => format!("n_{}", e.key()),
            Ty::Poison(e) => format!("z_{}", e.key()),
            Ty::Probe(e) => format!("pr_{}", e.key()),
            Ty::Caller(a, r) => format!("c_{}_{}", a.key(), r.key()),
            Ty::LatencyCaller(a, r) => format!("lc_{}_{}", a.key(), r.key()),
            Ty::CompHandle(n) => format!("h_{n}"),
            Ty::Str => "str".to_string(),
            Ty::String => "string".to_string(),
            Ty::Box(e) => format!("box_{}", e.key()),
            Ty::HashMap(k, v) => format!("hm_{}_{}", k.key(), v.key()),
            Ty::VecDeque(e) => format!("vd_{}", e.key()),
            Ty::Result(o, e) => format!("res_{}_{}", o.key(), e.key()),
            Ty::Opaque(n) => format!("op_{n}"),
            Ty::Ref(e) => format!("r_{}", e.key()),
            Ty::RefMut(e) => format!("rm_{}", e.key()),
            Ty::Unknown => "unknown".to_string(),
        }
    }

    pub fn is_scalar(&self) -> bool {
        matches!(self, Ty::Bool | Ty::Int(_) | Ty::Float(_))
    }

    pub fn is_int(&self) -> bool {
        matches!(self, Ty::Int(_))
    }

    pub fn int(&self) -> Option<IntTy> {
        match self {
            Ty::Int(i) => Some(*i),
            _ => None,
        }
    }

    pub fn is_unit(&self) -> bool {
        matches!(self, Ty::Unit)
    }

    pub fn is_option(&self) -> bool {
        matches!(self, Ty::Option(_))
    }

    pub fn option_elem(&self) -> Option<&Ty> {
        match self {
            Ty::Option(e) => Some(e),
            _ => None,
        }
    }

    pub fn is_enum(&self) -> bool {
        matches!(self, Ty::Enum(_) | Ty::EnumInst(_, _))
    }

    pub fn is_struct(&self) -> bool {
        matches!(self, Ty::Struct(_))
    }

    pub fn is_array(&self) -> bool {
        matches!(self, Ty::Array(_, _))
    }

    pub fn array_elem(&self) -> Option<(&Ty, ArrayLen)> {
        match self {
            Ty::Array(e, n) => Some((e, n.clone())),
            _ => None,
        }
    }

    pub fn tuple_elems(&self) -> Option<&[Ty]> {
        match self {
            Ty::Tuple(es) => Some(es),
            _ => None,
        }
    }

    pub fn is_slot(&self) -> bool {
        matches!(self, Ty::Pending(_) | Ty::Next(_) | Ty::Poison(_))
    }

    pub fn is_caller(&self) -> bool {
        matches!(self, Ty::Caller(_, _) | Ty::LatencyCaller(_, _))
    }

    pub fn slot_payload(&self) -> Option<&Ty> {
        match self {
            Ty::Pending(e) | Ty::Next(e) | Ty::Poison(e) => Some(e),
            _ => None,
        }
    }

    pub fn caller_parts(&self) -> Option<(&Ty, &Ty)> {
        match self {
            Ty::Caller(a, r) | Ty::LatencyCaller(a, r) => Some((a, r)),
            _ => None,
        }
    }

    pub fn size_align_const(&self) -> Option<(usize, usize)> {
        match self {
            Ty::Unit => Some((0, 1)),
            Ty::Bool => Some((1, 1)),
            Ty::Int(i) => Some(((i.bits / 8) as usize, (i.bits / 8) as usize)),
            Ty::Tuple(es) => {
                let mut off = 0usize;
                let mut max_align = 1usize;
                for e in es {
                    let (sz, al) = e.size_align_const()?;
                    off = align_up(off, al);
                    off += sz;
                    max_align = max_align.max(al);
                }
                Some((align_up(off, max_align), max_align))
            }
            Ty::Array(e, len) => {
                let n = len.const_val()?;
                let (sz, al) = e.size_align_const()?;
                Some((sz * n, al))
            }
            _ => None,
        }
    }
}

pub fn align_up(n: usize, align: usize) -> usize {
    if align <= 1 {
        n
    } else {
        (n + align - 1) & !(align - 1)
    }
}

pub fn tuple_layout(es: &[Ty]) -> Option<(usize, usize, Vec<usize>)> {
    let mut off = 0usize;
    let mut max_align = 1usize;
    let mut offsets = Vec::with_capacity(es.len());
    for e in es {
        let (sz, al) = e.size_align_const()?;
        off = align_up(off, al);
        offsets.push(off);
        off += sz;
        max_align = max_align.max(al);
    }
    Some((align_up(off, max_align), max_align, offsets))
}

pub fn resolve_const_arg(
    expr: &syn::Expr,
    consts: &FastMap<String, i128>,
    const_params: &FastSet<String>,
) -> Result<ArrayLen, String> {
    // A const parameter shadows a same-named global const
    // (e.g. MemIQCL's IQ_SIZE vs params::IQ_SIZE = 64).
    if let syn::Expr::Path(p) = expr {
        if p.path.segments.len() == 1 {
            let n = p.path.segments[0].ident.to_string();
            if const_params.contains(&n) {
                return Ok(ArrayLen::Param(n));
            }
        }
    }
    match eval_const_int(expr, consts) {
        Ok(v) => {
            if v < 0 {
                return Err("negative const generic argument".to_string());
            }
            Ok(ArrayLen::Const(v as usize))
        }
        Err(e) => {
            if let syn::Expr::Path(p) = expr {
                if p.path.segments.len() == 1 {
                    let n = p.path.segments[0].ident.to_string();
                    if const_params.contains(&n) {
                        return Ok(ArrayLen::Param(n));
                    }
                }
            }
            Err(e)
        }
    }
}


thread_local! {
    static TYPE_ALIASES: std::cell::RefCell<FastMap<String, syn::ItemType>> =
        std::cell::RefCell::new(FastMap::default());
}

pub fn set_type_aliases(items: &[syn::ItemType]) {
    TYPE_ALIASES.with(|m| {
        let mut m = m.borrow_mut();
        m.clear();
        for t in items {
            m.insert(t.ident.to_string(), t.clone());
        }
    });
}

thread_local! {
    static NAME_MAP: std::cell::RefCell<std::rc::Rc<FastMap<String, String>>> =
        std::cell::RefCell::new(std::rc::Rc::new(FastMap::default()));
}

pub fn set_name_map(map: std::rc::Rc<FastMap<String, String>>) {
    NAME_MAP.with(|m| *m.borrow_mut() = map);
}

fn map_name(name: &str) -> String {
    NAME_MAP.with(|m| m.borrow().get(name).cloned()).unwrap_or_else(|| name.to_string())
}

pub fn resolve_name(name: &str) -> String {
    map_name(name)
}

// Const overlay: generic-parameter const bindings layered
// over the global const map during instantiation
// collection. Cloning the whole const map per resolve
// (merged_consts) was O(consts) per call; the overlay is
// consulted first by const_lookup, exact same semantics
// (overlay wins, as the merged clone's inserts did).
thread_local! {
    static CONST_OVERLAY: std::cell::RefCell<Option<std::rc::Rc<FastMap<String, i128>>>> =
        std::cell::RefCell::new(None);
}

pub fn set_const_overlay(map: Option<std::rc::Rc<FastMap<String, i128>>>) {
    CONST_OVERLAY.with(|m| *m.borrow_mut() = map);
}

pub fn const_lookup(consts: &FastMap<String, i128>, name: &str) -> Option<i128> {
    CONST_OVERLAY.with(|m| {
        if let Some(overlay) = m.borrow().as_ref() {
            if let Some(v) = overlay.get(name) {
                return Some(*v);
            }
        }
        consts.get(name).copied()
    })
}

struct AliasSubst {
    types: FastMap<String, syn::Type>,
    consts: FastMap<String, syn::Expr>,
}

impl syn::visit_mut::VisitMut for AliasSubst {
    fn visit_type_mut(&mut self, ty: &mut syn::Type) {
        if let syn::Type::Path(tp) = ty {
            if tp.qself.is_none() && tp.path.segments.len() == 1 {
                let name = tp.path.segments[0].ident.to_string();
                if let Some(t) = self.types.get(&name) {
                    *ty = t.clone();
                    return;
                }
            }
        }
        syn::visit_mut::visit_type_mut(self, ty);
    }

    fn visit_generic_argument_mut(&mut self, arg: &mut syn::GenericArgument) {
        if let syn::GenericArgument::Type(syn::Type::Path(tp)) = arg {
            if tp.qself.is_none() && tp.path.segments.len() == 1 {
                let name = tp.path.segments[0].ident.to_string();
                if let Some(e) = self.consts.get(&name) {
                    *arg = syn::GenericArgument::Const(e.clone());
                    return;
                }
            }
        }
        syn::visit_mut::visit_generic_argument_mut(self, arg);
    }

    fn visit_expr_mut(&mut self, e: &mut syn::Expr) {
        if let syn::Expr::Path(p) = e {
            if p.path.segments.len() == 1 {
                let name = p.path.segments[0].ident.to_string();
                if let Some(ce) = self.consts.get(&name) {
                    *e = ce.clone();
                    return;
                }
            }
        }
        syn::visit_mut::visit_expr_mut(self, e);
    }
}

pub fn expand_alias_type(ty: &syn::Type, depth: usize) -> Option<syn::Type> {
    if depth > 32 {
        return None;
    }
    let syn::Type::Path(tp) = ty else {
        return None;
    };
    if tp.qself.is_some() {
        return None;
    }
    let seg = tp.path.segments.last()?;
    let name = seg.ident.to_string();
    let alias = TYPE_ALIASES.with(|m| m.borrow().get(&name).cloned())?;
    let expanded = expand_alias_item(&alias, seg, depth);
    // Recursively expand a nested alias at the head.
    if let Some(t) = expand_alias_type(&expanded, depth + 1) {
        return Some(t);
    }
    Some(expanded)
}

/// Expand one alias definition (module-level or block-local)
/// at the generic arguments carried by `seg`, substituting
/// type/const parameters into the alias target. Nested
/// module-level aliases in the target are expanded; a nested
/// block-local alias is the caller's to expand (it owns the
/// local registry).
pub fn expand_alias_item(
    alias: &syn::ItemType,
    seg: &syn::PathSegment,
    depth: usize,
) -> syn::Type {
    let mut subst = AliasSubst {
        types: FastMap::default(),
        consts: FastMap::default(),
    };
    let mut provided: Vec<syn::GenericArgument> = Vec::new();
    if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
        provided.extend(ab.args.iter().cloned());
    }
    let mut idx = 0usize;
    for p in &alias.generics.params {
        match p {
            syn::GenericParam::Type(tp) => {
                let arg = provided.get(idx).cloned();
                idx += 1;
                match arg {
                    Some(syn::GenericArgument::Type(t)) => {
                        subst.types.insert(tp.ident.to_string(), t);
                    }
                    _ => {
                        if let Some(d) = &tp.default {
                            subst.types.insert(tp.ident.to_string(), d.clone());
                        }
                    }
                }
            }
            syn::GenericParam::Const(cp) => {
                let arg = provided.get(idx).cloned();
                idx += 1;
                match arg {
                    Some(syn::GenericArgument::Const(e)) => {
                        subst.consts.insert(cp.ident.to_string(), e);
                    }
                    Some(syn::GenericArgument::Type(syn::Type::Path(p))) if p.qself.is_none() => {
                        if let Some(id) = p.path.segments.last() {
                            subst.consts.insert(
                                cp.ident.to_string(),
                                syn::Expr::Path(syn::ExprPath {
                                    attrs: Vec::new(),
                                    qself: None,
                                    path: syn::Path::from(id.ident.clone()),
                                }),
                            );
                        }
                    }
                    _ => {
                        if let Some(d) = &cp.default {
                            subst.consts.insert(cp.ident.to_string(), d.clone());
                        }
                    }
                }
            }
            _ => {}
        }
    }
    let mut target = (*alias.ty).clone();
    syn::visit_mut::VisitMut::visit_type_mut(&mut subst, &mut target);
    // Recursively expand nested aliases in the substituted target.
    expand_aliases_in_type(&target, depth + 1)
}

fn expand_aliases_in_type(ty: &syn::Type, depth: usize) -> syn::Type {
    if let Some(t) = expand_alias_type(ty, depth) {
        return t;
    }
    match ty {
        syn::Type::Array(a) => {
            let mut a = a.clone();
            a.elem = Box::new(expand_aliases_in_type(&a.elem, depth));
            syn::Type::Array(a)
        }
        syn::Type::Slice(s) => {
            let mut s = s.clone();
            s.elem = Box::new(expand_aliases_in_type(&s.elem, depth));
            syn::Type::Slice(s)
        }
        syn::Type::Reference(r) => {
            let mut r = r.clone();
            r.elem = Box::new(expand_aliases_in_type(&r.elem, depth));
            syn::Type::Reference(r)
        }
        syn::Type::Paren(p) => {
            let mut p = p.clone();
            p.elem = Box::new(expand_aliases_in_type(&p.elem, depth));
            syn::Type::Paren(p)
        }
        syn::Type::Group(g) => {
            let mut g = g.clone();
            g.elem = Box::new(expand_aliases_in_type(&g.elem, depth));
            syn::Type::Group(g)
        }
        syn::Type::Tuple(t) => {
            let mut t = t.clone();
            for e in &mut t.elems {
                *e = expand_aliases_in_type(e, depth);
            }
            syn::Type::Tuple(t)
        }
        syn::Type::Path(tp) => {
            let mut tp = tp.clone();
            if let Some(seg) = tp.path.segments.last_mut() {
                if let syn::PathArguments::AngleBracketed(ab) = &mut seg.arguments {
                    for a in &mut ab.args {
                        if let syn::GenericArgument::Type(t) = a {
                            *t = expand_aliases_in_type(t, depth);
                        }
                    }
                }
            }
            syn::Type::Path(tp)
        }
        _ => ty.clone(),
    }
}

pub fn resolve_type(
    ty: &syn::Type,
    consts: &FastMap<String, i128>,
    structs: &FastSet<String>,
    enums: &FastSet<String>,
    self_ty: Option<&str>,
    type_params: &FastSet<String>,
    const_params: &FastSet<String>,
) -> Result<Ty, String> {
    resolve_type_with_generics(
        ty,
        consts,
        structs,
        enums,
        self_ty,
        type_params,
        const_params,
        &std::collections::BTreeMap::new(),
    )
}

pub fn resolve_type_with_generics(
    ty: &syn::Type,
    consts: &FastMap<String, i128>,
    structs: &FastSet<String>,
    enums: &FastSet<String>,
    self_ty: Option<&str>,
    type_params: &FastSet<String>,
    const_params: &FastSet<String>,
    generic_structs: &std::collections::BTreeMap<String, GenericStructInfo>,
) -> Result<Ty, String> {
    if let Some(expanded) = expand_alias_type(ty, 0) {
        return resolve_type_with_generics(
            &expanded,
            consts,
            structs,
            enums,
            self_ty,
            type_params,
            const_params,
            generic_structs,
        );
    }
    match ty {
        syn::Type::Path(tp) => {
            if tp.qself.is_some() {
                return Err("qualified self types are not supported".to_string());
            }
            let seg = tp
                .path
                .segments
                .last()
                .ok_or_else(|| "empty type path".to_string())?;
            let name = seg.ident.to_string();
            let key_name = map_name(&name);
            if name == "CompHandle" {
                // A handle is opaque (Rc<RefCell<T>>); the
                // component may be foreign/generic and not in
                // this model (e.g. CompHandle<BypassQueueCL<P,2>>
                // in a single-file emit). Keep only its name.
                if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                    for a in &ab.args {
                        if let syn::GenericArgument::Type(syn::Type::Path(tp)) = a {
                            if let Some(inner) = tp.path.segments.last() {
                                return Ok(Ty::CompHandle(map_name(&inner.ident.to_string())));
                            }
                        }
                    }
                }
                return Err("CompHandle needs a component type argument".to_string());
            }
            let mut args: Vec<Ty> = Vec::new();
            let mut const_args: Vec<ArrayLen> = Vec::new();
            let mut ordered_args: Vec<(bool, Ty, ArrayLen)> = Vec::new();
            match &seg.arguments {
                syn::PathArguments::None => {}
                syn::PathArguments::AngleBracketed(ab) => {
                    for a in &ab.args {
                        match a {
                            syn::GenericArgument::Type(t) => {
                                // A bare const-parameter identifier in a const
                                // generic position parses as a type path.
                                if let syn::Type::Path(tp) = t {
                                    if tp.qself.is_none() && tp.path.segments.len() == 1 {
                                        let id = tp.path.segments[0].ident.to_string();
                                        if const_params.contains(&id) {
                                            let len = ArrayLen::Param(id);
                                            const_args.push(len.clone());
                                            ordered_args.push((true, Ty::Unit, len));
                                            continue;
                                        }
                                        if let Some(v) = const_lookup(consts, &resolve_name(&id)).or_else(|| const_lookup(consts, &id)) {
                                            if !type_params.contains(&id)
                                                && !structs.contains(&id)
                                                && !enums.contains(&id)
                                            {
                                                let len = ArrayLen::Const(v as usize);
                                                const_args.push(len.clone());
                                                ordered_args.push((true, Ty::Unit, len));
                                                continue;
                                            }
                                        }
                                    }
                                }
                                let ty = resolve_type_with_generics(t, consts, structs, enums, self_ty, type_params, const_params, generic_structs)?;
                                args.push(ty.clone());
                                ordered_args.push((false, ty, ArrayLen::Const(0)));
                            }
                            syn::GenericArgument::Const(e) => {
                                let len = resolve_const_arg(e, consts, const_params)?;
                                const_args.push(len.clone());
                                ordered_args.push((true, Ty::Unit, len));
                            }
                            _ => {}
                        }
                    }
                }
                syn::PathArguments::Parenthesized(_) => {
                    return Err(format!("parenthesized type args on {name}"))
                }
            }
            if type_params.contains(&name) {
                return Ok(Ty::Param(name));
            }
            match name.as_str() {
                "u8" => Ok(Ty::Int(IntTy::new(false, 8))),
                "u16" => Ok(Ty::Int(IntTy::new(false, 16))),
                "u32" => Ok(Ty::Int(IntTy::new(false, 32))),
                "u64" => Ok(Ty::Int(IntTy::new(false, 64))),
                "u128" => Ok(Ty::Int(IntTy::new(false, 128))),
                "usize" => Ok(Ty::Int(IntTy::usize())),
                "i8" => Ok(Ty::Int(IntTy::new(true, 8))),
                "i16" => Ok(Ty::Int(IntTy::new(true, 16))),
                "i32" => Ok(Ty::Int(IntTy::new(true, 32))),
                "i64" => Ok(Ty::Int(IntTy::new(true, 64))),
                "i128" => Ok(Ty::Int(IntTy::new(true, 128))),
                "isize" => Ok(Ty::Int(IntTy::isize())),
                "bool" => Ok(Ty::Bool),
                "f32" => Ok(Ty::Float(32)),
                "f64" => Ok(Ty::Float(64)),
                "char" => Err("char not supported in CL codegen".to_string()),
                "String" => Ok(Ty::String),
                "str" => Ok(Ty::Str),
                "Self" => {
                    if let Some(s) = self_ty {
                        if structs.contains(s) {
                            Ok(Ty::Struct(s.to_string()))
                        } else if enums.contains(s) {
                            Ok(Ty::Enum(s.to_string()))
                        } else {
                            Ok(Ty::Struct(s.to_string()))
                        }
                    } else {
                        Err("Self outside impl".to_string())
                    }
                }
                "Option" => {
                    let e = args.first().ok_or("Option needs a type argument")?.clone();
                    Ok(Ty::Option(Box::new(e)))
                }
                "Pending" => {
                    let e = args.first().ok_or("Pending needs a type argument")?.clone();
                    Ok(Ty::Pending(Box::new(e)))
                }
                "Next" => {
                    let e = args.first().ok_or("Next needs a type argument")?.clone();
                    Ok(Ty::Next(Box::new(e)))
                }
                "Poison" => {
                    let e = args.first().ok_or("Poison needs a type argument")?.clone();
                    Ok(Ty::Poison(Box::new(e)))
                }
                "Probe" => {
                    let e = args.first().ok_or("Probe needs a type argument")?.clone();
                    Ok(Ty::Probe(Box::new(e)))
                }
                "Caller" => {
                    if args.len() != 2 {
                        return Err("Caller needs two type arguments".to_string());
                    }
                    Ok(Ty::Caller(
                        Box::new(args[0].clone()),
                        Box::new(args[1].clone()),
                    ))
                }
                "LatencyCaller" => {
                    if args.len() != 2 {
                        return Err("LatencyCaller needs two type arguments".to_string());
                    }
                    Ok(Ty::LatencyCaller(
                        Box::new(args[0].clone()),
                        Box::new(args[1].clone()),
                    ))
                }
                "CompHandle" => {
                    let e = args.first().ok_or("CompHandle needs a type argument")?.clone();
                    match e {
                        Ty::Struct(n) => Ok(Ty::CompHandle(n)),
                        _ => Err("CompHandle argument must be a component".to_string()),
                    }
                }
                "PendingBatch" => {
                    let e = args.first().ok_or("PendingBatch needs a type argument")?.clone();
                    let n = const_args
                        .first()
                        .cloned()
                        .ok_or("PendingBatch needs a capacity argument")?;
                    Ok(Ty::PendingBatch(Box::new(e), n))
                }
                "Bits" => {
                    let n = const_args
                        .first()
                        .cloned()
                        .ok_or("Bits needs a width argument")?;
                    Ok(Ty::Bits(n))
                }
                "Box" => {
                    let e = args.first().ok_or("Box needs a type argument")?.clone();
                    Ok(Ty::Box(Box::new(e)))
                }
                "HashMap" => {
                    if args.len() != 2 {
                        return Err("HashMap needs two type arguments".to_string());
                    }
                    Ok(Ty::HashMap(Box::new(args[0].clone()), Box::new(args[1].clone())))
                }
                "VecDeque" => {
                    let e = args.first().ok_or("VecDeque needs a type argument")?.clone();
                    Ok(Ty::VecDeque(Box::new(e)))
                }
                "Result" => {
                    if args.len() != 2 {
                        return Err("Result needs two type arguments".to_string());
                    }
                    Ok(Ty::Result(Box::new(args[0].clone()), Box::new(args[1].clone())))
                }
                "Vec" => {
                    let e = args.first().ok_or("Vec needs a type argument")?.clone();
                    if allow_opaque() {
                        Ok(Ty::Vec(Box::new(e)))
                    } else {
                        match &e {
                            Ty::Pending(_)
                            | Ty::Next(_)
                            | Ty::Poison(_)
                            | Ty::Caller(_, _)
                            | Ty::CompHandle(_) => Ok(Ty::Vec(Box::new(e))),
                            _ => Err(
                                "Vec is only sanctioned as Vec<Pending|Next|Poison|Caller|CompHandle<...>> storage"
                                    .to_string(),
                            ),
                        }
                    }
                }
                _ => {
                    if let Some(info) = generic_structs.get(&key_name) {
                        if ordered_args.len() > info.params.len() {
                            return Err(format!(
                                "generic struct `{name}` expects {} args, got {}",
                                info.params.len(),
                                ordered_args.len()
                            ));
                        }
                        while ordered_args.len() < info.params.len() {
                            let i = ordered_args.len();
                            let (is_const, _) = &info.params[i];
                            if *is_const {
                                if let Some(Some(expr)) = info.defaults.get(i) {
                                    if let Ok(v) = eval_const_int(expr, consts) {
                                        let len = ArrayLen::Const(v as usize);
                                        const_args.push(len.clone());
                                        ordered_args.push((true, Ty::Unit, len));
                                        continue;
                                    }
                                }
                            } else if let Some(Some(dty)) = info.type_defaults.get(i) {
                                // e.g. PacketBeat<T, P = ()> used
                                // as PacketBeat<Bits<FROM>>.
                                let ty = resolve_type_with_generics(
                                    dty, consts, structs, enums, self_ty,
                                    type_params, const_params, generic_structs,
                                )?;
                                ordered_args.push((false, ty, ArrayLen::Const(0)));
                                continue;
                            }
                            return Err(format!(
                                "generic struct `{name}` expects {} args, got {}",
                                info.params.len(),
                                ordered_args.len()
                            ));
                        }
                        let mut type_args = Vec::new();
                        let mut const_args2 = Vec::new();
                        for ((is_const, _), (_, ty, len)) in
                            info.params.iter().zip(ordered_args.iter())
                        {
                            if *is_const {
                                const_args2.push(len.clone());
                            } else {
                                type_args.push(ty.clone());
                            }
                        }
                        if info.is_enum {
                            Ok(Ty::EnumInst(key_name, type_args))
                        } else {
                            Ok(Ty::StructInst(key_name, type_args, const_args2))
                        }
                    } else if structs.contains(&key_name) {
                        Ok(Ty::Struct(key_name))
                    } else if enums.contains(&key_name) {
                        Ok(Ty::Enum(key_name))
                    } else if allow_opaque() {
                        Ok(Ty::Opaque(quote::quote!(#ty).to_string()))
                    } else {
                        Err(format!("unknown type `{name}`"))
                    }
                }
            }
        }
        syn::Type::Array(arr) => {
            let elem = resolve_type_with_generics(&arr.elem, consts, structs, enums, self_ty, type_params, const_params, generic_structs)?;
            // Const parameter shadows same-named global const.
            if let syn::Expr::Path(p) = &arr.len {
                if p.path.segments.len() == 1 {
                    let n = p.path.segments[0].ident.to_string();
                    if const_params.contains(&n) {
                        return Ok(Ty::Array(Box::new(elem), ArrayLen::Param(n)));
                    }
                }
            }
            let len = match eval_const_int(&arr.len, consts) {
                Ok(v) => {
                    if v < 0 {
                        return Err("negative array length".to_string());
                    }
                    ArrayLen::Const(v as usize)
                }
                Err(e) => {
                    if let syn::Expr::Path(p) = &arr.len {
                        if p.path.segments.len() == 1 {
                            let n = p.path.segments[0].ident.to_string();
                            if const_params.contains(&n) {
                                ArrayLen::Param(n)
                            } else {
                                return Err(e);
                            }
                        } else {
                            return Err(e);
                        }
                    } else {
                        return Err(e);
                    }
                }
            };
            Ok(Ty::Array(Box::new(elem), len))
        }
        syn::Type::Slice(s) => {
            let elem = resolve_type_with_generics(&s.elem, consts, structs, enums, self_ty, type_params, const_params, generic_structs)?;
            Ok(Ty::Slice(Box::new(elem)))
        }
        syn::Type::Tuple(t) => {
            if t.elems.is_empty() {
                Ok(Ty::Unit)
            } else {
                let mut v = Vec::new();
                for e in &t.elems {
                    v.push(resolve_type_with_generics(e, consts, structs, enums, self_ty, type_params, const_params, generic_structs)?);
                }
                Ok(Ty::Tuple(v))
            }
        }
        syn::Type::Reference(r) => {
            let inner = resolve_type_with_generics(&r.elem, consts, structs, enums, self_ty, type_params, const_params, generic_structs)?;
            if matches!(inner, Ty::Str) && r.mutability.is_none() {
                // Canonical form: Ty::Str is the &str fat
                // pointer value itself (rust_type renders it
                // &'static str). &mut str keeps RefMut(Str).
                Ok(Ty::Str)
            } else if r.mutability.is_some() {
                Ok(Ty::RefMut(Box::new(inner)))
            } else {
                Ok(Ty::Ref(Box::new(inner)))
            }
        }
        syn::Type::Paren(p) => resolve_type_with_generics(&p.elem, consts, structs, enums, self_ty, type_params, const_params, generic_structs),
        syn::Type::Group(g) => resolve_type_with_generics(&g.elem, consts, structs, enums, self_ty, type_params, const_params, generic_structs),
        syn::Type::Infer(_) => Ok(Ty::Unknown),
        other => Err(format!("unsupported type syntax: {}", quote::quote!(#other))),
    }
}

pub fn eval_const_int(expr: &syn::Expr, consts: &FastMap<String, i128>) -> Result<i128, String> {
    match expr {
        syn::Expr::Lit(l) => match &l.lit {
            syn::Lit::Int(i) => i
                .base10_parse::<u128>()
                .map(|v| v as i128)
                .map_err(|e| format!("bad int literal {}: {e}", quote::quote!(#i))),
            syn::Lit::Bool(b) => Ok(if b.value { 1 } else { 0 }),
            _ => Err("expected integer literal".to_string()),
        },
        syn::Expr::Path(p) => {
            let segs: Vec<String> = p
                .path
                .segments
                .iter()
                .map(|x| x.ident.to_string())
                .collect();
            if segs.len() == 1 {
                let name = &segs[0];
                // Module name map resolves a bare duplicate
                // const to its qualified key.
                const_lookup(consts, &resolve_name(name))
                    .or_else(|| const_lookup(consts, name))
                    .ok_or_else(|| format!("unknown const `{name}`"))
            } else {
                // Qualified const path: keys are module path
                // joined with the name (no `crate::` prefix).
                let start = if segs[0] == "crate" { 1 } else { 0 };
                let key = segs[start..].join("::");
                if let Some(v) = const_lookup(consts, &key) {
                    return Ok(v);
                }
                // Relative path: accept a unique suffix match.
                let suffix = format!("::{key}");
                let mut found: Option<i128> = None;
                for (k, v) in consts {
                    if k.ends_with(&suffix) {
                        if found.is_some() {
                            return Err(format!("ambiguous const path `{key}`"));
                        }
                        found = Some(*v);
                    }
                }
                found.ok_or_else(|| format!("unknown const path `{key}`"))
            }
        }
        syn::Expr::Unary(u) => {
            let v = eval_const_int(&u.expr, consts)?;
            match u.op {
                syn::UnOp::Neg(_) => Ok(-v),
                syn::UnOp::Not(_) => Ok(!v),
                _ => Err("unsupported unary op in const expr".to_string()),
            }
        }
        syn::Expr::Binary(b) => {
            let l = eval_const_int(&b.left, consts)?;
            let r = eval_const_int(&b.right, consts)?;
            match b.op {
                syn::BinOp::Add(_) => Ok(l + r),
                syn::BinOp::Sub(_) => Ok(l - r),
                syn::BinOp::Mul(_) => Ok(l * r),
                syn::BinOp::Div(_) => {
                    if r == 0 {
                        Err("division by zero in const expr".to_string())
                    } else {
                        Ok(l / r)
                    }
                }
                syn::BinOp::Rem(_) => {
                    if r == 0 {
                        Err("remainder by zero in const expr".to_string())
                    } else {
                        Ok(l % r)
                    }
                }
                syn::BinOp::Shl(_) => Ok(l << r),
                syn::BinOp::Shr(_) => Ok(l >> r),
                syn::BinOp::BitAnd(_) => Ok(l & r),
                syn::BinOp::BitOr(_) => Ok(l | r),
                syn::BinOp::BitXor(_) => Ok(l ^ r),
                syn::BinOp::Lt(_) => Ok(if l < r { 1 } else { 0 }),
                syn::BinOp::Le(_) => Ok(if l <= r { 1 } else { 0 }),
                syn::BinOp::Gt(_) => Ok(if l > r { 1 } else { 0 }),
                syn::BinOp::Ge(_) => Ok(if l >= r { 1 } else { 0 }),
                syn::BinOp::Eq(_) => Ok(if l == r { 1 } else { 0 }),
                syn::BinOp::Ne(_) => Ok(if l != r { 1 } else { 0 }),
                syn::BinOp::And(_) => Ok(if l != 0 && r != 0 { 1 } else { 0 }),
                syn::BinOp::Or(_) => Ok(if l != 0 || r != 0 { 1 } else { 0 }),
                _ => Err("unsupported binary op in const expr".to_string()),
            }
        }
        syn::Expr::Paren(p) => eval_const_int(&p.expr, consts),
        syn::Expr::Group(g) => eval_const_int(&g.expr, consts),
        syn::Expr::Cast(c) => eval_const_int(&c.expr, consts),
        syn::Expr::Block(b) => {
            if let Some(syn::Stmt::Expr(e, None)) = b.block.stmts.last() {
                eval_const_int(e, consts)
            } else {
                Err("unsupported const block".to_string())
            }
        }
        syn::Expr::If(i) => {
            let c = eval_const_int(&i.cond, consts)?;
            if c != 0 {
                if let Some(syn::Stmt::Expr(e, None)) = i.then_branch.stmts.last() {
                    eval_const_int(e, consts)
                } else {
                    Err("unsupported const if branch".to_string())
                }
            } else if let Some((_, e)) = &i.else_branch {
                eval_const_int(e, consts)
            } else {
                Err("const if without else".to_string())
            }
        }
        _ => Err(format!(
            "unsupported const expr: {}",
            quote::quote!(#expr)
        )),
    }
}
