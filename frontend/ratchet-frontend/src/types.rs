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
    EnumInst(String, Vec<Ty>, Vec<ArrayLen>),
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
    ProbeState(Box<Ty>),
    ProbeVal(Box<Ty>),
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
            // Const args are carried for rust_type
            // rendering but excluded from the layout key:
            // unspecialized enum methods lower with an
            // empty-arg self type, and enum payload layout
            // does not depend on const args in practice
            // (CompHandle payloads); keying on them made
            // the self layout lookup miss.
            Ty::EnumInst(n, ts, _cs) => {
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
            Ty::ProbeState(e) => format!("ps_{}", e.key()),
            Ty::ProbeVal(e) => format!("pv_{}", e.key()),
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
        matches!(self, Ty::Enum(_) | Ty::EnumInst(_, _, _))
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
            Ty::Probe(_) | Ty::ProbeState(_) => Some((16, 8)),
            Ty::ProbeVal(e) => e.size_align_const(),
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
                "ProbeState" => {
                    let e = args.first().ok_or("ProbeState needs a type argument")?.clone();
                    Ok(Ty::ProbeState(Box::new(e)))
                }
                "ProbeVal" => {
                    let e = args.first().ok_or("ProbeVal needs a type argument")?.clone();
                    Ok(Ty::ProbeVal(Box::new(e)))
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
                            Ok(Ty::EnumInst(key_name, type_args, const_args2))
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
            // An array length is usize, which also types a
            // Self-returning method receiver in the length
            // expression (e.g. `[u8; N.next_power_of_two()]`
            // with N: usize).
            let len = match eval_const_int_typed(
                &arr.len,
                consts,
                None,
                Some(&Ty::Int(IntTy::usize())),
            )
            .map(|(v, _)| v)
            {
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

// ---- const integer evaluator ----
//
// Evaluates integer/bool const expressions with Rust const
// semantics: overflow, division by zero, overshift, and
// panicking integer methods (abs of MIN, ilog2 of 0,
// next_power_of_two past the highest power, ...) are errors,
// never silently wrapped values. `checked_*` methods yield an
// Option value that only becomes an integer through
// unwrap/unwrap_or/is_some/...; a bare Option result is an
// error at the eval_const_int boundary.
//
// Values are i128. For a typed value the i128 holds the
// sign-extended value (signed) or the zero-extended value
// (unsigned, except u128 whose bit pattern is stored as-is).
// The receiver type matters for width-sensitive methods
// (leading_zeros, checked_*, next_power_of_two overflow, ...),
// so the evaluator threads types through: literal suffixes,
// casts, the const-type map, and the expected type of the
// whole expression (a Self-returning method's receiver has
// the expected type in valid Rust). When the receiver type
// is genuinely unknown and the method is width-sensitive,
// evaluation fails honestly instead of guessing a width;
// width-independent cases (min/max/clamp, ilog2 of a positive
// value, ...) still evaluate.

#[derive(Clone, Debug)]
enum ConstVal {
    Int(i128, Option<IntTy>),
    Bool(bool),
    Opt(Option<i128>, Option<IntTy>),
    Tuple(Vec<ConstVal>),
}

impl ConstVal {
    fn as_int(&self) -> Result<(i128, Option<IntTy>), String> {
        match self {
            ConstVal::Int(v, t) => Ok((*v, *t)),
            ConstVal::Bool(b) => Ok((if *b { 1 } else { 0 }, None)),
            ConstVal::Opt(..) => Err(
                "Option value in const expr (needs unwrap/unwrap_or)".to_string(),
            ),
            ConstVal::Tuple(_) => Err("tuple value in const int expr".to_string()),
        }
    }
    fn ty(&self) -> Option<Ty> {
        match self {
            ConstVal::Int(_, Some(it)) => Some(Ty::Int(*it)),
            ConstVal::Int(_, None) => None,
            ConstVal::Bool(_) => Some(Ty::Bool),
            ConstVal::Opt(_, Some(it)) => Some(Ty::Option(Box::new(Ty::Int(*it)))),
            ConstVal::Opt(_, None) => None,
            ConstVal::Tuple(_) => None,
        }
    }
}

pub fn int_ty_from_name(name: &str) -> Option<IntTy> {
    Some(match name {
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
    })
}

fn int_mask(bits: u16) -> u128 {
    if bits >= 128 {
        u128::MAX
    } else {
        (1u128 << bits) - 1
    }
}

/// Bit pattern of `v` at width `it.bits`.
fn int_bits(v: i128, it: IntTy) -> u128 {
    (v as u128) & int_mask(it.bits)
}

/// Canonical i128 storage for a bit pattern at type `it`.
fn int_from_bits(b: u128, it: IntTy) -> i128 {
    let b = b & int_mask(it.bits);
    if it.signed && it.bits < 128 && (b & (1u128 << (it.bits - 1))) != 0 {
        (b | !int_mask(it.bits)) as i128
    } else {
        b as i128
    }
}

fn int_normalize(v: i128, it: IntTy) -> i128 {
    int_from_bits(v as u128, it)
}

fn int_in_range(v: i128, it: IntTy) -> bool {
    if it.bits >= 128 {
        return true;
    }
    if it.signed {
        let min = -(1i128 << (it.bits - 1));
        let max = (1i128 << (it.bits - 1)) - 1;
        v >= min && v <= max
    } else {
        v >= 0 && (v as u128) <= int_mask(it.bits)
    }
}

fn int_min(it: IntTy) -> i128 {
    if it.signed {
        if it.bits >= 128 {
            i128::MIN
        } else {
            -(1i128 << (it.bits - 1))
        }
    } else {
        0
    }
}

fn int_max(it: IntTy) -> i128 {
    if it.signed {
        if it.bits >= 128 {
            i128::MAX
        } else {
            (1i128 << (it.bits - 1)) - 1
        }
    } else if it.bits >= 128 {
        u128::MAX as i128
    } else {
        int_mask(it.bits) as i128
    }
}

/// Ordering of two values of type `it` (u128 patterns compare
/// unsigned; everything else fits the i128 storage order).
fn int_cmp(a: i128, b: i128, it: Option<IntTy>) -> std::cmp::Ordering {
    match it {
        Some(it) if !it.signed => int_bits(a, it).cmp(&int_bits(b, it)),
        _ => a.cmp(&b),
    }
}

fn overflow_err(what: &str) -> String {
    format!("const evaluation overflow: {what}")
}

/// Checked binary arithmetic at a known type; None on
/// overflow / division by zero. `op` is one of
/// add/sub/mul/div/rem/div_euclid/rem_euclid.
fn int_checked_op(op: &str, a: i128, b: i128, it: IntTy) -> Option<i128> {
    if it.signed {
        let r = match op {
            "add" => a.checked_add(b)?,
            "sub" => a.checked_sub(b)?,
            "mul" => a.checked_mul(b)?,
            // MIN / -1 and MIN % -1 overflow at the type
            // width even though i128 arithmetic would not.
            "div" => {
                if a == int_min(it) && b == -1 {
                    return None;
                }
                a.checked_div(b)?
            }
            "rem" => {
                if a == int_min(it) && b == -1 {
                    return None;
                }
                a.checked_rem(b)?
            }
            // Rust: checked_div_euclid/rem_euclid(MIN, -1) are
            // both None even though the remainder would be 0.
            "div_euclid" => {
                if b == 0 || (a == int_min(it) && b == -1) {
                    return None;
                }
                a.div_euclid(b)
            }
            "rem_euclid" => {
                if b == 0 || (a == int_min(it) && b == -1) {
                    return None;
                }
                a.rem_euclid(b)
            }
            _ => return None,
        };
        if int_in_range(r, it) {
            Some(r)
        } else {
            None
        }
    } else {
        let (a, b) = (int_bits(a, it), int_bits(b, it));
        let r = match op {
            "add" => a.checked_add(b)?,
            "sub" => a.checked_sub(b)?,
            "mul" => a.checked_mul(b)?,
            "div" | "div_euclid" => a.checked_div(b)?,
            "rem" | "rem_euclid" => a.checked_rem(b)?,
            _ => return None,
        };
        if r <= int_mask(it.bits) {
            Some(int_from_bits(r, it))
        } else {
            None
        }
    }
}

fn int_wrapping_op(op: &str, a: i128, b: i128, it: IntTy) -> Result<i128, String> {
    // wrapping_div/rem by zero still panic in Rust.
    if matches!(op, "div" | "rem" | "div_euclid" | "rem_euclid") && b == 0 {
        return Err(overflow_err("division by zero"));
    }
    Ok(match op {
        "div" | "rem" | "div_euclid" | "rem_euclid" => {
            // MIN / -1 wraps to MIN, MIN % -1 wraps to 0.
            if it.signed && a == int_min(it) && b == -1 {
                if op.contains("rem") {
                    0
                } else {
                    a
                }
            } else {
                int_checked_op(op, a, b, it)
                    .ok_or_else(|| overflow_err("division"))?
            }
        }
        _ => {
            let (a, b) = (int_bits(a, it), int_bits(b, it));
            let r = match op {
                "add" => a.wrapping_add(b),
                "sub" => a.wrapping_sub(b),
                "mul" => a.wrapping_mul(b),
                _ => return Err(format!("unsupported wrapping op `{op}`")),
            };
            int_from_bits(r, it)
        }
    })
}

fn int_saturating_op(op: &str, a: i128, b: i128, it: IntTy) -> Result<i128, String> {
    if op == "div" && b == 0 {
        // saturating_div by zero panics in Rust.
        return Err(overflow_err("division by zero"));
    }
    if let Some(r) = int_checked_op(op, a, b, it) {
        return Ok(r);
    }
    // Overflow direction: sign of the exact result.
    let negative = match op {
        "add" => a < 0,
        "sub" => a < 0,
        "mul" | "div" => (a < 0) != (b < 0),
        _ => false,
    };
    Ok(if negative && it.signed {
        int_min(it)
    } else if op == "sub" && !it.signed {
        0
    } else {
        int_max(it)
    })
}

fn int_pow_checked(a: i128, exp: u32, it: IntTy) -> Option<i128> {
    let mut acc = int_from_bits(1, it);
    let mut base = a;
    let mut e = exp;
    while e > 0 {
        if e & 1 == 1 {
            acc = int_checked_op("mul", acc, base, it)?;
        }
        e >>= 1;
        if e > 0 {
            base = int_checked_op("mul", base, base, it)?;
        }
    }
    Some(acc)
}

fn int_pow_wrapping(a: i128, exp: u32, it: IntTy) -> i128 {
    let mut acc = 1u128;
    let mut base = int_bits(a, it);
    let mut e = exp;
    while e > 0 {
        if e & 1 == 1 {
            acc = acc.wrapping_mul(base);
        }
        e >>= 1;
        if e > 0 {
            base = base.wrapping_mul(base);
        }
    }
    int_from_bits(acc, it)
}

/// Shift amount argument: a u32 in Rust; a negative or
/// out-of-u32 const value cannot occur in valid Rust, so it
/// is an honest error here.
fn shift_amount(v: i128) -> Result<u32, String> {
    u32::try_from(v).map_err(|_| format!("const shift amount {v} is not a u32"))
}

fn int_shift(a: i128, amt: u32, it: IntTy, left: bool) -> i128 {
    // Caller checks amt < bits (or masks it for wrapping).
    if left {
        int_from_bits(int_bits(a, it) << amt, it)
    } else if it.signed {
        a >> amt
    } else {
        int_from_bits(int_bits(a, it) >> amt, it)
    }
}

fn swap_bytes(v: i128, it: IntTy) -> i128 {
    let bytes = (it.bits / 8) as usize;
    let b = int_bits(v, it).to_le_bytes();
    let mut out = [0u8; 16];
    for i in 0..bytes {
        out[i] = b[bytes - 1 - i];
    }
    int_from_bits(u128::from_le_bytes(out), it)
}

fn reverse_bits(v: i128, it: IntTy) -> i128 {
    let b = int_bits(v, it);
    let mut out = 0u128;
    for i in 0..it.bits {
        if (b >> i) & 1 == 1 {
            out |= 1u128 << (it.bits - 1 - i);
        }
    }
    int_from_bits(out, it)
}

fn isqrt_u128(n: u128) -> u128 {
    if n < 2 {
        return n;
    }
    let mut x = 1u128 << ((128 - n.leading_zeros() + 1) / 2);
    loop {
        let y = (x + n / x) / 2;
        if y >= x {
            return x;
        }
        x = y;
    }
}

/// Does `method` return Self (so the expected type of the
/// call is also the receiver type)?
fn int_method_returns_self(method: &str) -> bool {
    matches!(
        method,
        "next_power_of_two"
            | "saturating_add"
            | "saturating_sub"
            | "saturating_mul"
            | "saturating_div"
            | "saturating_pow"
            | "saturating_neg"
            | "saturating_abs"
            | "wrapping_add"
            | "wrapping_sub"
            | "wrapping_mul"
            | "wrapping_div"
            | "wrapping_rem"
            | "wrapping_pow"
            | "wrapping_neg"
            | "wrapping_abs"
            | "wrapping_shl"
            | "wrapping_shr"
            | "min"
            | "max"
            | "clamp"
            | "abs"
            | "pow"
            | "div_euclid"
            | "rem_euclid"
            | "div_ceil"
            | "rotate_left"
            | "rotate_right"
            | "swap_bytes"
            | "reverse_bits"
            | "to_le"
            | "to_be"
            | "from_le"
            | "from_be"
            | "signum"
            | "isqrt"
            | "midpoint"
    )
}

fn int_method_returns_option_self(method: &str) -> bool {
    matches!(
        method,
        "checked_add"
            | "checked_sub"
            | "checked_mul"
            | "checked_div"
            | "checked_rem"
            | "checked_div_euclid"
            | "checked_rem_euclid"
            | "checked_neg"
            | "checked_abs"
            | "checked_pow"
            | "checked_shl"
            | "checked_shr"
            | "checked_next_power_of_two"
            | "checked_isqrt"
    )
}

/// Expected type to evaluate the receiver of an integer
/// method call with, derived from the call's expected type.
fn int_method_recv_expected(method: &str, expected: Option<&Ty>) -> Option<Ty> {
    let expected = expected?;
    if int_method_returns_self(method) {
        return Some(expected.clone()).filter(|t| t.is_int());
    }
    if int_method_returns_option_self(method) {
        if let Ty::Option(elem) = expected {
            return Some((**elem).clone()).filter(|t| t.is_int());
        }
        return None;
    }
    if method == "unsigned_abs" {
        // Result is the unsigned twin of the receiver.
        if let Some(it) = expected.int() {
            return Some(Ty::Int(IntTy { signed: true, ..it }));
        }
    }
    None
}

/// Evaluate an integer method call. `recv`/`args` carry types
/// when known; width-sensitive methods with an unknown
/// receiver type fail rather than guess.
fn eval_int_method(
    recv: (i128, Option<IntTy>),
    method: &str,
    args: &[(i128, Option<IntTy>)],
) -> Result<ConstVal, String> {
    let (v, ty) = recv;
    let need_args = |n: usize| -> Result<(), String> {
        if args.len() == n {
            Ok(())
        } else {
            Err(format!(
                "integer method `{method}` expects {n} arg(s), got {}",
                args.len()
            ))
        }
    };
    let known = |what: &str| -> Result<IntTy, String> {
        ty.ok_or_else(|| {
            format!(
                "const integer method `{method}` needs the receiver type \
                 ({what} is width-dependent) and it is unknown here"
            )
        })
    };
    let signed_only = |it: IntTy| -> Result<IntTy, String> {
        if it.signed {
            Ok(it)
        } else {
            Err(format!(
                "integer method `{method}` does not exist on {}",
                it.name()
            ))
        }
    };
    let unsigned_only = |it: IntTy| -> Result<IntTy, String> {
        if it.signed {
            Err(format!(
                "integer method `{method}` does not exist on {}",
                it.name()
            ))
        } else {
            Ok(it)
        }
    };
    let u32_ty = IntTy::new(false, 32);
    let self_val = |r: i128, it: IntTy| ConstVal::Int(int_normalize(r, it), Some(it));

    match method {
        // ---- width-independent value methods ----
        "min" | "max" => {
            need_args(1)?;
            let ord = int_cmp(v, args[0].0, ty.or(args[0].1));
            let pick_recv = if method == "min" {
                ord != std::cmp::Ordering::Greater
            } else {
                ord != std::cmp::Ordering::Less
            };
            Ok(ConstVal::Int(if pick_recv { v } else { args[0].0 }, ty.or(args[0].1)))
        }
        "clamp" => {
            need_args(2)?;
            let t = ty.or(args[0].1).or(args[1].1);
            if int_cmp(args[0].0, args[1].0, t) == std::cmp::Ordering::Greater {
                return Err(overflow_err("clamp with min > max panics"));
            }
            let r = if int_cmp(v, args[0].0, t) == std::cmp::Ordering::Less {
                args[0].0
            } else if int_cmp(v, args[1].0, t) == std::cmp::Ordering::Greater {
                args[1].0
            } else {
                v
            };
            Ok(ConstVal::Int(r, t))
        }
        "midpoint" => {
            need_args(1)?;
            match ty.or(args[0].1) {
                Some(it) => {
                    // Exact midpoint, rounding toward negative
                    // infinity for unsigned and toward zero for
                    // signed (matching core).
                    let r = if it.signed {
                        // a/2 + b/2 with the odd-bit correction,
                        // avoiding i128 overflow at 128 bits.
                        let (a, b) = (v, args[0].0);
                        (a / 2) + (b / 2) + ((a % 2 + b % 2) / 2)
                    } else {
                        let (a, b) = (int_bits(v, it), int_bits(args[0].0, it));
                        return Ok(self_val(
                            int_from_bits((a & b) + ((a ^ b) >> 1), it),
                            it,
                        ));
                    };
                    Ok(self_val(r, it))
                }
                None => {
                    if v < 0 || args[0].0 < 0 {
                        return Err(format!(
                            "const integer method `midpoint` needs the receiver type"
                        ));
                    }
                    Ok(ConstVal::Int((v + args[0].0) / 2, None))
                }
            }
        }
        "is_positive" | "is_negative" | "signum" => {
            need_args(0)?;
            if let Some(it) = ty {
                signed_only(it)?;
            }
            // Unknown type: the value alone decides these, and
            // valid Rust source implies a signed receiver.
            Ok(match method {
                "is_positive" => ConstVal::Bool(v > 0),
                "is_negative" => ConstVal::Bool(v < 0),
                _ => ConstVal::Int(v.signum(), ty),
            })
        }
        "ilog2" | "ilog10" | "checked_ilog2" | "checked_ilog10" => {
            need_args(0)?;
            let checked = method.starts_with("checked_");
            let base10 = method.ends_with("10");
            if v <= 0 {
                if checked {
                    return Ok(ConstVal::Opt(None, Some(u32_ty)));
                }
                return Err(overflow_err(&format!(
                    "{method} of a non-positive value panics"
                )));
            }
            let r = if base10 {
                let mut n = v as u128;
                let mut c = 0i128;
                while n >= 10 {
                    n /= 10;
                    c += 1;
                }
                c
            } else {
                127 - (v as u128).leading_zeros() as i128
            };
            if checked {
                Ok(ConstVal::Opt(Some(r), Some(u32_ty)))
            } else {
                Ok(ConstVal::Int(r, Some(u32_ty)))
            }
        }
        "is_power_of_two" => {
            need_args(0)?;
            if let Some(it) = ty {
                unsigned_only(it)?;
                let b = int_bits(v, it);
                Ok(ConstVal::Bool(b != 0 && (b & (b - 1)) == 0))
            } else if v >= 0 {
                Ok(ConstVal::Bool(v != 0 && (v & (v - 1)) == 0))
            } else {
                Err("const `is_power_of_two` needs the receiver type".to_string())
            }
        }
        "is_multiple_of" => {
            need_args(1)?;
            if let Some(it) = ty {
                unsigned_only(it)?;
            }
            let (a, b) = (v, args[0].0);
            if a < 0 || b < 0 {
                return Err("const `is_multiple_of` needs the receiver type".to_string());
            }
            Ok(ConstVal::Bool(if b == 0 { a == 0 } else { a % b == 0 }))
        }
        "count_ones" | "trailing_zeros" | "trailing_ones"
            if ty.is_none() && v >= 0 && (method != "trailing_zeros" || v != 0) =>
        {
            need_args(0)?;
            let b = v as u128;
            let r = match method {
                "count_ones" => b.count_ones(),
                "trailing_zeros" => b.trailing_zeros(),
                _ => b.trailing_ones(),
            };
            Ok(ConstVal::Int(r as i128, Some(u32_ty)))
        }
        "abs" | "unsigned_abs" if ty.is_none() && v >= 0 => {
            need_args(0)?;
            Ok(ConstVal::Int(v, None))
        }
        "div_euclid" | "rem_euclid" if ty.is_none() => {
            need_args(1)?;
            let b = args[0].0;
            if b == 0 {
                return Err(overflow_err("division by zero"));
            }
            if v == i128::MIN && b == -1 {
                return Err(overflow_err("euclid division overflow"));
            }
            Ok(ConstVal::Int(
                if method == "div_euclid" {
                    v.div_euclid(b)
                } else {
                    v.rem_euclid(b)
                },
                None,
            ))
        }

        // ---- next_power_of_two (unsigned only) ----
        "next_power_of_two" | "checked_next_power_of_two" => {
            need_args(0)?;
            let it = unsigned_only(known("the overflow boundary")?)?;
            let b = int_bits(v, it);
            let r = if b <= 1 {
                Some(1u128)
            } else {
                let shift = 128 - (b - 1).leading_zeros();
                if shift >= it.bits as u32 {
                    None
                } else {
                    Some(1u128 << shift)
                }
            };
            match (method, r) {
                ("checked_next_power_of_two", r) => Ok(ConstVal::Opt(
                    r.map(|x| int_from_bits(x, it)),
                    Some(it),
                )),
                (_, Some(x)) => Ok(self_val(int_from_bits(x, it), it)),
                (_, None) => Err(overflow_err(
                    "next_power_of_two past the highest power of two",
                )),
            }
        }

        // ---- bit counts ----
        "count_ones" | "count_zeros" | "leading_zeros" | "trailing_zeros"
        | "leading_ones" | "trailing_ones" => {
            need_args(0)?;
            let it = known("the bit width")?;
            let b = int_bits(v, it);
            let bits = it.bits as u32;
            let r = match method {
                "count_ones" => b.count_ones(),
                "count_zeros" => bits - b.count_ones(),
                "leading_zeros" => {
                    if b == 0 {
                        bits
                    } else {
                        b.leading_zeros() - (128 - bits)
                    }
                }
                "trailing_zeros" => {
                    if b == 0 {
                        bits
                    } else {
                        b.trailing_zeros()
                    }
                }
                "leading_ones" => {
                    let inv = (!b) & int_mask(it.bits);
                    if inv == 0 {
                        bits
                    } else {
                        inv.leading_zeros() - (128 - bits)
                    }
                }
                _ => {
                    if b == int_mask(it.bits) {
                        bits
                    } else {
                        b.trailing_ones()
                    }
                }
            };
            Ok(ConstVal::Int(r as i128, Some(u32_ty)))
        }

        // ---- checked_* -> Option<Self> ----
        "checked_add" | "checked_sub" | "checked_mul" | "checked_div"
        | "checked_rem" | "checked_div_euclid" | "checked_rem_euclid" => {
            need_args(1)?;
            let it = known("the overflow boundary")?;
            let op = method.strip_prefix("checked_").unwrap();
            Ok(ConstVal::Opt(
                int_checked_op(op, v, args[0].0, it),
                Some(it),
            ))
        }
        "checked_neg" => {
            need_args(0)?;
            let it = known("the overflow boundary")?;
            let r = if it.signed {
                if v == int_min(it) {
                    None
                } else {
                    Some(-v)
                }
            } else if v == 0 {
                Some(0)
            } else {
                None
            };
            Ok(ConstVal::Opt(r, Some(it)))
        }
        "checked_abs" => {
            need_args(0)?;
            let it = signed_only(known("the overflow boundary")?)?;
            Ok(ConstVal::Opt(
                if v == int_min(it) { None } else { Some(v.abs()) },
                Some(it),
            ))
        }
        "checked_pow" => {
            need_args(1)?;
            let it = known("the overflow boundary")?;
            Ok(ConstVal::Opt(
                int_pow_checked(v, shift_amount(args[0].0)?, it),
                Some(it),
            ))
        }
        "checked_shl" | "checked_shr" => {
            need_args(1)?;
            let it = known("the bit width")?;
            let amt = shift_amount(args[0].0)?;
            Ok(ConstVal::Opt(
                if amt >= it.bits as u32 {
                    None
                } else {
                    Some(int_shift(v, amt, it, method == "checked_shl"))
                },
                Some(it),
            ))
        }
        "checked_isqrt" => {
            need_args(0)?;
            let it = known("the sign")?;
            if it.signed && v < 0 {
                return Ok(ConstVal::Opt(None, Some(it)));
            }
            let r = isqrt_u128(int_bits(v, it));
            Ok(ConstVal::Opt(Some(int_from_bits(r, it)), Some(it)))
        }

        // ---- saturating_* ----
        "saturating_add" | "saturating_sub" | "saturating_mul"
        | "saturating_div" => {
            need_args(1)?;
            let it = known("the saturation boundary")?;
            let op = method.strip_prefix("saturating_").unwrap();
            Ok(self_val(int_saturating_op(op, v, args[0].0, it)?, it))
        }
        "saturating_pow" => {
            need_args(1)?;
            let it = known("the saturation boundary")?;
            let exp = shift_amount(args[0].0)?;
            match int_pow_checked(v, exp, it) {
                Some(r) => Ok(self_val(r, it)),
                None => Ok(self_val(
                    if it.signed && v < 0 && exp % 2 == 1 {
                        int_min(it)
                    } else {
                        int_max(it)
                    },
                    it,
                )),
            }
        }
        "saturating_neg" => {
            need_args(0)?;
            let it = known("the saturation boundary")?;
            Ok(self_val(
                if it.signed {
                    if v == int_min(it) {
                        int_max(it)
                    } else {
                        -v
                    }
                } else {
                    0
                },
                it,
            ))
        }
        "saturating_abs" => {
            need_args(0)?;
            let it = signed_only(known("the saturation boundary")?)?;
            Ok(self_val(
                if v == int_min(it) {
                    int_max(it)
                } else {
                    v.abs()
                },
                it,
            ))
        }

        // ---- wrapping_* ----
        "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "wrapping_div"
        | "wrapping_rem" => {
            need_args(1)?;
            let it = known("the wrap width")?;
            let op = method.strip_prefix("wrapping_").unwrap();
            Ok(self_val(int_wrapping_op(op, v, args[0].0, it)?, it))
        }
        "wrapping_pow" => {
            need_args(1)?;
            let it = known("the wrap width")?;
            Ok(self_val(
                int_pow_wrapping(v, shift_amount(args[0].0)?, it),
                it,
            ))
        }
        "wrapping_neg" => {
            need_args(0)?;
            let it = known("the wrap width")?;
            Ok(self_val(int_from_bits(int_bits(v, it).wrapping_neg(), it), it))
        }
        "wrapping_abs" => {
            need_args(0)?;
            let it = signed_only(known("the wrap width")?)?;
            Ok(self_val(
                if v == int_min(it) { v } else { v.abs() },
                it,
            ))
        }
        "wrapping_shl" | "wrapping_shr" => {
            need_args(1)?;
            let it = known("the bit width")?;
            let amt = shift_amount(args[0].0)? % it.bits as u32;
            Ok(self_val(int_shift(v, amt, it, method == "wrapping_shl"), it))
        }

        // ---- overflowing_* -> (Self, bool) ----
        "overflowing_add" | "overflowing_sub" | "overflowing_mul"
        | "overflowing_div" | "overflowing_rem" => {
            need_args(1)?;
            let it = known("the overflow boundary")?;
            let op = method.strip_prefix("overflowing_").unwrap();
            let wrapped = int_wrapping_op(op, v, args[0].0, it)?;
            let overflowed = int_checked_op(op, v, args[0].0, it).is_none();
            Ok(ConstVal::Tuple(vec![
                self_val(wrapped, it),
                ConstVal::Bool(overflowed),
            ]))
        }
        "overflowing_neg" | "overflowing_abs" => {
            need_args(0)?;
            let it = known("the overflow boundary")?;
            if method == "overflowing_abs" {
                signed_only(it)?;
            }
            let (r, ov) = if method == "overflowing_neg" {
                (
                    int_from_bits(int_bits(v, it).wrapping_neg(), it),
                    if it.signed { v == int_min(it) } else { v != 0 },
                )
            } else if v == int_min(it) {
                (v, true)
            } else {
                (v.abs(), false)
            };
            Ok(ConstVal::Tuple(vec![self_val(r, it), ConstVal::Bool(ov)]))
        }
        "overflowing_pow" => {
            need_args(1)?;
            let it = known("the overflow boundary")?;
            let exp = shift_amount(args[0].0)?;
            let ov = int_pow_checked(v, exp, it).is_none();
            Ok(ConstVal::Tuple(vec![
                self_val(int_pow_wrapping(v, exp, it), it),
                ConstVal::Bool(ov),
            ]))
        }
        "overflowing_shl" | "overflowing_shr" => {
            need_args(1)?;
            let it = known("the bit width")?;
            let amt = shift_amount(args[0].0)?;
            let ov = amt >= it.bits as u32;
            let r = int_shift(
                v,
                amt % it.bits as u32,
                it,
                method == "overflowing_shl",
            );
            Ok(ConstVal::Tuple(vec![self_val(r, it), ConstVal::Bool(ov)]))
        }

        // ---- plain panicking-on-overflow methods ----
        "abs" => {
            need_args(0)?;
            let it = signed_only(known("the overflow boundary")?)?;
            if v == int_min(it) {
                return Err(overflow_err("abs of MIN"));
            }
            Ok(self_val(v.abs(), it))
        }
        "unsigned_abs" => {
            need_args(0)?;
            let it = signed_only(known("the result width")?)?;
            let out = IntTy { signed: false, ..it };
            let mag = if v == int_min(it) {
                int_bits(v, it)
            } else {
                v.unsigned_abs() as u128
            };
            Ok(ConstVal::Int(int_from_bits(mag, out), Some(out)))
        }
        "pow" => {
            need_args(1)?;
            let it = known("the overflow boundary")?;
            match int_pow_checked(v, shift_amount(args[0].0)?, it) {
                Some(r) => Ok(self_val(r, it)),
                None => Err(overflow_err("pow")),
            }
        }
        "div_euclid" | "rem_euclid" | "div_ceil" => {
            need_args(1)?;
            let it = known("the overflow boundary")?;
            if method == "div_ceil" {
                unsigned_only(it)?;
                let (a, b) = (int_bits(v, it), int_bits(args[0].0, it));
                if b == 0 {
                    return Err(overflow_err("division by zero"));
                }
                let r = a / b + u128::from(a % b != 0);
                return Ok(self_val(int_from_bits(r, it), it));
            }
            match int_checked_op(method, v, args[0].0, it) {
                Some(r) => Ok(self_val(r, it)),
                None => Err(overflow_err(method)),
            }
        }
        "isqrt" => {
            need_args(0)?;
            let it = known("the sign")?;
            if it.signed && v < 0 {
                return Err(overflow_err("isqrt of a negative value panics"));
            }
            Ok(self_val(
                int_from_bits(isqrt_u128(int_bits(v, it)), it),
                it,
            ))
        }
        "rotate_left" | "rotate_right" => {
            need_args(1)?;
            let it = known("the bit width")?;
            let amt = shift_amount(args[0].0)? % it.bits as u32;
            let b = int_bits(v, it);
            let r = if amt == 0 {
                b
            } else if method == "rotate_left" {
                ((b << amt) | (b >> (it.bits as u32 - amt))) & int_mask(it.bits)
            } else {
                ((b >> amt) | (b << (it.bits as u32 - amt))) & int_mask(it.bits)
            };
            Ok(self_val(int_from_bits(r, it), it))
        }
        "swap_bytes" | "to_be" | "from_be" => {
            need_args(0)?;
            let it = known("the byte width")?;
            Ok(self_val(swap_bytes(v, it), it))
        }
        // The frontend targets little-endian hosts
        // (x86_64 / wasm32), where to_le/from_le are identity.
        "to_le" | "from_le" => {
            need_args(0)?;
            let it = known("the byte width")?;
            Ok(self_val(v, it))
        }
        "reverse_bits" => {
            need_args(0)?;
            let it = known("the bit width")?;
            Ok(self_val(reverse_bits(v, it), it))
        }
        _ => Err(format!(
            "unsupported integer method `{method}` in const expr{}",
            ty.map(|it| format!(" on {}", it.name()))
                .unwrap_or_default()
        )),
    }
}

type ConstTypes<'a> = Option<&'a FastMap<String, Ty>>;

fn const_type_lookup(types: ConstTypes, key: &str) -> Option<IntTy> {
    types?.get(key).and_then(|t| t.int())
}

fn eval_const_path(
    segs: &[String],
    consts: &FastMap<String, i128>,
    types: ConstTypes,
) -> Result<ConstVal, String> {
    if segs.len() == 1 {
        let name = &segs[0];
        // Module name map resolves a bare duplicate const to
        // its qualified key; value and type come from the
        // same key so they cannot disagree.
        for key in [resolve_name(name), name.clone()] {
            if let Some(v) = const_lookup(consts, &key) {
                return Ok(ConstVal::Int(v, const_type_lookup(types, &key)));
            }
        }
        // Unique qualified key with this last segment
        // (alias-expansion const args evaluated outside
        // their defining module's name map).
        let suffix = format!("::{name}");
        let mut found: Option<(String, i128)> = None;
        for (k, v) in consts {
            if k.ends_with(&suffix) {
                // Bare + qualified keys of one definition
                // (or same-value duplicates) agree; only a
                // value/type disagreement is ambiguous.
                if let Some((fk, fv)) = &found {
                    if fv != v
                        || const_type_lookup(types, fk)
                            != const_type_lookup(types, k)
                    {
                        return Err(format!("ambiguous const `{name}`"));
                    }
                    continue;
                }
                found = Some((k.clone(), *v));
            }
        }
        if let Some((k, v)) = found {
            return Ok(ConstVal::Int(v, const_type_lookup(types, &k)));
        }
        return Err(format!("unknown const `{name}`"));
    }
    // Associated const of an integer type: u32::MAX etc.
    if segs.len() >= 2 {
        if let Some(it) = int_ty_from_name(&segs[segs.len() - 2]) {
            let assoc = segs[segs.len() - 1].as_str();
            let v = match assoc {
                "MAX" => int_max(it),
                "MIN" => int_min(it),
                "BITS" => it.bits as i128,
                _ => {
                    return Err(format!(
                        "unsupported const path `{}::{assoc}`",
                        segs[segs.len() - 2]
                    ))
                }
            };
            let ty = if assoc == "BITS" {
                IntTy::new(false, 32)
            } else {
                it
            };
            return Ok(ConstVal::Int(v, Some(ty)));
        }
    }
    // Qualified const path: keys are module path joined with
    // the name (no `crate::` prefix).
    let start = if segs[0] == "crate" { 1 } else { 0 };
    let key = segs[start..].join("::");
    if let Some(v) = const_lookup(consts, &key) {
        return Ok(ConstVal::Int(v, const_type_lookup(types, &key)));
    }
    // Relative path: accept a unique suffix match.
    let suffix = format!("::{key}");
    let mut found: Option<(String, i128)> = None;
    for (k, v) in consts {
        if k.ends_with(&suffix) {
            if let Some((fk, fv)) = &found {
                if fv != v
                    || const_type_lookup(types, fk) != const_type_lookup(types, k)
                {
                    return Err(format!("ambiguous const path `{key}`"));
                }
                continue;
            }
            found = Some((k.clone(), *v));
        }
    }
    if let Some((k, v)) = found {
        return Ok(ConstVal::Int(v, const_type_lookup(types, &k)));
    }
    // Bare-name keys: a unique const with this last segment
    // (qualified path into a module whose consts are keyed
    // bare because they are unique).
    let last = segs[segs.len() - 1].clone();
    let mut bare: Option<(String, i128)> = None;
    for (k, v) in consts {
        if k == &last || k.ends_with(&format!("::{last}")) {
            if let Some((fk, fv)) = &bare {
                if fv != v
                    || const_type_lookup(types, fk) != const_type_lookup(types, k)
                {
                    return Err(format!("ambiguous const path `{key}`"));
                }
                continue;
            }
            bare = Some((k.clone(), *v));
        }
    }
    match bare {
        Some((k, v)) => Ok(ConstVal::Int(v, const_type_lookup(types, &k))),
        None => Err(format!("unknown const path `{key}`")),
    }
}

fn eval_const_block(
    block: &syn::Block,
    consts: &FastMap<String, i128>,
    types: ConstTypes,
    expected: Option<&Ty>,
) -> Result<ConstVal, String> {
    // Simple `let` bindings thread through a cloned env;
    // anything else must be the trailing expression.
    let mut local_consts: Option<FastMap<String, i128>> = None;
    let mut local_types: Option<FastMap<String, Ty>> = None;
    for stmt in &block.stmts {
        match stmt {
            syn::Stmt::Local(local) => {
                let (pat, ann_ty) = match &local.pat {
                    syn::Pat::Ident(pat) => (pat, None),
                    syn::Pat::Type(pt) => match &*pt.pat {
                        syn::Pat::Ident(pat) => (pat, Some(&*pt.ty)),
                        _ => {
                            return Err(
                                "unsupported const block let pattern".to_string()
                            )
                        }
                    },
                    _ => {
                        return Err("unsupported const block let pattern".to_string())
                    }
                };
                if pat.by_ref.is_some() || pat.subpat.is_some() {
                    return Err("unsupported const block let pattern".to_string());
                }
                let Some(init) = &local.init else {
                    return Err("unsupported const block let without init".to_string());
                };
                if init.diverge.is_some() {
                    return Err("unsupported const block let-else".to_string());
                }
                let ann = match ann_ty {
                    Some(t) => resolve_type_with_generics(
                        t,
                        consts,
                        &FastSet::default(),
                        &FastSet::default(),
                        None,
                        &FastSet::default(),
                        &FastSet::default(),
                        &std::collections::BTreeMap::default(),
                    )
                    .ok(),
                    None => None,
                };
                let cenv = local_consts.as_ref().unwrap_or(consts);
                let tenv = local_types.as_ref().map(|m| m as &FastMap<String, Ty>).or(types);
                let val = eval_const_value(&init.expr, cenv, tenv, ann.as_ref())?;
                let (v, t) = val.as_int()?;
                let name = pat.ident.to_string();
                local_consts
                    .get_or_insert_with(|| consts.clone())
                    .insert(name.clone(), v);
                if let Some(t) = ann.or_else(|| t.map(Ty::Int)) {
                    let map = local_types.get_or_insert_with(|| {
                        types.cloned().unwrap_or_default()
                    });
                    map.insert(name, t);
                }
            }
            syn::Stmt::Expr(e, None) => {
                let cenv = local_consts.as_ref().unwrap_or(consts);
                let tenv = local_types.as_ref().map(|m| m as &FastMap<String, Ty>).or(types);
                return eval_const_value(e, cenv, tenv, expected);
            }
            _ => return Err("unsupported const block".to_string()),
        }
    }
    Err("unsupported const block".to_string())
}

/// Evaluate the operands of a binary op, unifying types: the
/// expected type flows to arithmetic operands, and a typed
/// operand re-types an untyped one (re-evaluating it, which
/// is pure) so width-sensitive subexpressions see the width
/// valid Rust would give them.
fn eval_const_operands(
    b: &syn::ExprBinary,
    consts: &FastMap<String, i128>,
    types: ConstTypes,
    expected: Option<&Ty>,
    arith: bool,
) -> Result<((i128, Option<IntTy>), (i128, Option<IntTy>)), String> {
    let shift = matches!(b.op, syn::BinOp::Shl(_) | syn::BinOp::Shr(_));
    // Operands are not typed from the expected result type:
    // in `(1 + (x as u8))` assigned to usize, the addition is
    // u8. The expected type only fills in the result type
    // when neither operand determines it (see callers), which
    // is exact in valid Rust for a directly-assigned result.
    let _ = (expected, arith);
    let l = eval_const_value(&b.left, consts, types, None)?.as_int()?;
    let rexp = if shift {
        Some(Ty::Int(IntTy::new(false, 32)))
    } else {
        l.1.map(Ty::Int)
    };
    let r = eval_const_value(&b.right, consts, types, rexp.as_ref())?.as_int()?;
    let l = if l.1.is_none() && r.1.is_some() && !shift {
        eval_const_value(&b.left, consts, types, r.1.map(Ty::Int).as_ref())?
            .as_int()?
    } else {
        l
    };
    Ok((l, r))
}

fn eval_const_binary(
    b: &syn::ExprBinary,
    consts: &FastMap<String, i128>,
    types: ConstTypes,
    expected: Option<&Ty>,
) -> Result<ConstVal, String> {
    use syn::BinOp::*;
    match b.op {
        And(_) | Or(_) => {
            let l = eval_const_value(&b.left, consts, types, Some(&Ty::Bool))?;
            let r = eval_const_value(&b.right, consts, types, Some(&Ty::Bool))?;
            let (l, _) = l.as_int()?;
            let (r, _) = r.as_int()?;
            Ok(ConstVal::Bool(if matches!(b.op, And(_)) {
                l != 0 && r != 0
            } else {
                l != 0 || r != 0
            }))
        }
        Eq(_) | Ne(_) | Lt(_) | Le(_) | Gt(_) | Ge(_) => {
            let (l, r) = eval_const_operands(b, consts, types, None, false)?;
            let ord = int_cmp(l.0, r.0, l.1.or(r.1));
            use std::cmp::Ordering::*;
            let v = match b.op {
                Eq(_) => ord == Equal,
                Ne(_) => ord != Equal,
                Lt(_) => ord == Less,
                Le(_) => ord != Greater,
                Gt(_) => ord == Greater,
                _ => ord != Less,
            };
            Ok(ConstVal::Bool(v))
        }
        Shl(_) | Shr(_) => {
            let (l, r) = eval_const_operands(b, consts, types, expected, true)?;
            let amt = shift_amount(r.0)?;
            match l.1.or_else(|| expected.and_then(|t| t.int())) {
                Some(it) => {
                    if amt >= it.bits as u32 {
                        return Err(overflow_err("shift amount >= bit width"));
                    }
                    Ok(ConstVal::Int(
                        int_shift(l.0, amt, it, matches!(b.op, Shl(_))),
                        Some(it),
                    ))
                }
                None => {
                    if amt >= 128 {
                        return Err(overflow_err("shift amount >= bit width"));
                    }
                    let v = if matches!(b.op, Shl(_)) {
                        // Bits shifted out are discarded in
                        // Rust const shifts; only the amount
                        // is checked.
                        l.0.wrapping_shl(amt)
                    } else {
                        l.0 >> amt
                    };
                    Ok(ConstVal::Int(v, None))
                }
            }
        }
        Add(_) | Sub(_) | Mul(_) | Div(_) | Rem(_) => {
            let (l, r) = eval_const_operands(b, consts, types, expected, true)?;
            let op = match b.op {
                Add(_) => "add",
                Sub(_) => "sub",
                Mul(_) => "mul",
                Div(_) => "div",
                _ => "rem",
            };
            match l.1.or(r.1).or_else(|| expected.and_then(|t| t.int())) {
                Some(it) => match int_checked_op(op, l.0, r.0, it) {
                    Some(v) => Ok(ConstVal::Int(v, Some(it))),
                    None => Err(overflow_err(&format!(
                        "{op} on {} ({} , {})",
                        it.name(),
                        l.0,
                        r.0
                    ))),
                },
                None => {
                    let v = match op {
                        "add" => l.0.checked_add(r.0),
                        "sub" => l.0.checked_sub(r.0),
                        "mul" => l.0.checked_mul(r.0),
                        "div" => l.0.checked_div(r.0),
                        _ => l.0.checked_rem(r.0),
                    };
                    match v {
                        Some(v) => Ok(ConstVal::Int(v, None)),
                        None => Err(overflow_err(op)),
                    }
                }
            }
        }
        BitAnd(_) | BitOr(_) | BitXor(_) => {
            let (l, r) = eval_const_operands(b, consts, types, expected, true)?;
            let v = match b.op {
                BitAnd(_) => l.0 & r.0,
                BitOr(_) => l.0 | r.0,
                _ => l.0 ^ r.0,
            };
            match l.1.or(r.1).or_else(|| expected.and_then(|t| t.int())) {
                Some(it) => Ok(ConstVal::Int(int_normalize(v, it), Some(it))),
                None => Ok(ConstVal::Int(v, None)),
            }
        }
        _ => Err("unsupported binary op in const expr".to_string()),
    }
}

fn eval_const_method_call(
    m: &syn::ExprMethodCall,
    consts: &FastMap<String, i128>,
    types: ConstTypes,
    expected: Option<&Ty>,
) -> Result<ConstVal, String> {
    let method = m.method.to_string();
    // Option methods on a checked_* (or Some/None) receiver.
    if matches!(
        method.as_str(),
        "unwrap" | "unwrap_or" | "unwrap_or_default" | "expect" | "is_some"
            | "is_none"
    ) {
        let recv_exp = expected.map(|t| Ty::Option(Box::new(t.clone())));
        let recv = eval_const_value(&m.receiver, consts, types, recv_exp.as_ref())?;
        let ConstVal::Opt(v, t) = recv else {
            return Err(format!(
                "const method `{method}` on a non-Option value"
            ));
        };
        return match method.as_str() {
            "is_some" => Ok(ConstVal::Bool(v.is_some())),
            "is_none" => Ok(ConstVal::Bool(v.is_none())),
            "unwrap" | "expect" => match v {
                Some(v) => Ok(ConstVal::Int(v, t)),
                None => Err(overflow_err("unwrap of None in const expr")),
            },
            "unwrap_or_default" => Ok(ConstVal::Int(v.unwrap_or(0), t)),
            _ => {
                // unwrap_or: the default is only evaluated in
                // Rust when the Option is None... actually the
                // argument is evaluated eagerly; a panicking
                // default panics either way in const eval.
                if m.args.len() != 1 {
                    return Err("unwrap_or expects one arg".to_string());
                }
                let d = eval_const_value(
                    &m.args[0],
                    consts,
                    types,
                    t.map(Ty::Int).as_ref(),
                )?
                .as_int()?;
                Ok(ConstVal::Int(v.unwrap_or(d.0), t.or(d.1)))
            }
        };
    }
    let recv_exp = int_method_recv_expected(&method, expected);
    let recv = eval_const_value(&m.receiver, consts, types, recv_exp.as_ref())?
        .as_int()?;
    // Argument expected types: Self for binary-style methods,
    // u32 for pow/shift/rotate amounts, (Self, Self) for clamp.
    let arg_exp: Vec<Option<Ty>> = match method.as_str() {
        "pow" | "checked_pow" | "saturating_pow" | "wrapping_pow"
        | "overflowing_pow" | "checked_shl" | "checked_shr" | "wrapping_shl"
        | "wrapping_shr" | "overflowing_shl" | "overflowing_shr"
        | "rotate_left" | "rotate_right" => {
            vec![Some(Ty::Int(IntTy::new(false, 32)))]
        }
        _ => vec![recv.1.map(Ty::Int); m.args.len()],
    };
    let mut args = Vec::new();
    for (i, a) in m.args.iter().enumerate() {
        let exp = arg_exp.get(i).and_then(|e| e.as_ref());
        args.push(eval_const_value(a, consts, types, exp)?.as_int()?);
    }
    // An untyped receiver with a typed argument (min/max and
    // friends) takes the argument's type in valid Rust;
    // re-evaluate it typed so width-sensitive methods work.
    let recv = if recv.1.is_none() {
        match args.iter().find_map(|a| a.1) {
            Some(it) if !matches!(
                method.as_str(),
                "pow" | "checked_pow" | "saturating_pow" | "wrapping_pow"
                    | "overflowing_pow" | "checked_shl" | "checked_shr"
                    | "wrapping_shl" | "wrapping_shr" | "overflowing_shl"
                    | "overflowing_shr" | "rotate_left" | "rotate_right"
            ) =>
            {
                eval_const_value(&m.receiver, consts, types, Some(&Ty::Int(it)))?
                    .as_int()?
            }
            _ => recv,
        }
    } else {
        recv
    };
    eval_int_method(recv, &method, &args)
}

fn eval_const_value(
    expr: &syn::Expr,
    consts: &FastMap<String, i128>,
    types: ConstTypes,
    expected: Option<&Ty>,
) -> Result<ConstVal, String> {
    match expr {
        syn::Expr::Lit(l) => match &l.lit {
            syn::Lit::Int(i) => {
                let ty = int_ty_from_name(i.suffix())
                    .or_else(|| expected.and_then(|t| t.int()));
                let v = i
                    .base10_parse::<u128>()
                    .map_err(|e| format!("bad int literal {}: {e}", quote::quote!(#i)))?;
                match ty {
                    Some(it) => {
                        if v > int_mask(it.bits)
                            || (it.signed
                                && v > (int_max(it) as u128))
                        {
                            return Err(overflow_err(&format!(
                                "literal {v} does not fit {}",
                                it.name()
                            )));
                        }
                        Ok(ConstVal::Int(int_from_bits(v, it), Some(it)))
                    }
                    None => Ok(ConstVal::Int(v as i128, None)),
                }
            }
            syn::Lit::Bool(b) => Ok(ConstVal::Bool(b.value)),
            _ => Err("expected integer literal".to_string()),
        },
        syn::Expr::Path(p) => {
            let segs: Vec<String> = p
                .path
                .segments
                .iter()
                .map(|x| x.ident.to_string())
                .collect();
            if segs.len() == 1 && segs[0] == "None" {
                let t = expected.and_then(|t| match t {
                    Ty::Option(elem) => elem.int(),
                    _ => None,
                });
                return Ok(ConstVal::Opt(None, t));
            }
            eval_const_path(&segs, consts, types)
        }
        syn::Expr::Unary(u) => {
            // -128i8: the literal magnitude alone does not
            // fit i8, so parse it directly under the negation.
            if matches!(u.op, syn::UnOp::Neg(_)) {
                let mut inner: &syn::Expr = &u.expr;
                loop {
                    match inner {
                        syn::Expr::Paren(p) => inner = &p.expr,
                        syn::Expr::Group(g) => inner = &g.expr,
                        _ => break,
                    }
                }
                if let syn::Expr::Lit(l) = inner {
                    if let syn::Lit::Int(i) = &l.lit {
                        let ty = int_ty_from_name(i.suffix())
                            .or_else(|| expected.and_then(|t| t.int()));
                        let mag = i.base10_parse::<u128>().map_err(|e| {
                            format!("bad int literal {}: {e}", quote::quote!(#i))
                        })?;
                        let v = (mag as i128).checked_neg().ok_or_else(|| {
                            overflow_err("negated literal")
                        })?;
                        if let Some(it) = ty {
                            if !it.signed || !int_in_range(v, it) {
                                return Err(overflow_err(&format!(
                                    "literal -{mag} does not fit {}",
                                    it.name()
                                )));
                            }
                        }
                        return Ok(ConstVal::Int(v, ty));
                    }
                }
            }
            let val = eval_const_value(&u.expr, consts, types, expected)?;
            match u.op {
                syn::UnOp::Neg(_) => {
                    let (v, t) = val.as_int()?;
                    match t {
                        Some(it) => {
                            if !it.signed && v != 0 {
                                return Err(overflow_err("negation of unsigned"));
                            }
                            if it.signed && v == int_min(it) {
                                return Err(overflow_err("negation of MIN"));
                            }
                            Ok(ConstVal::Int(-v, Some(it)))
                        }
                        None => Ok(ConstVal::Int(
                            v.checked_neg()
                                .ok_or_else(|| overflow_err("negation"))?,
                            None,
                        )),
                    }
                }
                syn::UnOp::Not(_) => match val {
                    ConstVal::Bool(b) => Ok(ConstVal::Bool(!b)),
                    other => {
                        let (v, t) = other.as_int()?;
                        match t {
                            Some(it) => Ok(ConstVal::Int(
                                int_from_bits(!int_bits(v, it), it),
                                Some(it),
                            )),
                            None => Ok(ConstVal::Int(!v, None)),
                        }
                    }
                },
                _ => Err("unsupported unary op in const expr".to_string()),
            }
        }
        syn::Expr::Binary(b) => eval_const_binary(b, consts, types, expected),
        syn::Expr::Paren(p) => eval_const_value(&p.expr, consts, types, expected),
        syn::Expr::Group(g) => eval_const_value(&g.expr, consts, types, expected),
        syn::Expr::Cast(c) => {
            let target = resolve_type_with_generics(
                &c.ty,
                consts,
                &FastSet::default(),
                &FastSet::default(),
                None,
                &FastSet::default(),
                &FastSet::default(),
                &std::collections::BTreeMap::default(),
            )?;
            // The cast target is not the operand type; do not
            // propagate it as the expected type.
            let val = eval_const_value(&c.expr, consts, types, None)?;
            let (v, _) = val.as_int()?;
            match target {
                Ty::Int(it) => Ok(ConstVal::Int(int_normalize(v, it), Some(it))),
                Ty::Bool => Err("const cast to bool is not valid Rust".to_string()),
                other => Err(format!(
                    "unsupported const cast target {}",
                    other.key()
                )),
            }
        }
        syn::Expr::MethodCall(m) => {
            eval_const_method_call(m, consts, types, expected)
        }
        syn::Expr::Call(c) => {
            let syn::Expr::Path(p) = &*c.func else {
                return Err(format!(
                    "unsupported const call: {}",
                    quote::quote!(#expr)
                ));
            };
            let segs: Vec<String> = p
                .path
                .segments
                .iter()
                .map(|x| x.ident.to_string())
                .collect();
            if segs.len() == 1 && segs[0] == "Some" && c.args.len() == 1 {
                let elem_exp = expected.and_then(|t| match t {
                    Ty::Option(elem) => Some((**elem).clone()),
                    _ => None,
                });
                let (v, t) =
                    eval_const_value(&c.args[0], consts, types, elem_exp.as_ref())?
                        .as_int()?;
                return Ok(ConstVal::Opt(Some(v), t));
            }
            // core::cmp::min/max(a, b)
            if segs.len() >= 2
                && segs[segs.len() - 2] == "cmp"
                && matches!(segs[segs.len() - 1].as_str(), "min" | "max")
                && c.args.len() == 2
            {
                let a = eval_const_value(&c.args[0], consts, types, expected)?
                    .as_int()?;
                let b = eval_const_value(
                    &c.args[1],
                    consts,
                    types,
                    a.1.map(Ty::Int).as_ref().or(expected),
                )?
                .as_int()?;
                return eval_int_method(a, &segs[segs.len() - 1], &[b]);
            }
            // UFCS: usize::next_power_of_two(x),
            // u32::checked_add(a, b), ...
            if segs.len() >= 2 {
                if let Some(it) = int_ty_from_name(&segs[segs.len() - 2]) {
                    let method = segs[segs.len() - 1].clone();
                    if c.args.is_empty() {
                        return Err(format!(
                            "const UFCS call `{method}` needs a receiver arg"
                        ));
                    }
                    let recv = eval_const_value(
                        &c.args[0],
                        consts,
                        types,
                        Some(&Ty::Int(it)),
                    )?
                    .as_int()?;
                    let recv = (recv.0, Some(it));
                    let mut args = Vec::new();
                    for a in c.args.iter().skip(1) {
                        args.push(
                            eval_const_value(a, consts, types, Some(&Ty::Int(it)))?
                                .as_int()?,
                        );
                    }
                    return eval_int_method(recv, &method, &args);
                }
            }
            Err(format!("unsupported const call: {}", quote::quote!(#expr)))
        }
        syn::Expr::Tuple(t) => {
            let mut vals = Vec::new();
            for e in &t.elems {
                vals.push(eval_const_value(e, consts, types, None)?);
            }
            Ok(ConstVal::Tuple(vals))
        }
        syn::Expr::Field(f) => {
            let base = eval_const_value(&f.base, consts, types, None)?;
            match (base, &f.member) {
                (ConstVal::Tuple(vals), syn::Member::Unnamed(i)) => vals
                    .into_iter()
                    .nth(i.index as usize)
                    .ok_or_else(|| "const tuple index out of range".to_string()),
                _ => Err(format!(
                    "unsupported const field access: {}",
                    quote::quote!(#expr)
                )),
            }
        }
        syn::Expr::Block(b) => eval_const_block(&b.block, consts, types, expected),
        syn::Expr::If(i) => {
            let (c, _) =
                eval_const_value(&i.cond, consts, types, Some(&Ty::Bool))?
                    .as_int()?;
            if c != 0 {
                eval_const_block(&i.then_branch, consts, types, expected)
            } else if let Some((_, e)) = &i.else_branch {
                eval_const_value(e, consts, types, expected)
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

pub fn eval_const_int(expr: &syn::Expr, consts: &FastMap<String, i128>) -> Result<i128, String> {
    eval_const_int_typed(expr, consts, None, None).map(|(v, _)| v)
}

/// Typed const evaluation: `const_types` gives declared types
/// of named consts (same keys as `consts`), `expected` is the
/// declared type of the whole expression when known. Returns
/// the value and its type when determined.
pub fn eval_const_int_typed(
    expr: &syn::Expr,
    consts: &FastMap<String, i128>,
    const_types: Option<&FastMap<String, Ty>>,
    expected: Option<&Ty>,
) -> Result<(i128, Option<Ty>), String> {
    let val = eval_const_value(expr, consts, const_types, expected)?;
    let ty = val.ty().or_else(|| expected.cloned());
    let (v, _) = val.as_int()?;
    Ok((v, ty))
}

#[cfg(test)]
mod const_eval_tests {
    use super::*;

    fn eval(src: &str) -> Result<i128, String> {
        let expr: syn::Expr = syn::parse_str(src).unwrap();
        eval_const_int(&expr, &FastMap::default())
    }

    fn eval_typed(
        src: &str,
        consts: &[(&str, i128, Ty)],
        expected: Option<Ty>,
    ) -> Result<i128, String> {
        let expr: syn::Expr = syn::parse_str(src).unwrap();
        let mut vals: FastMap<String, i128> = FastMap::default();
        let mut tys: FastMap<String, Ty> = FastMap::default();
        for (n, v, t) in consts {
            vals.insert(n.to_string(), *v);
            tys.insert(n.to_string(), t.clone());
        }
        eval_const_int_typed(&expr, &vals, Some(&tys), expected.as_ref())
            .map(|(v, _)| v)
    }

    fn usize_ty() -> Ty {
        Ty::Int(IntTy::usize())
    }

    #[test]
    fn next_power_of_two_nova_shape() {
        // Nova params.rs: FT_SIZE = (MAX_WIDTH * 4).next_power_of_two()
        let consts = [("MAX_WIDTH", 8, usize_ty())];
        assert_eq!(
            eval_typed("(MAX_WIDTH * 4).next_power_of_two()", &consts, Some(usize_ty())),
            Ok(32)
        );
        // Receiver type from the expected type alone.
        assert_eq!(
            eval_typed("(8 * 4).next_power_of_two()", &[], Some(usize_ty())),
            Ok(32)
        );
        assert_eq!(eval("0u32.next_power_of_two()"), Ok(1));
        assert_eq!(eval("33u32.next_power_of_two()"), Ok(64));
        assert_eq!(eval("usize::next_power_of_two(32)"), Ok(32));
        // Overflow past the highest power is an error, and
        // checked_ yields None (observable via unwrap_or).
        assert!(eval("200u8.next_power_of_two()").is_err());
        assert_eq!(
            eval("200u8.checked_next_power_of_two().unwrap_or(0)"),
            Ok(0)
        );
        assert_eq!(
            eval("128u8.checked_next_power_of_two().unwrap()"),
            Ok(128)
        );
        assert_eq!(
            eval("usize::MAX.checked_next_power_of_two().is_none()"),
            Ok(1)
        );
        // Signed receivers have no such method in Rust.
        assert!(eval("3i32.next_power_of_two()").is_err());
        // Unknown receiver width: honest error, no guessing.
        assert!(eval_typed(
            "X.next_power_of_two()",
            &[("X", 200, Ty::Unknown)],
            None
        )
        .is_err());
    }

    #[test]
    fn probe_state_and_probe_val_types() {
        let resolve = |src: &str| {
            let ty: syn::Type = syn::parse_str(src).unwrap();
            resolve_type_with_generics(
                &ty,
                &FastMap::default(),
                &FastSet::default(),
                &FastSet::default(),
                None,
                &FastSet::default(),
                &FastSet::default(),
                &std::collections::BTreeMap::new(),
            )
            .unwrap()
        };
        let ps = resolve("ProbeState<u64>");
        assert_eq!(ps.key(), "ps_u64");
        assert_eq!(ps.size_align_const(), Some((16, 8)));
        let pv = resolve("ProbeVal<u32>");
        assert_eq!(pv.key(), "pv_u32");
        assert_eq!(pv.size_align_const(), Some((4, 4)));
        let nested = resolve("Next<[ProbeVal<u64>; 4]>");
        assert_eq!(nested.key(), "n_a_pv_u64_4");
    }

    #[test]
    fn bit_counts_are_width_aware() {
        assert_eq!(eval("0u8.leading_zeros()"), Ok(8));
        assert_eq!(eval("0u32.leading_zeros()"), Ok(32));
        assert_eq!(eval("1u8.leading_zeros()"), Ok(7));
        assert_eq!(eval("0xF0u8.trailing_zeros()"), Ok(4));
        assert_eq!(eval("0u16.trailing_zeros()"), Ok(16));
        assert_eq!(eval("(-1i8).leading_ones()"), Ok(8));
        assert_eq!(eval("0b1011u8.count_ones()"), Ok(3));
        assert_eq!(eval("0u32.count_zeros()"), Ok(32));
        assert_eq!(eval("7u8.trailing_ones()"), Ok(3));
        // Width-independent cases still evaluate untyped.
        assert_eq!(
            eval_typed("X.count_ones()", &[("X", 0b1011, Ty::Unknown)], None),
            Ok(3)
        );
        assert!(eval_typed(
            "X.leading_zeros()",
            &[("X", 1, Ty::Unknown)],
            None
        )
        .is_err());
    }

    #[test]
    fn checked_saturating_wrapping() {
        assert_eq!(eval("255u8.checked_add(1).unwrap_or(9)"), Ok(9));
        assert_eq!(eval("254u8.checked_add(1).unwrap()"), Ok(255));
        assert_eq!(eval("(-128i8).checked_rem(-1).is_none()"), Ok(1));
        assert_eq!(eval("5u8.checked_div(0).is_none()"), Ok(1));
        assert_eq!(eval("1u8.checked_shl(8).is_none()"), Ok(1));
        assert_eq!(eval("1u8.checked_shl(7).unwrap()"), Ok(128));
        assert_eq!(eval("3u8.checked_pow(6).is_none()"), Ok(1));
        assert_eq!(eval("(-128i8).checked_abs().is_none()"), Ok(1));
        assert_eq!(eval("0u8.checked_neg().unwrap()"), Ok(0));
        assert_eq!(eval("1u8.checked_neg().is_none()"), Ok(1));
        // A bare Option is not an integer.
        assert!(eval("1u8.checked_add(1)").is_err());
        assert!(eval("255u8.checked_add(1).unwrap()").is_err());

        assert_eq!(eval("255u8.saturating_add(1)"), Ok(255));
        assert_eq!(eval("0u8.saturating_sub(1)"), Ok(0));
        assert_eq!(eval("(-128i8).saturating_sub(1)"), Ok(-128));
        assert_eq!(eval("100i8.saturating_mul(2)"), Ok(127));
        assert_eq!(eval("(-100i8).saturating_mul(2)"), Ok(-128));
        assert_eq!(eval("(-128i8).saturating_abs()"), Ok(127));
        assert_eq!(eval("(-128i8).saturating_neg()"), Ok(127));
        assert_eq!(eval("5u8.saturating_pow(4)"), Ok(255));
        assert!(eval("5u8.saturating_div(0)").is_err());

        assert_eq!(eval("200u8.wrapping_add(100)"), Ok(44));
        assert_eq!(eval("(-128i8).wrapping_neg()"), Ok(-128));
        assert_eq!(eval("(-128i8).wrapping_abs()"), Ok(-128));
        assert_eq!(eval("1u8.wrapping_shl(9)"), Ok(2));
        assert_eq!(eval("(-128i8).wrapping_div(-1)"), Ok(-128));
        assert_eq!(eval("(-128i8).wrapping_rem(-1)"), Ok(0));
        assert!(eval("5u8.wrapping_div(0)").is_err());

        assert_eq!(eval("200u8.overflowing_add(100).0"), Ok(44));
        assert_eq!(eval("200u8.overflowing_add(100).1"), Ok(1));
        assert_eq!(eval("1u8.overflowing_shl(8).1"), Ok(1));
        assert_eq!(eval("3u8.overflowing_pow(6).0"), Ok(217));
    }

    #[test]
    fn plain_methods_and_overflow() {
        assert_eq!(eval("5i32.abs()"), Ok(5));
        assert_eq!(eval("(-5i32).abs()"), Ok(5));
        assert!(eval("(-128i8).abs()").is_err());
        assert_eq!(eval("(-128i8).unsigned_abs()"), Ok(128));
        assert_eq!(eval("3u32.pow(4)"), Ok(81));
        assert!(eval("3u8.pow(6)").is_err());
        assert_eq!(eval("17u32.ilog2()"), Ok(4));
        assert_eq!(eval("999u32.ilog10()"), Ok(2));
        assert!(eval("0u32.ilog2()").is_err());
        assert_eq!(eval("0u32.checked_ilog2().is_none()"), Ok(1));
        assert_eq!(eval("15u32.isqrt()"), Ok(3));
        assert_eq!(eval("(-1i32).checked_isqrt().is_none()"), Ok(1));
        assert_eq!(eval("32u32.is_power_of_two()"), Ok(1));
        assert_eq!(eval("0u32.is_power_of_two()"), Ok(0));
        assert_eq!(eval("12u32.is_multiple_of(4)"), Ok(1));
        assert_eq!(eval("0u32.is_multiple_of(0)"), Ok(1));
        assert_eq!(eval("5u32.is_multiple_of(0)"), Ok(0));
        assert_eq!(eval("(-7i32).div_euclid(3)"), Ok(-3));
        assert_eq!(eval("(-7i32).rem_euclid(3)"), Ok(2));
        assert_eq!(eval("7u32.div_ceil(3)"), Ok(3));
        assert_eq!(eval("3u8.min(4)"), Ok(3));
        assert_eq!(eval("3u8.max(4)"), Ok(4));
        assert_eq!(eval("5i32.clamp(10, 20)"), Ok(10));
        assert!(eval("5i32.clamp(20, 10)").is_err());
        assert_eq!(eval("core::cmp::min(3u8, 4)"), Ok(3));
        assert_eq!(eval("(-5i32).signum()"), Ok(-1));
        assert_eq!(eval("(-5i32).is_negative()"), Ok(1));
        assert_eq!(eval("0x1234u16.swap_bytes()"), Ok(0x3412));
        assert_eq!(eval("0b1010u8.reverse_bits()"), Ok(0b0101_0000));
        assert_eq!(eval("0x81u8.rotate_left(1)"), Ok(3));
        assert_eq!(eval("0x81u8.rotate_right(1)"), Ok(0xC0));
        assert_eq!(eval("(-4i32).midpoint(-5)"), Ok(-4));
        assert_eq!(eval("255u8.midpoint(0)"), Ok(127));
    }

    #[test]
    fn operators_keep_const_semantics() {
        assert_eq!(eval("1u8 << 7"), Ok(128));
        // Bits shifted out are discarded; only the amount
        // is checked.
        assert_eq!(eval("0xFFu8 << 4"), Ok(240));
        assert!(eval("1u8 << 8").is_err());
        assert!(eval("200u8 + 100").is_err());
        assert!(eval("(-128i8) % -1").is_err());
        assert!(eval("5 / 0").is_err());
        assert_eq!(eval("-128i8"), Ok(-128));
        assert!(eval("128i8").is_err());
        assert_eq!(eval("!0u8"), Ok(255));
        assert_eq!(eval("(300u16 as u8)"), Ok(44));
        assert_eq!(eval("u32::MAX"), Ok(4294967295));
        assert_eq!(eval("usize::BITS"), Ok(64));
        // u8 addition nested under a usize assignment stays u8.
        assert!(eval_typed("(200u8 + 100) as usize", &[], Some(usize_ty())).is_err());
        assert_eq!(
            eval_typed("(100u8 + 100) as usize", &[], Some(usize_ty())),
            Ok(200)
        );
    }

    #[test]
    fn blocks_lets_and_chains() {
        assert_eq!(
            eval("{ let n: u8 = 200; n.checked_next_power_of_two().unwrap_or(255) }"),
            Ok(255)
        );
        assert_eq!(
            eval("{ let n = 33u32; n.next_power_of_two() }"),
            Ok(64)
        );
        assert_eq!(
            eval("Some(41u8).unwrap() + 1"),
            Ok(42)
        );
        assert_eq!(eval("if 3u8.leading_zeros() == 6 { 1 } else { 2 }"), Ok(1));
    }
}
