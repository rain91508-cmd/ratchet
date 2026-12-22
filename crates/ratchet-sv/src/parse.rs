//! Source parsing: collect component/payload/helper/const
//! definitions from Rust source text (syn AST, D10).

use crate::{EmitError, SourceFile};
use ratchet::sv::SynthClass;
use ratchet::Vis;
use std::collections::BTreeMap;
use syn::parse::Parser as _;
use syn::punctuated::Punctuated;
use syn::{Attribute, Expr, Fields, Generics, ImplItem, Item, Signature, Token, Type};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FieldClass {
    State,
    Pending,
    Next,
    Caller,
    Plain,
}

#[derive(Clone)]
pub struct FieldDef {
    pub name: String,
    pub ty: Type,
    pub class: FieldClass,
    pub vis: Option<Vis>,
    pub default: Option<Expr>,
    pub uninit: bool,
}

#[derive(Clone)]
pub struct StructDef {
    pub name: String,
    pub generics: Generics,
    pub fields: Vec<FieldDef>,
    /// `Some` iff `#[cl_component(..)]` marked.
    pub component: Option<SynthClass>,
}

#[derive(Clone)]
pub struct EnumDef {
    pub generics: Generics,
    /// Variant name -> payload fields (field name if struct-style).
    pub variants: Vec<(String, Vec<(Option<String>, Type)>)>,
}

#[derive(Clone)]
pub enum MethodKind {
    Callee {
        guard: Option<Expr>,
        vis: Option<Vis>,
        family: bool,
    },
    Once,
    Commit,
    /// Plain method: component pure method / associated helper.
    Plain,
}

#[derive(Clone)]
pub struct MethodDef {
    pub name: String,
    pub kind: MethodKind,
    pub sig: Signature,
    pub block: syn::Block,
}

#[derive(Clone)]
pub struct ImplDef {
    pub self_name: String,
    pub methods: Vec<MethodDef>,
}

#[derive(Clone)]
pub struct FnDef {
    /// Qualified name as written at call sites (`pure::f`, `f`).
    pub qual: String,
    pub sig: Signature,
    pub block: syn::Block,
}

#[derive(Default)]
pub struct World {
    pub structs: BTreeMap<String, StructDef>,
    pub enums: BTreeMap<String, EnumDef>,
    pub impls: Vec<ImplDef>,
    pub fns: Vec<FnDef>,
    pub consts: BTreeMap<String, (Type, Expr)>,
    pub aliases: BTreeMap<String, Type>,
}

fn attr_name(attr: &Attribute) -> String {
    attr.path()
        .segments
        .last()
        .map(|s| s.ident.to_string())
        .unwrap_or_default()
}

fn has_attr(attrs: &[Attribute], name: &str) -> bool {
    attrs.iter().any(|a| attr_name(a) == name)
}

/// Split attribute token stream at top-level commas.
fn split_top_level(tokens: proc_macro2::TokenStream) -> Vec<proc_macro2::TokenStream> {
    let mut parts = Vec::new();
    let mut cur = proc_macro2::TokenStream::new();
    for tt in tokens {
        match &tt {
            proc_macro2::TokenTree::Punct(p) if p.as_char() == ',' => {
                parts.push(std::mem::take(&mut cur));
            }
            _ => cur.extend([tt]),
        }
    }
    if !cur.is_empty() {
        parts.push(cur);
    }
    parts
}

fn attr_tokens(attr: &Attribute) -> proc_macro2::TokenStream {
    match &attr.meta {
        syn::Meta::List(l) => l.tokens.clone(),
        _ => proc_macro2::TokenStream::new(),
    }
}

fn parse_vis(tokens: &proc_macro2::TokenStream) -> Option<Vis> {
    let s = tokens.to_string();
    if s.contains("bypass") {
        Some(Vis::Bypass)
    } else if s.contains("pipe") {
        Some(Vis::Pipe)
    } else {
        None
    }
}

fn field_def(f: &syn::Field, idx: usize) -> Result<FieldDef, EmitError> {
    let name = f
        .ident
        .as_ref()
        .map(|i| i.to_string())
        .unwrap_or_else(|| idx.to_string());
    let mut class = FieldClass::Plain;
    let mut vis = None;
    let mut default = None;
    let mut uninit = false;
    for attr in &f.attrs {
        match attr_name(attr).as_str() {
            "state" => {
                class = FieldClass::State;
                for part in split_top_level(attr_tokens(attr)) {
                    let s = part.to_string();
                    if s.trim() == "uninit" {
                        uninit = true;
                    } else if let Some(rest) = s.split_once('=') {
                        if rest.0.trim() == "default" {
                            // Re-parse the RHS from tokens after `=`.
                            let toks: Vec<_> = part.into_iter().collect();
                            let pos = toks.iter().position(|t| {
                                matches!(t, proc_macro2::TokenTree::Punct(p) if p.as_char() == '=')
                            });
                            if let Some(pos) = pos {
                                let rhs: proc_macro2::TokenStream =
                                    toks[pos + 1..].iter().cloned().collect();
                                default = Some(syn::parse2::<Expr>(rhs).map_err(|e| {
                                    EmitError(format!("field {name}: bad state default: {e}"))
                                })?);
                            }
                        }
                    }
                }
            }
            "pending" => {
                class = FieldClass::Pending;
                vis = parse_vis(&attr_tokens(attr));
            }
            "next" => class = FieldClass::Next,
            "caller" => class = FieldClass::Caller,
            _ => {}
        }
    }
    Ok(FieldDef {
        name,
        ty: f.ty.clone(),
        class,
        vis,
        default,
        uninit,
    })
}

fn method_def(m: &syn::ImplItemFn) -> Result<MethodDef, EmitError> {
    let mut kind = MethodKind::Plain;
    for attr in &m.attrs {
        match attr_name(attr).as_str() {
            "callee" => {
                let mut guard = None;
                let mut vis = None;
                let mut family = false;
                for part in split_top_level(attr_tokens(attr)) {
                    let s = part.to_string();
                    let t = s.trim();
                    if t == "family" {
                        family = true;
                    } else if t.starts_with("vis") {
                        vis = parse_vis(&part);
                    } else if t.starts_with("rdy") {
                        let toks: Vec<_> = part.into_iter().collect();
                        let pos = toks.iter().position(
                            |x| matches!(x, proc_macro2::TokenTree::Punct(p) if p.as_char() == '='),
                        );
                        if let Some(pos) = pos {
                            let rhs: proc_macro2::TokenStream =
                                toks[pos + 1..].iter().cloned().collect();
                            guard = Some(syn::parse2::<Expr>(rhs).map_err(|e| {
                                EmitError(format!("method {}: bad rdy guard: {e}", m.sig.ident))
                            })?);
                        }
                    }
                }
                kind = MethodKind::Callee { guard, vis, family };
            }
            "once" => kind = MethodKind::Once,
            "commit" => kind = MethodKind::Commit,
            _ => {}
        }
    }
    Ok(MethodDef {
        name: m.sig.ident.to_string(),
        kind,
        sig: m.sig.clone(),
        block: m.block.clone(),
    })
}

fn type_name(ty: &Type) -> Option<String> {
    match ty {
        Type::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()),
        _ => None,
    }
}

impl World {
    pub fn parse(sources: &[SourceFile]) -> Result<World, EmitError> {
        let mut world = World::default();
        for src in sources {
            let file = syn::parse_file(&src.text)
                .map_err(|e| EmitError(format!("{}: parse error: {e}", src.name)))?;
            world.collect_items(&file.items, "")?;
        }
        Ok(world)
    }

    fn collect_items(&mut self, items: &[Item], prefix: &str) -> Result<(), EmitError> {
        for item in items {
            match item {
                Item::Struct(s) => {
                    let name = s.ident.to_string();
                    let mut component = None;
                    for attr in &s.attrs {
                        if attr_name(attr) == "cl_component" {
                            let toks = attr_tokens(attr).to_string();
                            component = Some(if toks.contains("blackbox") {
                                SynthClass::Blackbox
                            } else if toks.contains("synth") {
                                SynthClass::Synth
                            } else {
                                SynthClass::None
                            });
                        }
                    }
                    let fields = match &s.fields {
                        Fields::Named(n) => n
                            .named
                            .iter()
                            .enumerate()
                            .map(|(i, f)| field_def(f, i))
                            .collect::<Result<Vec<_>, _>>()?,
                        Fields::Unnamed(u) => u
                            .unnamed
                            .iter()
                            .enumerate()
                            .map(|(i, f)| field_def(f, i))
                            .collect::<Result<Vec<_>, _>>()?,
                        Fields::Unit => Vec::new(),
                    };
                    // First definition wins; duplicate simple names
                    // across files (e.g. lib + pipeline both defining
                    // helpers) keep the first, matching the corpus.
                    self.structs.entry(name.clone()).or_insert(StructDef {
                        name,
                        generics: s.generics.clone(),
                        fields,
                        component,
                    });
                }
                Item::Enum(e) => {
                    let name = e.ident.to_string();
                    let variants = e
                        .variants
                        .iter()
                        .map(|v| {
                            let payload = match &v.fields {
                                Fields::Named(n) => n
                                    .named
                                    .iter()
                                    .map(|f| {
                                        (f.ident.as_ref().map(|i| i.to_string()), f.ty.clone())
                                    })
                                    .collect(),
                                Fields::Unnamed(u) => {
                                    u.unnamed.iter().map(|f| (None, f.ty.clone())).collect()
                                }
                                Fields::Unit => Vec::new(),
                            };
                            (v.ident.to_string(), payload)
                        })
                        .collect();
                    self.enums.entry(name.clone()).or_insert(EnumDef {
                        generics: e.generics.clone(),
                        variants,
                    });
                }
                Item::Impl(im) => {
                    if let Some(self_name) = type_name(&im.self_ty) {
                        let mut methods = Vec::new();
                        for it in &im.items {
                            if let ImplItem::Fn(m) = it {
                                methods.push(method_def(m)?);
                            }
                        }
                        let _ = has_attr(&im.attrs, "cl_impl");
                        self.impls.push(ImplDef { self_name, methods });
                    }
                }
                Item::Fn(f) => {
                    let name = f.sig.ident.to_string();
                    let qual = if prefix.is_empty() {
                        name.clone()
                    } else {
                        format!("{prefix}::{name}")
                    };
                    self.fns.push(FnDef {
                        qual,
                        sig: f.sig.clone(),
                        block: (*f.block).clone(),
                    });
                }
                Item::Const(c) => {
                    self.consts
                        .entry(c.ident.to_string())
                        .or_insert_with(|| ((*c.ty).clone(), (*c.expr).clone()));
                }
                Item::Type(t) => {
                    self.aliases
                        .entry(t.ident.to_string())
                        .or_insert_with(|| (*t.ty).clone());
                }
                Item::Mod(m) => {
                    if let Some((_, inner)) = &m.content {
                        let p = if prefix.is_empty() {
                            m.ident.to_string()
                        } else {
                            format!("{prefix}::{}", m.ident)
                        };
                        self.collect_items(inner, &p)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// All methods (callee/once/commit/plain) defined for a type,
    /// in source order across impl blocks.
    pub fn methods_of(&self, type_name: &str) -> Vec<&MethodDef> {
        let mut out = Vec::new();
        for im in &self.impls {
            if im.self_name == type_name {
                out.extend(im.methods.iter());
            }
        }
        out
    }

    pub fn find_fn(&self, qual: &str) -> Option<&FnDef> {
        // Exact qualified match first, then suffix match
        // (`super::pure::f`, `crate::pure::f` call sites).
        if let Some(f) = self.fns.iter().find(|f| f.qual == qual) {
            return Some(f);
        }
        let suffix = format!("::{qual}");
        let mut hits = self.fns.iter().filter(|f| f.qual.ends_with(&suffix));
        match (hits.next(), hits.next()) {
            (Some(f), None) => Some(f),
            _ => None,
        }
    }
}

/// Generic parameter names (type params) and const-generic names
/// of a definition, in declaration order.
pub fn generic_params(g: &Generics) -> (Vec<String>, Vec<String>) {
    let mut tys = Vec::new();
    let mut consts = Vec::new();
    for p in &g.params {
        match p {
            syn::GenericParam::Type(t) => tys.push(t.ident.to_string()),
            syn::GenericParam::Const(c) => consts.push(c.ident.to_string()),
            syn::GenericParam::Lifetime(_) => {}
        }
    }
    (tys, consts)
}

/// Parse a comma-separated list helper for attribute payloads.
pub fn parse_expr_list(tokens: proc_macro2::TokenStream) -> Result<Vec<Expr>, EmitError> {
    let parsed: Punctuated<Expr, Token![,]> = Punctuated::<Expr, Token![,]>::parse_terminated
        .parse2(tokens)
        .map_err(|e| EmitError(format!("bad expr list: {e}")))?;
    Ok(parsed.into_iter().collect())
}
