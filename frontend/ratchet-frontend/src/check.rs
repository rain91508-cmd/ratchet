use crate::hash::{FastMap, FastSet};
use std::path::Path;

use syn::{Attribute, Expr, FnArg, GenericArgument, Item, Pat, PathArguments, Signature, Stmt, Type};

#[derive(Clone)]
struct FieldInfo {
    name: String,
    ty: Type,
    class: String,
    probe_exprs: Vec<Expr>,
    probe_targets: Vec<Expr>,
    probe_state: bool,
    probe_defaults: Vec<Expr>,
}

#[derive(Clone)]
struct ComponentInfo {
    name: String,
    synth: bool,
    fields: Vec<FieldInfo>,
}

#[derive(Clone)]
struct StructInfo {
    fields: Vec<(String, Type)>,
    tuple_fields: Vec<Type>,
}

#[derive(Clone)]
struct EnumInfo {
    variants: Vec<(String, Vec<Type>)>,
}

#[derive(Clone)]
struct FnInfo {
    name: String,
    self_ty: Option<String>,
    is_pure: bool,
    is_action: bool,
    sig: Signature,
    block: syn::Block,
    guards: Vec<Expr>,
}

struct Checker {
    components: FastMap<String, ComponentInfo>,
    structs: FastMap<String, StructInfo>,
    enums: FastMap<String, EnumInfo>,
    aliases: FastMap<String, Type>,
    statics: FastSet<String>,
    foreign_components: FastSet<String>,
    enum_variants: FastSet<String>,
    tuple_structs: FastSet<String>,
    fns: Vec<FnInfo>,
    free_fns: FastMap<String, Vec<usize>>,
    free_fns_qualified: FastMap<String, Vec<usize>>,
    inherent_methods: FastMap<(String, String), Vec<usize>>,
    trait_methods: FastMap<(String, String), Vec<usize>>,
    trait_impls: FastMap<(String, String), Vec<usize>>,
    /// Owners with a hand-written `impl Default` visible
    /// in the source: `Type::default()` in checked code
    /// refuses by name (only the derived plain-data
    /// default lowers; foreign impls are the driver's
    /// authority, so an unknown type name is accepted
    /// here and refused by name in codegen).
    handwritten_default: FastSet<String>,
    /// Owners with an inherent zero-argument
    /// `fn default()` (shadows the trait method), and
    /// the `#[cl_pure]` subset (a pure helper spelling).
    inherent_default: FastSet<String>,
    pure_inherent_default: FastSet<String>,
    overflow_pin: bool,
}

fn attr_name(attr: &Attribute) -> Option<String> {
    attr.path().segments.last().map(|s| s.ident.to_string())
}

fn has_attr(attrs: &[Attribute], name: &str) -> bool {
    attrs.iter().any(|a| attr_name(a).as_deref() == Some(name))
}

fn attr_tokens(attrs: &[Attribute], name: &str) -> String {
    attrs
        .iter()
        .find(|a| attr_name(a).as_deref() == Some(name))
        .map(|a| a.meta.to_token_stream().to_string())
        .unwrap_or_default()
}

use quote::ToTokens;

fn field_class(attrs: &[Attribute]) -> String {
    for n in ["state", "next", "pending", "caller", "probe", "ghost"] {
        if has_attr(attrs, n) {
            return n.to_string();
        }
    }
    "plain".to_string()
}

fn parse_probe_attr(
    attrs: &[Attribute],
    exprs: &mut Vec<Expr>,
    targets: &mut Vec<Expr>,
    state: &mut bool,
    defaults: &mut Vec<Expr>,
) {
    for a in attrs {
        if attr_name(a).as_deref() != Some("probe") {
            continue;
        }
        let _ = a.parse_nested_meta(|meta| {
            if meta.path.is_ident("expr") {
                if let Ok(e) = meta.value().and_then(|v| v.parse::<Expr>()) {
                    exprs.push(e);
                }
            } else if meta.path.is_ident("target") {
                if let Ok(e) = meta.value().and_then(|v| v.parse::<Expr>()) {
                    targets.push(e);
                }
            } else if meta.path.is_ident("state") {
                *state = true;
            } else if meta.path.is_ident("default") {
                if let Ok(e) = meta.value().and_then(|v| v.parse::<Expr>()) {
                    defaults.push(e);
                }
            } else if meta.input.peek(syn::Token![=]) {
                let _ = meta.value().and_then(|v| v.parse::<Expr>());
            }
            Ok(())
        });
    }
}

fn parse_guard_attrs(attrs: &[Attribute]) -> Vec<Expr> {
    let mut out = Vec::new();
    for a in attrs {
        let n = attr_name(a).unwrap_or_default();
        if n != "callee" && n != "callee_family" {
            continue;
        }
        let _ = a.parse_nested_meta(|meta| {
            if meta.path.is_ident("rdy") {
                if let Ok(e) = meta.value().and_then(|v| v.parse::<Expr>()) {
                    out.push(e);
                }
            } else if meta.input.peek(syn::Token![=]) {
                let _ = meta.value().and_then(|v| v.parse::<Expr>());
            }
            Ok(())
        });
    }
    out
}

/// Element type name of `Option<T>` / ok type name of
/// `Result<T, E>`, for `unwrap_or_default()` gating.
fn option_or_result_ok_name(ty: &Type) -> Option<String> {
    let Type::Path(tp) = ty else { return None };
    let seg = tp.path.segments.last()?;
    if seg.ident != "Option" && seg.ident != "Result" {
        return None;
    }
    let syn::PathArguments::AngleBracketed(ab) = &seg.arguments else {
        return None;
    };
    match ab.args.first() {
        Some(syn::GenericArgument::Type(t)) => type_last_name(t),
        _ => None,
    }
}

fn type_last_name(ty: &Type) -> Option<String> {
    match ty {
        Type::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()),
        Type::Reference(r) => type_last_name(&r.elem),
        Type::Group(g) => type_last_name(&g.elem),
        Type::Paren(p) => type_last_name(&p.elem),
        _ => None,
    }
}

fn type_generic_args(ty: &Type) -> Vec<Type> {
    match ty {
        Type::Path(p) => {
            if let Some(seg) = p.path.segments.last() {
                if let PathArguments::AngleBracketed(args) = &seg.arguments {
                    return args
                        .args
                        .iter()
                        .filter_map(|a| match a {
                            GenericArgument::Type(t) => Some(t.clone()),
                            _ => None,
                        })
                        .collect();
                }
            }
            Vec::new()
        }
        Type::Reference(r) => type_generic_args(&r.elem),
        Type::Group(g) => type_generic_args(&g.elem),
        Type::Paren(p) => type_generic_args(&p.elem),
        _ => Vec::new(),
    }
}

fn mk_ty(name: &str) -> Type {
    syn::parse_str::<Type>(name).unwrap_or_else(|_| syn::parse_quote!(u64))
}

fn is_plain_int_name(n: &str) -> bool {
    matches!(
        n,
        "i8" | "i16" | "i32" | "i64" | "i128" | "isize" | "u8" | "u16" | "u32" | "u64" | "u128" | "usize"
    )
}

fn is_signed_int_name(n: &str) -> bool {
    matches!(n, "i8" | "i16" | "i32" | "i64" | "i128" | "isize")
}

fn is_float_name(n: &str) -> bool {
    matches!(n, "f32" | "f64")
}

fn is_wiring_name(n: &str) -> bool {
    matches!(
        n,
        "CompHandle" | "MethodRef" | "Caller" | "ContractCaller" | "LatencyCaller"
    )
}

fn is_runtime_name(n: &str) -> bool {
    matches!(
        n,
        "Pending"
            | "PendingBatch"
            | "Next"
            | "Poison"
            | "Caller"
            | "ContractCaller"
            | "LatencyCaller"
            | "CompHandle"
            | "MethodRef"
            | "Probe"
            | "ProbeState"
            | "ProbeVal"
            | "ProbeHandle"
            | "Bits"
            | "Const"
            | "Summary"
            | "Elem"
    )
}

fn is_sanctioned_vec_elem(ty: &Type) -> bool {
    matches!(
        type_last_name(ty).as_deref(),
        Some("Pending" | "PendingBatch" | "Next" | "Caller" | "CompHandle" | "MethodRef")
    )
}

fn is_interior_name(n: &str) -> bool {
    n == "RefCell"
        || n == "Cell"
        || n == "Mutex"
        || n == "RwLock"
        || n == "UnsafeCell"
        || n == "OnceCell"
        || n == "OnceLock"
        || n.starts_with("Atomic")
}

fn is_heap_owning_name(n: &str) -> bool {
    matches!(
        n,
        "String" | "Box" | "Rc" | "Arc" | "Cow" | "HashMap" | "BTreeMap" | "HashSet" | "BTreeSet" | "VecDeque" | "LinkedList"
    )
}

impl Checker {
    fn new(overflow_pin: bool) -> Self {
        Self {
            components: FastMap::default(),
            structs: FastMap::default(),
            enums: FastMap::default(),
            aliases: FastMap::default(),
            statics: FastSet::default(),
            foreign_components: FastSet::default(),
            enum_variants: FastSet::default(),
            tuple_structs: FastSet::default(),
            fns: Vec::new(),
            free_fns: FastMap::default(),
            free_fns_qualified: FastMap::default(),
            inherent_methods: FastMap::default(),
            trait_methods: FastMap::default(),
            trait_impls: FastMap::default(),
            handwritten_default: FastSet::default(),
            inherent_default: FastSet::default(),
            pure_inherent_default: FastSet::default(),
            overflow_pin,
        }
    }

    fn collect_file(&mut self, file: &syn::File) {
        self.collect_items(&file.items, &[], false);
    }

    fn collect_items(&mut self, items: &[Item], module: &[String], inherited_pure: bool) {
        for item in items {
            match item {
                Item::Mod(m) => {
                    if let Some((_, items)) = &m.content {
                        let mut mp = module.to_vec();
                        mp.push(m.ident.to_string());
                        let pure = inherited_pure || has_attr(&m.attrs, "cl_pure");
                        self.collect_items(items, &mp, pure);
                    }
                }
                Item::Use(u) => self.collect_use(&u.tree),
                Item::Struct(s) => {
                    let name = s.ident.to_string();
                    let mut fields = Vec::new();
                    let mut tuple_fields = Vec::new();
                    let mut is_tuple = false;
                    match &s.fields {
                        syn::Fields::Named(named) => {
                            for f in &named.named {
                                let fname = f.ident.as_ref().map(|i| i.to_string()).unwrap_or_default();
                                let class = field_class(&f.attrs);
                                let mut pe = Vec::new();
                                let mut pt = Vec::new();
                                let mut ps = false;
                                let mut pd = Vec::new();
                                parse_probe_attr(&f.attrs, &mut pe, &mut pt, &mut ps, &mut pd);
                                fields.push(FieldInfo {
                                    name: fname.clone(),
                                    ty: f.ty.clone(),
                                    class,
                                    probe_exprs: pe,
                                    probe_targets: pt,
                                    probe_state: ps,
                                    probe_defaults: pd,
                                });
                            }
                        }
                        syn::Fields::Unnamed(unnamed) => {
                            is_tuple = true;
                            for f in &unnamed.unnamed {
                                tuple_fields.push(f.ty.clone());
                            }
                        }
                        syn::Fields::Unit => {}
                    }
                    if is_tuple {
                        self.tuple_structs.insert(name.clone());
                    }
                    let plain_fields: Vec<(String, Type)> = fields
                        .iter()
                        .map(|f| (f.name.clone(), f.ty.clone()))
                        .collect();
                    self.structs.insert(
                        name.clone(),
                        StructInfo {
                            fields: plain_fields,
                            tuple_fields: tuple_fields.clone(),
                        },
                    );
                    if has_attr(&s.attrs, "cl_component") {
                        let toks = attr_tokens(&s.attrs, "cl_component");
                        let synth = toks.contains("synth");
                        self.components.insert(
                            name.clone(),
                            ComponentInfo {
                                name,
                                synth,
                                fields,
                            },
                        );
                    }
                }
                Item::Enum(e) => {
                    let name = e.ident.to_string();
                    let mut variants = Vec::new();
                    for v in &e.variants {
                        let vname = v.ident.to_string();
                        self.enum_variants.insert(vname.clone());
                        let mut tys = Vec::new();
                        match &v.fields {
                            syn::Fields::Unnamed(u) => {
                                for f in &u.unnamed {
                                    tys.push(f.ty.clone());
                                }
                            }
                            syn::Fields::Named(n) => {
                                for f in &n.named {
                                    tys.push(f.ty.clone());
                                }
                            }
                            syn::Fields::Unit => {}
                        }
                        variants.push((vname, tys));
                    }
                    self.enums.insert(name.clone(), EnumInfo { variants });
                }
                Item::Type(t) => {
                    self.aliases.insert(t.ident.to_string(), (*t.ty).clone());
                }
                Item::Static(s) => {
                    self.statics.insert(s.ident.to_string());
                }
                Item::Fn(f) => {
                    let name = f.sig.ident.to_string();
                    let is_pure = inherited_pure || has_attr(&f.attrs, "cl_pure");
                    let idx = self.fns.len();
                    self.fns.push(FnInfo {
                        name: name.clone(),
                        self_ty: None,
                        is_pure,
                        is_action: false,
                        sig: f.sig.clone(),
                        block: (*f.block).clone(),
                        guards: Vec::new(),
                    });
                    self.free_fns.entry(name.clone()).or_default().push(idx);
                    if !module.is_empty() {
                        let q = format!("{}::{}", module.join("::"), name);
                        self.free_fns_qualified.entry(q).or_default().push(idx);
                    }
                }
                Item::Impl(im) => {
                    let self_ty = type_last_name(&im.self_ty).unwrap_or_default();
                    let trait_name = im
                        .trait_
                        .as_ref()
                        .and_then(|(_, path, _)| path.segments.last().map(|s| s.ident.to_string()));
                    let impl_pure = inherited_pure || has_attr(&im.attrs, "cl_pure");
                    if trait_name.as_deref() == Some("Default") && !self_ty.is_empty() {
                        self.handwritten_default.insert(self_ty.clone());
                    }
                    for ii in &im.items {
                        if trait_name.is_none() {
                            if let syn::ImplItem::Fn(m) = ii {
                                if m.sig.ident == "default" && m.sig.inputs.is_empty() {
                                    self.inherent_default.insert(self_ty.clone());
                                    if impl_pure || has_attr(&m.attrs, "cl_pure") {
                                        self.pure_inherent_default
                                            .insert(self_ty.clone());
                                    }
                                }
                            }
                        }
                        if let syn::ImplItem::Fn(m) = ii {
                            let name = m.sig.ident.to_string();
                            let is_action = ["callee", "callee_family", "once", "commit", "latency"]
                                .iter()
                                .any(|n| has_attr(&m.attrs, n));
                            let is_pure = impl_pure || has_attr(&m.attrs, "cl_pure");
                            let guards = parse_guard_attrs(&m.attrs);
                            let idx = self.fns.len();
                            self.fns.push(FnInfo {
                                name: name.clone(),
                                self_ty: Some(self_ty.clone()),
                                is_pure,
                                is_action,
                                sig: m.sig.clone(),
                                block: m.block.clone(),
                                guards,
                            });
                            if let Some(t) = &trait_name {
                                self.trait_methods
                                    .entry((t.clone(), name.clone()))
                                    .or_default()
                                    .push(idx);
                                self.trait_impls
                                    .entry((self_ty.clone(), t.clone()))
                                    .or_default()
                                    .push(idx);
                            } else {
                                self.inherent_methods
                                    .entry((self_ty.clone(), name.clone()))
                                    .or_default()
                                    .push(idx);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn collect_use(&mut self, tree: &syn::UseTree) {
        fn walk(tree: &syn::UseTree, segs: &mut Vec<String>, out: &mut Vec<String>) {
            match tree {
                syn::UseTree::Path(p) => {
                    segs.push(p.ident.to_string());
                    walk(&p.tree, segs, out);
                    segs.pop();
                }
                syn::UseTree::Name(n) => {
                    segs.push(n.ident.to_string());
                    out.push(segs.join("::"));
                    segs.pop();
                }
                syn::UseTree::Rename(r) => {
                    segs.push(r.ident.to_string());
                    out.push(segs.join("::"));
                    segs.pop();
                }
                syn::UseTree::Glob(_) => {
                    out.push(format!("{}::*", segs.join("::")));
                }
                syn::UseTree::Group(g) => {
                    for t in &g.items {
                        walk(t, segs, out);
                    }
                }
            }
        }
        let mut paths = Vec::new();
        walk(tree, &mut Vec::new(), &mut paths);
        for p in paths {
            if p.starts_with("ratchet_stdlib::") && !p.contains("helpers::pure") && !p.contains("helpers") {
                if let Some(last) = p.split("::").last() {
                    if !last.is_empty() && last != "*" {
                        self.foreign_components.insert(last.to_string());
                    }
                }
            }
        }
    }

    fn expand_alias(&self, ty: &Type) -> Type {
        let mut cur = ty.clone();
        for _ in 0..16 {
            if let Some(n) = type_last_name(&cur) {
                if let Some(alias) = self.aliases.get(&n) {
                    cur = alias.clone();
                    continue;
                }
            }
            break;
        }
        cur
    }

    fn is_component(&self, name: &str) -> bool {
        self.components.contains_key(name)
            || self.foreign_components.contains(name)
            || (name.ends_with("CL") && name.len() > 2)
    }

    fn field_type(&self, ty: &Type, field: &str) -> Option<Type> {
        let ty = self.expand_alias(ty);
        let name = type_last_name(&ty)?;
        if let Some(c) = self.components.get(&name) {
            if let Some(f) = c.fields.iter().find(|f| f.name == field) {
                return Some(f.ty.clone());
            }
        }
        if let Some(s) = self.structs.get(&name) {
            if let Some((_, t)) = s.fields.iter().find(|(n, _)| n == field) {
                return Some(t.clone());
            }
        }
        None
    }

    fn contains_wiring(&self, ty: &Type, seen: &mut FastSet<String>) -> bool {
        let ty = self.expand_alias(ty);
        match &ty {
            Type::Reference(r) => self.contains_wiring(&r.elem, seen),
            Type::Array(a) => self.contains_wiring(&a.elem, seen),
            Type::Slice(s) => self.contains_wiring(&s.elem, seen),
            Type::Tuple(t) => t.elems.iter().any(|e| self.contains_wiring(e, seen)),
            Type::Path(p) => {
                let name = p.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default();
                if is_wiring_name(&name) || self.is_component(&name) {
                    return true;
                }
                if is_runtime_name(&name)
                    || matches!(name.as_str(), "Option" | "Result" | "Vec" | "Range" | "RangeInclusive")
                {
                    return type_generic_args(&ty).iter().any(|a| self.contains_wiring(a, seen));
                }
                if let Some(s) = self.structs.get(&name) {
                    if !seen.insert(name.clone()) {
                        return false;
                    }
                    let res = s.fields.iter().any(|(_, t)| self.contains_wiring(t, seen))
                        || s.tuple_fields.iter().any(|t| self.contains_wiring(t, seen));
                    seen.remove(&name);
                    return res;
                }
                if let Some(e) = self.enums.get(&name) {
                    if !seen.insert(name.clone()) {
                        return false;
                    }
                    let res = e.variants.iter().any(|(_, ts)| ts.iter().any(|t| self.contains_wiring(t, seen)));
                    seen.remove(&name);
                    return res;
                }
                false
            }
            _ => false,
        }
    }

    fn walk_storage_type(
        &self,
        ty: &Type,
        synth: bool,
        temporary: bool,
        seen: &mut FastSet<String>,
    ) -> Result<(), String> {
        let ty = self.expand_alias(ty);
        match &ty {
            Type::Reference(_) => {
                if temporary {
                    return Ok(());
                }
                return Err("reference type in storage".to_string());
            }
            Type::Slice(_) => return Err("reference type in storage".to_string()),
            Type::Array(a) => return self.walk_storage_type(&a.elem, synth, temporary, seen),
            Type::Tuple(t) => {
                for e in &t.elems {
                    self.walk_storage_type(e, synth, temporary, seen)?;
                }
                return Ok(());
            }
            Type::Ptr(_) | Type::BareFn(_) | Type::TraitObject(_) | Type::ImplTrait(_) => {
                return Err("reference type in storage".to_string());
            }
            Type::Path(p) => {
                let name = p.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default();
                if is_interior_name(&name) {
                    return if temporary {
                        Err(format!("temporary of type `{name}` in checked code"))
                    } else {
                        Err(format!("interior-mutability storage `{name}` in component storage"))
                    };
                }
                if name == "Vec" {
                    if temporary {
                        return Err("temporary of type `Vec` in checked code".to_string());
                    }
                    let args = type_generic_args(&ty);
                    if let Some(elem) = args.first() {
                        if is_sanctioned_vec_elem(elem) {
                            return self.walk_storage_type(elem, synth, temporary, seen);
                        }
                    }
                    return if synth {
                        Err("heap container `Vec` in synth component storage".to_string())
                    } else {
                        Err("heap-owning storage `Vec` in component storage".to_string())
                    };
                }
                if is_heap_owning_name(&name) {
                    return if temporary {
                        Err(format!("temporary of type `{name}` in checked code"))
                    } else if synth {
                        Err(format!("heap-owning type `{name}` in synth component storage"))
                    } else {
                        Err(format!("heap-owning storage `{name}` in component storage"))
                    };
                }
                if name == "usize" || name == "isize" || name == "char" || is_float_name(&name) {
                    if synth && (!temporary || is_float_name(&name)) {
                        return Err(format!("synth subset (SV P0): `{name}` in synth-reachable code"));
                    }
                    return Ok(());
                }
                if name == "str" {
                    return Err("reference type in storage".to_string());
                }
                if name == "CompHandle" {
                    return Ok(());
                }
                if is_runtime_name(&name) {
                    // Stateful-probe and probe-payload
                    // values are excluded from SV/formal/
                    // FST, so their payload type is not
                    // synth-restricted.
                    let inner_synth = synth && name != "ProbeState" && name != "ProbeVal";
                    for a in type_generic_args(&ty) {
                        self.walk_storage_type(&a, inner_synth, temporary, seen)?;
                    }
                    return Ok(());
                }
                if name == "Option" || name == "Result" || name == "Range" || name == "RangeInclusive" {
                    for a in type_generic_args(&ty) {
                        self.walk_storage_type(&a, synth, temporary, seen)?;
                    }
                    return Ok(());
                }
                if self.is_component(&name) {
                    if temporary {
                        return Ok(());
                    }
                    return Err(format!("embedded component `{name}` in component storage"));
                }
                if let Some(s) = self.structs.get(&name) {
                    if !seen.insert(name.clone()) {
                        return Ok(());
                    }
                    for (_, ft) in &s.fields {
                        self.walk_storage_type(ft, synth, temporary, seen)?;
                    }
                    for ft in &s.tuple_fields {
                        self.walk_storage_type(ft, synth, temporary, seen)?;
                    }
                    seen.remove(&name);
                    return Ok(());
                }
                if let Some(e) = self.enums.get(&name) {
                    if !seen.insert(name.clone()) {
                        return Ok(());
                    }
                    for (_, ts) in &e.variants {
                        for t in ts {
                            self.walk_storage_type(t, synth, temporary, seen)?;
                        }
                    }
                    seen.remove(&name);
                    return Ok(());
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn check_storage(&self) -> Result<(), String> {
        for comp in self.components.values() {
            for f in &comp.fields {
                if f.class == "ghost" {
                    let mut seen = FastSet::default();
                    if self.contains_wiring(&f.ty, &mut seen) {
                        return Err(format!(
                            "interface-only access: ghost field `{}` of `{}` holds wiring",
                            f.name, comp.name
                        ));
                    }
                    continue;
                }
                if f.class == "probe" {
                    let mut seen = FastSet::default();
                    self.walk_storage_type(&f.ty, comp.synth, false, &mut seen)?;
                    continue;
                }
                if f.class == "caller" {
                    continue;
                }
                if f.class == "state" || f.class == "pending" || f.class == "next" {
                    let mut seen = FastSet::default();
                    if self.contains_wiring(&f.ty, &mut seen) {
                        return Err(format!(
                            "interface-only access: `{}` field `{}` of `{}` holds wiring",
                            f.class, f.name, comp.name
                        ));
                    }
                }
                let mut seen = FastSet::default();
                self.walk_storage_type(&f.ty, comp.synth, false, &mut seen)?;
            }
        }
        Ok(())
    }

    fn find_free_fn(&self, module: &[String], name: &str) -> Option<usize> {
        if !module.is_empty() {
            let q = format!("{}::{}", module.join("::"), name);
            if let Some(v) = self.free_fns_qualified.get(&q) {
                if let Some(&i) = v.first() {
                    return Some(i);
                }
            }
        }
        self.free_fns.get(name).and_then(|v| v.first().copied())
    }

    fn find_inherent(&self, ty: &str, name: &str) -> Option<usize> {
        self.inherent_methods
            .get(&(ty.to_string(), name.to_string()))
            .and_then(|v| v.first().copied())
    }

    fn find_trait_impl(&self, ty: &str, tr: &str) -> Option<usize> {
        self.trait_impls
            .get(&(ty.to_string(), tr.to_string()))
            .and_then(|v| v.first().copied())
    }

    fn fn_return_type(&self, idx: usize) -> Option<Type> {
        let f = &self.fns[idx];
        match &f.sig.output {
            syn::ReturnType::Default => Some(syn::parse_quote!(())),
            syn::ReturnType::Type(_, t) => Some((**t).clone()),
        }
    }
}

struct BodyCtx<'a> {
    checker: &'a Checker,
    root: String,
    synth: bool,
    self_ty: Option<String>,
    env: FastMap<String, Type>,
    stack: Vec<usize>,
    visited: FastSet<usize>,
    /// Inside `probe!(self.<field> ..= rhs)`: the bare
    /// target projection spells the current value and
    /// is the one legal probe-field touch in checked
    /// code. (component, field)
    probe_allow: Option<(String, String)>,
    /// Lexical frames of local bindings: name -> is a
    /// let-bound closure. A let-bound closure may only be
    /// called directly or aliased by a let binding
    /// (`let g = f;`, chains included, matching the
    /// macro/SV/formal alias form); every other use
    /// (including being passed by name as an adapter
    /// argument) is a closure value, refused by name.
    /// Non-closure bindings are recorded too so shadowing
    /// resolves correctly.
    closures: Vec<FastMap<String, bool>>,
}

fn pat_bound_names(pat: &Pat, out: &mut Vec<String>) {
    match pat {
        Pat::Ident(pi) => {
            out.push(pi.ident.to_string());
            if let Some((_, sub)) = &pi.subpat {
                pat_bound_names(sub, out);
            }
        }
        Pat::Reference(pr) => pat_bound_names(&pr.pat, out),
        Pat::Tuple(tp) => {
            for e in &tp.elems {
                pat_bound_names(e, out);
            }
        }
        Pat::Type(pt) => pat_bound_names(&pt.pat, out),
        Pat::TupleStruct(ts) => {
            for e in &ts.elems {
                pat_bound_names(e, out);
            }
        }
        Pat::Struct(ps) => {
            for f in &ps.fields {
                pat_bound_names(&f.pat, out);
            }
        }
        Pat::Or(po) => {
            for c in &po.cases {
                pat_bound_names(c, out);
            }
        }
        Pat::Slice(ps) => {
            for e in &ps.elems {
                pat_bound_names(e, out);
            }
        }
        _ => {}
    }
}

/// Methods whose last argument is a closure the frontend
/// inlines at the adapter site (iterator / Option /
/// Result / entry adapters). Only a closure literal (or
/// a `Type::default` path) may appear there: a let-bound
/// closure passed by name is a closure value and refuses
/// by name, as anywhere else.
fn is_adapter_method(name: &str) -> bool {
    matches!(
        name,
        "map"
            | "filter_map"
            | "flat_map"
            | "fold"
            | "for_each"
            | "find"
            | "any"
            | "all"
            | "position"
            | "sort_by"
            | "sort_by_key"
            | "min_by"
            | "max_by"
            | "retain"
            | "and_then"
            | "or_else"
            | "unwrap_or_else"
            | "ok_or_else"
            | "map_err"
            | "map_or_else"
            | "or_insert_with"
            | "get_or_insert_with"
            | "then_with"
            | "tick_with"
    )
}

impl<'a> BodyCtx<'a> {
    fn err(&self, msg: impl Into<String>) -> String {
        format!("ratchet driver: {}: {}", self.root, msg.into())
    }

    fn bind_closure_name(&mut self, name: String, is_closure: bool) {
        if self.closures.is_empty() {
            self.closures.push(FastMap::default());
        }
        self.closures.last_mut().unwrap().insert(name, is_closure);
    }

    fn is_closure_name(&self, name: &str) -> bool {
        for frame in self.closures.iter().rev() {
            if let Some(is_closure) = frame.get(name) {
                return *is_closure;
            }
        }
        false
    }

    /// The alias source of a let initializer: a bare
    /// let-bound closure name through parens/groups
    /// (`let g = f;` / `let g = (f);`), matching the SV
    /// alias source form.
    fn alias_source(&self, expr: &Expr) -> Option<String> {
        match expr {
            Expr::Path(p) if p.qself.is_none() && p.path.segments.len() == 1 => {
                let name = p.path.segments[0].ident.to_string();
                self.is_closure_name(&name).then_some(name)
            }
            Expr::Paren(p) => self.alias_source(&p.expr),
            Expr::Group(g) => self.alias_source(&g.expr),
            _ => None,
        }
    }

    fn closure_value_err(&self, name: &str) -> String {
        self.err(format!(
            "closure: local closure `{name}` used as a value in checked code; a let-bound closure may only be called directly (`{name}(..)`) or aliased by a let binding (`let g = {name};`), not passed by name as an adapter argument (map/fold/and_then/...), stored, returned, or passed as a value; spell a closure literal at the adapter site"
        ))
    }

    /// Check a closure body in an allowed position
    /// (let binding, adapter argument, immediate call).
    /// Captures resolve against the enclosing scope, so
    /// impure captures (statics, probe reads, hand-written
    /// defaults) reject exactly as in the enclosing body.
    fn check_closure_body(&mut self, c: &syn::ExprClosure) -> Result<(), String> {
        if c.asyncness.is_some() {
            return Err(self.err(
                "closure: async closure in checked code is not supported",
            ));
        }
        let saved_env = self.env.clone();
        self.closures.push(FastMap::default());
        for p in &c.inputs {
            let mut bound = Vec::new();
            pat_bound_names(p, &mut bound);
            for n in bound {
                self.bind_closure_name(n, false);
            }
            match p {
                Pat::Ident(pi) => {
                    self.env.insert(pi.ident.to_string(), mk_ty("u64"));
                }
                Pat::Type(pt) => {
                    if let Pat::Ident(pi) = &*pt.pat {
                        self.env
                            .insert(pi.ident.to_string(), (*pt.ty).clone());
                    }
                }
                _ => {}
            }
        }
        let res = self.check_expr(&c.body);
        self.closures.pop();
        self.env = saved_env;
        res
    }

    /// The closure argument of an adapter method: a
    /// closure literal, a reference to a literal, or a
    /// `Type::default` function path. A let-bound closure
    /// name there (through parens/a reference too) is a
    /// closure-as-value use and refuses by name, matching
    /// the macro; anything else checks as an ordinary
    /// expression (so a closure value there refuses).
    fn check_adapter_arg(&mut self, expr: &Expr) -> Result<(), String> {
        match expr {
            Expr::Closure(c) => self.check_closure_body(c),
            Expr::Paren(p) => self.check_adapter_arg(&p.expr),
            Expr::Group(g) => self.check_adapter_arg(&g.expr),
            Expr::Reference(r) => self.check_adapter_arg(&r.expr),
            Expr::Path(p) if p.path.segments.len() == 1 => {
                let name = p.path.segments[0].ident.to_string();
                if self.is_closure_name(&name) {
                    Err(self.closure_value_err(&name))
                } else {
                    self.check_expr(expr)
                }
            }
            Expr::Path(p)
                if p.path.segments.len() >= 2
                    && p.path.segments.last().map(|s| s.ident == "default").unwrap_or(false) =>
            {
                let tname = p.path.segments[p.path.segments.len() - 2]
                    .ident
                    .to_string();
                self.check_default_owner(&tname)
            }
            _ => self.check_expr(expr),
        }
    }

    /// `Type::default()` owner gate: a hand-written
    /// `impl Default` visible in the source refuses by
    /// name, as does an unmarked inherent `fn default()`
    /// shadowing the trait method. Derived, primitive,
    /// runtime, and unknown (foreign; driver authority)
    /// owners accept here.
    fn check_default_owner(&self, tname: &str) -> Result<(), String> {
        let owner = if tname == "Self" {
            self.self_ty.clone().unwrap_or_else(|| tname.to_string())
        } else {
            tname.to_string()
        };
        if self.checker.handwritten_default.contains(&owner) {
            return Err(self.err(format!(
                "default: hand-written `impl Default for {owner}` in checked code; only the derived plain-data `Type::default()` lowers in compiled code, so spell the value explicitly or derive Default"
            )));
        }
        if self.checker.inherent_default.contains(&owner)
            && !self.checker.pure_inherent_default.contains(&owner)
        {
            return Err(self.err(format!(
                "default: inherent `{owner}::default()` in checked code is not a marked #[cl_pure] helper and not the derived Default; mark it #[cl_pure] or derive Default"
            )));
        }
        Ok(())
    }

    fn check_fn(&mut self, idx: usize) -> Result<(), String> {
        if self.stack.contains(&idx) {
            if self.synth {
                return Err(self.err(format!(
                    "synth subset (SV P0): recursion reachable from a synth action (call graph cycle through `{}`)",
                    self.checker.fns[idx].name
                )));
            }
            return Ok(());
        }
        if self.visited.contains(&idx) {
            return Ok(());
        }
        self.visited.insert(idx);
        self.stack.push(idx);
        let f = self.checker.fns[idx].clone();
        let saved_env = self.env.clone();
        let saved_self = self.self_ty.clone();
        let saved_allow = self.probe_allow.take();
        let saved_closures = std::mem::replace(&mut self.closures, vec![FastMap::default()]);
        if let Some(st) = &f.self_ty {
            self.self_ty = Some(st.clone());
            self.env.insert("self".to_string(), mk_ty(st));
        }
        for arg in &f.sig.inputs {
            match arg {
                FnArg::Receiver(_) => {}
                FnArg::Typed(pt) => {
                    if let Pat::Ident(pi) = &*pt.pat {
                        self.env.insert(pi.ident.to_string(), (*pt.ty).clone());
                    }
                    let mut bound = Vec::new();
                    pat_bound_names(&pt.pat, &mut bound);
                    for n in bound {
                        self.bind_closure_name(n, false);
                    }
                    let mut seen = FastSet::default();
                    self.checker.walk_storage_type(&pt.ty, self.synth, true, &mut seen)?;
                }
            }
        }
        for g in &f.guards {
            self.check_expr(g)?;
        }
        if self.synth && f.is_action {
            self.synth_scan_block(&f.block)?;
        }
        self.check_block(&f.block)?;
        self.env = saved_env;
        self.self_ty = saved_self;
        self.probe_allow = saved_allow;
        self.closures = saved_closures;
        self.stack.pop();
        Ok(())
    }

    fn synth_scan_block(&self, block: &syn::Block) -> Result<(), String> {
        for stmt in &block.stmts {
            match stmt {
                Stmt::Local(l) => {
                    if let Some(init) = &l.init {
                        self.synth_scan_expr(&init.expr)?;
                    }
                }
                Stmt::Expr(e, _) => self.synth_scan_expr(e)?,
                _ => {}
            }
        }
        Ok(())
    }

    fn synth_scan_expr(&self, expr: &Expr) -> Result<(), String> {
        match expr {
            Expr::Try(_) => {
                return Err(self.err(
                    "synth subset (SV P0): `?` in synth action; `?` is banned in the MVP subset",
                ));
            }
            Expr::Loop(_) => {
                return Err(self.err(
                    "synth subset (SV P0): `loop` in synth action; data-dependent loop termination is excluded",
                ));
            }
            Expr::While(w) => {
                if !while_is_bounded(&w.cond) {
                    return Err(self.err(
                        "synth subset (SV P0): unbounded `while` in synth action; data-dependent loop termination is excluded",
                    ));
                }
                self.synth_scan_expr(&w.cond)?;
                self.synth_scan_block(&w.body)?;
            }
            Expr::ForLoop(f) => {
                if let Expr::Range(r) = &*f.expr {
                    let start_ok = r.start.as_deref().map(range_bound_is_const).unwrap_or(true);
                    let end_ok = r.end.as_deref().map(range_bound_is_const).unwrap_or(false);
                    if !start_ok || !end_ok {
                        return Err(self.err(
                            "synth subset (SV P0): data-dependent `for` range bound in synth action",
                        ));
                    }
                }
                self.synth_scan_expr(&f.expr)?;
                self.synth_scan_block(&f.body)?;
            }
            Expr::Match(m) => {
                self.synth_scan_expr(&m.expr)?;
                for arm in &m.arms {
                    if arm.guard.is_some() {
                        return Err(self.err(
                            "synth subset (SV P0): match guard in synth action; rewrite as a nested `if`",
                        ));
                    }
                    self.synth_scan_expr(&arm.body)?;
                }
            }
            Expr::Lit(l) => {
                if let syn::Lit::Float(_) = l.lit {
                    return Err(self.err(
                        "synth subset (SV P0): float literal in synth action; floats have no MVP datapath lowering",
                    ));
                }
            }
            Expr::Block(b) => self.synth_scan_block(&b.block)?,
            Expr::If(i) => {
                self.synth_scan_expr(&i.cond)?;
                self.synth_scan_block(&i.then_branch)?;
                if let Some((_, e)) = &i.else_branch {
                    self.synth_scan_expr(e)?;
                }
            }
            Expr::Binary(b) => {
                self.synth_scan_expr(&b.left)?;
                self.synth_scan_expr(&b.right)?;
            }
            Expr::Unary(u) => self.synth_scan_expr(&u.expr)?,
            Expr::Paren(p) => self.synth_scan_expr(&p.expr)?,
            Expr::Group(g) => self.synth_scan_expr(&g.expr)?,
            Expr::Call(c) => {
                for a in &c.args {
                    self.synth_scan_expr(a)?;
                }
            }
            Expr::MethodCall(m) => {
                self.synth_scan_expr(&m.receiver)?;
                for a in &m.args {
                    self.synth_scan_expr(a)?;
                }
            }
            Expr::Field(f) => self.synth_scan_expr(&f.base)?,
            Expr::Index(i) => {
                self.synth_scan_expr(&i.expr)?;
                self.synth_scan_expr(&i.index)?;
            }
            Expr::Assign(a) => {
                self.synth_scan_expr(&a.left)?;
                self.synth_scan_expr(&a.right)?;
            }
            Expr::Cast(c) => self.synth_scan_expr(&c.expr)?,
            Expr::Reference(r) => self.synth_scan_expr(&r.expr)?,
            Expr::Tuple(t) => {
                for e in &t.elems {
                    self.synth_scan_expr(e)?;
                }
            }
            Expr::Array(a) => {
                for e in &a.elems {
                    self.synth_scan_expr(e)?;
                }
            }
            Expr::Struct(s) => {
                for f in &s.fields {
                    self.synth_scan_expr(&f.expr)?;
                }
            }
            Expr::Return(r) => {
                if let Some(e) = &r.expr {
                    self.synth_scan_expr(e)?;
                }
            }
            Expr::Break(b) => {
                if let Some(e) = &b.expr {
                    self.synth_scan_expr(e)?;
                }
            }
            Expr::Range(r) => {
                if let Some(e) = &r.start {
                    self.synth_scan_expr(e)?;
                }
                if let Some(e) = &r.end {
                    self.synth_scan_expr(e)?;
                }
            }
            Expr::Closure(c) => self.synth_scan_expr(&c.body)?,
            Expr::Macro(_) => {}
            _ => {}
        }
        Ok(())
    }

    fn check_block(&mut self, block: &syn::Block) -> Result<(), String> {
        self.closures.push(FastMap::default());
        let res = self.check_block_stmts(block);
        self.closures.pop();
        res
    }

    fn check_block_stmts(&mut self, block: &syn::Block) -> Result<(), String> {
        for stmt in &block.stmts {
            match stmt {
                Stmt::Local(l) => {
                    let explicit = match &l.pat {
                        Pat::Type(pt) => Some((*pt.ty).clone()),
                        _ => None,
                    };
                    let mut inferred = explicit.clone();
                    // `let f = |..| ..;` binds a local
                    // closure: checked in place, callable
                    // directly or aliased by a let binding
                    // (`let g = f;`), refused as a value
                    // everywhere else (adapter argument
                    // included). The alias body was checked
                    // at the original binding; the source
                    // resolves before the new name binds, so
                    // chains and self-alias (`let f = f;`)
                    // work. A let-else alias is not the
                    // alias form and refuses as a value.
                    let closure_init: Option<&syn::ExprClosure> = match &l.init {
                        Some(init) => match &*init.expr {
                            Expr::Closure(c) => Some(c),
                            Expr::Paren(p) => match &*p.expr {
                                Expr::Closure(c) => Some(c),
                                _ => None,
                            },
                            _ => None,
                        },
                        None => None,
                    };
                    let pat_ident: Option<String> = match &l.pat {
                        Pat::Ident(pi) => Some(pi.ident.to_string()),
                        Pat::Type(pt) => match &*pt.pat {
                            Pat::Ident(pi) => Some(pi.ident.to_string()),
                            _ => None,
                        },
                        _ => None,
                    };
                    let alias_src: Option<String> = match &l.init {
                        Some(init)
                            if init.diverge.is_none() && pat_ident.is_some() =>
                        {
                            self.alias_source(&init.expr)
                        }
                        _ => None,
                    };
                    if let (Some(c), Some(_)) = (closure_init, &pat_ident) {
                        self.check_closure_body(c)?;
                        inferred = None;
                    } else if alias_src.is_some() {
                        inferred = None;
                    } else if let Some(init) = &l.init {
                        self.check_expr(&init.expr)?;
                        if inferred.is_none() {
                            inferred = self.infer_expr(&init.expr);
                        }
                        if let Some((_, diverge)) = &init.diverge {
                            self.check_expr(diverge)?;
                        }
                    }
                    if let Some(ty) = &inferred {
                        let mut seen = FastSet::default();
                        self.checker.walk_storage_type(ty, self.synth, true, &mut seen)?;
                        self.check_drop_for_type(ty)?;
                    }
                    if let Pat::Ident(pi) = &l.pat {
                        if let Some(ty) = inferred {
                            self.env.insert(pi.ident.to_string(), ty);
                        }
                    } else if let Pat::Type(pt) = &l.pat {
                        if let Pat::Ident(pi) = &*pt.pat {
                            self.env.insert(pi.ident.to_string(), (*pt.ty).clone());
                        }
                    }
                    if (closure_init.is_some() || alias_src.is_some())
                        && pat_ident.is_some()
                    {
                        self.bind_closure_name(pat_ident.unwrap(), true);
                    } else {
                        let mut bound = Vec::new();
                        pat_bound_names(&l.pat, &mut bound);
                        for n in bound {
                            self.bind_closure_name(n, false);
                        }
                    }
                }
                Stmt::Expr(e, _) => self.check_expr(e)?,
                Stmt::Item(_) => {}
                Stmt::Macro(m) => {
                    let name = m.mac.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default();
                    if name == "ghost" {
                        continue;
                    }
                    if name == "probe" {
                        self.check_probe_macro(&m.mac)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn check_drop_for_type(&mut self, ty: &Type) -> Result<(), String> {
        let ty = self.checker.expand_alias(ty);
        if let Some(name) = type_last_name(&ty) {
            if let Some(idx) = self.checker.find_trait_impl(&name, "Drop") {
                self.check_fn(idx)?;
            }
        }
        Ok(())
    }

    fn check_expr(&mut self, expr: &Expr) -> Result<(), String> {
        match expr {
            Expr::Path(p) => {
                if p.path.segments.len() == 1 {
                    let name = p.path.segments[0].ident.to_string();
                    if self.is_closure_name(&name) {
                        return Err(self.closure_value_err(&name));
                    }
                }
                if p.path.segments.len() >= 2
                    && p.path
                        .segments
                        .last()
                        .map(|s| s.ident == "default")
                        .unwrap_or(false)
                {
                    let tname = p.path.segments[p.path.segments.len() - 2]
                        .ident
                        .to_string();
                    return Err(self.err(format!(
                        "default: `{tname}::default` used as a value in checked code; spell the call `{tname}::default()` or pass it as an adapter argument"
                    )));
                }
                if let Some(last) = p.path.segments.last() {
                    let n = last.ident.to_string();
                    if self.checker.statics.contains(&n) {
                        return Err(self.err(format!(
                            "static reference `{n}` in checked code; statics and thread-locals are impure"
                        )));
                    }
                }
                Ok(())
            }
            Expr::Field(f) => {
                self.check_expr(&f.base)?;
                self.check_handle_projection(&f.base, &f.member)?;
                Ok(())
            }
            Expr::MethodCall(m) => {
                let method = m.method.to_string();
                if method == "force" || method == "release" {
                    return Err(self.err("probe force/release is not allowed in checked code"));
                }
                if method == "sample" || method == "forced" {
                    return Err(self.err(format!(
                        "probe: `.{method}()` read in checked code is banned; observation never feeds design logic (read from the testbench)"
                    )));
                }
                if method == "probe_value" {
                    return Err(self.err(
                        "probe payload: `.probe_value()` read in checked code is banned; ProbeVal is write/transform-only in design code (read from the testbench)",
                    ));
                }
                if matches!(
                    method.as_str(),
                    "__cl_probe_current"
                        | "__cl_probe_layer_on"
                        | "__cl_cell"
                        | "__cl_layer_cell"
                        | "__cl_forced_cell"
                        | "__cl_store"
                        | "__cl_store_opt"
                ) {
                    return Err(self.err(format!(
                        "probe: hidden accessor `.{method}()` in checked code is banned; stateful probes are write-only via probe!"
                    )));
                }
                if method == "get" {
                    let recv_is_probe_state = self
                        .infer_expr(&m.receiver)
                        .and_then(|t| type_last_name(&self.checker.expand_alias(&t)))
                        .as_deref()
                        == Some("ProbeState")
                        || self.receiver_is_probe_field(&m.receiver);
                    if recv_is_probe_state {
                        return Err(self.err(
                            "probe: stateful probe `.get()` read in checked code is banned; write-only via probe! (read from the testbench)",
                        ));
                    }
                }
                self.check_expr(&m.receiver)?;
                let nargs = m.args.len();
                for (i, a) in m.args.iter().enumerate() {
                    if is_adapter_method(&method) && i + 1 == nargs {
                        self.check_adapter_arg(a)?;
                    } else {
                        self.check_expr(a)?;
                    }
                }
                if method == "unwrap_or_default" {
                    if let Some(rt) = self.infer_expr(&m.receiver) {
                        if let Some(elem) = option_or_result_ok_name(&rt) {
                            self.check_default_owner(&elem)?;
                        }
                    }
                }
                if method == "sum" || method == "product" {
                    return Err(self.err(
                        "unchecked plain-integer arithmetic in checked code; iterator sum/product overflow semantics flip with build profile",
                    ));
                }
                let recv_ty = self.infer_expr(&m.receiver);
                if let Some(rt) = &recv_ty {
                    let rn = type_last_name(rt).unwrap_or_default();
                    if method == "abs" && is_signed_int_name(&rn) {
                        return Err(self.err(
                            "unchecked plain-integer arithmetic in checked code; signed-integer abs overflow semantics flip with build profile",
                        ));
                    }
                    if method == "pow" && is_plain_int_name(&rn) {
                        return Err(self.err(
                            "unchecked plain-integer arithmetic in checked code; integer pow overflow semantics flip with build profile",
                        ));
                    }
                    if method == "clone" {
                        if let Some(idx) = self.checker.find_trait_impl(&rn, "Clone") {
                            self.check_fn(idx)?;
                        }
                    }
                    if method == "wrapping_add"
                        || method == "wrapping_sub"
                        || method == "wrapping_mul"
                        || method == "wrapping_shl"
                        || method == "wrapping_shr"
                        || method == "wrapping_neg"
                    {
                        if let Some(idx) = self.checker.find_inherent(&rn, &method) {
                            self.check_fn(idx)?;
                        }
                    }
                }
                Ok(())
            }
            Expr::Call(c) => {
                for a in &c.args {
                    self.check_expr(a)?;
                }
                // Direct local-closure call: body was
                // checked at the let binding.
                if let Expr::Path(p) = &*c.func {
                    if p.path.segments.len() == 1 {
                        let name = p.path.segments[0].ident.to_string();
                        if self.is_closure_name(&name) {
                            return Ok(());
                        }
                        if self.env.contains_key(&name)
                            && !self.checker.free_fns.contains_key(&name)
                        {
                            return Err(self.err(format!(
                                "closure: calling local value `{name}` in checked code; only a let-bound closure may be called by name, closure/function values are not plain data"
                            )));
                        }
                    }
                }
                // Immediate closure call.
                match &*c.func {
                    Expr::Closure(cl) => {
                        self.check_closure_body(cl)?;
                        return Ok(());
                    }
                    Expr::Paren(par) => {
                        if let Expr::Closure(cl) = &*par.expr {
                            self.check_closure_body(cl)?;
                            return Ok(());
                        }
                    }
                    Expr::Group(g) => {
                        if let Expr::Closure(cl) = &*g.expr {
                            self.check_closure_body(cl)?;
                            return Ok(());
                        }
                    }
                    _ => {}
                }
                // `Type::default()` / `Default::default()` /
                // `<Type as Default>::default()`, zero-arg:
                // capitalized or primitive owner, accepted
                // unless a hand-written impl is visible.
                if c.args.is_empty() {
                    let owner: Option<Option<String>> = match &*c.func {
                        Expr::Path(p)
                            if p.path.segments.len() >= 2
                                && p.path
                                    .segments
                                    .last()
                                    .map(|s| s.ident == "default")
                                    .unwrap_or(false) =>
                        {
                            Some(Some(
                                p.path.segments[p.path.segments.len() - 2]
                                    .ident
                                    .to_string(),
                            ))
                        }
                        Expr::Path(p) if p.qself.is_some() => {
                            let last = p
                                .path
                                .segments
                                .last()
                                .map(|s| s.ident.to_string())
                                .unwrap_or_default();
                            if last == "default" {
                                Some(
                                    p.qself
                                        .as_ref()
                                        .and_then(|q| type_last_name(&q.ty)),
                                )
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some(owner) = owner {
                        match owner {
                            Some(tname) if tname != "Default" => {
                                self.check_default_owner(&tname)?;
                                // A #[cl_pure] inherent
                                // default() is a pure helper:
                                // check its body as a callee.
                                if self
                                    .checker
                                    .pure_inherent_default
                                    .contains(&tname)
                                {
                                    if let Expr::Path(p) = &*c.func {
                                        let segs: Vec<String> = p
                                            .path
                                            .segments
                                            .iter()
                                            .map(|s| s.ident.to_string())
                                            .collect();
                                        if let Some(idx) =
                                            self.resolve_call_path(&segs)
                                        {
                                            self.check_fn(idx)?;
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                        return Ok(());
                    }
                }
                if let Expr::Path(p) = &*c.func {
                    let segs: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
                    let last = segs.last().cloned().unwrap_or_default();
                    if last == "__cl_mint" {
                        return Err(self.err(
                            "Const<T> mint from a runtime value; Const values must be compile-time constants",
                        ));
                    }
                    if segs.first().map(|s| s.as_str()) == Some("ratchet_stdlib")
                        && !segs.iter().any(|s| s == "pure")
                    {
                        return Err(self.err(format!(
                            "unmarked foreign function `{}` in checked code",
                            segs.join("::")
                        )));
                    }
                    if last == "new" && segs.len() >= 2 && segs[segs.len() - 2] == "Box" {
                        return Err(self.err(
                            "purity: heap allocation `Box::new` in checked code escapes fixed-size storage",
                        ));
                    }
                    if last == "neg" || last == "add" || last == "sub" || last == "mul" || last == "shl" || last == "shr" || last == "div" || last == "rem" {
                        if segs.len() >= 2 && matches!(segs[segs.len() - 2].as_str(), "Neg" | "Add" | "Sub" | "Mul" | "Shl" | "Shr" | "Div" | "Rem") {
                            if let Some(first) = c.args.first() {
                                if let Some(t) = self.infer_expr(first) {
                                    if let Some(n) = type_last_name(&t) {
                                        if is_plain_int_name(&n) {
                                            return Err(self.err(
                                                "unchecked plain-integer arithmetic in checked code; primitive-integer trait arithmetic overflow semantics flip with build profile",
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if last.chars().next().map(|c| c.is_ascii_uppercase()).unwrap_or(false) {
                        if !self.is_known_constructor(&segs) {
                            if let Some(idx) = self.resolve_call_path(&segs) {
                                if !self.checker.fns[idx].is_pure {
                                    return Err(self.err(format!(
                                        "capitalized function `{}` is not a constructor and not a marked #[cl_pure] helper",
                                        segs.join("::")
                                    )));
                                }
                            } else if !matches!(last.as_str(), "Some" | "None" | "Ok" | "Err") {
                                return Err(self.err(format!(
                                    "capitalized function `{}` is not a constructor",
                                    segs.join("::")
                                )));
                            }
                        }
                    }
                    if let Some(idx) = self.resolve_call_path(&segs) {
                        self.check_fn(idx)?;
                    }
                }
                Ok(())
            }
            Expr::Binary(b) => {
                self.check_expr(&b.left)?;
                self.check_expr(&b.right)?;
                let op = &b.op;
                let is_arith = matches!(
                    op,
                    syn::BinOp::Add(_)
                        | syn::BinOp::Sub(_)
                        | syn::BinOp::Mul(_)
                        | syn::BinOp::Shl(_)
                        | syn::BinOp::Shr(_)
                        | syn::BinOp::AddAssign(_)
                        | syn::BinOp::SubAssign(_)
                        | syn::BinOp::MulAssign(_)
                        | syn::BinOp::ShlAssign(_)
                        | syn::BinOp::ShrAssign(_)
                );
                if is_arith {
                    let lt = self.infer_expr(&b.left);
                    let rt = self.infer_expr(&b.right);
                    let ln = lt.as_ref().and_then(type_last_name);
                    let rn = rt.as_ref().and_then(type_last_name);
                    if let Some(n) = &ln {
                        if self.checker.is_component(n) || self.checker.structs.contains_key(n) || self.checker.enums.contains_key(n) {
                            if matches!(op, syn::BinOp::Add(_)) {
                                if let Some(idx) = self.checker.find_trait_impl(n, "Add") {
                                    self.check_fn(idx)?;
                                }
                            }
                        }
                    }
                    let plain = ln.as_deref().map(is_plain_int_name).unwrap_or(false)
                        || rn.as_deref().map(is_plain_int_name).unwrap_or(false);
                    if plain && !self.checker.overflow_pin {
                        return Err(self.err(
                            "unchecked plain-integer arithmetic in checked code; overflow semantics are pinned to fault in every profile — add overflow-checks = true to [profile.dev] and [profile.release]",
                        ));
                    }
                }
                Ok(())
            }
            Expr::Unary(u) => {
                self.check_expr(&u.expr)?;
                if matches!(u.op, syn::UnOp::Neg(_)) {
                    if let Some(t) = self.infer_expr(&u.expr) {
                        if let Some(n) = type_last_name(&t) {
                            if is_signed_int_name(&n) && !self.checker.overflow_pin {
                                return Err(self.err(
                                    "unchecked plain-integer arithmetic in checked code; overflow semantics are pinned to fault in every profile",
                                ));
                            }
                        }
                    }
                }
                Ok(())
            }
            Expr::Index(i) => {
                self.check_expr(&i.expr)?;
                self.check_expr(&i.index)?;
                if let Some(t) = self.infer_expr(&i.expr) {
                    if let Some(n) = type_last_name(&t) {
                        if let Some(idx) = self.checker.find_trait_impl(&n, "Index") {
                            self.check_fn(idx)?;
                        }
                    }
                }
                Ok(())
            }
            Expr::Struct(s) => {
                for f in &s.fields {
                    self.check_expr(&f.expr)?;
                }
                if let Some(rest) = &s.rest {
                    self.check_expr(rest)?;
                }
                if let Some(n) = type_last_name(&Type::Path(syn::TypePath { qself: None, path: s.path.clone() })) {
                    if let Some(idx) = self.checker.find_trait_impl(&n, "Drop") {
                        self.check_fn(idx)?;
                    }
                }
                Ok(())
            }
            Expr::Match(m) => {
                self.check_expr(&m.expr)?;
                for arm in &m.arms {
                    let mut bound = Vec::new();
                    pat_bound_names(&arm.pat, &mut bound);
                    self.closures.push(FastMap::default());
                    for n in bound {
                        self.bind_closure_name(n, false);
                    }
                    let res = (|| {
                        if let Some((_, g)) = &arm.guard {
                            self.check_expr(g)?;
                        }
                        self.check_expr(&arm.body)
                    })();
                    self.closures.pop();
                    res?;
                }
                Ok(())
            }
            Expr::If(i) => {
                self.check_expr(&i.cond)?;
                let mut bound = Vec::new();
                if let Expr::Let(l) = &*i.cond {
                    pat_bound_names(&l.pat, &mut bound);
                }
                self.closures.push(FastMap::default());
                for n in bound {
                    self.bind_closure_name(n, false);
                }
                let res = self.check_block(&i.then_branch);
                self.closures.pop();
                res?;
                if let Some((_, e)) = &i.else_branch {
                    self.check_expr(e)?;
                }
                Ok(())
            }
            Expr::While(w) => {
                self.check_expr(&w.cond)?;
                let mut bound = Vec::new();
                if let Expr::Let(l) = &*w.cond {
                    pat_bound_names(&l.pat, &mut bound);
                }
                self.closures.push(FastMap::default());
                for n in bound {
                    self.bind_closure_name(n, false);
                }
                let res = self.check_block(&w.body);
                self.closures.pop();
                res
            }
            Expr::ForLoop(f) => {
                self.check_expr(&f.expr)?;
                let saved = self.env.clone();
                if let Pat::Ident(pi) = &*f.pat {
                    self.env.insert(pi.ident.to_string(), mk_ty("u64"));
                }
                let mut bound = Vec::new();
                pat_bound_names(&f.pat, &mut bound);
                self.closures.push(FastMap::default());
                for n in bound {
                    self.bind_closure_name(n, false);
                }
                let res = self.check_block(&f.body);
                self.closures.pop();
                self.env = saved;
                res
            }
            Expr::Loop(l) => self.check_block(&l.body),
            Expr::Block(b) => self.check_block(&b.block),
            Expr::Return(r) => {
                if let Some(e) = &r.expr {
                    self.check_expr(e)?;
                }
                Ok(())
            }
            Expr::Break(b) => {
                if let Some(e) = &b.expr {
                    self.check_expr(e)?;
                }
                Ok(())
            }
            Expr::Continue(_) => Ok(()),
            Expr::Range(r) => {
                if let Some(e) = &r.start {
                    self.check_expr(e)?;
                }
                if let Some(e) = &r.end {
                    self.check_expr(e)?;
                }
                Ok(())
            }
            Expr::Tuple(t) => {
                for e in &t.elems {
                    self.check_expr(e)?;
                }
                Ok(())
            }
            Expr::Array(a) => {
                for e in &a.elems {
                    self.check_expr(e)?;
                }
                Ok(())
            }
            Expr::Reference(r) => self.check_expr(&r.expr),
            Expr::Cast(c) => self.check_expr(&c.expr),
            Expr::Paren(p) => self.check_expr(&p.expr),
            Expr::Group(g) => self.check_expr(&g.expr),
            Expr::Assign(a) => {
                self.check_expr(&a.left)?;
                self.check_expr(&a.right)?;
                Ok(())
            }
            Expr::Try(t) => self.check_expr(&t.expr),
            Expr::Closure(_) => Err(self.err(
                "closure: closure literal used as a value in checked code; a closure may only be let-bound (and then called directly by name or aliased by a let binding), passed as a literal adapter argument (map/fold/and_then/...), or called immediately, not stored, returned, or passed as a value",
            )),
            Expr::Macro(m) => {
                let name = m
                    .mac
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                if name == "probe" {
                    self.check_probe_macro(&m.mac)?;
                }
                Ok(())
            }
            Expr::Let(l) => self.check_expr(&l.expr),
            Expr::Unsafe(u) => self.check_block(&u.block),
            _ => Ok(()),
        }
    }


    fn receiver_is_probe_field(&self, recv: &Expr) -> bool {
        if let Expr::Field(f) = recv {
            if let syn::Member::Named(n) = &f.member {
                if let Some(bt) = self.infer_expr(&f.base) {
                    let bn = type_last_name(&self.checker.expand_alias(&bt))
                        .unwrap_or_default();
                    if let Some(comp) = self.checker.components.get(&bn) {
                        return comp
                            .fields
                            .iter()
                            .any(|x| x.name == n.to_string() && x.class == "probe");
                    }
                }
            }
        }
        false
    }

    /// Validate `probe!(self.<stateful> <op> rhs)` in
    /// checked code: form, operator, stateful target,
    /// and the RHS under the probe-read bans with the
    /// bare target allowed as the current value.
    fn check_probe_macro(&mut self, mac: &syn::Macro) -> Result<(), String> {
        if self.probe_allow.is_some() {
            return Err(self.err("probe!: nested probe! update is not allowed"));
        }
        let expr: Expr = syn::parse2(mac.tokens.clone())
            .map_err(|e| self.err(format!("probe!: parse: {e}")))?;
        let (lhs, rhs) = match &expr {
            Expr::Assign(a) => (&*a.left, &*a.right),
            Expr::Binary(b) => match b.op {
                syn::BinOp::AddAssign(_)
                | syn::BinOp::SubAssign(_)
                | syn::BinOp::MulAssign(_) => (&*b.left, &*b.right),
                _ => {
                    return Err(self.err(
                        "probe!: only `=`, `+=`, `-=`, `*=` updates are supported",
                    ))
                }
            },
            _ => {
                return Err(self.err(
                    "probe!: expected `probe!(self.<stateful-probe> <op> <expr>)`",
                ))
            }
        };
        let target = match lhs {
            Expr::Field(f) => match (&*f.base, &f.member) {
                (Expr::Path(p), syn::Member::Named(n)) if p.path.is_ident("self") => {
                    n.to_string()
                }
                _ => {
                    return Err(self.err(
                        "probe!: target must be `self.<stateful-probe-field>`",
                    ))
                }
            },
            _ => {
                return Err(
                    self.err("probe!: target must be `self.<stateful-probe-field>`")
                )
            }
        };
        let comp_name = self.self_ty.clone().ok_or_else(|| {
            self.err(format!(
                "probe!: `self.{target}` outside a component action"
            ))
        })?;
        let comp = self.checker.components.get(&comp_name).ok_or_else(|| {
            self.err(format!(
                "probe!: `self.{target}` in `{comp_name}`, which is not a known component"
            ))
        })?;
        let field = comp.fields.iter().find(|f| f.name == target).ok_or_else(|| {
            self.err(format!("probe!: `{comp_name}` has no field `{target}`"))
        })?;
        if field.class != "probe" || !field.probe_state {
            return Err(self.err(format!(
                "probe!: `self.{target}` is not a stateful probe field (#[probe(state, ..)] ProbeState<T>)"
            )));
        }
        // RHS: no assignments or slot effects (sink reads
        // only); the ordinary checked walk bans probe
        // reads, with the bare target allowed.
        fn scan(ctx: &BodyCtx, e: &Expr) -> Result<(), String> {
            match e {
                Expr::Assign(_) => Err(ctx.err(
                    "probe!: assignment in probe! right-hand side is not allowed",
                )),
                Expr::Binary(b) => {
                    if matches!(
                        b.op,
                        syn::BinOp::AddAssign(_)
                            | syn::BinOp::SubAssign(_)
                            | syn::BinOp::MulAssign(_)
                            | syn::BinOp::ShlAssign(_)
                            | syn::BinOp::ShrAssign(_)
                    ) {
                        return Err(ctx.err(
                            "probe!: assignment in probe! right-hand side is not allowed",
                        ));
                    }
                    scan(ctx, &b.left)?;
                    scan(ctx, &b.right)
                }
                Expr::MethodCall(m) => {
                    let method = m.method.to_string();
                    if matches!(
                        method.as_str(),
                        "set" | "consume" | "take" | "call" | "try_call" | "push"
                    ) {
                        return Err(ctx.err(format!(
                            "probe!: slot effect `.{method}()` in probe! right-hand side is not allowed (sink reads only)"
                        )));
                    }
                    scan(ctx, &m.receiver)?;
                    for a in &m.args {
                        scan(ctx, a)?;
                    }
                    Ok(())
                }
                Expr::Call(c) => {
                    for a in &c.args {
                        scan(ctx, a)?;
                    }
                    Ok(())
                }
                Expr::Field(f) => scan(ctx, &f.base),
                Expr::Index(i) => {
                    scan(ctx, &i.expr)?;
                    scan(ctx, &i.index)
                }
                Expr::Unary(u) => scan(ctx, &u.expr),
                Expr::Paren(p) => scan(ctx, &p.expr),
                Expr::Group(g) => scan(ctx, &g.expr),
                Expr::Reference(r) => scan(ctx, &r.expr),
                Expr::Cast(c) => scan(ctx, &c.expr),
                Expr::Tuple(t) => {
                    for e in &t.elems {
                        scan(ctx, e)?;
                    }
                    Ok(())
                }
                Expr::Array(a) => {
                    for e in &a.elems {
                        scan(ctx, e)?;
                    }
                    Ok(())
                }
                Expr::Struct(st) => {
                    for f in &st.fields {
                        scan(ctx, &f.expr)?;
                    }
                    Ok(())
                }
                Expr::If(i) => {
                    scan(ctx, &i.cond)?;
                    for stmt in &i.then_branch.stmts {
                        if let Stmt::Expr(e, _) = stmt {
                            scan(ctx, e)?;
                        }
                    }
                    if let Some((_, e)) = &i.else_branch {
                        scan(ctx, e)?;
                    }
                    Ok(())
                }
                Expr::Match(m) => {
                    scan(ctx, &m.expr)?;
                    for arm in &m.arms {
                        scan(ctx, &arm.body)?;
                    }
                    Ok(())
                }
                Expr::Block(b) => {
                    for stmt in &b.block.stmts {
                        if let Stmt::Expr(e, _) = stmt {
                            scan(ctx, e)?;
                        }
                    }
                    Ok(())
                }
                _ => Ok(()),
            }
        }
        scan(self, rhs)?;
        let saved = self.probe_allow.replace((comp_name, target));
        let res = self.check_expr(rhs);
        self.probe_allow = saved;
        res
    }

    fn check_handle_projection(&self, base: &Expr, member: &syn::Member) -> Result<(), String> {
        let field = match member {
            syn::Member::Named(i) => i.to_string(),
            syn::Member::Unnamed(_) => return Ok(()),
        };
        if let Some(bt) = self.infer_expr(base) {
            let bn = type_last_name(&bt).unwrap_or_default();
            if let Some(comp) = self.checker.components.get(&bn) {
                if let Some(f) = comp.fields.iter().find(|f| f.name == field) {
                    if f.class == "probe"
                        && self.probe_allow.as_ref()
                            != Some(&(bn.clone(), field.clone()))
                    {
                        return Err(self.err(format!(
                            "probe: probe field `{field}` of `{bn}` touched in checked code; probes are write-only (stateful via probe!, computed/rw by declaration) and read from the testbench"
                        )));
                    }
                    if f.class != "caller" {
                        let mut seen = FastSet::default();
                        if self.checker.contains_wiring(&f.ty, &mut seen) {
                            return Err(self.err(format!(
                                "interface-only access: action projects through handle/wiring field `{field}` of `{bn}`"
                            )));
                        }
                    }
                }
            }
            let mut seen = FastSet::default();
            if self.checker.contains_wiring(&bt, &mut seen) && !self.checker.is_component(&bn) {
                return Err(self.err(format!(
                    "interface-only access: action projects through handle-containing value `{bn}`"
                )));
            }
        }
        Ok(())
    }

    fn is_known_constructor(&self, segs: &[String]) -> bool {
        let last = segs.last().map(String::as_str).unwrap_or("");
        if matches!(last, "Some" | "None" | "Ok" | "Err") {
            return true;
        }
        if self.checker.tuple_structs.contains(last) || self.checker.enum_variants.contains(last) {
            return true;
        }
        if segs.len() >= 2 && segs[segs.len() - 2] == "Self" {
            if let Some(st) = &self.self_ty {
                if self.checker.enum_variants.contains(last) {
                    return true;
                }
                if self.checker.find_inherent(st, last).is_some() {
                    return true;
                }
            }
        }
        false
    }

    fn resolve_call_path(&self, segs: &[String]) -> Option<usize> {
        if segs.is_empty() {
            return None;
        }
        let last = &segs[segs.len() - 1];
        if segs.len() == 1 {
            return self.checker.find_free_fn(&[], last);
        }
        if segs.len() == 2 {
            if segs[0] == "Self" {
                if let Some(st) = &self.self_ty {
                    if let Some(i) = self.checker.find_inherent(st, last) {
                        return Some(i);
                    }
                }
            }
            if let Some(i) = self.checker.find_free_fn(&[segs[0].clone()], last) {
                return Some(i);
            }
            if let Some(i) = self.checker.find_inherent(&segs[0], last) {
                return Some(i);
            }
            if let Some(i) = self.checker.find_free_fn(&[], last) {
                return Some(i);
            }
            return None;
        }
        let ty = &segs[segs.len() - 2];
        let module = &segs[..segs.len() - 2];
        if let Some(i) = self.checker.find_inherent(ty, last) {
            return Some(i);
        }
        if let Some(i) = self.checker.find_free_fn(module, last) {
            return Some(i);
        }
        None
    }

    fn infer_expr(&self, expr: &Expr) -> Option<Type> {
        match expr {
            Expr::Lit(l) => match &l.lit {
                syn::Lit::Int(i) => {
                    let suf = i.suffix();
                    if suf.is_empty() {
                        Some(mk_ty("i32"))
                    } else {
                        Some(mk_ty(suf))
                    }
                }
                syn::Lit::Float(f) => {
                    let suf = f.suffix();
                    if suf.is_empty() {
                        Some(mk_ty("f64"))
                    } else {
                        Some(mk_ty(suf))
                    }
                }
                syn::Lit::Bool(_) => Some(mk_ty("bool")),
                syn::Lit::Char(_) => Some(mk_ty("char")),
                syn::Lit::Str(_) => Some(syn::parse_quote!(&'static str)),
                _ => None,
            },
            Expr::Path(p) => {
                let segs: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
                if segs.len() == 1 {
                    let n = &segs[0];
                    if let Some(t) = self.env.get(n) {
                        return Some(t.clone());
                    }
                    if n == "self" {
                        return self.self_ty.as_ref().map(|s| mk_ty(s));
                    }
                    if n == "None" {
                        return Some(syn::parse_quote!(Option<u64>));
                    }
                    if self.checker.enum_variants.contains(n) {
                        for (ename, e) in &self.checker.enums {
                            if e.variants.iter().any(|(v, _)| v == n) {
                                return Some(mk_ty(ename));
                            }
                        }
                    }
                    if self.checker.tuple_structs.contains(n) {
                        return Some(mk_ty(n));
                    }
                    return None;
                }
                let last = segs.last().unwrap();
                if self.checker.enum_variants.contains(last) {
                    for (ename, e) in &self.checker.enums {
                        if e.variants.iter().any(|(v, _)| v == last) {
                            return Some(mk_ty(ename));
                        }
                    }
                }
                if segs.len() >= 2 && segs[segs.len() - 2] == "Self" {
                    return self.self_ty.as_ref().map(|s| mk_ty(s));
                }
                None
            }
            Expr::Field(f) => {
                let bt = self.infer_expr(&f.base)?;
                let bt = self.checker.expand_alias(&bt);
                if let syn::Member::Named(name) = &f.member {
                    return self.checker.field_type(&bt, &name.to_string());
                }
                None
            }
            Expr::MethodCall(m) => {
                let rt = self.infer_expr(&m.receiver);
                let method = m.method.to_string();
                let rn = rt.as_ref().and_then(type_last_name);
                if method == "clone" || method == "abs" || method == "pow" || method == "min" || method == "max" {
                    return rt;
                }
                if method == "consume" || method == "peek" {
                    if let Some(r) = &rt {
                        if type_last_name(r).as_deref() == Some("Pending") {
                            return type_generic_args(r).into_iter().next();
                        }
                    }
                    return None;
                }
                if method == "unwrap_or" {
                    if let Some(r) = &rt {
                        if type_last_name(r).as_deref() == Some("Option") {
                            return type_generic_args(r).into_iter().next();
                        }
                    }
                    return m.args.first().and_then(|a| self.infer_expr(a));
                }
                if method == "len" || method == "capacity" || method == "count" {
                    return Some(mk_ty("usize"));
                }
                if matches!(method.as_str(), "is_empty" | "is_full" | "is_init" | "valid" | "rdy" | "resp_valid" | "is_zero" | "to_bool") {
                    return Some(mk_ty("bool"));
                }
                if method == "get" {
                    if let Some(r) = &rt {
                        if matches!(
                            type_last_name(r).as_deref(),
                            Some("Const" | "Poison" | "ProbeState")
                        ) {
                            return type_generic_args(r).into_iter().next();
                        }
                    }
                    return None;
                }
                if method == "probe_value" {
                    if let Some(r) = &rt {
                        if type_last_name(r).as_deref() == Some("ProbeVal") {
                            return type_generic_args(r).into_iter().next();
                        }
                    }
                    return None;
                }
                if method == "wrapping_add" || method == "wrapping_sub" {
                    if let Some(r) = &rt {
                        if type_last_name(r).as_deref() == Some("ProbeVal") {
                            return rt;
                        }
                    }
                }
                if method == "resp" || method == "call" || method == "try_call" {
                    if let Some(r) = &rt {
                        let args = type_generic_args(r);
                        if args.len() >= 2 {
                            return args.last().cloned();
                        }
                    }
                    return None;
                }
                if method == "as_slice" || method == "drain" || method == "iter" {
                    return None;
                }
                if let Some(rn) = rn {
                    if let Some(idx) = self.checker.find_inherent(&rn, &method) {
                        return self.checker.fn_return_type(idx);
                    }
                }
                None
            }
            Expr::Call(c) => {
                if let Expr::Path(p) = &*c.func {
                    let segs: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
                    let last = segs.last().cloned().unwrap_or_default();
                    if last == "Some" {
                        let inner = c.args.first().and_then(|a| self.infer_expr(a)).unwrap_or_else(|| mk_ty("u64"));
                        return Some(syn::parse_quote!(Option<#inner>));
                    }
                    if last == "Ok" || last == "Err" {
                        return Some(mk_ty("Result"));
                    }
                    if last == "new" && segs.len() >= 2 && segs[segs.len() - 2] == "Box" {
                        let inner = c.args.first().and_then(|a| self.infer_expr(a)).unwrap_or_else(|| mk_ty("u64"));
                        return Some(syn::parse_quote!(Box<#inner>));
                    }
                    if last == "new" && segs.len() >= 2 && segs[segs.len() - 2] == "PendingBatch" {
                        return Some(mk_ty("PendingBatch<u64, 4>"));
                    }
                    if last == "uninit" && segs.len() >= 2 && segs[segs.len() - 2] == "Poison" {
                        return Some(mk_ty("Poison<u64>"));
                    }
                    if last == "default" && segs.len() >= 2 && segs[segs.len() - 2] == "Default" {
                        return None;
                    }
                    if (last == "new" || last == "from")
                        && segs.len() >= 2
                        && segs[segs.len() - 2] == "ProbeVal"
                    {
                        let inner = c
                            .args
                            .first()
                            .and_then(|a| self.infer_expr(a))
                            .unwrap_or_else(|| mk_ty("u64"));
                        return Some(syn::parse_quote!(ProbeVal<#inner>));
                    }
                    if let Some(idx) = self.resolve_call_path(&segs) {
                        if let Some(rt) = self.checker.fn_return_type(idx) {
                            if type_last_name(&rt).as_deref() == Some("Self") {
                                if let Some(st) = &self.checker.fns[idx].self_ty {
                                    return Some(mk_ty(st));
                                }
                            }
                            return Some(rt);
                        }
                    }
                    if self.checker.tuple_structs.contains(&last) {
                        return Some(mk_ty(&last));
                    }
                    if self.checker.enum_variants.contains(&last) {
                        for (ename, e) in &self.checker.enums {
                            if e.variants.iter().any(|(v, _)| v == &last) {
                                return Some(mk_ty(ename));
                            }
                        }
                    }
                    if segs.len() >= 2 && segs[segs.len() - 2] == "Self" {
                        return self.self_ty.as_ref().map(|s| mk_ty(s));
                    }
                }
                None
            }
            Expr::Binary(b) => {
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
                ) {
                    return Some(mk_ty("bool"));
                }
                if matches!(
                    b.op,
                    syn::BinOp::AddAssign(_)
                        | syn::BinOp::SubAssign(_)
                        | syn::BinOp::MulAssign(_)
                        | syn::BinOp::ShlAssign(_)
                        | syn::BinOp::ShrAssign(_)
                ) {
                    return self.infer_expr(&b.left);
                }
                self.infer_expr(&b.left).or_else(|| self.infer_expr(&b.right))
            }
            Expr::Unary(u) => match u.op {
                syn::UnOp::Not(_) => Some(mk_ty("bool")),
                syn::UnOp::Deref(_) => {
                    let t = self.infer_expr(&u.expr)?;
                    if let Type::Reference(r) = self.checker.expand_alias(&t) {
                        Some((*r.elem).clone())
                    } else {
                        None
                    }
                }
                _ => self.infer_expr(&u.expr),
            },
            Expr::Reference(r) => {
                let inner = self.infer_expr(&r.expr).unwrap_or_else(|| mk_ty("u64"));
                if r.mutability.is_some() {
                    Some(syn::parse_quote!(&mut #inner))
                } else {
                    Some(syn::parse_quote!(&#inner))
                }
            }
            Expr::Cast(c) => Some((*c.ty).clone()),
            Expr::Paren(p) => self.infer_expr(&p.expr),
            Expr::Group(g) => self.infer_expr(&g.expr),
            Expr::Index(i) => {
                let bt = self.infer_expr(&i.expr)?;
                let bt = self.checker.expand_alias(&bt);
                match bt {
                    Type::Array(a) => Some((*a.elem).clone()),
                    Type::Reference(r) => {
                        if let Type::Array(a) = self.checker.expand_alias(&r.elem) {
                            Some((*a.elem).clone())
                        } else {
                            None
                        }
                    }
                    Type::Path(ref p) => {
                        let n = p.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default();
                        if n == "Vec" || n == "PendingBatch" {
                            return type_generic_args(&bt).into_iter().next();
                        }
                        None
                    }
                    _ => None,
                }
            }
            Expr::Struct(s) => {
                let n = s.path.segments.last().map(|s| s.ident.to_string())?;
                Some(mk_ty(&n))
            }
            Expr::Tuple(t) => {
                let elems: Vec<Type> = t.elems.iter().map(|e| self.infer_expr(e).unwrap_or_else(|| mk_ty("u64"))).collect();
                Some(syn::parse_quote!((#(#elems),*)))
            }
            Expr::Array(a) => {
                let inner = a.elems.first().and_then(|e| self.infer_expr(e)).unwrap_or_else(|| mk_ty("u64"));
                Some(syn::parse_quote!([#inner; 4]))
            }
            Expr::Match(m) => m.arms.first().and_then(|a| self.infer_expr(&a.body)),
            Expr::If(i) => self.infer_expr(&i.then_branch.stmts.last().and_then(|s| match s {
                Stmt::Expr(e, _) => Some(e),
                _ => None,
            }).cloned().unwrap_or_else(|| syn::parse_quote!(0))),
            Expr::Block(b) => b.block.stmts.last().and_then(|s| match s {
                Stmt::Expr(e, _) => self.infer_expr(e),
                _ => None,
            }),
            Expr::Return(r) => r.expr.as_ref().and_then(|e| self.infer_expr(e)),
            _ => None,
        }
    }
}

fn while_is_bounded(cond: &Expr) -> bool {
    match cond {
        Expr::Binary(b) => matches!(
            b.op,
            syn::BinOp::Lt(_) | syn::BinOp::Le(_) | syn::BinOp::Gt(_) | syn::BinOp::Ge(_) | syn::BinOp::Ne(_)
        ),
        Expr::Paren(p) => while_is_bounded(&p.expr),
        Expr::Group(g) => while_is_bounded(&g.expr),
        _ => false,
    }
}

fn is_screaming(s: &str) -> bool {
    !s.is_empty() && s.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
}

fn range_bound_is_const(expr: &Expr) -> bool {
    match expr {
        Expr::Lit(_) => true,
        Expr::Path(p) => match p.path.segments.last() {
            Some(seg) => {
                let n = seg.ident.to_string();
                is_screaming(&n)
                    || (n.len() == 1 && n.chars().next().is_some_and(|c| c.is_ascii_uppercase()))
                    || (p.path.segments.len() >= 2 && n.chars().next().is_some_and(|c| c.is_ascii_uppercase()))
            }
            None => false,
        },
        Expr::Paren(p) => range_bound_is_const(&p.expr),
        Expr::Group(g) => range_bound_is_const(&g.expr),
        Expr::Unary(u) => range_bound_is_const(&u.expr),
        Expr::Binary(b) => range_bound_is_const(&b.left) && range_bound_is_const(&b.right),
        Expr::Cast(c) => range_bound_is_const(&c.expr),
        _ => false,
    }
}

fn overflow_pin_for(path: &Path) -> bool {
    let mut dir = path.parent();
    for _ in 0..8 {
        let Some(d) = dir else { break };
        let manifest = d.join("Cargo.toml");
        if manifest.exists() {
            if let Ok(text) = std::fs::read_to_string(&manifest) {
                if text.contains("overflow-checks = true") || text.contains("overflow-checks=true") {
                    return true;
                }
                if text.contains("[workspace]") {
                    return false;
                }
            }
        }
        dir = d.parent();
    }
    true
}

pub fn check_paths(paths: &[&Path]) -> Result<(), String> {
    let pin = paths.first().map(|p| overflow_pin_for(p)).unwrap_or(true);
    let mut checker = Checker::new(pin);
    for path in paths {
        let src = std::fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
        let file = syn::parse_file(&src).map_err(|e| format!("parse {}: {e}", path.display()))?;
        checker.collect_file(&file);
    }
    checker.check_storage()?;
    for (idx, f) in checker.fns.iter().enumerate() {
        if !f.is_action && !f.is_pure {
            continue;
        }
        let synth = f
            .self_ty
            .as_ref()
            .and_then(|t| checker.components.get(t))
            .map(|c| c.synth)
            .unwrap_or(false)
            && f.is_action;
        let mut ctx = BodyCtx {
            checker: &checker,
            root: format!("{}", f.name),
            synth,
            self_ty: f.self_ty.clone(),
            env: FastMap::default(),
            stack: Vec::new(),
            visited: FastSet::default(),
            probe_allow: None,
            closures: vec![FastMap::default()],
        };
        ctx.check_fn(idx)?;
    }
    for comp in checker.components.values() {
        for f in &comp.fields {
            if f.class != "probe" {
                continue;
            }
            let ty_name = type_last_name(&checker.expand_alias(&f.ty))
                .unwrap_or_default();
            if f.probe_state {
                if ty_name != "ProbeState" {
                    return Err(format!(
                        "ratchet driver: probe `{}` of `{}`: #[probe(state, ..)] requires a ProbeState<T> field",
                        f.name, comp.name
                    ));
                }
                if f.probe_defaults.is_empty() {
                    return Err(format!(
                        "ratchet driver: probe `{}` of `{}`: stateful probe requires default = ..",
                        f.name, comp.name
                    ));
                }
                if !f.probe_exprs.is_empty() || !f.probe_targets.is_empty() {
                    return Err(format!(
                        "ratchet driver: probe `{}` of `{}`: stateful probe takes no expr/target",
                        f.name, comp.name
                    ));
                }
            } else if ty_name == "ProbeState" {
                return Err(format!(
                    "ratchet driver: probe `{}` of `{}`: ProbeState<T> field requires #[probe(state, ..)]",
                    f.name, comp.name
                ));
            } else if ty_name != "Probe" {
                return Err(format!(
                    "ratchet driver: probe `{}` of `{}`: probe field must be Probe<T> or ProbeState<T>",
                    f.name, comp.name
                ));
            }
            for e in f.probe_exprs.iter().chain(f.probe_targets.iter()) {
                let mut ctx = BodyCtx {
                    checker: &checker,
                    root: format!("probe `{}` of `{}`", f.name, comp.name),
                    synth: comp.synth,
                    self_ty: Some(comp.name.clone()),
                    env: FastMap::default(),
                    stack: Vec::new(),
                    visited: FastSet::default(),
                    probe_allow: None,
                    closures: vec![FastMap::default()],
                };
                ctx.check_expr(e)?;
            }
            // Stateful default: checked code, but the
            // payload is excluded from synth, so no
            // synth-subset restriction.
            for e in &f.probe_defaults {
                let mut ctx = BodyCtx {
                    checker: &checker,
                    root: format!("probe `{}` of `{}`", f.name, comp.name),
                    synth: false,
                    self_ty: Some(comp.name.clone()),
                    env: FastMap::default(),
                    stack: Vec::new(),
                    visited: FastSet::default(),
                    probe_allow: None,
                    closures: vec![FastMap::default()],
                };
                ctx.check_expr(e)?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod probe_check_tests {
    use super::check_paths;
    use std::path::PathBuf;

    fn check_src(name: &str, src: &str) -> Result<(), String> {
        let dir = std::env::temp_dir().join(format!(
            "ratchet-frontend-probe-check-{}-{name}",
            std::process::id()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let path: PathBuf = dir.join("lib.rs");
        std::fs::write(&path, src).unwrap();
        let res = check_paths(&[&path]);
        let _ = std::fs::remove_dir_all(&dir);
        res
    }

    const HEAD: &str = "use ratchet::{cl_component, cl_impl, probe, Next, Probe, ProbeState, ProbeVal};\n";

    #[test]
    fn clean_stateful_probe_and_probe_val_accepted() {
        let src = format!(
            "{HEAD}
#[cl_component(synth)]
pub struct Fetch {{
    #[state(default = 0)] pub pc: u64,
    #[next] pub pc_next: Next<u64>,
    #[state(default = ProbeVal::new(0))] pub seq: ProbeVal<u64>,
    #[probe(layer = \"perf\", expr = self.pc)] pub pc_probe: Probe<u64>,
    #[probe(state, layer = \"perf\", default = 0)] pub cycles: ProbeState<u64>,
    #[probe(state, layer = \"perf\", default = 0)] pub peak: ProbeState<u64>,
}}
#[cl_impl]
impl Fetch {{
    #[once] pub fn step(&mut self) {{
        probe!(self.cycles += 1);
        probe!(self.peak = self.peak.max(self.pc));
        let tag = self.seq.wrapping_add(1);
        self.pc_next.set(self.pc + 4);
        let _ = tag;
    }}
}}
"
        );
        assert_eq!(check_src("clean", &src), Ok(()));
    }

    #[test]
    fn probe_reads_rejected_by_name() {
        let state_read = format!(
            "{HEAD}
#[cl_component(synth)]
pub struct Comp {{
    #[state(default = 0)] pub pc: u64,
    #[next] pub pc_next: Next<u64>,
    #[probe(state, layer = \"perf\", default = 0)] pub cycles: ProbeState<u64>,
    #[probe(layer = \"perf\", expr = self.cycles.get())] pub chained: Probe<u64>,
}}
#[cl_impl]
impl Comp {{ #[once] pub fn step(&mut self) {{ probe!(self.cycles += 1); }} }}
"
        );
        let err = check_src("state-read", &state_read).unwrap_err();
        assert!(err.contains("stateful probe `.get()`"), "{err}");

        let val_read = format!(
            "{HEAD}
#[cl_component(synth)]
pub struct Comp {{
    #[state(default = ProbeVal::new(0))] pub seq: ProbeVal<u64>,
    #[probe(layer = \"perf\", expr = self.seq.probe_value())] pub seq_probe: Probe<u64>,
}}
#[cl_impl]
impl Comp {{ #[once] pub fn step(&mut self) {{}} }}
"
        );
        let err = check_src("val-read", &val_read).unwrap_err();
        assert!(err.contains("`.probe_value()`"), "{err}");
    }

    #[test]
    fn probe_macro_bad_forms_rejected_by_name() {
        let bad_target = format!(
            "{HEAD}
#[cl_component(synth)]
pub struct Comp {{
    #[state(default = 0)] pub pc: u64,
    #[next] pub pc_next: Next<u64>,
}}
#[cl_impl]
impl Comp {{ #[once] pub fn step(&mut self) {{ probe!(self.pc += 1); }} }}
"
        );
        let err = check_src("bad-target", &bad_target).unwrap_err();
        assert!(err.contains("not a stateful probe"), "{err}");

        let bad_op = format!(
            "{HEAD}
#[cl_component(synth)]
pub struct Comp {{
    #[probe(state, layer = \"perf\", default = 0)] pub cycles: ProbeState<u64>,
}}
#[cl_impl]
impl Comp {{ #[once] pub fn step(&mut self) {{ probe!(self.cycles /= 2); }} }}
"
        );
        let err = check_src("bad-op", &bad_op).unwrap_err();
        assert!(err.contains("only `=`, `+=`, `-=`, `*=`"), "{err}");
    }

    #[test]
    fn closure_and_derived_default_accepted() {
        let src = format!(
            "{HEAD}
#[derive(Clone, Copy, Default)]
pub struct Inner {{ pub x: u64 }}
#[cl_component(synth)]
pub struct Comp {{
    #[state(default = 0)] pub pc: u64,
    #[next] pub pc_next: Next<u64>,
}}
#[cl_impl]
impl Comp {{
    #[once] pub fn step(&mut self) {{
        let base = self.pc;
        let f = |x: u64| x.wrapping_add(base);
        let h = |x: u64| x.wrapping_add(self.pc);
        let g = |x: u64| f(x).wrapping_add(1);
        let f2 = f;
        let f3 = f2;
        let f = f;
        let mut counter = 0u64;
        let mut bump = || {{
            counter = counter.wrapping_add(1);
            counter
        }};
        let _ = bump();
        let mut bump2 = bump;
        let mut mc = 0u64;
        let mut minc = move || {{
            mc = mc.wrapping_add(1);
            mc
        }};
        let _ = minc();
        let mut minc2 = minc;
        let i = Inner::default();
        let r = None::<Inner>.unwrap_or_default();
        let s = Some(1u64).map(|x: u64| x.wrapping_add(1)).unwrap_or(0);
        self.pc_next.set(g(h(1)).wrapping_add(f3(0)).wrapping_add(f(0)).wrapping_add(bump2()).wrapping_add(minc2()).wrapping_add(minc()).wrapping_add(i.x).wrapping_add(r.x).wrapping_add(s));
    }}
}}
"
        );
        assert_eq!(check_src("closure-default", &src), Ok(()));
    }

    #[test]
    fn closure_impure_and_as_value_rejected_by_name() {
        let head = "use ratchet::{cl_component, cl_impl, Next};
static SECRET: u64 = 1;
";
        let comp = "
#[cl_component(synth)]
pub struct Comp {
    #[state(default = 0)] pub pc: u64,
    #[next] pub pc_next: Next<u64>,
}
";
        let impure = format!(
            "{head}{comp}
#[cl_impl]
impl Comp {{ #[once] pub fn step(&mut self) {{
    let f = |x: u64| x.wrapping_add(SECRET);
    self.pc_next.set(f(1));
}} }}
"
        );
        let err = check_src("closure-static", &impure).unwrap_err();
        assert!(err.contains("SECRET"), "{err}");

        // Aliasing a let-bound closure by a let binding
        // is accepted (chains and self-alias included),
        // matching the macro/SV/formal alias form; the
        // alias is callable directly like the original.
        let alias = format!(
            "{head}{comp}
#[cl_impl]
impl Comp {{ #[once] pub fn step(&mut self) {{
    let f = |x: u64| x.wrapping_add(1);
    let g = f;
    let h = g;
    let f = f;
    self.pc_next.set(h(1).wrapping_add(f(2)));
}} }}
"
        );
        assert_eq!(check_src("closure-alias", &alias), Ok(()));

        // Storing a let-bound closure as a value still
        // refuses by name.
        let as_value = format!(
            "{head}{comp}
#[cl_impl]
impl Comp {{ #[once] pub fn step(&mut self) {{
    let f = |x: u64| x.wrapping_add(1);
    let pair = (f, 1u64);
    self.pc_next.set(pair.1);
}} }}
"
        );
        let err = check_src("closure-value", &as_value).unwrap_err();
        assert!(
            err.contains("closure: local closure `f` used as a value"),
            "{err}"
        );

        // A let-bound closure passed by name to an
        // adapter is a closure-as-value use (matching
        // the macro/SV/formal refusal); only a closure
        // literal may be an adapter argument. Parens and
        // a reference do not launder the name.
        for arg in ["f", "(f)", "&f"] {
            let adapter = format!(
                "{head}{comp}\n#[cl_impl]\nimpl Comp {{ #[once] pub fn step(&mut self) {{\n    let f = |x: u64| x.wrapping_add(1);\n    let s = Some(1u64).map({arg}).unwrap_or(0);\n    self.pc_next.set(s);\n}} }}\n"
            );
            let err = check_src("closure-adapter", &adapter).unwrap_err();
            assert!(
                err.contains("closure: local closure `f` used as a value"),
                "{arg}: {err}"
            );
            assert!(err.contains("adapter"), "{arg}: {err}");
        }
    }

    #[test]
    fn handwritten_default_rejected_by_name() {
        let src = format!(
            "{HEAD}
pub struct Sneaky {{ pub x: u64 }}
impl Default for Sneaky {{
    fn default() -> Self {{ Sneaky {{ x: 0x5eed }} }}
}}
#[cl_component(synth)]
pub struct Comp {{
    #[state(default = 0)] pub pc: u64,
    #[next] pub pc_next: Next<u64>,
}}
#[cl_impl]
impl Comp {{
    #[once] pub fn step(&mut self) {{
        self.pc_next.set(Sneaky::default().x);
    }}
}}
"
        );
        let err = check_src("handwritten-default", &src).unwrap_err();
        assert!(err.contains("hand-written"), "{err}");
    }
}
