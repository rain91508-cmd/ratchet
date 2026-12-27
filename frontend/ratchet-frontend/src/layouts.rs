#![allow(dead_code)]
use crate::model::{Model, StructDef};
use crate::types::Ty;
use crate::hash::FastMap;
use std::collections::{BTreeMap, BTreeSet};
use std::cell::RefCell;

thread_local! {
    static ENUM_PATHS: RefCell<FastMap<String, String>> = RefCell::new(FastMap::default());
}

pub fn set_enum_paths(paths: FastMap<String, String>) {
    ENUM_PATHS.with(|p| *p.borrow_mut() = paths);
}

/// LayoutPlan::build with a resident-session memo keyed by
/// (header_hash, instantiation_hash): a body-only edit
/// reuses the plan. The enum-paths side effect of build
/// is replayed on a hit.
pub fn build_memo(model: &Model) -> LayoutPlan {
    if crate::resident::enabled() {
        thread_local! {
            static MEMO: RefCell<Option<(u64, u64, LayoutPlan)>> = const { RefCell::new(None) };
        }
        let key = (model.header_hash, model.instantiation_hash());
        let hit = MEMO.with(|m| {
            m.borrow()
                .as_ref()
                .filter(|(h, i, _)| (*h, *i) == key)
                .map(|(_, _, plan)| plan.clone())
        });
        if let Some(plan) = hit {
            let mut epaths: FastMap<String, String> = FastMap::default();
            for ed in model.enums.values() {
                epaths.insert(ed.name.clone(), ed.rust_path.clone());
            }
            set_enum_paths(epaths);
            return plan;
        }
        let plan = LayoutPlan::build(model);
        MEMO.with(|m| *m.borrow_mut() = Some((key.0, key.1, plan.clone())));
        return plan;
    }
    LayoutPlan::build(model)
}

fn enum_rust_path(name: &str) -> String {
    ENUM_PATHS.with(|p| p.borrow().get(name).cloned()).unwrap_or_else(|| name.to_string())
}

fn len_has_param(l: &crate::types::ArrayLen) -> bool {
    matches!(l, crate::types::ArrayLen::Param(_))
}

fn ty_has_param(ty: &Ty) -> bool {
    match ty {
        Ty::Param(_) => true,
        Ty::Array(e, l) | Ty::PendingBatch(e, l) => ty_has_param(e) || len_has_param(l),
        Ty::Bits(l) => len_has_param(l),
        Ty::Slice(e) | Ty::Vec(e) | Ty::VecDeque(e) | Ty::Box(e)
        | Ty::Option(e) | Ty::Pending(e) | Ty::Next(e)
        | Ty::Poison(e) | Ty::Probe(e) | Ty::Ref(e) | Ty::RefMut(e) => ty_has_param(e),
        Ty::Tuple(es) => es.iter().any(ty_has_param),
        Ty::Caller(a, r) | Ty::LatencyCaller(a, r) | Ty::HashMap(a, r) | Ty::Result(a, r) => {
            ty_has_param(a) || ty_has_param(r)
        }
        Ty::StructInst(_, ts, cs) => ts.iter().any(ty_has_param) || cs.iter().any(len_has_param),
        Ty::EnumInst(_, ts) => ts.iter().any(ty_has_param),
        _ => false,
    }
}

fn all_generic_params_have_defaults(g: &syn::Generics) -> bool {
    g.params.iter().all(|p| match p {
        syn::GenericParam::Const(c) => c.default.is_some(),
        syn::GenericParam::Type(t) => t.default.is_some(),
        syn::GenericParam::Lifetime(_) => true,
    })
}

#[derive(Clone, Debug)]
pub struct LayoutField {
    pub name: String,
    pub expr: String,
}

#[derive(Clone, Debug)]
pub struct LayoutPlan {
    pub fields: Vec<LayoutField>,
    pub index: FastMap<String, usize>,
    pub types: BTreeMap<String, Ty>,
}

impl LayoutPlan {
    pub fn get(&self, key: &str) -> Option<usize> {
        self.index.get(key).copied()
    }

    pub fn offset_of(&self, key: &str) -> i32 {
        (self.index[key] * 8) as i32
    }

    pub fn build(model: &Model) -> Self {
        let mut epaths: FastMap<String, String> = FastMap::default();
        for ed in model.enums.values() {
            epaths.insert(ed.name.clone(), ed.rust_path.clone());
        }
        set_enum_paths(epaths);
        let mut types: BTreeMap<String, Ty> = BTreeMap::new();
        let mut order: BTreeSet<String> = BTreeSet::new();

        fn add_ty(model: &Model, ty: &Ty, types: &mut BTreeMap<String, Ty>, order: &mut BTreeSet<String>) {
            // Unspecialized generic struct (no defaults) has no
            // concrete layout; skip it and containers of it.
            fn has_unspecialized_generic(model: &Model, ty: &Ty) -> bool {
                match ty {
                    Ty::Struct(n) => model.structs.get(n).map(|sd| sd.is_generic && !all_generic_params_have_defaults(&sd.generics)).unwrap_or(false),
                    Ty::Array(e, _) | Ty::Vec(e) | Ty::VecDeque(e) | Ty::Box(e) | Ty::PendingBatch(e, _) | Ty::Option(e) | Ty::Pending(e) | Ty::Next(e) | Ty::Poison(e) | Ty::Probe(e) | Ty::Ref(e) | Ty::RefMut(e) | Ty::Slice(e) => has_unspecialized_generic(model, e),
                    Ty::HashMap(k, v) | Ty::Result(k, v) | Ty::Caller(k, v) | Ty::LatencyCaller(k, v) => has_unspecialized_generic(model, k) || has_unspecialized_generic(model, v),
                    Ty::Tuple(es) => es.iter().any(|e| has_unspecialized_generic(model, e)),
                    _ => false,
                }
            }
            if has_unspecialized_generic(model, ty) {
                return;
            }
            if ty_has_param(ty) {
                return;
            }
            if let Ty::Ref(inner) | Ty::RefMut(inner) | Ty::Slice(inner) = ty {
                add_ty(model, inner, types, order);
                return;
            }
            let key = ty.key();
            if matches!(ty, Ty::Unknown | Ty::Str | Ty::CompHandle(_) | Ty::Param(_)) {
                return;
            }
            if order.insert(key.clone()) {
                types.insert(key.clone(), ty.clone());
            }
            match ty {
                Ty::Array(e, _) | Ty::Vec(e) | Ty::VecDeque(e) | Ty::Box(e) | Ty::PendingBatch(e, _) => add_ty(model, e, types, order),
                Ty::HashMap(k, v) => {
                    add_ty(model, k, types, order);
                    add_ty(model, v, types, order);
                }
                Ty::Result(o, e) => {
                    add_ty(model, o, types, order);
                    add_ty(model, e, types, order);
                }
                Ty::StructInst(_, ts, _) | Ty::EnumInst(_, ts) => {
                    for t in ts {
                        add_ty(model, t, types, order);
                    }
                }
                Ty::Tuple(es) => {
                    for e in es {
                        add_ty(model, e, types, order);
                    }
                }
                Ty::Option(e) | Ty::Pending(e) | Ty::Next(e) | Ty::Poison(e) | Ty::Probe(e) => {
                    add_ty(model, e, types, order)
                }
                Ty::Caller(a, r) | Ty::LatencyCaller(a, r) => {
                    add_ty(model, a, types, order);
                    add_ty(model, r, types, order);
                }
                _ => {}
            }
        }

        for sd in model.structs.values() {
            if sd.is_generic && !all_generic_params_have_defaults(&sd.generics) {
                continue;
            }
            let ty = Ty::Struct(sd.name.clone());
            add_ty(model, &ty, &mut types, &mut order);
            for f in &sd.fields {
                add_ty(model, &f.ty, &mut types, &mut order);
            }
        }
        for ed in model.enums.values() {
            if ed.is_generic {
                continue;
            }
            let ty = Ty::Enum(ed.name.clone());
            add_ty(model, &ty, &mut types, &mut order);
        }
        for c in model.components.values() {
            if c.is_generic {
                continue;
            }
            for a in &c.actions {
                for (_, t) in &a.args {
                    add_ty(model, t, &mut types, &mut order);
                }
                add_ty(model, &a.ret, &mut types, &mut order);
            }
        }
        for h in model.helper_fns.values() {
            if h.is_generic {
                continue;
            }
            for (_, t) in &h.args {
                add_ty(model, t, &mut types, &mut order);
            }
            add_ty(model, &h.ret, &mut types, &mut order);
        }
        for pm in model.plain_methods.values() {
            for (_, t) in &pm.args {
                add_ty(model, t, &mut types, &mut order);
            }
            add_ty(model, &pm.ret, &mut types, &mut order);
        }
        // Option<T> is used for Caller::try_call results and local
        // variables; include it for every type in the model plus ().
        let snapshot: Vec<Ty> = types.values().cloned().collect();
        for ty in snapshot {
            add_ty(model, &Ty::Option(Box::new(ty.clone())), &mut types, &mut order);
            add_ty(model, &Ty::Option(Box::new(Ty::Ref(Box::new(ty)))), &mut types, &mut order);
        }
        add_ty(model, &Ty::Option(Box::new(Ty::Unit)), &mut types, &mut order);

        let mut fields: Vec<LayoutField> = Vec::new();
        let mut index: FastMap<String, usize> = FastMap::default();
        let push = |key: String, expr: String, fields: &mut Vec<LayoutField>, index: &mut FastMap<String, usize>| {
            if index.contains_key(&key) {
                return;
            }
            let idx = fields.len();
            let name = sanitize(&key);
            fields.push(LayoutField { name, expr });
            index.insert(key, idx);
        };

        for (key, ty) in &types {
            let prefix = format!("ty.{key}");
            let rty = rust_type(ty, &model.structs);
            match ty {
                Ty::Unit => {
                    push(format!("{prefix}.size"), "0usize".to_string(), &mut fields, &mut index);
                    push(format!("{prefix}.align"), "1usize".to_string(), &mut fields, &mut index);
                }
                Ty::Bool => {
                    push(format!("{prefix}.size"), "1usize".to_string(), &mut fields, &mut index);
                    push(format!("{prefix}.align"), "1usize".to_string(), &mut fields, &mut index);
                }
                Ty::Int(i) => {
                    let sz = (i.bits / 8) as usize;
                    push(format!("{prefix}.size"), format!("{sz}usize"), &mut fields, &mut index);
                    push(format!("{prefix}.align"), format!("{sz}usize"), &mut fields, &mut index);
                }
                Ty::Float(b) => {
                    let sz = (*b / 8) as usize;
                    push(format!("{prefix}.size"), format!("{sz}usize"), &mut fields, &mut index);
                    push(format!("{prefix}.align"), format!("{sz}usize"), &mut fields, &mut index);
                }
                Ty::StructInst(_, _, _) => {
                    let mangled = key.strip_prefix("s_").unwrap_or(key);
                    if let Some(sd) = model.structs.get(mangled) {
                        let rname = sd.rust_path.clone();
                        push(
                            format!("{prefix}.size"),
                            format!("std::mem::size_of::<{rname}>()"),
                            &mut fields,
                            &mut index,
                        );
                        push(
                            format!("{prefix}.align"),
                            format!("std::mem::align_of::<{rname}>()"),
                            &mut fields,
                            &mut index,
                        );
                        for f in &sd.fields {
                            push(
                                format!("{prefix}.f.{}.off", f.name),
                                format!("std::mem::offset_of!({rname}, {})", f.name),
                                &mut fields,
                                &mut index,
                            );
                        }
                    }
                }
                Ty::Struct(name) => {
                    let rname = model
                        .structs
                        .get(name)
                        .map(|sd| sd.rust_path.clone())
                        .unwrap_or_else(|| name.clone());
                    push(
                        format!("{prefix}.size"),
                        format!("std::mem::size_of::<{rname}>()"),
                        &mut fields,
                        &mut index,
                    );
                    push(
                        format!("{prefix}.align"),
                        format!("std::mem::align_of::<{rname}>()"),
                        &mut fields,
                        &mut index,
                    );
                    if let Some(sd) = model.structs.get(name) {
                        for f in &sd.fields {
                            push(
                                format!("{prefix}.f.{}.off", f.name),
                                format!("std::mem::offset_of!({rname}, {})", f.name),
                                &mut fields,
                                &mut index,
                            );
                        }
                    }
                }
                Ty::Enum(name) | Ty::EnumInst(name, _) => {
                    push(
                        format!("{prefix}.size"),
                        format!("std::mem::size_of::<{rty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    push(
                        format!("{prefix}.align"),
                        format!("std::mem::align_of::<{rty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    if let Some(ed) = model.enums.get(name) {
                        for (i, v) in ed.variants.iter().enumerate() {
                            push(
                                format!("{prefix}.v.{v}.tag"),
                                format!("{i}usize"),
                                &mut fields,
                                &mut index,
                            );
                        }
                    }
                }
                Ty::Array(elem, n) => {
                    push(
                        format!("{prefix}.size"),
                        format!("std::mem::size_of::<{rty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    push(
                        format!("{prefix}.align"),
                        format!("std::mem::align_of::<{rty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    let len_expr = match n {
                        crate::types::ArrayLen::Const(v) => format!("{v}usize"),
                        crate::types::ArrayLen::Param(p) => p.clone(),
                    };
                    push(
                        format!("{prefix}.len"),
                        len_expr,
                        &mut fields,
                        &mut index,
                    );
                    let erty = rust_type(elem, &model.structs);
                    push(
                        format!("{prefix}.elem_size"),
                        format!("std::mem::size_of::<{erty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    push(
                        format!("{prefix}.elem_align"),
                        format!("std::mem::align_of::<{erty}>()"),
                        &mut fields,
                        &mut index,
                    );
                }
                Ty::Vec(elem) => {
                    push(
                        format!("{prefix}.size"),
                        format!("std::mem::size_of::<{rty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    push(
                        format!("{prefix}.align"),
                        format!("std::mem::align_of::<{rty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    let erty = rust_type(elem, &model.structs);
                    push(
                        format!("{prefix}.elem_size"),
                        format!("std::mem::size_of::<{erty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    push(
                        format!("{prefix}.elem_align"),
                        format!("std::mem::align_of::<{erty}>()"),
                        &mut fields,
                        &mut index,
                    );
                }
                Ty::PendingBatch(elem, n) => {
                    push(
                        format!("{prefix}.size"),
                        format!("std::mem::size_of::<{rty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    push(
                        format!("{prefix}.align"),
                        format!("std::mem::align_of::<{rty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    let len_expr = match n {
                        crate::types::ArrayLen::Const(v) => format!("{v}usize"),
                        crate::types::ArrayLen::Param(p) => p.clone(),
                    };
                    push(format!("{prefix}.len"), len_expr, &mut fields, &mut index);
                    let erty = rust_type(elem, &model.structs);
                    push(
                        format!("{prefix}.elem_size"),
                        format!("std::mem::size_of::<{erty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    push(
                        format!("{prefix}.elem_align"),
                        format!("std::mem::align_of::<{erty}>()"),
                        &mut fields,
                        &mut index,
                    );
                }
                Ty::Bits(n) => {
                    push(
                        format!("{prefix}.size"),
                        format!("std::mem::size_of::<{rty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    push(
                        format!("{prefix}.align"),
                        format!("std::mem::align_of::<{rty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    let len_expr = match n {
                        crate::types::ArrayLen::Const(v) => format!("{v}usize"),
                        crate::types::ArrayLen::Param(p) => p.clone(),
                    };
                    push(format!("{prefix}.width"), len_expr, &mut fields, &mut index);
                }
                Ty::Tuple(es) => {
                    push(
                        format!("{prefix}.size"),
                        format!("std::mem::size_of::<{rty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    push(
                        format!("{prefix}.align"),
                        format!("std::mem::align_of::<{rty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    for (i, e) in es.iter().enumerate() {
                        let ety = rust_type(e, &model.structs);
                        // rustc may reorder tuple fields; record the
                        // real offset instead of assuming declaration
                        // order.
                        push(
                            format!("{prefix}.f{i}.off"),
                            format!("std::mem::offset_of!({rty}, {i})"),
                            &mut fields,
                            &mut index,
                        );
                        push(
                            format!("{prefix}.f{i}.size"),
                            format!("std::mem::size_of::<{ety}>()"),
                            &mut fields,
                            &mut index,
                        );
                        push(
                            format!("{prefix}.f{i}.align"),
                            format!("std::mem::align_of::<{ety}>()"),
                            &mut fields,
                            &mut index,
                        );
                    }
                }
                Ty::Option(elem) => {
                    let ety = rust_type(elem, &model.structs);
                    let opt_ty = format!("Option<{ety}>");
                    push(
                        format!("{prefix}.size"),
                        format!("std::mem::size_of::<{opt_ty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    push(
                        format!("{prefix}.align"),
                        format!("std::mem::align_of::<{opt_ty}>()"),
                        &mut fields,
                        &mut index,
                    );
                }
                Ty::Pending(elem) | Ty::Next(elem) | Ty::Poison(elem) | Ty::Probe(elem) => {
                    push(
                        format!("{prefix}.size"),
                        format!("std::mem::size_of::<{rty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    push(
                        format!("{prefix}.align"),
                        format!("std::mem::align_of::<{rty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    let ety = rust_type(elem, &model.structs);
                    push(
                        format!("{prefix}.payload_size"),
                        format!("std::mem::size_of::<{ety}>()"),
                        &mut fields,
                        &mut index,
                    );
                    push(
                        format!("{prefix}.payload_align"),
                        format!("std::mem::align_of::<{ety}>()"),
                        &mut fields,
                        &mut index,
                    );
                }
                Ty::Caller(a, r) | Ty::LatencyCaller(a, r) => {
                    push(
                        format!("{prefix}.size"),
                        format!("std::mem::size_of::<{rty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    push(
                        format!("{prefix}.align"),
                        format!("std::mem::align_of::<{rty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    let aty = rust_type(a, &model.structs);
                    let rty2 = rust_type(r, &model.structs);
                    push(
                        format!("{prefix}.arg_size"),
                        format!("std::mem::size_of::<{aty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    push(
                        format!("{prefix}.arg_align"),
                        format!("std::mem::align_of::<{aty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    push(
                        format!("{prefix}.ret_size"),
                        format!("std::mem::size_of::<{rty2}>()"),
                        &mut fields,
                        &mut index,
                    );
                    push(
                        format!("{prefix}.ret_align"),
                        format!("std::mem::align_of::<{rty2}>()"),
                        &mut fields,
                        &mut index,
                    );
                }
                Ty::CompHandle(_) => {}
                Ty::Param(name) => {
                    push(
                        format!("{prefix}.size"),
                        format!("std::mem::size_of::<{name}>()"),
                        &mut fields,
                        &mut index,
                    );
                    push(
                        format!("{prefix}.align"),
                        format!("std::mem::align_of::<{name}>()"),
                        &mut fields,
                        &mut index,
                    );
                }
                Ty::Opaque(_) | Ty::String | Ty::Box(_) | Ty::HashMap(_, _) | Ty::VecDeque(_) | Ty::Result(_, _) => {
                    push(
                        format!("{prefix}.size"),
                        format!("std::mem::size_of::<{rty}>()"),
                        &mut fields,
                        &mut index,
                    );
                    push(
                        format!("{prefix}.align"),
                        format!("std::mem::align_of::<{rty}>()"),
                        &mut fields,
                        &mut index,
                    );
                }
                Ty::Slice(_) | Ty::Str | Ty::Ref(_) | Ty::RefMut(_) | Ty::Unknown => {}
            }
        }

        LayoutPlan { fields, index, types }
    }
}

pub fn sanitize(key: &str) -> String {
    key.chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect()
}

pub fn rust_type(ty: &Ty, structs: &BTreeMap<String, StructDef>) -> String {
    match ty {
        Ty::Unit => "()".to_string(),
        Ty::Bool => "bool".to_string(),
        Ty::Int(i) => i.name(),
        Ty::Float(b) => format!("f{b}"),
        Ty::Struct(n) => structs
            .get(n)
            .map(|sd| sd.rust_path.clone())
            .unwrap_or_else(|| n.clone()),
        Ty::StructInst(n, ts, cs) => {
            let base = structs
                .get(n)
                .map(|sd| sd.rust_path.clone())
                .unwrap_or_else(|| n.clone());
            let mut parts: Vec<String> = ts.iter().map(|t| rust_type(t, structs)).collect();
            for c in cs {
                parts.push(match c {
                    crate::types::ArrayLen::Const(v) => v.to_string(),
                    crate::types::ArrayLen::Param(p) => p.clone(),
                });
            }
            format!("{base}<{}>", parts.join(", "))
        }
        Ty::Enum(n) => enum_rust_path(n),
        Ty::EnumInst(n, ts) => {
            let parts: Vec<String> = ts.iter().map(|t| rust_type(t, structs)).collect();
            format!("{}<{}>", enum_rust_path(n), parts.join(", "))
        }
        Ty::Param(n) => n.clone(),
        Ty::Array(e, len) => {
            let l = match len {
                crate::types::ArrayLen::Const(n) => n.to_string(),
                crate::types::ArrayLen::Param(p) => p.clone(),
            };
            format!("[{}; {}]", rust_type(e, structs), l)
        }
        Ty::Slice(e) => format!("[{}]", rust_type(e, structs)),
        Ty::Vec(e) => format!("::std::vec::Vec<{}>", rust_type(e, structs)),
        Ty::PendingBatch(e, n) => {
            let l = match n {
                crate::types::ArrayLen::Const(v) => v.to_string(),
                crate::types::ArrayLen::Param(p) => p.clone(),
            };
            format!("PendingBatch<{}, {}>", rust_type(e, structs), l)
        }
        Ty::Bits(n) => {
            let l = match n {
                crate::types::ArrayLen::Const(v) => v.to_string(),
                crate::types::ArrayLen::Param(p) => p.clone(),
            };
            format!("Bits<{l}>")
        }
        Ty::Tuple(es) => {
            let parts: Vec<String> = es.iter().map(|e| rust_type(e, structs)).collect();
            format!("({})", parts.join(", "))
        }
        Ty::Option(e) => format!("Option<{}>", rust_type(e, structs)),
        Ty::Pending(e) => format!("Pending<{}>", rust_type(e, structs)),
        Ty::Next(e) => format!("Next<{}>", rust_type(e, structs)),
        Ty::Poison(e) => format!("Poison<{}>", rust_type(e, structs)),
        Ty::Probe(e) => format!("Probe<{}>", rust_type(e, structs)),
        Ty::Caller(a, r) => format!("Caller<{}, {}>", rust_type(a, structs), rust_type(r, structs)),
        Ty::LatencyCaller(a, r) => format!("LatencyCaller<{}, {}>", rust_type(a, structs), rust_type(r, structs)),
        Ty::CompHandle(n) => {
            let rn = structs.get(n).map(|sd| sd.rust_path.clone()).unwrap_or_else(|| n.clone());
            format!("CompHandle<{rn}>")
        }
        Ty::Str => "&'static str".to_string(),
        Ty::String => "::std::string::String".to_string(),
        Ty::Box(e) => format!("::std::boxed::Box<{}>", rust_type(e, structs)),
        Ty::HashMap(k, v) => format!("::std::collections::HashMap<{}, {}>", rust_type(k, structs), rust_type(v, structs)),
        Ty::VecDeque(e) => format!("::std::collections::VecDeque<{}>", rust_type(e, structs)),
        Ty::Result(o, e) => format!("::std::result::Result<{}, {}>", rust_type(o, structs), rust_type(e, structs)),
        Ty::Opaque(n) => n.clone(),
        Ty::Ref(e) => format!("&{}", rust_type(e, structs)),
        Ty::RefMut(e) => format!("&mut {}", rust_type(e, structs)),
        Ty::Unknown => "()".to_string(),
    }
}
