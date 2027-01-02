#![allow(dead_code)]
use crate::model::{Model, StructDef};
use crate::types::{eval_const_int, resolve_type_with_generics, ArrayLen, Ty};
use crate::hash::{FastMap, FastSet};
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
        | Ty::Poison(e) | Ty::Probe(e) | Ty::ProbeState(e) | Ty::ProbeVal(e) | Ty::Ref(e) | Ty::RefMut(e) => ty_has_param(e),
        Ty::Tuple(es) => es.iter().any(ty_has_param),
        Ty::Caller(a, r) | Ty::LatencyCaller(a, r) | Ty::HashMap(a, r) | Ty::Result(a, r) => {
            ty_has_param(a) || ty_has_param(r)
        }
        Ty::StructInst(_, ts, cs) => ts.iter().any(ty_has_param) || cs.iter().any(len_has_param),
        Ty::EnumInst(_, ts, cs) => ts.iter().any(ty_has_param) || cs.iter().any(len_has_param),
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
    /// Frontend-computed canonical value for this descriptor
    /// field (docs/FRONTEND_RUNTIME_EMIT.md, batch 3), when
    /// the type it describes has a canonical layout.
    pub canonical_value: Option<u64>,
    /// True when the descriptor value is canonical and
    /// frontend-known (batch 4c flip): typed stub layout is
    /// canonical by construction, so the typed
    /// `size_of!`/`offset_of!` expr value equals
    /// `canonical_value` — hard-checked by the layout
    /// differential — and hosts can build the descriptor
    /// from the sidecar known value with no rustc. The expr
    /// itself stays typed until stub deletion.
    pub migrated: bool,
}

/// One variant of a canonical tagged union (enum / Option /
/// Result): u32 tag at offset 0, payload fields laid out as
/// a declaration-order tuple from `payload_off`.
#[derive(Clone, Debug)]
pub struct VariantLayout {
    pub name: String,
    pub tag: u64,
    pub payload_off: u64,
    pub field_offsets: Vec<u64>,
}

/// Canonical (frontend-owned) layout of one type, per the
/// ABI in docs/FRONTEND_RUNTIME_EMIT.md: declaration order,
/// no niche packing, no field reordering, target-independent
/// 64-bit words. `migrated` is the per-type transition flag:
/// true when typed stub layout equals canonical layout by
/// construction (batch 4: repr(C) structs/enums/slots/
/// handles, ClOpt/ClRes/ClTuple containers, transition
/// blobs at typed sizes), so descriptor values are
/// canonical and frontend-known. A type containing an
/// unmigrated/uncovered component does not migrate.
#[derive(Clone, Debug)]
pub struct CanonicalLayout {
    pub size: u64,
    pub align: u64,
    pub migrated: bool,
    /// Named sub-offsets: struct/tuple fields, Pending /
    /// Next / Poison / Probe payload+flags, PendingBatch
    /// entries/len/written, Caller id/epoch, Vec/String
    /// ptr/len/cap, Box ptr.
    pub field_offsets: Vec<(String, u64)>,
    /// Tagged-union variants (enum / Option / Result).
    pub variants: Vec<VariantLayout>,
}

impl CanonicalLayout {
    fn plain(size: u64, align: u64, migrated: bool) -> Self {
        CanonicalLayout { size, align, migrated, field_offsets: Vec::new(), variants: Vec::new() }
    }
}

#[derive(Clone, Debug)]
pub struct LayoutPlan {
    pub fields: Vec<LayoutField>,
    pub index: FastMap<String, usize>,
    pub types: BTreeMap<String, Ty>,
    /// Canonical layout per type key, for every covered type
    /// in `types`.
    pub canonical: BTreeMap<String, CanonicalLayout>,
    /// Type key -> reason canonical layout could not be
    /// computed (opaque / unresolved generic parameter /
    /// unknown definition / recursive sized type).
    pub uncovered: BTreeMap<String, String>,
}

/// Canonical layout of one type on demand (batch 9b:
/// trampoline tuple-arg offsets for types the plan may
/// not cover as a whole).
pub fn canonical_layout_of(model: &Model, ty: &Ty) -> Result<CanonicalLayout, String> {
    Canon::new(model).layout(ty)
}

fn align_up_u64(n: u64, align: u64) -> Option<u64> {
    if align <= 1 {
        Some(n)
    } else {
        n.checked_add(align - 1).map(|v| v & !(align - 1))
    }
}

/// Declaration-order layout of `(size, align)` fields:
/// (size, align, offsets). Pure helper, unit-tested.
fn decl_layout(fields: &[(u64, u64)]) -> Option<(u64, u64, Vec<u64>)> {
    let mut off = 0u64;
    let mut max_align = 1u64;
    let mut offsets = Vec::with_capacity(fields.len());
    for (size, align) in fields {
        off = align_up_u64(off, *align)?;
        offsets.push(off);
        off = off.checked_add(*size)?;
        max_align = max_align.max(*align);
    }
    Some((align_up_u64(off, max_align)?, max_align, offsets))
}

/// Tagged-union layout from per-variant field `(size,
/// align)` lists: (size, align, payload_off, per-variant
/// field offsets). Tag is u32 at 0; every variant's payload
/// starts at the same `payload_off = align_up(4,
/// payload_align)`. Pure helper, unit-tested.
fn tagged_layout(variants: &[Vec<(u64, u64)>]) -> Option<(u64, u64, u64, Vec<Vec<u64>>)> {
    let payload_align = variants
        .iter()
        .flat_map(|v| v.iter().map(|(_, a)| *a))
        .max()
        .unwrap_or(1);
    let align = payload_align.max(4);
    let payload_off = align_up_u64(4, payload_align)?;
    let mut end = 4u64;
    let mut all_offsets = Vec::with_capacity(variants.len());
    for fields in variants {
        let (_, _, offsets) = decl_layout(fields)?;
        let variant_end = fields
            .iter()
            .zip(offsets.iter())
            .map(|((size, _), off)| payload_off + off + size)
            .max()
            .unwrap_or(payload_off);
        end = end.max(variant_end);
        all_offsets.push(offsets.iter().map(|o| payload_off + o).collect());
    }
    Some((align_up_u64(end, align)?, align, payload_off, all_offsets))
}

/// Substitute generic parameters in a type. Unlike
/// `model::subst_ty`, an unbound const parameter stays a
/// parameter (so callers can report it uncovered instead
/// of silently laying out a zero length), and every `Ty`
/// variant recurses.
fn subst_canonical(
    ty: &Ty,
    type_map: &FastMap<String, Ty>,
    const_map: &FastMap<String, i128>,
) -> Ty {
    fn len(l: &ArrayLen, const_map: &FastMap<String, i128>) -> ArrayLen {
        match l {
            ArrayLen::Const(n) => ArrayLen::Const(*n),
            ArrayLen::Param(p) => match const_map.get(p) {
                Some(v) if *v >= 0 => ArrayLen::Const(*v as usize),
                _ => l.clone(),
            },
        }
    }
    let s = |t: &Ty| subst_canonical(t, type_map, const_map);
    match ty {
        Ty::Param(n) => type_map.get(n).cloned().unwrap_or_else(|| ty.clone()),
        Ty::Array(e, l) => Ty::Array(Box::new(s(e)), len(l, const_map)),
        Ty::Slice(e) => Ty::Slice(Box::new(s(e))),
        Ty::Vec(e) => Ty::Vec(Box::new(s(e))),
        Ty::VecDeque(e) => Ty::VecDeque(Box::new(s(e))),
        Ty::Box(e) => Ty::Box(Box::new(s(e))),
        Ty::PendingBatch(e, l) => Ty::PendingBatch(Box::new(s(e)), len(l, const_map)),
        Ty::Bits(l) => Ty::Bits(len(l, const_map)),
        Ty::Tuple(es) => Ty::Tuple(es.iter().map(s).collect()),
        Ty::Option(e) => Ty::Option(Box::new(s(e))),
        Ty::Pending(e) => Ty::Pending(Box::new(s(e))),
        Ty::Next(e) => Ty::Next(Box::new(s(e))),
        Ty::Poison(e) => Ty::Poison(Box::new(s(e))),
        Ty::Probe(e) => Ty::Probe(Box::new(s(e))),
        Ty::ProbeState(e) => Ty::ProbeState(Box::new(s(e))),
        Ty::ProbeVal(e) => Ty::ProbeVal(Box::new(s(e))),
        Ty::Caller(a, r) => Ty::Caller(Box::new(s(a)), Box::new(s(r))),
        Ty::LatencyCaller(a, r) => Ty::LatencyCaller(Box::new(s(a)), Box::new(s(r))),
        Ty::HashMap(k, v) => Ty::HashMap(Box::new(s(k)), Box::new(s(v))),
        Ty::Result(o, e) => Ty::Result(Box::new(s(o)), Box::new(s(e))),
        Ty::Ref(e) => Ty::Ref(Box::new(s(e))),
        Ty::RefMut(e) => Ty::RefMut(Box::new(s(e))),
        Ty::StructInst(n, ts, cs) => Ty::StructInst(
            n.clone(),
            ts.iter().map(s).collect(),
            cs.iter().map(|c| len(c, const_map)).collect(),
        ),
        Ty::EnumInst(n, ts, cs) => Ty::EnumInst(
            n.clone(),
            ts.iter().map(s).collect(),
            cs.iter().map(|c| len(c, const_map)).collect(),
        ),
        _ => ty.clone(),
    }
}

/// Canonical layout computer over a model's type
/// definitions. Memoized by type key; recursion through
/// sized positions is reported uncovered (a valid Rust
/// type cannot recurse that way — handles/containers that
/// break the cycle have fixed canonical size and do not
/// recurse into their element).
struct Canon<'m> {
    model: &'m Model,
    consts: FastMap<String, i128>,
    struct_names: FastSet<String>,
    enum_names: FastSet<String>,
    memo: FastMap<String, Result<CanonicalLayout, String>>,
    visiting: Vec<String>,
}

impl<'m> Canon<'m> {
    fn new(model: &'m Model) -> Self {
        let mut consts: FastMap<String, i128> = FastMap::default();
        for (name, cd) in &model.consts {
            if cd.value_known {
                consts.insert(name.clone(), cd.value);
            }
        }
        Canon {
            model,
            consts,
            struct_names: model.structs.keys().cloned().collect(),
            enum_names: model.enums.keys().cloned().collect(),
            memo: FastMap::default(),
            visiting: Vec::new(),
        }
    }

    fn layout(&mut self, ty: &Ty) -> Result<CanonicalLayout, String> {
        let key = ty.key();
        if let Some(r) = self.memo.get(&key) {
            return r.clone();
        }
        if self.visiting.contains(&key) {
            return Err(format!("recursive sized type `{key}`"));
        }
        self.visiting.push(key.clone());
        let r = self.layout_inner(ty);
        self.visiting.pop();
        self.memo.insert(key, r.clone());
        r
    }

    /// Generic-parameter defaults of a struct definition,
    /// for the bare generic-with-defaults types the plan
    /// includes (`size_of::<BACV2>()` uses the defaults).
    fn struct_defaults(&self, sd: &StructDef) -> (FastMap<String, Ty>, FastMap<String, i128>) {
        let mut type_map: FastMap<String, Ty> = FastMap::default();
        let mut const_map: FastMap<String, i128> = FastMap::default();
        if !sd.is_generic {
            return (type_map, const_map);
        }
        let empty: FastSet<String> = FastSet::default();
        // Module-scoped const resolution for defaults: a
        // bare name may be ambiguous model-wide (Nova has
        // two RESPONSE_BUFFER_DEPTH consts) while the
        // defining module's imports pin it. Components
        // carry their module path; payload structs do not,
        // and their ambiguous defaults stay uncovered.
        let mut consts = self.consts.clone();
        if let Some(comp) = self.model.components.get(&sd.name) {
            if let Some(map) = self.model.module_maps.get(&comp.module_path) {
                for (bare, qualified) in map.iter() {
                    if let Some(v) = self.consts.get(qualified) {
                        consts.insert(bare.clone(), *v);
                    }
                }
            }
        }
        for p in &sd.generics.params {
            match p {
                syn::GenericParam::Type(t) => {
                    if let Some(d) = &t.default {
                        if let Ok(ty) = resolve_type_with_generics(
                            d,
                            &consts,
                            &self.struct_names,
                            &self.enum_names,
                            None,
                            &empty,
                            &empty,
                            &self.model.generic_structs,
                        ) {
                            type_map.insert(t.ident.to_string(), ty);
                        }
                    }
                }
                syn::GenericParam::Const(c) => {
                    if let Some(d) = &c.default {
                        if let Ok(v) = eval_const_int(d, &consts) {
                            const_map.insert(c.ident.to_string(), v);
                        }
                    }
                }
                syn::GenericParam::Lifetime(_) => {}
            }
        }
        (type_map, const_map)
    }

    fn struct_layout(
        &mut self,
        name: &str,
        field_tys: Vec<(String, Ty)>,
    ) -> Result<CanonicalLayout, String> {
        let mut sizes = Vec::with_capacity(field_tys.len());
        // Batch 4c: typed layout is canonical (repr(C)
        // struct, canonical field types), so a struct
        // migrates when every field does.
        let mut migrated = true;
        for (_, fty) in &field_tys {
            if ty_has_param(fty) {
                return Err(format!(
                    "unresolved generic parameter in struct `{name}` field type `{}`",
                    fty.key()
                ));
            }
            let fl = self.layout(fty)?;
            if !fl.migrated {
                migrated = false;
            }
            sizes.push((fl.size, fl.align));
        }
        let (size, align, offsets) =
            decl_layout(&sizes).ok_or_else(|| format!("size overflow in struct `{name}`"))?;
        Ok(CanonicalLayout {
            size,
            align,
            migrated,
            field_offsets: field_tys
                .into_iter()
                .map(|(n, _)| n)
                .zip(offsets)
                .collect(),
            variants: Vec::new(),
        })
    }

    /// `tags` are the canonical tag values (discriminants
    /// for enums, 0/1 for Option/Result); `None` or a value
    /// outside i32 makes the type uncovered — the canonical
    /// tag is a u32 holding the discriminant bits.
    fn tagged(
        &mut self,
        variants: Vec<(String, Vec<Ty>)>,
        tags: Vec<Option<i128>>,
    ) -> Result<CanonicalLayout, String> {
        let mut tag_vals: Vec<u64> = Vec::with_capacity(tags.len());
        for ((name, _), disc) in variants.iter().zip(tags.iter()) {
            match disc {
                Some(d) if *d >= i32::MIN as i128 && *d <= i32::MAX as i128 => {
                    tag_vals.push(*d as i32 as u32 as u64);
                }
                Some(d) => {
                    return Err(format!(
                        "variant `{name}` discriminant {d} does not fit the canonical u32 tag"
                    ));
                }
                None => {
                    return Err(format!(
                        "variant `{name}` discriminant does not evaluate"
                    ));
                }
            }
        }
        let mut shapes: Vec<Vec<(u64, u64)>> = Vec::with_capacity(variants.len());
        // Batch 4c: repr(C) enum / ClOpt / ClRes typed layout
        // is the canonical tagged union, so it migrates when
        // every variant field does.
        let mut migrated = true;
        for (_, fields) in &variants {
            let mut shape = Vec::with_capacity(fields.len());
            for fty in fields {
                if ty_has_param(fty) {
                    return Err(format!(
                        "unresolved generic parameter in variant field type `{}`",
                        fty.key()
                    ));
                }
                let fl = self.layout(fty)?;
                if !fl.migrated {
                    migrated = false;
                }
                shape.push((fl.size, fl.align));
            }
            shapes.push(shape);
        }
        let (size, align, payload_off, offsets) =
            tagged_layout(&shapes).ok_or_else(|| "size overflow in tagged union".to_string())?;
        Ok(CanonicalLayout {
            size,
            align,
            migrated,
            field_offsets: Vec::new(),
            variants: variants
                .into_iter()
                .zip(tag_vals)
                .zip(offsets)
                .map(|(((name, _), tag), field_offsets)| VariantLayout {
                    name,
                    tag,
                    payload_off,
                    field_offsets,
                })
                .collect(),
        })
    }

    fn layout_inner(&mut self, ty: &Ty) -> Result<CanonicalLayout, String> {
        match ty {
            Ty::Unit => Ok(CanonicalLayout::plain(0, 1, true)),
            Ty::Bool => Ok(CanonicalLayout::plain(1, 1, true)),
            Ty::Int(i) => {
                let s = (i.bits / 8) as u64;
                Ok(CanonicalLayout::plain(s, s, true))
            }
            Ty::Float(b) => {
                let s = (*b / 8) as u64;
                Ok(CanonicalLayout::plain(s, s, true))
            }
            // [u64; 8] little-endian words, whatever the width.
            Ty::Bits(n) => match n {
                ArrayLen::Const(_) => Ok(CanonicalLayout::plain(64, 8, true)),
                ArrayLen::Param(p) => Err(format!("Bits width parameter `{p}`")),
            },
            Ty::Array(e, n) => {
                let n = match n {
                    ArrayLen::Const(v) => *v as u64,
                    ArrayLen::Param(p) => {
                        return Err(format!("array length parameter `{p}`"));
                    }
                };
                let el = self.layout(e)?;
                let size = el
                    .size
                    .checked_mul(n)
                    .ok_or_else(|| "size overflow in array".to_string())?;
                Ok(CanonicalLayout::plain(size, el.align, el.migrated))
            }
            Ty::Tuple(es) => {
                let mut sizes = Vec::with_capacity(es.len());
                // ClTupleN repr(C) declaration order (batch 4c).
                let mut migrated = true;
                for e in es {
                    let el = self.layout(e)?;
                    if !el.migrated {
                        migrated = false;
                    }
                    sizes.push((el.size, el.align));
                }
                let (size, align, offsets) =
                    decl_layout(&sizes).ok_or_else(|| "size overflow in tuple".to_string())?;
                Ok(CanonicalLayout {
                    size,
                    align,
                    migrated,
                    field_offsets: offsets
                        .into_iter()
                        .enumerate()
                        .map(|(i, o)| (format!("f{i}"), o))
                        .collect(),
                    variants: Vec::new(),
                })
            }
            Ty::Struct(name) => {
                let sd = self
                    .model
                    .structs
                    .get(name)
                    .ok_or_else(|| format!("unknown struct `{name}`"))?
                    .clone();
                let (type_map, const_map) = self.struct_defaults(&sd);
                let fields = sd
                    .fields
                    .iter()
                    .map(|f| {
                        (
                            f.name.clone(),
                            subst_canonical(&f.ty, &type_map, &const_map),
                        )
                    })
                    .collect();
                self.struct_layout(name, fields)
            }
            Ty::StructInst(name, ts, cs) => {
                // Prefer the specialized mangled definition
                // (fields already substituted), as the
                // descriptor exprs do; fall back to
                // substituting the generic definition.
                let mangled = ty.key().strip_prefix("s_").unwrap_or("").to_string();
                if let Some(sd) = self.model.structs.get(&mangled).filter(|sd| !sd.is_generic) {
                    let fields = sd
                        .fields
                        .iter()
                        .map(|f| (f.name.clone(), f.ty.clone()))
                        .collect();
                    return self.struct_layout(name, fields);
                }
                let sd = self
                    .model
                    .structs
                    .get(name)
                    .ok_or_else(|| format!("unknown struct `{name}`"))?
                    .clone();
                let (mut type_map, mut const_map) = self.struct_defaults(&sd);
                for (p, t) in sd.type_params.iter().zip(ts.iter()) {
                    type_map.insert(p.clone(), t.clone());
                }
                for (p, c) in sd.const_params.iter().zip(cs.iter()) {
                    match c {
                        ArrayLen::Const(v) => {
                            const_map.insert(p.clone(), *v as i128);
                        }
                        ArrayLen::Param(_) => {
                            const_map.remove(p);
                        }
                    }
                }
                let fields = sd
                    .fields
                    .iter()
                    .map(|f| {
                        (
                            f.name.clone(),
                            subst_canonical(&f.ty, &type_map, &const_map),
                        )
                    })
                    .collect();
                self.struct_layout(name, fields)
            }
            Ty::Enum(name) => {
                let ed = self
                    .model
                    .enums
                    .get(name)
                    .ok_or_else(|| format!("unknown enum `{name}`"))?
                    .clone();
                let variants = ed
                    .variants
                    .iter()
                    .map(|v| {
                        (
                            v.clone(),
                            ed.variant_fields.get(v).cloned().unwrap_or_default(),
                        )
                    })
                    .collect();
                self.tagged(variants, ed.discriminants.clone())
            }
            Ty::EnumInst(name, ts, _) => {
                let ed = self
                    .model
                    .enums
                    .get(name)
                    .ok_or_else(|| format!("unknown enum `{name}`"))?
                    .clone();
                let type_map: FastMap<String, Ty> = ed
                    .type_params
                    .iter()
                    .cloned()
                    .zip(ts.iter().cloned())
                    .collect();
                let const_map: FastMap<String, i128> = FastMap::default();
                let variants = ed
                    .variants
                    .iter()
                    .map(|v| {
                        (
                            v.clone(),
                            ed.variant_fields
                                .get(v)
                                .map(|fs| {
                                    fs.iter()
                                        .map(|t| subst_canonical(t, &type_map, &const_map))
                                        .collect()
                                })
                                .unwrap_or_default(),
                        )
                    })
                    .collect();
                self.tagged(variants, ed.discriminants.clone())
            }
            Ty::Option(e) => self.tagged(
                vec![
                    ("None".to_string(), Vec::new()),
                    ("Some".to_string(), vec![(**e).clone()]),
                ],
                vec![Some(0), Some(1)],
            ),
            Ty::Result(o, e) => self.tagged(
                vec![
                    ("Ok".to_string(), vec![(**o).clone()]),
                    ("Err".to_string(), vec![(**e).clone()]),
                ],
                vec![Some(0), Some(1)],
            ),
            // Payload at 0 (always materialized), flag bytes
            // after it. The runtime slot types are repr(C)
            // with exactly this layout (batch 4a), so the slot
            // migrates when its payload does.
            Ty::Pending(e) | Ty::Next(e) | Ty::Poison(e) => {
                let flags: &[&str] = match ty {
                    Ty::Pending(_) => &["valid", "consumed"],
                    Ty::Poison(_) => &["init"],
                    _ => &["valid"],
                };
                let pl = self.layout(e)?;
                let size = align_up_u64(pl.size + flags.len() as u64, pl.align)
                    .ok_or_else(|| "size overflow in slot".to_string())?;
                let mut field_offsets = vec![("payload".to_string(), 0)];
                for (i, f) in flags.iter().enumerate() {
                    field_offsets.push((f.to_string(), pl.size + i as u64));
                }
                Ok(CanonicalLayout {
                    size,
                    align: pl.align,
                    migrated: pl.migrated,
                    field_offsets,
                    variants: Vec::new(),
                })
            }
            // Probe storage is two shared cells (sampled +
            // forced), repr(C) 16/8; the payload type does not
            // appear inline. Transition blob until the probe
            // runtime batch.
            Ty::Probe(_) => Ok(CanonicalLayout {
                size: 16,
                align: 8,
                migrated: true,
                field_offsets: vec![("cell".to_string(), 0), ("forced".to_string(), 8)],
                variants: Vec::new(),
            }),
            // Stateful probe storage is likewise two
            // shared cells (value + layer toggle),
            // repr(C) 16/8; payload does not appear inline.
            Ty::ProbeState(_) => Ok(CanonicalLayout {
                size: 16,
                align: 8,
                migrated: true,
                field_offsets: vec![("cell".to_string(), 0), ("layer_on".to_string(), 8)],
                variants: Vec::new(),
            }),
            // Probe payload value: repr(transparent)-like
            // single inner field at offset 0; layout is
            // exactly the inner type's.
            Ty::ProbeVal(e) => {
                let pl = self.layout(e)?;
                Ok(CanonicalLayout {
                    size: pl.size,
                    align: pl.align,
                    migrated: pl.migrated,
                    field_offsets: vec![("value".to_string(), 0)],
                    variants: Vec::new(),
                })
            }
            Ty::PendingBatch(e, n) => {
                let n = match n {
                    ArrayLen::Const(v) => *v as u64,
                    ArrayLen::Param(p) => {
                        return Err(format!("PendingBatch capacity parameter `{p}`"));
                    }
                };
                let el = self.layout(e)?;
                let align = el.align.max(8);
                // repr(C) batch: len/written are u64 words
                // after the entries, len 8-aligned.
                let entries_end = el
                    .size
                    .checked_mul(n)
                    .ok_or_else(|| "size overflow in PendingBatch".to_string())?;
                let len_off = align_up_u64(entries_end, 8)
                    .ok_or_else(|| "size overflow in PendingBatch".to_string())?;
                let size = align_up_u64(len_off + 16, align)
                    .ok_or_else(|| "size overflow in PendingBatch".to_string())?;
                Ok(CanonicalLayout {
                    size,
                    align,
                    migrated: el.migrated,
                    field_offsets: vec![
                        ("entries".to_string(), 0),
                        ("len".to_string(), len_off),
                        ("written".to_string(), len_off + 8),
                    ],
                    variants: Vec::new(),
                })
            }
            // 16-byte runtime handle {id, epoch}. The typed
            // Caller/LatencyCaller are repr(C) with exactly
            // this layout (batch 4a: binding handle + epoch),
            // so they migrate.
            Ty::Caller(_, _) | Ty::LatencyCaller(_, _) => Ok(CanonicalLayout {
                size: 16,
                align: 8,
                migrated: true,
                field_offsets: vec![("id".to_string(), 0), ("epoch".to_string(), 8)],
                variants: Vec::new(),
            }),
            // CompHandle 16/8 {entry, epoch} arena handle
            // (batch 9d); typed repr(C) matches, layout
            // differential checks typed == 16.
            Ty::CompHandle(_) => Ok(CanonicalLayout {
                size: 16,
                align: 8,
                migrated: true,
                field_offsets: vec![
                    ("entry".to_string(), 0),
                    ("epoch".to_string(), 8),
                ],
                variants: Vec::new(),
            }),
            // Heap headers. Vec/String/Box canonical sizes
            // match the native std layout the stub produces
            // (verified by the layout differential), so they
            // migrate; VecDeque/HashMap are the canonical
            // ClVecDeque/ClHashMap headers (batch 8b).
            Ty::Vec(_) | Ty::String => Ok(CanonicalLayout {
                size: 24,
                align: 8,
                migrated: true,
                // std header order {cap, ptr, len}: compiled
                // alloc ops (batch 8a) read/write these words
                // directly and interop with typed values.
                field_offsets: vec![
                    ("cap".to_string(), 0),
                    ("ptr".to_string(), 8),
                    ("len".to_string(), 16),
                ],
                variants: Vec::new(),
            }),
            Ty::Box(_) => Ok(CanonicalLayout {
                size: 8,
                align: 8,
                migrated: true,
                field_offsets: vec![("ptr".to_string(), 0)],
                variants: Vec::new(),
            }),
            Ty::VecDeque(_) => Ok(CanonicalLayout {
                size: 32,
                align: 8,
                migrated: true,
                field_offsets: vec![
                    ("cap".to_string(), 0),
                    ("ptr".to_string(), 8),
                    ("len".to_string(), 16),
                    ("head".to_string(), 24),
                ],
                variants: Vec::new(),
            }),
            Ty::HashMap(_, _) => Ok(CanonicalLayout {
                size: 32,
                align: 8,
                migrated: true,
                field_offsets: vec![
                    ("cap".to_string(), 0),
                    ("ptr".to_string(), 8),
                    ("len".to_string(), 16),
                    ("tomb".to_string(), 24),
                ],
                variants: Vec::new(),
            }),
            // Fat pair {ptr, len}; thin reference one word.
            Ty::Slice(_) | Ty::Str => Ok(CanonicalLayout {
                size: 16,
                align: 8,
                migrated: true,
                field_offsets: vec![("ptr".to_string(), 0), ("len".to_string(), 8)],
                variants: Vec::new(),
            }),
            Ty::Ref(e) | Ty::RefMut(e) => {
                if matches!(&**e, Ty::Slice(_)) {
                    Ok(CanonicalLayout::plain(16, 8, true))
                } else {
                    Ok(CanonicalLayout::plain(8, 8, true))
                }
            }
            // ContractCaller<M> is repr(C) over the inner
            // Caller: 16/8 (batch 13d).
            Ty::Opaque(n) if n.starts_with("ContractCaller") => {
                Ok(CanonicalLayout {
                    size: 16,
                    align: 8,
                    migrated: true,
                    field_offsets: vec![
                        ("id".to_string(), 0),
                        ("epoch".to_string(), 8),
                    ],
                    variants: Vec::new(),
                })
            }
            // Host Sim blob: ratchet_sim_new_into writes a
            // 64-byte arena handle (id at offset 0) in both
            // hosts (SIM_SIZE). Typed Sim is larger, so this
            // does not migrate: stub descriptors keep the
            // typed size_of/offset_of values, while NO_STUB /
            // wasm hosts get canonical values and the TB
            // struct containing a Sim becomes covered.
            Ty::Opaque(n) if n == "Sim" => {
                Ok(CanonicalLayout::plain(64, 8, false))
            }
            // Host TapReceiver blob: queue ctx pointer at
            // offset 0 in both hosts; typed TapReceiver is
            // stored in the same 64-byte slot by the stub
            // facade. Not migrated (typed size differs).
            Ty::Opaque(n) if n.starts_with("TapReceiver") => {
                Ok(CanonicalLayout::plain(64, 8, false))
            }
            Ty::Opaque(n) => Err(format!("opaque type `{n}`")),
            Ty::Param(n) => Err(format!("type parameter `{n}`")),
            Ty::Unknown => Err("unknown type".to_string()),
        }
    }
}

/// Canonical value + migrated flag for every descriptor
/// field key the plan can push, derived from the canonical
/// layouts of the plan types and their components. A
/// component field (elem/payload/arg/ret/tuple-field size)
/// migrates when the component type migrates, even if the
/// containing type does not: the descriptor value is then
/// the component's size, which canonical and rustc agree
/// on, whatever the container's internal layout.
fn canonical_field_values(
    canon: &mut Canon,
    types: &BTreeMap<String, Ty>,
) -> FastMap<String, (Option<u64>, bool)> {
    let mut out: FastMap<String, (Option<u64>, bool)> = FastMap::default();
    fn put(
        out: &mut FastMap<String, (Option<u64>, bool)>,
        key: String,
        value: Option<u64>,
        migrated: bool,
    ) {
        out.insert(key, (value, migrated && value.is_some()));
    }
    fn size_align(
        canon: &mut Canon,
        out: &mut FastMap<String, (Option<u64>, bool)>,
        prefix: &str,
        ty: &Ty,
    ) {
        match canon.layout(ty) {
            Ok(l) => {
                put(out, format!("{prefix}.size"), Some(l.size), l.migrated);
                put(out, format!("{prefix}.align"), Some(l.align), l.migrated);
            }
            Err(_) => {
                put(out, format!("{prefix}.size"), None, false);
                put(out, format!("{prefix}.align"), None, false);
            }
        }
    }
    for (key, ty) in types {
        let prefix = format!("ty.{key}");
        size_align(canon, &mut out, &prefix, ty);
        let layout = canon.layout(ty).ok();
        match ty {
            Ty::Struct(_) | Ty::StructInst(_, _, _) => {
                if let Some(l) = &layout {
                    for (fname, off) in &l.field_offsets {
                        put(
                            &mut out,
                            format!("{prefix}.f.{fname}.off"),
                            Some(*off),
                            l.migrated,
                        );
                    }
                }
            }
            Ty::Enum(_) | Ty::EnumInst(_, _, _) => {
                if let Some(l) = &layout {
                    for v in &l.variants {
                        put(
                            &mut out,
                            format!("{prefix}.v.{}.tag", v.name),
                            Some(v.tag),
                            true,
                        );
                    }
                }
            }
            Ty::Array(e, n) | Ty::PendingBatch(e, n) => {
                put(
                    &mut out,
                    format!("{prefix}.len"),
                    n.const_val().map(|v| v as u64),
                    true,
                );
                match canon.layout(e) {
                    Ok(el) => {
                        put(&mut out, format!("{prefix}.elem_size"), Some(el.size), el.migrated);
                        put(&mut out, format!("{prefix}.elem_align"), Some(el.align), el.migrated);
                    }
                    Err(_) => {
                        put(&mut out, format!("{prefix}.elem_size"), None, false);
                        put(&mut out, format!("{prefix}.elem_align"), None, false);
                    }
                }
            }
            Ty::Vec(e) => match canon.layout(e) {
                Ok(el) => {
                    put(&mut out, format!("{prefix}.elem_size"), Some(el.size), el.migrated);
                    put(&mut out, format!("{prefix}.elem_align"), Some(el.align), el.migrated);
                }
                Err(_) => {
                    put(&mut out, format!("{prefix}.elem_size"), None, false);
                    put(&mut out, format!("{prefix}.elem_align"), None, false);
                }
            },
            Ty::Bits(n) => {
                put(
                    &mut out,
                    format!("{prefix}.width"),
                    n.const_val().map(|v| v as u64),
                    true,
                );
            }
            Ty::Tuple(es) => {
                for (i, e) in es.iter().enumerate() {
                    if let Some(l) = &layout {
                        if let Some((_, off)) = l.field_offsets.get(i) {
                            put(
                                &mut out,
                                format!("{prefix}.f{i}.off"),
                                Some(*off),
                                l.migrated,
                            );
                        }
                    }
                    match canon.layout(e) {
                        Ok(el) => {
                            put(&mut out, format!("{prefix}.f{i}.size"), Some(el.size), el.migrated);
                            put(&mut out, format!("{prefix}.f{i}.align"), Some(el.align), el.migrated);
                        }
                        Err(_) => {
                            put(&mut out, format!("{prefix}.f{i}.size"), None, false);
                            put(&mut out, format!("{prefix}.f{i}.align"), None, false);
                        }
                    }
                }
            }
            Ty::Pending(e) | Ty::Next(e) | Ty::Poison(e) | Ty::Probe(e) | Ty::ProbeState(e) | Ty::ProbeVal(e) => {
                match canon.layout(e) {
                    Ok(el) => {
                        put(&mut out, format!("{prefix}.payload_size"), Some(el.size), el.migrated);
                        put(&mut out, format!("{prefix}.payload_align"), Some(el.align), el.migrated);
                    }
                    Err(_) => {
                        put(&mut out, format!("{prefix}.payload_size"), None, false);
                        put(&mut out, format!("{prefix}.payload_align"), None, false);
                    }
                }
            }
            Ty::Caller(a, r) | Ty::LatencyCaller(a, r) => {
                for (part, t) in [("arg", a), ("ret", r)] {
                    match canon.layout(t) {
                        Ok(l) => {
                            put(&mut out, format!("{prefix}.{part}_size"), Some(l.size), l.migrated);
                            put(&mut out, format!("{prefix}.{part}_align"), Some(l.align), l.migrated);
                        }
                        Err(_) => {
                            put(&mut out, format!("{prefix}.{part}_size"), None, false);
                            put(&mut out, format!("{prefix}.{part}_align"), None, false);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    out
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
                    Ty::Array(e, _) | Ty::Vec(e) | Ty::VecDeque(e) | Ty::Box(e) | Ty::PendingBatch(e, _) | Ty::Option(e) | Ty::Pending(e) | Ty::Next(e) | Ty::Poison(e) | Ty::Probe(e) | Ty::ProbeState(e) | Ty::ProbeVal(e) | Ty::Ref(e) | Ty::RefMut(e) | Ty::Slice(e) => has_unspecialized_generic(model, e),
                    Ty::HashMap(k, v) | Ty::Result(k, v) | Ty::Caller(k, v) | Ty::LatencyCaller(k, v) => has_unspecialized_generic(model, k) || has_unspecialized_generic(model, v),
                    Ty::Tuple(es) => es.iter().any(|e| has_unspecialized_generic(model, e)),
                    _ => false,
                }
            }
            // CompHandle<Alias<..>> keeps only the alias
            // name (Nova CompHandle<GshL1T<C, G, H>>): no
            // concrete rust type exists for descriptor
            // exprs, and size_of_ty falls back to the
            // approx size when the key is absent.
            fn has_unknown_handle(model: &Model, ty: &Ty) -> bool {
                match ty {
                    Ty::CompHandle(n) => {
                        !model.structs.contains_key(n)
                            && !model.components.contains_key(n)
                    }
                    Ty::Array(e, _)
                    | Ty::Vec(e)
                    | Ty::VecDeque(e)
                    | Ty::Box(e)
                    | Ty::PendingBatch(e, _)
                    | Ty::Option(e)
                    | Ty::Pending(e)
                    | Ty::Next(e)
                    | Ty::Poison(e)
                    | Ty::Probe(e) | Ty::ProbeState(e) | Ty::ProbeVal(e)
                    | Ty::Ref(e)
                    | Ty::RefMut(e)
                    | Ty::Slice(e) => has_unknown_handle(model, e),
                    Ty::HashMap(k, v)
                    | Ty::Result(k, v)
                    | Ty::Caller(k, v)
                    | Ty::LatencyCaller(k, v) => {
                        has_unknown_handle(model, k)
                            || has_unknown_handle(model, v)
                    }
                    Ty::Tuple(es) => {
                        es.iter().any(|e| has_unknown_handle(model, e))
                    }
                    Ty::StructInst(_, ts, _) | Ty::EnumInst(_, ts, _) => {
                        ts.iter().any(|t| has_unknown_handle(model, t))
                    }
                    _ => false,
                }
            }
            if has_unknown_handle(model, ty) {
                return;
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
                Ty::StructInst(_, ts, _) | Ty::EnumInst(_, ts, _) => {
                    for t in ts {
                        add_ty(model, t, types, order);
                    }
                }
                Ty::Tuple(es) => {
                    for e in es {
                        add_ty(model, e, types, order);
                    }
                }
                Ty::Option(e) | Ty::Pending(e) | Ty::Next(e) | Ty::Poison(e) | Ty::Probe(e) | Ty::ProbeState(e) | Ty::ProbeVal(e) => {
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
                // Const-generic enums with inherent methods
                // (Nova L1CPredHandle<C, G, H>) compile
                // unspecialized with an empty-arg EnumInst
                // self type; its variant-tag layout keys
                // must exist or every method falls back
                // (missing `ty.e_L1CPredHandle__.v.*.tag`).
                // Const args are excluded from the layout
                // key by design, and payload layout does
                // not depend on them here (CompHandle
                // payloads); type-generic enums stay out
                // (no concrete self layout).
                if ed.type_params.is_empty()
                    && model
                        .plain_methods
                        .keys()
                        .any(|(c, _)| c == &ed.name)
                {
                    let ty = Ty::EnumInst(ed.name.clone(), Vec::new(), Vec::new());
                    add_ty(model, &ty, &mut types, &mut order);
                }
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
        // Generic plain methods: seeded TB entry plaincalls
        // expose these signatures to the host driver, so
        // their concrete arg/ret types need layout entries
        // (Nova trace_finish -> Result<(), String> was
        // missing from the type-layout table and the C
        // host aborted at trace_finish). Parameterized
        // types are filtered by add_ty.
        for pm in model.generic_plain_methods.values() {
            // Ret only: the host plain-call ABI needs the
            // ret layout; arg structs are already plan
            // types via their definitions. Skip rets
            // naming a CompHandle/opaque (generic alias
            // handles like CompHandle<GshL1T<C, G, H>> have
            // no concrete rust type for descriptor exprs).
            fn has_handle_or_opaque(ty: &Ty) -> bool {
                match ty {
                    Ty::CompHandle(_) | Ty::Opaque(_) => true,
                    Ty::Array(e, _)
                    | Ty::Vec(e)
                    | Ty::VecDeque(e)
                    | Ty::Box(e)
                    | Ty::PendingBatch(e, _)
                    | Ty::Option(e)
                    | Ty::Pending(e)
                    | Ty::Next(e)
                    | Ty::Poison(e)
                    | Ty::Probe(e) | Ty::ProbeState(e) | Ty::ProbeVal(e)
                    | Ty::Ref(e)
                    | Ty::RefMut(e)
                    | Ty::Slice(e) => has_handle_or_opaque(e),
                    Ty::HashMap(k, v)
                    | Ty::Result(k, v)
                    | Ty::Caller(k, v)
                    | Ty::LatencyCaller(k, v) => {
                        has_handle_or_opaque(k) || has_handle_or_opaque(v)
                    }
                    Ty::Tuple(es) => es.iter().any(has_handle_or_opaque),
                    Ty::StructInst(_, ts, _) | Ty::EnumInst(_, ts, _) => {
                        ts.iter().any(has_handle_or_opaque)
                    }
                    _ => false,
                }
            }
            if !has_handle_or_opaque(&pm.ret) {
                add_ty(model, &pm.ret, &mut types, &mut order);
            }
        }
        // Tap drain results: Vec<TapEvent<A, R>> for every
        // TapReceiver<A, R> field / signature type. The
        // event type appears in no model signature (drain
        // is a host op), so register it explicitly or
        // field access on drained events has no layout key.
        {
            fn collect_opaque(ty: &Ty, out: &mut Vec<String>) {
                match ty {
                    Ty::Opaque(n) if n.starts_with("TapReceiver") => {
                        out.push(n.clone())
                    }
                    Ty::Array(e, _)
                    | Ty::Vec(e)
                    | Ty::VecDeque(e)
                    | Ty::Box(e)
                    | Ty::PendingBatch(e, _)
                    | Ty::Option(e)
                    | Ty::Pending(e)
                    | Ty::Next(e)
                    | Ty::Poison(e)
                    | Ty::Probe(e) | Ty::ProbeState(e) | Ty::ProbeVal(e)
                    | Ty::Ref(e)
                    | Ty::RefMut(e)
                    | Ty::Slice(e) => collect_opaque(e, out),
                    Ty::HashMap(k, v)
                    | Ty::Result(k, v)
                    | Ty::Caller(k, v)
                    | Ty::LatencyCaller(k, v) => {
                        collect_opaque(k, out);
                        collect_opaque(v, out);
                    }
                    Ty::Tuple(es) => {
                        for e in es {
                            collect_opaque(e, out);
                        }
                    }
                    Ty::StructInst(_, ts, _) | Ty::EnumInst(_, ts, _) => {
                        for t in ts {
                            collect_opaque(t, out);
                        }
                    }
                    _ => {}
                }
            }
            let mut opaques: Vec<String> = Vec::new();
            for sd in model.structs.values() {
                for f in &sd.fields {
                    collect_opaque(&f.ty, &mut opaques);
                }
            }
            for pm in model.plain_methods.values() {
                for (_, t) in &pm.args {
                    collect_opaque(t, &mut opaques);
                }
                collect_opaque(&pm.ret, &mut opaques);
            }
            if !opaques.is_empty() {
                let mut consts: FastMap<String, i128> = FastMap::default();
                for (name, cd) in &model.consts {
                    if cd.value_known {
                        consts.insert(name.clone(), cd.value);
                    }
                }
                let struct_names = model.struct_names();
                let enum_names = model.enum_names();
                for name in opaques {
                    let Some(inner) = name
                        .strip_prefix("TapReceiver")
                        .map(|x| x.trim())
                        .and_then(|x| x.strip_prefix('<'))
                        .and_then(|x| x.strip_suffix('>'))
                    else {
                        continue;
                    };
                    let Ok(syn::Type::Tuple(t)) =
                        syn::parse_str::<syn::Type>(&format!("({inner})"))
                    else {
                        continue;
                    };
                    if t.elems.len() != 2 {
                        continue;
                    }
                    let resolve = |t: &syn::Type| {
                        resolve_type_with_generics(
                            t,
                            &consts,
                            &struct_names,
                            &enum_names,
                            None,
                            &FastSet::default(),
                            &FastSet::default(),
                            &model.generic_structs,
                        )
                        .ok()
                    };
                    if let (Some(a), Some(r)) =
                        (resolve(&t.elems[0]), resolve(&t.elems[1]))
                    {
                        let event = Ty::StructInst(
                            "TapEvent".to_string(),
                            vec![a, r],
                            Vec::new(),
                        );
                        add_ty(
                            model,
                            &Ty::Vec(Box::new(event)),
                            &mut types,
                            &mut order,
                        );
                    }
                }
            }
        }
        // Option<T> is used for Caller::try_call results and local
        // variables; include it for every type in the model plus ().
        let snapshot: Vec<Ty> = types.values().cloned().collect();
        for ty in snapshot {
            // Empty-arg generic-enum self types have no
            // concrete rust type to render inside
            // ClOpt<..>; their Option forms are not plan
            // types (size falls back to approx where a
            // caller needs it).
            if let Ty::EnumInst(name, ts, cs) = &ty {
                if ts.is_empty()
                    && cs.is_empty()
                    && model.enums.get(name).map(|e| e.is_generic).unwrap_or(false)
                {
                    continue;
                }
            }
            add_ty(model, &Ty::Option(Box::new(ty.clone())), &mut types, &mut order);
            add_ty(model, &Ty::Option(Box::new(Ty::Ref(Box::new(ty)))), &mut types, &mut order);
        }
        add_ty(model, &Ty::Option(Box::new(Ty::Unit)), &mut types, &mut order);

        // Canonical layout for every plan type (batch 3).
        // Migrated fields become frontend literals in the
        // descriptor; the rest keep their rustc exprs and
        // carry the canonical value for the differential.
        let mut canon = Canon::new(model);
        let mut canonical: BTreeMap<String, CanonicalLayout> = BTreeMap::new();
        let mut uncovered: BTreeMap<String, String> = BTreeMap::new();
        for (key, ty) in &types {
            match canon.layout(ty) {
                Ok(l) => {
                    canonical.insert(key.clone(), l);
                }
                Err(reason) => {
                    uncovered.insert(key.clone(), reason);
                }
            }
        }
        let field_values = canonical_field_values(&mut canon, &types);

        let mut fields: Vec<LayoutField> = Vec::new();
        let mut index: FastMap<String, usize> = FastMap::default();
        let push = |key: String, expr: String, fields: &mut Vec<LayoutField>, index: &mut FastMap<String, usize>| {
            if index.contains_key(&key) {
                return;
            }
            let (canonical_value, migrated) =
                field_values.get(&key).copied().unwrap_or((None, false));
            // Batch 4c descriptor flip: migrated means the
            // descriptor value is canonical and frontend-known
            // (sidecar known_value). The expr stays the typed
            // size_of/offset_of form until stub deletion: its
            // value must equal the canonical value, which the
            // layout differential hard-checks, so typed layout
            // remains verified against canonical layout.
            let idx = fields.len();
            let name = sanitize(&key);
            fields.push(LayoutField { name, expr, canonical_value, migrated });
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
                Ty::StructInst(gname, _, _) => {
                    let mangled = key.strip_prefix("s_").unwrap_or(key);
                    // Specialized def if collected; else the
                    // generic def's fields with the
                    // instantiated rust type (synthetic
                    // TapEvent from tap drain).
                    let sd_opt = model
                        .structs
                        .get(mangled)
                        .or_else(|| model.structs.get(gname));
                    if let Some(sd) = sd_opt {
                        let rname = if model.structs.contains_key(mangled) {
                            sd.rust_path.clone()
                        } else {
                            rty.clone()
                        };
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
                Ty::Enum(name) | Ty::EnumInst(name, _, _) => {
                    // Empty-arg generic-enum self type: no
                    // concrete rust type exists for
                    // size_of::<L1CPredHandle> (missing
                    // generic arguments), so the descriptor
                    // expr is the canonical literal; when
                    // canonical layout is uncovered, omit
                    // size/align (callers fall back to
                    // approx_size) and keep only the tags.
                    let empty_generic = matches!(ty, Ty::EnumInst(_, ts, cs) if ts.is_empty() && cs.is_empty())
                        && model.enums.get(name).map(|e| e.is_generic).unwrap_or(false);
                    for (suffix, expr) in [
                        ("size", format!("std::mem::size_of::<{rty}>()")),
                        ("align", format!("std::mem::align_of::<{rty}>()")),
                    ] {
                        let key = format!("{prefix}.{suffix}");
                        if empty_generic {
                            match field_values.get(&key).and_then(|(v, _)| *v) {
                                Some(v) => push(
                                    key,
                                    format!("{v}usize"),
                                    &mut fields,
                                    &mut index,
                                ),
                                None => {}
                            }
                        } else {
                            push(key, expr, &mut fields, &mut index);
                        }
                    }
                    if let Some(ed) = model.enums.get(name) {
                        for (i, v) in ed.variants.iter().enumerate() {
                            // Canonical tag = discriminant bits
                            // (batch 4b). Known discriminant:
                            // literal. Unknown: cast expr for
                            // fieldless enums (canonical value
                            // unknown, type uncovered); index
                            // literal otherwise so the stub
                            // still compiles.
                            let expr = match ed.discriminants.get(i) {
                                Some(Some(d)) => {
                                    format!("{}usize", *d as i32 as u32 as u64)
                                }
                                _ if ed
                                    .variant_fields
                                    .get(v)
                                    .map(|fs| fs.is_empty())
                                    .unwrap_or(false) =>
                                {
                                    format!(
                                        "({}::{v} as i64 as u32) as usize",
                                        ed.rust_path
                                    )
                                }
                                _ => format!("{i}usize"),
                            };
                            push(
                                format!("{prefix}.v.{v}.tag"),
                                expr,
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
                    let opt_ty = format!("::ratchet::ClOpt<{ety}>");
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
                Ty::Pending(elem) | Ty::Next(elem) | Ty::Poison(elem) | Ty::Probe(elem) | Ty::ProbeState(elem) | Ty::ProbeVal(elem) => {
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

        LayoutPlan { fields, index, types, canonical, uncovered }
    }
}

pub fn sanitize(key: &str) -> String {
    key.chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect()
}

/// Typed stub type for a model type: canonical container
/// types (batch 4c) — `Option`/`Result`/tuples become
/// `::ratchet::ClOpt`/`ClRes`/`ClTupleN`, whose repr(C)
/// layout is the canonical ABI layout.
pub fn rust_type(ty: &Ty, structs: &BTreeMap<String, StructDef>) -> String {
    rust_type_inner(ty, structs, true)
}

/// Std form (`Option`/`Result`/tuple), for conversion
/// boundaries where a retained rustc body still speaks std.
pub fn rust_type_std(ty: &Ty, structs: &BTreeMap<String, StructDef>) -> String {
    rust_type_inner(ty, structs, false)
}

/// Opaque types keep their raw syn text, which is only
/// valid in the defining module: a bare
/// `TapReceiver<StoreToDCacheReq, ()>` field (Nova's
/// cachehier TB) rendered into a split-stub layout chunk
/// names neither type in scope there and the stub does
/// not compile. Qualify the ratchet container and any
/// bare model-struct arguments; other opaque text is
/// returned unchanged.
fn opaque_rust_type(n: &str, structs: &BTreeMap<String, StructDef>) -> String {
    let compact: String = n.chars().filter(|c| !c.is_whitespace()).collect();
    let Some(rest) = compact
        .strip_prefix("::ratchet::TapReceiver")
        .or_else(|| compact.strip_prefix("ratchet::TapReceiver"))
        .or_else(|| compact.strip_prefix("TapReceiver"))
    else {
        return n.to_string();
    };
    let Some(inner) = rest.strip_prefix('<').and_then(|r| r.strip_suffix('>')) else {
        return n.to_string();
    };
    // Split top-level comma arguments.
    let mut args: Vec<String> = Vec::new();
    let mut depth = 0i32;
    let mut cur = String::new();
    for c in inner.chars() {
        match c {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' => depth -= 1,
            ',' if depth == 0 => {
                args.push(std::mem::take(&mut cur));
                continue;
            }
            _ => {}
        }
        cur.push(c);
    }
    if !cur.is_empty() {
        args.push(cur);
    }
    let qualified: Vec<String> = args
        .iter()
        .map(|a| {
            structs
                .get(a.as_str())
                .map(|sd| sd.rust_path.clone())
                .unwrap_or_else(|| a.clone())
        })
        .collect();
    format!("::ratchet::TapReceiver<{}>", qualified.join(", "))
}

fn rust_type_inner(ty: &Ty, structs: &BTreeMap<String, StructDef>, canonical: bool) -> String {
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
            let mut parts: Vec<String> = ts.iter().map(|t| rust_type_inner(t, structs, canonical)).collect();
            for c in cs {
                parts.push(match c {
                    crate::types::ArrayLen::Const(v) => v.to_string(),
                    crate::types::ArrayLen::Param(p) => p.clone(),
                });
            }
            format!("{base}<{}>", parts.join(", "))
        }
        Ty::Enum(n) => enum_rust_path(n),
        Ty::EnumInst(n, ts, cs) => {
            // Interleave type/const args in declaration
            // order is unavailable here; model enums are
            // const-only or type-only in practice, and
            // rust_type is only rendered for concrete
            // instantiations. Const args must render or
            // the stub layout expr is E0107
            // (PredHandle<> / L1CPredHandle<>).
            let mut parts: Vec<String> =
                ts.iter().map(|t| rust_type_inner(t, structs, canonical)).collect();
            for c in cs {
                parts.push(match c {
                    crate::types::ArrayLen::Const(v) => v.to_string(),
                    crate::types::ArrayLen::Param(p) => p.clone(),
                });
            }
            if parts.is_empty() {
                enum_rust_path(n)
            } else {
                format!("{}<{}>", enum_rust_path(n), parts.join(", "))
            }
        }
        Ty::Param(n) => n.clone(),
        Ty::Array(e, len) => {
            let l = match len {
                crate::types::ArrayLen::Const(n) => n.to_string(),
                crate::types::ArrayLen::Param(p) => p.clone(),
            };
            format!("[{}; {}]", rust_type_inner(e, structs, canonical), l)
        }
        Ty::Slice(e) => format!("[{}]", rust_type_inner(e, structs, canonical)),
        Ty::Vec(e) => format!("::std::vec::Vec<{}>", rust_type_inner(e, structs, canonical)),
        Ty::PendingBatch(e, n) => {
            let l = match n {
                crate::types::ArrayLen::Const(v) => v.to_string(),
                crate::types::ArrayLen::Param(p) => p.clone(),
            };
            format!("PendingBatch<{}, {}>", rust_type_inner(e, structs, canonical), l)
        }
        Ty::Bits(n) => {
            let l = match n {
                crate::types::ArrayLen::Const(v) => v.to_string(),
                crate::types::ArrayLen::Param(p) => p.clone(),
            };
            format!("Bits<{l}>")
        }
        Ty::Tuple(es) => {
            let parts: Vec<String> = es.iter().map(|e| rust_type_inner(e, structs, canonical)).collect();
            if canonical && !es.is_empty() && es.len() <= 8 {
                format!("::ratchet::ClTuple{}<{}>", es.len(), parts.join(", "))
            } else if es.len() == 1 {
                format!("({},)", parts[0])
            } else {
                format!("({})", parts.join(", "))
            }
        }
        Ty::Option(e) => {
            if canonical {
                format!("::ratchet::ClOpt<{}>", rust_type_inner(e, structs, canonical))
            } else {
                format!("Option<{}>", rust_type_inner(e, structs, canonical))
            }
        }
        Ty::Pending(e) => format!("Pending<{}>", rust_type_inner(e, structs, canonical)),
        Ty::Next(e) => format!("Next<{}>", rust_type_inner(e, structs, canonical)),
        Ty::Poison(e) => format!("Poison<{}>", rust_type_inner(e, structs, canonical)),
        Ty::Probe(e) => format!("Probe<{}>", rust_type_inner(e, structs, canonical)),
        Ty::ProbeState(e) => format!("ProbeState<{}>", rust_type_inner(e, structs, canonical)),
        Ty::ProbeVal(e) => format!("ProbeVal<{}>", rust_type_inner(e, structs, canonical)),
        Ty::Caller(a, r) => format!("Caller<{}, {}>", rust_type_inner(a, structs, canonical), rust_type_inner(r, structs, canonical)),
        Ty::LatencyCaller(a, r) => format!("LatencyCaller<{}, {}>", rust_type_inner(a, structs, canonical), rust_type_inner(r, structs, canonical)),
        Ty::CompHandle(n) => {
            let rn = structs.get(n).map(|sd| sd.rust_path.clone()).unwrap_or_else(|| n.clone());
            format!("CompHandle<{rn}>")
        }
        Ty::Str => "&'static str".to_string(),
        Ty::String => "::std::string::String".to_string(),
        Ty::Box(e) => format!("::std::boxed::Box<{}>", rust_type_inner(e, structs, canonical)),
        Ty::HashMap(k, v) => {
            if canonical {
                format!("::ratchet::ClHashMap<{}, {}>", rust_type_inner(k, structs, canonical), rust_type_inner(v, structs, canonical))
            } else {
                format!("::std::collections::HashMap<{}, {}>", rust_type_inner(k, structs, canonical), rust_type_inner(v, structs, canonical))
            }
        }
        Ty::VecDeque(e) => {
            if canonical {
                format!("::ratchet::ClVecDeque<{}>", rust_type_inner(e, structs, canonical))
            } else {
                format!("::std::collections::VecDeque<{}>", rust_type_inner(e, structs, canonical))
            }
        }
        Ty::Result(o, e) => {
            if canonical {
                format!("::ratchet::ClRes<{}, {}>", rust_type_inner(o, structs, canonical), rust_type_inner(e, structs, canonical))
            } else {
                format!("::std::result::Result<{}, {}>", rust_type_inner(o, structs, canonical), rust_type_inner(e, structs, canonical))
            }
        }
        Ty::Opaque(n) => opaque_rust_type(n, structs),
        Ty::Ref(e) => format!("&{}", rust_type_inner(e, structs, canonical)),
        Ty::RefMut(e) => format!("&mut {}", rust_type_inner(e, structs, canonical)),
        Ty::Unknown => "()".to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::{decl_layout, opaque_rust_type, subst_canonical, tagged_layout};
    use crate::model::StructDef;
    use std::collections::BTreeMap;
    use crate::hash::FastMap;
    use crate::types::{ArrayLen, IntTy, Ty};

    #[test]
    fn decl_order_no_reordering() {
        // (u8, u64, u8): declaration order, padding kept.
        let (size, align, offs) = decl_layout(&[(1, 1), (8, 8), (1, 1)]).unwrap();
        assert_eq!((size, align), (24, 8));
        assert_eq!(offs, vec![0, 8, 16]);
        // Empty and ZST-only.
        assert_eq!(decl_layout(&[]).unwrap(), (0, 1, vec![]));
        assert_eq!(decl_layout(&[(0, 1), (0, 1)]).unwrap().0, 0);
        // i128 alignment.
        let (size, align, offs) = decl_layout(&[(1, 1), (16, 16)]).unwrap();
        assert_eq!((size, align, offs), (32, 16, vec![0, 16]));
    }

    #[test]
    fn tagged_union_layout() {
        // Fieldless enum: tag only.
        let (size, align, po, offs) = tagged_layout(&[vec![], vec![]]).unwrap();
        assert_eq!((size, align, po), (4, 4, 4));
        assert_eq!(offs, vec![Vec::<u64>::new(), Vec::new()]);
        // Option<u8>: no niche packing, 8/4, payload at 4.
        let (size, align, po, offs) = tagged_layout(&[vec![], vec![(1, 1)]]).unwrap();
        assert_eq!((size, align, po), (8, 4, 4));
        assert_eq!(offs[1], vec![4]);
        // Option<u64>: payload at 8, 16/8.
        let (size, align, po, offs) = tagged_layout(&[vec![], vec![(8, 8)]]).unwrap();
        assert_eq!((size, align, po), (16, 8, 8));
        assert_eq!(offs[1], vec![8]);
        // Multi-field variant shares the payload offset of
        // the widest variant; fields are a tuple from there.
        let (size, align, po, offs) =
            tagged_layout(&[vec![(1, 1), (8, 8)], vec![(2, 2)]]).unwrap();
        assert_eq!((size, align, po), (24, 8, 8));
        assert_eq!(offs[0], vec![8, 16]);
        assert_eq!(offs[1], vec![8]);
    }

    #[test]
    fn subst_keeps_unbound_params() {
        let mut type_map: FastMap<String, Ty> = FastMap::default();
        type_map.insert("T".to_string(), Ty::Int(IntTy::new(false, 64)));
        let mut const_map: FastMap<String, i128> = FastMap::default();
        const_map.insert("N".to_string(), 4);
        let ty = Ty::Array(
            Box::new(Ty::Option(Box::new(Ty::Param("T".to_string())))),
            ArrayLen::Param("N".to_string()),
        );
        assert_eq!(
            subst_canonical(&ty, &type_map, &const_map).key(),
            "a_o_u64_4"
        );
        // Unbound const parameter is preserved, not zeroed.
        let ty = Ty::Bits(ArrayLen::Param("W".to_string()));
        assert_eq!(
            subst_canonical(&ty, &type_map, &const_map).key(),
            "bits_W"
        );
    }

    #[test]
    fn probe_types_subst_and_rust_type() {
        let mut type_map: FastMap<String, Ty> = FastMap::default();
        type_map.insert("T".to_string(), Ty::Int(IntTy::new(false, 64)));
        let const_map: FastMap<String, i128> = FastMap::default();
        let ps = Ty::ProbeState(Box::new(Ty::Param("T".to_string())));
        assert_eq!(subst_canonical(&ps, &type_map, &const_map).key(), "ps_u64");
        let pv = Ty::ProbeVal(Box::new(Ty::Param("T".to_string())));
        assert_eq!(subst_canonical(&pv, &type_map, &const_map).key(), "pv_u64");
        let structs: BTreeMap<String, StructDef> = BTreeMap::new();
        assert_eq!(
            super::rust_type(&Ty::ProbeState(Box::new(Ty::Int(IntTy::new(false, 64)))), &structs),
            "ProbeState<u64>"
        );
        assert_eq!(
            super::rust_type(&Ty::ProbeVal(Box::new(Ty::Int(IntTy::new(false, 64)))), &structs),
            "ProbeVal<u64>"
        );
    }

    #[test]
    fn opaque_tap_receiver_qualified() {
        let mut structs: BTreeMap<String, StructDef> = BTreeMap::new();
        structs.insert(
            "StoreToDCacheReq".to_string(),
            StructDef {
                name: "StoreToDCacheReq".to_string(),
                is_component: false,
                cl_trace: false,
                derive_default: false,
                fields: Vec::new(),
                rust_name: "StoreToDCacheReq".to_string(),
                rust_path: "crate::cl::types::StoreToDCacheReq".to_string(),
                is_generic: false,
                generics: syn::Generics::default(),
                type_params: Vec::new(),
                const_params: Vec::new(),
                loc: None,
            },
        );
        assert_eq!(
            opaque_rust_type("TapReceiver < StoreToDCacheReq , () >", &structs),
            "::ratchet::TapReceiver<crate::cl::types::StoreToDCacheReq, ()>"
        );
        assert_eq!(
            opaque_rust_type("ratchet :: TapReceiver < u64 , () >", &structs),
            "::ratchet::TapReceiver<u64, ()>"
        );
        // Other opaque text is unchanged.
        assert_eq!(opaque_rust_type("Foo < Bar >", &structs), "Foo < Bar >");
    }
}
