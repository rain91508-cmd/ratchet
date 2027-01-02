//! Descriptor trace leaf tables (batch 10c): the data
//! form of derive `describe_dispatch` /
//! `sample_dispatch`, generated from model types +
//! canonical layouts + `#[derive(ClTrace)]` presence.
//! Sim differentially checks the expansion against
//! the typed describe at elaboration and samples from
//! the tables; a host driver interprets the same
//! tables against arena memory (host FST I/O
//! contract, docs/FRONTEND_RUNTIME_EMIT.md §10c).
//!
//! Leaf modes/kinds mirror `ratchet::RawTraceLeaf`.
//! A type the frontend cannot cover (opaque, generic
//! parameter, unknown) makes the whole component's
//! trace table empty — the typed closures then serve
//! (honest fallback, never a partial table).

use crate::layouts::canonical_layout_of;
use crate::model::{ComponentDef, FieldClass, Model, SrcLoc};
use crate::types::{ArrayLen, Ty};

#[derive(Clone, Debug)]
pub struct TraceLeaf {
    pub path: String,
    pub width: u32,
    pub kind: u8,
    pub enum_names: Vec<String>,
    pub offset: u64,
    pub byte_len: u64,
    pub mode: u8,
    pub conds: Vec<(u64, i64, u8)>,
    pub tag_map: Vec<i64>,
    /// Definition site: struct/enum member definition
    /// for member leaves (innermost wins), else the
    /// owning field/method definition.
    pub loc: Option<SrcLoc>,
}

/// Stamp unstamped leaves with `loc` (innermost
/// definition already stamped wins).
pub fn stamp_unstamped(leaves: &mut [TraceLeaf], loc: &Option<SrcLoc>) {
    if let Some(loc) = loc {
        for l in leaves.iter_mut() {
            if l.loc.is_none() {
                l.loc = Some(loc.clone());
            }
        }
    }
}

#[derive(Clone, Debug)]
pub struct TraceSection {
    pub name: String,
    pub class: &'static str,
    pub repeat_kind: u8,
    pub base_offset: u64,
    pub aux_offset: u64,
    /// (count, stride); count u64::MAX = vec dimension.
    pub repeats: Vec<(u64, u64)>,
    pub leaves: Vec<TraceLeaf>,
}

type Conds = Vec<(u64, i64, u8)>;

fn leaf(path: &str, width: u32, kind: u8, offset: u64, byte_len: u64, mode: u8, conds: &Conds) -> TraceLeaf {
    TraceLeaf {
        path: path.to_string(),
        width,
        kind,
        enum_names: Vec::new(),
        offset,
        byte_len,
        mode: if conds.is_empty() {
            mode
        } else if mode == 0 {
            6
        } else if mode == 1 {
            7
        } else {
            mode
        },
        conds: conds.clone(),
        tag_map: Vec::new(),
        loc: None,
    }
}

fn join(path: &str, seg: &str) -> String {
    if path.is_empty() {
        seg.to_string()
    } else {
        format!("{path}.{seg}")
    }
}

fn size_of(model: &Model, ty: &Ty) -> Result<u64, String> {
    Ok(canonical_layout_of(model, ty)?.size)
}

/// Does `ty` flatten under trace dispatch (a
/// `TraceValue` impl applies)? Mirrors trace.rs:
/// primitives, Bits, Option/array/tuple containers of
/// flattening types, ClTrace structs/enums. Tuple
/// arity 2..=4 only (std tuple impls; canonical
/// tuples flatten wider in typed sample, which the
/// table deliberately does not reproduce — describe
/// is the contract).
fn flattenable(model: &Model, ty: &Ty, depth: usize) -> bool {
    if depth > 64 {
        return false;
    }
    match ty {
        Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::Float(_) | Ty::Bits(_) => true,
        // Probe payload: zero-width in FST/KDB (like
        // SV/formal); flattening with no leaves keeps a
        // containing ClTrace struct/array/slot covered
        // instead of opaque-tracing the payload bits.
        Ty::ProbeVal(_) => true,
        Ty::Option(e) => flattenable(model, e, depth + 1),
        Ty::Array(e, _) => flattenable(model, e, depth + 1),
        Ty::Tuple(es) => {
            (2..=4).contains(&es.len())
                && es.iter().all(|e| flattenable(model, e, depth + 1))
        }
        Ty::Struct(name) => model
            .structs
            .get(name)
            .map(|sd| sd.cl_trace)
            .unwrap_or(false),
        Ty::StructInst(name, _, _) => {
            let mangled = ty.key().strip_prefix("s_").unwrap_or("").to_string();
            model
                .structs
                .get(&mangled)
                .or_else(|| model.structs.get(name))
                .map(|sd| sd.cl_trace)
                .unwrap_or(false)
        }
        Ty::Enum(name) => model
            .enums
            .get(name)
            .map(|ed| ed.cl_trace)
            .unwrap_or(false),
        Ty::EnumInst(name, _, _) => model
            .enums
            .get(name)
            .map(|ed| ed.cl_trace)
            .unwrap_or(false),
        _ => false,
    }
}

/// Leaves for one value of `ty` at `path`/`offset`
/// under `conds` (payload-presence conditions from
/// enclosing slots/options/enum variants).
fn leaves_for(
    model: &Model,
    ty: &Ty,
    path: &str,
    offset: u64,
    conds: &Conds,
    depth: usize,
) -> Result<Vec<TraceLeaf>, String> {
    if depth > 64 {
        return Err(format!("trace table depth at `{}`", ty.key()));
    }
    if !flattenable(model, ty, 0) {
        // Opaque fallback: one leaf, raw memory image.
        let size = size_of(model, ty)?;
        return Ok(vec![leaf(path, (size * 8) as u32, 0, offset, size, 1, conds)]);
    }
    match ty {
        Ty::Unit => Ok(Vec::new()),
        Ty::ProbeVal(_) => Ok(Vec::new()),
        Ty::Bool => Ok(vec![leaf(path, 1, 1, offset, 1, 4, conds)]),
        Ty::Int(i) => Ok(vec![leaf(
            path,
            i.bits as u32,
            if i.signed { 2 } else { 0 },
            offset,
            (i.bits / 8) as u64,
            0,
            conds,
        )]),
        Ty::Float(b) => Ok(vec![leaf(path, *b as u32, 0, offset, (*b / 8) as u64, 0, conds)]),
        Ty::Bits(n) => {
            let w = match n {
                ArrayLen::Const(v) => *v as u32,
                ArrayLen::Param(p) => return Err(format!("Bits width parameter `{p}`")),
            };
            // Canonical Bits storage is [u64; 8] LE words.
            Ok(vec![leaf(path, w, 0, offset, 64, 0, conds)])
        }
        Ty::Option(e) => {
            let lay = canonical_layout_of(model, ty)?;
            let some = lay
                .variants
                .iter()
                .find(|v| v.name == "Some")
                .ok_or("Option layout without Some")?;
            let payload_off = offset + some.field_offsets.first().copied().unwrap_or(some.payload_off);
            let mut out = vec![TraceLeaf {
                path: join(path, "valid"),
                width: 1,
                kind: 1,
                enum_names: Vec::new(),
                offset,
                byte_len: 4,
                mode: 2,
                conds: conds.clone(),
                tag_map: vec![0, 1],
                loc: None,
            }];
            // valid leaf: tag index 0/1 == bool. Payload
            // x-fills unless tag == 1.
            let mut c = conds.clone();
            c.push((offset, 1, 2));
            out.extend(leaves_for(model, e, &join(path, "value"), payload_off, &c, depth + 1)?);
            Ok(out)
        }
        Ty::Array(e, n) => {
            let count = match n {
                ArrayLen::Const(v) => *v as u64,
                ArrayLen::Param(p) => return Err(format!("array length parameter `{p}`")),
            };
            let stride = size_of(model, e)?;
            let mut out = Vec::new();
            for i in 0..count {
                out.extend(leaves_for(
                    model,
                    e,
                    &format!("{path}[{i}]"),
                    offset + i * stride,
                    conds,
                    depth + 1,
                )?);
            }
            Ok(out)
        }
        Ty::Tuple(es) => {
            let lay = canonical_layout_of(model, ty)?;
            let mut out = Vec::new();
            for (i, e) in es.iter().enumerate() {
                let off = lay
                    .field_offsets
                    .get(i)
                    .map(|(_, o)| offset + o)
                    .ok_or("tuple layout missing field")?;
                out.extend(leaves_for(model, e, &join(path, &i.to_string()), off, conds, depth + 1)?);
            }
            Ok(out)
        }
        Ty::Struct(_) | Ty::StructInst(_, _, _) => {
            let (sd, fields) = struct_fields(model, ty)?;
            let lay = canonical_layout_of(model, ty)?;
            let mut out = Vec::new();
            for (i, (fname, fty, floc)) in fields.iter().enumerate() {
                // Tuple structs use index segments.
                let seg = if fname.starts_with("__cl_") || fname.chars().all(|c| c.is_ascii_digit()) {
                    i.to_string()
                } else {
                    fname.clone()
                };
                // Positional: tuple-struct field names
                // are empty in the model, and canonical
                // struct offsets are in field order.
                let off = lay
                    .field_offsets
                    .get(i)
                    .map(|(_, o)| offset + o)
                    .ok_or_else(|| format!("struct `{}` layout missing field `{fname}`", sd))?;
                let mut sub = leaves_for(model, fty, &join(path, &seg), off, conds, depth + 1)?;
                stamp_unstamped(&mut sub, floc);
                out.extend(sub);
            }
            Ok(out)
        }
        Ty::Enum(_) | Ty::EnumInst(_, _, _) => {
            let (ed_name, enum_loc, variants) = enum_variants(model, ty)?;
            let lay = canonical_layout_of(model, ty)?;
            let n = variants.len();
            let width = if n <= 1 {
                1
            } else {
                (usize::BITS - (n - 1).leading_zeros()).max(1)
            };
            let mut tag_map = Vec::new();
            for (vname, _) in &variants {
                let vl = lay
                    .variants
                    .iter()
                    .find(|v| &v.name == vname)
                    .ok_or_else(|| format!("enum `{ed_name}` layout missing variant `{vname}`"))?;
                tag_map.push(vl.tag as u32 as i32 as i64);
            }
            let mut out = vec![TraceLeaf {
                path: path.to_string(),
                width,
                kind: 3,
                enum_names: variants.iter().map(|(v, _)| v.clone()).collect(),
                offset,
                byte_len: 4,
                mode: 2,
                conds: conds.clone(),
                tag_map: tag_map.clone(),
                loc: enum_loc.clone(),
            }];
            for (vi, (vname, vfields)) in variants.iter().enumerate() {
                if vfields.is_empty() {
                    continue;
                }
                let vl = lay.variants.iter().find(|v| &v.name == vname).unwrap();
                let mut c = conds.clone();
                c.push((offset, tag_map[vi], 2));
                for (fi, (seg, fty, floc)) in vfields.iter().enumerate() {
                    let off = offset
                        + vl.field_offsets
                            .get(fi)
                            .copied()
                            .ok_or("variant layout missing field")?;
                    let mut sub = leaves_for(
                        model,
                        fty,
                        &join(&join(path, vname), seg),
                        off,
                        &c,
                        depth + 1,
                    )?;
                    stamp_unstamped(&mut sub, floc);
                    out.extend(sub);
                }
            }
            Ok(out)
        }
        _ => Err(format!("trace table uncovered type `{}`", ty.key())),
    }
}

/// Struct name + (field name, substituted type) list
/// for a struct type, mirroring canonical layout's
/// resolution (specialized definition preferred).
fn struct_fields(
    model: &Model,
    ty: &Ty,
) -> Result<(String, Vec<(String, Ty, Option<SrcLoc>)>), String> {
    match ty {
        Ty::Struct(name) => {
            let sd = model
                .structs
                .get(name)
                .ok_or_else(|| format!("unknown struct `{name}`"))?;
            // Generic defaults: canonical layout applies
            // struct_defaults; field types here may still
            // carry parameters, which leaves_for then
            // reports uncovered (honest fallback).
            Ok((
                name.clone(),
                sd.fields
                        .iter()
                        .map(|f| (f.name.clone(), f.ty.clone(), f.loc.clone()))
                        .collect(),
            ))
        }
        Ty::StructInst(name, ts, cs) => {
            let mangled = ty.key().strip_prefix("s_").unwrap_or("").to_string();
            if let Some(sd) = model.structs.get(&mangled).filter(|sd| !sd.is_generic) {
                return Ok((
                    mangled,
                    sd.fields
                        .iter()
                        .map(|f| (f.name.clone(), f.ty.clone(), f.loc.clone()))
                        .collect(),
                ));
            }
            let sd = model
                .structs
                .get(name)
                .ok_or_else(|| format!("unknown struct `{name}`"))?;
            let mut type_map: std::collections::BTreeMap<String, Ty> = Default::default();
            for (p, t) in sd.type_params.iter().zip(ts.iter()) {
                type_map.insert(p.clone(), t.clone());
            }
            let mut const_map: std::collections::BTreeMap<String, i128> = Default::default();
            for (p, c) in sd.const_params.iter().zip(cs.iter()) {
                if let ArrayLen::Const(v) = c {
                    const_map.insert(p.clone(), *v as i128);
                }
            }
            Ok((
                name.clone(),
                sd.fields
                    .iter()
                    .map(|f| {
                        (
                            f.name.clone(),
                            subst_ty(&f.ty, &type_map, &const_map),
                            f.loc.clone(),
                        )
                    })
                    .collect(),
            ))
        }
        _ => Err(format!("not a struct type `{}`", ty.key())),
    }
}

fn subst_ty(
    ty: &Ty,
    type_map: &std::collections::BTreeMap<String, Ty>,
    const_map: &std::collections::BTreeMap<String, i128>,
) -> Ty {
    match ty {
        Ty::Param(n) => type_map.get(n).cloned().unwrap_or_else(|| ty.clone()),
        Ty::Array(e, ArrayLen::Param(p)) => match const_map.get(p) {
            Some(v) => Ty::Array(
                Box::new(subst_ty(e, type_map, const_map)),
                ArrayLen::Const(*v as usize),
            ),
            None => ty.clone(),
        },
        Ty::Bits(ArrayLen::Param(p)) => match const_map.get(p) {
            Some(v) => Ty::Bits(ArrayLen::Const(*v as usize)),
            None => ty.clone(),
        },
        Ty::Option(e) => Ty::Option(Box::new(subst_ty(e, type_map, const_map))),
        Ty::Vec(e) => Ty::Vec(Box::new(subst_ty(e, type_map, const_map))),
        Ty::Array(e, n) => Ty::Array(Box::new(subst_ty(e, type_map, const_map)), n.clone()),
        Ty::Tuple(es) => Ty::Tuple(es.iter().map(|e| subst_ty(e, type_map, const_map)).collect()),
        Ty::Pending(e) => Ty::Pending(Box::new(subst_ty(e, type_map, const_map))),
        Ty::Next(e) => Ty::Next(Box::new(subst_ty(e, type_map, const_map))),
        Ty::Poison(e) => Ty::Poison(Box::new(subst_ty(e, type_map, const_map))),
        Ty::Probe(e) => Ty::Probe(Box::new(subst_ty(e, type_map, const_map))),
        Ty::ProbeState(e) => Ty::ProbeState(Box::new(subst_ty(e, type_map, const_map))),
        Ty::ProbeVal(e) => Ty::ProbeVal(Box::new(subst_ty(e, type_map, const_map))),
        Ty::Box(e) => Ty::Box(Box::new(subst_ty(e, type_map, const_map))),
        Ty::Result(a, b) => Ty::Result(
            Box::new(subst_ty(a, type_map, const_map)),
            Box::new(subst_ty(b, type_map, const_map)),
        ),
        _ => ty.clone(),
    }
}

/// Enum name + variants with (segment, type) fields,
/// substituted for instantiations.
fn enum_variants(
    model: &Model,
    ty: &Ty,
) -> Result<
    (
        String,
        Option<SrcLoc>,
        Vec<(String, Vec<(String, Ty, Option<SrcLoc>)>)>,
    ),
    String,
> {
    let (name, ts): (&str, &[Ty]) = match ty {
        Ty::Enum(n) => (n, &[]),
        Ty::EnumInst(n, ts, _) => (n, ts),
        _ => return Err(format!("not an enum type `{}`", ty.key())),
    };
    let ed = model
        .enums
        .get(name)
        .ok_or_else(|| format!("unknown enum `{name}`"))?;
    let mut type_map: std::collections::BTreeMap<String, Ty> = Default::default();
    for (p, t) in ed.type_params.iter().zip(ts.iter()) {
        type_map.insert(p.clone(), t.clone());
    }
    let const_map: std::collections::BTreeMap<String, i128> = Default::default();
    let mut out = Vec::new();
    for v in &ed.variants {
        let fields = ed.variant_fields.get(v).cloned().unwrap_or_default();
        let named = ed.variant_named.get(v).copied().unwrap_or(false);
        let names = ed.variant_field_names.get(v).cloned().unwrap_or_default();
        let field_locs = ed.variant_field_locs.get(v).cloned().unwrap_or_default();
        let vfields: Vec<(String, Ty, Option<SrcLoc>)> = fields
            .iter()
            .enumerate()
            .map(|(i, fty)| {
                let seg = if named {
                    names.get(i).cloned().unwrap_or_else(|| i.to_string())
                } else {
                    i.to_string()
                };
                (
                    seg,
                    subst_ty(fty, &type_map, &const_map),
                    field_locs.get(i).cloned().flatten(),
                )
            })
            .collect();
        out.push((v.clone(), vfields));
    }
    Ok((name.to_string(), ed.loc.clone(), out))
}

/// Slot leaves for one field element (derive
/// `slot_describe`/`slot_sample`): pending/next/
/// poison wrappers around the payload leaves.
fn slot_leaves(
    model: &Model,
    class: FieldClass,
    ty: &Ty,
    path: &str,
) -> Result<Vec<TraceLeaf>, String> {
    match (class, ty) {
        // Batch element (array/vec of batches): len
        // leaf + per-entry leaves x-filled past the
        // written count (cond kind 3).
        (FieldClass::Pending, Ty::PendingBatch(elem, cap)) => {
            let cap = match cap {
                ArrayLen::Const(v) => *v as u64,
                ArrayLen::Param(p) => {
                    return Err(format!("PendingBatch capacity parameter `{p}`"))
                }
            };
            let lay = canonical_layout_of(model, ty)?;
            let len_off = lay
                .field_offsets
                .iter()
                .find(|(n, _)| n == "len")
                .map(|(_, o)| *o)
                .ok_or("batch layout missing len")?;
            let written_off = lay
                .field_offsets
                .iter()
                .find(|(n, _)| n == "written")
                .map(|(_, o)| *o)
                .ok_or("batch layout missing written")?;
            let len_width = (64 - cap.leading_zeros()).max(1);
            let mut out = vec![leaf(
                &join(path, "len"),
                len_width,
                0,
                len_off,
                8,
                0,
                &Vec::new(),
            )];
            let stride = size_of(model, elem)?;
            for i in 0..cap {
                let conds = vec![(written_off, i as i64, 3u8)];
                let entry = leaves_for(
                    model,
                    elem,
                    &format!("{path}.entries[{i}]"),
                    i * stride,
                    &conds,
                    0,
                )?;
                out.extend(entry);
            }
            Ok(out)
        }
        (FieldClass::Pending, Ty::Pending(e)) => {
            let esize = size_of(model, e)?;
            let mut out = vec![
                leaf(&join(path, "valid"), 1, 1, esize, 1, 3, &Vec::new()),
                leaf(&join(path, "consumed"), 1, 1, esize + 1, 1, 3, &Vec::new()),
            ];
            let conds = vec![(esize, 2, 1u8)];
            out.extend(leaves_for(model, e, &join(path, "payload"), 0, &conds, 0)?);
            Ok(out)
        }
        (FieldClass::Next, Ty::Next(e)) => {
            let esize = size_of(model, e)?;
            let mut out = vec![leaf(&join(path, "valid"), 1, 1, esize, 1, 3, &Vec::new())];
            let conds = vec![(esize, 2, 1u8)];
            out.extend(leaves_for(model, e, &join(path, "value"), 0, &conds, 0)?);
            Ok(out)
        }
        (_, Ty::Poison(e)) => {
            let esize = size_of(model, e)?;
            let mut out = vec![leaf(&join(path, "init"), 1, 1, esize, 1, 4, &Vec::new())];
            let conds = vec![(esize, 0, 1u8)];
            out.extend(leaves_for(model, e, &join(path, "value"), 0, &conds, 0)?);
            Ok(out)
        }
        _ => leaves_for(model, ty, path, 0, &Vec::new(), 0),
    }
}

fn class_str(class: FieldClass) -> &'static str {
    match class {
        FieldClass::State => "state",
        FieldClass::Pending => "pending",
        FieldClass::Next => "next",
        FieldClass::Caller => "caller",
        FieldClass::Probe => "probe",
        FieldClass::Ghost => "ghost",
        FieldClass::Plain => "plain",
    }
}

fn ty_contains_comp_handle(ty: &Ty) -> bool {
    match ty {
        Ty::CompHandle(_) => true,
        Ty::Array(e, _) | Ty::Vec(e) | Ty::Option(e) | Ty::Box(e) => {
            ty_contains_comp_handle(e)
        }
        Ty::Tuple(es) => es.iter().any(ty_contains_comp_handle),
        _ => false,
    }
}

/// Trace sections for one component, or Err(reason)
/// when any traced field is uncovered (the caller
/// then emits an empty table).
pub fn comp_trace_sections(
    model: &Model,
    comp: &ComponentDef,
    field_offset: &dyn Fn(&str) -> u64,
) -> Result<Vec<TraceSection>, String> {
    // Sample offsets are canonical-layout values; a
    // non-migrated component's typed layout may differ,
    // so its table would read the wrong bytes.
    let comp_ty = Ty::Struct(comp.name.clone());
    if !canonical_layout_of(model, &comp_ty)?.migrated {
        return Err(format!("component `{}` layout not migrated", comp.name));
    }
    let mut sections = Vec::new();
    for f in &comp.fields {
        let section_start = sections.len();
        if matches!(f.class, FieldClass::Caller | FieldClass::Probe | FieldClass::Ghost) {
            continue;
        }
        if f.class == FieldClass::Plain && ty_contains_comp_handle(&f.ty) {
            continue;
        }
        let base = field_offset(&f.name);
        if base == u64::MAX {
            return Err(format!("field `{}` has no canonical offset", f.name));
        }
        match &f.ty {
            Ty::Vec(elem) => {
                let stride = size_of(model, elem)?;
                sections.push(TraceSection {
                    name: f.name.clone(),
                    class: class_str(f.class),
                    repeat_kind: 2,
                    base_offset: base,
                    aux_offset: 0,
                    repeats: vec![(u64::MAX, stride)],
                    leaves: slot_leaves(model, f.class, elem, &format!("{}[{{0}}]", f.name))?,
                });
            }
            Ty::Array(elem, n)
                if matches!(f.class, FieldClass::Pending | FieldClass::Next)
                    || matches!(&**elem, Ty::Poison(_)) =>
            {
                let count = match n {
                    ArrayLen::Const(v) => *v as u64,
                    ArrayLen::Param(p) => {
                        return Err(format!("array length parameter `{p}`"))
                    }
                };
                let stride = size_of(model, elem)?;
                sections.push(TraceSection {
                    name: f.name.clone(),
                    class: class_str(f.class),
                    repeat_kind: 1,
                    base_offset: base,
                    aux_offset: 0,
                    repeats: vec![(count, stride)],
                    leaves: slot_leaves(model, f.class, elem, &format!("{}[{{0}}]", f.name))?,
                });
            }
            Ty::PendingBatch(elem, cap) if f.class == FieldClass::Pending => {
                let cap = match cap {
                    ArrayLen::Const(v) => *v as u64,
                    ArrayLen::Param(p) => {
                        return Err(format!("PendingBatch capacity parameter `{p}`"))
                    }
                };
                let lay = canonical_layout_of(model, &f.ty)?;
                let len_off = lay
                    .field_offsets
                    .iter()
                    .find(|(n, _)| n == "len")
                    .map(|(_, o)| base + o)
                    .ok_or("batch layout missing len")?;
                let written_off = lay
                    .field_offsets
                    .iter()
                    .find(|(n, _)| n == "written")
                    .map(|(_, o)| base + o)
                    .ok_or("batch layout missing written")?;
                let len_width = (64 - cap.leading_zeros()).max(1);
                sections.push(TraceSection {
                    name: f.name.clone(),
                    class: class_str(f.class),
                    repeat_kind: 0,
                    base_offset: base,
                    aux_offset: 0,
                    repeats: Vec::new(),
                    leaves: vec![leaf(
                        &join(&f.name, "len"),
                        len_width,
                        0,
                        len_off - base,
                        8,
                        0,
                        &Vec::new(),
                    )],
                });
                let stride = size_of(model, elem)?;
                sections.push(TraceSection {
                    name: f.name.clone(),
                    class: class_str(f.class),
                    repeat_kind: 3,
                    base_offset: base,
                    aux_offset: written_off,
                    repeats: vec![(cap, stride)],
                    leaves: leaves_for(
                        model,
                        elem,
                        &format!("{}.entries[{{0}}]", f.name),
                        0,
                        &Vec::new(),
                        0,
                    )?,
                });
            }
            Ty::Array(_, _) if flattenable(model, &f.ty, 0) => {
                // Whole-array dispatch with repeat
                // dimensions for nested arrays, so a
                // [[[slot; A]; B]; C] state field is one
                // compact section, not A*B*C leaf rows.
                let mut repeats = Vec::new();
                let mut elem = &f.ty;
                let mut path = f.name.clone();
                while let Ty::Array(e, n) = elem {
                    let count = match n {
                        ArrayLen::Const(v) => *v as u64,
                        ArrayLen::Param(p) => {
                            return Err(format!("array length parameter `{p}`"))
                        }
                    };
                    repeats.push((count, size_of(model, e)?));
                    path = format!("{path}[{{{}}}]", repeats.len() - 1);
                    elem = e;
                }
                sections.push(TraceSection {
                    name: f.name.clone(),
                    class: class_str(f.class),
                    repeat_kind: 1,
                    base_offset: base,
                    aux_offset: 0,
                    repeats,
                    leaves: slot_leaves(model, f.class, elem, &path)?,
                });
            }
            _ => {
                sections.push(TraceSection {
                    name: f.name.clone(),
                    class: class_str(f.class),
                    repeat_kind: 0,
                    base_offset: base,
                    aux_offset: 0,
                    repeats: Vec::new(),
                    leaves: slot_leaves(model, f.class, &f.ty, &f.name)?,
                });
            }
        }
        for sec in &mut sections[section_start..] {
            stamp_unstamped(&mut sec.leaves, &f.loc);
        }
    }
    Ok(sections)
}

/// Method argument leaves: path under the method
/// scope (`<arg>.…`), offsets relative to the
/// argument tuple (single arg: the value itself;
/// multiple: ClTupleN declaration order).
pub fn method_arg_leaves(
    model: &Model,
    args: &[(String, Ty)],
    arg_locs: &[Option<SrcLoc>],
    family: bool,
) -> Result<Vec<TraceLeaf>, String> {
    // Family methods: the first argument is the
    // instance index, not part of the caller arg
    // tuple or its trace leaves.
    let (args, arg_locs) = if family && !args.is_empty() {
        (&args[1..], &arg_locs[1.min(arg_locs.len())..])
    } else {
        (args, arg_locs)
    };
    for (_, ty) in args {
        if !canonical_layout_of(model, ty)?.migrated {
            return Err(format!("arg type `{}` layout not migrated", ty.key()));
        }
    }
    let mut out = Vec::new();
    if args.len() == 1 {
        let (name, ty) = &args[0];
        let mut sub = leaves_for(model, ty, name, 0, &Vec::new(), 0)?;
        stamp_unstamped(&mut sub, &arg_locs.first().cloned().flatten());
        out.extend(sub);
        return Ok(out);
    }
    let tuple = Ty::Tuple(args.iter().map(|(_, t)| t.clone()).collect());
    let lay = canonical_layout_of(model, &tuple)?;
    for (i, (name, ty)) in args.iter().enumerate() {
        let off = lay
            .field_offsets
            .get(i)
            .map(|(_, o)| *o)
            .ok_or("arg tuple layout missing field")?;
        let mut sub = leaves_for(model, ty, name, off, &Vec::new(), 0)?;
        stamp_unstamped(&mut sub, &arg_locs.get(i).cloned().flatten());
        out.extend(sub);
    }
    Ok(out)
}

/// Method return / latency response leaves: path
/// under `ret` / `resp`, offsets relative to the
/// value. Unit returns no leaves.
pub fn method_ret_leaves(
    model: &Model,
    ret: &Ty,
    seg: &str,
    loc: &Option<SrcLoc>,
) -> Result<Vec<TraceLeaf>, String> {
    if !canonical_layout_of(model, ret)?.migrated {
        return Err(format!("ret type `{}` layout not migrated", ret.key()));
    }
    if matches!(ret, Ty::Unit) {
        return Ok(Vec::new());
    }
    let mut out = leaves_for(model, ret, seg, 0, &Vec::new(), 0)?;
    stamp_unstamped(&mut out, loc);
    Ok(out)
}

/// Stub source for one leaf table slice.
pub fn leaves_source(leaves: &[TraceLeaf]) -> String {
    let rows: Vec<String> = leaves
        .iter()
        .map(|l| {
            let names: Vec<String> = l.enum_names.iter().map(|n| format!("{n:?}")).collect();
            let conds: Vec<String> = l
                .conds
                .iter()
                .map(|(o, v, k)| format!("({o}, {v}, {k})"))
                .collect();
            let tags: Vec<String> = l.tag_map.iter().map(|t| t.to_string()).collect();
            let (loc_file, loc_line) = match &l.loc {
                Some(loc) => (loc.file.clone(), loc.line),
                None => (String::new(), 0),
            };
            format!(
                "::ratchet::RawTraceLeaf {{ path: {:?}, width: {}, kind: {}, enum_names: &[{}], offset: {}, byte_len: {}, mode: {}, conds: &[{}], tag_map: &[{}], loc_file: {:?}, loc_line: {} }}",
                l.path,
                l.width,
                l.kind,
                names.join(", "),
                l.offset,
                l.byte_len,
                l.mode,
                conds.join(", "),
                tags.join(", "),
                loc_file,
                loc_line,
            )
        })
        .collect();
    format!("&[{}]", rows.join(", "))
}

/// Stub source for the section table slice.
pub fn sections_source(sections: &[TraceSection]) -> String {
    let rows: Vec<String> = sections
        .iter()
        .map(|s| {
            let repeats: Vec<String> = s
                .repeats
                .iter()
                .map(|(c, st)| {
                    format!("::ratchet::RawTraceRepeat {{ count: {c}, stride: {st} }}")
                })
                .collect();
            format!(
                "::ratchet::RawTraceField {{ name: {:?}, class: {:?}, repeat_kind: {}, base_offset: {}, aux_offset: {}, repeats: &[{}], leaves: {} }}",
                s.name,
                s.class,
                s.repeat_kind,
                s.base_offset,
                s.aux_offset,
                repeats.join(", "),
                leaves_source(&s.leaves),
            )
        })
        .collect();
    rows.join(", ")
}
