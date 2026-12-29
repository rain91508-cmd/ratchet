//! CLIF -> WebAssembly translator (emit-wasm prototype).
//!
//! The frontend lowering is unchanged: at each
//! `define_function` site (action, helper, closure/inner
//! fn) the finalized CLIF is captured instead of being
//! defined into a per-entry ObjectModule, and this module
//! translates the captured functions into one wasm module.
//!
//! Design:
//! - Control flow: dispatch loop. Each CLIF block is one
//!   arm of a `br_table` on a `pc` local inside a `loop`;
//!   block parameters are parallel copies through temp
//!   locals. No structured-CF reconstruction.
//! - Values: CLIF integers i8..i64 are wasm i64 internally,
//!   kept canonical (zero-extended to their width; signed
//!   ops sign-extend first). i128 is a pair of i64 locals
//!   (lo, hi). f32/f64 are native. Pointers are i64
//!   internally and wrapped with `i32.wrap_i64` at
//!   load/store/call_indirect boundaries.
//! - Exports: a wrapper per exported function converts
//!   i32 <-> i64 (pointer/fault ABI:
//!   `__cl_<Comp>_<action>(self,args...,out,desc) -> i32`).
//!   Shim imports keep i64 for CLIF i64 parameters, because
//!   shims take both pointers and scalar i64s (i128 lo/hi
//!   pairs, lengths); the host converts pointer BigInts.
//!   Narrow integer shim params/returns are i32.
//! - Imports: `env.memory` plus one `env.<name>` function
//!   per unresolved extern (caller/pending/vec/string/
//!   fault shims, exactly the native extern set).
//! - Data: string literals and the fault table
//!   (u32 count; per fault i32 code, u32 len, msg bytes)
//!   are active data segments from `DATA_BASE`;
//!   `__cl_data_end`, `__cl_fault_table(+_len)` globals
//!   tell the host where they are. Layout descriptor
//!   values are host-supplied (the sidecar JSON lists the
//!   layout keys in descriptor index order), matching the
//!   native `__CL_LAYOUTS` arrangement.
//! - Stack: explicit frames in linear memory under the
//!   exported mutable `__cl_sp` global (init
//!   `STACK_TOP`; host may relocate before calling).
//!   Frame size is the full stack-slot size: locals are
//!   256-byte-stride slots, and a large struct/array
//!   local accessed through its base `stack_addr` (field
//!   / element offsets computed from it) extends past
//!   base+256, so a used-extent frame lets a callee
//!   spill into the caller's low locals (batch 12b:
//!   Nova build wiring). `stack_addr` is
//!   frame_base + offset.
//! - `func_addr` yields the wasm function index; the
//!   exported `__cl_table` holds every function (imports
//!   first) at its index, so `call_indirect` and host
//!   callbacks share one numbering.
//! - Honest fallback: a function using an unsupported
//!   op/type is not translated; it becomes a shim import
//!   (re-exported under its name when it was an export)
//!   and is counted/reported in the sidecar.

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{
    types, Block, ExternalName, Function, GlobalValueData, InstructionData, Opcode, Type, Value,
};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub const DATA_BASE: u32 = 1024;
pub const STACK_TOP: u32 = 1 << 20;

// ---- capture registry -----------------------------------

pub struct CapturedFn {
    /// Job group (one compile_one_* entry); local names
    /// (closures/inner fns) are unique only within a group.
    pub group: u64,
    pub name: String,
    pub local_ids: Vec<u32>,
    pub func: Function,
    pub id_names: Vec<(u32, String)>,
    pub extern_sigs: Vec<(String, (Vec<Type>, Vec<Type>))>,
    pub data_decls: Vec<(u32, String, Vec<u8>)>,
}

thread_local! {
    static CAPTURE: RefCell<Option<(u64, Vec<CapturedFn>)>> = const { RefCell::new(None) };
}

pub fn capture_active() -> bool {
    CAPTURE.with(|c| c.borrow().is_some())
}
pub fn capture_begin() {
    CAPTURE.with(|c| *c.borrow_mut() = Some((0, Vec::new())));
}
pub fn capture_job_begin() {
    CAPTURE.with(|c| {
        if let Some((g, _)) = &mut *c.borrow_mut() {
            *g += 1;
        }
    });
}
pub fn capture_len() -> usize {
    CAPTURE.with(|c| c.borrow().as_ref().map(|(_, v)| v.len()).unwrap_or(0))
}
pub fn capture_truncate(n: usize) {
    CAPTURE.with(|c| {
        if let Some((_, v)) = &mut *c.borrow_mut() {
            v.truncate(n);
        }
    });
}
pub fn push_captured(mut f: CapturedFn) {
    CAPTURE.with(|c| {
        if let Some((g, v)) = &mut *c.borrow_mut() {
            f.group = *g;
            v.push(f);
        }
    });
}
pub fn capture_end() -> Vec<CapturedFn> {
    CAPTURE.with(|c| c.borrow_mut().take().map(|(_, v)| v).unwrap_or_default())
}

fn is_local_name(name: &str) -> bool {
    name.starts_with("__cl_closure_") || name.starts_with("__cl_inner_")
}

// ---- wasm encoding helpers ------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum WT {
    I32,
    I64,
    F32,
    F64,
}
impl WT {
    fn byte(self) -> u8 {
        match self {
            WT::I32 => 0x7f,
            WT::I64 => 0x7e,
            WT::F32 => 0x7d,
            WT::F64 => 0x7c,
        }
    }
    fn name(self) -> &'static str {
        match self {
            WT::I32 => "i32",
            WT::I64 => "i64",
            WT::F32 => "f32",
            WT::F64 => "f64",
        }
    }
}

fn uleb(out: &mut Vec<u8>, mut v: u64) {
    loop {
        let b = (v & 0x7f) as u8;
        v >>= 7;
        if v == 0 {
            out.push(b);
            return;
        }
        out.push(b | 0x80);
    }
}
fn sleb(out: &mut Vec<u8>, mut v: i64) {
    loop {
        let b = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && b & 0x40 == 0) || (v == -1 && b & 0x40 != 0);
        if done {
            out.push(b);
            return;
        }
        out.push(b | 0x80);
    }
}
fn section(out: &mut Vec<u8>, id: u8, body: &[u8]) {
    out.push(id);
    uleb(out, body.len() as u64);
    out.extend_from_slice(body);
}
fn wname(out: &mut Vec<u8>, s: &str) {
    uleb(out, s.len() as u64);
    out.extend_from_slice(s.as_bytes());
}

// ---- type mapping ---------------------------------------

/// Internal wasm types for a CLIF type (i128 = pair).
fn internal_tys(t: Type) -> Result<Vec<WT>, String> {
    Ok(match t {
        types::I8 | types::I16 | types::I32 | types::I64 => vec![WT::I64],
        types::I128 => vec![WT::I64, WT::I64],
        types::F32 => vec![WT::F32],
        types::F64 => vec![WT::F64],
        _ => return Err(format!("unsupported CLIF type {t}")),
    })
}
/// Shim-import wasm types: i64 stays i64 (pointers and
/// scalar i64s share the CLIF type), narrow ints are i32.
fn import_tys(t: Type) -> Result<Vec<WT>, String> {
    Ok(match t {
        types::I8 | types::I16 | types::I32 => vec![WT::I32],
        types::I64 => vec![WT::I64],
        types::I128 => vec![WT::I64, WT::I64],
        types::F32 => vec![WT::F32],
        types::F64 => vec![WT::F64],
        _ => return Err(format!("unsupported CLIF type {t}")),
    })
}
/// Export-wrapper wasm types: i64 (pointer) becomes i32.
fn export_tys(t: Type) -> Result<Vec<WT>, String> {
    Ok(match t {
        types::I8 | types::I16 | types::I32 | types::I64 => vec![WT::I32],
        types::I128 => vec![WT::I64, WT::I64],
        types::F32 => vec![WT::F32],
        types::F64 => vec![WT::F64],
        _ => return Err(format!("unsupported CLIF type {t}")),
    })
}
fn sig_tys(
    params: &[Type],
    returns: &[Type],
    map: fn(Type) -> Result<Vec<WT>, String>,
) -> Result<(Vec<WT>, Vec<WT>), String> {
    let mut p = Vec::new();
    for t in params {
        p.extend(map(*t)?);
    }
    let mut r = Vec::new();
    for t in returns {
        r.extend(map(*t)?);
    }
    Ok((p, r))
}
fn mask(w: u32) -> i64 {
    if w >= 64 {
        -1
    } else {
        ((1u128 << w) - 1) as i64
    }
}

// ---- module assembly ------------------------------------

pub struct WasmReport {
    pub bytes: Vec<u8>,
    pub defined: Vec<String>,
    pub exports: Vec<String>,
    /// (name, params, returns, is_fallback_import) per export;
    /// types are the internal CLIF-mapped types (i64 pointer),
    /// matching the native object ABI. Defined exports are
    /// reached through an i32-pointer wasm wrapper; fallback
    /// exports re-export the import directly (i64 params).
    pub export_sigs: Vec<(String, Vec<String>, Vec<String>, bool)>,
    pub imports: Vec<(String, Vec<String>, Vec<String>)>,
    pub fallbacks: Vec<(String, String)>,
    pub data_end: u32,
    pub fault_table: u32,
    pub fault_table_len: u32,
    pub op_histogram: BTreeMap<String, usize>,
}

struct FuncSlot {
    /// Display/export name (unique).
    name: String,
    params: Vec<Type>,
    returns: Vec<Type>,
    kind: SlotKind,
}
enum SlotKind {
    Import,
    Defined(usize), // index into captured (deduped)
    Wrapper,
}

pub fn translate(
    captured_in: Vec<CapturedFn>,
    faults: &[(i32, String)],
) -> Result<WasmReport, String> {
    // Dedupe stack-retry re-captures: last wins per
    // (group, local name) and per export name.
    let mut captured: Vec<CapturedFn> = Vec::new();
    for f in captured_in {
        if let Some(pos) = captured.iter().position(|g: &CapturedFn| {
            g.name == f.name && (g.group == f.group || !is_local_name(&f.name))
        }) {
            captured.remove(pos);
        }
        captured.push(f);
    }
    // Data allocation: per (group, data name).
    let mut data_addr: HashMap<(u64, String), u32> = HashMap::new();
    let mut data_segments: Vec<(u32, Vec<u8>)> = Vec::new();
    let mut next_data = DATA_BASE;
    let mut alloc_data = |bytes: &[u8]| -> u32 {
        let addr = (next_data + 7) & !7;
        next_data = addr + bytes.len() as u32;
        data_segments.push((addr, bytes.to_vec()));
        addr
    };
    for f in &captured {
        for (_, name, bytes) in &f.data_decls {
            let key = (f.group, name.clone());
            if !data_addr.contains_key(&key) {
                let a = alloc_data(bytes);
                data_addr.insert(key, a);
            }
        }
    }
    // Fault table data segment.
    let mut ft = Vec::new();
    let mut seen_faults: BTreeSet<i32> = BTreeSet::new();
    let mut fault_entries: Vec<&(i32, String)> = Vec::new();
    for e in faults {
        if seen_faults.insert(e.0) {
            fault_entries.push(e);
        }
    }
    ft.extend_from_slice(&(fault_entries.len() as u32).to_le_bytes());
    for (code, msg) in &fault_entries {
        ft.extend_from_slice(&code.to_le_bytes());
        ft.extend_from_slice(&(msg.len() as u32).to_le_bytes());
        ft.extend_from_slice(msg.as_bytes());
    }
    let fault_table_len = ft.len() as u32;
    let fault_table = alloc_data(&ft);
    let data_end = next_data;

    // Defined slots first (so references resolve), imports
    // discovered while translating. Two passes: translate
    // with a resolver that records needed imports; a
    // function that fails becomes a fallback import, which
    // can change other functions' call targets from defined
    // to import (same name/signature, different index), so
    // iterate translation until the fallback set is stable.
    let mut fallbacks: BTreeMap<String, String> = BTreeMap::new();
    let mut op_histogram: BTreeMap<String, usize> = BTreeMap::new();
    let (slots, bodies, import_names, extra_types) = loop {
        // Slot order: imports (sorted), defined internal,
        // wrappers. But import set depends on translation;
        // first collect candidate imports from extern sigs
        // of all non-fallback functions plus fallback names.
        let defined_names: BTreeSet<&str> = captured
            .iter()
            .filter(|f| !fallbacks.contains_key(&slot_key(f)))
            .map(|f| f.name.as_str())
            .collect();
        let mut imports: BTreeMap<String, (Vec<Type>, Vec<Type>)> = BTreeMap::new();
        let mut sig_conflict: BTreeSet<String> = BTreeSet::new();
        for f in &captured {
            if fallbacks.contains_key(&slot_key(f)) {
                continue;
            }
            for (name, sig) in &f.extern_sigs {
                if defined_names.contains(name.as_str()) && !is_local_name(name) {
                    continue;
                }
                match imports.get(name) {
                    Some(prev) if prev != sig => {
                        sig_conflict.insert(name.clone());
                    }
                    _ => {
                        imports.insert(name.clone(), sig.clone());
                    }
                }
            }
        }
        // Fallback exports become imports under their name.
        for f in &captured {
            if fallbacks.contains_key(&slot_key(f)) && !is_local_name(&f.name) {
                let sig = (
                    f.func
                        .signature
                        .params
                        .iter()
                        .map(|p| p.value_type)
                        .collect(),
                    f.func
                        .signature
                        .returns
                        .iter()
                        .map(|p| p.value_type)
                        .collect(),
                );
                imports.entry(f.name.clone()).or_insert(sig);
            }
        }
        // Build slots.
        let mut slots: Vec<FuncSlot> = Vec::new();
        let mut import_index: HashMap<String, u32> = HashMap::new();
        for (name, (p, r)) in &imports {
            import_index.insert(name.clone(), slots.len() as u32);
            slots.push(FuncSlot {
                name: name.clone(),
                params: p.clone(),
                returns: r.clone(),
                kind: SlotKind::Import,
            });
        }
        let mut defined_index: HashMap<String, u32> = HashMap::new(); // slot_key -> slot
        for (i, f) in captured.iter().enumerate() {
            if fallbacks.contains_key(&slot_key(f)) {
                continue;
            }
            defined_index.insert(slot_key(f), slots.len() as u32);
            slots.push(FuncSlot {
                name: slot_key(f),
                params: f
                    .func
                    .signature
                    .params
                    .iter()
                    .map(|p| p.value_type)
                    .collect(),
                returns: f
                    .func
                    .signature
                    .returns
                    .iter()
                    .map(|p| p.value_type)
                    .collect(),
                kind: SlotKind::Defined(i),
            });
        }
        // Type indices: slot types (same dedupe as
        // encode_module) followed by call_indirect sigs.
        let (mut type_list, _slot_type) = slot_types(&slots)?;
        let mut indirect_types: HashMap<(Vec<WT>, Vec<WT>), u32> = HashMap::new();
        for f in &captured {
            for b in f.func.layout.blocks() {
                for inst in f.func.layout.block_insts(b) {
                    if let InstructionData::CallIndirect { sig_ref, .. } = f.func.dfg.insts[inst] {
                        let sig = &f.func.dfg.signatures[sig_ref];
                        let key = sig_tys(
                            &sig.params.iter().map(|p| p.value_type).collect::<Vec<_>>(),
                            &sig.returns.iter().map(|p| p.value_type).collect::<Vec<_>>(),
                            internal_tys,
                        )?;
                        if !indirect_types.contains_key(&key) {
                            let idx = match type_list.iter().position(|t| *t == key) {
                                Some(i) => i as u32,
                                None => {
                                    type_list.push(key.clone());
                                    type_list.len() as u32 - 1
                                }
                            };
                            indirect_types.insert(key, idx);
                        }
                    }
                }
            }
        }
        // Translate defined bodies.
        let mut bodies: Vec<Option<Vec<u8>>> = vec![None; slots.len()];
        let mut new_fallbacks: Vec<(String, String)> = Vec::new();
        for (si, slot) in slots.iter().enumerate() {
            let SlotKind::Defined(ci) = slot.kind else {
                continue;
            };
            let f = &captured[ci];
            let ctx = Ctx {
                defined_index: &defined_index,
                import_index: &import_index,
                sig_conflict: &sig_conflict,
                data_addr: &data_addr,
                slots: &slots,
                indirect_types: &indirect_types,
            };
            match translate_fn(f, &ctx, &mut op_histogram) {
                Ok(body) => bodies[si] = Some(body),
                Err(e) => new_fallbacks.push((slot_key(f), e)),
            }
        }
        if new_fallbacks.is_empty() {
            let import_names: Vec<String> = imports.keys().cloned().collect();
            break (slots, bodies, import_names, type_list);
        }
        for (k, e) in new_fallbacks {
            fallbacks.insert(k, e);
        }
        op_histogram.clear();
    };

    // Wrappers for defined exports.
    let mut slots = slots;
    let mut bodies = bodies;
    let mut exports: Vec<(String, u32)> = Vec::new();
    let n_imports = import_names.len();
    for si in 0..slots.len() {
        if matches!(slots[si].kind, SlotKind::Defined(_)) && !is_local_name(&slots[si].name) {
            let name = slots[si].name.clone();
            let (p, r) = (slots[si].params.clone(), slots[si].returns.clone());
            let body = wrapper_body(si as u32, &p, &r)?;
            exports.push((name.clone(), slots.len() as u32));
            slots.push(FuncSlot {
                name,
                params: p,
                returns: r,
                kind: SlotKind::Wrapper,
            });
            bodies.push(Some(body));
        }
    }
    // Fallback exports: re-export the import.
    for (i, name) in import_names.iter().enumerate() {
        if captured
            .iter()
            .any(|f| &f.name == name && fallbacks.contains_key(&slot_key(f)))
        {
            exports.push((name.clone(), i as u32));
        }
    }
    exports.sort();
    exports.dedup();

    let bytes = encode_module(
        &slots,
        &bodies,
        &exports,
        &data_segments,
        data_end,
        fault_table,
        fault_table_len,
        &extra_types,
    )?;
    let defined: Vec<String> = slots
        .iter()
        .filter(|s| matches!(s.kind, SlotKind::Defined(_)))
        .map(|s| s.name.clone())
        .collect();
    let imports_report = slots[..n_imports]
        .iter()
        .map(|s| {
            let (p, r) = sig_tys(&s.params, &s.returns, import_tys).unwrap_or_default();
            (
                s.name.clone(),
                p.iter().map(|t| t.name().to_string()).collect(),
                r.iter().map(|t| t.name().to_string()).collect(),
            )
        })
        .collect();
    let export_sigs = exports
        .iter()
        .map(|(n, idx)| {
            let slot = &slots[*idx as usize];
            let (p, r) = sig_tys(&slot.params, &slot.returns, import_tys)
                .unwrap_or_default();
            (
                n.clone(),
                p.iter().map(|t| t.name().to_string()).collect(),
                r.iter().map(|t| t.name().to_string()).collect(),
                matches!(slot.kind, SlotKind::Import),
            )
        })
        .collect();
    Ok(WasmReport {
        bytes,
        defined,
        exports: exports.iter().map(|(n, _)| n.clone()).collect(),
        export_sigs,
        imports: imports_report,
        fallbacks: fallbacks
            .into_iter()
            .map(|(k, e)| (k.split('#').next().unwrap_or(&k).to_string(), e))
            .collect(),
        data_end,
        fault_table,
        fault_table_len,
        op_histogram,
    })
}

fn slot_key(f: &CapturedFn) -> String {
    if is_local_name(&f.name) {
        format!("{}#{}", f.name, f.group)
    } else {
        f.name.clone()
    }
}

struct Ctx<'a> {
    defined_index: &'a HashMap<String, u32>,
    import_index: &'a HashMap<String, u32>,
    sig_conflict: &'a BTreeSet<String>,
    data_addr: &'a HashMap<(u64, String), u32>,
    slots: &'a [FuncSlot],
    indirect_types: &'a HashMap<(Vec<WT>, Vec<WT>), u32>,
}

impl Ctx<'_> {
    /// Resolve a call/func_addr target in `f` by CLIF id.
    /// Returns (slot index, is_import).
    fn resolve(&self, f: &CapturedFn, id: u32) -> Result<(u32, bool), String> {
        let name = f
            .id_names
            .iter()
            .find(|(i, _)| *i == id)
            .map(|(_, n)| n.clone())
            .ok_or_else(|| format!("unknown function id {id}"))?;
        if f.local_ids.contains(&id) {
            let key = if is_local_name(&name) {
                format!("{name}#{}", f.group)
            } else {
                name.clone()
            };
            if let Some(i) = self.defined_index.get(&key) {
                return Ok((*i, false));
            }
            // Local fn fell back: it has no import name of
            // its own; the caller must fall back too.
            return Err(format!("local function {name} fell back"));
        }
        if let Some(i) = self.defined_index.get(&name) {
            return Ok((*i, false));
        }
        if self.sig_conflict.contains(&name) {
            return Err(format!("conflicting shim signatures for {name}"));
        }
        if let Some(i) = self.import_index.get(&name) {
            return Ok((*i, true));
        }
        Err(format!("unresolved function {name}"))
    }
}

// ---- module encoding ------------------------------------

fn slot_types(slots: &[FuncSlot]) -> Result<(Vec<(Vec<WT>, Vec<WT>)>, Vec<u32>), String> {
    let mut types: Vec<(Vec<WT>, Vec<WT>)> = Vec::new();
    let mut slot_type: Vec<u32> = Vec::new();
    for s in slots {
        let map = match s.kind {
            SlotKind::Import => import_tys,
            SlotKind::Defined(_) => internal_tys,
            SlotKind::Wrapper => export_tys,
        };
        let sig = sig_tys(&s.params, &s.returns, map)?;
        let idx = match types.iter().position(|t| *t == sig) {
            Some(i) => i,
            None => {
                types.push(sig);
                types.len() - 1
            }
        };
        slot_type.push(idx as u32);
    }
    Ok((types, slot_type))
}

fn encode_module(
    slots: &[FuncSlot],
    bodies: &[Option<Vec<u8>>],
    exports: &[(String, u32)],
    data_segments: &[(u32, Vec<u8>)],
    data_end: u32,
    fault_table: u32,
    fault_table_len: u32,
    extra_types: &[(Vec<WT>, Vec<WT>)],
) -> Result<Vec<u8>, String> {
    // Type section: slot types (deduped, in slot order)
    // plus call_indirect sigs appended during translation.
    // Wrappers are appended after translation, so their
    // types extend the list here.
    let (mut types, _) = slot_types(slots)?;
    for t in extra_types {
        if !types.contains(t) {
            types.push(t.clone());
        }
    }
    // Recompute slot_type against final list (wrapper
    // types may have been inserted by slot_types after
    // the indirect types were indexed against the
    // pre-wrapper list; indirect indices are only valid
    // if wrapper types don't shift them. slot_types
    // dedupes in slot order and wrappers come last, so
    // pre-wrapper indices are a prefix: appending wrapper
    // types at the end keeps them stable. Rebuild:
    let (pre_types, _) = slot_types(
        &slots[..slots
            .iter()
            .rposition(|s| !matches!(s.kind, SlotKind::Wrapper))
            .map(|i| i + 1)
            .unwrap_or(0)],
    )?;
    let mut final_types = pre_types;
    for t in extra_types {
        if !final_types.contains(t) {
            final_types.push(t.clone());
        }
    }
    for t in &types {
        if !final_types.contains(t) {
            final_types.push(t.clone());
        }
    }
    types = final_types;
    let slot_type: Vec<u32> = slots
        .iter()
        .map(|s| {
            let map = match s.kind {
                SlotKind::Import => import_tys,
                SlotKind::Defined(_) => internal_tys,
                SlotKind::Wrapper => export_tys,
            };
            let sig = sig_tys(&s.params, &s.returns, map).unwrap_or_default();
            types.iter().position(|t| *t == sig).unwrap_or(0) as u32
        })
        .collect();
    let n_imports = slots
        .iter()
        .filter(|s| matches!(s.kind, SlotKind::Import))
        .count();
    let mut out = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
    // Types (1)
    let mut b = Vec::new();
    uleb(&mut b, types.len() as u64);
    for (p, r) in &types {
        b.push(0x60);
        uleb(&mut b, p.len() as u64);
        for t in p {
            b.push(t.byte());
        }
        uleb(&mut b, r.len() as u64);
        for t in r {
            b.push(t.byte());
        }
    }
    section(&mut out, 1, &b);
    // Imports (2): env.memory + shim functions
    let mut b = Vec::new();
    uleb(&mut b, (n_imports + 1) as u64);
    wname(&mut b, "env");
    wname(&mut b, "memory");
    b.push(0x02); // memory
    b.push(0x00); // limits: min only
    uleb(&mut b, 1);
    for (i, s) in slots.iter().enumerate().take(n_imports) {
        wname(&mut b, "env");
        wname(&mut b, &s.name);
        b.push(0x00);
        uleb(&mut b, slot_type[i] as u64);
    }
    section(&mut out, 2, &b);
    // Functions (3)
    let mut b = Vec::new();
    uleb(&mut b, (slots.len() - n_imports) as u64);
    for i in n_imports..slots.len() {
        uleb(&mut b, slot_type[i] as u64);
    }
    section(&mut out, 3, &b);
    // Table (4): funcref, one entry per function
    let mut b = Vec::new();
    uleb(&mut b, 1);
    b.push(0x70);
    b.push(0x00);
    uleb(&mut b, slots.len() as u64);
    section(&mut out, 4, &b);
    // Globals (6): __cl_sp (mut), data_end, fault_table(+len)
    let mut b = Vec::new();
    uleb(&mut b, 4);
    for (mutable, init) in [
        (1u8, STACK_TOP),
        (0, data_end),
        (0, fault_table),
        (0, fault_table_len),
    ] {
        b.push(0x7f);
        b.push(mutable);
        b.push(0x41);
        sleb(&mut b, init as i64);
        b.push(0x0b);
    }
    section(&mut out, 6, &b);
    // Exports (7)
    let mut b = Vec::new();
    uleb(&mut b, (exports.len() + 5) as u64);
    for (name, idx) in exports {
        wname(&mut b, name);
        b.push(0x00);
        uleb(&mut b, *idx as u64);
    }
    wname(&mut b, "__cl_table");
    b.push(0x01);
    uleb(&mut b, 0);
    for (i, name) in [
        "__cl_sp",
        "__cl_data_end",
        "__cl_fault_table",
        "__cl_fault_table_len",
    ]
    .iter()
    .enumerate()
    {
        wname(&mut b, name);
        b.push(0x03);
        uleb(&mut b, i as u64);
    }
    section(&mut out, 7, &b);
    // Elements (9): active, table 0, offset 0, all funcs
    let mut b = Vec::new();
    uleb(&mut b, 1);
    uleb(&mut b, 0);
    b.push(0x41);
    sleb(&mut b, 0);
    b.push(0x0b);
    uleb(&mut b, slots.len() as u64);
    for i in 0..slots.len() {
        uleb(&mut b, i as u64);
    }
    section(&mut out, 9, &b);
    // Code (10)
    let mut b = Vec::new();
    uleb(&mut b, (slots.len() - n_imports) as u64);
    for i in n_imports..slots.len() {
        let body = bodies[i].as_ref().ok_or("missing function body")?;
        uleb(&mut b, body.len() as u64);
        b.extend_from_slice(body);
    }
    section(&mut out, 10, &b);
    // Data (11)
    let mut b = Vec::new();
    uleb(&mut b, data_segments.len() as u64);
    for (addr, bytes) in data_segments {
        uleb(&mut b, 0);
        b.push(0x41);
        sleb(&mut b, *addr as i64);
        b.push(0x0b);
        uleb(&mut b, bytes.len() as u64);
        b.extend_from_slice(bytes);
    }
    section(&mut out, 11, &b);
    // Name custom section (0)
    let mut names = Vec::new();
    wname(&mut names, "name");
    let mut sub = Vec::new();
    uleb(&mut sub, slots.len() as u64);
    for (i, s) in slots.iter().enumerate() {
        uleb(&mut sub, i as u64);
        wname(&mut sub, &s.name);
    }
    names.push(1);
    uleb(&mut names, sub.len() as u64);
    names.extend_from_slice(&sub);
    section(&mut out, 0, &names);
    Ok(out)
}

/// Export wrapper: i32 params -> i64 internal, call,
/// wrap returns. Body includes local decls (none) + end.
fn wrapper_body(target: u32, params: &[Type], returns: &[Type]) -> Result<Vec<u8>, String> {
    let mut code = Vec::new();
    let mut local = 0u32;
    for t in params {
        for wt in export_tys(*t)? {
            code.push(0x20);
            uleb(&mut code, local as u64);
            local += 1;
            if wt == WT::I32 && *t != types::F32 {
                // i32 -> i64 zero-extend (pointer / narrow)
                code.push(0xad); // i64.extend_i32_u
            }
        }
    }
    code.push(0x10);
    uleb(&mut code, target as u64);
    // Returns are on the stack in order; wrapping a
    // non-final i64 return needs locals. Exported
    // functions return at most the i32 fault code in
    // practice; support the general case with locals.
    let ret_tys: Vec<WT> = returns
        .iter()
        .flat_map(|t| internal_tys(*t).unwrap_or_default())
        .collect();
    let exp_tys: Vec<WT> = returns
        .iter()
        .flat_map(|t| export_tys(*t).unwrap_or_default())
        .collect();
    let mut body = Vec::new();
    if ret_tys.len() <= 1 {
        uleb(&mut body, 0); // no locals
        body.extend_from_slice(&code);
        if ret_tys.len() == 1 && ret_tys[0] == WT::I64 && exp_tys[0] == WT::I32 {
            body.push(0xa7); // i32.wrap_i64
        }
    } else {
        // locals for returns
        uleb(&mut body, 1);
        uleb(&mut body, ret_tys.len() as u64);
        // all return locals must share a type in one run;
        // use per-local runs instead:
        body.truncate(body.len() - 2);
        uleb(&mut body, ret_tys.len() as u64);
        for t in &ret_tys {
            uleb(&mut body, 1);
            body.push(t.byte());
        }
        body.extend_from_slice(&code);
        for i in (0..ret_tys.len()).rev() {
            body.push(0x21);
            uleb(&mut body, (local + i as u32) as u64);
        }
        for i in 0..ret_tys.len() {
            body.push(0x20);
            uleb(&mut body, (local + i as u32) as u64);
            if ret_tys[i] == WT::I64 && exp_tys[i] == WT::I32 {
                body.push(0xa7);
            }
        }
    }
    body.push(0x0b);
    Ok(body)
}

// ---- per-function translation ---------------------------

struct Emitter<'a> {
    f: &'a CapturedFn,
    ctx: &'a Ctx<'a>,
    code: Vec<u8>,
    locals: HashMap<Value, Vec<u32>>,
    blocks: Vec<Block>,
    block_index: HashMap<Block, u32>,
    frame_size: u32,
    pc: u32,
    frame: u32,
    saved_sp: u32,
    s: [u32; 8], // i64 scratch
    t32: u32,
    ret_locals: Vec<u32>,
    tmp: HashMap<WT, Vec<u32>>,
    cur_block: usize,
    used: BTreeSet<Value>,
    nest: usize,
    /// Call sites whose CLIF arg/result count differed
    /// from the callee slot signature (adjusted below).
    call_adjusts: usize,
}

impl Emitter<'_> {
    fn op(&mut self, b: u8) {
        self.code.push(b);
    }
    fn get_local(&mut self, l: u32) {
        self.op(0x20);
        uleb(&mut self.code, l as u64);
    }
    fn set_local(&mut self, l: u32) {
        self.op(0x21);
        uleb(&mut self.code, l as u64);
    }
    fn tee_local(&mut self, l: u32) {
        self.op(0x22);
        uleb(&mut self.code, l as u64);
    }
    fn const_i64(&mut self, v: i64) {
        self.op(0x42);
        sleb(&mut self.code, v);
    }
    fn const_i32(&mut self, v: i32) {
        self.op(0x41);
        sleb(&mut self.code, v as i64);
    }
    fn get(&mut self, v: Value) -> Result<(), String> {
        let ls = self
            .locals
            .get(&v)
            .ok_or_else(|| format!("value {v} has no local"))?
            .clone();
        for l in ls {
            self.get_local(l);
        }
        Ok(())
    }
    fn get_comp(&mut self, v: Value, i: usize) -> Result<(), String> {
        let l = self
            .locals
            .get(&v)
            .and_then(|ls| ls.get(i).copied())
            .ok_or_else(|| format!("value {v} component {i} missing"))?;
        self.get_local(l);
        Ok(())
    }
    /// Store stack top components into result values
    /// (reverse order). `widths` canonicalizes narrow ints.
    fn set_results(&mut self, results: &[Value]) -> Result<(), String> {
        // Components were pushed in result order; pop in
        // reverse. Canonicalization must happen before the
        // push (callers mask), except narrow results of
        // ops that produce i32 in wasm (comparisons,
        // fcvt): those callers extend+mask themselves.
        for v in results.iter().rev() {
            let ls = self
                .locals
                .get(v)
                .ok_or_else(|| format!("result {v} has no local"))?
                .clone();
            for l in ls.iter().rev() {
                self.set_local(*l);
            }
        }
        Ok(())
    }
    fn ty_of(&self, v: Value) -> Type {
        self.f.func.dfg.value_type(v)
    }
    fn push_zero(&mut self, wt: WT) {
        match wt {
            WT::I32 => self.const_i32(0),
            WT::I64 => self.const_i64(0),
            WT::F32 => {
                self.op(0x43);
                self.code.extend_from_slice(&0f32.to_le_bytes());
            }
            WT::F64 => {
                self.op(0x44);
                self.code.extend_from_slice(&0f64.to_le_bytes());
            }
        }
    }
    /// Reconcile the stack after a call: the callee slot
    /// pushed `pushed` components, the CLIF call site
    /// keeps `results`. Native SysV tolerates a call site
    /// discarding a return (e.g. an action's i32 fault
    /// code called void) or declaring fewer returns than
    /// the symbol's first declaration; wasm does not, so
    /// drop trailing extras and zero-fill trailing
    /// missing results (native would read a garbage
    /// register; a correct program cannot depend on it).
    /// A non-trailing type mismatch is an honest error.
    fn adjust_call_results(
        &mut self,
        pushed: &[WT],
        results: &[Value],
    ) -> Result<(), String> {
        let mut want: Vec<WT> = Vec::new();
        for v in results {
            want.extend(internal_tys(self.ty_of(*v))?);
        }
        if pushed.iter().zip(&want).any(|(a, b)| a != b) {
            return Err(format!(
                "call result type mismatch: callee {pushed:?} vs site {want:?}"
            ));
        }
        if pushed.len() != want.len() {
            self.call_adjusts += 1;
        }
        for _ in want.len()..pushed.len() {
            self.op(0x1a); // drop
        }
        for wt in &want[pushed.len().min(want.len())..] {
            self.push_zero(*wt);
        }
        self.set_results(results)
    }
    fn mask_w(&mut self, w: u32) {
        if w < 64 {
            self.const_i64(mask(w));
            self.op(0x83); // i64.and
        }
    }
    /// Canonical narrow value on stack -> sign-extended.
    fn sext_w(&mut self, w: u32) {
        if w < 64 {
            self.const_i64((64 - w) as i64);
            self.op(0x86); // i64.shl
            self.const_i64((64 - w) as i64);
            self.op(0x87); // i64.shr_s
        }
    }
    fn branch_to(&mut self, bc: &cranelift_codegen::ir::BlockCall) -> Result<(), String> {
        let func = &self.f.func;
        let target = bc.block(&func.dfg.value_lists);
        let params = func.dfg.block_params(target).to_vec();
        let args: Vec<Value> = bc
            .args(&func.dfg.value_lists)
            .map(|a| match a {
                cranelift_codegen::ir::BlockArg::Value(v) => Ok(v),
                _ => Err("try_call block arg unsupported".to_string()),
            })
            .collect::<Result<_, _>>()?;
        if params.len() != args.len() {
            return Err("block arg count mismatch".into());
        }
        // Parallel copy via temps, grouped by wasm type.
        let mut staged: Vec<(u32, u32)> = Vec::new(); // (tmp, dst)
        let mut used: HashMap<WT, usize> = HashMap::new();
        for (p, a) in params.iter().zip(&args) {
            let tys = internal_tys(self.ty_of(*p))?;
            let dst = self.locals[p].clone();
            let src = self.locals[a].clone();
            for (i, wt) in tys.iter().enumerate() {
                let n = used.entry(*wt).or_insert(0);
                let tmp = *self
                    .tmp
                    .get(wt)
                    .and_then(|v| v.get(*n))
                    .ok_or("block-arg temp shortage")?;
                *n += 1;
                self.get_local(src[i]);
                self.set_local(tmp);
                staged.push((tmp, dst[i]));
            }
        }
        for (tmp, dst) in staged {
            self.get_local(tmp);
            self.set_local(dst);
        }
        let idx = *self
            .block_index
            .get(&target)
            .ok_or("unknown target block")?;
        self.const_i32(idx as i32);
        self.set_local(self.pc);
        self.op(0x0c); // br to dispatch loop
        uleb(
            &mut self.code,
            (self.blocks.len() - 1 - self.cur_block + self.nest) as u64,
        );
        Ok(())
    }
    fn do_return(&mut self, args: &[Value]) -> Result<(), String> {
        let n: usize = args.iter().map(|a| self.locals[a].len()).sum();
        if n != self.ret_locals.len() {
            return Err(format!(
                "return arg components {n} != signature {}",
                self.ret_locals.len()
            ));
        }
        for (i, a) in args.iter().enumerate() {
            let ls = self.locals[a].clone();
            for (j, l) in ls.iter().enumerate() {
                self.get_local(*l);
                let _ = j;
                let dst = self.ret_locals[args[..i]
                    .iter()
                    .map(|x| self.locals[x].len())
                    .sum::<usize>()
                    + j];
                self.set_local(dst);
            }
        }
        self.restore_sp();
        for l in self.ret_locals.clone() {
            self.get_local(l);
        }
        self.op(0x0c); // br to exit block
        uleb(
            &mut self.code,
            (self.blocks.len() - self.cur_block + self.nest) as u64,
        );
        Ok(())
    }
    fn restore_sp(&mut self) {
        if self.frame_size > 0 {
            self.get_local(self.saved_sp);
            self.op(0x24); // global.set
            uleb(&mut self.code, 0);
        }
    }
}


/// Local reuse for huge functions: one wasm local per CLIF
/// value exceeds engine local-count limits (V8 rejects
/// encdec_backwards, ~80k values). Compute CFG liveness,
/// build a conservative layout-order live interval per
/// value (extended over every block it is live into/out
/// of, so non-overlapping intervals are never
/// simultaneously live at runtime), and linear-scan assign
/// locals per wasm type. Entry params keep their fixed
/// indices; other values may reuse a param local once the
/// param's interval has expired.
fn alloc_locals_reuse(
    f: &CapturedFn,
    blocks: &[Block],
    block_index: &HashMap<Block, u32>,
    params: &[Type],
    locals: &mut HashMap<Value, Vec<u32>>,
    local_tys: &mut Vec<WT>,
) -> Result<(), String> {
    let func = &f.func;
    // Block layout ranges (doubled positions: block params
    // def at 2*start, instruction j at 2*(start+j)+1).
    let mut block_start: Vec<usize> = Vec::with_capacity(blocks.len());
    let mut pos = 0usize;
    let mut block_insts: Vec<Vec<cranelift_codegen::ir::Inst>> = Vec::with_capacity(blocks.len());
    for b in blocks {
        block_start.push(pos);
        let insts: Vec<_> = func.layout.block_insts(*b).collect();
        pos += insts.len();
        block_insts.push(insts);
    }
    let block_end = |bi: usize| -> usize {
        block_start[bi] + block_insts[bi].len()
    };
    // Defs, upward-exposed uses, successors per block.
    let mut defs: Vec<std::collections::HashSet<Value>> = Vec::with_capacity(blocks.len());
    let mut upward: Vec<std::collections::HashSet<Value>> = Vec::with_capacity(blocks.len());
    let mut succs: Vec<Vec<usize>> = Vec::with_capacity(blocks.len());
    let mut interval: HashMap<Value, (usize, usize)> = HashMap::new();
    let note_def = |interval: &mut HashMap<Value, (usize, usize)>, v: Value, p: usize| {
        let e = interval.entry(v).or_insert((p, p));
        e.0 = e.0.min(p);
        e.1 = e.1.max(p);
    };
    for (bi, b) in blocks.iter().enumerate() {
        let mut def: std::collections::HashSet<Value> = std::collections::HashSet::new();
        let mut up: std::collections::HashSet<Value> = std::collections::HashSet::new();
        for v in func.dfg.block_params(*b) {
            def.insert(*v);
            note_def(&mut interval, *v, 2 * block_start[bi]);
        }
        let mut succ: Vec<usize> = Vec::new();
        for (j, inst) in block_insts[bi].iter().enumerate() {
            let p = 2 * (block_start[bi] + j) + 1;
            for a in func.dfg.inst_args(*inst) {
                if !def.contains(a) {
                    up.insert(*a);
                }
                let e = interval.entry(*a).or_insert((p, p));
                e.1 = e.1.max(p);
            }
            for bc in func.dfg.insts[*inst]
                .branch_destination(&func.dfg.jump_tables, &func.dfg.exception_tables)
            {
                let target = bc.block(&func.dfg.value_lists);
                if let Some(ti) = block_index.get(&target) {
                    succ.push(*ti as usize);
                }
                for a in bc.args(&func.dfg.value_lists) {
                    if let cranelift_codegen::ir::BlockArg::Value(v) = a {
                        if !def.contains(&v) {
                            up.insert(v);
                        }
                        let e = interval.entry(v).or_insert((p, p));
                        e.1 = e.1.max(p);
                    }
                }
            }
            for v in func.dfg.inst_results(*inst) {
                def.insert(*v);
                note_def(&mut interval, *v, p);
            }
        }
        defs.push(def);
        upward.push(up);
        succs.push(succ);
    }
    // Liveness fixpoint, reverse layout order.
    let mut live_in: Vec<std::collections::HashSet<Value>> =
        (0..blocks.len()).map(|_| std::collections::HashSet::new()).collect();
    let mut live_out: Vec<std::collections::HashSet<Value>> =
        (0..blocks.len()).map(|_| std::collections::HashSet::new()).collect();
    loop {
        let mut changed = false;
        for bi in (0..blocks.len()).rev() {
            let mut out: std::collections::HashSet<Value> = std::collections::HashSet::new();
            for si in &succs[bi] {
                out.extend(live_in[*si].iter().copied());
            }
            let mut inn: std::collections::HashSet<Value> = upward[bi].clone();
            for v in &out {
                if !defs[bi].contains(v) {
                    inn.insert(*v);
                }
            }
            if inn != live_in[bi] || out != live_out[bi] {
                changed = true;
                live_in[bi] = inn;
                live_out[bi] = out;
            }
        }
        if !changed {
            break;
        }
    }
    // Extend intervals over blocks the value is live
    // into/out of.
    for bi in 0..blocks.len() {
        for v in live_in[bi].iter().chain(live_out[bi].iter()) {
            let e = interval.entry(*v).or_insert((2 * block_start[bi], 2 * block_end(bi) + 1));
            e.0 = e.0.min(2 * block_start[bi]);
            e.1 = e.1.max(2 * block_end(bi) + 1);
        }
    }
    // A definition with no uses has interval [p, p];
    // it is still written (block-param parallel copy,
    // multi-result store), so it must not share a local
    // with a sibling definition at the same point or a
    // value live through that point: extend every
    // interval to at least [p, p+1]. (Batch 13: unused
    // exit-block params of __cl_u128_div shared the used
    // result param's local and clobbered it in the
    // parallel copy, which writes params in order.)
    for e in interval.values_mut() {
        e.1 = e.1.max(e.0 + 1);
    }
    // Linear scan. Entry params are pre-assigned in
    // `locals`/`local_tys` and enter as active intervals
    // holding their fixed indices.
    let entry = blocks[0];
    let entry_params: std::collections::HashSet<Value> =
        func.dfg.block_params(entry).iter().copied().collect();
    let mut items: Vec<(usize, usize, Value)> = interval
        .iter()
        .filter(|(v, _)| !entry_params.contains(v))
        .map(|(v, (a, b))| (*a, *b, *v))
        .collect();
    items.sort_by_key(|(a, b, _)| (*a, *b));
    // Active: (end, local indices with types).
    let mut active: Vec<(usize, Vec<(u32, WT)>)> = Vec::new();
    for v in func.dfg.block_params(entry) {
        if let Some((_, end)) = interval.get(v) {
            let tys = internal_tys(func.dfg.value_type(*v))?;
            let ls: Vec<(u32, WT)> = locals[v].iter().copied().zip(tys).collect();
            active.push((*end, ls));
        }
    }
    let _ = params;
    let mut free: HashMap<WT, Vec<u32>> = HashMap::new();
    let mut next_local = local_tys.len() as u32;
    for (start, end, v) in items {
        // Expire intervals ending at or before this start:
        // a value last used by an instruction frees its
        // local for that instruction's results (args are
        // read before results are stored), and a block
        // param may reuse a branch arg's local (parallel
        // copy stages through temps).
        let mut i = 0;
        while i < active.len() {
            if active[i].0 <= start {
                let (_, ls) = active.swap_remove(i);
                for (l, wt) in ls {
                    free.entry(wt).or_default().push(l);
                }
            } else {
                i += 1;
            }
        }
        let tys = internal_tys(func.dfg.value_type(v))?;
        let mut ls: Vec<u32> = Vec::with_capacity(tys.len());
        for wt in &tys {
            let l = match free.get_mut(wt).and_then(|v| v.pop()) {
                Some(l) => l,
                None => {
                    let l = next_local;
                    next_local += 1;
                    l
                }
            };
            ls.push(l);
        }
        active.push((end, ls.iter().copied().zip(tys.iter().copied()).collect()));
        locals.insert(v, ls);
    }
    // Size local_tys to the highest assigned index and
    // fill types from assignments.
    if (next_local as usize) > local_tys.len() {
        local_tys.resize(next_local as usize, WT::I64);
    }
    for (v, ls) in locals.iter() {
        let tys = internal_tys(func.dfg.value_type(*v))?;
        for (l, wt) in ls.iter().zip(tys) {
            local_tys[*l as usize] = wt;
        }
    }
    if std::env::var_os("RATCHET_WASM_REUSE_VERIFY").is_some() {
        verify_reuse(f, blocks, &block_insts, &live_in, &live_out, locals, &interval);
    }
    Ok(())
}

/// Brute-force interference check for the reuse
/// allocator (debug aid, RATCHET_WASM_REUSE_VERIFY=1):
/// at every program point, no two simultaneously-live
/// values may share a local, and a definition (inst
/// result or block param, used or not — it is still
/// written) may not share with a value live across it.
/// A result may share with an argument that dies at
/// that instruction (args are read before results are
/// stored), and a block param may share with a branch
/// argument (parallel copy stages through temps).
fn verify_reuse(
    f: &CapturedFn,
    blocks: &[Block],
    block_insts: &[Vec<cranelift_codegen::ir::Inst>],
    live_in: &[std::collections::HashSet<Value>],
    live_out: &[std::collections::HashSet<Value>],
    locals: &HashMap<Value, Vec<u32>>,
    interval: &HashMap<Value, (usize, usize)>,
) {
    let func = &f.func;
    let share = |a: Value, b: Value| -> bool {
        a != b
            && locals
                .get(&a)
                .map(|la| {
                    locals
                        .get(&b)
                        .map(|lb| la.iter().any(|x| lb.contains(x)))
                        .unwrap_or(false)
                })
                .unwrap_or(false)
    };
    let mut conflicts = 0usize;
    let mut report = |ctx: &str, a: Value, b: Value| {
        conflicts += 1;
        if conflicts <= 40 {
            eprintln!(
                "reuse conflict {}: {ctx}: {a} locals {:?} interval {:?} vs {b} locals {:?} interval {:?}",
                f.name,
                locals.get(&a),
                interval.get(&a),
                locals.get(&b),
                interval.get(&b),
            );
        }
    };
    for (bi, b) in blocks.iter().enumerate() {
        // Block entry: params vs live-through + each other.
        let params: Vec<Value> = func.dfg.block_params(*b).to_vec();
        for (i, p) in params.iter().enumerate() {
            for x in &live_in[bi] {
                if share(*p, *x) {
                    report("param vs live-in", *p, *x);
                }
            }
            for q in &params[i + 1..] {
                if share(*p, *q) {
                    report("param vs param", *p, *q);
                }
            }
        }
        // Walk backwards maintaining live-after set.
        let mut live: std::collections::HashSet<Value> = live_out[bi].clone();
        for inst in block_insts[bi].iter().rev() {
            let results: Vec<Value> = func.dfg.inst_results(*inst).to_vec();
            for (i, r) in results.iter().enumerate() {
                for x in &live {
                    if share(*r, *x) {
                        report("result vs live-after", *r, *x);
                    }
                }
                for q in &results[i + 1..] {
                    if share(*r, *q) {
                        report("result vs result", *r, *q);
                    }
                }
            }
            for r in &results {
                live.remove(r);
            }
            for a in func.dfg.inst_args(*inst) {
                live.insert(*a);
            }
            for bc in func.dfg.insts[*inst]
                .branch_destination(&func.dfg.jump_tables, &func.dfg.exception_tables)
            {
                for a in bc.args(&func.dfg.value_lists) {
                    if let cranelift_codegen::ir::BlockArg::Value(v) = a {
                        live.insert(v);
                    }
                }
            }
            let lv: Vec<Value> = live.iter().copied().collect();
            for (i, a) in lv.iter().enumerate() {
                for b2 in &lv[i + 1..] {
                    if share(*a, *b2) {
                        report("live pair", *a, *b2);
                    }
                }
            }
        }
    }
    if conflicts > 0 {
        eprintln!("reuse verify {}: {conflicts} conflicts", f.name);
    }
}

fn translate_fn(
    f: &CapturedFn,
    ctx: &Ctx,
    histogram: &mut BTreeMap<String, usize>,
) -> Result<Vec<u8>, String> {
    let func = &f.func;
    if std::env::var("RATCHET_WASM_DUMP")
        .map(|v| f.name.contains(&v))
        .unwrap_or(false)
    {
        eprintln!("=== {} ===\n{}", f.name, func.display());
    }
    let blocks: Vec<Block> = func.layout.blocks().collect();
    if blocks.is_empty() {
        return Err("empty function".into());
    }
    let block_index: HashMap<Block, u32> = blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (*b, i as u32))
        .collect();
    // Frame extent: max used stack_addr offset + stride.
    let mut used_values: BTreeSet<Value> = BTreeSet::new();
    for b in &blocks {
        for inst in func.layout.block_insts(*b) {
            for a in func.dfg.inst_args(inst) {
                used_values.insert(*a);
            }
            for bc in func.dfg.insts[inst]
                .branch_destination(&func.dfg.jump_tables, &func.dfg.exception_tables)
            {
                for a in bc.args(&func.dfg.value_lists) {
                    if let cranelift_codegen::ir::BlockArg::Value(v) = a {
                        used_values.insert(v);
                    }
                }
            }
        }
    }
    let mut frame_size = 0u32;
    for b in &blocks {
        for inst in func.layout.block_insts(*b) {
            if func.dfg.insts[inst].opcode() == Opcode::StackAddr {
                let off = func.dfg.insts[inst].load_store_offset().unwrap_or(0);
                if off < 0 {
                    return Err("negative stack_addr offset".into());
                }
                let res = func.dfg.inst_results(inst);
                if res.iter().any(|v| used_values.contains(v)) {
                    frame_size = frame_size.max(off as u32 + 256);
                }
            }
        }
    }
    // The used-extent bound above under-counts a large
    // local whose base is the highest used stack_addr:
    // field/element accesses extend past base+256 into
    // what would be the callee frame. The sized stack
    // slot is the sound bound (one slot per function).
    for slot in func.sized_stack_slots.values() {
        frame_size = frame_size.max(slot.size);
    }
    frame_size = (frame_size + 15) & !15;

    // Local allocation.
    let params: Vec<Type> = func.signature.params.iter().map(|p| p.value_type).collect();
    let returns: Vec<Type> = func
        .signature
        .returns
        .iter()
        .map(|p| p.value_type)
        .collect();
    let mut local_tys: Vec<WT> = Vec::new();
    for t in &params {
        local_tys.extend(internal_tys(*t)?);
    }
    let n_params = local_tys.len() as u32;
    let mut locals: HashMap<Value, Vec<u32>> = HashMap::new();
    let entry = blocks[0];
    {
        let mut next = 0u32;
        for (v, t) in func.dfg.block_params(entry).iter().zip(&params) {
            let tys = internal_tys(*t)?;
            locals.insert(*v, (next..next + tys.len() as u32).collect());
            next += tys.len() as u32;
        }
    }
    let alloc_value = |v: Value,
                       locals: &mut HashMap<Value, Vec<u32>>,
                       local_tys: &mut Vec<WT>|
     -> Result<(), String> {
        if locals.contains_key(&v) {
            return Ok(());
        }
        let tys = internal_tys(func.dfg.value_type(v))?;
        let base = local_tys.len() as u32;
        locals.insert(v, (base..base + tys.len() as u32).collect());
        local_tys.extend(tys);
        Ok(())
    };
    // Huge functions (sail encdec) exceed engine
    // local-count limits with one local per value; reuse
    // locals by liveness there. RATCHET_WASM_LOCAL_REUSE=1
    // forces reuse for differential testing.
    let est_locals: usize = blocks
        .iter()
        .map(|b| {
            func.dfg.block_params(*b).len()
                + func
                    .layout
                    .block_insts(*b)
                    .map(|inst| func.dfg.inst_results(inst).len())
                    .sum::<usize>()
        })
        .sum();
    let force_reuse = match std::env::var("RATCHET_WASM_LOCAL_REUSE") {
        Ok(v) if v == "1" => true,
        Ok(v) => f.name.contains(&v),
        Err(_) => false,
    };
    if est_locals > 30_000 || force_reuse {
        alloc_locals_reuse(f, &blocks, &block_index, &params, &mut locals, &mut local_tys)?;
    } else {
        for b in &blocks {
            for v in func.dfg.block_params(*b) {
                alloc_value(*v, &mut locals, &mut local_tys)?;
            }
            for inst in func.layout.block_insts(*b) {
                for v in func.dfg.inst_results(inst) {
                    alloc_value(*v, &mut locals, &mut local_tys)?;
                }
            }
        }
    }
    // Scratch + ret + block-arg temps.
    let alloc_scratch = |t: WT, local_tys: &mut Vec<WT>| -> u32 {
        local_tys.push(t);
        local_tys.len() as u32 - 1
    };
    let pc = alloc_scratch(WT::I32, &mut local_tys);
    let frame = alloc_scratch(WT::I32, &mut local_tys);
    let saved_sp = alloc_scratch(WT::I32, &mut local_tys);
    let t32 = alloc_scratch(WT::I32, &mut local_tys);
    let mut s = [0u32; 8];
    for x in &mut s {
        *x = alloc_scratch(WT::I64, &mut local_tys);
    }
    let mut ret_locals = Vec::new();
    for t in &returns {
        for wt in internal_tys(*t)? {
            ret_locals.push(alloc_scratch(wt, &mut local_tys));
        }
    }
    let mut tmp_counts: HashMap<WT, usize> = HashMap::new();
    for b in &blocks {
        let mut counts: HashMap<WT, usize> = HashMap::new();
        for v in func.dfg.block_params(*b) {
            for wt in internal_tys(func.dfg.value_type(*v))? {
                *counts.entry(wt).or_insert(0) += 1;
            }
        }
        for (wt, n) in counts {
            let e = tmp_counts.entry(wt).or_insert(0);
            *e = (*e).max(n);
        }
    }
    let mut tmp: HashMap<WT, Vec<u32>> = HashMap::new();
    for (wt, n) in tmp_counts {
        tmp.insert(
            wt,
            (0..n).map(|_| alloc_scratch(wt, &mut local_tys)).collect(),
        );
    }

    let mut e = Emitter {
        f,
        ctx,
        code: Vec::new(),
        locals,
        blocks: blocks.clone(),
        block_index,
        frame_size,
        pc,
        frame,
        saved_sp,
        s,
        t32,
        ret_locals,
        tmp,
        cur_block: 0,
        used: used_values,
        nest: 0,
        call_adjusts: 0,
    };
    // Prologue: allocate frame.
    if frame_size > 0 {
        e.op(0x23); // global.get __cl_sp
        uleb(&mut e.code, 0);
        e.tee_local(saved_sp);
        e.const_i32(frame_size as i32);
        e.op(0x6b); // i32.sub
        e.tee_local(frame);
        e.op(0x24); // global.set
        uleb(&mut e.code, 0);
    }
    // (block $exit (result ...) (loop $dispatch (block $bn-1 ... (block $b0 (br_table ...)) code0 br $loop) code1 ...))
    let ret_wt: Vec<WT> = returns
        .iter()
        .flat_map(|t| internal_tys(*t).unwrap_or_default())
        .collect();
    e.op(0x02); // block $exit
    if ret_wt.is_empty() {
        e.op(0x40);
    } else if ret_wt.len() == 1 {
        e.op(ret_wt[0].byte());
    } else {
        // Multi-return block type needs a type index; the
        // translator's type section is built from slots, so
        // reject here (exported fns return one i32).
        return Err("multi-return function unsupported".into());
    }
    e.op(0x03); // loop $dispatch
    e.op(0x40);
    let n = blocks.len();
    for _ in 0..n {
        e.op(0x02); // block $bi
        e.op(0x40);
    }
    e.get_local(pc);
    e.op(0x0e); // br_table
    uleb(&mut e.code, n as u64);
    for i in 0..n {
        uleb(&mut e.code, i as u64);
    }
    uleb(&mut e.code, (n - 1) as u64); // default
    for (i, b) in blocks.iter().enumerate() {
        // Close block $bi, then emit its code; the code
        // ends with br $dispatch or br $exit, so control
        // never falls into the next arm.
        e.op(0x0b);
        e.cur_block = i;
        let insts: Vec<_> = func.layout.block_insts(*b).collect();
        if insts.is_empty() {
            return Err("empty block".into());
        }
        for (j, inst) in insts.iter().enumerate() {
            let last = j + 1 == insts.len();
            *histogram
                .entry(format!("{:?}", func.dfg.insts[*inst].opcode()))
                .or_insert(0) += 1;
            e.inst(*inst, last)?;
        }
        let _ = i;
    }
    if e.call_adjusts > 0 {
        *histogram.entry("CallSigAdjust".to_string()).or_insert(0) += e.call_adjusts;
    }
    e.op(0x0b); // end loop
    e.op(0x00); // unreachable (loop only exits via $exit)
    e.op(0x0b); // end $exit

    // Body: local decls (runs) + code + end.
    let mut body = Vec::new();
    let decl_tys = &local_tys[n_params as usize..];
    let mut runs: Vec<(u32, WT)> = Vec::new();
    for t in decl_tys {
        match runs.last_mut() {
            Some((n, wt)) if *wt == *t => *n += 1,
            _ => runs.push((1, *t)),
        }
    }
    uleb(&mut body, runs.len() as u64);
    for (cnt, wt) in runs {
        uleb(&mut body, cnt as u64);
        body.push(wt.byte());
    }
    body.extend_from_slice(&e.code);
    body.push(0x0b);
    Ok(body)
}

impl Emitter<'_> {
    fn ext_id(&self, name: &ExternalName) -> Result<u32, String> {
        match name {
            ExternalName::User(r) => Ok(self.f.func.params.user_named_funcs()[*r].index),
            other => Err(format!("unsupported external name {other:?}")),
        }
    }
    fn memarg(&mut self, align: u32, offset: u32) {
        uleb(&mut self.code, align as u64);
        uleb(&mut self.code, offset as u64);
    }
    /// Push wrapped i32 address for value + CLIF offset;
    /// returns memarg offset to encode.
    fn addr(&mut self, v: Value, offset: i32) -> Result<u32, String> {
        self.get_comp(v, 0)?;
        if offset < 0 {
            self.const_i64(offset as i64);
            self.op(0x7c); // i64.add
            self.op(0xa7); // i32.wrap_i64
            Ok(0)
        } else {
            self.op(0xa7);
            Ok(offset as u32)
        }
    }

    fn inst(&mut self, inst: cranelift_codegen::ir::Inst, last: bool) -> Result<(), String> {
        let func = &self.f.func;
        let data = func.dfg.insts[inst];
        let opcode = data.opcode();
        let args: Vec<Value> = func.dfg.inst_args(inst).to_vec();
        let results: Vec<Value> = func.dfg.inst_results(inst).to_vec();
        let terminator = matches!(
            opcode,
            Opcode::Jump | Opcode::Brif | Opcode::BrTable | Opcode::Return | Opcode::Trap
        );
        if last && !terminator {
            return Err(format!("block ends with non-terminator {opcode:?}"));
        }
        if !last && terminator {
            return Err(format!("terminator {opcode:?} mid-block"));
        }
        // Dead pure definitions (the 256 precomputed
        // stack_addr locals, unused iconsts) emit nothing.
        if matches!(
            opcode,
            Opcode::StackAddr
                | Opcode::Iconst
                | Opcode::F32const
                | Opcode::F64const
                | Opcode::SymbolValue
                | Opcode::FuncAddr
        ) && !results.iter().any(|v| self.used.contains(v))
        {
            return Ok(());
        }
        match opcode {
            Opcode::Jump => {
                let dests =
                    data.branch_destination(&func.dfg.jump_tables, &func.dfg.exception_tables);
                self.branch_to(&dests[0])
            }
            Opcode::Brif => {
                let dests = data
                    .branch_destination(&func.dfg.jump_tables, &func.dfg.exception_tables)
                    .to_vec();
                self.get_comp(args[0], 0)?;
                self.op(0xa7); // wrap cond to i32
                self.op(0x04); // if
                self.op(0x40);
                self.nest += 1;
                self.branch_to(&dests[0])?;
                self.op(0x05); // else
                self.branch_to(&dests[1])?;
                self.nest -= 1;
                self.op(0x0b);
                Ok(())
            }
            Opcode::BrTable => {
                let InstructionData::BranchTable { table, .. } = data else {
                    return Err("br_table data".into());
                };
                let jt = &func.dfg.jump_tables[table];
                let entries: Vec<_> = jt.all_branches().to_vec();
                // entries[0] = default, entries[i+1] = case i.
                self.get_comp(args[0], 0)?;
                self.op(0xa7);
                self.set_local(self.t32);
                for (i, bc) in entries.iter().enumerate().skip(1) {
                    self.get_local(self.t32);
                    self.const_i32((i - 1) as i32);
                    self.op(0x46); // i32.eq
                    self.op(0x04);
                    self.op(0x40);
                    self.nest += 1;
                    self.branch_to(bc)?;
                    self.nest -= 1;
                    self.op(0x0b);
                }
                self.branch_to(&entries[0])
            }
            Opcode::Return => self.do_return(&args),
            Opcode::Trap => {
                self.op(0x00);
                Ok(())
            }
            Opcode::Trapz | Opcode::Trapnz => {
                self.get_comp(args[0], 0)?;
                self.op(0xa7);
                if opcode == Opcode::Trapz {
                    self.op(0x45); // i32.eqz
                }
                self.op(0x04);
                self.op(0x40);
                self.op(0x00);
                self.op(0x0b);
                self.set_results(&results)
            }
            Opcode::Nop | Opcode::SequencePoint => Ok(()),
            Opcode::Call => {
                let InstructionData::Call { func_ref, .. } = data else {
                    return Err("call data".into());
                };
                let id = self.ext_id(&func.dfg.ext_funcs[func_ref].name)?;
                let (slot, is_import) = self.ctx.resolve(self.f, id)?;
                let (params, returns) = {
                    let s = &self.ctx.slots[slot as usize];
                    (s.params.clone(), s.returns.clone())
                };
                // A name may be declared at several call
                // sites with different signatures (native
                // declare_extern caches by name; SysV
                // tolerates extra/discarded regs). The slot
                // keeps one signature: drop trailing extra
                // args, zero-fill trailing missing ones.
                if params.len() != args.len() {
                    self.call_adjusts += 1;
                }
                for (a, t) in args.iter().zip(&params) {
                    if internal_tys(self.ty_of(*a))? != internal_tys(*t)? {
                        return Err(format!(
                            "call arg type mismatch for slot {slot}"
                        ));
                    }
                    self.get(*a)?;
                    if is_import && matches!(*t, types::I8 | types::I16 | types::I32) {
                        self.op(0xa7); // wrap narrow
                    }
                }
                for t in &params[args.len().min(params.len())..] {
                    let tys = if is_import {
                        import_tys(*t)?
                    } else {
                        internal_tys(*t)?
                    };
                    for wt in tys {
                        self.push_zero(wt);
                    }
                }
                self.op(0x10);
                uleb(&mut self.code, slot as u64);
                // Components now on the stack, in internal
                // types (narrow import returns converted
                // when kept; a discarded narrow return is
                // dropped as i32 by adjust_call_results
                // only if reported as such, so convert
                // first unless it is the sole return and
                // the site keeps nothing).
                let mut pushed: Vec<WT> = Vec::new();
                if is_import {
                    let narrow: Vec<bool> = returns
                        .iter()
                        .map(|t| matches!(*t, types::I8 | types::I16 | types::I32))
                        .collect();
                    if narrow.iter().any(|n| *n) && returns.len() > 1 {
                        return Err("multi-return shim with narrow returns".into());
                    }
                    for (t, n) in returns.iter().zip(&narrow) {
                        if *n && !results.is_empty() {
                            self.op(0xad); // i64.extend_i32_u
                            self.mask_w(t.bits());
                            pushed.push(WT::I64);
                        } else {
                            pushed.extend(import_tys(*t)?);
                        }
                    }
                } else {
                    for t in &returns {
                        pushed.extend(internal_tys(*t)?);
                    }
                }
                self.adjust_call_results(&pushed, &results)
            }
            Opcode::CallIndirect => {
                let InstructionData::CallIndirect { sig_ref, .. } = data else {
                    return Err("call_indirect data".into());
                };
                let sig = &func.dfg.signatures[sig_ref];
                let key = sig_tys(
                    &sig.params.iter().map(|p| p.value_type).collect::<Vec<_>>(),
                    &sig.returns.iter().map(|p| p.value_type).collect::<Vec<_>>(),
                    internal_tys,
                )?;
                let type_idx = *self
                    .ctx
                    .indirect_types
                    .get(&key)
                    .ok_or("call_indirect sig not registered")?;
                // args[0] = callee, rest = arguments.
                for a in &args[1..] {
                    self.get(*a)?;
                }
                self.get_comp(args[0], 0)?;
                self.op(0xa7);
                self.op(0x11);
                uleb(&mut self.code, type_idx as u64);
                uleb(&mut self.code, 0); // table 0
                let pushed: Vec<WT> = sig
                    .returns
                    .iter()
                    .flat_map(|p| internal_tys(p.value_type).unwrap_or_default())
                    .collect();
                self.adjust_call_results(&pushed, &results)
            }
            Opcode::FuncAddr => {
                let InstructionData::FuncAddr { func_ref, .. } = data else {
                    return Err("func_addr data".into());
                };
                let id = self.ext_id(&func.dfg.ext_funcs[func_ref].name)?;
                let (slot, _) = self.ctx.resolve(self.f, id)?;
                self.const_i64(slot as i64);
                self.set_results(&results)
            }
            Opcode::SymbolValue => {
                let InstructionData::UnaryGlobalValue { global_value, .. } = data else {
                    return Err("symbol_value data".into());
                };
                match &func.global_values[global_value] {
                    GlobalValueData::Symbol { name, offset, .. } => {
                        let id = self.ext_id(name)?;
                        let dname = self
                            .f
                            .data_decls
                            .iter()
                            .find(|(i, _, _)| *i == id)
                            .map(|(_, n, _)| n.clone())
                            .ok_or_else(|| format!("unknown data id {id}"))?;
                        let addr = *self
                            .ctx
                            .data_addr
                            .get(&(self.f.group, dname))
                            .ok_or("data not allocated")?;
                        self.const_i64(addr as i64 + i64::from(*offset));
                        self.set_results(&results)
                    }
                    other => Err(format!("unsupported global value {other:?}")),
                }
            }
            Opcode::StackAddr => {
                let offset = data.load_store_offset().unwrap_or(0);
                if offset < 0 {
                    return Err("negative stack_addr offset".into());
                }
                self.get_local(self.frame);
                self.op(0xad); // extend frame base to i64
                if offset != 0 {
                    self.const_i64(offset as i64);
                    self.op(0x7c);
                }
                self.set_results(&results)
            }
            Opcode::Iconst => {
                let InstructionData::UnaryImm { imm, .. } = data else {
                    return Err("iconst data".into());
                };
                let t = self.ty_of(results[0]);
                if t == types::I128 {
                    self.const_i64(i64::from(imm));
                    self.const_i64(i64::from(imm) >> 63);
                } else {
                    self.const_i64(i64::from(imm) & mask(t.bits()));
                }
                self.set_results(&results)
            }
            Opcode::F32const => {
                let InstructionData::UnaryIeee32 { imm, .. } = data else {
                    return Err("f32const data".into());
                };
                self.op(0x43);
                self.code.extend_from_slice(&imm.bits().to_le_bytes());
                self.set_results(&results)
            }
            Opcode::F64const => {
                let InstructionData::UnaryIeee64 { imm, .. } = data else {
                    return Err("f64const data".into());
                };
                self.op(0x44);
                self.code.extend_from_slice(&imm.bits().to_le_bytes());
                self.set_results(&results)
            }
            Opcode::Load
            | Opcode::Uload8
            | Opcode::Sload8
            | Opcode::Uload16
            | Opcode::Sload16
            | Opcode::Uload32
            | Opcode::Sload32 => {
                let offset = data.load_store_offset().unwrap_or(0);
                let t = self.ty_of(results[0]);
                let (load_op, align): (u8, u32) = match opcode {
                    Opcode::Uload8 => (0x31, 0),
                    Opcode::Sload8 => (0x30, 0),
                    Opcode::Uload16 => (0x33, 1),
                    Opcode::Sload16 => (0x32, 1),
                    Opcode::Uload32 => (0x35, 2),
                    Opcode::Sload32 => (0x34, 2),
                    _ => match t {
                        types::I8 => (0x31, 0),
                        types::I16 => (0x33, 1),
                        types::I32 => (0x35, 2),
                        types::I64 | types::I128 => (0x29, 3),
                        types::F32 => (0x2a, 2),
                        types::F64 => (0x2b, 3),
                        _ => return Err(format!("load of {t}")),
                    },
                };
                let mo = self.addr(args[0], offset)?;
                self.op(load_op);
                self.memarg(align, mo);
                if t == types::I128 {
                    // Second half at +8: recompute address.
                    let mo2 = self.addr(args[0], offset + 8)?;
                    self.op(0x29);
                    self.memarg(3, mo2);
                } else if t.is_int() {
                    // Signed loads sign-extend; canonicalize.
                    self.mask_w(t.bits());
                }
                self.set_results(&results)
            }
            Opcode::Store | Opcode::Istore8 | Opcode::Istore16 | Opcode::Istore32 => {
                let offset = data.load_store_offset().unwrap_or(0);
                let t = self.ty_of(args[0]);
                let (store_op, align): (u8, u32) = match opcode {
                    Opcode::Istore8 => (0x3c, 0),
                    Opcode::Istore16 => (0x3d, 1),
                    Opcode::Istore32 => (0x3e, 2),
                    _ => match t {
                        types::I8 => (0x3c, 0),
                        types::I16 => (0x3d, 1),
                        types::I32 => (0x3e, 2),
                        types::I64 | types::I128 => (0x37, 3),
                        types::F32 => (0x38, 2),
                        types::F64 => (0x39, 3),
                        _ => return Err(format!("store of {t}")),
                    },
                };
                // args = [value, addr]
                if t == types::I128 && opcode == Opcode::Store {
                    let mo = self.addr(args[1], offset)?;
                    self.get_comp(args[0], 0)?;
                    self.op(0x37);
                    self.memarg(3, mo);
                    let mo2 = self.addr(args[1], offset + 8)?;
                    self.get_comp(args[0], 1)?;
                    self.op(0x37);
                    self.memarg(3, mo2);
                } else {
                    let mo = self.addr(args[1], offset)?;
                    self.get_comp(args[0], 0)?;
                    self.op(store_op);
                    self.memarg(align, mo);
                }
                Ok(())
            }
            Opcode::Select | Opcode::SelectSpectreGuard => {
                let t = self.ty_of(results[0]);
                let tys = internal_tys(t)?;
                for i in 0..tys.len() {
                    self.get_comp(args[1], i)?;
                    self.get_comp(args[2], i)?;
                    self.get_comp(args[0], 0)?;
                    self.op(0xa7);
                    self.op(0x1c); // typed select
                    uleb(&mut self.code, 1);
                    self.op(tys[i].byte());
                }
                self.set_results(&results)
            }
            _ => self.inst_arith(inst, opcode, &args, &results),
        }
    }
}

impl Emitter<'_> {
    /// Unsigned 64x64->128 high half; operands in s[0],s[1],
    /// result on stack. Clobbers s[2..8].
    fn umulhi64(&mut self) {
        // a_lo=s2 a_hi=s3 b_lo=s4 b_hi=s5
        for (src, lo, hi) in [
            (self.s[0], self.s[2], self.s[3]),
            (self.s[1], self.s[4], self.s[5]),
        ] {
            self.get_local(src);
            self.const_i64(0xffff_ffff);
            self.op(0x83);
            self.set_local(lo);
            self.get_local(src);
            self.const_i64(32);
            self.op(0x88); // shr_u
            self.set_local(hi);
        }
        // s6 = p0>>32 + (p1 & mask) + (p2 & mask); hi = p3 + (p1>>32)+(p2>>32)+(s6>>32)
        let prod = |e: &mut Self, x: u32, y: u32| {
            e.get_local(x);
            e.get_local(y);
            e.op(0x7e); // i64.mul
        };
        prod(self, self.s[2], self.s[4]);
        self.const_i64(32);
        self.op(0x88);
        prod(self, self.s[2], self.s[5]);
        self.const_i64(0xffff_ffff);
        self.op(0x83);
        self.op(0x7c);
        prod(self, self.s[3], self.s[4]);
        self.const_i64(0xffff_ffff);
        self.op(0x83);
        self.op(0x7c);
        self.const_i64(32);
        self.op(0x88);
        prod(self, self.s[3], self.s[5]);
        self.op(0x7c);
        prod(self, self.s[2], self.s[5]);
        self.const_i64(32);
        self.op(0x88);
        self.op(0x7c);
        prod(self, self.s[3], self.s[4]);
        self.const_i64(32);
        self.op(0x88);
        self.op(0x7c);
    }

    fn inst_arith(
        &mut self,
        inst: cranelift_codegen::ir::Inst,
        opcode: Opcode,
        args: &[Value],
        results: &[Value],
    ) -> Result<(), String> {
        let func = &self.f.func;
        let data = func.dfg.insts[inst];
        let rt = if results.is_empty() {
            types::I64
        } else {
            self.ty_of(results[0])
        };
        let w = rt.bits();
        match opcode {
            Opcode::Iadd
            | Opcode::Isub
            | Opcode::Imul
            | Opcode::Band
            | Opcode::Bor
            | Opcode::Bxor => {
                let op = match opcode {
                    Opcode::Iadd => 0x7c,
                    Opcode::Isub => 0x7d,
                    Opcode::Imul => 0x7e,
                    Opcode::Band => 0x83,
                    Opcode::Bor => 0x84,
                    _ => 0x85,
                };
                if rt == types::I128 {
                    match opcode {
                        Opcode::Iadd => {
                            // lo, carry, hi
                            self.get_comp(args[0], 0)?;
                            self.get_comp(args[1], 0)?;
                            self.op(0x7c);
                            self.tee_local(self.s[0]);
                            self.get_comp(args[0], 0)?;
                            self.op(0x54); // i64.lt_u (sum < a)
                            self.op(0xad);
                            self.get_comp(args[0], 1)?;
                            self.op(0x7c);
                            self.get_comp(args[1], 1)?;
                            self.op(0x7c);
                            // stack: hi ; need lo first: stash hi
                            self.set_local(self.s[1]);
                            self.get_local(self.s[0]);
                            self.get_local(self.s[1]);
                        }
                        Opcode::Isub => {
                            self.get_comp(args[0], 0)?;
                            self.get_comp(args[1], 0)?;
                            self.op(0x7d);
                            self.set_local(self.s[0]);
                            // borrow = a_lo < b_lo
                            self.get_comp(args[0], 0)?;
                            self.get_comp(args[1], 0)?;
                            self.op(0x54);
                            self.op(0xad);
                            self.set_local(self.s[1]);
                            self.get_comp(args[0], 1)?;
                            self.get_comp(args[1], 1)?;
                            self.op(0x7d);
                            self.get_local(self.s[1]);
                            self.op(0x7d);
                            self.set_local(self.s[1]);
                            self.get_local(self.s[0]);
                            self.get_local(self.s[1]);
                        }
                        Opcode::Imul => {
                            // hi = umulhi(lo,lo) + lo*hi' + hi*lo'
                            self.get_comp(args[0], 0)?;
                            self.set_local(self.s[0]);
                            self.get_comp(args[1], 0)?;
                            self.set_local(self.s[1]);
                            self.umulhi64();
                            self.get_comp(args[0], 0)?;
                            self.get_comp(args[1], 1)?;
                            self.op(0x7e);
                            self.op(0x7c);
                            self.get_comp(args[0], 1)?;
                            self.get_comp(args[1], 0)?;
                            self.op(0x7e);
                            self.op(0x7c);
                            self.set_local(self.s[6]);
                            self.get_comp(args[0], 0)?;
                            self.get_comp(args[1], 0)?;
                            self.op(0x7e);
                            self.get_local(self.s[6]);
                        }
                        _ => {
                            for i in 0..2 {
                                self.get_comp(args[0], i)?;
                                self.get_comp(args[1], i)?;
                                self.op(op);
                            }
                        }
                    }
                } else {
                    self.get_comp(args[0], 0)?;
                    self.get_comp(args[1], 0)?;
                    self.op(op);
                    self.mask_w(w);
                }
                self.set_results(results)
            }
            Opcode::Ineg | Opcode::Bnot | Opcode::Iabs => {
                if rt == types::I128 {
                    if opcode == Opcode::Bnot {
                        for i in 0..2 {
                            self.get_comp(args[0], i)?;
                            self.const_i64(-1);
                            self.op(0x85);
                        }
                    } else if opcode == Opcode::Ineg {
                        // 0 - x
                        self.const_i64(0);
                        self.get_comp(args[0], 0)?;
                        self.op(0x7d);
                        self.set_local(self.s[0]);
                        // borrow iff lo_in != 0
                        self.get_comp(args[0], 0)?;
                        self.op(0x50); // i64.eqz -> i32
                        self.op(0x45); // eqz again: lo != 0
                        self.op(0xad);
                        self.set_local(self.s[1]);
                        self.const_i64(0);
                        self.get_comp(args[0], 1)?;
                        self.op(0x7d);
                        self.get_local(self.s[1]);
                        self.op(0x7d);
                        self.set_local(self.s[1]);
                        self.get_local(self.s[0]);
                        self.get_local(self.s[1]);
                    } else {
                        return Err("iabs i128 unsupported".into());
                    }
                } else if opcode == Opcode::Iabs {
                    self.get_comp(args[0], 0)?;
                    self.sext_w(w);
                    self.tee_local(self.s[0]);
                    self.const_i64(63);
                    self.op(0x87); // sign mask
                    self.tee_local(self.s[1]);
                    self.get_local(self.s[0]);
                    self.op(0x85); // xor
                    self.get_local(self.s[1]);
                    self.op(0x7d); // sub mask
                    self.mask_w(w);
                } else if opcode == Opcode::Ineg {
                    self.const_i64(0);
                    self.get_comp(args[0], 0)?;
                    self.op(0x7d);
                    self.mask_w(w);
                } else {
                    self.get_comp(args[0], 0)?;
                    self.const_i64(-1);
                    self.op(0x85);
                    self.mask_w(w);
                }
                self.set_results(results)
            }
            Opcode::Udiv | Opcode::Sdiv | Opcode::Urem | Opcode::Srem => {
                if rt == types::I128 {
                    return Err("i128 div/rem unsupported (shim in frontend)".into());
                }
                let signed = matches!(opcode, Opcode::Sdiv | Opcode::Srem);
                self.get_comp(args[0], 0)?;
                if signed {
                    self.sext_w(w);
                }
                self.get_comp(args[1], 0)?;
                if signed {
                    self.sext_w(w);
                }
                self.op(match opcode {
                    Opcode::Udiv => 0x80,
                    Opcode::Sdiv => 0x7f,
                    Opcode::Urem => 0x82,
                    _ => 0x81,
                });
                self.mask_w(w);
                self.set_results(results)
            }
            Opcode::Umulhi | Opcode::Smulhi => {
                if rt == types::I128 {
                    return Err("umulhi/smulhi i128 unsupported".into());
                }
                if w != 64 {
                    // Narrow: full product in i64, shift.
                    let signed = opcode == Opcode::Smulhi;
                    self.get_comp(args[0], 0)?;
                    if signed {
                        self.sext_w(w);
                    }
                    self.get_comp(args[1], 0)?;
                    if signed {
                        self.sext_w(w);
                    }
                    self.op(0x7e);
                    self.const_i64(w as i64);
                    self.op(if signed { 0x87 } else { 0x88 });
                    self.mask_w(w);
                } else {
                    self.get_comp(args[0], 0)?;
                    self.set_local(self.s[0]);
                    self.get_comp(args[1], 0)?;
                    self.set_local(self.s[1]);
                    self.umulhi64();
                    if opcode == Opcode::Smulhi {
                        // hi_s = hi_u - (a<0 ? b : 0) - (b<0 ? a : 0)
                        self.set_local(self.s[6]);
                        for (sign_src, other) in [(self.s[0], self.s[1]), (self.s[1], self.s[0])] {
                            self.get_local(self.s[6]);
                            self.get_local(sign_src);
                            self.const_i64(63);
                            self.op(0x87);
                            self.get_local(other);
                            self.op(0x83);
                            self.op(0x7d);
                            self.set_local(self.s[6]);
                        }
                        self.get_local(self.s[6]);
                    }
                }
                self.set_results(results)
            }
            Opcode::Ishl | Opcode::Ushr | Opcode::Sshr | Opcode::Rotl | Opcode::Rotr => {
                self.shift(opcode, args, rt)?;
                self.set_results(results)
            }
            Opcode::Icmp => {
                let cond = data.cond_code().ok_or("icmp cond")?;
                let at = self.ty_of(args[0]);
                if at == types::I128 {
                    self.icmp128(cond, args)?;
                } else {
                    let signed = matches!(
                        cond,
                        IntCC::SignedLessThan
                            | IntCC::SignedGreaterThanOrEqual
                            | IntCC::SignedGreaterThan
                            | IntCC::SignedLessThanOrEqual
                    );
                    self.get_comp(args[0], 0)?;
                    if signed {
                        self.sext_w(at.bits());
                    }
                    self.get_comp(args[1], 0)?;
                    if signed {
                        self.sext_w(at.bits());
                    }
                    self.op(match cond {
                        IntCC::Equal => 0x51,
                        IntCC::NotEqual => 0x52,
                        IntCC::SignedLessThan => 0x53,
                        IntCC::SignedGreaterThanOrEqual => 0x59,
                        IntCC::SignedGreaterThan => 0x55,
                        IntCC::SignedLessThanOrEqual => 0x57,
                        IntCC::UnsignedLessThan => 0x54,
                        IntCC::UnsignedGreaterThanOrEqual => 0x5a,
                        IntCC::UnsignedGreaterThan => 0x56,
                        IntCC::UnsignedLessThanOrEqual => 0x58,
                    });
                    self.op(0xad);
                }
                self.set_results(results)
            }
            Opcode::UaddOverflow
            | Opcode::SaddOverflow
            | Opcode::UsubOverflow
            | Opcode::SsubOverflow
            | Opcode::UmulOverflow
            | Opcode::SmulOverflow => {
                self.overflow(opcode, args, rt)?;
                self.set_results(results)
            }
            Opcode::Clz | Opcode::Ctz | Opcode::Popcnt | Opcode::Cls => {
                let at = self.ty_of(args[0]);
                if at == types::I128 {
                    match opcode {
                        Opcode::Popcnt => {
                            self.get_comp(args[0], 0)?;
                            self.op(0x7b);
                            self.get_comp(args[0], 1)?;
                            self.op(0x7b);
                            self.op(0x7c);
                        }
                        Opcode::Clz => {
                            // hi != 0 ? clz(hi) : 64 + clz(lo)
                            self.get_comp(args[0], 1)?;
                            self.op(0x79);
                            self.const_i64(64);
                            self.get_comp(args[0], 0)?;
                            self.op(0x79);
                            self.op(0x7c);
                            self.get_comp(args[0], 1)?;
                            self.op(0x50);
                            self.op(0x45);
                            self.op(0x1c);
                            uleb(&mut self.code, 1);
                            self.op(0x7e);
                        }
                        Opcode::Ctz => {
                            self.get_comp(args[0], 0)?;
                            self.op(0x7a);
                            self.const_i64(64);
                            self.get_comp(args[0], 1)?;
                            self.op(0x7a);
                            self.op(0x7c);
                            self.get_comp(args[0], 0)?;
                            self.op(0x50);
                            self.op(0x45);
                            self.op(0x1c);
                            uleb(&mut self.code, 1);
                            self.op(0x7e);
                        }
                        _ => return Err("cls i128 unsupported".into()),
                    }
                    // Result type is i128 (pair); the count
                    // fits in lo, hi is zero.
                    self.const_i64(0);
                } else {
                    let aw = at.bits();
                    match opcode {
                        Opcode::Popcnt => {
                            self.get_comp(args[0], 0)?;
                            self.op(0x7b);
                        }
                        Opcode::Clz => {
                            self.get_comp(args[0], 0)?;
                            self.op(0x79);
                            if aw < 64 {
                                self.const_i64((64 - aw) as i64);
                                self.op(0x7d);
                            }
                        }
                        Opcode::Ctz => {
                            self.get_comp(args[0], 0)?;
                            if aw < 64 {
                                self.const_i64(1i64 << aw);
                                self.op(0x84);
                            }
                            self.op(0x7a);
                        }
                        _ => {
                            // cls: clz(x ^ (x>>s)) style; use
                            // sign-extended value: cls = clz(x ^ (x>>63)) - 1
                            self.get_comp(args[0], 0)?;
                            self.sext_w(aw);
                            self.tee_local(self.s[0]);
                            self.const_i64(63);
                            self.op(0x87);
                            self.get_local(self.s[0]);
                            self.op(0x85);
                            self.op(0x79);
                            self.const_i64(1);
                            self.op(0x7d);
                        }
                    }
                    self.mask_w(w);
                }
                self.set_results(results)
            }
            Opcode::Bswap | Opcode::Bitrev => {
                let at = self.ty_of(args[0]);
                if at == types::I128 {
                    return Err("bswap/bitrev i128 unsupported".into());
                }
                self.get_comp(args[0], 0)?;
                if opcode == Opcode::Bswap {
                    self.set_local(self.s[0]);
                    self.const_i64(0);
                    for i in 0..8 {
                        self.get_local(self.s[0]);
                        self.const_i64(8 * i);
                        self.op(0x88);
                        self.const_i64(0xff);
                        self.op(0x83);
                        self.const_i64(56 - 8 * i);
                        self.op(0x86);
                        self.op(0x84);
                    }
                    if at.bits() < 64 {
                        self.const_i64((64 - at.bits()) as i64);
                        self.op(0x88);
                    }
                } else {
                    // Bit-reverse stages on sign-extended
                    // width: reverse full 64 then shift.
                    self.set_local(self.s[0]);
                    for (shift, m) in [
                        (1i64, 0x5555_5555_5555_5555u64 as i64),
                        (2, 0x3333_3333_3333_3333),
                        (4, 0x0f0f_0f0f_0f0f_0f0f),
                        (8, 0x00ff_00ff_00ff_00ff),
                        (16, 0x0000_ffff_0000_ffff),
                        (32, 0x0000_0000_ffff_ffff),
                    ] {
                        self.get_local(self.s[0]);
                        self.const_i64(shift);
                        self.op(0x88);
                        self.const_i64(m);
                        self.op(0x83);
                        self.get_local(self.s[0]);
                        self.const_i64(m);
                        self.op(0x83);
                        self.const_i64(shift);
                        self.op(0x86);
                        self.op(0x84);
                        self.set_local(self.s[0]);
                    }
                    self.get_local(self.s[0]);
                    if at.bits() < 64 {
                        self.const_i64((64 - at.bits()) as i64);
                        self.op(0x88);
                    }
                }
                self.mask_w(w);
                self.set_results(results)
            }
            Opcode::Uextend | Opcode::Sextend | Opcode::Ireduce => {
                let at = self.ty_of(args[0]);
                if rt == types::I128 {
                    self.get_comp(args[0], 0)?;
                    if opcode == Opcode::Sextend {
                        self.sext_w(at.bits());
                        self.tee_local(self.s[0]);
                        self.const_i64(63);
                        self.op(0x87);
                        self.set_local(self.s[1]);
                        self.get_local(self.s[0]);
                        self.mask_w(at.bits().min(64));
                        // lo must be canonical bits of source
                        // extended: for at<64 lo = sext masked
                        // to 64 = sign-extended value; fix:
                        self.op(0x1a);
                        self.get_local(self.s[0]);
                        self.get_local(self.s[1]);
                    } else {
                        self.const_i64(0);
                    }
                } else if at == types::I128 {
                    self.get_comp(args[0], 0)?;
                    self.mask_w(w);
                } else if opcode == Opcode::Sextend {
                    self.get_comp(args[0], 0)?;
                    self.sext_w(at.bits());
                    self.mask_w(w);
                } else {
                    self.get_comp(args[0], 0)?;
                    self.mask_w(w);
                }
                self.set_results(results)
            }
            Opcode::Isplit => {
                self.get_comp(args[0], 0)?;
                self.get_comp(args[0], 1)?;
                self.set_results(results)
            }
            Opcode::Iconcat => {
                self.get_comp(args[0], 0)?;
                self.get_comp(args[1], 0)?;
                self.set_results(results)
            }
            Opcode::Smin | Opcode::Umin | Opcode::Smax | Opcode::Umax => {
                if rt == types::I128 {
                    return Err("min/max i128 unsupported".into());
                }
                let signed = matches!(opcode, Opcode::Smin | Opcode::Smax);
                let want_less = matches!(opcode, Opcode::Smin | Opcode::Umin);
                self.get_comp(args[0], 0)?;
                self.set_local(self.s[0]);
                self.get_comp(args[1], 0)?;
                self.set_local(self.s[1]);
                self.get_local(self.s[0]);
                self.get_local(self.s[1]);
                // cond: a < b (signed needs sext)
                self.get_local(self.s[0]);
                if signed {
                    self.sext_w(w);
                }
                self.get_local(self.s[1]);
                if signed {
                    self.sext_w(w);
                }
                self.op(if signed { 0x53 } else { 0x54 });
                if !want_less {
                    self.op(0x45);
                }
                self.op(0x1c);
                uleb(&mut self.code, 1);
                self.op(0x7e);
                self.set_results(results)
            }
            _ => self.inst_float(inst, opcode, args, results),
        }
    }
}

impl Emitter<'_> {
    fn shift(&mut self, opcode: Opcode, args: &[Value], rt: Type) -> Result<(), String> {
        let w = rt.bits();
        if rt == types::I128 {
            // amount in s[2] masked to 127
            self.get_comp(args[1], 0)?;
            self.const_i64(127);
            self.op(0x83);
            self.set_local(self.s[2]);
            match opcode {
                Opcode::Ishl => {
                    // lo' = lo << amt (amt>=64 handled by
                    // select), hi' = hi<<amt | lo>>(64-amt)
                    // for amt<64; amt>=64: lo'=0 hi'=lo<<(amt-64)
                    self.get_comp(args[0], 0)?;
                    self.get_local(self.s[2]);
                    self.op(0x86);
                    self.const_i64(0);
                    self.get_local(self.s[2]);
                    self.const_i64(64);
                    self.op(0x54);
                    self.op(0x1c);
                    uleb(&mut self.code, 1);
                    self.op(0x7e);
                    self.set_local(self.s[3]); // lo'
                                               // hi' amt<64
                    self.get_comp(args[0], 1)?;
                    self.get_local(self.s[2]);
                    self.op(0x86);
                    self.get_comp(args[0], 0)?;
                    self.const_i64(64);
                    self.get_local(self.s[2]);
                    self.op(0x7d);
                    self.op(0x88);
                    self.op(0x84);
                    // amt==0: lo>>64 in wasm masks to lo>>0,
                    // polluting hi; mask carry term by amt!=0
                    self.set_local(self.s[4]);
                    // select(hi' amt<64, lo<<(amt-64), amt<64)
                    self.get_local(self.s[4]);
                    self.get_comp(args[0], 0)?;
                    self.get_local(self.s[2]);
                    self.const_i64(64);
                    self.op(0x7d);
                    self.op(0x86);
                    self.get_local(self.s[2]);
                    self.const_i64(64);
                    self.op(0x54);
                    self.op(0x1c);
                    uleb(&mut self.code, 1);
                    self.op(0x7e);
                    // fix amt==0 hi (select above gives
                    // hi|lo when amt==0)
                    self.set_local(self.s[4]);
                    self.get_local(self.s[4]);
                    self.get_comp(args[0], 1)?;
                    self.get_local(self.s[2]);
                    self.op(0x50);
                    self.op(0x45);
                    self.op(0x1c);
                    uleb(&mut self.code, 1);
                    self.op(0x7e);
                    self.set_local(self.s[4]);
                    self.get_local(self.s[3]);
                    self.get_local(self.s[4]);
                }
                Opcode::Ushr | Opcode::Sshr => {
                    let signed = opcode == Opcode::Sshr;
                    // hi' = hi >> amt (arith if signed),
                    // amt>=64: hi' = sign fill / 0
                    self.get_comp(args[0], 1)?;
                    self.get_local(self.s[2]);
                    self.op(if signed { 0x87 } else { 0x88 });
                    if signed {
                        self.get_comp(args[0], 1)?;
                        self.const_i64(63);
                        self.op(0x87);
                    } else {
                        self.const_i64(0);
                    }
                    self.get_local(self.s[2]);
                    self.const_i64(64);
                    self.op(0x54);
                    self.op(0x1c);
                    uleb(&mut self.code, 1);
                    self.op(0x7e);
                    self.set_local(self.s[4]); // hi'
                                               // lo' amt<64: lo>>amt | hi<<(64-amt) (amt=0 fix)
                    self.get_comp(args[0], 0)?;
                    self.get_local(self.s[2]);
                    self.op(0x88);
                    self.get_comp(args[0], 1)?;
                    self.const_i64(64);
                    self.get_local(self.s[2]);
                    self.op(0x7d);
                    self.op(0x86);
                    self.op(0x84);
                    self.set_local(self.s[3]);
                    // amt>=64: lo' = hi >> (amt-64) (arith if signed)
                    self.get_comp(args[0], 1)?;
                    self.get_local(self.s[2]);
                    self.const_i64(64);
                    self.op(0x7d);
                    self.op(if signed { 0x87 } else { 0x88 });
                    self.get_local(self.s[3]);
                    self.get_local(self.s[2]);
                    self.const_i64(64);
                    self.op(0x54);
                    self.op(0x45); // amt>=64
                    self.op(0x1c);
                    uleb(&mut self.code, 1);
                    self.op(0x7e);
                    self.set_local(self.s[3]);
                    // amt==0: lo' = lo
                    self.get_local(self.s[3]);
                    self.get_comp(args[0], 0)?;
                    self.get_local(self.s[2]);
                    self.op(0x50);
                    self.op(0x45);
                    self.op(0x1c);
                    uleb(&mut self.code, 1);
                    self.op(0x7e);
                    self.set_local(self.s[3]);
                    self.get_local(self.s[3]);
                    self.get_local(self.s[4]);
                }
                Opcode::Rotl | Opcode::Rotr => {
                    return Err("i128 rotate unsupported".into());
                }
                _ => unreachable!(),
            }
            return Ok(());
        }
        // Narrow / i64.
        self.get_comp(args[0], 0)?;
        if opcode == Opcode::Sshr {
            self.sext_w(w);
        }
        self.set_local(self.s[0]);
        self.get_comp(args[1], 0)?;
        if w < 64 {
            self.const_i64((w - 1) as i64);
            self.op(0x83);
        }
        self.set_local(self.s[1]);
        match opcode {
            Opcode::Ishl => {
                self.get_local(self.s[0]);
                self.get_local(self.s[1]);
                self.op(0x86);
            }
            Opcode::Ushr => {
                self.get_local(self.s[0]);
                self.get_local(self.s[1]);
                self.op(0x88);
            }
            Opcode::Sshr => {
                self.get_local(self.s[0]);
                self.get_local(self.s[1]);
                self.op(0x87);
            }
            Opcode::Rotl => {
                if w == 64 {
                    self.get_local(self.s[0]);
                    self.get_local(self.s[1]);
                    self.op(0x89);
                } else {
                    self.get_local(self.s[0]);
                    self.get_local(self.s[1]);
                    self.op(0x86);
                    self.get_local(self.s[0]);
                    self.const_i64(w as i64);
                    self.get_local(self.s[1]);
                    self.op(0x7d);
                    self.op(0x88);
                    self.op(0x84);
                }
            }
            Opcode::Rotr => {
                if w == 64 {
                    self.get_local(self.s[0]);
                    self.get_local(self.s[1]);
                    self.op(0x8a);
                } else {
                    self.get_local(self.s[0]);
                    self.get_local(self.s[1]);
                    self.op(0x88);
                    self.get_local(self.s[0]);
                    self.const_i64(w as i64);
                    self.get_local(self.s[1]);
                    self.op(0x7d);
                    self.op(0x86);
                    self.op(0x84);
                }
            }
            _ => unreachable!(),
        }
        self.mask_w(w);
        Ok(())
    }

    fn icmp128(&mut self, cond: IntCC, args: &[Value]) -> Result<(), String> {
        // Compare hi (signed for signed conds), then lo unsigned.
        let signed = matches!(
            cond,
            IntCC::SignedLessThan
                | IntCC::SignedGreaterThanOrEqual
                | IntCC::SignedGreaterThan
                | IntCC::SignedLessThanOrEqual
        );
        match cond {
            IntCC::Equal | IntCC::NotEqual => {
                self.get_comp(args[0], 0)?;
                self.get_comp(args[1], 0)?;
                self.op(0x51);
                self.get_comp(args[0], 1)?;
                self.get_comp(args[1], 1)?;
                self.op(0x51);
                self.op(0x71); // i32.and
                if cond == IntCC::NotEqual {
                    self.op(0x45);
                }
            }
            _ => {
                let (hi_op, lo_op) = match cond {
                    IntCC::SignedLessThan | IntCC::UnsignedLessThan => {
                        (if signed { 0x53 } else { 0x54 }, 0x54)
                    }
                    IntCC::SignedGreaterThan | IntCC::UnsignedGreaterThan => {
                        (if signed { 0x55 } else { 0x56 }, 0x56)
                    }
                    IntCC::SignedLessThanOrEqual | IntCC::UnsignedLessThanOrEqual => {
                        (if signed { 0x53 } else { 0x54 }, 0x58)
                    }
                    _ => (if signed { 0x55 } else { 0x56 }, 0x5a),
                };
                // hi_cmp || (hi_eq && lo_cmp)
                self.get_comp(args[0], 1)?;
                self.get_comp(args[1], 1)?;
                self.op(hi_op);
                self.get_comp(args[0], 1)?;
                self.get_comp(args[1], 1)?;
                self.op(0x51);
                self.get_comp(args[0], 0)?;
                self.get_comp(args[1], 0)?;
                self.op(lo_op);
                self.op(0x71);
                self.op(0x72); // i32.or
            }
        }
        self.op(0xad);
        Ok(())
    }

    /// Push [value..., overflow] for overflow ops.
    fn overflow(&mut self, opcode: Opcode, args: &[Value], rt: Type) -> Result<(), String> {
        let w = rt.bits();
        if rt == types::I128 {
            match opcode {
                Opcode::UaddOverflow => {
                    self.get_comp(args[0], 0)?;
                    self.get_comp(args[1], 0)?;
                    self.op(0x7c);
                    self.tee_local(self.s[0]); // lo
                    self.get_comp(args[0], 0)?;
                    self.op(0x54);
                    self.op(0xad);
                    self.set_local(self.s[2]); // carry
                    self.get_comp(args[0], 1)?;
                    self.get_local(self.s[2]);
                    self.op(0x7c);
                    self.tee_local(self.s[3]); // t
                    self.get_comp(args[0], 1)?;
                    self.op(0x54);
                    self.set_local(self.t32); // ov1 (i32)
                    self.get_local(self.s[3]);
                    self.get_comp(args[1], 1)?;
                    self.op(0x7c);
                    self.tee_local(self.s[1]); // hi
                    self.get_local(self.s[3]);
                    self.op(0x54);
                    self.get_local(self.t32);
                    self.op(0x72);
                    self.set_local(self.t32);
                    self.get_local(self.s[0]);
                    self.get_local(self.s[1]);
                    self.get_local(self.t32);
                    self.op(0xad);
                }
                Opcode::UsubOverflow => {
                    self.get_comp(args[0], 0)?;
                    self.get_comp(args[1], 0)?;
                    self.op(0x7d);
                    self.set_local(self.s[0]);
                    self.get_comp(args[0], 0)?;
                    self.get_comp(args[1], 0)?;
                    self.op(0x54);
                    self.op(0xad);
                    self.set_local(self.s[2]); // borrow
                    self.get_comp(args[0], 1)?;
                    self.get_comp(args[1], 1)?;
                    self.op(0x7d);
                    self.get_local(self.s[2]);
                    self.op(0x7d);
                    self.set_local(self.s[1]);
                    // ov = a < b unsigned (icmp128 lt)
                    self.icmp128(IntCC::UnsignedLessThan, args)?;
                    self.set_local(self.s[3]);
                    self.get_local(self.s[0]);
                    self.get_local(self.s[1]);
                    self.get_local(self.s[3]);
                }
                Opcode::SaddOverflow | Opcode::SsubOverflow => {
                    // Compute result pair via iadd/isub path
                    // by reusing overflow-free ops: emulate
                    // with Uadd/Usub then sign logic.
                    let sub = opcode == Opcode::SsubOverflow;
                    if sub {
                        self.overflow(Opcode::UsubOverflow, args, rt)?;
                    } else {
                        self.overflow(Opcode::UaddOverflow, args, rt)?;
                    }
                    // stack: lo hi ov_u ; stash
                    self.op(0x1a); // drop ov_u
                    self.set_local(self.s[1]);
                    self.set_local(self.s[0]);
                    // ov = sign( (a^b') & (a^res) ) at bit127,
                    // b' = b for sub, ~b... use hi words:
                    // add: ((a_hi^res_hi)&(b_hi^res_hi))>>63
                    // sub: ((a_hi^b_hi)&(a_hi^res_hi))>>63
                    self.get_comp(args[0], 1)?;
                    self.get_local(self.s[1]);
                    self.op(0x85);
                    if sub {
                        self.get_comp(args[0], 1)?;
                        self.get_comp(args[1], 1)?;
                        self.op(0x85);
                    } else {
                        self.get_comp(args[1], 1)?;
                        self.get_local(self.s[1]);
                        self.op(0x85);
                    }
                    self.op(0x83);
                    self.const_i64(63);
                    self.op(0x88);
                    self.set_local(self.s[3]);
                    self.get_local(self.s[0]);
                    self.get_local(self.s[1]);
                    self.get_local(self.s[3]);
                }
                _ => return Err("i128 mul overflow unsupported".into()),
            }
            return Ok(());
        }
        match opcode {
            Opcode::UaddOverflow => {
                self.get_comp(args[0], 0)?;
                self.set_local(self.s[0]);
                self.get_comp(args[1], 0)?;
                self.set_local(self.s[1]);
                self.get_local(self.s[0]);
                self.get_local(self.s[1]);
                self.op(0x7c);
                self.tee_local(self.s[2]);
                self.mask_w(w);
                if w < 64 {
                    self.get_local(self.s[2]);
                    self.const_i64(w as i64);
                    self.op(0x88);
                    self.const_i64(1);
                    self.op(0x83);
                } else {
                    self.get_local(self.s[2]);
                    self.get_local(self.s[0]);
                    self.op(0x54);
                    self.op(0xad);
                }
            }
            Opcode::UsubOverflow => {
                self.get_comp(args[0], 0)?;
                self.set_local(self.s[0]);
                self.get_comp(args[1], 0)?;
                self.set_local(self.s[1]);
                self.get_local(self.s[0]);
                self.get_local(self.s[1]);
                self.op(0x7d);
                self.mask_w(w);
                self.get_local(self.s[0]);
                self.get_local(self.s[1]);
                self.op(0x54);
                self.op(0xad);
            }
            Opcode::SaddOverflow | Opcode::SsubOverflow => {
                let sub = opcode == Opcode::SsubOverflow;
                self.get_comp(args[0], 0)?;
                self.sext_w(w);
                self.set_local(self.s[0]);
                self.get_comp(args[1], 0)?;
                self.sext_w(w);
                self.set_local(self.s[1]);
                self.get_local(self.s[0]);
                self.get_local(self.s[1]);
                self.op(if sub { 0x7d } else { 0x7c });
                self.tee_local(self.s[2]);
                self.mask_w(w);
                // ov bit
                self.get_local(self.s[0]);
                self.get_local(self.s[2]);
                self.op(0x85);
                if sub {
                    self.get_local(self.s[0]);
                    self.get_local(self.s[1]);
                    self.op(0x85);
                } else {
                    self.get_local(self.s[1]);
                    self.get_local(self.s[2]);
                    self.op(0x85);
                }
                self.op(0x83);
                self.const_i64((w - 1) as i64);
                self.op(0x88);
                self.const_i64(1);
                self.op(0x83);
            }
            Opcode::UmulOverflow => {
                self.get_comp(args[0], 0)?;
                self.set_local(self.s[0]);
                self.get_comp(args[1], 0)?;
                self.set_local(self.s[1]);
                self.get_local(self.s[0]);
                self.get_local(self.s[1]);
                self.op(0x7e);
                self.tee_local(self.s[2]);
                self.mask_w(w);
                if w < 64 {
                    self.get_local(self.s[2]);
                    self.const_i64(w as i64);
                    self.op(0x88);
                    self.op(0x50); // eqz
                    self.op(0x45);
                    self.op(0xad);
                } else {
                    self.umulhi64();
                    self.op(0x50);
                    self.op(0x45);
                    self.op(0xad);
                }
            }
            Opcode::SmulOverflow => {
                self.get_comp(args[0], 0)?;
                self.sext_w(w);
                self.set_local(self.s[0]);
                self.get_comp(args[1], 0)?;
                self.sext_w(w);
                self.set_local(self.s[1]);
                self.get_local(self.s[0]);
                self.get_local(self.s[1]);
                self.op(0x7e);
                self.tee_local(self.s[2]);
                self.mask_w(w);
                self.tee_local(self.s[3]);
                if w < 64 {
                    // ov = sext(val) != prod
                    self.get_local(self.s[3]);
                    self.sext_w(w);
                    self.get_local(self.s[2]);
                    self.op(0x52); // i64.ne
                    self.op(0xad);
                } else {
                    // ov = mulhi_s != val>>63
                    self.umulhi64();
                    self.set_local(self.s[6]);
                    for (sign_src, other) in [(self.s[0], self.s[1]), (self.s[1], self.s[0])] {
                        self.get_local(self.s[6]);
                        self.get_local(sign_src);
                        self.const_i64(63);
                        self.op(0x87);
                        self.get_local(other);
                        self.op(0x83);
                        self.op(0x7d);
                        self.set_local(self.s[6]);
                    }
                    self.get_local(self.s[6]);
                    self.get_local(self.s[3]);
                    self.const_i64(63);
                    self.op(0x87);
                    self.op(0x52);
                    self.op(0xad);
                }
            }
            _ => unreachable!(),
        }
        Ok(())
    }

    fn inst_float(
        &mut self,
        inst: cranelift_codegen::ir::Inst,
        opcode: Opcode,
        args: &[Value],
        results: &[Value],
    ) -> Result<(), String> {
        let func = &self.f.func;
        let data = func.dfg.insts[inst];
        let rt = if results.is_empty() {
            types::F64
        } else {
            self.ty_of(results[0])
        };
        match opcode {
            Opcode::Fadd
            | Opcode::Fsub
            | Opcode::Fmul
            | Opcode::Fdiv
            | Opcode::Fmin
            | Opcode::Fmax
            | Opcode::Fcopysign => {
                self.get_comp(args[0], 0)?;
                self.get_comp(args[1], 0)?;
                self.op(match (rt, opcode) {
                    (types::F32, Opcode::Fadd) => 0x92,
                    (types::F32, Opcode::Fsub) => 0x93,
                    (types::F32, Opcode::Fmul) => 0x94,
                    (types::F32, Opcode::Fdiv) => 0x95,
                    (types::F32, Opcode::Fmin) => 0x96,
                    (types::F32, Opcode::Fmax) => 0x97,
                    (types::F32, _) => 0x98,
                    (_, Opcode::Fadd) => 0xa0,
                    (_, Opcode::Fsub) => 0xa1,
                    (_, Opcode::Fmul) => 0xa2,
                    (_, Opcode::Fdiv) => 0xa3,
                    (_, Opcode::Fmin) => 0xa4,
                    (_, Opcode::Fmax) => 0xa5,
                    _ => 0xa6,
                });
                self.set_results(results)
            }
            Opcode::Sqrt
            | Opcode::Fabs
            | Opcode::Fneg
            | Opcode::Ceil
            | Opcode::Floor
            | Opcode::Trunc
            | Opcode::Nearest => {
                self.get_comp(args[0], 0)?;
                self.op(match (rt, opcode) {
                    (types::F32, Opcode::Fabs) => 0x8b,
                    (types::F32, Opcode::Fneg) => 0x8c,
                    (types::F32, Opcode::Ceil) => 0x8d,
                    (types::F32, Opcode::Floor) => 0x8e,
                    (types::F32, Opcode::Trunc) => 0x8f,
                    (types::F32, Opcode::Nearest) => 0x90,
                    (types::F32, _) => 0x91,
                    (_, Opcode::Fabs) => 0x99,
                    (_, Opcode::Fneg) => 0x9a,
                    (_, Opcode::Ceil) => 0x9b,
                    (_, Opcode::Floor) => 0x9c,
                    (_, Opcode::Trunc) => 0x9d,
                    (_, Opcode::Nearest) => 0x9e,
                    _ => 0x9f,
                });
                self.set_results(results)
            }
            Opcode::Fma => Err("fma unsupported".into()),
            Opcode::Fcmp => {
                let cond = data.fp_cond_code().ok_or("fcmp cond")?;
                let at = self.ty_of(args[0]);
                let base: u8 = if at == types::F32 { 0x5b } else { 0x61 };
                // eq=base ne=base+1 lt=+2 gt=+3 le=+4 ge=+5
                let cmp = |e: &mut Self, off: u8| -> Result<(), String> {
                    e.get_comp(args[0], 0)?;
                    e.get_comp(args[1], 0)?;
                    e.op(base + off);
                    Ok(())
                };
                match cond {
                    FloatCC::Equal => cmp(self, 0)?,
                    FloatCC::NotEqual => cmp(self, 1)?,
                    FloatCC::LessThan => cmp(self, 2)?,
                    FloatCC::GreaterThan => cmp(self, 3)?,
                    FloatCC::LessThanOrEqual => cmp(self, 4)?,
                    FloatCC::GreaterThanOrEqual => cmp(self, 5)?,
                    FloatCC::OrderedNotEqual => {
                        cmp(self, 2)?;
                        cmp(self, 3)?;
                        self.op(0x72);
                    }
                    FloatCC::UnorderedOrEqual => {
                        cmp(self, 0)?;
                        self.unordered(args, at)?;
                        self.op(0x72);
                    }
                    FloatCC::UnorderedOrLessThan => {
                        cmp(self, 2)?;
                        self.unordered(args, at)?;
                        self.op(0x72);
                    }
                    FloatCC::UnorderedOrLessThanOrEqual => {
                        cmp(self, 4)?;
                        self.unordered(args, at)?;
                        self.op(0x72);
                    }
                    FloatCC::UnorderedOrGreaterThan => {
                        cmp(self, 3)?;
                        self.unordered(args, at)?;
                        self.op(0x72);
                    }
                    FloatCC::UnorderedOrGreaterThanOrEqual => {
                        cmp(self, 5)?;
                        self.unordered(args, at)?;
                        self.op(0x72);
                    }
                    FloatCC::Ordered => {
                        self.unordered(args, at)?;
                        self.op(0x45);
                    }
                    FloatCC::Unordered => self.unordered(args, at)?,
                }
                self.op(0xad);
                self.set_results(results)
            }
            Opcode::Fpromote => {
                self.get_comp(args[0], 0)?;
                self.op(0xbb);
                self.set_results(results)
            }
            Opcode::Fdemote => {
                self.get_comp(args[0], 0)?;
                self.op(0xb6);
                self.set_results(results)
            }
            Opcode::FcvtToSint | Opcode::FcvtToUint => {
                if rt == types::I128 {
                    return Err("fcvt to i128 unsupported".into());
                }
                let at = self.ty_of(args[0]);
                self.get_comp(args[0], 0)?;
                self.op(match (at, opcode) {
                    (types::F32, Opcode::FcvtToSint) => 0xae,
                    (types::F32, _) => 0xaf,
                    (_, Opcode::FcvtToSint) => 0xb0,
                    _ => 0xb1,
                });
                self.mask_w(rt.bits());
                self.set_results(results)
            }
            Opcode::FcvtToSintSat | Opcode::FcvtToUintSat => {
                if rt == types::I128 {
                    return Err("fcvt_sat to i128 unsupported".into());
                }
                let at = self.ty_of(args[0]);
                self.get_comp(args[0], 0)?;
                self.op(0xfc);
                self.op(match (at, opcode) {
                    (types::F32, Opcode::FcvtToSintSat) => 0x04,
                    (types::F32, _) => 0x05,
                    (_, Opcode::FcvtToSintSat) => 0x06,
                    _ => 0x07,
                });
                self.mask_w(rt.bits());
                self.set_results(results)
            }
            Opcode::FcvtFromSint | Opcode::FcvtFromUint => {
                let at = self.ty_of(args[0]);
                if at == types::I128 {
                    return Err("fcvt from i128 unsupported".into());
                }
                self.get_comp(args[0], 0)?;
                if opcode == Opcode::FcvtFromSint {
                    self.sext_w(at.bits());
                }
                self.op(match (rt, opcode) {
                    (types::F32, Opcode::FcvtFromSint) => 0xb4,
                    (types::F32, _) => 0xb5,
                    (_, Opcode::FcvtFromSint) => 0xb9,
                    _ => 0xba,
                });
                self.set_results(results)
            }
            Opcode::Bitcast => {
                let at = self.ty_of(args[0]);
                match (at, rt) {
                    (types::F64, types::I64) => {
                        self.get_comp(args[0], 0)?;
                        self.op(0xbd);
                    }
                    (types::I64, types::F64) => {
                        self.get_comp(args[0], 0)?;
                        self.op(0xbf);
                    }
                    (types::F32, t) if t.is_int() && t.bits() <= 32 => {
                        self.get_comp(args[0], 0)?;
                        self.op(0xbc);
                        self.op(0xad);
                        self.mask_w(t.bits());
                    }
                    (t, types::F32) if t.is_int() && t.bits() <= 32 => {
                        self.get_comp(args[0], 0)?;
                        self.op(0xa7);
                        self.op(0xbe);
                    }
                    _ => return Err(format!("bitcast {at} -> {rt} unsupported")),
                }
                self.set_results(results)
            }
            _ => Err(format!("unsupported opcode {opcode:?}")),
        }
    }
    fn unordered(&mut self, args: &[Value], at: Type) -> Result<(), String> {
        let ne: u8 = if at == types::F32 { 0x5c } else { 0x62 };
        self.get_comp(args[0], 0)?;
        self.get_comp(args[0], 0)?;
        self.op(ne);
        self.get_comp(args[1], 0)?;
        self.get_comp(args[1], 0)?;
        self.op(ne);
        self.op(0x72);
        Ok(())
    }
}
