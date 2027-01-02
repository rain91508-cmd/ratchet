//! Descriptor tables as C data (batch 13b): converts
//! the runtime-ABI sidecar block (the same JSON the
//! wasm sidecar carries, batch 12a) into descriptors.c
//! for the C host driver (frontend/host/ratchet-host.h).
//! Layout word values are finalized here: canonical
//! values from the sidecar plus host-computed layouts
//! for uncovered types (`Sim` 64/8 in-band id+magic,
//! `io::Error` 32/8), mirroring the JS host's
//! computeLayouts/layoutValue (ratchet-host.mjs) so the
//! C and JS hosts supply identical descriptor tables.

use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

fn s(v: &Value) -> &str {
    v.as_str().unwrap_or("")
}
fn u(v: &Value) -> u64 {
    v.as_u64().unwrap_or(0)
}
fn i(v: &Value) -> i64 {
    v.as_i64().unwrap_or(0)
}
fn b(v: &Value) -> bool {
    v.as_bool().unwrap_or(false)
}
fn arr<'a>(v: &'a Value) -> &'a [Value] {
    v.as_array().map(|a| a.as_slice()).unwrap_or(&[])
}
fn cstr(text: &str) -> String {
    let mut out = String::from("\"");
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\x{:02x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
fn loc_c(v: &Value) -> String {
    if v.is_null() {
        "{NULL, 0}".to_string()
    } else {
        format!("{{{}, {}}}", cstr(s(&v["file"])), u(&v["line"]))
    }
}
fn cstr_opt(v: &Value) -> String {
    if v.is_null() {
        "NULL".to_string()
    } else {
        cstr(s(v))
    }
}

// ---- host layout computation (port of ratchet-host.mjs) ----

#[derive(Clone, Default)]
struct Lay {
    size: u64,
    align: u64,
    field_offsets: Vec<(String, u64)>,
}

fn align_up(v: u64, a: u64) -> u64 {
    if a <= 1 {
        v
    } else {
        v.div_ceil(a) * a
    }
}

struct Layouts<'a> {
    types: HashMap<String, Lay>,
    type_by_key: HashMap<&'a str, &'a Value>,
    structs: HashMap<&'a str, &'a Value>,
    enums: HashMap<&'a str, &'a Value>,
    visiting: HashSet<String>,
}

impl Layouts<'_> {
    fn layout_of_key(&mut self, key: &str) -> Option<Lay> {
        if let Some(l) = self.types.get(key) {
            return Some(l.clone());
        }
        let Some(t) = self.type_by_key.get(key).copied() else {
            // Handle/caller types may not appear in the
            // type table; their canonical size is fixed.
            if ["h_", "c_", "lc_", "probe_", "pr_", "ps_"]
                .iter()
                .any(|p| key.starts_with(p))
            {
                let lay = Lay {
                    size: 16,
                    align: 8,
                    field_offsets: Vec::new(),
                };
                self.types.insert(key.to_string(), lay.clone());
                return Some(lay);
            }
            return None;
        };
        if !self.visiting.insert(key.to_string()) {
            return None;
        }
        let lay = self.layout_of_ty(&t["ty"]);
        self.visiting.remove(key);
        if let Some(l) = &lay {
            self.types.insert(key.to_string(), l.clone());
        }
        lay
    }

    fn struct_layout(&mut self, name: &str) -> Option<Lay> {
        let sd = self.structs.get(name).copied()?;
        if b(&sd["is_generic"]) {
            return None;
        }
        let mut off = 0u64;
        let mut align = 1u64;
        let mut offsets = Vec::new();
        for f in arr(&sd["fields"]) {
            let fl = self.layout_of_key(s(&f["ty_key"]))?;
            off = align_up(off, fl.align);
            offsets.push((s(&f["name"]).to_string(), off));
            off += fl.size;
            align = align.max(fl.align);
        }
        Some(Lay {
            size: align_up(off, align),
            align,
            field_offsets: offsets,
        })
    }

    fn tagged(payload: Lay) -> Lay {
        let poff = align_up(4, payload.align);
        let align = 4.max(payload.align);
        Lay {
            size: align_up(poff + payload.size, align),
            align,
            field_offsets: Vec::new(),
        }
    }

    fn layout_of_ty(&mut self, ty: &Value) -> Option<Lay> {
        let plain = |size: u64, align: u64| Lay {
            size,
            align,
            field_offsets: Vec::new(),
        };
        if let Some(name) = ty.as_str() {
            return match name {
                "Bool" => Some(plain(1, 1)),
                "Unit" => Some(plain(0, 1)),
                "String" => Some(plain(24, 8)),
                _ => None,
            };
        }
        let obj = ty.as_object()?;
        let (kind, v) = obj.iter().next()?;
        match kind.as_str() {
            "Int" => {
                let size = u(&v["bits"]) / 8;
                Some(plain(size, size))
            }
            "Float" => {
                let size = u(v) / 8;
                Some(plain(size, size))
            }
            "Char" => Some(plain(4, 4)),
            "Bits" => Some(plain(64, 8)),
            "Opaque" => {
                let name = s(v);
                if name == "Sim" {
                    Some(plain(64, 8))
                } else if name.contains("io::Error") {
                    Some(plain(32, 8))
                } else {
                    None
                }
            }
            "Struct" => self.struct_layout(s(v)),
            "Enum" => {
                let ed = self.enums.get(s(v)).copied()?;
                if b(&ed["is_generic"]) {
                    return None;
                }
                let mut max_payload = 0u64;
                let mut payload_align = 1u64;
                for variant in arr(&ed["variants"]) {
                    let mut off = 0u64;
                    let mut al = 1u64;
                    for fty in arr(&variant["fields"]) {
                        let fl = self.layout_of_ty(fty)?;
                        off = align_up(off, fl.align);
                        off += fl.size;
                        al = al.max(fl.align);
                    }
                    max_payload = max_payload.max(align_up(off, al));
                    payload_align = payload_align.max(al);
                }
                if max_payload == 0 {
                    Some(plain(4, 4))
                } else {
                    Some(Self::tagged(plain(max_payload, payload_align)))
                }
            }
            "Option" => Some(Self::tagged(self.layout_of_ty(v)?)),
            "Result" => {
                let a = self.layout_of_ty(&v[0])?;
                let bb = self.layout_of_ty(&v[1])?;
                Some(Self::tagged(plain(
                    a.size.max(bb.size),
                    a.align.max(bb.align),
                )))
            }
            "Array" => {
                let elem = self.layout_of_ty(&v[0])?;
                let len = v[1].get("Const")?.as_u64()?;
                Some(plain(elem.size * len, elem.align))
            }
            "Tuple" => {
                let mut off = 0u64;
                let mut align = 1u64;
                let mut offsets = Vec::new();
                for (idx, ety) in arr(v).iter().enumerate() {
                    let fl = self.layout_of_ty(ety)?;
                    off = align_up(off, fl.align);
                    offsets.push((format!("f{idx}"), off));
                    off += fl.size;
                    align = align.max(fl.align);
                }
                Some(Lay {
                    size: align_up(off, align),
                    align,
                    field_offsets: offsets,
                })
            }
            "Vec" | "VecDeque" | "HashMap" => {
                let size = match kind.as_str() {
                    "Vec" => 24,
                    "VecDeque" => 32,
                    _ => 48,
                };
                Some(plain(size, 8))
            }
            "Box" | "Ref" | "RefMut" => Some(plain(8, 8)),
            "Slice" | "Str" => Some(plain(16, 8)),
            "Caller" | "LatencyCaller" | "CompHandle" | "Probe" | "ProbeState" => {
                Some(plain(16, 8))
            }
            // Probe payload: layout is exactly the inner
            // type's (zero-width only in SV/formal/FST).
            "ProbeVal" => self.layout_of_ty(v),
            "Pending" | "Next" | "Poison" => {
                let inner = self.layout_of_ty(v)?;
                let flags = if kind == "Pending" { 2 } else { 1 };
                Some(plain(
                    align_up(inner.size + flags, inner.align),
                    inner.align,
                ))
            }
            "PendingBatch" => {
                let inner = self.layout_of_ty(&v[0])?;
                let len = v[1].get("Const")?.as_u64()?;
                let len_off = align_up(len * inner.size, 8);
                Some(plain(len_off + 16, inner.align.max(8)))
            }
            _ => None,
        }
    }
}

fn compute_layouts(runtime: &Value) -> HashMap<String, Lay> {
    let mut lx = Layouts {
        types: HashMap::new(),
        type_by_key: arr(&runtime["types"])
            .iter()
            .map(|t| (s(&t["key"]), t))
            .collect(),
        structs: arr(&runtime["structs"])
            .iter()
            .map(|x| (s(&x["name"]), x))
            .collect(),
        enums: arr(&runtime["enums"])
            .iter()
            .map(|x| (s(&x["name"]), x))
            .collect(),
        visiting: HashSet::new(),
    };
    for t in arr(&runtime["types"]) {
        if !t["canonical"].is_null() {
            lx.types.insert(
                s(&t["key"]).to_string(),
                Lay {
                    size: u(&t["canonical"]["size"]),
                    align: u(&t["canonical"]["align"]),
                    field_offsets: arr(&t["canonical"]["field_offsets"])
                        .iter()
                        .map(|p| (s(&p[0]).to_string(), u(&p[1])))
                        .collect(),
                },
            );
        }
    }
    for t in arr(&runtime["types"]) {
        let key = s(&t["key"]).to_string();
        let _ = lx.layout_of_key(&key);
    }
    lx.types
}

/// Final layout-table word for one sidecar layout field
/// (port of the JS host's layoutValue).
fn layout_value(field: &Value, types: &HashMap<String, Lay>) -> u64 {
    if let Some(v) = field["canonical_value"].as_u64() {
        return v;
    }
    let key = s(&field["key"]);
    let Some(rest) = key.strip_prefix("ty.") else {
        return 0;
    };
    if let Some(k) = rest.strip_suffix(".size") {
        return types.get(k).map(|l| l.size).unwrap_or(0);
    }
    if let Some(k) = rest.strip_suffix(".align") {
        return types.get(k).map(|l| l.align).unwrap_or(0);
    }
    if let Some(mid) = rest.strip_suffix(".off") {
        if let Some((k, fname)) = mid.rsplit_once(".f.") {
            return types
                .get(k)
                .and_then(|l| {
                    l.field_offsets
                        .iter()
                        .find(|(n, _)| n == fname)
                        .map(|(_, o)| *o)
                })
                .unwrap_or(0);
        }
        // Tuple field ty.<key>.f<i>.off
        if let Some((k, f)) = mid.rsplit_once('.') {
            if f.starts_with('f') && f[1..].chars().all(|c| c.is_ascii_digit()) {
                return types
                    .get(k)
                    .and_then(|l| {
                        l.field_offsets
                            .iter()
                            .find(|(n, _)| n == f)
                            .map(|(_, o)| *o)
                    })
                    .unwrap_or(0);
            }
        }
    }
    0
}

// ---- summary ref decoding (port of decodeSummaryRefs) ----

fn summary_kind(kind: &str) -> Option<&'static str> {
    Some(match kind {
        "valid_tests" => "CL_SUM_VALID_TESTS",
        "peeks" => "CL_SUM_PEEKS",
        "consumed_tests" => "CL_SUM_CONSUMED_TESTS",
        "control_tests" => "CL_SUM_CONTROL_TESTS",
        "batch_pushes" => "CL_SUM_BATCH_PUSHES",
        "batch_check" => "CL_SUM_BATCH_CHECKS",
        "set_writes" => "CL_SUM_SET_WRITES",
        "consume_writes" => "CL_SUM_CONSUME_WRITES",
        "payload_writes" => "CL_SUM_PAYLOAD_WRITES",
        "takes" => "CL_SUM_TAKES",
        "gets" => "CL_SUM_GETS",
        "field_reads" => "CL_SUM_FIELD_READS",
        "const_reads" => "CL_SUM_CONST_READS",
        "field_writes" => "CL_SUM_FIELD_WRITES",
        "helper_mut" => "CL_SUM_HELPER_MUT",
        "helper_ref" => "CL_SUM_HELPER_REF",
        "helper_mut_fields" => "CL_SUM_HELPER_MUT_FIELDS",
        "helper_writes" => "CL_SUM_HELPER_WRITES",
        "helper_call" => "CL_SUM_HELPER_CALL",
        "call" => "CL_SUM_CALL",
        "consume_before_set" => "CL_SUM_CONSUME_BEFORE_SET",
        "ghost_updates" => "CL_SUM_GHOST_UPDATES",
        _ => return None,
    })
}

fn slot_parts(text: &str) -> (String, &'static str, i64) {
    if let Some(at) = text.rfind('@') {
        let (field, rest) = (&text[..at], &text[at + 1..]);
        if rest == "family" {
            return (field.to_string(), "CL_ELEM_FAMILY", 0);
        }
        if let Ok(n) = rest.parse::<i64>() {
            if rest.chars().all(|c| c.is_ascii_digit()) {
                return (field.to_string(), "CL_ELEM_INDEX", n);
            }
        }
    }
    (text.to_string(), "CL_ELEM_WHOLE", 0)
}

fn summary_ref_c(r: &str) -> String {
    let (kind, rest) = r.split_once(':').unwrap_or((r, ""));
    let ckind = summary_kind(kind).unwrap_or("CL_SUM_HELPER_CALL");
    if kind == "call" {
        if let Some(c2) = rest.rfind(':') {
            let (field, elem_kind, elem) = slot_parts(&rest[..c2]);
            let form = match &rest[c2 + 1..] {
                "Call" => "CL_CALL_CALL",
                "TryCall" => "CL_CALL_TRY_CALL",
                "Rdy" => "CL_CALL_RDY",
                "RespValid" => "CL_CALL_RESP_VALID",
                "Resp" => "CL_CALL_RESP",
                _ => "CL_CALL_CALL",
            };
            return format!(
                "{{{ckind}, {}, {elem_kind}, {elem}, {form}}}",
                cstr(&field)
            );
        }
    }
    let str_kinds = [
        "field_reads",
        "const_reads",
        "field_writes",
        "helper_mut",
        "helper_ref",
    ];
    if str_kinds.contains(&kind) {
        format!("{{{ckind}, {}, CL_ELEM_WHOLE, 0, 0}}", cstr(rest))
    } else {
        let (field, elem_kind, elem) = slot_parts(rest);
        format!(
            "{{{ckind}, {}, {elem_kind}, {elem}, 0}}",
            cstr(&field)
        )
    }
}

// ---- C table emission ----

struct Gen {
    out: String,
    externs: BTreeSet<String>,
    counter: usize,
}

impl Gen {
    fn fresh(&mut self, prefix: &str) -> String {
        self.counter += 1;
        format!("cl_{prefix}_{}", self.counter)
    }
    fn fn_ptr(&mut self, symbol: &Value, cast: &str) -> String {
        if symbol.is_null() || s(symbol).is_empty() {
            return "NULL".to_string();
        }
        let name = s(symbol).to_string();
        self.externs.insert(name.clone());
        format!("({cast}){name}")
    }
    fn str_array(&mut self, items: &[Value]) -> (String, usize) {
        if items.is_empty() {
            return ("NULL".to_string(), 0);
        }
        let name = self.fresh("strs");
        let body: Vec<String> = items.iter().map(|x| cstr(s(x))).collect();
        self.out.push_str(&format!(
            "static const char *const {name}[] = {{{}}};\n",
            body.join(", ")
        ));
        (name, items.len())
    }
    fn summary_array(&mut self, refs: &Value) -> (String, usize) {
        let items = arr(refs);
        if items.is_empty() {
            return ("NULL".to_string(), 0);
        }
        let name = self.fresh("sum");
        self.out
            .push_str(&format!("static const ClSummaryRef {name}[] = {{\n"));
        for r in items {
            self.out.push_str(&format!("  {},\n", summary_ref_c(s(r))));
        }
        self.out.push_str("};\n");
        (name, items.len())
    }
    fn leaf_array(&mut self, leaves: &Value) -> (String, usize) {
        let items = arr(leaves);
        if items.is_empty() {
            return ("NULL".to_string(), 0);
        }
        let mut rows = Vec::new();
        for l in items {
            let (enums, n_enums) = self.str_array(arr(&l["enum_names"]));
            let conds = arr(&l["conds"]);
            let (conds_name, n_conds) = if conds.is_empty() {
                ("NULL".to_string(), 0)
            } else {
                let n = self.fresh("conds");
                let body: Vec<String> = conds
                    .iter()
                    .map(|c| format!("{{{}ULL, {}ULL, {}}}", u(&c[0]), u(&c[1]), i(&c[2])))
                    .collect();
                self.out.push_str(&format!(
                    "static const ClLeafCond {n}[] = {{{}}};\n",
                    body.join(", ")
                ));
                (n, conds.len())
            };
            let tag_map = arr(&l["tag_map"]);
            let (tag_name, n_tag) = if tag_map.is_empty() {
                ("NULL".to_string(), 0)
            } else {
                let n = self.fresh("tagmap");
                let body: Vec<String> =
                    tag_map.iter().map(|x| format!("{}", i(x))).collect();
                self.out.push_str(&format!(
                    "static const int64_t {n}[] = {{{}}};\n",
                    body.join(", ")
                ));
                (n, tag_map.len())
            };
            rows.push(format!(
                "{{{}, {}, {}, {enums}, {n_enums}, {}ULL, {}ULL, {}, {conds_name}, {n_conds}, {tag_name}, {n_tag}, {}}}",
                cstr_opt(&l["path"]),
                u(&l["width"]),
                i(&l["kind"]),
                u(&l["offset"]),
                u(&l["byte_len"]),
                i(&l["mode"]),
                loc_c(&l["loc"]),
            ));
        }
        let name = self.fresh("leaves");
        self.out.push_str(&format!(
            "static const ClTraceLeaf {name}[] = {{\n  {},\n}};\n",
            rows.join(",\n  ")
        ));
        (name, items.len())
    }
}

/// Generate descriptors.c from the runtime sidecar block
/// plus the fault table.
pub fn descriptors_c(runtime: &Value, faults: &[(i32, String)]) -> String {
    let types = compute_layouts(runtime);
    let mut g = Gen {
        out: String::new(),
        externs: BTreeSet::new(),
        counter: 0,
    };
    g.out.push_str(
        "/* Generated by ratchet-frontend (batch 13b): descriptor\n\
          * tables as C data for the C host driver. Do not edit.\n\
          *\n\
          * Host ABI (docs/FRONTEND_RUNTIME_EMIT.md \"Host ABI\";\n\
          * machine-readable form: wasm sidecar runtime.abi):\n\
          * no compiled main -- call the TB construct plain\n\
          * method (cl_plain_methods table below), Sim passed\n\
          * by reference (cell containing the sim cell address),\n\
          * then elaborate/tick via the C host. Canonical\n\
          * container headers (u64 words, in order):\n",
    );
    // Container layouts from runtime.abi.containers so the
    // NO_STUB artifact states field order in-band; external
    // hosts must not guess (Vec is {cap,ptr,len}, not
    // {ptr,len,cap}).
    for c in arr(&runtime["abi"]["containers"]) {
        let fields: Vec<String> = arr(&c["fields"])
            .iter()
            .map(|f| format!("{}@{}", s(&f["name"]), u(&f["offset"])))
            .collect();
        g.out.push_str(&format!(
            " *   {} ({}): size {} align {}, fields {}\n",
            s(&c["name"]),
            s(&c["rust_type"]),
            u(&c["size"]),
            u(&c["align"]),
            fields.join(", "),
        ));
    }
    g.out.push_str(" */\n#include \"ratchet-host.h\"\n\n");

    // Layout word table.
    let layout_fields = arr(&runtime["layout_fields"]);
    g.out.push_str("const uint64_t cl_layout_table[] = {\n");
    for (idx, f) in layout_fields.iter().enumerate() {
        if idx % 8 == 0 {
            g.out.push_str("  ");
        }
        let v = if f.is_null() {
            0
        } else {
            layout_value(f, &types)
        };
        g.out.push_str(&format!("{v}ULL, "));
        if idx % 8 == 7 {
            g.out.push('\n');
        }
    }
    g.out.push_str("\n};\n");
    g.out.push_str(&format!(
        "const uint32_t cl_layout_table_len = {};\n\n",
        layout_fields.len()
    ));

    // Component descriptors.
    let mut desc_rows = Vec::new();
    for d in arr(&runtime["descriptors"]) {
        // fields
        let fields = arr(&d["fields"]);
        let fields_name = if fields.is_empty() {
            "NULL".to_string()
        } else {
            let n = g.fresh("fields");
            g.out
                .push_str(&format!("static const ClFieldDesc {n}[] = {{\n"));
            for f in fields {
                let offset = if f["offset"].is_null() {
                    -1
                } else {
                    u(&f["offset"]) as i64
                };
                g.out.push_str(&format!(
                    "  {{{}, {}, {}, {}, {}ULL, {offset}, {}ULL, {}, {}, {}, {}}},\n",
                    cstr(s(&f["name"])),
                    cstr(s(&f["class"])),
                    cstr_opt(&f["vis"]),
                    cstr(s(&f["shape"])),
                    u(&f["shape_len"]),
                    u(&f["size"]),
                    i32::from(b(&f["batch"])),
                    cstr_opt(&f["paired_state"]),
                    cstr(s(&f["ty_key"])),
                    loc_c(&f["loc"]),
                ));
            }
            g.out.push_str("};\n");
            n
        };
        // caller fields
        let cfs = arr(&d["caller_fields"]);
        let cfs_name = if cfs.is_empty() {
            "NULL".to_string()
        } else {
            let n = g.fresh("caller_fields");
            g.out
                .push_str(&format!("static const ClCallerFieldDesc {n}[] = {{\n"));
            for f in cfs {
                let offset = if f["offset"].is_null() {
                    -1
                } else {
                    u(&f["offset"]) as i64
                };
                g.out.push_str(&format!(
                    "  {{{}, {offset}, {}ULL, {}ULL, {}}},\n",
                    cstr(s(&f["name"])),
                    u(&f["elems"]),
                    u(&f["stride"]),
                    loc_c(&f["loc"]),
                ));
            }
            g.out.push_str("};\n");
            n
        };
        // methods
        let methods = arr(&d["methods"]);
        let methods_name = if methods.is_empty() {
            "NULL".to_string()
        } else {
            let mut rows = Vec::new();
            for m in methods {
                let (arg_leaves, n_arg) = g.leaf_array(&m["arg_leaves"]);
                let (ret_leaves, n_ret) = g.leaf_array(&m["ret_leaves"]);
                let (resp_leaves, n_resp) = g.leaf_array(&m["resp_leaves"]);
                let (summary, n_summary) = g.summary_array(&m["summary_refs"]);
                let (guard, n_guard) = g.summary_array(&m["guard_summary_refs"]);
                let call_fn = g.fn_ptr(&m["call_symbol"], "ClCallFn");
                let rdy_fn = g.fn_ptr(&m["rdy_symbol"], "ClRdyFn");
                let advance_fn = g.fn_ptr(&m["advance_symbol"], "ClLatencyFn");
                let clear_fn = g.fn_ptr(&m["clear_symbol"], "ClLatencyFn");
                let (latency, cycles, kind) = if m["latency"].is_null() {
                    (0, 0, "NULL".to_string())
                } else {
                    (
                        1,
                        u(&m["latency"]["cycles"]),
                        cstr(s(&m["latency"]["kind"])),
                    )
                };
                rows.push(format!(
                    "{{{}, {}, {}, {latency}, {cycles}ULL, {kind}, {call_fn}, {rdy_fn}, {advance_fn}, {clear_fn}, {}, {}ULL, {}ULL, {}ULL, {}ULL, {arg_leaves}, {n_arg}, {ret_leaves}, {n_ret}, {resp_leaves}, {n_resp}, {summary}, {n_summary}, {guard}, {n_guard}, {}}}",
                    cstr(s(&m["name"])),
                    i32::from(b(&m["family"])),
                    cstr_opt(&m["vis"]),
                    i32::from(b(&m["tramp_compiled"])),
                    u(&m["resp_size"]),
                    u(&m["resp_align"]),
                    u(&m["entry_stride"]),
                    u(&m["payload_off"]),
                    loc_c(&m["loc"]),
                ));
            }
            let n = g.fresh("methods");
            g.out.push_str(&format!(
                "static const ClMethodDesc {n}[] = {{\n  {},\n}};\n",
                rows.join(",\n  ")
            ));
            n
        };
        // actions
        let actions = arr(&d["actions"]);
        let actions_name = if actions.is_empty() {
            "NULL".to_string()
        } else {
            let mut rows = Vec::new();
            for a in actions {
                let (summary, n_summary) = g.summary_array(&a["summary_refs"]);
                let exec_fn = g.fn_ptr(&a["exec_symbol"], "ClTrampFn");
                rows.push(format!(
                    "{{{}, {}, {exec_fn}, {}, {summary}, {n_summary}, {}}}",
                    cstr(s(&a["name"])),
                    cstr(s(&a["kind"])),
                    i32::from(b(&a["exec_compiled"])),
                    loc_c(&a["loc"]),
                ));
            }
            let n = g.fresh("actions");
            g.out.push_str(&format!(
                "static const ClActionDesc {n}[] = {{\n  {},\n}};\n",
                rows.join(",\n  ")
            ));
            n
        };
        // probes
        let probes = arr(&d["probes"]);
        let probes_name = if probes.is_empty() {
            "NULL".to_string()
        } else {
            let mut rows = Vec::new();
            for p in probes {
                let sample_fn = g.fn_ptr(&p["sample_symbol"], "ClTrampFn");
                let apply_fn = g.fn_ptr(&p["apply_symbol"], "ClTrampFn");
                let clear_fn = g.fn_ptr(&p["clear_force_symbol"], "ClTrampFn");
                rows.push(format!(
                    "{{{}, {}, {}, {}, {}, {}, {sample_fn}, {apply_fn}, {clear_fn}, {}}}",
                    cstr(s(&p["name"])),
                    cstr(s(&p["layer"])),
                    i32::from(b(&p["rw"])),
                    i32::from(b(&p["apply_at_end"])),
                    cstr_opt(&p["target"]),
                    i32::from(b(&p["state"])),
                    loc_c(&p["loc"]),
                ));
            }
            let n = g.fresh("probes");
            // Stateful probes: sample/clear_force symbols
            // are the compiled no-op trampolines and apply
            // is NULL, so calling them is safe. Name them
            // in a comment as well as the state flag.
            let stateful: Vec<&str> = probes
                .iter()
                .filter(|p| b(&p["state"]))
                .map(|p| s(&p["name"]))
                .collect();
            if !stateful.is_empty() {
                g.out.push_str(&format!(
                    "/* stateful probes (sample/clear_force are no-ops, apply NULL): {} */\n",
                    stateful.join(", ")
                ));
            }
            g.out.push_str(&format!(
                "static const ClProbeDesc {n}[] = {{\n  {},\n}};\n",
                rows.join(",\n  ")
            ));
            n
        };
        // trace sections
        let sections = arr(&d["trace_fields"]);
        let sections_name = if sections.is_empty() {
            "NULL".to_string()
        } else {
            let mut rows = Vec::new();
            for sec in sections {
                let repeats = arr(&sec["repeats"]);
                let (repeats_name, n_repeats) = if repeats.is_empty() {
                    ("NULL".to_string(), 0)
                } else {
                    let n = g.fresh("repeats");
                    let body: Vec<String> = repeats
                        .iter()
                        .map(|r| {
                            let count = if r["count"].is_null() {
                                -1
                            } else {
                                u(&r["count"]) as i64
                            };
                            format!("{{{count}, {}ULL}}", u(&r["stride"]))
                        })
                        .collect();
                    g.out.push_str(&format!(
                        "static const ClTraceRepeat {n}[] = {{{}}};\n",
                        body.join(", ")
                    ));
                    (n, repeats.len())
                };
                let (leaves, n_leaves) = g.leaf_array(&sec["leaves"]);
                rows.push(format!(
                    "{{{}, {}, {}, {}ULL, {}ULL, {repeats_name}, {n_repeats}, {leaves}, {n_leaves}}}",
                    cstr(s(&sec["name"])),
                    cstr(s(&sec["class"])),
                    i(&sec["repeat_kind"]),
                    u(&sec["base_offset"]),
                    u(&sec["aux_offset"]),
                ));
            }
            let n = g.fresh("trace_fields");
            g.out.push_str(&format!(
                "static const ClTraceSection {n}[] = {{\n  {},\n}};\n",
                rows.join(",\n  ")
            ));
            n
        };
        // contracts (batch 13d descriptor form; may be absent)
        let contracts = arr(&d["contracts"]);
        let contracts_name = if contracts.is_empty() {
            "NULL".to_string()
        } else {
            let mut rows = Vec::new();
            for c in contracts {
                let bound = arr(&c["bound"]);
                let keys: Vec<Value> = bound.iter().map(|p| p[0].clone()).collect();
                let vals: Vec<Value> = bound.iter().map(|p| p[1].clone()).collect();
                let (keys_name, n_bound) = g.str_array(&keys);
                let (vals_name, _) = g.str_array(&vals);
                rows.push(format!(
                    "{{{}, {}, {keys_name}, {vals_name}, {n_bound}}}",
                    cstr(s(&c["interface"])),
                    cstr(s(&c["method"])),
                ));
            }
            let n = g.fresh("contracts");
            g.out.push_str(&format!(
                "static const ClContract {n}[] = {{\n  {},\n}};\n",
                rows.join(",\n  ")
            ));
            n
        };
        let reset_fn = g.fn_ptr(&d["reset_symbol"], "ClTrampFn");
        let auto_commit_fn = g.fn_ptr(&d["auto_commit_symbol"], "ClTrampFn");
        let clear_fn = g.fn_ptr(&d["clear_symbol"], "ClTrampFn");
        desc_rows.push(format!(
            "{{{}, {}, {}, {}ULL, {}ULL, {}, {}, {}, {}, {fields_name}, {}, {cfs_name}, {}, {methods_name}, {}, {actions_name}, {}, {reset_fn}, {auto_commit_fn}, {clear_fn}, {probes_name}, {}, {sections_name}, {}, {contracts_name}, {}, {}}}",
            cstr(s(&d["mangled"])),
            cstr_opt(&d["name"]),
            cstr_opt(&d["synth"]),
            u(&d["instance_size"]),
            u(&d["instance_align"]),
            i32::from(b(&d["generic_add_named"])),
            i32::from(b(&d["hook_compiled"])),
            i32::from(b(&d["complete"])),
            i32::from(b(&d["trace_covered"])),
            fields.len(),
            cfs.len(),
            methods.len(),
            actions.len(),
            probes.len(),
            sections.len(),
            contracts.len(),
            loc_c(&d["loc"]),
        ));
    }
    if desc_rows.is_empty() {
        g.out.push_str(
            "const ClCompDesc cl_descriptors[1] = {{0}};\n\
             const uint32_t cl_n_descriptors = 0;\n\n",
        );
    } else {
        g.out.push_str(&format!(
            "const ClCompDesc cl_descriptors[] = {{\n  {},\n}};\n",
            desc_rows.join(",\n  ")
        ));
        g.out.push_str(&format!(
            "const uint32_t cl_n_descriptors = {};\n\n",
            desc_rows.len()
        ));
    }

    // Format shims + definitions.
    let shims = arr(&runtime["format_shims"]);
    let mut shim_rows = Vec::new();
    for (idx, sh) in shims.iter().enumerate() {
        let (keys, n_keys) = g.str_array(arr(&sh["arg_ty_keys"]));
        shim_rows.push(format!(
            "{{{}, {}, {keys}, {n_keys}}}",
            cstr(s(&sh["name"])),
            cstr(s(&sh["format"])),
        ));
        let name = s(&sh["name"]);
        let params: Vec<String> = (0..n_keys).map(|k| format!("void *a{k}")).collect();
        let args: Vec<String> = (0..n_keys).map(|k| format!("a{k}")).collect();
        let all_params = if params.is_empty() {
            "void *out".to_string()
        } else {
            format!("{}, void *out", params.join(", "))
        };
        g.out.push_str(&format!(
            "void {name}({all_params}) {{\n  void *args[] = {{{}}};\n  cl_host_format({idx}, args, out);\n}}\n",
            if args.is_empty() {
                "NULL".to_string()
            } else {
                args.join(", ")
            }
        ));
    }
    if shim_rows.is_empty() {
        g.out.push_str(
            "const ClFormatShim cl_format_shims[1] = {{0}};\n\
             const uint32_t cl_n_format_shims = 0;\n\n",
        );
    } else {
        g.out.push_str(&format!(
            "const ClFormatShim cl_format_shims[] = {{\n  {},\n}};\n\
             const uint32_t cl_n_format_shims = {};\n\n",
            shim_rows.join(",\n  "),
            shim_rows.len()
        ));
    }

    // Plain methods.
    let plain = arr(&runtime["plain_methods"]);
    let mut plain_rows = Vec::new();
    for m in plain {
        let arg_keys: Vec<Value> = arr(&m["args"])
            .iter()
            .map(|a| a["ty_key"].clone())
            .collect();
        let (keys, n_keys) = g.str_array(&arg_keys);
        let fn_ptr = g.fn_ptr(&m["symbol"], "ClMethodFn");
        plain_rows.push(format!(
            "{{{}, {}, {}, {keys}, {n_keys}, {}, {fn_ptr}}}",
            cstr(s(&m["comp"])),
            cstr(s(&m["name"])),
            cstr(s(&m["self_kind"])),
            cstr(s(&m["ret_key"])),
        ));
    }
    if plain_rows.is_empty() {
        g.out.push_str(
            "const ClPlainMethod cl_plain_methods[1] = {{0}};\n\
             const uint32_t cl_n_plain_methods = 0;\n\n",
        );
    } else {
        g.out.push_str(&format!(
            "const ClPlainMethod cl_plain_methods[] = {{\n  {},\n}};\n\
             const uint32_t cl_n_plain_methods = {};\n\n",
            plain_rows.join(",\n  "),
            plain_rows.len()
        ));
    }

    // Type layouts (sorted by key for binary search).
    let mut type_rows: Vec<(&String, &Lay)> = types.iter().collect();
    type_rows.sort_by(|a, b| a.0.cmp(b.0));
    let mut rows = Vec::new();
    for (key, lay) in &type_rows {
        let (offsets_name, n_offsets) = if lay.field_offsets.is_empty() {
            ("NULL".to_string(), 0)
        } else {
            let n = g.fresh("offsets");
            let body: Vec<String> = lay
                .field_offsets
                .iter()
                .map(|(fname, off)| format!("{{{}, {off}ULL}}", cstr(fname)))
                .collect();
            g.out.push_str(&format!(
                "static const ClFieldOffset {n}[] = {{{}}};\n",
                body.join(", ")
            ));
            (n, lay.field_offsets.len())
        };
        rows.push(format!(
            "{{{}, {}ULL, {}ULL, {offsets_name}, {n_offsets}}}",
            cstr(key),
            lay.size,
            lay.align,
        ));
    }
    if rows.is_empty() {
        g.out.push_str(
            "const ClTypeLayout cl_type_layouts[1] = {{0}};\n\
             const uint32_t cl_n_type_layouts = 0;\n\n",
        );
    } else {
        g.out.push_str(&format!(
            "const ClTypeLayout cl_type_layouts[] = {{\n  {},\n}};\n\
             const uint32_t cl_n_type_layouts = {};\n\n",
            rows.join(",\n  "),
            rows.len()
        ));
    }

    // Model source contents for KDB source locations.
    let source_files = arr(&runtime["source_files"]);
    if source_files.is_empty() {
        g.out.push_str(
            "const ClSourceFile cl_source_files[1] = {{0}};\n\
             const uint32_t cl_n_source_files = 0;\n\n",
        );
    } else {
        g.out.push_str("const ClSourceFile cl_source_files[] = {\n");
        for sf in source_files {
            let content = s(&sf["content"]);
            let mut lit = String::new();
            for chunk in content.split_inclusive('\n') {
                lit.push_str(&cstr(chunk));
                lit.push_str("\n    ");
            }
            if lit.is_empty() {
                lit = "\"\"".to_string();
            }
            g.out.push_str(&format!(
                "  {{{}, {lit}}},\n",
                cstr(s(&sf["path"])),
            ));
        }
        g.out.push_str("};\n");
        g.out.push_str(&format!(
            "const uint32_t cl_n_source_files = {};\n\n",
            source_files.len()
        ));
    }

    // Faults (sorted by code for binary search).
    let mut fault_rows: Vec<&(i32, String)> = faults.iter().collect();
    fault_rows.sort_by_key(|f| f.0);
    fault_rows.dedup_by_key(|f| f.0);
    if fault_rows.is_empty() {
        g.out.push_str(
            "const ClFault cl_faults[1] = {{0}};\n\
             const uint32_t cl_n_faults = 0;\n",
        );
    } else {
        g.out.push_str("const ClFault cl_faults[] = {\n");
        for (code, msg) in &fault_rows {
            g.out.push_str(&format!("  {{{code}, {}}},\n", cstr(msg)));
        }
        g.out.push_str("};\n");
        g.out.push_str(&format!(
            "const uint32_t cl_n_faults = {};\n",
            fault_rows.len()
        ));
    }

    // Extern declarations for compiled symbols, hoisted
    // after the include.
    let mut externs = String::new();
    for name in &g.externs {
        externs.push_str(&format!("extern int32_t {name}(void);\n"));
    }
    let marker = "#include \"ratchet-host.h\"\n\n";
    let pos = g.out.find(marker).map(|p| p + marker.len()).unwrap_or(0);
    g.out.insert_str(pos, &format!("{externs}\n"));
    let _ = BTreeMap::<String, ()>::new();
    g.out
}

#[cfg(test)]
mod probe_layout_tests {
    use super::*;

    #[test]
    fn probe_state_and_probe_val_layouts() {
        let mut lx = Layouts {
            types: HashMap::new(),
            type_by_key: HashMap::new(),
            structs: HashMap::new(),
            enums: HashMap::new(),
            visiting: HashSet::new(),
        };
        let ps = lx
            .layout_of_ty(&serde_json::json!({"ProbeState": {"Int": {"bits": 64}}}))
            .unwrap();
        assert_eq!((ps.size, ps.align), (16, 8));
        let pv = lx
            .layout_of_ty(&serde_json::json!({"ProbeVal": {"Int": {"bits": 32}}}))
            .unwrap();
        assert_eq!((pv.size, pv.align), (4, 4));
        let ps_key = lx.layout_of_key("ps_u64").unwrap();
        assert_eq!((ps_key.size, ps_key.align), (16, 8));
    }
}
