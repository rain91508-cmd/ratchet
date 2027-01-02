//! KDB driver-derivation cases (spec §1/§3/§4/§5/§6, docs/KDB.md).
//!
//! Each model isolates one driver rule and asserts the exact driver
//! set (source signal, kind, edge) on the emitted KDB signals, plus
//! the driver line's listing target. The decoder is independent of
//! the emitter (raw-block zstd + generic protobuf), matching the
//! pipeline test's self-verification approach.

use ratchet::{
    bind, bind_latency, cl_component, cl_impl, cl_pure, Caller, LatencyCaller, Next, Pending,
    ClTrace, PendingBatch, Poison, Sim,
};
use std::collections::{HashMap, HashSet};

// ---------- independent decoders ----------

fn varint(b: &[u8], i: &mut usize) -> u64 {
    let mut v = 0u64;
    let mut s = 0;
    loop {
        let byte = b[*i];
        *i += 1;
        v |= ((byte & 0x7f) as u64) << s;
        s += 7;
        if byte & 0x80 == 0 {
            return v;
        }
    }
}

#[derive(Clone, Debug)]
enum Val {
    Var(u64),
    Bytes(Vec<u8>),
}

fn parse_msg(b: &[u8]) -> Vec<(u32, Val)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        let tag = varint(b, &mut i);
        let (field, wire) = ((tag >> 3) as u32, tag & 7);
        match wire {
            0 => out.push((field, Val::Var(varint(b, &mut i)))),
            2 => {
                let n = varint(b, &mut i) as usize;
                out.push((field, Val::Bytes(b[i..i + n].to_vec())));
                i += n;
            }
            w => panic!("unsupported wire type {w}"),
        }
    }
    out
}

fn get<'a>(m: &'a [(u32, Val)], field: u32) -> Vec<&'a Val> {
    m.iter().filter(|(f, _)| *f == field).map(|(_, v)| v).collect()
}
fn get_var(m: &[(u32, Val)], field: u32) -> u64 {
    match get(m, field).first() {
        Some(Val::Var(v)) => *v,
        _ => 0,
    }
}
fn get_str(m: &[(u32, Val)], field: u32) -> String {
    match get(m, field).first() {
        Some(Val::Bytes(b)) => String::from_utf8(b.clone()).expect("utf8 string field"),
        _ => String::new(),
    }
}
fn get_msgs(m: &[(u32, Val)], field: u32) -> Vec<Vec<(u32, Val)>> {
    get(m, field)
        .into_iter()
        .map(|v| match v {
            Val::Bytes(b) => parse_msg(b),
            _ => panic!("field {field} not length-delimited"),
        })
        .collect()
}
fn zstd_raw_decode(frame: &[u8]) -> Vec<u8> {
    assert_eq!(&frame[..4], &[0x28, 0xb5, 0x2f, 0xfd], "zstd magic");
    let desc = frame[4];
    assert_eq!(desc & 0x20, 0x20, "single-segment flag");
    assert_eq!(desc & 0x07, 0, "no checksum/dictionary");
    let fcs_flag = desc >> 6;
    let (fcs_len, fcs) = match fcs_flag {
        0 => (1, frame[5] as u64),
        1 => (2, u16::from_le_bytes([frame[5], frame[6]]) as u64 + 256),
        2 => (4, u32::from_le_bytes(frame[5..9].try_into().unwrap()) as u64),
        _ => (8, u64::from_le_bytes(frame[5..13].try_into().unwrap())),
    };
    let mut i = 5 + fcs_len;
    let mut out = Vec::new();
    loop {
        let h = u32::from_le_bytes([frame[i], frame[i + 1], frame[i + 2], 0]);
        i += 3;
        let (last, ty, size) = (h & 1, (h >> 1) & 3, (h >> 3) as usize);
        assert_eq!(ty, 0, "raw block type");
        assert!(size <= 128 * 1024, "block size within zstd maximum");
        out.extend_from_slice(&frame[i..i + size]);
        i += size;
        if last == 1 {
            break;
        }
    }
    assert_eq!(i, frame.len(), "no trailing bytes after last block");
    assert_eq!(out.len() as u64, fcs, "frame content size matches payload");
    out
}

// ---------- decoded KDB ----------

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Driver {
    gid: u64,
    file: u32,
    line: u32,
    kind: u32,
    edge: bool,
}

struct Module {
    name: String,
    parent: u64,
    signal_defs: Vec<Vec<(u32, Val)>>,
    is_instance: bool,
    def_module: u64,
    start_id: u64,
}

struct Signal {
    gid: u64,
    width: u64,
    drivers: Vec<Driver>,
    decl_file: u32,
    decl_line: u32,
}

struct Kdb {
    /// (path, lines) per KDB file_id (index + 1); file 1
    /// is the generated listing fallback.
    files: Vec<(String, Vec<String>)>,
    signals: HashMap<String, Signal>,
    names: HashMap<u64, String>,
    def_gids: HashSet<u64>,
}

impl Kdb {
    fn decode(bytes: &[u8]) -> Kdb {
        assert_eq!(&bytes[..4], b"CWDK");
        let declared = u32::from_le_bytes(bytes[4..8].try_into().unwrap()) as usize;
        let payload = zstd_raw_decode(&bytes[8..]);
        assert_eq!(declared, payload.len(), "header size = payload length");
        let kb = parse_msg(&payload);
        let contents = get_msgs(&kb, 3);
        let infos = get_msgs(&kb, 2);
        assert_eq!(infos.len(), contents.len(), "file info/content pairing");
        let files: Vec<(String, Vec<String>)> = infos
            .iter()
            .zip(contents.iter())
            .map(|(info, content)| {
                let path = get_str(info, 1);
                let lines = match get(content, 1).first() {
                    Some(Val::Bytes(b)) => String::from_utf8(b.clone())
                        .unwrap()
                        .lines()
                        .map(str::to_string)
                        .collect(),
                    _ => panic!("file content present"),
                };
                (path, lines)
            })
            .collect();
        let modules: Vec<Module> = get_msgs(&kb, 4)
            .into_iter()
            .map(|m| Module {
                name: get_str(&m, 1),
                parent: get_var(&m, 2),
                signal_defs: get_msgs(&m, 4),
                is_instance: get_var(&m, 6) != 0,
                def_module: get_var(&m, 8),
                start_id: get_var(&m, 9),
            })
            .collect();
        let insts = get_msgs(&kb, 6);
        let pool = get_msgs(&kb, 7);
        let full_name = |mi: usize, sig: &str| -> String {
            let mut parts = vec![sig.to_string()];
            let mut cur = mi;
            loop {
                parts.push(modules[cur].name.clone());
                if modules[cur].parent == 0 {
                    break;
                }
                cur = modules[cur].parent as usize - 1;
            }
            parts.reverse();
            parts.join(".")
        };
        let mut signals = HashMap::new();
        let mut names = HashMap::new();
        let mut def_gids = HashSet::new();
        for (mi, m) in modules.iter().enumerate() {
            if m.is_instance {
                let def = &modules[m.def_module as usize - 1];
                for (pos, sd) in def.signal_defs.iter().enumerate() {
                    let gid = m.start_id + pos as u64;
                    let mut name = full_name(mi, &get_str(sd, 2));
                    if let Some(stripped) = name.strip_prefix("TOP.") {
                        name = stripped.to_string();
                    }
                    let inst = &insts[gid as usize];
                    let start = get_var(inst, 6) as usize;
                    let count = get_var(inst, 7) as usize;
                    let drivers = pool[start..start + count]
                        .iter()
                        .map(|d| Driver {
                            gid: get_var(d, 1),
                            file: get_var(d, 5) as u32,
                            line: get_var(d, 2) as u32,
                            kind: get_var(d, 3) as u32,
                            edge: get_var(d, 4) != 0,
                        })
                        .collect();
                    let width = get_var(inst, 3) + 1;
                    let decl = get_msgs(sd, 4);
                    let (decl_file, decl_line) = decl
                        .first()
                        .map(|d| (get_var(d, 1) as u32, get_var(d, 2) as u32))
                        .unwrap_or((0, 0));
                    names.insert(gid, name.clone());
                    assert!(signals
                        .insert(name, Signal { gid, width, drivers, decl_file, decl_line })
                        .is_none());
                }
            } else {
                for (pos, sd) in m.signal_defs.iter().enumerate() {
                    let gid = m.start_id + pos as u64;
                    let name = format!("{}.{}", m.name, get_str(sd, 2));
                    let inst = &insts[gid as usize];
                    let start = get_var(inst, 6) as usize;
                    let count = get_var(inst, 7) as usize;
                    let drivers = pool[start..start + count]
                        .iter()
                        .map(|d| Driver {
                            gid: get_var(d, 1),
                            file: get_var(d, 5) as u32,
                            line: get_var(d, 2) as u32,
                            kind: get_var(d, 3) as u32,
                            edge: get_var(d, 4) != 0,
                        })
                        .collect();
                    let width = get_var(inst, 3) + 1;
                    let decl = get_msgs(sd, 4);
                    let (decl_file, decl_line) = decl
                        .first()
                        .map(|d| (get_var(d, 1) as u32, get_var(d, 2) as u32))
                        .unwrap_or((0, 0));
                    names.insert(gid, name.clone());
                    assert!(signals
                        .insert(name, Signal { gid, width, drivers, decl_file, decl_line })
                        .is_none());
                    def_gids.insert(gid);
                }
            }
        }
        Kdb { files, signals, names, def_gids }
    }

    fn signal(&self, name: &str) -> &Signal {
        self.signals.get(name).unwrap_or_else(|| {
            let mut have: Vec<&String> = self.signals.keys().collect();
            have.sort();
            panic!("missing signal `{name}`; have {have:?}")
        })
    }

    fn source_name(&self, gid: u64) -> String {
        if gid == 0 {
            "CONST".to_string()
        } else {
            self.names.get(&gid).unwrap_or_else(|| panic!("driver gid {gid} not an instance signal")).clone()
        }
    }

    fn driver_set(&self, name: &str) -> HashSet<(String, u32, bool)> {
        self.signal(name)
            .drivers
            .iter()
            .map(|d| (self.source_name(d.gid), d.kind, d.edge))
            .collect()
    }

    fn assert_drivers(&self, name: &str, expected: &[(&str, u32, bool)]) {
        let got = self.driver_set(name);
        let want: HashSet<(String, u32, bool)> =
            expected.iter().map(|(s, k, e)| (s.to_string(), *k, *e)).collect();
        assert_eq!(got, want, "drivers of `{name}`");
    }

    fn line_text(&self, d: &Driver) -> &str {
        let (path, lines) = self
            .files
            .get(d.file as usize - 1)
            .unwrap_or_else(|| panic!("driver file {} out of range", d.file));
        lines.get(d.line as usize - 1).unwrap_or_else(|| {
            panic!("driver line {} out of range in {path}", d.line)
        })
    }

    fn assert_line(&self, name: &str, source: &str, kind: u32, edge: bool, expected_prefix: &str) {
        let sig = self.signal(name);
        let mut found = false;
        for d in &sig.drivers {
            if self.source_name(d.gid) == source && d.kind == kind && d.edge == edge {
                let line = self.line_text(d);
                if d.file == 1 {
                    assert!(
                        line.trim_start().starts_with(expected_prefix),
                        "driver line for `{name}` from `{source}`: expected `{expected_prefix}`, got `{line}`"
                    );
                } else {
                    // Real source: the definition line names the
                    // action/method/field (`fn set_p`, `pub p:`).
                    let entity = expected_prefix
                        .split_whitespace()
                        .nth(1)
                        .unwrap_or(expected_prefix);
                    assert!(
                        line.contains(entity),
                        "driver line for `{name}` from `{source}`: expected `{entity}` in `{line}` ({}:{})",
                        self.files[d.file as usize - 1].0,
                        d.line
                    );
                }
                found = true;
            }
        }
        assert!(found, "no driver `{name}` <- `{source}` kind {kind} edge {edge}");
    }
}

impl Kdb {
    fn assert_invariants(&self) {
        for (name, sig) in &self.signals {
            assert!(sig.width >= 1, "signal `{name}` has zero width");
            if self.def_gids.contains(&sig.gid) {
                assert!(sig.drivers.is_empty(), "definition signal `{name}` has drivers");
                continue;
            }
            assert!(!sig.drivers.is_empty(), "instance signal `{name}` has no driver");
            let mut seen = HashSet::new();
            for d in &sig.drivers {
                assert!(seen.insert(d.clone()), "duplicate driver on `{name}`: {d:?}");
                assert!(
                    d.gid == 0 || self.names.contains_key(&d.gid),
                    "driver gid {} on `{name}` is not an instance signal",
                    d.gid
                );
                assert_ne!(d.gid, sig.gid, "self-driver on `{name}`");
                assert!(
                    matches!(d.kind, 0 | 1 | 2 | 4),
                    "unknown driver kind {} on `{name}`",
                    d.kind
                );
                if d.edge {
                    assert!(
                        matches!(d.kind, 1 | 2),
                        "edge-triggered driver must target field storage: {d:?}"
                    );
                }
                let line = self.line_text(d);
                if d.file != 1 {
                    continue;
                }
                let trimmed = line.trim_start();
                match d.kind {
                    4 => assert!(
                        trimmed.starts_with("action ") || trimmed.starts_with("callee "),
                        "port driver on `{name}` points at `{line}`"
                    ),
                    0 => assert!(
                        trimmed.starts_with("field ") || trimmed.starts_with("callee "),
                        "constant driver on `{name}` points at `{line}`"
                    ),
                    1 | 2 => assert!(
                        trimmed.starts_with("action ")
                            || trimmed.starts_with("callee ")
                            || trimmed.starts_with("field "),
                        "field driver on `{name}` points at `{line}`"
                    ),
                    _ => unreachable!(),
                }
                if d.edge {
                    assert!(
                        trimmed.starts_with("action ") || trimmed.starts_with("field "),
                        "edge-triggered driver on `{name}` points at `{line}`"
                    );
                }
            }
        }
    }
}

fn emit(sim: &Sim) -> Kdb {
    let kdb = Kdb::decode(&ratchet_kdb::emit_kdb(sim, "case"));
    kdb.assert_invariants();
    kdb
}

// ---------- OnceModel: action writes, roles, auto-commit, invalidation ----------

#[cl_component]
pub struct OnceModel {
    #[state(default = 0)]
    pub s: u64,
    #[next]
    pub s_next: Next<u64>,
    #[pending(vis = bypass)]
    pub p: Pending<u64>,
    #[pending(vis = bypass)]
    pub q: Pending<u64>,
    #[pending(vis = bypass)]
    pub r: Pending<u64>,
    pub cfg: u64,
}

impl OnceModel {
    pub fn construct() -> Self {
        Self::cl_new(7)
    }
}

#[cl_impl]
impl OnceModel {
    #[once]
    pub fn set_p(&mut self) {
        self.p.set(self.s);
    }

    #[once]
    pub fn step_next(&mut self) {
        if self.p.valid() {
            self.s_next.set(self.s + self.p.peek() + self.cfg);
        }
    }

    #[once]
    pub fn consume_q(&mut self) {
        if self.q.valid() {
            self.q.consume();
        }
    }

    #[once]
    pub fn payload_r(&mut self) {
        if self.r.valid() {
            *self.r.peek_mut() = self.s;
        }
    }
}

#[test]
fn once_action_driver_roles_auto_commit_and_invalidation() {
    let mut sim = Sim::new();
    let _m = sim.add_named("m", OnceModel::construct());
    sim.elaborate().expect("elaborate");
    let kdb = emit(&sim);

    // set_p: pending set drives valid/consumed/payload from the state read.
    kdb.assert_drivers("m.p.valid", &[("m.s", 1, false), ("m.p.consumed", 1, true)]);
    kdb.assert_drivers("m.p.consumed", &[("m.s", 1, false)]);
    kdb.assert_drivers("m.p.payload", &[("m.s", 1, false)]);
    kdb.assert_line("m.p.valid", "m.s", 1, false, "action set_p");
    kdb.assert_line("m.p.valid", "m.p.consumed", 1, true, "field p");

    // step_next: next set drives valid/value from state, valid-test, peek, config.
    let next_sources = [
        ("m.s", 1, false),
        ("m.p.valid", 1, false),
        ("m.p.payload", 1, false),
        ("m.cfg", 1, false),
    ];
    kdb.assert_drivers("m.s_next.valid", &next_sources);
    kdb.assert_drivers("m.s_next.value", &next_sources);
    kdb.assert_line("m.s_next.value", "m.s", 1, false, "action step_next");

    // Auto-commit: state <- next valid + value, reg edge, field line.
    kdb.assert_drivers(
        "m.s",
        &[("m.s_next.valid", 2, true), ("m.s_next.value", 2, true)],
    );
    kdb.assert_line("m.s", "m.s_next.value", 2, true, "field s_next");

    // consume_q: consume write drives consumed from valid-test + payload read.
    kdb.assert_drivers(
        "m.q.consumed",
        &[("m.q.valid", 1, false), ("m.q.payload", 1, false)],
    );
    kdb.assert_line("m.q.consumed", "m.q.valid", 1, false, "action consume_q");

    // payload_r: payload write drives payload from valid-test + state read.
    kdb.assert_drivers("m.r.payload", &[("m.r.valid", 1, false), ("m.s", 1, false)]);
    kdb.assert_line("m.r.payload", "m.s", 1, false, "action payload_r");

    // Pending invalidation: valid <- consumed at COMMIT (edge, field line).
    kdb.assert_drivers("m.q.valid", &[("m.q.consumed", 1, true)]);
    kdb.assert_drivers("m.r.valid", &[("m.r.consumed", 1, true)]);
    kdb.assert_line("m.q.valid", "m.q.consumed", 1, true, "field q");

    // Plain config has only the constant sentinel.
    kdb.assert_drivers("m.cfg", &[("CONST", 0, false)]);
    kdb.assert_line("m.cfg", "CONST", 0, false, "field cfg");

    // Definition-module signals carry no drivers; every instance signal has one.
    for g in &kdb.def_gids {
        let inst = &kdb.signal(&kdb.names[g]);
        assert!(inst.drivers.is_empty(), "definition signal {} has drivers", kdb.names[g]);
    }
    for (name, sig) in &kdb.signals {
        if !kdb.def_gids.contains(&sig.gid) {
            assert!(!sig.drivers.is_empty(), "instance signal {name} has no driver");
        }
    }
}


// ---------- CommitModel: commit action writes, batch drain, invalidation ----------

#[cl_component]
pub struct CommitModel {
    #[state(default = 0)]
    pub s: u64,
    #[state(default = 0)]
    pub t: u64,
    #[pending(vis = bypass)]
    pub p: Pending<u64>,
    #[pending(vis = bypass)]
    pub b: PendingBatch<u64, 2>,
}

impl CommitModel {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl CommitModel {
    #[once]
    pub fn produce(&mut self) {
        self.p.set(self.s);
        self.b.push(self.s);
    }

    #[commit]
    pub fn apply(&mut self) {
        if self.p.valid() {
            let v = self.p.consume();
            self.s = v;
        }
        for v in self.b.drain() {
            self.t = v;
        }
    }
}

#[test]
fn commit_action_writes_and_batch_drain() {
    let mut sim = Sim::new();
    let _m = sim.add_named("m", CommitModel::construct());
    sim.elaborate().expect("elaborate");
    let kdb = emit(&sim);

    // ONCE producer: set + push driven by the state read.
    kdb.assert_drivers("m.p.valid", &[("m.s", 1, false), ("m.p.consumed", 1, true)]);
    kdb.assert_drivers("m.p.payload", &[("m.s", 1, false)]);
    kdb.assert_line("m.p.valid", "m.s", 1, false, "action produce");
    kdb.assert_line("m.b.len", "m.s", 1, false, "action produce");

    // COMMIT apply: state writes and consume/drain writes driven by
    // p.valid, p.payload (consume reads payload), and b.entries (drain reads entries).
    let commit_reads_state = [
        ("m.p.valid", 2, true),
        ("m.p.payload", 2, true),
        ("m.b.entries[0]", 2, true),
        ("m.b.entries[1]", 2, true),
    ];
    kdb.assert_drivers("m.s", &commit_reads_state);
    kdb.assert_drivers("m.t", &commit_reads_state);
    kdb.assert_line("m.s", "m.p.valid", 2, true, "action apply");

    // Pending targets are through-path storage (kind 1), not reg.
    let commit_reads_pending = [
        ("m.p.valid", 1, true),
        ("m.p.payload", 1, true),
        ("m.b.entries[0]", 1, true),
        ("m.b.entries[1]", 1, true),
    ];

    // p.consumed: set (ONCE) + consume (COMMIT).
    let mut p_consumed = kdb.driver_set("m.p.consumed");
    assert!(p_consumed.remove(&("m.s".to_string(), 1, false)));
    assert_eq!(
        p_consumed,
        commit_reads_pending.iter().map(|(s, k, e)| (s.to_string(), *k, *e)).collect()
    );

    // Batch push (ONCE) + drain (COMMIT) writes len/entries from the same reads.
    for name in ["m.b.len", "m.b.entries[0]", "m.b.entries[1]"] {
        let mut got = kdb.driver_set(name);
        assert!(got.remove(&("m.s".to_string(), 1, false)), "{name} missing produce driver");
        let want: HashSet<(String, u32, bool)> = commit_reads_pending
            .iter()
            .filter(|(s, _, _)| *s != name)
            .map(|(s, k, e)| (s.to_string(), *k, *e))
            .collect();
        assert_eq!(got, want, "drivers of `{name}`");
    }

    // Pending invalidation still drives valid from consumed at COMMIT.
    kdb.assert_line("m.p.valid", "m.p.consumed", 1, true, "field p");
    // Batch has no COMMIT invalidation: no self-edge on len/entries.
    for name in ["m.b.len", "m.b.entries[0]", "m.b.entries[1]"] {
        for (src, _kind, edge) in kdb.driver_set(name) {
            assert!(
                !(src == name && edge),
                "batch signal {name} has a COMMIT invalidation self-edge"
            );
        }
    }
}


// ---------- CalleeModel + CallerComp: methods, interfaces, call forms ----------

#[cl_component]
pub struct CalleeModel {
    #[state(default = 0)]
    pub s: u64,
    #[state(default = 0)]
    pub t: u64,
    #[pending(vis = bypass)]
    pub p: Pending<u64>,
    #[pending(vis = bypass)]
    pub q: Pending<u64>,
    #[pending(vis = bypass)]
    pub b: PendingBatch<u64, 2>,
}

impl CalleeModel {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl CalleeModel {
    #[callee(rdy = self.s < 10, vis = bypass)]
    pub fn put(&mut self, v: u64) -> u64 {
        self.p.set(v);
        self.q.set(self.s);
        v + self.s
    }

    #[callee(rdy = self.s > 0)]
    pub fn get(&mut self) -> u64 {
        self.q.consume()
    }

    #[callee]
    pub fn peek(&self) -> u64 {
        self.p.peek()
    }

    #[callee]
    pub fn query(&self) -> u64 {
        self.s
    }

    #[callee(vis = bypass)]
    pub fn push(&mut self, v: u64) {
        self.b.push(v);
    }

    #[commit]
    pub fn apply(&mut self) {
        if self.p.valid() {
            self.p.consume();
            self.s = self.s + 1;
        }
        for v in self.b.drain() {
            self.t = v;
        }
    }
}

#[cl_component]
pub struct CallerComp {
    #[caller]
    pub put: Caller<u64, u64>,
    #[caller]
    pub get: Caller<(), u64>,
    #[caller]
    pub push: Caller<u64, ()>,
    #[caller]
    pub peek: Caller<(), u64>,
    #[caller]
    pub query: Caller<(), u64>,
    #[state(default = 1)]
    pub x: u64,
    #[state(default = 0)]
    pub y: u64,
    #[next]
    pub y_next: Next<u64>,
    #[state(default = 0)]
    pub z: u64,
    #[next]
    pub z_next: Next<u64>,
    #[state(default = 0)]
    pub w: u64,
    #[next]
    pub w_next: Next<u64>,
    #[state(default = 0)]
    pub v: u64,
    #[next]
    pub v_next: Next<u64>,
    #[state(default = 0)]
    pub u: u64,
    #[next]
    pub u_next: Next<u64>,
}

impl CallerComp {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl CallerComp {
    #[once]
    pub fn drive_put(&mut self) {
        let r = self.put.call(self.x);
        self.y_next.set(r);
    }

    #[once]
    pub fn drive_get_rdy(&mut self) {
        if self.get.rdy() {
            self.z_next.set(self.x);
        }
    }

    #[once]
    pub fn drive_push(&mut self) {
        let _ = self.push.try_call(self.x);
        self.w_next.set(self.x);
    }

    #[once]
    pub fn drive_peek(&mut self) {
        let r = self.peek.call(());
        self.v_next.set(r);
    }

    #[once]
    pub fn drive_query(&mut self) {
        let r = self.query.call(());
        self.u_next.set(r);
    }
}

fn callee_caller_sim() -> Sim {
    let mut sim = Sim::new();
    let callee = sim.add_named("c", CalleeModel::construct());
    let caller = sim.add_named("top", CallerComp::construct());
    bind(&mut caller.borrow_mut().put, &callee, CalleeModel::put_ref());
    bind(&mut caller.borrow_mut().get, &callee, CalleeModel::get_ref());
    bind(&mut caller.borrow_mut().push, &callee, CalleeModel::push_ref());
    bind(&mut caller.borrow_mut().peek, &callee, CalleeModel::peek_ref());
    bind(&mut caller.borrow_mut().query, &callee, CalleeModel::query_ref());
    sim.elaborate().expect("elaborate");
    sim
}

#[test]
fn callee_method_writes_ret_and_rdy_equations() {
    let sim = callee_caller_sim();
    let kdb = emit(&sim);

    // put: writes p and q from state read + argument; ret from same.
    let put_reads = [("c.s", 1, false), ("c.put.v", 1, false)];
    for leaf in [
        "c.p.valid", "c.p.consumed", "c.p.payload",
        "c.q.valid", "c.q.consumed", "c.q.payload",
    ] {
        let mut want: HashSet<(String, u32, bool)> =
            put_reads.iter().map(|(s, k, e)| (s.to_string(), *k, *e)).collect();
        if leaf == "c.p.valid" || leaf == "c.q.valid" {
            // Pending invalidation also drives valid from consumed.
            let consumed = if leaf == "c.p.valid" { "c.p.consumed" } else { "c.q.consumed" };
            want.insert((consumed.to_string(), 1, true));
        }
        if leaf == "c.p.consumed" || leaf == "c.q.consumed" {
            // The COMMIT apply action also consumes p; get consumes q.
            if leaf == "c.p.consumed" {
                for (s, k, e) in [
                    ("c.p.valid", 1, true),
                    ("c.p.payload", 1, true),
                    ("c.b.entries[0]", 1, true),
                    ("c.b.entries[1]", 1, true),
                    ("c.s", 1, true),
                ] {
                    want.insert((s.to_string(), k, e));
                }
            } else {
                want.insert(("c.q.payload".to_string(), 1, false));
            }
        }
        assert_eq!(kdb.driver_set(leaf), want, "drivers of `{leaf}`");
    }
    kdb.assert_line("c.p.payload", "c.s", 1, false, "callee put");

    // put.ret: method reads + argument, port kind.
    kdb.assert_drivers(
        "c.put.ret",
        &[("c.s", 4, false), ("c.put.v", 4, false)],
    );
    kdb.assert_line("c.put.ret", "c.put.v", 4, false, "callee put");

    // put.rdy: guard state + slot equation (valid/consumed), no payload.
    kdb.assert_drivers(
        "c.put.rdy",
        &[
            ("c.s", 4, false),
            ("c.p.valid", 4, false),
            ("c.p.consumed", 4, false),
            ("c.q.valid", 4, false),
            ("c.q.consumed", 4, false),
        ],
    );
    kdb.assert_line("c.put.rdy", "c.s", 4, false, "callee put");

    // get: consume q from payload read; ret from payload; rdy from guard only.
    kdb.assert_drivers("c.get.ret", &[("c.q.payload", 4, false)]);
    kdb.assert_drivers("c.get.rdy", &[("c.s", 4, false)]);

    // peek: ret from payload; rdy has no sources -> constant sentinel.
    kdb.assert_drivers("c.peek.ret", &[("c.p.payload", 4, false)]);
    kdb.assert_drivers("c.peek.rdy", &[("CONST", 0, false)]);

    // query: ret from state; rdy sentinel.
    kdb.assert_drivers("c.query.ret", &[("c.s", 4, false)]);
    kdb.assert_drivers("c.query.rdy", &[("CONST", 0, false)]);

    // push: batch set-writes from argument; rdy from occupancy len only.
    // apply commit also drains the batch, so len/entries carry both.
    let apply_reads_state = [
        ("c.p.valid", 2, true),
        ("c.p.payload", 2, true),
        ("c.b.entries[0]", 2, true),
        ("c.b.entries[1]", 2, true),
        ("c.s", 2, true),
    ];
    let apply_reads_pending = [
        ("c.p.valid", 1, true),
        ("c.p.payload", 1, true),
        ("c.b.entries[0]", 1, true),
        ("c.b.entries[1]", 1, true),
        ("c.s", 1, true),
    ];
    for name in ["c.b.len", "c.b.entries[0]", "c.b.entries[1]"] {
        let mut want: HashSet<(String, u32, bool)> = apply_reads_pending
            .iter()
            .filter(|(s, _, _)| *s != name)
            .map(|(s, k, e)| (s.to_string(), *k, *e))
            .collect();
        want.insert(("c.push.v".to_string(), 1, false));
        assert_eq!(kdb.driver_set(name), want, "drivers of `{name}`");
    }
    kdb.assert_drivers("c.push.rdy", &[("c.b.len", 4, false)]);
    kdb.assert_line("c.push.rdy", "c.b.len", 4, false, "callee push");

    // apply commit: state writes and consume/drain writes from its reads.
    let s_want: HashSet<(String, u32, bool)> = apply_reads_state
        .iter()
        .filter(|(s, _, _)| *s != "c.s")
        .map(|(s, k, e)| (s.to_string(), *k, *e))
        .collect();
    assert_eq!(kdb.driver_set("c.s"), s_want, "drivers of `c.s`");
    kdb.assert_drivers("c.t", &apply_reads_state);
    kdb.assert_line("c.s", "c.p.valid", 2, true, "action apply");
}

#[test]
fn caller_call_forms_drive_arg_call_and_reads() {
    let sim = callee_caller_sim();
    let kdb = emit(&sim);

    // call: argument + call strobe driven by the calling action's reads
    // (excluding the callee's own ret/rdy).
    kdb.assert_drivers("c.put.v", &[("top.x", 4, false)]);
    kdb.assert_drivers("c.put.call", &[("top.x", 4, false)]);
    kdb.assert_line("c.put.call", "top.x", 4, false, "action drive_put");

    // try_call: same.
    kdb.assert_drivers("c.push.v", &[("top.x", 4, false)]);
    kdb.assert_drivers("c.push.call", &[("top.x", 4, false)]);

    // rdy()-only: no call strobe, and no ret read into the action's write.
    kdb.assert_drivers("c.get.call", &[("CONST", 0, false)]);
    kdb.assert_drivers("top.z_next.value", &[("top.x", 1, false), ("c.get.rdy", 1, false)]);
    kdb.assert_drivers("top.z_next.valid", &[("top.x", 1, false), ("c.get.rdy", 1, false)]);

    // call with constant args: call strobe has no action reads -> sentinel.
    kdb.assert_drivers("c.peek.call", &[("CONST", 0, false)]);
    kdb.assert_drivers("c.query.call", &[("CONST", 0, false)]);
    kdb.assert_drivers(
        "top.v_next.value",
        &[("c.peek.ret", 1, false), ("c.peek.rdy", 1, false)],
    );
    kdb.assert_drivers(
        "top.u_next.value",
        &[("c.query.ret", 1, false), ("c.query.rdy", 1, false)],
    );

    // call action reads ret + rdy + arg.
    kdb.assert_drivers(
        "top.y_next.value",
        &[("top.x", 1, false), ("c.put.ret", 1, false), ("c.put.rdy", 1, false)],
    );
    // try_call action reads rdy + arg.
    kdb.assert_drivers(
        "top.w_next.value",
        &[("top.x", 1, false), ("c.push.rdy", 1, false)],
    );
}


// ---------- TakeModel: Next take writes valid; standalone next ----------

#[cl_component]
pub struct TakeModel {
    #[state(default = 0)]
    pub s: u64,
    #[next]
    pub s_next: Next<u64>,
    #[state(default = 0)]
    pub t: u64,
    #[next]
    pub t_next: Next<u64>,
    #[state(default = 0)]
    pub u: u64,
    #[next]
    pub u_next: Next<u64>,
    #[next]
    pub standalone: Next<u64>,
}

impl TakeModel {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl TakeModel {
    #[once]
    pub fn write_s(&mut self) {
        self.s_next.set(self.s + 1);
    }

    #[once]
    pub fn take_t(&mut self) {
        if self.t_next.valid() {
            let v = self.t_next.take();
            self.u_next.set(v);
        }
    }

    #[once]
    pub fn write_standalone(&mut self) {
        self.standalone.set(self.s);
    }
}

#[test]
fn next_take_drives_valid_and_standalone_next_has_no_auto_commit() {
    let mut sim = Sim::new();
    let _m = sim.add_named("m", TakeModel::construct());
    sim.elaborate().expect("elaborate");
    let kdb = emit(&sim);

    // write_s: next set from state read.
    kdb.assert_drivers("m.s_next.valid", &[("m.s", 1, false)]);
    kdb.assert_drivers("m.s_next.value", &[("m.s", 1, false)]);
    kdb.assert_line("m.s_next.value", "m.s", 1, false, "action write_s");

    // take_t: take clears valid (driven by the value read; valid self-edge skipped)
    // and reads valid+value into the next set.
    kdb.assert_drivers("m.t_next.valid", &[("m.t_next.value", 1, false)]);
    kdb.assert_line("m.t_next.valid", "m.t_next.value", 1, false, "action take_t");
    kdb.assert_drivers(
        "m.u_next.valid",
        &[("m.t_next.valid", 1, false), ("m.t_next.value", 1, false)],
    );
    kdb.assert_drivers(
        "m.u_next.value",
        &[("m.t_next.valid", 1, false), ("m.t_next.value", 1, false)],
    );

    // Auto-commit pairs.
    kdb.assert_drivers("m.s", &[("m.s_next.valid", 2, true), ("m.s_next.value", 2, true)]);
    kdb.assert_drivers("m.t", &[("m.t_next.valid", 2, true), ("m.t_next.value", 2, true)]);
    kdb.assert_drivers("m.u", &[("m.u_next.valid", 2, true), ("m.u_next.value", 2, true)]);
    kdb.assert_line("m.t", "m.t_next.value", 2, true, "field t_next");

    // Standalone next: written from state, no paired state auto-commit.
    kdb.assert_drivers("m.standalone.valid", &[("m.s", 1, false)]);
    kdb.assert_drivers("m.standalone.value", &[("m.s", 1, false)]);
    for state in ["m.s", "m.t", "m.u"] {
        assert!(
            kdb.driver_set(state).iter().all(|(src, _, _)| !src.starts_with("m.standalone")),
            "standalone next leaked into auto-commit of {state}"
        );
    }
}


// ---------- ElemModel: literal element refinement on slot arrays ----------

#[cl_component]
pub struct ElemModel {
    #[state(default = 0)]
    pub s: u64,
    #[pending(vis = bypass)]
    pub ops: [Pending<u64>; 2],
}

impl ElemModel {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ElemModel {
    #[once]
    pub fn set_first(&mut self) {
        self.ops[0].set(self.s);
    }
}

#[test]
fn literal_element_set_refines_to_that_element() {
    let mut sim = Sim::new();
    let _m = sim.add_named("m", ElemModel::construct());
    sim.elaborate().expect("elaborate");
    let kdb = emit(&sim);

    // ops[0] set from s; invalidation is field-level (cartesian valid <- consumed).
    kdb.assert_drivers(
        "m.ops[0].payload",
        &[("m.s", 1, false)],
    );
    kdb.assert_drivers(
        "m.ops[0].consumed",
        &[("m.s", 1, false)],
    );
    kdb.assert_drivers(
        "m.ops[0].valid",
        &[
            ("m.s", 1, false),
            ("m.ops[0].consumed", 1, true),
            ("m.ops[1].consumed", 1, true),
        ],
    );
    // ops[1] was not set: no action driver on payload/consumed.
    kdb.assert_drivers("m.ops[1].payload", &[("CONST", 0, false)]);
    kdb.assert_drivers("m.ops[1].consumed", &[("CONST", 0, false)]);
    kdb.assert_drivers(
        "m.ops[1].valid",
        &[
            ("m.ops[0].consumed", 1, true),
            ("m.ops[1].consumed", 1, true),
        ],
    );
}

// ---------- BatchRefill: occupancy rdy vs drain-before-push capacity ----------

#[cl_component]
pub struct BatchRefill {
    #[pending(vis = bypass)]
    pub b: PendingBatch<u64, 2>,
    #[pending(vis = bypass)]
    pub c: PendingBatch<u64, 2>,
    #[pending(vis = bypass)]
    pub d: PendingBatch<u64, 2>,
}

impl BatchRefill {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl BatchRefill {
    #[callee(vis = bypass)]
    pub fn push_b(&mut self, v: u64) {
        self.b.push(v);
    }

    #[callee(vis = bypass)]
    pub fn refill_c(&mut self, v: u64) {
        for _ in self.c.drain() {}
        self.c.push(v);
    }

    #[callee(vis = bypass)]
    pub fn push_then_drain(&mut self, v: u64) {
        self.d.push(v);
        for _ in self.d.drain() {}
    }
}

#[test]
fn batch_rdy_uses_occupancy_only_when_not_freed_by_drain() {
    let mut sim = Sim::new();
    let comp = sim.add_named("m", BatchRefill::construct());
    let mut push_b = Caller::unbound();
    bind(&mut push_b, &comp, BatchRefill::push_b_ref());
    sim.declare_external(&push_b);
    let mut refill_c = Caller::unbound();
    bind(&mut refill_c, &comp, BatchRefill::refill_c_ref());
    sim.declare_external(&refill_c);
    let mut push_then_drain = Caller::unbound();
    bind(&mut push_then_drain, &comp, BatchRefill::push_then_drain_ref());
    sim.declare_external(&push_then_drain);
    sim.elaborate().expect("elaborate");
    let kdb = emit(&sim);

    // push_b: set-writes from arg; rdy depends on occupancy len only.
    kdb.assert_drivers("m.b.len", &[("m.push_b.v", 1, false)]);
    kdb.assert_drivers("m.b.entries[0]", &[("m.push_b.v", 1, false)]);
    kdb.assert_drivers("m.b.entries[1]", &[("m.push_b.v", 1, false)]);
    kdb.assert_drivers("m.push_b.rdy", &[("m.b.len", 4, false)]);

    // refill_c: drain then push frees occupancy on every path, so rdy
    // has no occupancy source (capacity is constant) -> sentinel.
    kdb.assert_drivers("m.refill_c.rdy", &[("CONST", 0, false)]);
    // The drain/push writes still carry the entry read + arg.
    let mut c_len = kdb.driver_set("m.c.len");
    assert!(c_len.remove(&("m.refill_c.v".to_string(), 1, false)));
    assert_eq!(
        c_len,
        [("m.c.entries[0]", 1, false), ("m.c.entries[1]", 1, false)]
            .into_iter()
            .map(|(s, k, e)| (s.to_string(), k, e))
            .collect()
    );

    // push_then_drain: the push precedes the drain, so occupancy at
    // entry still matters -> rdy depends on d.len.
    kdb.assert_drivers("m.push_then_drain.rdy", &[("m.d.len", 4, false)]);
}


// ---------- GuardModel: guard reads, consume-before-set, try_consume ----------

#[cl_component]
pub struct GuardModel {
    #[state(default = 0)]
    pub s: u64,
    #[pending(vis = bypass)]
    pub p: Pending<u64>,
    #[pending(vis = bypass)]
    pub q: Pending<u64>,
    #[pending(vis = bypass)]
    pub b: PendingBatch<u64, 2>,
    #[pending(vis = bypass)]
    pub r: Pending<u64>,
    #[pending(vis = bypass)]
    pub t: Pending<u64>,
    #[pending(vis = bypass)]
    pub u: Pending<u64>,
}

impl GuardModel {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl GuardModel {
    #[callee(
        rdy = self.s > 0 && self.q.valid() && !self.q.consumed() && self.b.len() < 2,
        vis = bypass
    )]
    pub fn guarded(&mut self, v: u64) {
        self.p.set(v);
    }

    #[callee(vis = bypass)]
    pub fn refill(&mut self, v: u64) {
        let _ = self.r.try_consume();
        self.r.set(v);
    }

    #[callee(rdy = self.t.valid(), vis = bypass)]
    pub fn replace(&mut self, v: u64) {
        self.t.consume();
        self.t.set(v);
    }

    #[once]
    pub fn try_u(&mut self) {
        let _ = self.u.try_consume();
    }
}

fn guard_sim() -> Sim {
    let mut sim = Sim::new();
    let comp = sim.add_named("m", GuardModel::construct());
    let mut guarded = Caller::unbound();
    bind(&mut guarded, &comp, GuardModel::guarded_ref());
    sim.declare_external(&guarded);
    let mut refill = Caller::unbound();
    bind(&mut refill, &comp, GuardModel::refill_ref());
    sim.declare_external(&refill);
    let mut replace = Caller::unbound();
    bind(&mut replace, &comp, GuardModel::replace_ref());
    sim.declare_external(&replace);
    sim.elaborate().expect("elaborate");
    sim
}

#[test]
fn guard_reads_and_consume_before_set_rdy() {
    let sim = guard_sim();
    let kdb = emit(&sim);

    // guarded: rdy = guard reads (state, q valid/consumed, batch len)
    // + p slot equation (valid/consumed), never payload/entries.
    kdb.assert_drivers(
        "m.guarded.rdy",
        &[
            ("m.s", 4, false),
            ("m.q.valid", 4, false),
            ("m.q.consumed", 4, false),
            ("m.b.len", 4, false),
            ("m.p.valid", 4, false),
            ("m.p.consumed", 4, false),
        ],
    );
    // Body writes p from the argument only (guard reads do not feed the value).
    kdb.assert_drivers("m.p.payload", &[("m.guarded.v", 1, false)]);
    kdb.assert_drivers("m.p.consumed", &[("m.guarded.v", 1, false)]);
    kdb.assert_drivers(
        "m.p.valid",
        &[("m.guarded.v", 1, false), ("m.p.consumed", 1, true)],
    );

    // refill: try_consume frees r before set -> rdy has no slot source.
    kdb.assert_drivers("m.refill.rdy", &[("CONST", 0, false)]);
    // try_consume reads payload; set writes all leaves from payload + arg.
    kdb.assert_drivers("m.r.payload", &[("m.refill.v", 1, false)]);
    kdb.assert_drivers(
        "m.r.consumed",
        &[("m.r.payload", 1, false), ("m.refill.v", 1, false)],
    );
    kdb.assert_drivers(
        "m.r.valid",
        &[
            ("m.r.payload", 1, false),
            ("m.refill.v", 1, false),
            ("m.r.consumed", 1, true),
        ],
    );

    // replace: guard tests t.valid and consume dominates set -> rdy is
    // the guard read only (slot equation skipped).
    kdb.assert_drivers("m.replace.rdy", &[("m.t.valid", 4, false)]);
    kdb.assert_drivers("m.t.payload", &[("m.replace.v", 1, false)]);
    kdb.assert_drivers(
        "m.t.consumed",
        &[("m.t.payload", 1, false), ("m.replace.v", 1, false)],
    );

    // Action try_consume: consume write driven by the payload read.
    kdb.assert_drivers("m.u.consumed", &[("m.u.payload", 1, false)]);
    kdb.assert_line("m.u.consumed", "m.u.payload", 1, false, "action try_u");
    kdb.assert_drivers(
        "m.u.valid",
        &[("m.u.consumed", 1, true)],
    );
}


// ---------- CallerArray: dynamic index widens to every element ----------

#[cl_component]
pub struct Port {
    #[pending(vis = bypass)]
    pub p: Pending<u64>,
}

impl Port {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Port {
    #[callee(vis = bypass)]
    pub fn send(&mut self, v: u64) {
        self.p.set(v);
    }
}

#[cl_component]
pub struct CallerArrayTop {
    #[caller]
    pub send: [Caller<u64, ()>; 2],
    #[state(default = 0)]
    pub idx: u64,
    #[state(default = 0)]
    pub out: u64,
    #[next]
    pub out_next: Next<u64>,
}

impl CallerArrayTop {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl CallerArrayTop {
    #[once]
    pub fn drive(&mut self) {
        let i = (self.idx % 2) as usize;
        let _ = self.send[i].try_call(self.idx);
        self.out_next.set(self.idx);
    }
}

#[test]
fn dynamic_caller_array_call_drives_every_element() {
    let mut sim = Sim::new();
    let top = sim.add_named("top", CallerArrayTop::construct());
    let p0 = sim.add_named("p0", Port::construct());
    let p1 = sim.add_named("p1", Port::construct());
    bind(&mut top.borrow_mut().send[0], &p0, Port::send_ref());
    bind(&mut top.borrow_mut().send[1], &p1, Port::send_ref());
    sim.elaborate().expect("elaborate");
    let kdb = emit(&sim);

    // Both elements receive the dynamic call: arg + call strobe driven
    // by the action's reads (the other element's rdy is a possible read).
    kdb.assert_drivers(
        "p0.send.v",
        &[("top.idx", 4, false), ("p1.send.rdy", 4, false)],
    );
    kdb.assert_drivers(
        "p0.send.call",
        &[("top.idx", 4, false), ("p1.send.rdy", 4, false)],
    );
    kdb.assert_drivers(
        "p1.send.v",
        &[("top.idx", 4, false), ("p0.send.rdy", 4, false)],
    );
    kdb.assert_drivers(
        "p1.send.call",
        &[("top.idx", 4, false), ("p0.send.rdy", 4, false)],
    );

    // Each callee's own writes/rdy stay on its own slot.
    kdb.assert_drivers("p0.p.payload", &[("p0.send.v", 1, false)]);
    kdb.assert_drivers("p1.p.payload", &[("p1.send.v", 1, false)]);
    kdb.assert_drivers(
        "p0.send.rdy",
        &[("p0.p.valid", 4, false), ("p0.p.consumed", 4, false)],
    );
    kdb.assert_drivers(
        "p1.send.rdy",
        &[("p1.p.valid", 4, false), ("p1.p.consumed", 4, false)],
    );

    // Action field write reads the selected rdy + state.
    kdb.assert_drivers(
        "top.out_next.value",
        &[("top.idx", 1, false), ("p0.send.rdy", 1, false), ("p1.send.rdy", 1, false)],
    );
}

// ---------- FamilyModel: indexed callee family refines per entry ----------

#[cl_component]
pub struct Arb {
    #[pending(vis = bypass)]
    pub req: Vec<Pending<u64>>,
}

impl Arb {
    pub fn construct() -> Self {
        let mut s = Self::cl_new();
        s.req = (0..2).map(|_| Pending::new()).collect();
        s
    }
}

#[cl_impl]
impl Arb {
    #[callee(family, vis = bypass)]
    pub fn recv(&mut self, idx: usize, msg: u64) {
        self.req[idx].set(msg);
    }
}

#[cl_component]
pub struct FamilyTop {
    #[caller]
    pub send0: Caller<u64, ()>,
    #[caller]
    pub send1: Caller<u64, ()>,
    #[state(default = 1)]
    pub x: u64,
    #[state(default = 0)]
    pub y: u64,
    #[next]
    pub y_next: Next<u64>,
}

impl FamilyTop {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl FamilyTop {
    #[once]
    pub fn drive0(&mut self) {
        let _ = self.send0.try_call(self.x);
        self.y_next.set(self.x);
    }

    #[once]
    pub fn drive1(&mut self) {
        let _ = self.send1.try_call(self.x + 1);
    }
}

#[test]
fn indexed_family_refines_writes_and_rdy_per_entry() {
    let mut sim = Sim::new();
    let arb = sim.add_named("arb", Arb::construct());
    let top = sim.add_named("top", FamilyTop::construct());
    bind(&mut top.borrow_mut().send0, &arb, Arb::recv_ref(0));
    bind(&mut top.borrow_mut().send1, &arb, Arb::recv_ref(1));
    sim.elaborate().expect("elaborate");
    let kdb = emit(&sim);

    // Entry 0's arg/call driven by drive0's read; entry 1 by drive1's.
    kdb.assert_drivers("arb.recv[0].msg", &[("top.x", 4, false)]);
    kdb.assert_drivers("arb.recv[0].call", &[("top.x", 4, false)]);
    kdb.assert_drivers("arb.recv[1].msg", &[("top.x", 4, false)]);
    kdb.assert_drivers("arb.recv[1].call", &[("top.x", 4, false)]);

    // Each family entry writes only its own slot element.
    kdb.assert_drivers("arb.req[0].payload", &[("arb.recv[0].msg", 1, false)]);
    kdb.assert_drivers("arb.req[0].consumed", &[("arb.recv[0].msg", 1, false)]);
    kdb.assert_drivers(
        "arb.req[0].valid",
        &[
            ("arb.recv[0].msg", 1, false),
            ("arb.req[0].consumed", 1, true),
            ("arb.req[1].consumed", 1, true),
        ],
    );
    kdb.assert_drivers("arb.req[1].payload", &[("arb.recv[1].msg", 1, false)]);
    kdb.assert_drivers("arb.req[1].consumed", &[("arb.recv[1].msg", 1, false)]);
    kdb.assert_drivers(
        "arb.req[1].valid",
        &[
            ("arb.recv[1].msg", 1, false),
            ("arb.req[0].consumed", 1, true),
            ("arb.req[1].consumed", 1, true),
        ],
    );

    // Each entry's rdy reads only its own slot equation.
    kdb.assert_drivers(
        "arb.recv[0].rdy",
        &[("arb.req[0].valid", 4, false), ("arb.req[0].consumed", 4, false)],
    );
    kdb.assert_drivers(
        "arb.recv[1].rdy",
        &[("arb.req[1].valid", 4, false), ("arb.req[1].consumed", 4, false)],
    );

    // drive0's next write reads x + entry 0's rdy.
    kdb.assert_drivers(
        "top.y_next.value",
        &[("top.x", 1, false), ("arb.recv[0].rdy", 1, false)],
    );
}


// ---------- HelperModel: #[cl_pure] single-field helpers ----------

#[cl_pure]
pub mod pure {
    use super::{Next, Pending};

    pub fn set_slot(p: &mut Pending<u64>, v: u64) {
        p.set(v);
    }

    pub fn peek_slot(p: &Pending<u64>) -> u64 {
        p.peek()
    }

    pub fn read_set(p: &mut Pending<u64>, v: u64) -> u64 {
        let old = p.peek();
        p.set(v);
        old
    }

    pub fn take_next(n: &mut Next<u64>) -> u64 {
        n.take()
    }

    pub fn write_val(x: &mut u64, v: u64) {
        *x = v;
    }
}

#[cl_component]
pub struct HelperModel {
    #[state(default = 0)]
    pub s: u64,
    #[pending(vis = bypass)]
    pub p: Pending<u64>,
    #[pending(vis = bypass)]
    pub q: Pending<u64>,
    #[pending(vis = bypass)]
    pub r: Pending<u64>,
    #[next]
    pub n: Next<u64>,
    #[next]
    pub m: Next<u64>,
    #[next]
    pub k: Next<u64>,
    #[next]
    pub o: Next<u64>,
}

impl HelperModel {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl HelperModel {
    #[once]
    pub fn helper_set(&mut self) {
        pure::set_slot(&mut self.p, self.s);
    }

    #[once]
    pub fn helper_peek(&mut self) {
        let v = pure::peek_slot(&self.q);
        self.n.set(v);
    }

    #[once]
    pub fn helper_read_set(&mut self) {
        let old = pure::read_set(&mut self.r, self.s);
        self.m.set(old);
    }

    #[once]
    pub fn helper_take(&mut self) {
        let v = pure::take_next(&mut self.k);
        self.o.set(v);
    }
}

#[test]
fn pure_helpers_charge_reads_writes_and_takes() {
    let mut sim = Sim::new();
    let _m = sim.add_named("m", HelperModel::construct());
    sim.elaborate().expect("elaborate");
    let kdb = emit(&sim);

    // set_slot(&mut self.p, self.s): set-write from state read.
    kdb.assert_drivers("m.p.payload", &[("m.s", 1, false)]);
    kdb.assert_drivers("m.p.consumed", &[("m.s", 1, false)]);
    kdb.assert_drivers(
        "m.p.valid",
        &[("m.s", 1, false), ("m.p.consumed", 1, true)],
    );

    // peek_slot(&self.q): whole-slot read drives the next set.
    let q_reads = [
        ("m.q.valid", 1, false),
        ("m.q.consumed", 1, false),
        ("m.q.payload", 1, false),
    ];
    kdb.assert_drivers("m.n.valid", &q_reads);
    kdb.assert_drivers("m.n.value", &q_reads);
    kdb.assert_drivers("m.q.valid", &[("m.q.consumed", 1, true)]);
    kdb.assert_drivers("m.q.consumed", &[("CONST", 0, false)]);
    kdb.assert_drivers("m.q.payload", &[("CONST", 0, false)]);

    // read_set(&mut self.r, self.s): peek + set charged; payload read + arg.
    kdb.assert_drivers("m.r.payload", &[("m.s", 1, false)]);
    kdb.assert_drivers(
        "m.r.consumed",
        &[("m.r.payload", 1, false), ("m.s", 1, false)],
    );
    kdb.assert_drivers(
        "m.r.valid",
        &[
            ("m.r.payload", 1, false),
            ("m.s", 1, false),
            ("m.r.consumed", 1, true),
        ],
    );
    kdb.assert_drivers(
        "m.m.valid",
        &[("m.r.payload", 1, false), ("m.s", 1, false)],
    );
    kdb.assert_drivers(
        "m.m.value",
        &[("m.r.payload", 1, false), ("m.s", 1, false)],
    );

    // take_next(&mut self.k): take clears valid and reads valid+value.
    kdb.assert_drivers("m.k.valid", &[("m.k.value", 1, false)]);
    kdb.assert_drivers(
        "m.o.valid",
        &[("m.k.valid", 1, false), ("m.k.value", 1, false)],
    );
    kdb.assert_drivers(
        "m.o.value",
        &[("m.k.valid", 1, false), ("m.k.value", 1, false)],
    );
    kdb.assert_drivers("m.k.value", &[("CONST", 0, false)]);
}


// ---------- LatencyModel: resp_valid/resp do not drive call strobe ----------

#[cl_component]
pub struct Fpu {
    #[state(default = 0)]
    pub dummy: u64,
}

impl Fpu {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Fpu {
    #[latency(2, pipelined)]
    pub fn div(&self, a: u64, b: u64) -> u64 {
        a.wrapping_add(b)
    }
}

#[cl_component]
pub struct LatencyTop {
    #[caller]
    pub div: LatencyCaller<(u64, u64), u64>,
    #[state(default = 1)]
    pub a: u64,
    #[state(default = 2)]
    pub b: u64,
    #[state(default = 0)]
    pub out: u64,
    #[next]
    pub out_next: Next<u64>,
    #[state(default = 0)]
    pub seen: u64,
    #[next]
    pub seen_next: Next<u64>,
}

impl LatencyTop {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl LatencyTop {
    #[once]
    pub fn issue(&mut self) {
        if self.div.rdy() {
            self.div.call((self.a, self.b));
        }
        self.seen_next.set(self.a);
    }

    #[once]
    pub fn collect(&mut self) {
        if self.div.resp_valid() {
            self.out_next.set(self.div.resp());
        }
    }
}

#[test]
fn latency_response_forms_do_not_drive_call_strobe() {
    let mut sim = Sim::new();
    let fpu = sim.add_named("fpu", Fpu::construct());
    let top = sim.add_named("top", LatencyTop::construct());
    bind_latency(&mut top.borrow_mut().div, &fpu, Fpu::div_ref());
    sim.elaborate().expect("elaborate");
    let kdb = emit(&sim);

    // Accept call: call strobe driven by the argument reads (rdy excluded).
    kdb.assert_drivers(
        "fpu.div.call",
        &[("top.a", 4, false), ("top.b", 4, false)],
    );
    kdb.assert_line("fpu.div.call", "top.a", 4, false, "action issue");
    // Latency accept rdy reads synthetic state (not traced) -> sentinel.
    kdb.assert_drivers("fpu.div.rdy", &[("CONST", 0, false)]);

    // The latency response interface is emitted and driven by the accept
    // action's argument reads (rdy excluded, like arg/call).
    kdb.assert_drivers(
        "fpu.div.resp_valid",
        &[("top.a", 4, false), ("top.b", 4, false)],
    );
    kdb.assert_drivers(
        "fpu.div.resp",
        &[("top.a", 4, false), ("top.b", 4, false)],
    );
    kdb.assert_line("fpu.div.resp", "top.a", 4, false, "action issue");

    // issue writes seen_next from a, b, and the rdy read.
    kdb.assert_drivers(
        "top.seen_next.value",
        &[
            ("top.a", 1, false),
            ("top.b", 1, false),
            ("fpu.div.rdy", 1, false),
        ],
    );
    // collect reads the emitted latency response signals.
    kdb.assert_drivers(
        "top.out_next.value",
        &[("fpu.div.resp_valid", 1, false), ("fpu.div.resp", 1, false)],
    );
    kdb.assert_drivers(
        "top.out_next.valid",
        &[("fpu.div.resp_valid", 1, false), ("fpu.div.resp", 1, false)],
    );
    kdb.assert_line("top.out_next.value", "fpu.div.resp", 1, false, "action collect");
    // The response forms must not add a second call-strobe driver.
    assert!(
        kdb.driver_set("fpu.div.call")
            .iter()
            .all(|(src, _, _)| !src.starts_with("top.out")),
        "collect action leaked into call strobe"
    );
}


#[test]
fn latency_response_signals_are_emitted_and_traced() {
    let mut sim = Sim::new();
    let fpu = sim.add_named("fpu", Fpu::construct());
    let top = sim.add_named("top", LatencyTop::construct());
    bind_latency(&mut top.borrow_mut().div, &fpu, Fpu::div_ref());
    sim.elaborate().expect("elaborate");

    let snap = sim.design_snapshot();
    let iface = snap.interfaces.iter().find(|i| i.target.method == "div").unwrap();
    let parts: Vec<_> = iface
        .signals
        .iter()
        .map(|s| (s.part, s.def.dotted()))
        .collect();
    assert!(
        parts.iter().any(|(p, n)| {
            *p == ratchet::design::InterfacePart::RespValid
                && n == "fpu.div.resp_valid"
        }),
        "missing resp_valid interface signal: {parts:?}"
    );
    assert!(
        parts.iter().any(|(p, n)| {
            *p == ratchet::design::InterfacePart::Resp && n == "fpu.div.resp"
        }),
        "missing resp interface signal: {parts:?}"
    );

    let path = std::env::temp_dir().join(format!(
        "ratchet-kdb-latency-{}.fst",
        std::process::id()
    ));
    sim.trace_fst(&path).expect("trace starts");
    for _ in 0..6 {
        sim.tick();
    }
    sim.trace_finish().expect("trace finishes");

    let mut wave = wellen::simple::read(&path).expect("wellen reads FST");
    let vars: Vec<wellen::VarRef> = wave.hierarchy().all_vars().collect();
    let mut names = Vec::new();
    let mut sigs = Vec::new();
    for v in &vars {
        let var = &wave.hierarchy()[*v];
        let mut name = var.full_name(wave.hierarchy()).replace(".[", "[");
        if let Some(index) = var.index() {
            if index.msb() != index.lsb() {
                name.push_str(&format!("[{}:{}]", index.msb(), index.lsb()));
            }
        }
        names.push(name);
        sigs.push(var.signal_ref());
    }
    wave.load_signals(&sigs);
    let changes = |want: &str| -> String {
        let idx = names
            .iter()
            .position(|n| n == want || n.starts_with(&format!("{want}[")))
            .unwrap_or_else(|| panic!("missing FST signal {want} in {names:?}"));
        let sig = wave.get_signal(sigs[idx]).expect("signal loaded");
        sig.iter_changes()
            .map(|(_, v)| v.to_bit_string().expect("bit vector"))
            .collect::<Vec<_>>()
            .join(",")
    };
    let rv = changes("fpu.div.resp_valid");
    assert!(rv.contains('1'), "resp_valid never asserted: {rv}");
    let resp = changes("fpu.div.resp");
    assert!(resp.contains('1'), "resp never carried data: {resp}");
    let _ = std::fs::remove_file(&path);
}

// ---------- ExternalModel: testbench-driven arg/call carry sentinel ----------

#[cl_component]
pub struct ExtCallee {
    #[pending(vis = bypass)]
    pub p: Pending<u64>,
}

impl ExtCallee {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ExtCallee {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.p.set(v);
    }
}

#[test]
fn testbench_driven_interface_arg_and_call_are_constant() {
    let mut sim = Sim::new();
    let comp = sim.add_named("c", ExtCallee::construct());
    let mut recv = Caller::unbound();
    bind(&mut recv, &comp, ExtCallee::recv_ref());
    sim.declare_external(&recv);
    sim.elaborate().expect("elaborate");
    let kdb = emit(&sim);

    // No internal action calls the method: arg and call strobe are
    // testbench-driven -> constant sentinel.
    kdb.assert_drivers("c.recv.v", &[("CONST", 0, false)]);
    kdb.assert_drivers("c.recv.call", &[("CONST", 0, false)]);
    // Derived rdy and body writes still come from the method summary.
    kdb.assert_drivers(
        "c.recv.rdy",
        &[("c.p.valid", 4, false), ("c.p.consumed", 4, false)],
    );
    kdb.assert_drivers("c.p.payload", &[("c.recv.v", 1, false)]);
    kdb.assert_drivers("c.p.consumed", &[("c.recv.v", 1, false)]);
    kdb.assert_drivers(
        "c.p.valid",
        &[("c.recv.v", 1, false), ("c.p.consumed", 1, true)],
    );
}

// ---------- CommitOverrideModel: auto-commit + commit override + commit next read ----------

#[cl_component]
pub struct CommitOverride {
    #[state(default = 0)]
    pub s: u64,
    #[next]
    pub s_next: Next<u64>,
    #[state(default = 0)]
    pub t: u64,
    #[pending(vis = bypass)]
    pub p: Pending<u64>,
}

impl CommitOverride {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl CommitOverride {
    #[once]
    pub fn drive(&mut self) {
        self.s_next.set(self.s + 1);
        self.p.set(self.s);
    }

    #[commit]
    pub fn apply(&mut self) {
        if self.p.valid() {
            let v = self.p.consume();
            self.s = v;
        }
    }

    #[commit]
    pub fn read_next(&mut self) {
        if self.s_next.valid() {
            self.t = self.s_next.peek();
        }
    }
}

#[test]
fn commit_override_and_commit_next_read_drivers() {
    let mut sim = Sim::new();
    let _m = sim.add_named("m", CommitOverride::construct());
    sim.elaborate().expect("elaborate");
    let kdb = emit(&sim);

    // drive: next set + pending set from state read.
    kdb.assert_drivers("m.s_next.valid", &[("m.s", 1, false)]);
    kdb.assert_drivers("m.s_next.value", &[("m.s", 1, false)]);
    kdb.assert_drivers("m.p.payload", &[("m.s", 1, false)]);
    kdb.assert_drivers("m.p.consumed", &[("m.s", 1, false), ("m.p.valid", 1, true), ("m.p.payload", 1, true)]);
    kdb.assert_drivers(
        "m.p.valid",
        &[("m.s", 1, false), ("m.p.consumed", 1, true)],
    );

    // s: auto-commit from next + explicit commit override from p reads.
    kdb.assert_drivers(
        "m.s",
        &[
            ("m.s_next.valid", 2, true),
            ("m.s_next.value", 2, true),
            ("m.p.valid", 2, true),
            ("m.p.payload", 2, true),
        ],
    );
    kdb.assert_line("m.s", "m.s_next.value", 2, true, "field s_next");
    kdb.assert_line("m.s", "m.p.valid", 2, true, "action apply");

    // t: commit block reading next valid+value.
    kdb.assert_drivers(
        "m.t",
        &[("m.s_next.valid", 2, true), ("m.s_next.value", 2, true)],
    );
    kdb.assert_line("m.t", "m.s_next.valid", 2, true, "action read_next");
}


// ---------- Literal caller-array index stays on that element ----------

#[cl_component]
pub struct LiteralArrayTop {
    #[caller]
    pub send: [Caller<u64, ()>; 2],
    #[state(default = 1)]
    pub x: u64,
}

impl LiteralArrayTop {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl LiteralArrayTop {
    #[once]
    pub fn drive(&mut self) {
        let _ = self.send[1].try_call(self.x);
    }
}

#[test]
fn literal_caller_array_index_does_not_widen() {
    let mut sim = Sim::new();
    let top = sim.add_named("top", LiteralArrayTop::construct());
    let p0 = sim.add_named("p0", Port::construct());
    let p1 = sim.add_named("p1", Port::construct());
    bind(&mut top.borrow_mut().send[0], &p0, Port::send_ref());
    bind(&mut top.borrow_mut().send[1], &p1, Port::send_ref());
    sim.elaborate().expect("elaborate");
    let kdb = emit(&sim);

    kdb.assert_drivers("p1.send.v", &[("top.x", 4, false)]);
    kdb.assert_drivers("p1.send.call", &[("top.x", 4, false)]);
    kdb.assert_drivers("p0.send.v", &[("CONST", 0, false)]);
    kdb.assert_drivers("p0.send.call", &[("CONST", 0, false)]);
    // The bound method body still writes its slot from the (constant) arg.
    kdb.assert_drivers("p0.p.payload", &[("p0.send.v", 1, false)]);
    kdb.assert_drivers("p0.p.consumed", &[("p0.send.v", 1, false)]);
    kdb.assert_drivers(
        "p0.p.valid",
        &[("p0.send.v", 1, false), ("p0.p.consumed", 1, true)],
    );
    kdb.assert_drivers("p1.p.payload", &[("p1.send.v", 1, false)]);
    kdb.assert_drivers(
        "p1.p.valid",
        &[("p1.send.v", 1, false), ("p1.p.consumed", 1, true)],
    );
}

// ---------- TwoCallModel: multiple call sites in one action ----------

#[cl_component]
pub struct TwoCallee {
    #[pending(vis = bypass)]
    pub p: Pending<u64>,
    #[pending(vis = bypass)]
    pub q: Pending<u64>,
}

impl TwoCallee {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl TwoCallee {
    #[callee(vis = bypass)]
    pub fn first(&mut self, v: u64) -> u64 {
        self.p.set(v);
        v + 1
    }

    #[callee(vis = bypass)]
    pub fn second(&mut self, v: u64) {
        self.q.set(v);
    }
}

#[cl_component]
pub struct TwoTop {
    #[caller]
    pub first: Caller<u64, u64>,
    #[caller]
    pub second: Caller<u64, ()>,
    #[state(default = 1)]
    pub x: u64,
    #[state(default = 0)]
    pub y: u64,
    #[next]
    pub y_next: Next<u64>,
}

impl TwoTop {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl TwoTop {
    #[once]
    pub fn drive(&mut self) {
        let r = self.first.call(self.x);
        let _ = self.second.try_call(r);
        self.y_next.set(r);
    }
}

#[test]
fn multiple_call_sites_in_one_action_chain_reads() {
    let mut sim = Sim::new();
    let callee = sim.add_named("c", TwoCallee::construct());
    let top = sim.add_named("top", TwoTop::construct());
    bind(&mut top.borrow_mut().first, &callee, TwoCallee::first_ref());
    bind(&mut top.borrow_mut().second, &callee, TwoCallee::second_ref());
    sim.elaborate().expect("elaborate");
    let kdb = emit(&sim);

    // first's arg/call: action reads minus first's own ret/rdy.
    kdb.assert_drivers(
        "c.first.v",
        &[("top.x", 4, false), ("c.second.rdy", 4, false)],
    );
    kdb.assert_drivers(
        "c.first.call",
        &[("top.x", 4, false), ("c.second.rdy", 4, false)],
    );
    // second's arg/call: action reads minus second's own rdy, so the
    // first call's ret/rdy chain in.
    kdb.assert_drivers(
        "c.second.v",
        &[
            ("top.x", 4, false),
            ("c.first.ret", 4, false),
            ("c.first.rdy", 4, false),
        ],
    );
    kdb.assert_drivers(
        "c.second.call",
        &[
            ("top.x", 4, false),
            ("c.first.ret", 4, false),
            ("c.first.rdy", 4, false),
        ],
    );
    // Action write reads all of them.
    kdb.assert_drivers(
        "top.y_next.value",
        &[
            ("top.x", 1, false),
            ("c.first.ret", 1, false),
            ("c.first.rdy", 1, false),
            ("c.second.rdy", 1, false),
        ],
    );
    // Callee rets and writes.
    kdb.assert_drivers("c.first.ret", &[("c.first.v", 4, false)]);
    kdb.assert_drivers("c.p.payload", &[("c.first.v", 1, false)]);
    kdb.assert_drivers("c.q.payload", &[("c.second.v", 1, false)]);
}

// ---------- ArrayNextModel: array next/state auto-commit cartesian product ----------

#[cl_component]
pub struct ArrayNextModel {
    #[state(default = 0)]
    pub s: u64,
    #[state(default = [0u64; 2])]
    pub regs: [u64; 2],
    #[next]
    pub regs_next: Next<[u64; 2]>,
}

impl ArrayNextModel {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ArrayNextModel {
    #[once]
    pub fn write(&mut self) {
        self.regs_next.set([self.s, self.s + 1]);
    }
}

#[test]
fn array_next_auto_commit_is_cartesian_over_leaves() {
    let mut sim = Sim::new();
    let _m = sim.add_named("m", ArrayNextModel::construct());
    sim.elaborate().expect("elaborate");
    let kdb = emit(&sim);

    for leaf in ["m.regs_next.valid", "m.regs_next.value[0]", "m.regs_next.value[1]"] {
        kdb.assert_drivers(leaf, &[("m.s", 1, false)]);
    }
    let auto = [
        ("m.regs_next.valid", 2, true),
        ("m.regs_next.value[0]", 2, true),
        ("m.regs_next.value[1]", 2, true),
    ];
    kdb.assert_drivers("m.regs[0]", &auto);
    kdb.assert_drivers("m.regs[1]", &auto);
    kdb.assert_line("m.regs[0]", "m.regs_next.value[0]", 2, true, "field regs_next");
}

// ---------- UnboundCallee: method without interface still drives its writes ----------

#[cl_component]
pub struct UnboundCallee {
    #[state(default = 0)]
    pub s: u64,
    #[pending(vis = bypass)]
    pub p: Pending<u64>,
}

impl UnboundCallee {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl UnboundCallee {
    #[callee(vis = bypass)]
    pub fn set_p(&mut self, v: u64) {
        self.p.set(v + self.s);
    }
}

#[test]
fn unbound_callee_method_still_drives_its_field_writes() {
    let mut sim = Sim::new();
    let _m = sim.add_named("m", UnboundCallee::construct());
    sim.elaborate().expect("elaborate");
    let kdb = emit(&sim);

    // No interface signals exist for an unbound method.
    assert!(
        kdb.signals.keys().all(|n| !n.contains("set_p")),
        "unbound method produced interface signals"
    );
    // Its body writes are still derived from method reads (no arg signal
    // exists for an unbound method).
    kdb.assert_drivers("m.p.payload", &[("m.s", 1, false)]);
    kdb.assert_drivers("m.p.consumed", &[("m.s", 1, false)]);
    kdb.assert_drivers(
        "m.p.valid",
        &[("m.s", 1, false), ("m.p.consumed", 1, true)],
    );
}


// ---------- PoisonModel: Poison state get/is_init reads and commit set ----------

#[cl_component]
pub struct PoisonModel {
    #[state(uninit)]
    pub p: Poison<u64>,
    #[state(default = 0)]
    pub s: u64,
    #[next]
    pub s_next: Next<u64>,
}

impl PoisonModel {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl PoisonModel {
    #[once]
    pub fn read_p(&mut self) {
        if self.p.is_init() {
            self.s_next.set(self.p.get());
        }
    }

    #[commit]
    pub fn write_p(&mut self) {
        self.p.set(self.s);
    }
}

#[test]
fn poison_state_get_is_init_and_commit_set_drivers() {
    let mut sim = Sim::new();
    let _m = sim.add_named("m", PoisonModel::construct());
    sim.elaborate().expect("elaborate");
    let kdb = emit(&sim);

    // get()/is_init() read both init and value leaves.
    let p_reads = [("m.p.init", 1, false), ("m.p.value", 1, false)];
    kdb.assert_drivers("m.s_next.valid", &p_reads);
    kdb.assert_drivers("m.s_next.value", &p_reads);
    kdb.assert_line("m.s_next.value", "m.p.init", 1, false, "action read_p");

    // Commit set writes both leaves from the state read.
    kdb.assert_drivers("m.p.init", &[("m.s", 2, true)]);
    kdb.assert_drivers("m.p.value", &[("m.s", 2, true)]);
    kdb.assert_line("m.p.value", "m.s", 2, true, "action write_p");

    // Auto-commit of the paired state.
    kdb.assert_drivers("m.s", &[("m.s_next.valid", 2, true), ("m.s_next.value", 2, true)]);
}

// ---------- ConstReadModel: const accessor reads do not drive; plain reads do ----------

#[cl_component]
pub struct ConstReadModel {
    #[state(default = 0)]
    pub s: u64,
    #[next]
    pub s_next: Next<u64>,
    #[state(default = 0)]
    pub t: u64,
    #[next]
    pub t_next: Next<u64>,
    pub shift: u64,
}

impl ConstReadModel {
    pub fn construct() -> Self {
        Self::cl_new(3)
    }
}

#[cl_impl]
impl ConstReadModel {
    #[once]
    pub fn via_const(&mut self) {
        self.s_next.set(self.cfg_shift().get());
    }

    #[once]
    pub fn via_plain(&mut self) {
        self.t_next.set(self.shift);
    }
}

#[test]
fn const_accessor_read_is_not_a_driver_but_plain_read_is() {
    let mut sim = Sim::new();
    let _m = sim.add_named("m", ConstReadModel::construct());
    sim.elaborate().expect("elaborate");
    let kdb = emit(&sim);

    // Const accessor read is non-touching: the next set has no source.
    kdb.assert_drivers("m.s_next.valid", &[("CONST", 0, false)]);
    kdb.assert_drivers("m.s_next.value", &[("CONST", 0, false)]);
    // Direct plain-field read is a field read and drives the write.
    kdb.assert_drivers("m.t_next.valid", &[("m.shift", 1, false)]);
    kdb.assert_drivers("m.t_next.value", &[("m.shift", 1, false)]);
    // The config field itself is constant.
    kdb.assert_drivers("m.shift", &[("CONST", 0, false)]);
    // Auto-commit pairs.
    kdb.assert_drivers("m.s", &[("m.s_next.valid", 2, true), ("m.s_next.value", 2, true)]);
    kdb.assert_drivers("m.t", &[("m.t_next.valid", 2, true), ("m.t_next.value", 2, true)]);
}


// ---------- HelperWriteModel: whole-value write through a &mut helper ----------

#[cl_component]
pub struct HelperWriteModel {
    #[state(default = 0)]
    pub s: u64,
    #[state(default = 0)]
    pub t: u64,
    #[pending(vis = bypass)]
    pub p: Pending<u64>,
}

impl HelperWriteModel {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl HelperWriteModel {
    #[commit]
    pub fn apply(&mut self) {
        pure::write_val(&mut self.s, self.t);
    }

    #[once]
    pub fn set_p(&mut self) {
        self.p.set(self.s);
    }
}

#[test]
fn helper_whole_value_write_charges_the_field() {
    let mut sim = Sim::new();
    let _m = sim.add_named("m", HelperWriteModel::construct());
    sim.elaborate().expect("elaborate");
    let kdb = emit(&sim);

    // Commit helper write: s <- t (helper write charged to s).
    kdb.assert_drivers("m.s", &[("m.t", 2, true)]);
    kdb.assert_line("m.s", "m.t", 2, true, "action apply");
    // ONCE set reads s.
    kdb.assert_drivers("m.p.payload", &[("m.s", 1, false)]);
    kdb.assert_drivers("m.p.consumed", &[("m.s", 1, false)]);
    kdb.assert_drivers(
        "m.p.valid",
        &[("m.s", 1, false), ("m.p.consumed", 1, true)],
    );
}


// ---------- VisModel: vis = pipe vs bypass schedule order and storage class ----------

#[cl_component]
pub struct VisCallee {
    #[pending]
    pub p_pipe: Pending<u64>,
    #[pending]
    pub p_bypass: Pending<u64>,
    #[state(default = 0)]
    pub s_pipe: u64,
    #[next]
    pub s_pipe_next: Next<u64>,
    #[state(default = 0)]
    pub s_bypass: u64,
    #[next]
    pub s_bypass_next: Next<u64>,
}

impl VisCallee {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl VisCallee {
    #[callee(vis = pipe)]
    pub fn send_pipe(&mut self, v: u64) {
        self.p_pipe.set(v);
    }

    #[callee(vis = bypass)]
    pub fn send_bypass(&mut self, v: u64) {
        self.p_bypass.set(v);
    }

    #[once]
    pub fn consume_pipe(&mut self) {
        if self.p_pipe.valid() {
            self.s_pipe_next.set(self.p_pipe.peek());
        }
    }

    #[once]
    pub fn consume_bypass(&mut self) {
        if self.p_bypass.valid() {
            self.s_bypass_next.set(self.p_bypass.peek());
        }
    }
}

#[cl_component]
pub struct VisTop {
    #[caller]
    pub send_pipe: Caller<u64, ()>,
    #[caller]
    pub send_bypass: Caller<u64, ()>,
    #[state(default = 1)]
    pub x: u64,
}

impl VisTop {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl VisTop {
    #[once]
    pub fn drive_pipe(&mut self) {
        let _ = self.send_pipe.try_call(self.x);
    }

    #[once]
    pub fn drive_bypass(&mut self) {
        let _ = self.send_bypass.try_call(self.x);
    }
}

#[test]
fn vis_pipe_marks_pending_reg_and_bypass_marks_through_path() {
    let mut sim = Sim::new();
    let callee = sim.add_named("c", VisCallee::construct());
    let top = sim.add_named("top", VisTop::construct());
    bind(&mut top.borrow_mut().send_pipe, &callee, VisCallee::send_pipe_ref());
    bind(&mut top.borrow_mut().send_bypass, &callee, VisCallee::send_bypass_ref());
    sim.elaborate().expect("elaborate");
    let kdb = emit(&sim);

    // Schedule order in the listing: pipe consumer before its setter,
    // bypass setter before its consumer.
    let pos = |needle: &str| -> usize {
        kdb.files[0].1
            .iter()
            .position(|l| l.trim() == needle)
            .unwrap_or_else(|| panic!("missing schedule line `{needle}` in {:?}", kdb.files[0].1))
    };
    assert!(
        pos("c.consume_pipe") < pos("top.drive_pipe"),
        "vis = pipe must sequence the consumer before the setter"
    );
    assert!(
        pos("top.drive_bypass") < pos("c.consume_bypass"),
        "vis = bypass must sequence the setter before the consumer"
    );

    // Driver kind follows the target's storage class, not schedule order:
    // pending with effective vis = pipe is cross-cycle storage (reg, kind 2);
    // pending with vis = bypass is a same-cycle through path (kind 1).
    // Next fields are next-state combinational (kind 1); state auto-commit
    // is edge-triggered reg (kind 2).
    for (p, send, next, state, p_kind) in [
        ("c.p_pipe", "c.send_pipe", "c.s_pipe_next", "c.s_pipe", 2),
        ("c.p_bypass", "c.send_bypass", "c.s_bypass_next", "c.s_bypass", 1),
    ] {
        kdb.assert_drivers(&format!("{p}.payload"), &[(format!("{send}.v").as_str(), p_kind, false)]);
        kdb.assert_drivers(&format!("{p}.consumed"), &[(format!("{send}.v").as_str(), p_kind, false)]);
        kdb.assert_drivers(
            &format!("{p}.valid"),
            &[
                (format!("{send}.v").as_str(), p_kind, false),
                (format!("{p}.consumed").as_str(), p_kind, true),
            ],
        );
        kdb.assert_drivers(
            &format!("{next}.value"),
            &[
                (format!("{p}.valid").as_str(), 1, false),
                (format!("{p}.payload").as_str(), 1, false),
            ],
        );
        kdb.assert_drivers(
            state,
            &[
                (format!("{next}.valid").as_str(), 2, true),
                (format!("{next}.value").as_str(), 2, true),
            ],
        );
    }
    kdb.assert_drivers("c.send_pipe.v", &[("top.x", 4, false)]);
    kdb.assert_drivers("c.send_pipe.call", &[("top.x", 4, false)]);
    kdb.assert_drivers("c.send_bypass.v", &[("top.x", 4, false)]);
    kdb.assert_drivers("c.send_bypass.call", &[("top.x", 4, false)]);
}

// ---------- PendingVisModel: field vis = pipe vs no vis ----------

#[cl_component]
pub struct PendingVisModel {
    #[pending(vis = pipe)]
    pub p_pipe: Pending<u64>,
    #[pending]
    pub p_none: Pending<u64>,
    #[state(default = 0)]
    pub s: u64,
}

impl PendingVisModel {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl PendingVisModel {
    #[once]
    pub fn set_pipe_once(&mut self) {
        self.p_pipe.set(self.s);
    }

    #[callee]
    pub fn set_none(&mut self) {
        self.p_none.set(self.s);
    }
}

#[test]
fn pending_field_vis_pipe_is_reg_and_no_vis_is_through_path() {
    let mut sim = Sim::new();
    let _m = sim.add_named("m", PendingVisModel::construct());
    sim.elaborate().expect("elaborate");
    let kdb = emit(&sim);

    // Field-level vis = pipe makes the pending slot cross-cycle storage,
    // including for an ONCE action write.
    kdb.assert_drivers("m.p_pipe.payload", &[("m.s", 2, false)]);
    kdb.assert_drivers("m.p_pipe.consumed", &[("m.s", 2, false)]);
    kdb.assert_drivers(
        "m.p_pipe.valid",
        &[("m.s", 2, false), ("m.p_pipe.consumed", 2, true)],
    );

    // No pipe visibility anywhere: the pending slot is a same-cycle
    // through path, not reg storage.
    kdb.assert_drivers("m.p_none.payload", &[("m.s", 1, false)]);
    kdb.assert_drivers("m.p_none.consumed", &[("m.s", 1, false)]);
    kdb.assert_drivers(
        "m.p_none.valid",
        &[("m.s", 1, false), ("m.p_none.consumed", 1, true)],
    );
}

// ---------- struct member declaration locations ----------

#[derive(Clone, Copy, Default, ClTrace)]
pub struct MemberPayload {
    pub alpha: u32,
    pub beta: u16,
}

#[cl_component]
pub struct MemberModel {
    #[state(default = MemberPayload { alpha: 0, beta: 0 })]
    pub pkt: MemberPayload,
    #[state(default = 0)]
    pub plain: u64,
}

#[cl_impl]
impl MemberModel {
    #[commit]
    pub fn step(&mut self) {
        self.plain = self.pkt.alpha as u64;
    }
}

#[test]
fn struct_member_decl_loc_is_member_definition() {
    let mut sim = Sim::new();
    sim.add_named("m", MemberModel::cl_new());
    sim.elaborate().expect("elaborate");
    let kdb = emit(&sim);
    let decl_text = |name: &str| -> (String, String) {
        let sig = kdb.signal(name);
        assert!(sig.decl_file > 1, "{name} decl in a real source file");
        let (path, lines) = &kdb.files[sig.decl_file as usize - 1];
        (
            path.clone(),
            lines[sig.decl_line as usize - 1].clone(),
        )
    };
    let (alpha_path, alpha) = decl_text("m.pkt.alpha");
    let (_, beta) = decl_text("m.pkt.beta");
    let (_, plain) = decl_text("m.plain");
    assert!(alpha_path.ends_with("driver_cases.rs"), "{alpha_path}");
    assert!(alpha.contains("alpha"), "alpha decl: {alpha}");
    assert!(beta.contains("beta"), "beta decl: {beta}");
    assert!(plain.contains("plain"), "plain decl: {plain}");
    // Members do not share the instance field's line.
    assert_ne!(
        kdb.signal("m.pkt.alpha").decl_line,
        kdb.signal("m.pkt.beta").decl_line
    );
}
