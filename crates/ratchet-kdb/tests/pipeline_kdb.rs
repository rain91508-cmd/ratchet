//! KDB emission verified by parsing the payload ourselves.
//!
//! The WHAT loader silently substitutes a mock design when protobuf
//! decoding fails, so "it loads" proves nothing: this test decodes
//! the container with an independent generic protobuf parser and a
//! raw-block zstd frame reader (plus the system `zstd` when
//! present), then asserts the format invariants and the
//! KDB/FST name+width match on the stdlib pipeline.

use ratchet::Sim;
use ratchet_stdlib::pipeline::{demo_program, TopPipelineCL};
use std::collections::{HashMap, HashSet};
use std::io::Write as _;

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

/// Generic protobuf message: field number -> occurrences.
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
fn get_packed(m: &[(u32, Val)], field: u32) -> Vec<u64> {
    match get(m, field).first() {
        Some(Val::Bytes(b)) => {
            let mut out = Vec::new();
            let mut i = 0;
            while i < b.len() {
                out.push(varint(b, &mut i));
            }
            out
        }
        _ => Vec::new(),
    }
}

/// Decode a raw-block zstd frame, checking the frame structure the
/// emitter claims (single segment, FCS, raw blocks, last flag).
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

fn system_zstd_decode(frame: &[u8]) -> Option<Vec<u8>> {
    let mut child = std::process::Command::new("zstd")
        .args(["-d", "-c", "-q"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .ok()?;
    child.stdin.take()?.write_all(frame).ok()?;
    let out = child.wait_with_output().ok()?;
    assert!(out.status.success(), "system zstd decodes the frame");
    Some(out.stdout)
}

// ---------- decoded model ----------

struct Module {
    name: String,
    parent: u64,
    signal_defs: Vec<Vec<(u32, Val)>>,
    is_instance: bool,
    children: Vec<u64>,
    def_module: u64,
    start_id: u64,
}

fn build_pipeline() -> Sim {
    let mut sim = Sim::new();
    let top = TopPipelineCL::construct(&mut sim, demo_program());
    let status = top.borrow().status.clone();
    sim.declare_external(&status);
    sim.elaborate().expect("pipeline elaborates");
    sim
}

#[test]
fn pipeline_kdb_format_and_fst_match() {
    let mut sim = build_pipeline();
    let kdb = ratchet_kdb::emit_kdb(&sim, "pipeline");

    // Container: magic + u32 LE size + zstd frame.
    assert_eq!(&kdb[..4], b"CWDK");
    let declared = u32::from_le_bytes(kdb[4..8].try_into().unwrap()) as usize;
    let payload = zstd_raw_decode(&kdb[8..]);
    assert_eq!(declared, payload.len(), "header size = payload length");
    if let Some(via_system) = system_zstd_decode(&kdb[8..]) {
        assert_eq!(via_system, payload, "system zstd agrees");
    }

    let kb = parse_msg(&payload);
    // Header.
    let header = get_msgs(&kb, 1);
    assert_eq!(header.len(), 1);
    assert_eq!(get_str(&header[0], 1), "1.0");
    assert_eq!(get_str(&header[0], 2), "pipeline");
    // File infos/contents parallel: listing first, then the
    // real model source files with contents.
    let infos = get_msgs(&kb, 2);
    let contents = get_msgs(&kb, 3);
    assert!(infos.len() > 1, "real source files present: {}", infos.len());
    assert!(
        infos[1..].iter().all(|i| get_str(i, 1).ends_with(".rs")),
        "real files are model sources"
    );
    assert_eq!(contents.len(), infos.len());
    assert_eq!(get_str(&infos[0], 1), "pipeline.ratchet.txt");
    let total_lines = get_var(&infos[0], 2);
    assert!(total_lines > 10);
    assert_eq!(get_packed(&infos[0], 3).first(), Some(&0));
    let listing = match get(&contents[0], 1).first() {
        Some(Val::Bytes(b)) => String::from_utf8(b.clone()).unwrap(),
        _ => panic!("file content present"),
    };
    assert!(listing.contains("component fetch : FetchCL"));
    assert!(listing.contains("callee redirect"));

    // Modules.
    let modules: Vec<Module> = get_msgs(&kb, 4)
        .into_iter()
        .map(|m| Module {
            name: get_str(&m, 1),
            parent: get_var(&m, 2),
            signal_defs: get_msgs(&m, 4),
            is_instance: get_var(&m, 6) != 0,
            children: get_packed(&m, 7),
            def_module: get_var(&m, 8),
            start_id: get_var(&m, 9),
        })
        .collect();
    assert!(modules.len() > 20, "module count {}", modules.len());
    // Definitions first, parentless, work@-prefixed; then instances.
    let first_inst = modules.iter().position(|m| m.is_instance).unwrap();
    for m in &modules[..first_inst] {
        assert!(m.name.starts_with("work@"), "def name {}", m.name);
        assert_eq!(m.parent, 0);
        assert_eq!(m.def_module, 0);
    }
    for m in &modules[first_inst..] {
        assert!(m.def_module >= 1 && (m.def_module as usize) <= first_inst);
        assert!(m.signal_defs.is_empty(), "instances carry no signal defs");
    }
    // Parent/child consistency.
    for (i, m) in modules.iter().enumerate() {
        for &c in &m.children {
            assert_eq!(modules[c as usize - 1].parent, i as u64 + 1);
        }
        if m.parent != 0 {
            assert!(modules[m.parent as usize - 1].children.contains(&(i as u64 + 1)));
        }
    }

    // Hierarchy: exactly one, top is the synthetic TOP, all modules.
    let hiers = get_msgs(&kb, 5);
    assert_eq!(hiers.len(), 1);
    let top_id = get_var(&hiers[0], 1);
    assert_eq!(modules[top_id as usize - 1].name, "TOP");
    assert_eq!(get_packed(&hiers[0], 2).len(), modules.len());

    // Signal insts: contiguous partition in module order; def and
    // instance counts parallel.
    let insts = get_msgs(&kb, 6);
    let mut cursor = 0u64;
    for (i, m) in modules.iter().enumerate() {
        assert_eq!(m.start_id, cursor, "module {} start", m.name);
        let count = if m.is_instance {
            modules[m.def_module as usize - 1].signal_defs.len() as u64
        } else {
            m.signal_defs.len() as u64
        };
        for pos in 0..count {
            let inst = &insts[(cursor + pos) as usize];
            assert_eq!(get_var(inst, 5), i as u64 + 1, "inst parent module");
        }
        cursor += count;
    }
    assert_eq!(cursor as usize, insts.len(), "ranges cover all insts");

    // Drivers: pool partition, in range, inst 0 drives nothing
    // (definition-module signal with an empty driver slice; the
    // constant sentinel gid 0 is never a real instance signal).
    let pool = get_msgs(&kb, 7);
    let mut pool_cursor = 0u64;
    for inst in &insts {
        assert_eq!(get_var(inst, 6), pool_cursor, "driver slice partition");
        pool_cursor += get_var(inst, 7);
    }
    assert_eq!(pool_cursor as usize, pool.len());
    assert_eq!(get_var(&insts[0], 7), 0, "inst 0 has no drivers");
    assert!(!modules[0].is_instance, "inst 0 belongs to a definition module");
    for d in &pool {
        let gid = get_var(d, 1);
        assert!((gid as usize) < insts.len(), "driver gid in range");
        let line = get_var(d, 2);
        let file = get_var(d, 5);
        assert!(file >= 1 && (file as usize) <= infos.len(), "driver file in table");
        let file_lines = get_var(&infos[file as usize - 1], 2);
        assert!(line >= 1 && line <= file_lines, "driver line in its file");
    }

    // Instance signal full names (strip synthetic TOP) and widths.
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
    let mut kdb_signals: HashMap<String, (u64, u64)> = HashMap::new(); // name -> (gid, width)
    for (mi, m) in modules.iter().enumerate() {
        if !m.is_instance {
            continue;
        }
        let def = &modules[m.def_module as usize - 1];
        for (pos, sd) in def.signal_defs.iter().enumerate() {
            let gid = m.start_id + pos as u64;
            let width = get_var(&insts[gid as usize], 3) + 1; // msb+1, lsb=0
            assert_eq!(get_var(sd, 10) + 1, width, "def/inst width agree");
            let name = full_name(mi, &get_str(sd, 2));
            let name = name.strip_prefix("TOP.").unwrap_or(&name).to_string();
            assert!(kdb_signals.insert(name.clone(), (gid, width)).is_none(), "dup {name}");
        }
    }
    assert!(kdb_signals.len() > 200, "signal count {}", kdb_signals.len());

    // FST of the same Sim: every signal present, same path/width.
    let fst_path = std::env::temp_dir().join(format!(
        "ratchet-kdb-pipeline-{}.fst",
        std::process::id()
    ));
    sim.trace_fst(&fst_path).expect("trace starts");
    sim.tick_reset();
    for _ in 0..8 {
        sim.tick();
    }
    sim.trace_finish().expect("trace finishes");
    let wave = wellen::simple::read(&fst_path).expect("wellen reads FST");
    let mut fst_signals: HashMap<String, u64> = HashMap::new();
    for v in wave.hierarchy().all_vars() {
        let var = &wave.hierarchy()[v];
        // wellen renders array elements as `regs.[3]` and parses a
        // trailing `[msb:lsb]` range out of the stored FST name
        // into VarIndex; reconstruct the stored name (KDB/FST path
        // segments are `regs[3]`, range suffix iff msb != lsb).
        let mut name = var.full_name(wave.hierarchy()).replace(".[", "[");
        if let Some(index) = var.index() {
            if index.msb() != index.lsb() {
                name.push_str(&format!("[{}:{}]", index.msb(), index.lsb()));
            }
        }
        let width = var.length(wave.hierarchy()).unwrap_or(0) as u64;
        fst_signals.insert(name, width);
    }
    // WHAT constructs the waveform name as path + "[msb:lsb]" iff
    // msb != lsb (scalar bare); the FST leaf name must equal that
    // construction for every signal, not just the bare KDB name.
    let what_signals: HashMap<String, u64> = kdb_signals
        .iter()
        .map(|(name, (_, width))| {
            let constructed = if *width > 1 {
                format!("{name}[{}:0]", width - 1)
            } else {
                name.clone()
            };
            (constructed, *width)
        })
        .collect();
    assert_eq!(
        fst_signals.len(),
        what_signals.len(),
        "FST/KDB signal counts differ: only-fst {:?} only-kdb {:?}",
        fst_signals.keys().filter(|k| !what_signals.contains_key(*k)).take(5).collect::<Vec<_>>(),
        what_signals.keys().filter(|k| !fst_signals.contains_key(*k)).take(5).collect::<Vec<_>>(),
    );
    for (name, width) in &fst_signals {
        assert_eq!(
            what_signals.get(name),
            Some(width),
            "FST name {name} has no WHAT-constructed KDB match; only-kdb {:?}",
            what_signals.keys().filter(|k| !fst_signals.contains_key(*k)).take(5).collect::<Vec<_>>(),
        );
    }

    // Driver chain execute -> redirect -> fetch, by signal name.
    let gid_of = |name: &str| kdb_signals[name].0;
    let name_of: HashMap<u64, String> = kdb_signals
        .iter()
        .map(|(n, (g, _))| (*g, n.clone()))
        .collect();
    let drivers_of = |name: &str| -> Vec<(u64, u64, u64)> {
        // (driver gid, kind, edge)
        let inst = &insts[gid_of(name) as usize];
        let (start, count) = (get_var(inst, 6) as usize, get_var(inst, 7) as usize);
        pool[start..start + count]
            .iter()
            .map(|d| (get_var(d, 1), get_var(d, 3), get_var(d, 4)))
            .collect()
    };
    let driver_names = |name: &str| -> HashSet<String> {
        drivers_of(name)
            .into_iter()
            .filter(|(g, _, _)| *g != 0)
            .map(|(g, _, _)| name_of[&g].clone())
            .collect()
    };
    // Argument driven by the calling (execute) action's reads.
    let arg_drivers = driver_names("fetch.redirect.target");
    assert!(
        arg_drivers.iter().any(|n| n.starts_with("execute.")),
        "redirect arg driven from execute: {arg_drivers:?}"
    );
    assert!(drivers_of("fetch.redirect.target").iter().any(|(_, k, _)| *k == 4), "port kind");
    // Callee set: redir payload driven by the argument.
    assert!(driver_names("fetch.redir.payload").contains("fetch.redirect.target"));
    assert!(driver_names("fetch.redir.valid").contains("fetch.redirect.target")
        || driver_names("fetch.redir.valid").contains("fetch.redir.consumed"));
    // Fetch consumes redirect into pc_next; auto-commit into pc.
    assert!(driver_names("fetch.pc_next.value").contains("fetch.redir.payload"));
    let pc_drivers = drivers_of("fetch.pc");
    assert!(
        pc_drivers.iter().any(|(g, k, e)| {
            name_of.get(g).map(|n| n.as_str()) == Some("fetch.pc_next.value")
                && *k == 2
                && *e == 1
        }),
        "auto-commit edge pc_next.value -> pc (nonblocking, edge)"
    );
    // Derived rdy reads the slot equation.
    let rdy_drivers = driver_names("fetch.redirect.rdy");
    assert!(rdy_drivers.contains("fetch.redir.valid"), "rdy <- valid: {rdy_drivers:?}");
    assert!(rdy_drivers.contains("fetch.redir.consumed"), "rdy <- consumed");
    // Register file auto-commit pairing.
    assert!(driver_names("execute.regs[3]").contains("execute.regs_next.value[3]"));
    // Plain configuration has only the constant sentinel.
    let imem = drivers_of("fetch.imem[0].imm");
    assert!(imem.iter().all(|(g, k, _)| *g == 0 && *k == 0), "imem constant: {imem:?}");

    // Enum literals survive via type_definitions + type_name.
    let type_defs = get_msgs(&kb, 8);
    assert!(!type_defs.is_empty(), "enum type definitions present");
    let op_def = modules
        .iter()
        .filter(|m| !m.is_instance)
        .flat_map(|m| m.signal_defs.iter())
        .find(|sd| get_str(sd, 2) == "op" && get_var(sd, 3) == 12)
        .expect("enum signal def for op");
    let type_name = get_str(op_def, 6);
    assert!(!type_name.is_empty());
    let td = type_defs
        .iter()
        .find(|t| get_str(t, 1) == type_name)
        .expect("type definition for op enum");
    assert_eq!(get_var(td, 2), 12);
    let literals: Vec<String> = get_msgs(td, 7).iter().map(|e| get_str(e, 1)).collect();
    assert_eq!(literals, vec!["Addi", "Add", "Sub", "Div", "Beq", "Bne", "Halt"]);
}

#[test]
fn snapshot_api_and_empty_design() {
    // Snapshot entry point agrees with the Sim entry point modulo
    // the created-at header string (same payload structure/size
    // class); empty design still emits a legal container.
    let sim = build_pipeline();
    let snap = sim.design_snapshot();
    assert_eq!(snap.components.len(), 7);
    assert!(!snap.schedule.is_empty());
    assert!(snap.trace_signals.len() > 200);
    let via_snap = ratchet_kdb::emit_kdb_snapshot(&snap, "pipeline");
    assert_eq!(&via_snap[..4], b"CWDK");
    let payload = zstd_raw_decode(&via_snap[8..]);
    assert_eq!(
        u32::from_le_bytes(via_snap[4..8].try_into().unwrap()) as usize,
        payload.len()
    );

    let empty = Sim::new();
    let kdb = ratchet_kdb::emit_kdb(&empty, "empty");
    let payload = zstd_raw_decode(&kdb[8..]);
    let kb = parse_msg(&payload);
    assert_eq!(get_msgs(&kb, 5).len(), 1, "one hierarchy even when empty");
}

#[test]
fn rw_probe_named_in_listing_not_a_signal() {
    // Force/release (Q7): KDB listing names the rw probe and its
    // target; signals remain exactly the FST set (forced value
    // traces under the target's own name, no probe signal).
    use ratchet::{cl_component, cl_impl, Next, Probe};
    #[cl_component]
    pub struct Fetch {
        #[state(default = 0)]
        pub pc: u64,
        #[next]
        pub pc_next: Next<u64>,
        #[probe(rw, layer = "debug", target = self.pc)]
        pub pc_force: Probe<u64>,
    }
    impl Fetch {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl Fetch {
        #[once]
        pub fn step(&mut self) {
            self.pc_next.set(self.pc + 4);
        }
    }
    let mut sim = Sim::new();
    sim.add_named("fetch", Fetch::construct());
    sim.elaborate().expect("elaborate");
    let pc = sim.probe::<u64>("fetch.pc_force");
    sim.tick_reset();
    pc.force(0x100);
    sim.tick();
    let kdb = ratchet_kdb::emit_kdb(&sim, "fetch");
    let payload = zstd_raw_decode(&kdb[8..]);
    let kb = parse_msg(&payload);
    let contents = get_msgs(&kb, 3);
    let listing = match get(&contents[0], 1).first() {
        Some(Val::Bytes(b)) => String::from_utf8(b.clone()).unwrap(),
        _ => panic!("file content present"),
    };
    assert!(
        listing.contains("probe fetch.pc_force layer=debug rw target=fetch.pc"),
        "{listing}"
    );
    assert!(
        listing.contains("field pc_force"),
        "{listing}"
    );
    // Signal names: fetch.pc present, no pc_force signal.
    let modules = get_msgs(&kb, 4);
    let mut sig_names: Vec<String> = Vec::new();
    for m in &modules {
        for sd in get_msgs(m, 4) {
            sig_names.push(get_str(&sd, 2));
        }
    }
    assert!(sig_names.iter().any(|n| n == "pc"), "{sig_names:?}");
    assert!(
        sig_names.iter().all(|n| !n.contains("pc_force")),
        "{sig_names:?}"
    );
}

#[test]
fn compose_edges_named_in_listing_not_signals() {
    // Settled composition edges (§14): KDB listing records like
    // probes, not signals -- FST path-match invariant untouched.
    let mut sim = Sim::new();
    sim.record_compose_edge(ratchet::design::ComposeEdgeSnapshot {
        wrapper: "soc".into(),
        bind: "alloc.uart_map -> uart.map".into(),
        protocol: "ratchet_compose::protocols::AddressMapProtocol".into(),
        contract: "AddressMapIfc".into(),
        edge: "AddressEdge { base: Some(268435456), size: 4096 }".into(),
    });
    sim.elaborate().expect("elaborate");
    let snap = sim.design_snapshot();
    assert_eq!(snap.compose_edges.len(), 1);
    assert_eq!(snap.compose_edges[0].contract, "AddressMapIfc");
    let kdb = ratchet_kdb::emit_kdb(&sim, "soc");
    let payload = zstd_raw_decode(&kdb[8..]);
    let kb = parse_msg(&payload);
    let contents = get_msgs(&kb, 3);
    let listing = match get(&contents[0], 1).first() {
        Some(Val::Bytes(b)) => String::from_utf8(b.clone()).unwrap(),
        _ => panic!("file content present"),
    };
    assert!(
        listing.contains(
            "compose soc: alloc.uart_map -> uart.map [AddressMapIfc] \
             AddressEdge { base: Some(268435456), size: 4096 }"
        ),
        "{listing}"
    );
    // No compose signal enters the hierarchy.
    let modules = get_msgs(&kb, 4);
    let mut sig_names: Vec<String> = Vec::new();
    for m in &modules {
        for sd in get_msgs(m, 4) {
            sig_names.push(get_str(&sd, 2));
        }
    }
    assert!(sig_names.iter().all(|n| !n.contains("compose")), "{sig_names:?}");
}

#[test]
fn stateful_probe_named_in_listing_not_a_signal() {
    // Stateful probe: KDB listing names the accumulator and
    // its layer with the `state` marker; signals remain
    // exactly the FST set (no accumulator signal).
    use ratchet::{cl_component, cl_impl, probe, Next, ProbeState};
    #[cl_component]
    pub struct Fetch {
        #[state(default = 0)]
        pub pc: u64,
        #[next]
        pub pc_next: Next<u64>,
        #[probe(state, layer = "perf", default = 0)]
        pub cycles: ProbeState<u64>,
    }
    impl Fetch {
        pub fn construct() -> Self {
            Self::cl_new()
        }
    }
    #[cl_impl]
    impl Fetch {
        #[once]
        pub fn step(&mut self) {
            probe!(self.cycles += 1);
            self.pc_next.set(self.pc + 4);
        }
    }
    let mut sim = Sim::new();
    sim.add_named("fetch", Fetch::construct());
    sim.elaborate().expect("elaborate");
    let cycles = sim.probe::<u64>("fetch.cycles");
    assert!(cycles.is_state());
    sim.tick_reset();
    sim.tick();
    assert_eq!(cycles.sample(), Some(1));
    let kdb = ratchet_kdb::emit_kdb(&sim, "fetch");
    let payload = zstd_raw_decode(&kdb[8..]);
    let kb = parse_msg(&payload);
    let contents = get_msgs(&kb, 3);
    let listing = match get(&contents[0], 1).first() {
        Some(Val::Bytes(b)) => String::from_utf8(b.clone()).unwrap(),
        _ => panic!("file content present"),
    };
    assert!(
        listing.contains("probe fetch.cycles layer=perf state"),
        "{listing}"
    );
    assert!(
        listing.contains("field cycles") && listing.contains("state"),
        "{listing}"
    );
    let modules = get_msgs(&kb, 4);
    let mut sig_names: Vec<String> = Vec::new();
    for m in &modules {
        for sd in get_msgs(m, 4) {
            sig_names.push(get_str(&sd, 2));
        }
    }
    assert!(sig_names.iter().any(|n| n == "pc"), "{sig_names:?}");
    assert!(
        sig_names.iter().all(|n| !n.contains("cycles")),
        "{sig_names:?}"
    );
}
