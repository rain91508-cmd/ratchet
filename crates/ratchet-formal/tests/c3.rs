//! C3 gates: SV assertion emission + leaf binding (G1),
//! CL<->SV inductive refinement (G2), verdict (G3, docs).
//! Tool paths via RATCHET_FORMAL_YOSYS / RATCHET_FORMAL_SBY /
//! RATCHET_FORMAL_IVERILOG; absence is explicit skip, or
//! failure under RATCHET_FORMAL_REQUIRE_TOOLS=1. Solver
//! paths via RATCHET_FORMAL_Z3 / RATCHET_FORMAL_CVC5.

use ratchet_formal::corpus::*;
use ratchet_formal::prop::{NamedProp, Prop, PropKind};
use ratchet_formal::sv::{
    bind_leaf, bind_prop, emit_config_for, emit_monitor, run_tool, run_tool_env, sanitize,
    tool_gate, BoundClass, Timing,
};
use ratchet_formal::Encoded;
use ratchet_sv::{emit, emit_design, DesignConfig, PortGroup, PortKind, SourceFile, VersionSignal};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::time::Duration;

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn corpus_enc(name: &str) -> (Encoded, &'static CorpusEntry) {
    let entry = STDLIB_CORPUS
        .iter()
        .find(|e| e.name == name)
        .unwrap_or_else(|| panic!("corpus entry {name}"));
    let enc = encode_corpus_entry(entry)
        .unwrap_or_else(|e| panic!("encode {name}: {e}"));
    (enc, entry)
}

fn source_files(file: &str) -> Vec<SourceFile> {
    stdlib_sources(file)
        .into_iter()
        .enumerate()
        .map(|(i, text)| SourceFile::new(&format!("src{i}.rs"), text))
        .collect()
}

struct Dut {
    sv: String,
    module: String,
    ports: Vec<PortGroup>,
    signals: Vec<VersionSignal>,
}

const HIERARCHY_TOPS: &[&str] = &["TopCL", "BufferValidReadyCL", "TopPipelineCL"];

fn all_halt_imem_literal() -> String {
    // Instr { op: 3-bit tag (Halt = 6), rd/rs1/rs2 u8,
    // imm i64, target u32 } = 123 bits MSB-first;
    // [Instr; 16] element 0 at LSB, 1968 bits total.
    let mut acc = vec![0u8; (1968 + 7) / 8];
    for i in 0..16u32 {
        let bit = i * 123 + 120;
        for b in 0..3u32 {
            if (6u32 >> b) & 1 == 1 {
                let at = bit + b;
                acc[(at / 8) as usize] |= 1 << (at % 8);
            }
        }
    }
    let hex: String = acc.iter().rev().map(|b| format!("{b:02x}")).collect();
    format!("1968'h{hex}")
}

fn emit_dut(name: &str) -> Dut {
    let (_, entry) = corpus_enc(name);
    let sources = source_files(entry.file);
    let cfg = corpus_config(name);
    if HIERARCHY_TOPS.contains(&name) {
        let mut design = DesignConfig::new(name).expose_versions();
        design.top = emit_config_for(&cfg);
        if name == "TopPipelineCL" {
            // Match the encoder specialization: corpus imem is
            // all-Halt (Op tag 6, other fields 0), packed
            // MSB-first per Instr (123 bits), element 0 at LSB.
            design = design.instance(
                "fetch",
                ratchet_sv::EmitConfig::new("FetchCL")
                    .config_value("imem", &all_halt_imem_literal()),
            );
        }
        if name == "TopCL" {
            // Match the encoder specialization: source base/limit.
            design = design.instance(
                "source",
                ratchet_sv::EmitConfig::new("SourceCL")
                    .config_value("base", "0")
                    .config_value("limit", "16"),
            );
        }
        let e = emit_design(&sources, &design)
            .unwrap_or_else(|err| panic!("emit_design {name}: {err}"));
        Dut {
            sv: e.sv,
            module: e.top_module,
            ports: e.ports,
            signals: e.signals,
        }
    } else {
        let e = emit(&sources, &emit_config_for(&cfg).expose_versions())
            .unwrap_or_else(|err| panic!("emit {name}: {err}"));
        Dut {
            sv: e.sv,
            module: e.module_name,
            ports: e.ports,
            signals: e.signals,
        }
    }
}

/// Tool-absent discipline: skip-with-lines and pass
/// (tool_gate panics instead under
/// RATCHET_FORMAL_REQUIRE_TOOLS=1). Returns false when the
/// caller must skip; never assert after a skip.
fn tools_present(test: &str, tools: &[(&str, &str)]) -> bool {
    tools
        .iter()
        .all(|(env, bin)| tool_gate(test, env, bin).is_some())
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "ratchet-c3-{tag}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

// ---------- G1: leaf-binding census ----------

#[test]
fn c3_g1_leaf_binding_census() {
    for name in [
        "BypassQueueCL",
        "PipeValidCL",
        "PipeReadyCL",
        "NormalQueueCL",
        "CcFifoCL",
        "ArbiterCL",
        "IncrStage",
        "BufferValidReadyCL",
        "TopCL",
    ] {
        let (enc, _) = corpus_enc(name);
        let dut = emit_dut(name);
        let mut bound = 0usize;
        let mut refused: Vec<String> = Vec::new();
        for leaf in enc.ts.leaves.keys() {
            match bind_leaf(&enc, &dut.signals, &dut.ports, leaf) {
                Ok(_) => bound += 1,
                Err(e) => refused.push(e),
            }
        }
        println!(
            "{name}: {bound}/{} leaves bound, refused {refused:?} ports={:?}",
            enc.ts.leaves.len(),
            dut.ports
                .iter()
                .map(|g| format!("{}:{:?}:s{:?}", g.prefix, g.kind, g.site_index))
                .collect::<Vec<_>>()
        );
        // Every boundary-state leaf must bind through the
        // version-signal table, except Tier 2 ghost leaves:
        // ghost state has no SV counterpart and binding it
        // refuses by name.
        for v in &enc.ts.state {
            if enc.ghost_leaves.contains(&v.name) {
                let e = bind_leaf(&enc, &dut.signals, &dut.ports, &v.name)
                    .unwrap_err();
                assert!(e.contains("ghost leaf"), "{name} {}: {e}", v.name);
                continue;
            }
            let b = bind_leaf(&enc, &dut.signals, &dut.ports, &v.name)
                .unwrap_or_else(|e| panic!("{name} state leaf {}: {e}", v.name));
            assert_eq!(b.timing, Timing::Registered, "{name} {}", v.name);
            assert!(
                matches!(b.class, BoundClass::State(_)),
                "{name} {}",
                v.name
            );
        }
    }
    // Spot-check the binding discipline by name.
    let (enc, _) = corpus_enc("BypassQueueCL");
    let dut = emit_dut("BypassQueueCL");
    let count = bind_leaf(&enc, &dut.signals, &dut.ports, "count").unwrap();
    assert_eq!(count.expr, "obs_count_v");
    assert_eq!(count.timing, Timing::Registered);
    let called = bind_leaf(&enc, &dut.signals, &dut.ports, "enq_called").unwrap();
    assert_eq!(called.expr, "(enq_valid && enq_ready)");
    assert_eq!(called.timing, Timing::Comb);
    let ret = bind_leaf(&enc, &dut.signals, &dut.ports, "deq_ret").unwrap();
    assert_eq!(ret.expr, "deq_ret");
    let (enc, _) = corpus_enc("CcFifoCL");
    let dut = emit_dut("CcFifoCL");
    let len = bind_leaf(&enc, &dut.signals, &dut.ports, "push_batch.len").unwrap();
    assert_eq!(len.expr, "obs_push_batch_len_v");
    assert_eq!(len.width, 2, "batch cap 1: count_v width cw+1 = 2");
    let (enc, _) = corpus_enc("BufferValidReadyCL");
    let dut = emit_dut("BufferValidReadyCL");
    let leaf = bind_leaf(&enc, &dut.signals, &dut.ports, "pipe_valid.out.valid").unwrap();
    assert_eq!(leaf.expr, "obs_pipe_valid_out_valid_v");
}

#[test]
fn c3_g1_binding_refusals() {
    let (enc, _) = corpus_enc("BypassQueueCL");
    let dut = emit_dut("BypassQueueCL");
    // Unknown leaf.
    let e = bind_leaf(&enc, &dut.signals, &dut.ports, "count.field").unwrap_err();
    assert!(e.contains("not in the census"), "{e}");
    // Emission without expose_versions: no observation port.
    let (_, entry) = corpus_enc("BypassQueueCL");
    let plain = emit(
        &source_files(entry.file),
        &emit_config_for(&corpus_config("BypassQueueCL")),
    )
    .unwrap();
    let e = bind_leaf(&enc, &plain.signals, &plain.ports, "count").unwrap_err();
    assert!(e.contains("expose_versions"), "{e}");
    // Blackbox / no signals: state leaf refuses by name.
    let e = bind_leaf(&enc, &[], &dut.ports, "count").unwrap_err();
    assert!(e.contains("refused by name"), "{e}");
    // Monitor with an unbound leaf refuses.
    let prop = Prop::cmp("count", "<=", 4);
    let named = NamedProp {
        kind: PropKind::Assert,
        name: Some("p".into()),
        prop,
        form: ratchet_formal::prop::StmtForm::Property,
        action: None,
    };
    let e = emit_monitor("mon", &named, &[]).err().unwrap();
    assert!(e.contains("no binding"), "{e}");
    println!("binding refusals named as expected");
}

// ---------- G1: monitor differential vs evaluator ----------

fn legal_stimulus(
    enc: &Encoded,
    cycles: usize,
    seed: u64,
    directed: &[&[(&str, u128)]],
) -> Vec<BTreeMap<String, u128>> {
    let ts = &enc.ts;
    let mut rng = Lcg(seed | 1);
    let mut state = ts.initial_state();
    let mut out = Vec::new();
    for cyc in 0..cycles {
        let mut inputs: BTreeMap<String, u128> = BTreeMap::new();
        for v in &ts.inputs {
            let val = if v.name.ends_with("_called") || v.name.ends_with("_ok") {
                rng.below(2) as u128
            } else {
                rng.below(16) as u128
            };
            inputs.insert(v.name.clone(), val);
        }
        if let Some(dir) = directed.get(cyc) {
            for (k, v) in *dir {
                inputs.insert(k.to_string(), *v);
            }
        }
        let (_, _, _, legal, _) = ts.eval_tick(&state, &inputs);
        if !legal {
            for (k, v) in inputs.iter_mut() {
                if k.ends_with("_called") {
                    *v = 0;
                }
            }
            // Directed cycles must be legal as directed.
            if cyc < directed.len() {
                let (_, _, _, legal, _) = ts.eval_tick(&state, &inputs);
                assert!(legal, "{}: directed cycle {cyc} illegal", ts.name);
            }
        }
        let (next, _, _) = ts.step_concrete(&state, &inputs);
        state = next;
        out.push(inputs);
    }
    out
}

/// DUT port drive value for one cycle from TS inputs.
fn port_drive(
    dut: &Dut,
    inputs: &BTreeMap<String, u128>,
) -> BTreeMap<String, u128> {
    let mut drive = BTreeMap::new();
    for g in &dut.ports {
        match g.kind {
            PortKind::Callee => {
                drive.insert(
                    format!("{}_valid", g.prefix),
                    inputs
                        .get(&format!("{}_called", g.prefix))
                        .copied()
                        .unwrap_or(0),
                );
                if g.arg_width > 0 {
                    drive.insert(
                        format!("{}_arg", g.prefix),
                        inputs
                            .get(&format!("{}_arg0", g.prefix))
                            .copied()
                            .unwrap_or(0),
                    );
                }
            }
            PortKind::Caller => {
                // Find the TS ok/ret input for this group.
                let mut ready = 0;
                let mut ret = 0;
                for (k, v) in inputs {
                    for suffix in ["_ok", "_ret"] {
                        if let Some(base) = k.strip_suffix(suffix) {
                            if let Some((field_part, site_part)) =
                                base.rsplit_once("_site")
                            {
                                let site: usize =
                                    site_part.parse().unwrap_or(usize::MAX);
                                let (field, elem) =
                                    match field_part.split_once('[') {
                                        Some((f, rest)) => (
                                            f.to_string(),
                                            rest.trim_end_matches(']')
                                                .parse::<usize>()
                                                .ok(),
                                        ),
                                        None => (field_part.to_string(), None),
                                    };
                                if field == g.name
                                    && elem == g.caller_index
                                    && (g.site_index == Some(site)
                                        || (g.site_index.is_none() && site == 0))
                                {
                                    if suffix == "_ok" {
                                        ready = *v;
                                    } else {
                                        ret = *v;
                                    }
                                }
                            }
                        }
                    }
                }
                drive.insert(format!("{}_ready", g.prefix), ready);
                if g.ret_width > 0 && !g.rdy_only {
                    drive.insert(format!("{}_ret", g.prefix), ret);
                }
            }
        }
    }
    drive
}

fn monitor_differential(
    name: &str,
    named: &NamedProp,
    cycles: usize,
    seed: u64,
    directed: &[&[(&str, u128)]],
) -> (usize, Option<usize>) {
    let (enc, _) = corpus_enc(name);
    let dut = emit_dut(name);
    let bindings = bind_prop(&enc, &dut.signals, &dut.ports, &named.prop)
        .unwrap_or_else(|e| panic!("{name} bind: {e}"));
    let mon = emit_monitor("mon", named, &bindings).unwrap();
    let stim = legal_stimulus(&enc, cycles, seed, directed);
    // Evaluator rows.
    let mut state = enc.ts.initial_state();
    let mut rows: Vec<BTreeMap<String, u128>> = Vec::new();
    for inputs in &stim {
        let (next, _, leaves) = enc.ts.step_concrete(&state, inputs);
        rows.push(leaves);
        state = next;
    }
    // Testbench.
    let mut tb = String::new();
    tb.push_str("`timescale 1ns/1ps\nmodule tb;\n    logic clk = 0;\n    logic rst = 1;\n");
    for g in &dut.ports {
        match g.kind {
            PortKind::Callee => {
                tb.push_str(&format!("    logic {}_valid = 0;\n", g.prefix));
                tb.push_str(&format!("    logic {}_ready;\n", g.prefix));
                if g.arg_width > 0 {
                    tb.push_str(&format!(
                        "    logic [{}:0] {}_arg = 0;\n",
                        g.arg_width - 1,
                        g.prefix
                    ));
                }
                if g.ret_width > 0 {
                    tb.push_str(&format!(
                        "    logic [{}:0] {}_ret;\n",
                        g.ret_width - 1,
                        g.prefix
                    ));
                }
            }
            PortKind::Caller => {
                if !g.rdy_only {
                    tb.push_str(&format!("    logic {}_valid;\n", g.prefix));
                    if g.arg_width > 0 {
                        tb.push_str(&format!(
                            "    logic [{}:0] {}_arg;\n",
                            g.arg_width - 1,
                            g.prefix
                        ));
                    }
                }
                tb.push_str(&format!("    logic {}_ready = 0;\n", g.prefix));
                if g.ret_width > 0 && !g.rdy_only {
                    tb.push_str(&format!(
                        "    logic [{}:0] {}_ret = 0;\n",
                        g.ret_width - 1,
                        g.prefix
                    ));
                }
            }
        }
    }
    for sig in &dut.signals {
        for slot in [&sig.q, &sig.v, &sig.c, &sig.d] {
            if let Some(ps) = slot {
                if let Some(obs) = &ps.obs {
                    if ps.width <= 1 {
                        tb.push_str(&format!("    logic {obs};\n"));
                    } else {
                        tb.push_str(&format!(
                            "    logic [{}:0] {obs};\n",
                            ps.width - 1
                        ));
                    }
                }
            }
        }
    }
    tb.push_str("    logic bad, hit, attempt_valid;\n");
    tb.push_str(&format!("    {} dut (.clk(clk), .rst(rst)", dut.module));
    for g in &dut.ports {
        tb.push_str(&format!(", .{}_valid({}_valid)", g.prefix, g.prefix));
        tb.push_str(&format!(", .{}_ready({}_ready)", g.prefix, g.prefix));
        if g.arg_width > 0 {
            tb.push_str(&format!(", .{}_arg({}_arg)", g.prefix, g.prefix));
        }
        if g.ret_width > 0 && !g.rdy_only {
            tb.push_str(&format!(", .{}_ret({}_ret)", g.prefix, g.prefix));
        }
    }
    for sig in &dut.signals {
        for slot in [&sig.q, &sig.v, &sig.c, &sig.d] {
            if let Some(ps) = slot {
                if let Some(obs) = &ps.obs {
                    tb.push_str(&format!(", .{obs}({obs})"));
                }
            }
        }
    }
    tb.push_str(");\n    mon u_mon (.clk(clk), .rst(rst)");
    for b in &bindings {
        tb.push_str(&format!(", .in_{}({})", sanitize(&b.leaf), b.expr));
    }
    tb.push_str(", .bad(bad), .hit(hit), .attempt_valid(attempt_valid));\n");
    tb.push_str("    initial begin\n        #2 clk = 1; #5 clk = 0; rst = 0;\n");
    for inputs in &stim {
        let drive = port_drive(&dut, inputs);
        for (port, val) in &drive {
            tb.push_str(&format!("        {port} = {val};\n"));
        }
        tb.push_str(
            "        #4 $display(\"CYC bad=%0d hit=%0d valid=%0d\", bad, hit, attempt_valid);\n        #1 clk = 1; #5 clk = 0;\n",
        );
    }
    tb.push_str("        $finish;\n    end\nendmodule\n");
    let dir = temp_dir(&format!("mon-{name}"));
    std::fs::write(dir.join("dut.sv"), &dut.sv).unwrap();
    std::fs::write(dir.join("mon.sv"), &mon.sv).unwrap();
    std::fs::write(dir.join("tb.sv"), &tb).unwrap();
    let Some(iverilog) = tool_gate(
        "c3_g1_monitor_differential",
        "RATCHET_FORMAL_IVERILOG",
        "iverilog",
    ) else {
        return (0, None);
    };
    let run = run_tool(
        &iverilog,
        &["-g2012", "-o", "sim", "dut.sv", "mon.sv", "tb.sv"],
        &dir,
        Duration::from_secs(60),
    );
    assert!(
        run.success,
        "{name} iverilog compile failed:\n{}\n{}",
        run.stdout, run.stderr
    );
    let Some(vvp) = tool_gate("c3_g1_monitor_differential", "RATCHET_FORMAL_VVP", "vvp")
    else {
        return (0, None);
    };
    let run = run_tool(&vvp, &["sim"], &dir, Duration::from_secs(60));
    assert!(run.success, "{name} sim failed: {}", run.stderr);
    let mut sim_rows: Vec<(bool, bool, bool)> = Vec::new();
    for line in run.stdout.lines() {
        if let Some(rest) = line.strip_prefix("CYC ") {
            let mut bad = false;
            let mut hit = false;
            let mut valid = false;
            for part in rest.split_whitespace() {
                let (k, v) = part.split_once('=').unwrap();
                match k {
                    "bad" => bad = v == "1",
                    "hit" => hit = v == "1",
                    "valid" => valid = v == "1",
                    _ => {}
                }
            }
            sim_rows.push((bad, hit, valid));
        }
    }
    assert_eq!(sim_rows.len(), cycles, "{name}: sim cycle count");
    let mut checked = 0usize;
    let mut first_bad: Option<usize> = None;
    for (c, (bad, hit, valid)) in sim_rows.iter().enumerate() {
        let expect_valid = c as u32 >= mon.window + mon.past;
        assert_eq!(
            *valid, expect_valid,
            "{name} cycle {c}: attempt_valid {valid} != {expect_valid}"
        );
        if !valid {
            continue;
        }
        let t = c - mon.window as usize;
        // Monitor attempt semantics for always(p): p at attempt
        // t (the evaluator's Always verdict at t is trace-global).
        let effective = match &named.prop {
            Prop::Always(inner) => inner.as_ref(),
            p => p,
        };
        let verdict = effective.eval(&rows, t);
        match verdict {
            Some(true) => {
                assert!(!bad && *hit, "{name} cycle {c} (attempt {t}): evaluator holds, monitor bad={bad} hit={hit}");
            }
            Some(false) => {
                assert!(*bad && !hit, "{name} cycle {c} (attempt {t}): evaluator violates, monitor bad={bad} hit={hit}");
                if first_bad.is_none() {
                    first_bad = Some(t);
                }
            }
            None => panic!("{name} attempt {t}: evaluator undecided inside trace"),
        }
        checked += 1;
    }
    println!(
        "{name} {}: {checked} attempts agree (window {}, past {}), first violating attempt {first_bad:?}",
        named.name.as_deref().unwrap_or("prop"),
        mon.window,
        mon.past
    );
    (checked, first_bad)
}

fn assert_prop(name: &str, prop: Prop) -> NamedProp {
    NamedProp {
        kind: PropKind::Assert,
        name: Some(name.to_string()),
        prop,
        form: ratchet_formal::prop::StmtForm::Property,
        action: None,
    }
}

#[test]
fn c3_g1_monitor_differential() {
    if !tools_present(
        "c3_g1_monitor_differential",
        &[
            ("RATCHET_FORMAL_IVERILOG", "iverilog"),
            ("RATCHET_FORMAL_VVP", "vvp"),
        ],
    ) {
        return;
    }
    let enq = |v: u128| -> Vec<(&'static str, u128)> {
        vec![("enq_called", 1), ("enq_arg0", v), ("deq_called", 0), ("peek_called", 0)]
    };
    let fill: Vec<Vec<(&str, u128)>> = (0..4).map(|i| enq(10 + i)).collect();
    let fill_refs: Vec<&[(&str, u128)]> =
        fill.iter().map(|v| v.as_slice()).collect();
    // BypassQueue: invariant, deq provenance, next-valid,
    // $past, cover, and the planted false count<=1.
    let (n, bad) = monitor_differential(
        "BypassQueueCL",
        &assert_prop("count_le_4", Prop::Always(Box::new(Prop::cmp("count", "<=", 4)))),
        80,
        0xc301,
        &fill_refs,
    );
    assert!(n > 0 && bad.is_none());
    let p1 = Prop::Overlap(
        Box::new(Prop::leaf("deq_called")),
        Box::new(Prop::Or(vec![
            Prop::cmp("count", ">", 0),
            Prop::leaf("push_req.valid"),
            Prop::leaf("enq_called"),
        ])),
    );
    let (_, bad) =
        monitor_differential("BypassQueueCL", &assert_prop("deq_provenance", p1), 80, 0xc302, &fill_refs);
    assert!(bad.is_none(), "deq provenance must hold");
    let (_, bad) = monitor_differential(
        "BypassQueueCL",
        &assert_prop(
            "enq_next_valid",
            Prop::NonOverlap(
                Box::new(Prop::leaf("enq_called")),
                Box::new(Prop::leaf("push_req.valid")),
            ),
        ),
        80,
        0xc303,
        &fill_refs,
    );
    assert!(bad.is_none());
    let past_prop = Prop::Overlap(
        Box::new(Prop::leaf("deq_called")),
        Box::new(Prop::Or(vec![
            Prop::cmp("count", ">", 0),
            Prop::leaf("push_req.valid"),
            Prop::leaf("enq_called"),
            Prop::Past(Box::new(Prop::leaf("enq_called"))),
        ])),
    );
    let (_, bad) =
        monitor_differential("BypassQueueCL", &assert_prop("deq_past", past_prop), 80, 0xc304, &fill_refs);
    assert!(bad.is_none());
    // Planted false: count <= 1 (fill reaches 2 at attempt 2).
    let (_, bad) = monitor_differential(
        "BypassQueueCL",
        &assert_prop("planted_count_le_1", Prop::Always(Box::new(Prop::cmp("count", "<=", 1)))),
        40,
        0xc305,
        &fill_refs,
    );
    assert_eq!(bad, Some(3), "planted property first violating attempt");
    // Cover: deq with count >= 2 eventually hits.
    let cover = NamedProp {
        kind: PropKind::Cover,
        name: Some("deq_count_ge_2".into()),
        prop: Prop::Overlap(
            Box::new(Prop::leaf("deq_called")),
            Box::new(Prop::cmp("count", ">=", 2)),
        ),
        form: ratchet_formal::prop::StmtForm::Property,
        action: None,
    };
    let directed: Vec<Vec<(&str, u128)>> = vec![
        enq(1),
        enq(2),
        enq(3),
        vec![("enq_called", 0), ("deq_called", 1), ("peek_called", 0)],
    ];
    let drefs: Vec<&[(&str, u128)]> = directed.iter().map(|v| v.as_slice()).collect();
    let (n, _) = monitor_differential("BypassQueueCL", &cover, 40, 0xc306, &drefs);
    assert!(n > 0);
    // PipeValid / PipeReady next-valid + eventually.
    for name in ["PipeValidCL", "PipeReadyCL"] {
        let (_, bad) = monitor_differential(
            name,
            &assert_prop(
                "enq_next_valid",
                Prop::NonOverlap(
                    Box::new(Prop::leaf("enq_called")),
                    Box::new(Prop::leaf("out.valid")),
                ),
            ),
            80,
            0xc307,
            &[],
        );
        assert!(bad.is_none(), "{name} enq_next_valid");
        let (_, bad) = monitor_differential(
            name,
            &assert_prop(
                "enq_eventually_valid",
                Prop::Overlap(
                    Box::new(Prop::leaf("enq_called")),
                    Box::new(Prop::Eventually(1, Box::new(Prop::leaf("out.valid")))),
                ),
            ),
            80,
            0xc308,
            &[],
        );
        assert!(bad.is_none(), "{name} enq_eventually_valid");
    }
    // NormalQueue invariant + planted.
    let (_, bad) = monitor_differential(
        "NormalQueueCL",
        &assert_prop("count_le_4", Prop::Always(Box::new(Prop::cmp("count", "<=", 4)))),
        80,
        0xc309,
        &fill_refs,
    );
    assert!(bad.is_none());
    let (_, bad) = monitor_differential(
        "NormalQueueCL",
        &assert_prop("planted_count_le_1", Prop::Always(Box::new(Prop::cmp("count", "<=", 1)))),
        40,
        0xc30a,
        &fill_refs,
    );
    assert!(bad.is_some(), "planted NormalQueue property must violate");
    // CcFifo: Int batch-len leaf + count invariant.
    let (_, bad) = monitor_differential(
        "CcFifoCL",
        &assert_prop(
            "batch_len_le_1",
            Prop::Always(Box::new(Prop::cmp("push_batch.len", "<=", 1))),
        ),
        80,
        0xc30b,
        &[],
    );
    assert!(bad.is_none());
    let (_, bad) = monitor_differential(
        "CcFifoCL",
        &assert_prop("count_le_4", Prop::Always(Box::new(Prop::cmp("count", "<=", 4)))),
        80,
        0xc30c,
        &[],
    );
    assert!(bad.is_none());
    // Hierarchy top forwarded-interface property.
    let (_, bad) = monitor_differential(
        "BufferValidReadyCL",
        &assert_prop(
            "enq_next_occupied",
            Prop::NonOverlap(
                Box::new(Prop::leaf("enq_called")),
                Box::new(Prop::Or(vec![
                    Prop::leaf("pipe_valid.out.valid"),
                    Prop::leaf("pipe_ready.out.valid"),
                ])),
            ),
        ),
        80,
        0xc30d,
        &[],
    );
    assert!(bad.is_none(), "BVR forwarded enq_next_occupied");
}

// ---------- G1: yosys read/check + sby BMC ----------

fn formal_top(name: &str, named: &NamedProp) -> (String, String) {
    let (enc, _) = corpus_enc(name);
    let dut = emit_dut(name);
    let bindings = bind_prop(&enc, &dut.signals, &dut.ports, &named.prop).unwrap();
    let mon = emit_monitor("mon", named, &bindings).unwrap();
    let mut top = String::new();
    top.push_str("`timescale 1ns/1ps\n`default_nettype none\nmodule formal_top (\n    input logic clk,\n    input logic rst");
    // Free inputs: callee valid/arg, caller ready/ret.
    let mut decls: Vec<String> = Vec::new();
    for g in &dut.ports {
        match g.kind {
            PortKind::Callee => {
                decls.push(format!("    input logic {}_valid", g.prefix));
                if g.arg_width > 0 {
                    decls.push(format!(
                        "    input logic [{}:0] {}_arg",
                        g.arg_width - 1,
                        g.prefix
                    ));
                }
            }
            PortKind::Caller => {
                decls.push(format!("    input logic {}_ready", g.prefix));
                if g.ret_width > 0 && !g.rdy_only {
                    decls.push(format!(
                        "    input logic [{}:0] {}_ret",
                        g.ret_width - 1,
                        g.prefix
                    ));
                }
            }
        }
    }
    for d in &decls {
        top.push_str(",\n");
        top.push_str(d);
    }
    top.push_str("\n);\n");
    for g in &dut.ports {
        match g.kind {
            PortKind::Callee => {
                top.push_str(&format!("    logic {}_ready;\n", g.prefix));
                if g.ret_width > 0 {
                    top.push_str(&format!(
                        "    logic [{}:0] {}_ret;\n",
                        g.ret_width - 1,
                        g.prefix
                    ));
                }
            }
            PortKind::Caller => {
                if !g.rdy_only {
                    top.push_str(&format!("    logic {}_valid;\n", g.prefix));
                    if g.arg_width > 0 {
                        top.push_str(&format!(
                            "    logic [{}:0] {}_arg;\n",
                            g.arg_width - 1,
                            g.prefix
                        ));
                    }
                }
            }
        }
    }
    for sig in &dut.signals {
        for slot in [&sig.q, &sig.v, &sig.c, &sig.d] {
            if let Some(ps) = slot {
                if let Some(obs) = &ps.obs {
                    if ps.width <= 1 {
                        top.push_str(&format!("    logic {obs};\n"));
                    } else {
                        top.push_str(&format!(
                            "    logic [{}:0] {obs};\n",
                            ps.width - 1
                        ));
                    }
                }
            }
        }
    }
    top.push_str("    logic bad, hit, attempt_valid;\n");
    top.push_str(&format!("    {} dut (.clk(clk), .rst(rst)", dut.module));
    for g in &dut.ports {
        top.push_str(&format!(", .{}_valid({}_valid)", g.prefix, g.prefix));
        top.push_str(&format!(", .{}_ready({}_ready)", g.prefix, g.prefix));
        if g.arg_width > 0 {
            top.push_str(&format!(", .{}_arg({}_arg)", g.prefix, g.prefix));
        }
        if g.ret_width > 0 && !g.rdy_only {
            top.push_str(&format!(", .{}_ret({}_ret)", g.prefix, g.prefix));
        }
    }
    for sig in &dut.signals {
        for slot in [&sig.q, &sig.v, &sig.c, &sig.d] {
            if let Some(ps) = slot {
                if let Some(obs) = &ps.obs {
                    top.push_str(&format!(", .{obs}({obs})"));
                }
            }
        }
    }
    top.push_str(");\n    mon u_mon (.clk(clk), .rst(rst)");
    for b in &bindings {
        top.push_str(&format!(", .in_{}({})", sanitize(&b.leaf), b.expr));
    }
    top.push_str(", .bad(bad), .hit(hit), .attempt_valid(attempt_valid));\n");
    // Edge-aligned reset: rst held for the first cycle only.
    top.push_str("`ifdef RATCHET_FORMAL_ASSERT\n    reg past_valid = 0;\n    always @(posedge clk) past_valid <= 1;\n    always @(posedge clk) begin\n        if (!past_valid) assume (rst); else assume (!rst);\n    end\n`endif\n");
    top.push_str("endmodule\n`default_nettype wire\n");
    (format!("{}\n{}\n{}", dut.sv, mon.sv, top), "formal_top".into())
}

fn sby_bmc(name: &str, named: &NamedProp, depth: u32, expect_pass: bool) {
    let Some(sby) = tool_gate("c3_g1_sby_bmc", "RATCHET_FORMAL_SBY", "sby") else {
        return;
    };
    let (sv, top) = formal_top(name, named);
    let dir = temp_dir(&format!("sby-{name}-{}", named.name.as_deref().unwrap_or("p")));
    std::fs::write(dir.join("design.sv"), &sv).unwrap();
    let cfg = ratchet_formal::refine::sby_config(&top, "bmc", depth, "z3");
    std::fs::write(dir.join("check.sby"), cfg).unwrap();
    let extra = engine_path(&sby);
    let run = run_tool_env(
        &sby,
        &["-f", "check.sby"],
        &dir,
        Duration::from_secs(120),
        &[("PATH", extra)],
    );
    println!(
        "{name} {} sby bmc depth {depth}: success={} timed_out={} elapsed={:?}",
        named.name.as_deref().unwrap_or("prop"),
        run.success,
        run.timed_out,
        run.elapsed
    );
    assert!(!run.timed_out, "{name}: sby BMC timed out (Unknown, not green)");
    if expect_pass {
        assert!(
            run.success,
            "{name} {}: sby BMC must pass:\n{}\n{}",
            named.name.as_deref().unwrap_or("prop"),
            run.stdout,
            run.stderr
        );
    } else {
        assert!(
            !run.success,
            "{name} {}: planted property must fail sby BMC:\n{}",
            named.name.as_deref().unwrap_or("prop"),
            run.stdout
        );
    }
}

#[test]
fn c3_g1_yosys_and_sby() {
    // yosys read/check of emitted corpus modules.
    if let Some(yosys) = tool_gate("c3_g1_yosys", "RATCHET_FORMAL_YOSYS", "yosys") {
        for name in ["BypassQueueCL", "PipeValidCL", "CcFifoCL", "BufferValidReadyCL", "TopCL"] {
            let dut = emit_dut(name);
            let dir = temp_dir(&format!("yosys-{name}"));
            std::fs::write(dir.join("dut.sv"), &dut.sv).unwrap();
            let script = format!(
                "read_verilog -sv dut.sv; hierarchy -top {}; proc; check -assert",
                dut.module
            );
            let run = run_tool(&yosys, &["-q", "-p", &script], &dir, Duration::from_secs(120));
            println!("yosys check {name}: success={} elapsed={:?}", run.success, run.elapsed);
            assert!(
                run.success,
                "yosys check {name} failed:\n{}\n{}",
                run.stdout, run.stderr
            );
        }
    }
    // sby BMC: true properties clean, planted fails. Reset is
    // a free input in BMC; the monitor/DUT async reset makes
    // the first cycles reset cycles, attempts count from
    // cycle_count, so depth must exceed the fill length.
    sby_bmc(
        "BypassQueueCL",
        &assert_prop("count_le_4", Prop::Always(Box::new(Prop::cmp("count", "<=", 4)))),
        12,
        true,
    );
    sby_bmc(
        "BypassQueueCL",
        &assert_prop("planted_count_le_1", Prop::Always(Box::new(Prop::cmp("count", "<=", 1)))),
        10,
        false,
    );
    sby_bmc(
        "BufferValidReadyCL",
        &assert_prop(
            "enq_next_occupied",
            Prop::NonOverlap(
                Box::new(Prop::leaf("enq_called")),
                Box::new(Prop::Or(vec![
                    Prop::leaf("pipe_valid.out.valid"),
                    Prop::leaf("pipe_ready.out.valid"),
                ])),
            ),
        ),
        10,
        true,
    );
}

// ---------- packed-slice binding differential ----------
//
// Hand-written packed layouts, derived from the struct
// declarations in the stdlib sources (declaration order,
// MSB-first; enum tag above the payload region), NOT from
// the emitter slice table. The table test asserts the
// emitter table equals these; the Icarus differential
// drives/samples the DUT through these layouts against
// transition-system leaf values (and, for CounterCL,
// simulator field values), so a wrong-but-consistent
// slice table cannot pass silently.

type HandSlices = &'static [(&'static str, u32, u32)];

const COUNTER_STEP_ARG: HandSlices = &[
    (".clr", 11, 11),
    (".en", 10, 10),
    (".load", 9, 9),
    (".down", 8, 8),
    (".d", 7, 0),
];
const ARB_SEND_ARG: HandSlices = &[(".data", 95, 32), (".idx", 31, 0)];
const OPTION_U64_RET: HandSlices = &[(".is_some", 64, 64), (".value", 63, 0)];
const PACKET_BEAT: HandSlices = &[
    (".first", 129, 129),
    (".last", 128, 128),
    (".payload", 127, 64),
    (".param", 63, 0),
];
// FetchPkt { pc: u32, instr: Instr, fresh: bool },
// Instr { op: Op (7 unit variants, 3-bit tag), rd: u8,
// rs1: u8, rs2: u8, imm: i64, target: u32 }.
const FETCH_PKT: HandSlices = &[
    (".pc", 155, 124),
    (".instr.op.tag", 123, 121),
    (".instr.rd", 120, 113),
    (".instr.rs1", 112, 105),
    (".instr.rs2", 104, 97),
    (".instr.imm", 96, 33),
    (".instr.target", 32, 1),
    (".fresh", 0, 0),
];
// DecPkt { pc, instr, fresh, latency: u32 }.
const DEC_PKT: HandSlices = &[
    (".pc", 187, 156),
    (".instr.op.tag", 155, 153),
    (".instr.rd", 152, 145),
    (".instr.rs1", 144, 137),
    (".instr.rs2", 136, 129),
    (".instr.imm", 128, 65),
    (".instr.target", 64, 33),
    (".fresh", 32, 32),
    (".latency", 31, 0),
];

fn hand_slices(name: &str, prefix: &str, is_arg: bool) -> Option<HandSlices> {
    match (name, prefix, is_arg) {
        ("CounterCL", "step", true) => Some(COUNTER_STEP_ARG),
        ("ChiselArbiterCL", "send", true) => Some(ARB_SEND_ARG),
        ("ChiselArbiterCL", "out_data", false) => Some(OPTION_U64_RET),
        ("PacketArbiterCL", p, _) if p.starts_with("enq") => Some(PACKET_BEAT),
        ("PacketArbiterCL", "deq" | "peek", false) => Some(PACKET_BEAT),
        ("FetchCL", "send", true) => Some(FETCH_PKT),
        ("DecodeCL", "deq_in", false) => Some(FETCH_PKT),
        ("DecodeCL", "send", true) => Some(DEC_PKT),
        _ => None,
    }
}

#[test]
fn c3_packed_slice_table() {
    // Emitter slice table equals the hand layout, and
    // composite property leaves bind to their slices.
    for (name, prefix, is_arg) in [
        ("CounterCL", "step", true),
        ("ChiselArbiterCL", "send", true),
        ("ChiselArbiterCL", "out_data", false),
        ("PacketArbiterCL", "enq_0", true),
        ("PacketArbiterCL", "deq", false),
        ("FetchCL", "send", true),
        ("DecodeCL", "deq_in", false),
        ("DecodeCL", "send", true),
    ] {
        let dut = emit_dut(name);
        let g = dut
            .ports
            .iter()
            .find(|g| g.prefix == prefix)
            .unwrap_or_else(|| panic!("{name} port {prefix}"));
        let slices = if is_arg { &g.arg_slices } else { &g.ret_slices };
        let got: Vec<(&str, u32, u32)> = slices
            .iter()
            .map(|s| (s.suffix.as_str(), s.hi, s.lo))
            .collect();
        assert_eq!(
            got,
            hand_slices(name, prefix, is_arg).unwrap(),
            "{name} {prefix} slice table"
        );
    }
    // Enum tag slice carries the variant count.
    let dut = emit_dut("FetchCL");
    let send = dut.ports.iter().find(|g| g.prefix == "send").unwrap();
    let tag = send
        .arg_slices
        .iter()
        .find(|s| s.suffix == ".instr.op.tag")
        .unwrap();
    assert_eq!(tag.enum_variants, 7);
    // Composite property-leaf binding spot checks.
    let (enc, _) = corpus_enc("CounterCL");
    let dut = emit_dut("CounterCL");
    assert_eq!(
        bind_leaf(&enc, &dut.signals, &dut.ports, "step_arg0.en")
            .unwrap()
            .expr,
        "step_arg[10]"
    );
    let (enc, _) = corpus_enc("PacketArbiterCL");
    let dut = emit_dut("PacketArbiterCL");
    assert_eq!(
        bind_leaf(&enc, &dut.signals, &dut.ports, "deq_ret.payload")
            .unwrap()
            .expr,
        "deq_ret[127:64]"
    );
    let (enc, _) = corpus_enc("DecodeCL");
    let dut = emit_dut("DecodeCL");
    let tag_leaf =
        bind_leaf(&enc, &dut.signals, &dut.ports, "deq_in_site0_ret.instr.op.tag")
            .unwrap();
    assert!(
        tag_leaf.expr.contains("deq_in_ret[123:121]"),
        "{}",
        tag_leaf.expr
    );
    assert_eq!(tag_leaf.width, 8);
    // Without expose_versions there is no slice table and
    // composite binding refuses by name.
    let (_, entry) = corpus_enc("CounterCL");
    let plain = emit(
        &source_files(entry.file),
        &emit_config_for(&corpus_config("CounterCL")),
    )
    .unwrap();
    assert!(plain.ports.iter().all(|g| g.arg_slices.is_empty()));
    let (enc, _) = corpus_enc("CounterCL");
    let e = bind_leaf(&enc, &plain.signals, &plain.ports, "step_arg0.en").unwrap_err();
    assert!(e.contains("no slice table"), "{e}");
    // Every census leaf of the 16 formerly refused
    // components now binds.
    for name in [
        "DeltaCounterCL",
        "CounterCL",
        "WrapCounterCL",
        "CrcProcessorCL",
        "ChiselArbiterCL",
        "ChiselRrArbiterCL",
        "ChiselLockingArbiterCL",
        "ChiselLockingRrArbiterCL",
        "ChiselLockUntilReleaseRrArbiterCL",
        "CcStreamArbiterCL",
        "PrimArbiterFixedCL",
        "PacketArbiterCL",
        "FetchCL",
        "DecodeCL",
        "ExecuteCL",
        "ReorderQueueCamCL",
    ] {
        let (enc, _) = corpus_enc(name);
        let dut = emit_dut(name);
        for leaf in enc.ts.leaves.keys() {
            bind_leaf(&enc, &dut.signals, &dut.ports, leaf)
                .unwrap_or_else(|e| panic!("{name} leaf {leaf}: {e}"));
        }
    }
    println!("packed slice tables match hand layouts; 16/16 bind censuses full");
}

/// One packed differential run: DUT under Icarus, driven
/// and sampled through the hand layouts, compared against
/// transition-system leaf values per cycle. Returns the
/// mismatch count (0 expected; the planted run swaps two
/// CounterCL arg fields in the drive and must mismatch).
fn packed_differential(name: &str, cycles: usize, seed: u64, plant_swap: bool) -> usize {
    let (enc, _) = corpus_enc(name);
    let dut = emit_dut(name);
    let ts = &enc.ts;
    // Stimulus: masked random leaf inputs, distinct
    // directed values on the first cycles so field swaps
    // are observable; enum tag inputs stay representable.
    let mut rng = Lcg(seed | 1);
    let mut state = ts.initial_state();
    let mut stim: Vec<BTreeMap<String, u128>> = Vec::new();
    let mut expected: Vec<BTreeMap<String, u128>> = Vec::new();
    for cyc in 0..cycles {
        let mut inputs: BTreeMap<String, u128> = BTreeMap::new();
        for (i, v) in ts.inputs.iter().enumerate() {
            let w = match v.sort {
                                ratchet_formal::Sort::Bool => 1,
                ratchet_formal::Sort::Bv(w) => w,
                ratchet_formal::Sort::Int => 8,
                ratchet_formal::Sort::Data(name) => {
                    panic!("datatype input leaf {name} in C3 stimulus (named refusal)")
                }
            };
            let mask = if w >= 128 {
                u128::MAX } else { (1u128 << w) - 1 };
            let mut val = if v.name.ends_with("_called") || v.name.ends_with("_ok") {
                rng.below(2) as u128
            } else if cyc < 4 {
                ((i as u128 + 1) * 37 + cyc as u128 * 11) & mask
            } else {
                (rng.next() as u128) & mask
            };
            if v.name.ends_with(".op.tag") {
                val %= 7;
            }
            inputs.insert(v.name.clone(), val);
        }
        let (_, _, _, legal, _) = ts.eval_tick(&state, &inputs);
        if !legal {
            for (k, v) in inputs.iter_mut() {
                if k.ends_with("_called") {
                    *v = 0;
                }
            }
            let (_, _, _, legal, _) = ts.eval_tick(&state, &inputs);
            assert!(legal, "{name}: stimulus cycle {cyc} illegal after clearing called");
        }
        let (env, next, outputs, legal, _) = ts.eval_tick(&state, &inputs);
        assert!(legal);
        // Expected sampled values, keyed like the TB display.
        let mut exp: BTreeMap<String, u128> = BTreeMap::new();
        for g in &dut.ports {
            match g.kind {
                PortKind::Callee => {
                    let m = enc
                        .methods
                        .iter()
                        .find(|m| m.called_input == format!("{}_called", g.prefix));
                    if let Some(m) = m {
                        exp.insert(
                            format!("{}_ready", g.prefix),
                            m.rdy.eval(&env) & 1,
                        );
                    }
                    if g.ret_width > 0 {
                        let slices = hand_slices(name, &g.prefix, false)
                            .map(|h| h.to_vec())
                            .unwrap_or_else(|| vec![("", g.ret_width - 1, 0)]);
                        for (suffix, hi, lo) in slices {
                            let out_name = format!("{}_ret{suffix}", g.prefix);
                            if let Some(v) = outputs.get(&out_name) {
                                let w = hi - lo + 1;
                                exp.insert(
                                    format!("{}_ret{}", g.prefix, sanitize(suffix)),
                                    v & ((1u128 << w) - 1),
                                );
                            }
                        }
                    }
                }
                PortKind::Caller => {
                    let site = enc.caller_sites.iter().find(|s| {
                        s.field == g.name
                            && s.elem == g.caller_index
                            && (g.site_index == Some(s.site)
                                || (g.site_index.is_none() && s.site == 0))
                    });
                    if let Some(site) = site {
                        if site.op != "rdy" {
                            let attempt = site.attempt.eval(&env) & 1;
                            exp.insert(format!("{}_valid", g.prefix), attempt);
                            if g.arg_width > 0 && attempt == 1 {
                                for (suffix, e) in &site.arg_leaves {
                                    let slices = hand_slices(name, &g.prefix, true)
                                        .map(|h| h.to_vec())
                                        .unwrap_or_else(|| vec![("", g.arg_width - 1, 0)]);
                                    if let Some((_, hi, lo)) =
                                        slices.iter().find(|(s, _, _)| s == suffix)
                                    {
                                        let w = hi - lo + 1;
                                        exp.insert(
                                            format!(
                                                "{}_arg{}",
                                                g.prefix,
                                                sanitize(suffix)
                                            ),
                                            e.eval(&env) & ((1u128 << w) - 1),
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        expected.push(exp);
        stim.push(inputs);
        state = next;
    }
    // Testbench.
    let mut tb = String::new();
    tb.push_str("`timescale 1ns/1ps\nmodule tb;\n    logic clk = 0;\n    logic rst = 1;\n");
    for g in &dut.ports {
        match g.kind {
            PortKind::Callee => {
                tb.push_str(&format!("    logic {}_valid = 0;\n", g.prefix));
                tb.push_str(&format!("    logic {}_ready;\n", g.prefix));
                if g.arg_width > 0 {
                    tb.push_str(&format!(
                        "    logic [{}:0] {}_arg = 0;\n",
                        g.arg_width - 1,
                        g.prefix
                    ));
                }
                if g.ret_width > 0 {
                    tb.push_str(&format!(
                        "    logic [{}:0] {}_ret;\n",
                        g.ret_width - 1,
                        g.prefix
                    ));
                }
            }
            PortKind::Caller => {
                if !g.rdy_only {
                    tb.push_str(&format!("    logic {}_valid;\n", g.prefix));
                    if g.arg_width > 0 {
                        tb.push_str(&format!(
                            "    logic [{}:0] {}_arg;\n",
                            g.arg_width - 1,
                            g.prefix
                        ));
                    }
                }
                tb.push_str(&format!("    logic {}_ready = 0;\n", g.prefix));
                if g.ret_width > 0 && !g.rdy_only {
                    tb.push_str(&format!(
                        "    logic [{}:0] {}_ret = 0;\n",
                        g.ret_width - 1,
                        g.prefix
                    ));
                }
            }
        }
    }
    for sig in &dut.signals {
        for slot in [&sig.q, &sig.v, &sig.c, &sig.d] {
            if let Some(ps) = slot {
                if let Some(obs) = &ps.obs {
                    if ps.width <= 1 {
                        tb.push_str(&format!("    logic {obs};\n"));
                    } else {
                        tb.push_str(&format!("    logic [{}:0] {obs};\n", ps.width - 1));
                    }
                }
            }
        }
    }
    tb.push_str(&format!("    {} dut (.clk(clk), .rst(rst)", dut.module));
    for g in &dut.ports {
        tb.push_str(&format!(", .{}_valid({}_valid)", g.prefix, g.prefix));
        tb.push_str(&format!(", .{}_ready({}_ready)", g.prefix, g.prefix));
        if g.arg_width > 0 {
            tb.push_str(&format!(", .{}_arg({}_arg)", g.prefix, g.prefix));
        }
        if g.ret_width > 0 && !g.rdy_only {
            tb.push_str(&format!(", .{}_ret({}_ret)", g.prefix, g.prefix));
        }
    }
    for sig in &dut.signals {
        for slot in [&sig.q, &sig.v, &sig.c, &sig.d] {
            if let Some(ps) = slot {
                if let Some(obs) = &ps.obs {
                    tb.push_str(&format!(", .{obs}({obs})"));
                }
            }
        }
    }
    tb.push_str(");\n    initial begin\n        #2 clk = 1; #5 clk = 0; rst = 0;\n");
    // Hand-pack assignment for one port from leaf values.
    let pack_assign = |port: &str,
                       slices: &[(String, u32, u32)],
                       values: &BTreeMap<String, u128>|
     -> String {
        let mut sorted: Vec<_> = slices.to_vec();
        sorted.sort_by_key(|(_, hi, _)| std::cmp::Reverse(*hi));
        let parts: Vec<String> = sorted
            .iter()
            .map(|(suffix, hi, lo)| {
                let w = hi - lo + 1;
                let v = values.get(suffix).copied().unwrap_or(0) & ((1u128 << w) - 1);
                format!("{w}'d{v}")
            })
            .collect();
        if parts.len() == 1 {
            format!("        {port} = {};\n", parts[0])
        } else {
            format!("        {port} = {{{}}};\n", parts.join(", "))
        }
    };
    for inputs in &stim {
        for g in &dut.ports {
            match g.kind {
                PortKind::Callee => {
                    let called = inputs
                        .get(&format!("{}_called", g.prefix))
                        .copied()
                        .unwrap_or(0);
                    tb.push_str(&format!("        {}_valid = {called};\n", g.prefix));
                    if g.arg_width > 0 {
                        let mut values: BTreeMap<String, u128> = BTreeMap::new();
                        if let Some(m) = enc
                            .methods
                            .iter()
                            .find(|m| m.called_input == format!("{}_called", g.prefix))
                        {
                            for (_, leaves) in &m.arg_inputs {
                                for (suffix, input) in leaves {
                                    values.insert(
                                        suffix.clone(),
                                        inputs.get(input).copied().unwrap_or(0),
                                    );
                                }
                            }
                        }
                        if plant_swap && name == "CounterCL" && g.prefix == "step" {
                            let en = values.get(".en").copied().unwrap_or(0);
                            let load = values.get(".load").copied().unwrap_or(0);
                            values.insert(".en".into(), load);
                            values.insert(".load".into(), en);
                        }
                        let slices: Vec<(String, u32, u32)> =
                            hand_slices(name, &g.prefix, true)
                                .map(|h| {
                                    h.iter()
                                        .map(|(s, hi, lo)| (s.to_string(), *hi, *lo))
                                        .collect()
                                })
                                .unwrap_or_else(|| vec![("".into(), g.arg_width - 1, 0)]);
                        tb.push_str(&pack_assign(
                            &format!("{}_arg", g.prefix),
                            &slices,
                            &values,
                        ));
                    }
                }
                PortKind::Caller => {
                    let site = enc.caller_sites.iter().find(|s| {
                        s.field == g.name
                            && s.elem == g.caller_index
                            && (g.site_index == Some(s.site)
                                || (g.site_index.is_none() && s.site == 0))
                    });
                    let ready = site
                        .and_then(|s| inputs.get(&s.ok_input).copied())
                        .unwrap_or(0);
                    tb.push_str(&format!("        {}_ready = {ready};\n", g.prefix));
                    if g.ret_width > 0 && !g.rdy_only {
                        let mut values: BTreeMap<String, u128> = BTreeMap::new();
                        if let Some(site) = site {
                            for (suffix, input, _) in &site.ret_inputs {
                                values.insert(
                                    suffix.clone(),
                                    inputs.get(input).copied().unwrap_or(0),
                                );
                            }
                        }
                        let slices: Vec<(String, u32, u32)> =
                            hand_slices(name, &g.prefix, false)
                                .map(|h| {
                                    h.iter()
                                        .map(|(s, hi, lo)| (s.to_string(), *hi, *lo))
                                        .collect()
                                })
                                .unwrap_or_else(|| vec![("".into(), g.ret_width - 1, 0)]);
                        tb.push_str(&pack_assign(
                            &format!("{}_ret", g.prefix),
                            &slices,
                            &values,
                        ));
                    }
                }
            }
        }
        // Sample ready/valid and every hand slice.
        let mut disp = String::from("        #4 $display(\"CYC");
        let mut args: Vec<String> = Vec::new();
        for g in &dut.ports {
            match g.kind {
                PortKind::Callee => {
                    disp.push_str(&format!(" {}_ready=%0d", g.prefix));
                    args.push(format!("{}_ready", g.prefix));
                    if g.ret_width > 0 {
                        let slices = hand_slices(name, &g.prefix, false)
                            .map(|h| h.to_vec())
                            .unwrap_or_else(|| vec![("", g.ret_width - 1, 0)]);
                        for (suffix, hi, lo) in slices {
                            disp.push_str(&format!(
                                " {}_ret{}=%0d",
                                g.prefix,
                                sanitize(suffix)
                            ));
                            args.push(if hi == lo {
                                format!("{}_ret[{hi}]", g.prefix)
                            } else {
                                format!("{}_ret[{hi}:{lo}]", g.prefix)
                            });
                        }
                    }
                }
                PortKind::Caller => {
                    if !g.rdy_only {
                        disp.push_str(&format!(" {}_valid=%0d", g.prefix));
                        args.push(format!("{}_valid", g.prefix));
                        if g.arg_width > 0 {
                            let slices = hand_slices(name, &g.prefix, true)
                                .map(|h| h.to_vec())
                                .unwrap_or_else(|| vec![("", g.arg_width - 1, 0)]);
                            for (suffix, hi, lo) in slices {
                                disp.push_str(&format!(
                                    " {}_arg{}=%0d",
                                    g.prefix,
                                    sanitize(suffix)
                                ));
                                args.push(if hi == lo {
                                    format!("{}_arg[{hi}]", g.prefix)
                                } else {
                                    format!("{}_arg[{hi}:{lo}]", g.prefix)
                                });
                            }
                        }
                    }
                }
            }
        }
        tb.push_str(&format!("{disp}\", {});\n", args.join(", ")));
        tb.push_str("        #1 clk = 1; #5 clk = 0;\n");
    }
    tb.push_str("        $finish;\n    end\nendmodule\n");
    let dir = temp_dir(&format!("packed-{name}-{}", plant_swap as u8));
    std::fs::write(dir.join("dut.sv"), &dut.sv).unwrap();
    std::fs::write(dir.join("tb.sv"), &tb).unwrap();
    let Some(iverilog) = tool_gate(
        "c3_packed_slice_differential",
        "RATCHET_FORMAL_IVERILOG",
        "iverilog",
    ) else {
        return 0;
    };
    let run = run_tool(
        &iverilog,
        &["-g2012", "-o", "sim", "dut.sv", "tb.sv"],
        &dir,
        Duration::from_secs(60),
    );
    assert!(
        run.success,
        "{name} iverilog compile failed:\n{}\n{}",
        run.stdout, run.stderr
    );
    let Some(vvp) = tool_gate("c3_packed_slice_differential", "RATCHET_FORMAL_VVP", "vvp")
    else {
        return 0;
    };
    let run = run_tool(&vvp, &["sim"], &dir, Duration::from_secs(60));
    assert!(run.success, "{name} sim failed: {}", run.stderr);
    let mut rows: Vec<BTreeMap<String, u128>> = Vec::new();
    for line in run.stdout.lines() {
        if let Some(rest) = line.strip_prefix("CYC ") {
            let mut row = BTreeMap::new();
            for part in rest.split_whitespace() {
                if let Some((k, v)) = part.split_once('=') {
                    row.insert(k.to_string(), v.parse::<u128>().unwrap_or(u128::MAX));
                }
            }
            rows.push(row);
        }
    }
    assert_eq!(rows.len(), cycles, "{name}: sim cycle count");
    let mut mismatches = 0usize;
    let mut compared = 0usize;
    for (cyc, (row, exp)) in rows.iter().zip(expected.iter()).enumerate() {
        for (k, want) in exp {
            compared += 1;
            let got = row.get(k).copied().unwrap_or(u128::MAX);
            if got != *want {
                mismatches += 1;
                if mismatches <= 5 {
                    println!("{name} cycle {cyc} {k}: DUT {got} != TS {want}");
                }
            }
        }
    }
    println!(
        "{name}: packed differential {compared} slice values compared, {mismatches} mismatches{}",
        if plant_swap { " (planted en/load swap)" } else { "" }
    );
    mismatches
}

#[test]
fn c3_packed_slice_differential() {
    if !tools_present(
        "c3_packed_slice_differential",
        &[
            ("RATCHET_FORMAL_IVERILOG", "iverilog"),
            ("RATCHET_FORMAL_VVP", "vvp"),
        ],
    ) {
        return;
    }
    for (name, seed) in [
        ("CounterCL", 0xc001u64),
        ("ChiselArbiterCL", 0xa2b1),
        ("PacketArbiterCL", 0x9a01),
        ("FetchCL", 0xfe7c),
        ("DecodeCL", 0xdec0),
    ] {
        let mismatches = packed_differential(name, 48, seed, false);
        assert_eq!(mismatches, 0, "{name} packed differential");
    }
    // Planted divergence: swapping the en/load field bits
    // in the drive (a layout error) must be caught.
    let planted = packed_differential("CounterCL", 48, 0xc001, true);
    assert!(planted > 0, "planted en/load swap must be caught");
    // Simulator field values: CounterCL driven in the CL
    // simulator with struct field tuples; the same tuples
    // hand-packed into the DUT must give the simulator's q.
    counter_simulator_differential();
}

fn counter_simulator_differential() {
    use ratchet::{bind, Bits, Caller, Sim};
    use ratchet_stdlib::counters::{CounterCL, CounterInputs};
    let dut = emit_dut("CounterCL");
    let mut rng = Lcg(0x51a7);
    let mut sim = Sim::new();
    let c = sim.add(CounterCL::<8, false>::construct());
    let mut step = Caller::unbound();
    let mut q = Caller::unbound();
    bind(&mut step, &c, CounterCL::step_ref());
    bind(&mut q, &c, CounterCL::q_ref());
    let step_id = sim.declare_external(&step);
    let q_id = sim.declare_external(&q);
    sim.elaborate().expect("elaborate");
    let cycles = 40usize;
    let mut drives: Vec<u128> = Vec::new();
    let mut want_q: Vec<u128> = Vec::new();
    for _ in 0..cycles {
        let inp = CounterInputs::<8> {
            clr: rng.below(8) == 0,
            en: rng.below(2) == 0,
            load: rng.below(4) == 0,
            down: rng.below(2) == 0,
            d: Bits::<8>::from_u64(rng.below(256)),
        };
        let mut got_q = None;
        {
            let mut step_part = || {
                let _ = step.try_call(inp);
            };
            let mut q_part = || {
                got_q = q.try_call(());
            };
            sim.tick_parts(&mut [(step_id, &mut step_part), (q_id, &mut q_part)]);
        }
        want_q.push(got_q.map(|v| v.to_u64() as u128).unwrap_or(u128::MAX));
        drives.push(
            (inp.clr as u128) << 11
                | (inp.en as u128) << 10
                | (inp.load as u128) << 9
                | (inp.down as u128) << 8
                | inp.d.to_u64() as u128,
        );
    }
    let mut tb = String::new();
    tb.push_str("`timescale 1ns/1ps\nmodule tb;\n    logic clk = 0;\n    logic rst = 1;\n");
    tb.push_str("    logic step_valid = 1; logic step_ready; logic [11:0] step_arg = 0;\n");
    tb.push_str("    logic q_valid = 1; logic q_ready; logic [7:0] q_ret;\n");
    tb.push_str("    logic overflow_valid = 0; logic overflow_ready; logic overflow_ret;\n");
    for sig in &dut.signals {
        for slot in [&sig.q, &sig.v, &sig.c, &sig.d] {
            if let Some(ps) = slot {
                if let Some(obs) = &ps.obs {
                    if ps.width <= 1 {
                        tb.push_str(&format!("    logic {obs};\n"));
                    } else {
                        tb.push_str(&format!("    logic [{}:0] {obs};\n", ps.width - 1));
                    }
                }
            }
        }
    }
    tb.push_str(&format!(
        "    {} dut (.clk(clk), .rst(rst), .step_valid(step_valid), .step_ready(step_ready), \
         .step_arg(step_arg), .q_valid(q_valid), .q_ready(q_ready), .q_ret(q_ret), \
         .overflow_valid(overflow_valid), .overflow_ready(overflow_ready), \
         .overflow_ret(overflow_ret)",
        dut.module
    ));
    for sig in &dut.signals {
        for slot in [&sig.q, &sig.v, &sig.c, &sig.d] {
            if let Some(ps) = slot {
                if let Some(obs) = &ps.obs {
                    tb.push_str(&format!(", .{obs}({obs})"));
                }
            }
        }
    }
    tb.push_str(");\n    initial begin\n        #2 clk = 1; #5 clk = 0; rst = 0;\n");
    for drive in &drives {
        tb.push_str(&format!(
            "        step_arg = 12'd{drive};\n        #4 $display(\"CYC q=%0d\", q_ret);\n        #1 clk = 1; #5 clk = 0;\n"
        ));
    }
    tb.push_str("        $finish;\n    end\nendmodule\n");
    let dir = temp_dir("packed-counter-sim");
    std::fs::write(dir.join("dut.sv"), &dut.sv).unwrap();
    std::fs::write(dir.join("tb.sv"), &tb).unwrap();
    let Some(iverilog) = tool_gate(
        "c3_packed_slice_differential",
        "RATCHET_FORMAL_IVERILOG",
        "iverilog",
    ) else {
        return;
    };
    let run = run_tool(
        &iverilog,
        &["-g2012", "-o", "sim", "dut.sv", "tb.sv"],
        &dir,
        Duration::from_secs(60),
    );
    assert!(run.success, "counter sim iverilog:\n{}\n{}", run.stdout, run.stderr);
    let Some(vvp) = tool_gate("c3_packed_slice_differential", "RATCHET_FORMAL_VVP", "vvp")
    else {
        return;
    };
    let run = run_tool(&vvp, &["sim"], &dir, Duration::from_secs(60));
    assert!(run.success, "counter sim run: {}", run.stderr);
    let got: Vec<u128> = run
        .stdout
        .lines()
        .filter_map(|l| l.strip_prefix("CYC q="))
        .map(|v| v.parse().unwrap())
        .collect();
    assert_eq!(got.len(), cycles);
    assert_eq!(got, want_q, "DUT q vs simulator q under hand-packed fields");
    println!("CounterCL: DUT q matches simulator q for {cycles} cycles (hand-packed struct fields)");
}

// ---------- G2: CL<->SV inductive refinement ----------

fn invariant_for(name: &str) -> Option<ratchet_formal::Expr> {
    match name {
        "BypassQueueCL" | "PipeQueueCL" => Some(bypass_queue_invariant(4)),
        "NormalQueueCL" => {
            // Depth-4 queue; a pending push may ride a full
            // queue when a pop is also pending (unlike the
            // bypass queue invariant).
            use ratchet_formal::Expr;
            let count = Expr::bv_var("count", 32);
            let head = Expr::bv_var("head", 32);
            let tail = Expr::bv_var("tail", 32);
            Some(Expr::and(vec![
                Expr::ule(count.clone(), Expr::bv(4, 32)),
                Expr::ult(head.clone(), Expr::bv(4, 32)),
                Expr::ult(tail.clone(), Expr::bv(4, 32)),
                Expr::eq(
                    tail,
                    Expr::urem(Expr::add(head, count.clone()), Expr::bv(4, 32)),
                ),
                Expr::implies(
                    Expr::bool_var("push_req.valid"),
                    Expr::or(vec![
                        Expr::ult(count.clone(), Expr::bv(4, 32)),
                        Expr::bool_var("pop_req.valid"),
                    ]),
                ),
                Expr::implies(
                    Expr::bool_var("pop_req.valid"),
                    Expr::ugt(count, Expr::bv(0, 32)),
                ),
            ]))
        }
        "CcFifoCL" | "CcFifoFallThroughCL" | "CcStreamFifoCL" | "CcStreamFifoFallThroughCL" => {
            use ratchet_formal::Expr;
            let count = Expr::bv_var("count", 32);
            let head = Expr::bv_var("head", 32);
            let tail = Expr::bv_var("tail", 32);
            Some(Expr::and(vec![
                Expr::ule(count.clone(), Expr::bv(4, 32)),
                Expr::ult(head.clone(), Expr::bv(4, 32)),
                Expr::ult(tail.clone(), Expr::bv(4, 32)),
                Expr::eq(
                    tail,
                    Expr::urem(Expr::add(head, count), Expr::bv(4, 32)),
                ),
                Expr::ule(
                    Expr::int_var("push_batch.len"),
                    Expr::int(1),
                ),
            ]))
        }
        "TopCL" => {
            // Queue child invariant, instance-prefixed leaves.
            use ratchet_formal::Expr;
            let count = Expr::bv_var("queue.count", 32);
            let head = Expr::bv_var("queue.head", 32);
            let tail = Expr::bv_var("queue.tail", 32);
            Some(Expr::and(vec![
                Expr::ule(count.clone(), Expr::bv(4, 32)),
                Expr::ult(head.clone(), Expr::bv(4, 32)),
                Expr::ult(tail.clone(), Expr::bv(4, 32)),
                Expr::eq(
                    tail,
                    Expr::urem(Expr::add(head, count.clone()), Expr::bv(4, 32)),
                ),
                Expr::implies(
                    Expr::bool_var("queue.push_req.valid"),
                    Expr::ult(count.clone(), Expr::bv(4, 32)),
                ),
                Expr::implies(
                    Expr::bool_var("queue.pop_req.valid"),
                    Expr::ugt(count.clone(), Expr::bv(0, 32)),
                ),
                Expr::implies(
                    Expr::bool_var("queue.bypassed.valid"),
                    Expr::and(vec![
                        Expr::eq(count, Expr::bv(0, 32)),
                        Expr::bool_var("queue.push_req.valid"),
                    ]),
                ),
            ]))
        }
        "DownConverterCL" | "UnpackCL" => {
            // Slice index bound (RATIO-1 = 1 / N-1 = 3) plus
            // taken-slot coherence: a claimed slice rides an
            // occupied holding slot.
            use ratchet_formal::Expr;
            let bound = if name == "DownConverterCL" { 1 } else { 3 };
            Some(Expr::and(vec![
                Expr::ule(Expr::bv_var("mux", 32), Expr::bv(bound, 32)),
                Expr::implies(
                    Expr::bool_var("taken.valid"),
                    Expr::bool_var("in_req.valid"),
                ),
            ]))
        }
        "SeqPlruCL" => {
            // PLRU packed state is WAYS-1 = 3 bits, masked on
            // every write (state array + registered read).
            use ratchet_formal::Expr;
            let mut parts: Vec<Expr> = (0..4)
                .map(|i| {
                    Expr::ult(
                        Expr::bv_var(format!("state[{i}]"), 32),
                        Expr::bv(8, 32),
                    )
                })
                .collect();
            parts.push(Expr::ult(
                Expr::bv_var("cur_state", 32),
                Expr::bv(8, 32),
            ));
            Some(Expr::and(parts))
        }
        "SetAssocLruCL" => {
            // TrueLRU packed state is WAYS*(WAYS-1)/2 = 6
            // bits, masked on every write.
            use ratchet_formal::Expr;
            Some(Expr::and(
                (0..2)
                    .map(|i| {
                        Expr::ult(
                            Expr::bv_var(format!("state[{i}]"), 32),
                            Expr::bv(64, 32),
                        )
                    })
                    .collect(),
            ))
        }
        "SyncFifoCL" => {
            use ratchet_formal::Expr;
            Some(Expr::and(vec![
                Expr::ult(Expr::bv_var("head", 32), Expr::bv(4, 32)),
                Expr::ult(Expr::bv_var("tail", 32), Expr::bv(4, 32)),
            ]))
        }
        "SyncFifoBufferedCL" => {
            // Corpus point DEPTH=4, T=u64: inner FIFO
            // depth 3 head/tail/inner_level relation,
            // occupied inner entries Poison-initialized,
            // unused fourth slot never initialized,
            // output register initialized when valid,
            // pending claims riding their guards.
            // Mirrors `sync_fifo_buffered_invariant` in
            // tests/unknowns_sliced.rs (preservation
            // pair-required there); without it state
            // correspondence is not inductive.
            use ratchet_formal::Expr;
            let bv = |n: &str| Expr::bv_var(n, 32);
            let lit = |v: u128| Expr::bv(v, 32);
            let mut parts = vec![
                Expr::ult(bv("head"), lit(3)),
                Expr::ult(bv("tail"), lit(3)),
                Expr::ule(bv("inner_level"), lit(3)),
                Expr::eq(
                    bv("tail"),
                    Expr::urem(Expr::add(bv("head"), bv("inner_level")), lit(3)),
                ),
                Expr::bool_var("data.init[3]").not(),
                Expr::implies(Expr::bool_var("out_valid"), Expr::bool_var("out_data.init")),
                Expr::implies(
                    Expr::bool_var("push_req.valid"),
                    Expr::ult(bv("inner_level"), lit(3)),
                ),
                Expr::implies(Expr::bool_var("pop_req.valid"), Expr::bool_var("out_valid")),
                Expr::bool_var("push_req.consumed").not(),
                Expr::bool_var("pop_req.consumed").not(),
            ];
            for i in 0..3u128 {
                let off = Expr::urem(Expr::sub(Expr::add(lit(i), lit(3)), bv("head")), lit(3));
                parts.push(Expr::implies(
                    Expr::ult(off, bv("inner_level")),
                    Expr::bool_var(format!("data.init[{i}]")),
                ));
            }
            Some(Expr::and(parts))
        }
        "FpDivSqrtCL" => {
            // Strengthened boundary invariant, proved
            // base+step pair-required in unknowns_sliced
            // `unknowns_fpdivsqrt_strengthened_invariant`.
            // C3 legs stay Unknown at cap with it
            // (FORMAL_C3 addendum); no verdict claim.
            use ratchet_formal::Expr;
            let phase = Expr::bv_var("eng.phase", 32);
            let resp = Expr::bool_var("resp_slot.valid");
            Some(Expr::and(vec![
                Expr::ule(phase.clone(), Expr::bv(2, 32)),
                Expr::implies(
                    resp.clone(),
                    Expr::or(vec![
                        Expr::and(vec![
                            Expr::eq(phase.clone(), Expr::bv(0, 32)),
                            Expr::bool_var("eng_next.valid").not(),
                        ]),
                        Expr::and(vec![
                            Expr::bool_var("eng_next.valid"),
                            Expr::eq(
                                Expr::bv_var("eng_next.value.phase", 32),
                                Expr::bv(0, 32),
                            ),
                        ]),
                    ]),
                ),
                Expr::implies(Expr::bool_var("taken.valid"), resp),
                Expr::implies(
                    Expr::bool_var("req_slot.valid"),
                    Expr::bool_var("req_slot.consumed"),
                ),
                Expr::bool_var("resp_slot.consumed").not(),
                Expr::bool_var("taken.consumed").not(),
                Expr::implies(
                    Expr::bool_var("eng_next.valid"),
                    Expr::ule(
                        Expr::bv_var("eng_next.value.phase", 32),
                        Expr::bv(2, 32),
                    ),
                ),
            ]))
        }
        "UpConverterCL" => {
            use ratchet_formal::Expr;
            Some(Expr::and(vec![
                Expr::ule(Expr::bv_var("demux", 32), Expr::bv(1, 32)),
                Expr::implies(
                    Expr::bool_var("taken.valid"),
                    Expr::bool_var("strobe"),
                ),
            ]))
        }
        "PacketFifoCL" => {
            // Corpus point PAYLOAD_DEPTH=4, PARAM_DEPTH=2,
            // BUFFERED=false: both FIFOs' head/tail/level
            // relations, occupied-entry Poison init, and the
            // unbuffered output registers never loading.
            // Without it state correspondence is not
            // inductive (prove FAIL both engines, basecase
            // PASS; 2026-12-25 refused-class attack).
            use ratchet_formal::Expr;
            let bv = |n: &str| Expr::bv_var(n, 32);
            let lit = |v: u128| Expr::bv(v, 32);
            let mut parts = vec![
                Expr::ult(bv("pay_head"), lit(4)),
                Expr::ult(bv("pay_tail"), lit(4)),
                Expr::ule(bv("pay_level"), lit(4)),
                Expr::eq(
                    bv("pay_tail"),
                    Expr::urem(Expr::add(bv("pay_head"), bv("pay_level")), lit(4)),
                ),
                Expr::ult(bv("param_head"), lit(3)),
                Expr::ult(bv("param_tail"), lit(3)),
                Expr::ule(bv("param_level"), lit(3)),
                Expr::eq(
                    bv("param_tail"),
                    Expr::urem(
                        Expr::add(bv("param_head"), bv("param_level")),
                        lit(3),
                    ),
                ),
                Expr::bool_var("pay_out_valid").not(),
                Expr::bool_var("param_out_valid").not(),
                Expr::bool_var("pay_out_data.init").not(),
                Expr::bool_var("param_out_data.init").not(),
                Expr::implies(
                    Expr::bool_var("taken.valid"),
                    Expr::ugt(bv("pay_level"), lit(0)),
                ),
                Expr::implies(
                    Expr::bool_var("taken_last.valid"),
                    Expr::bool_var("taken.valid"),
                ),
                // A pending accepted beat rides a non-full
                // FIFO (enq ready was checked post-COMMIT).
                Expr::implies(
                    Expr::bool_var("in_req.valid"),
                    Expr::ult(bv("pay_level"), lit(4)),
                ),
                Expr::implies(
                    Expr::and(vec![
                        Expr::bool_var("in_req.valid"),
                        Expr::bool_var("in_req.payload.last"),
                    ]),
                    Expr::ult(bv("param_level"), lit(3)),
                ),
                Expr::implies(
                    Expr::bool_var("taken_last.valid"),
                    Expr::ugt(bv("param_level"), lit(0)),
                ),
            ];
            for i in 0..4u128 {
                // Offset as (i + depth - head) % depth: the
                // BV subtraction (i - head) wraps at 2^32,
                // whose residue mod 3 is not 0, so the
                // depth-3 param offsets would be wrong.
                let off = Expr::urem(
                    Expr::sub(Expr::add(lit(i), lit(4)), bv("pay_head")),
                    lit(4),
                );
                parts.push(Expr::implies(
                    Expr::ult(off, bv("pay_level")),
                    Expr::bool_var(format!("pay_data.init[{i}]")),
                ));
            }
            for i in 0..3u128 {
                let off = Expr::urem(
                    Expr::sub(Expr::add(lit(i), lit(3)), bv("param_head")),
                    lit(3),
                );
                let init = if i < 2 {
                    format!("param_data.init[{i}]")
                } else {
                    "param_extra.init".to_string()
                };
                parts.push(Expr::implies(
                    Expr::ult(off, bv("param_level")),
                    Expr::bool_var(init),
                ));
            }
            Some(Expr::and(parts))
        }
        "SinkCL" | "RetireSinkCL" => {
            // Capture-log capacity: count never exceeds the
            // 64-entry log, a pending beat rides a non-full
            // log (readiness enforces count < 64 at accept;
            // commit consumes and increments), and log
            // entries at/after count are still reset-zero
            // (writes are sequential from 0).
            use ratchet_formal::Expr;
            let count = Expr::bv_var("count", 64);
            let mut parts = vec![
                Expr::ule(count.clone(), Expr::bv(64, 64)),
                Expr::implies(
                    Expr::and(vec![
                        Expr::bool_var("req.valid"),
                        Expr::bool_var("req.consumed").not(),
                    ]),
                    Expr::ult(count.clone(), Expr::bv(64, 64)),
                ),
            ];
            let logs: &[(&str, u32)] = if name == "SinkCL" {
                &[("log", 64)]
            } else {
                &[("log_pc", 32), ("log_result", 64)]
            };
            for (field, w) in logs {
                for i in 0..64u128 {
                    parts.push(Expr::implies(
                        Expr::ule(count.clone(), Expr::bv(i, 64)),
                        Expr::eq(
                            Expr::bv_var(format!("{field}[{i}]"), *w),
                            Expr::bv(0, *w),
                        ),
                    ));
                }
            }
            Some(Expr::and(parts))
        }
        "TopPipelineCL" => {
            // Sink child capacity invariant, instance-prefixed.
            use ratchet_formal::Expr;
            let count = Expr::bv_var("sink.count", 64);
            let mut parts = vec![
                Expr::ule(count.clone(), Expr::bv(64, 64)),
                Expr::implies(
                    Expr::and(vec![
                        Expr::bool_var("sink.req.valid"),
                        Expr::bool_var("sink.req.consumed").not(),
                    ]),
                    Expr::ult(count.clone(), Expr::bv(64, 64)),
                ),
            ];
            for (field, w) in [("sink.log_pc", 32), ("sink.log_result", 64)] {
                for i in 0..64u128 {
                    parts.push(Expr::implies(
                        Expr::ule(count.clone(), Expr::bv(i, 64)),
                        Expr::eq(
                            Expr::bv_var(format!("{field}[{i}]"), w),
                            Expr::bv(0, w),
                        ),
                    ));
                }
            }
            Some(Expr::and(parts))
        }
        _ => None,
    }
}

/// PATH for sby engine subprocesses, derived from the
/// configured tool locations (no host paths baked in).
fn engine_path(sby: &std::path::Path) -> String {
    let mut dirs: Vec<String> = Vec::new();
    for var in ["RATCHET_FORMAL_Z3", "RATCHET_FORMAL_CVC5"] {
        if let Ok(p) = std::env::var(var) {
            if let Some((dir, _)) = p.rsplit_once('/') {
                dirs.push(dir.to_string());
            }
        }
    }
    if let Some(dir) = sby.parent() {
        dirs.push(dir.to_string_lossy().into_owned());
    }
    dirs.push(std::env::var("PATH").unwrap_or_default());
    dirs.join(":")
}

enum SbyVerdict {
    Pass,
    Fail,
    Unknown,
}

fn sby_run(
    tag: &str,
    sv: &str,
    top: &str,
    mode: &str,
    depth: u32,
    engine: &str,
    timeout_s: u64,
) -> (SbyVerdict, std::time::Duration, String) {
    let Some(sby) = tool_gate("c3_g2_sby", "RATCHET_FORMAL_SBY", "sby") else {
        return (SbyVerdict::Unknown, Duration::ZERO, "sby absent (skip)".into());
    };
    let dir = temp_dir(&format!("refine-{tag}-{mode}-{engine}"));
    std::fs::write(dir.join("design.sv"), sv).unwrap();
    let cfg = ratchet_formal::refine::sby_config(top, mode, depth, engine);
    std::fs::write(dir.join("check.sby"), cfg).unwrap();
    let run = run_tool_env(
        &sby,
        &["-f", "check.sby"],
        &dir,
        Duration::from_secs(timeout_s),
        &[("PATH", engine_path(&sby))],
    );
    let verdict = if run.timed_out {
        SbyVerdict::Unknown
    } else if run.success {
        SbyVerdict::Pass
    } else {
        SbyVerdict::Fail
    };
    (verdict, run.elapsed, format!("{}\n{}", run.stdout, run.stderr))
}

/// Prove one component: sby prove (k-induction) with both
/// engines (agreement required) + BMC base from reset.
fn refine_component(name: &str, timeout_s: u64) -> Result<Vec<String>, String> {
    let (enc, _) = corpus_enc(name);
    let dut = emit_dut(name);
    let inv = invariant_for(name);
    let miter = ratchet_formal::refine::emit_miter(
        &enc,
        &dut.sv,
        &dut.module,
        &dut.ports,
        &dut.signals,
        inv.as_ref(),
    )?;
    let mut lines = Vec::new();
    for note in &miter.notes {
        lines.push(format!("{name}: note: {note}"));
    }
    for engine in ["z3", "cvc5"] {
        let (v, elapsed, out) =
            sby_run(name, &miter.sv, &miter.top, "prove", 4, engine, timeout_s);
        match v {
            SbyVerdict::Pass => {
                lines.push(format!("{name}: prove {engine} PASS {elapsed:?}"));
            }
            SbyVerdict::Fail => {
                return Err(format!(
                    "{name}: prove {engine} FAIL (counterexample) {elapsed:?}\n{out}"
                ));
            }
            SbyVerdict::Unknown => {
                return Err(format!(
                    "{name}: prove {engine} Unknown (timeout {timeout_s}s, tabled)"
                ));
            }
        }
    }
    let (v, elapsed, out) = sby_run(name, &miter.sv, &miter.top, "bmc", 6, "z3", timeout_s);
    match v {
        SbyVerdict::Pass => lines.push(format!("{name}: bmc-base z3 PASS {elapsed:?}")),
        SbyVerdict::Fail => {
            return Err(format!("{name}: bmc-base FAIL {elapsed:?}\n{out}"));
        }
        SbyVerdict::Unknown => {
            return Err(format!("{name}: bmc-base Unknown (timeout, tabled)"));
        }
    }
    Ok(lines)
}

#[test]
fn c3_g2_refinement_core() {
    if !tools_present(
        "c3_g2_refinement_core",
        &[
            ("RATCHET_FORMAL_SBY", "sby"),
            ("RATCHET_FORMAL_Z3", "z3"),
            ("RATCHET_FORMAL_CVC5", "cvc5"),
        ],
    ) {
        return;
    }
    // Representative shapes: slot queues, pipe registers,
    // batch FIFO, hierarchy top (forwarded interfaces),
    // plain state stage, packed-slice composite callee
    // argument (CounterCL struct arg) and composite
    // caller argument + Option return (FetchCL).
    for name in [
        "PipeValidCL",
        "PipeReadyCL",
        "BypassQueueCL",
        "NormalQueueCL",
        "CcFifoCL",
        "IncrStage",
        "BufferValidReadyCL",
        "TopCL",
        "CounterCL",
        "FetchCL",
        // PackCL: bare struct-literal generic inference
        // regression (deq via a local `beat`, peek inline;
        // both must return the accumulated chunks).
        "PackCL",
    ] {
        match refine_component(name, 180) {
            Ok(lines) => {
                for l in lines {
                    println!("{l}");
                }
            }
            Err(e) => panic!("{e}"),
        }
    }
}

/// Regression (2026-12-23): PackCL deq constructs its beat
/// in a local (`let beat = PacketBeat { payload:
/// self.chunks, .. }; beat`) while peek returns the literal
/// inline. The bare literal carries no generic arguments;
/// resolving it without inferring `PacketBeat`'s parameters
/// from the field values substituted the config `T = u64`
/// for the payload type, dropping the chunk-array leaves
/// on the local round-trip, and the missing return leaves
/// were silently zero-filled — reference deq payload was
/// all-None while CL simulator and emitted SV both return
/// the accumulated chunks. Concrete encoder replay of the
/// BMC counterexample shape: single-beat packet, then
/// same-cycle enq refill + deq + peek.
#[test]
fn c3_packcl_deq_peek_encoder_replay() {
    let (enc, _) = corpus_enc("PackCL");
    let ts = &enc.ts;
    let mut state = ts.initial_state();
    let cycle = |state: &BTreeMap<String, u128>,
                 inputs: &[(&str, u128)]|
     -> (BTreeMap<String, u128>, BTreeMap<String, u128>) {
        let inputs: BTreeMap<String, u128> =
            inputs.iter().map(|(k, v)| (k.to_string(), *v)).collect();
        let (_, next, outputs, legal, violated) =
            ts.eval_tick(state, &inputs);
        assert!(legal, "PackCL replay cycle must be legal");
        assert!(violated.is_empty(), "obligations violated: {violated:?}");
        (next, outputs)
    };
    // Enqueue a single-beat packet: payload 42, param 7.
    let (next, _) = cycle(
        &state,
        &[
            ("enq_called", 1),
            ("enq_arg0.first", 1),
            ("enq_arg0.last", 1),
            ("enq_arg0.payload", 42),
            ("enq_arg0.param", 7),
        ],
    );
    state = next;
    // Same-cycle refill enqueue + deq + peek.
    let (_, outputs) = cycle(
        &state,
        &[
            ("enq_called", 1),
            ("enq_arg0.first", 1),
            ("enq_arg0.last", 0),
            ("enq_arg0.payload", 2),
            ("enq_arg0.param", 9),
            ("deq_called", 1),
            ("peek_called", 1),
        ],
    );
    assert_eq!(outputs["deq_ret.payload[0].is_some"], 1);
    assert_eq!(outputs["deq_ret.payload[0].value"], 42);
    assert_eq!(outputs["deq_ret.payload[1].is_some"], 0);
    assert_eq!(outputs["deq_ret.param"], 7);
    for (name, v) in &outputs {
        if let Some(suffix) = name.strip_prefix("deq_ret") {
            assert_eq!(
                outputs[&format!("peek_ret{suffix}")],
                *v,
                "deq/peek return leaf {suffix} must agree"
            );
        }
    }
}

#[test]
fn c3_g2_refinement_refusals() {
    // Refused-class attack (2026-12-25): the five
    // miter-refused and one SV-emission-refused corpus
    // components whose refusals were formal-layer gaps now
    // build miters. ArbiterCL caller sites match the SV
    // site count exactly (exact counter-loop trip bound;
    // the slack bound encoded 7 sites for a 4-trip loop).
    // Up/DownConverterCL carry no spurious param leaf
    // (declared generic default `P = ()` applied instead
    // of the same-named config parameter). PacketFifoCL
    // Poison sub-leaves guard on the field init leaf.
    // PacketDispatcherCL family-callee lengths are in the
    // corpus specialization. MultiplierCL already built
    // after the signed-division spelling fix.
    for name in [
        "ArbiterCL",
        "UpConverterCL",
        "DownConverterCL",
        "PacketFifoCL",
        "MultiplierCL",
        "PacketDispatcherCL",
    ] {
        let (enc, _) = corpus_enc(name);
        if name == "ArbiterCL" {
            assert_eq!(
                enc.caller_sites.len(),
                4,
                "ArbiterCL caller sites must equal the SV site count"
            );
        }
        if matches!(name, "UpConverterCL" | "DownConverterCL") {
            assert!(
                !enc.ts
                    .state
                    .iter()
                    .any(|v| v.name == "in_req.payload.param"),
                "{name} unit param must not encode a state leaf"
            );
        }
        let dut = emit_dut(name);
        let inv = invariant_for(name);
        ratchet_formal::refine::emit_miter(
            &enc,
            &dut.sv,
            &dut.module,
            &dut.ports,
            &dut.signals,
            inv.as_ref(),
        )
        .unwrap_or_else(|e| panic!("miter {name} must build: {e}"));
        println!("{name} miter builds (refused-class attack)");
    }
    // D1 decision (2026-12-25): SinkCL / RetireSinkCL /
    // TopPipelineCL are synth-marked (capture log is a
    // fixed 64-entry register file, capacity
    // readiness-enforced; top is pure wiring as TopCL).
    // Their miters must build; verdict legs are env-gated
    // in unknowns_c3_d1_synth.
    for name in ["SinkCL", "RetireSinkCL", "TopPipelineCL"] {
        let (enc, _) = corpus_enc(name);
        let dut = emit_dut(name);
        let inv = invariant_for(name);
        ratchet_formal::refine::emit_miter(
            &enc,
            &dut.sv,
            &dut.module,
            &dut.ports,
            &dut.signals,
            inv.as_ref(),
        )
        .unwrap_or_else(|e| panic!("miter {name} must build (D1 synth): {e}"));
        println!("{name} miter builds (D1 synth decision)");
    }
    // Regression (2026-12-24 re-verification): the signed
    // overflow lower bound is MIN sign-extended; unfolded,
    // SExt of a literal has no SV form and ExecuteCL /
    // SerDivCL silently moved from solver-Unknown to
    // miter-refused. Literal extension constant-folds in
    // the Expr constructors; both miters must build.
    for name in ["ExecuteCL", "SerDivCL"] {
        let (enc, _) = corpus_enc(name);
        let dut = emit_dut(name);
        let inv = invariant_for(name);
        ratchet_formal::refine::emit_miter(
            &enc,
            &dut.sv,
            &dut.module,
            &dut.ports,
            &dut.signals,
            inv.as_ref(),
        )
        .unwrap_or_else(|e| panic!("miter {name} must build: {e}"));
        println!("{name} miter builds (literal-sext regression)");
    }
}

#[test]
fn c3_g2_negative_controls() {
    if !tools_present(
        "c3_g2_negative_controls",
        &[("RATCHET_FORMAL_SBY", "sby"), ("RATCHET_FORMAL_Z3", "z3")],
    ) {
        return;
    }
    // Planted SV divergence: break the slot valid equation
    // in the emitted PipeValidCL; refinement must fail.
    let (enc, _) = corpus_enc("PipeValidCL");
    let dut = emit_dut("PipeValidCL");
    let mutated = dut.sv.replacen(
        "out_valid_d = out_valid_c & ~out_consumed_c;",
        "out_valid_d = out_valid_c;",
        1,
    );
    assert_ne!(mutated, dut.sv, "mutation anchor must exist");
    let miter = ratchet_formal::refine::emit_miter(
        &enc,
        &mutated,
        &dut.module,
        &dut.ports,
        &dut.signals,
        None,
    )
    .expect("miter for mutated DUT");
    let (v, elapsed, _) = sby_run(
        "PipeValidCL-mutsv",
        &miter.sv,
        &miter.top,
        "bmc",
        8,
        "z3",
        120,
    );
    println!("planted SV divergence: bmc verdict elapsed={elapsed:?}");
    assert!(
        matches!(v, SbyVerdict::Fail),
        "planted SV divergence must be caught with a counterexample"
    );
    // Planted CL-side mutation: PipeReadyCL reference
    // against PipeValidCL DUT must not refine.
    let (enc_ready, _) = corpus_enc("PipeReadyCL");
    let miter2 = ratchet_formal::refine::emit_miter(
        &enc_ready,
        &dut.sv,
        &dut.module,
        &dut.ports,
        &dut.signals,
        None,
    );
    match miter2 {
        Ok(m2) => {
            let (v, elapsed, _) = sby_run(
                "PipeValidCL-mutcl",
                &m2.sv,
                &m2.top,
                "bmc",
                8,
                "z3",
                120,
            );
            println!("planted CL mutation: bmc verdict elapsed={elapsed:?}");
            assert!(
                matches!(v, SbyVerdict::Fail),
                "planted CL-side mutation must be caught"
            );
        }
        Err(e) => println!("planted CL mutation refused at miter build: {e}"),
    }

    // Packed-slice negative controls on a newly unlocked
    // component (CounterCL, struct argument).
    let (enc_counter, _) = corpus_enc("CounterCL");
    let dut_counter = emit_dut("CounterCL");
    // Planted SV divergence: swap the en/load field bits
    // where the packed arg port is unpacked.
    let mutated_sv = dut_counter.sv.replacen(
        "inp_1 = step_arg;",
        "inp_1 = {step_arg[11], step_arg[9], step_arg[10], step_arg[8:0]};",
        1,
    );
    assert_ne!(mutated_sv, dut_counter.sv, "SV mutation anchor must exist");
    let miter = ratchet_formal::refine::emit_miter(
        &enc_counter,
        &mutated_sv,
        &dut_counter.module,
        &dut_counter.ports,
        &dut_counter.signals,
        None,
    )
    .expect("miter for mutated CounterCL DUT");
    let (v, elapsed, _) = sby_run(
        "CounterCL-mutsv",
        &miter.sv,
        &miter.top,
        "bmc",
        8,
        "z3",
        120,
    );
    println!("CounterCL planted SV layout divergence: bmc elapsed={elapsed:?}");
    assert!(
        matches!(v, SbyVerdict::Fail),
        "planted SV packed-layout divergence must be caught with a counterexample"
    );
    // Planted CL mutation: reference encoded from source
    // with the load/enable priority swapped in the counter
    // next-state helper, against the original DUT.
    let mut sources: Vec<String> = stdlib_sources("counters")
        .into_iter()
        .map(|t| t.to_string())
        .collect();
    let mutated_src = sources[0]
        .replacen("if inp.load {", "if inp.en {", 1)
        .replacen("if !inp.en {", "if !inp.load {", 1);
    assert_ne!(mutated_src, sources[0], "CL mutation anchors must exist");
    sources[0] = mutated_src;
    let source_refs: Vec<&str> = sources.iter().map(|t| t.as_str()).collect();
    let enc_mut = ratchet_formal::encode(&source_refs, &corpus_config("CounterCL"))
        .expect("encode mutated CounterCL");
    let miter = ratchet_formal::refine::emit_miter(
        &enc_mut,
        &dut_counter.sv,
        &dut_counter.module,
        &dut_counter.ports,
        &dut_counter.signals,
        None,
    )
    .expect("miter for mutated CounterCL reference");
    let (v, elapsed, _) = sby_run(
        "CounterCL-mutcl",
        &miter.sv,
        &miter.top,
        "bmc",
        8,
        "z3",
        120,
    );
    println!("CounterCL planted CL mutation: bmc elapsed={elapsed:?}");
    assert!(
        matches!(v, SbyVerdict::Fail),
        "planted CL-side mutation on a packed component must be caught"
    );
}

/// Full corpus sweep (manual/ledger run, gated by env):
/// classify every corpus component proven / Unknown /
/// refused-by-name. Prints one line per component.
#[test]
fn c3_g2_refinement_sweep() {
    if std::env::var("RATCHET_FORMAL_C3_SWEEP").is_err() {
        println!("SKIP c3_g2_refinement_sweep (set RATCHET_FORMAL_C3_SWEEP=1)");
        return;
    }
    let timeout_s: u64 = std::env::var("RATCHET_FORMAL_C3_SWEEP_TIMEOUT")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(60);
    for entry in STDLIB_CORPUS {
        let name = entry.name;
        let enc = match encode_corpus_entry(entry) {
            Ok(e) => e,
            Err(e) => {
                println!("SWEEP {name}: ENCODE-REFUSED {e}");
                continue;
            }
        };
        let dut = match std::panic::catch_unwind(|| emit_dut(name)) {
            Ok(d) => d,
            Err(e) => {
                let msg = e
                    .downcast_ref::<String>()
                    .cloned()
                    .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()))
                    .unwrap_or_else(|| "unknown panic".into());
                println!("SWEEP {name}: EMIT-REFUSED {msg}");
                continue;
            }
        };
        let inv = invariant_for(name);
        let miter = match ratchet_formal::refine::emit_miter(
            &enc,
            &dut.sv,
            &dut.module,
            &dut.ports,
            &dut.signals,
            inv.as_ref(),
        ) {
            Ok(m) => m,
            Err(e) => {
                println!("SWEEP {name}: REFUSED {e}");
                continue;
            }
        };
        let mut verdicts = Vec::new();
        for engine in ["z3", "cvc5"] {
            let (v, elapsed, _) =
                sby_run(name, &miter.sv, &miter.top, "prove", 4, engine, timeout_s);
            verdicts.push(match v {
                SbyVerdict::Pass => format!("{engine}=PASS({:.1}s)", elapsed.as_secs_f64()),
                SbyVerdict::Fail => format!("{engine}=FAIL({:.1}s)", elapsed.as_secs_f64()),
                SbyVerdict::Unknown => format!("{engine}=UNKNOWN"),
            });
        }
        let (v, elapsed, _) =
            sby_run(name, &miter.sv, &miter.top, "bmc", 6, "z3", timeout_s);
        verdicts.push(match v {
            SbyVerdict::Pass => format!("bmc=PASS({:.1}s)", elapsed.as_secs_f64()),
            SbyVerdict::Fail => format!("bmc=FAIL({:.1}s)", elapsed.as_secs_f64()),
            SbyVerdict::Unknown => "bmc=UNKNOWN".to_string(),
        });
        println!("SWEEP {name}: {} notes={:?}", verdicts.join(" "), miter.notes);
    }
}

/// Manual single-component refinement probe (env-driven).
#[test]
fn c3_g2_debug_one() {
    let Ok(name) = std::env::var("RATCHET_FORMAL_C3_ONE") else {
        println!("SKIP c3_g2_debug_one");
        return;
    };
    let mode = std::env::var("RATCHET_FORMAL_C3_MODE").unwrap_or_else(|_| "bmc".into());
    let depth: u32 = std::env::var("RATCHET_FORMAL_C3_DEPTH")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(12);
    let (enc, _) = corpus_enc(&name);
    let dut = emit_dut(&name);
    let inv = invariant_for(&name);
    let miter = ratchet_formal::refine::emit_miter(
        &enc,
        &dut.sv,
        &dut.module,
        &dut.ports,
        &dut.signals,
        inv.as_ref(),
    )
    .unwrap_or_else(|e| panic!("miter {name}: {e}"));
    println!("{name} notes={:?}", miter.notes);
    if let Ok(path) = std::env::var("RATCHET_FORMAL_C3_DUMP") {
        std::fs::write(&path, &miter.sv).unwrap();
        println!("miter dumped to {path}");
    }
    let engine = std::env::var("RATCHET_FORMAL_C3_ENGINE").unwrap_or_else(|_| "z3".into());
    let timeout_s: u64 = std::env::var("RATCHET_FORMAL_C3_TIMEOUT")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(300);
    let (v, elapsed, out) =
        sby_run(&name, &miter.sv, &miter.top, &mode, depth, &engine, timeout_s);
    let verdict = match v {
        SbyVerdict::Pass => "PASS",
        SbyVerdict::Fail => "FAIL",
        SbyVerdict::Unknown => "UNKNOWN",
    };
    println!("{name} {mode} depth {depth} {engine}: {verdict} {elapsed:?}");
    if verdict == "FAIL" {
        println!("{out}");
    }
}

/// D1 synth decision legs (2026-12-25): SinkCL /
/// RetireSinkCL prove-4 under bitwuzla + boolector
/// (any-two counted legs; z3/cvc5/yices Unknown at cap
/// on the 64-entry log register file), BMC-6 bitwuzla,
/// negated-corr_io mutant BMC-6 FAIL. TopPipelineCL
/// prove-4 Unknown under z3/bitwuzla/boolector at cap,
/// BMC-6 bitwuzla PASS, mutant FAIL -- class Unknown,
/// tabled. Env-gated heavy legs, original 60 s/engine
/// cap.
#[test]
fn unknowns_c3_d1_synth() {
    if std::env::var_os("RATCHET_FORMAL_D1").is_none() {
        println!("SKIP unknowns_c3_d1_synth (set RATCHET_FORMAL_D1=1)");
        return;
    }
    if !tools_present(
        "unknowns_c3_d1_synth",
        &[("RATCHET_FORMAL_SBY", "sby")],
    ) {
        return;
    }
    for name in ["SinkCL", "RetireSinkCL"] {
        let (enc, _) = corpus_enc(name);
        let dut = emit_dut(name);
        let inv = invariant_for(name);
        let miter = ratchet_formal::refine::emit_miter(
            &enc,
            &dut.sv,
            &dut.module,
            &dut.ports,
            &dut.signals,
            inv.as_ref(),
        )
        .unwrap_or_else(|e| panic!("{name} miter: {e}"));
        for engine in ["bitwuzla", "boolector"] {
            let (v, t, out) = sby_run(
                &format!("{name}-d1"),
                &miter.sv,
                &miter.top,
                "prove",
                4,
                engine,
                60,
            );
            println!(
                "{name} d1 prove4 {engine} {} {:.1}s",
                match v {
                    SbyVerdict::Pass => "PASS",
                    SbyVerdict::Fail => "FAIL",
                    SbyVerdict::Unknown => "UNKNOWN",
                },
                t.as_secs_f64()
            );
            assert!(
                matches!(v, SbyVerdict::Pass),
                "{name} prove4 {engine} counted leg\n{out}"
            );
        }
        let (v, t, out) = sby_run(
            &format!("{name}-d1"),
            &miter.sv,
            &miter.top,
            "bmc",
            6,
            "bitwuzla",
            60,
        );
        println!("{name} d1 bmc6 bitwuzla {:.1}s", t.as_secs_f64());
        assert!(matches!(v, SbyVerdict::Pass), "{name} bmc6\n{out}");
        let mutated = miter.sv.replace("assert (corr_io);", "assert (!corr_io);");
        assert_ne!(mutated, miter.sv, "{name} mutation must apply");
        let (v, t, out) = sby_run(
            &format!("{name}-d1-mut"),
            &mutated,
            &miter.top,
            "bmc",
            6,
            "bitwuzla",
            60,
        );
        println!("{name} d1 mutated bmc6 bitwuzla {:.1}s", t.as_secs_f64());
        assert!(matches!(v, SbyVerdict::Fail), "mutated {name}\n{out}");
    }
    // TopPipelineCL: prove Unknown at cap (no FAIL),
    // BMC-6 PASS, mutant FAIL.
    let name = "TopPipelineCL";
    let (enc, _) = corpus_enc(name);
    let dut = emit_dut(name);
    let inv = invariant_for(name);
    let miter = ratchet_formal::refine::emit_miter(
        &enc,
        &dut.sv,
        &dut.module,
        &dut.ports,
        &dut.signals,
        inv.as_ref(),
    )
    .unwrap_or_else(|e| panic!("{name} miter: {e}"));
    for engine in ["z3", "bitwuzla", "boolector"] {
        let (v, t, out) = sby_run(
            &format!("{name}-d1"),
            &miter.sv,
            &miter.top,
            "prove",
            4,
            engine,
            60,
        );
        println!(
            "{name} d1 prove4 {engine} {} {:.1}s",
            match v {
                SbyVerdict::Pass => "PASS",
                SbyVerdict::Fail => "FAIL",
                SbyVerdict::Unknown => "UNKNOWN",
            },
            t.as_secs_f64()
        );
        assert!(
            !matches!(v, SbyVerdict::Fail),
            "{name} prove4 {engine} divergence\n{out}"
        );
    }
    let (v, t, out) = sby_run(
        &format!("{name}-d1"),
        &miter.sv,
        &miter.top,
        "bmc",
        6,
        "bitwuzla",
        60,
    );
    println!("{name} d1 bmc6 bitwuzla {:.1}s", t.as_secs_f64());
    assert!(matches!(v, SbyVerdict::Pass), "{name} bmc6\n{out}");
    let mutated = miter.sv.replace("assert (corr_io);", "assert (!corr_io);");
    assert_ne!(mutated, miter.sv, "{name} mutation must apply");
    let (v, t, out) = sby_run(
        &format!("{name}-d1-mut"),
        &mutated,
        &miter.top,
        "bmc",
        6,
        "bitwuzla",
        60,
    );
    println!("{name} d1 mutated bmc6 bitwuzla {:.1}s", t.as_secs_f64());
    assert!(matches!(v, SbyVerdict::Fail), "mutated {name}\n{out}");
}
