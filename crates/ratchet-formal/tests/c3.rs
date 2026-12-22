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

fn emit_dut(name: &str) -> Dut {
    let (_, entry) = corpus_enc(name);
    let sources = source_files(entry.file);
    let cfg = corpus_config(name);
    if HIERARCHY_TOPS.contains(&name) {
        let mut design = DesignConfig::new(name).expose_versions();
        design.top = emit_config_for(&cfg);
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
        // version-signal table.
        for v in &enc.ts.state {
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
    let cfg = format!(
        "[options]\nmode bmc\ndepth {depth}\n\n[engines]\nsmtbmc z3\n\n[script]\nverilog_defines -D RATCHET_FORMAL_ASSERT\nread -sv design.sv\nprep -top {top}\n\n[files]\ndesign.sv\n"
    );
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
        "SyncFifoCL" | "SyncFifoBufferedCL" => {
            use ratchet_formal::Expr;
            Some(Expr::and(vec![
                Expr::ult(Expr::bv_var("head", 32), Expr::bv(4, 32)),
                Expr::ult(Expr::bv_var("tail", 32), Expr::bv(4, 32)),
            ]))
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
    let defines = if mode == "prove" {
        "verilog_defines -D RATCHET_FORMAL_ASSERT -D RATCHET_FORMAL_PROVE"
    } else {
        "verilog_defines -D RATCHET_FORMAL_ASSERT"
    };
    let cfg = format!(
        "[options]\nmode {mode}\ndepth {depth}\n\n[engines]\nsmtbmc {engine}\n\n[script]\n{defines}\nread -sv design.sv\nprep -top {top}\n\n[files]\ndesign.sv\n"
    );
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
    // plain state stage.
    for name in [
        "PipeValidCL",
        "PipeReadyCL",
        "BypassQueueCL",
        "NormalQueueCL",
        "CcFifoCL",
        "IncrStage",
        "BufferValidReadyCL",
        "TopCL",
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

#[test]
fn c3_g2_refinement_refusals() {
    // ArbiterCL: caller site-count correspondence gap.
    let (enc, _) = corpus_enc("ArbiterCL");
    let dut = emit_dut("ArbiterCL");
    let err = ratchet_formal::refine::emit_miter(
        &enc,
        &dut.sv,
        &dut.module,
        &dut.ports,
        &dut.signals,
        None,
    )
    .err()
    .expect("ArbiterCL refinement must refuse by name");
    println!("ArbiterCL refused: {err}");
    assert!(err.contains("refused by name"), "{err}");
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
    let engine = std::env::var("RATCHET_FORMAL_C3_ENGINE").unwrap_or_else(|_| "z3".into());
    let (v, elapsed, out) = sby_run(&name, &miter.sv, &miter.top, &mode, depth, &engine, 300);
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
