//! Translator auto-annotation + census drift gate:
//! `RegManifest::from_emitted` annotates every register the
//! SV translator emits (origin = boundary-state leaf,
//! condition derived from leaf class), the manifest
//! round-trips as `ratchet.reg-manifest/1` JSON,
//! `check_census` refuses any drift between manifest and
//! SV by name (the CI census gate, run over the whole
//! stdlib corpus), and `map_from_manifests` regenerates
//! the correspondence map by pairing origins -- proven on
//! the CounterCL vs cc_counter pair against the hand map
//! of `tests/reg_equiv.rs`, with drift/mutation refusals.
//! Hierarchy designs annotate whole
//! (`from_emitted_design`, schema /2): origins are
//! instance-path leaves, expressions instance-path
//! qualified, instances recorded for the drift gate --
//! proven on BufferValidReadyCL vs a hand-written
//! two-stage original hierarchy, plus a nested/repeated
//! instance pair against a flat design.
//! Tool absence is skip-with-lines, or failure under
//! RATCHET_FORMAL_REQUIRE_TOOLS=1.

use ratchet_formal::corpus::*;
use ratchet_formal::reg_equiv::*;
use ratchet_formal::sv::{emit_config_for, run_tool_env, tool_gate};
use ratchet_sv::{emit, emit_design, DesignConfig, Emitted, EmittedDesign, SourceFile};
use std::path::PathBuf;
use std::time::Duration;

const ORIGINAL: &str = r#"
module cc_counter_orig (
    input logic clk_i,
    input logic rst_ni,
    input logic clear_i,
    input logic en_i,
    input logic load_i,
    input logic down_i,
    input logic [7:0] d_i,
    output logic [7:0] q_o,
    output logic overflow_o
);
    logic [8:0] count_q;
    always_ff @(posedge clk_i or negedge rst_ni) begin
        if (!rst_ni) begin
            count_q <= 9'b0;
        end else if (clear_i) begin
            count_q <= 9'b0;
        end else if (load_i) begin
            count_q <= {1'b0, d_i};
        end else if (en_i) begin
            count_q <= down_i ? (count_q - 9'd1) : (count_q + 9'd1);
        end
    end
    assign q_o = count_q[7:0];
    assign overflow_o = count_q[8];
endmodule
"#;

/// Hand-authored manifest for the original, origins spelled
/// as the ported design's leaves; the pending slot has no
/// original counterpart, so its origins annotate constants
/// (payload meaningful unconditionally on this side).
const ORIGINAL_MANIFEST: &str = r#"{
  "schema": "ratchet.reg-manifest/1",
  "design": "cc_counter_orig",
  "module": "cc_counter_orig",
  "clock": "clk_i",
  "reset": "rst_ni",
  "reset_active_low": true,
  "registers": [
    {"origin": "q", "expr": "count_q[7:0]", "width": 8, "cond": null, "uninit": false},
    {"origin": "ext", "expr": "count_q[8]", "width": 1, "cond": null, "uninit": false},
    {"origin": "req.valid", "expr": "1'b0", "width": 1, "cond": null, "uninit": false},
    {"origin": "req.payload.clr", "expr": "1'b0", "width": 1, "cond": null, "uninit": false},
    {"origin": "req.payload.en", "expr": "1'b0", "width": 1, "cond": null, "uninit": false},
    {"origin": "req.payload.load", "expr": "1'b0", "width": 1, "cond": null, "uninit": false},
    {"origin": "req.payload.down", "expr": "1'b0", "width": 1, "cond": null, "uninit": false},
    {"origin": "req.payload.d", "expr": "8'b0", "width": 8, "cond": null, "uninit": false}
  ],
  "exclusions": [],
  "excluded_origins": []
}
"#;

fn emit_corpus(name: &str) -> Result<Emitted, String> {
    let entry = STDLIB_CORPUS.iter().find(|e| e.name == name).unwrap();
    let sources: Vec<SourceFile> = stdlib_sources(entry.file)
        .into_iter()
        .enumerate()
        .map(|(i, t)| SourceFile::new(&format!("src{i}.rs"), t))
        .collect();
    let cfg = corpus_config(name);
    emit(&sources, &emit_config_for(&cfg)).map_err(|e| e.0)
}


fn all_halt_imem_literal() -> String {
    // Same specialization as the C3 hierarchy emission:
    // corpus imem is all-Halt, packed MSB-first per Instr.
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

fn emit_design_corpus(name: &str) -> EmittedDesign {
    let entry = STDLIB_CORPUS.iter().find(|e| e.name == name).unwrap();
    let sources: Vec<SourceFile> = stdlib_sources(entry.file)
        .into_iter()
        .enumerate()
        .map(|(i, t)| SourceFile::new(&format!("src{i}.rs"), t))
        .collect();
    let mut design = DesignConfig::new(name);
    design.top = emit_config_for(&corpus_config(name));
    if name == "TopPipelineCL" {
        design = design.instance(
            "fetch",
            ratchet_sv::EmitConfig::new("FetchCL")
                .config_value("imem", &all_halt_imem_literal()),
        );
    }
    if name == "TopCL" {
        design = design.instance(
            "source",
            ratchet_sv::EmitConfig::new("SourceCL")
                .config_value("base", "0")
                .config_value("limit", "16"),
        );
    }
    emit_design(&sources, &design).unwrap_or_else(|e| panic!("emit_design {name}: {e}"))
}

fn counter_manifests() -> (RegManifest, RegManifest, Emitted) {
    let emitted = emit_corpus("CounterCL").unwrap();
    let mut ported = RegManifest::from_emitted(&emitted);
    ported.excluded_origins.push((
        "sticky".into(),
        "unselected overflow bit maintained regardless of STICKY=false; dead state, no original counterpart".into(),
    ));
    let original = RegManifest::from_json(ORIGINAL_MANIFEST).unwrap();
    (original, ported, emitted)
}

fn template() -> RegEquivMap {
    RegEquivMap {
        inputs: vec![
            ("clr".into(), 1),
            ("en".into(), 1),
            ("load".into(), 1),
            ("down".into(), 1),
            ("d".into(), 8),
        ],
        wires: vec![
            ("a_q".into(), 8),
            ("a_overflow".into(), 1),
            ("b_q".into(), 8),
            ("b_overflow".into(), 1),
            ("b_step_ready".into(), 1),
            ("b_q_ready".into(), 1),
            ("b_overflow_ready".into(), 1),
        ],
        a_conns: vec![
            ("clear_i".into(), "clr".into()),
            ("en_i".into(), "en".into()),
            ("load_i".into(), "load".into()),
            ("down_i".into(), "down".into()),
            ("d_i".into(), "d".into()),
            ("q_o".into(), "a_q".into()),
            ("overflow_o".into(), "a_overflow".into()),
        ],
        b_conns: vec![
            ("step_valid".into(), "1'b1".into()),
            ("step_ready".into(), "b_step_ready".into()),
            ("step_arg".into(), "{clr, en, load, down, d}".into()),
            ("q_valid".into(), "1'b1".into()),
            ("q_ready".into(), "b_q_ready".into()),
            ("q_ret".into(), "b_q".into()),
            ("overflow_valid".into(), "1'b1".into()),
            ("overflow_ready".into(), "b_overflow_ready".into()),
            ("overflow_ret".into(), "b_overflow".into()),
        ],
        outputs: vec![
            IoPair {
                origin: "q_o".into(),
                a_expr: "a_q".into(),
                b_expr: "b_q".into(),
                width: 8,
            },
            IoPair {
                origin: "overflow_o".into(),
                a_expr: "a_overflow".into(),
                b_expr: "b_overflow".into(),
                width: 1,
            },
            IoPair {
                origin: "step_ready".into(),
                a_expr: "1'b1".into(),
                b_expr: "b_step_ready".into(),
                width: 1,
            },
        ],
        ..Default::default()
    }
}

#[test]
fn auto_annotation_and_json_roundtrip() {
    let (original, ported, emitted) = counter_manifests();
    // Auto-annotation: every register leaf, condition
    // derived for slot payload, consumed leaf absent.
    let origins: Vec<&str> = ported.registers.iter().map(|r| r.origin.as_str()).collect();
    assert_eq!(
        origins,
        [
            "q",
            "ext",
            "sticky",
            "req.valid",
            "req.payload.clr",
            "req.payload.en",
            "req.payload.load",
            "req.payload.down",
            "req.payload.d"
        ]
    );
    let payload = ported
        .registers
        .iter()
        .find(|r| r.origin == "req.payload.d")
        .unwrap();
    assert_eq!(payload.expr, "req_payload_q[7:0]");
    assert_eq!(payload.cond.as_deref(), Some("req.valid"));
    assert!(payload.uninit);
    // JSON round-trip is exact, both manifests.
    for m in [&original, &ported] {
        assert_eq!(&RegManifest::from_json(&m.to_json()).unwrap(), m);
    }
    // Census drift gate passes on both sides.
    original.check_census(ORIGINAL).unwrap();
    ported.check_census(&emitted.sv).unwrap();
}

#[test]
fn corpus_census_drift_gate() {
    // CI gate: every corpus design's auto-annotation must
    // census exactly against its emitted SV -- the 57
    // single-component designs flat, the 3 hierarchy
    // designs whole via from_emitted_design.
    let mut gated = 0;
    let mut hierarchy = Vec::new();
    for entry in STDLIB_CORPUS {
        match emit_corpus(entry.name) {
            Ok(emitted) => {
                let manifest = RegManifest::from_emitted(&emitted);
                manifest
                    .check_census(&emitted.sv)
                    .unwrap_or_else(|e| panic!("{}: {e}", entry.name));
                // Manifest survives its own JSON.
                assert_eq!(
                    RegManifest::from_json(&manifest.to_json()).unwrap(),
                    manifest,
                    "{}",
                    entry.name
                );
                gated += 1;
            }
            Err(e) => {
                assert!(e.contains("hierarchy"), "{}: {e}", entry.name);
                hierarchy.push(entry.name);
                let emitted = emit_design_corpus(entry.name);
                let manifest = RegManifest::from_emitted_design(&emitted)
                    .unwrap_or_else(|e| panic!("{}: {e}", entry.name));
                assert!(
                    !manifest.instances.is_empty(),
                    "{}: hierarchy manifest records instances",
                    entry.name
                );
                manifest
                    .check_census(&emitted.sv)
                    .unwrap_or_else(|e| panic!("{}: {e}", entry.name));
                assert_eq!(
                    RegManifest::from_json(&manifest.to_json()).unwrap(),
                    manifest,
                    "{}",
                    entry.name
                );
                assert!(
                    manifest.to_json().contains("ratchet.reg-manifest/2"),
                    "{}: hierarchy schema",
                    entry.name
                );
                gated += 1;
            }
        }
    }
    assert_eq!(gated, 60, "hierarchy: {hierarchy:?}");
    assert_eq!(hierarchy, ["TopCL", "BufferValidReadyCL", "TopPipelineCL"]);
}

#[test]
fn drift_and_map_mutations_refuse() {
    let (original, ported, emitted) = counter_manifests();

    // Renamed register in regenerated SV: stale manifest
    // refuses, naming the register.
    let renamed = emitted.sv.replace("q_q", "q_renamed_q");
    let err = ported.check_census(&renamed).unwrap_err();
    assert!(err.contains("drift") && err.contains("q_q"), "{err}");
    // Added register: unmapped state refuses.
    let added = ORIGINAL
        .replace("    logic [8:0] count_q;", "    logic [8:0] count_q;\n    logic extra_q;")
        .replace(
            "    assign q_o",
            "    always_ff @(posedge clk_i) begin\n        extra_q <= en_i;\n    end\n    assign q_o",
        );
    let err = original.check_census(&added).unwrap_err();
    assert!(err.contains("extra_q") && err.contains("unmapped"), "{err}");
    // Tampered manifest width refuses.
    let mut m = ported.clone();
    m.registers[0].width = 7;
    let err = m.check_census(&emitted.sv).unwrap_err();
    assert!(err.contains("width"), "{err}");
    // Dropped annotation: uncovered bits refuse.
    let mut m = ported.clone();
    m.registers.retain(|r| r.origin != "ext");
    m.excluded_origins.clear();
    let err = m.check_census(&emitted.sv).unwrap_err();
    assert!(err.contains("ext_q") || err.contains("uncovered"), "{err}");
    // JSON mutations: schema, malformed, unknown field.
    let err = RegManifest::from_json(&ORIGINAL_MANIFEST.replace("reg-manifest/1", "reg-manifest/3"))
        .unwrap_err();
    assert!(err.contains("schema"), "{err}");
    // Schema /2 without the instances field refuses.
    let err = RegManifest::from_json(&ORIGINAL_MANIFEST.replace("reg-manifest/1", "reg-manifest/2"))
        .unwrap_err();
    assert!(err.contains("instances"), "{err}");
    assert!(RegManifest::from_json("{not json").is_err());
    let err = RegManifest::from_json(&ORIGINAL_MANIFEST.replace(
        "\"exclusions\": []",
        "\"exclusions\": [], \"bogus\": 1",
    ))
    .unwrap_err();
    assert!(err.contains("bogus"), "{err}");

    // Unmatched origin refuses (sticky not ledgered).
    let mut p = ported.clone();
    p.excluded_origins.clear();
    let err = map_from_manifests(&original, &p, template()).unwrap_err();
    assert!(err.contains("sticky") && err.contains("excluded_origins"), "{err}");
    // Excluded origin without reason refuses.
    let mut p = ported.clone();
    p.excluded_origins[0].1 = "  ".into();
    let err = map_from_manifests(&original, &p, template()).unwrap_err();
    assert!(err.contains("no reason"), "{err}");
    // Width mismatch across sides refuses.
    let mut o = original.clone();
    o.registers[0].width = 7;
    o.registers[0].expr = "count_q[6:0]".into();
    let err = map_from_manifests(&o, &ported, template()).unwrap_err();
    assert!(err.contains("width"), "{err}");
    // Plain uninit pairing refuses.
    let mut o = original.clone();
    o.registers[0].uninit = true;
    let err = map_from_manifests(&o, &ported, template()).unwrap_err();
    assert!(err.contains("uninit"), "{err}");
    // Condition naming an unknown origin refuses (typo).
    let mut p = ported.clone();
    for r in &mut p.registers {
        if r.origin == "req.payload.d" {
            r.cond = Some("req.vaild".into());
        }
    }
    let err = map_from_manifests(&original, &p, template()).unwrap_err();
    assert!(err.contains("req.vaild"), "{err}");
}

fn sby_run(tag: &str, sv: &str, top: &str, mode: &str, depth: u32, engine: &str) -> String {
    let Some(sby) = tool_gate("reg_manifest", "RATCHET_FORMAL_SBY", "sby") else {
        return "SKIP".into();
    };
    let dir: PathBuf = std::env::temp_dir().join(format!(
        "ratchet-reg-manifest-{tag}-{mode}-{engine}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("design.sv"), sv).unwrap();
    let cfg = ratchet_formal::refine::sby_config(top, mode, depth, engine);
    std::fs::write(dir.join("check.sby"), cfg).unwrap();
    let path = format!(
        "{}:{}",
        sby.parent().map(|p| p.display().to_string()).unwrap_or_default(),
        std::env::var("PATH").unwrap_or_default()
    );
    let run = run_tool_env(
        &sby,
        &["-f", "check.sby"],
        &dir,
        Duration::from_secs(120),
        &[("PATH", path)],
    );
    if run.timed_out {
        "UNKNOWN".into()
    } else if run.success {
        "PASS".into()
    } else {
        eprintln!("sby {tag} {mode} {engine}:\n{}\n{}", run.stdout, run.stderr);
        "FAIL".into()
    }
}

#[test]
fn auto_map_counter_proven() {
    let (original, ported, emitted) = counter_manifests();
    original.check_census(ORIGINAL).unwrap();
    ported.check_census(&emitted.sv).unwrap();
    let map = map_from_manifests(&original, &ported, template()).unwrap();
    // Differential vs the hand map: same accumulator and
    // valid pairs; payload split per leaf, condition
    // translated to the valid observation wire; sticky
    // ledgered into the census exclusions.
    let origins: Vec<&str> = map.registers.iter().map(|r| r.origin.as_str()).collect();
    assert_eq!(
        origins,
        [
            "q",
            "ext",
            "req.valid",
            "req.payload.clr",
            "req.payload.en",
            "req.payload.load",
            "req.payload.down",
            "req.payload.d"
        ]
    );
    let payload = map
        .registers
        .iter()
        .find(|r| r.origin == "req.payload.d")
        .unwrap();
    assert_eq!(payload.cond.as_deref(), Some("(obs_b_req_valid_q)"));
    assert_eq!(map.exclude_b.len(), 1);
    assert_eq!(map.exclude_b[0].0, "sticky_q");
    check_slice_coverage(
        &map,
        &[
            "q",
            "ext",
            "req.valid",
            "req.payload.clr",
            "req.payload.en",
            "req.payload.load",
            "req.payload.down",
            "req.payload.d",
            "io",
        ],
    )
    .unwrap();

    let a = original.side(ORIGINAL.into());
    let b = ported.side(emitted.sv.clone());
    for slice in ["q", "req.payload.d", "io"] {
        let miter = emit_reg_equiv_miter(&a, &b, &map, Some(slice)).unwrap();
        for engine in ["z3", "cvc5"] {
            let prove = sby_run(slice, &miter.sv, &miter.top, "prove", 4, engine);
            let bmc = sby_run(slice, &miter.sv, &miter.top, "bmc", 8, engine);
            if prove == "SKIP" {
                println!("SKIP reg_manifest slice {slice}: sby absent");
                return;
            }
            assert_eq!(prove, "PASS", "slice {slice} prove {engine}");
            assert_eq!(bmc, "PASS", "slice {slice} bmc {engine}");
        }
    }
    // Mutant original (down increments) fails the auto map.
    let mutant = ORIGINAL.replace(
        "down_i ? (count_q - 9'd1) : (count_q + 9'd1)",
        "count_q + 9'd1",
    );
    assert_ne!(mutant, ORIGINAL);
    let a = original.side(mutant);
    let miter = emit_reg_equiv_miter(&a, &b, &map, Some("q")).unwrap();
    let bmc = sby_run("mutant", &miter.sv, &miter.top, "bmc", 8, "z3");
    if bmc == "SKIP" {
        println!("SKIP reg_manifest mutant: sby absent");
        return;
    }
    assert_eq!(bmc, "FAIL", "mutant original must fail the auto-mapped q slice");
}

// ---------- hierarchy instance-path pairing ----------

/// Hand-written two-stage original for BufferValidReadyCL
/// (LiteX Buffer(pipe_valid, pipe_ready) form): a
/// PipeValid slot feeding a PipeReady skid slot, forward
/// sequenced before producer/consumer so ready is
/// state-only. Registers live in two stage instances.
const ORIGINAL_BUFFER: &str = r#"
module orig_buffer_stage (
    input logic clk,
    input logic rst,
    input logic load,
    input logic clear,
    input logic [63:0] load_data,
    output logic valid_o,
    output logic [63:0] data_o
);
    logic valid_q;
    logic [63:0] payload_q;
    always_ff @(posedge clk or posedge rst) begin
        if (rst) begin
            valid_q <= 1'b0;
        end else if (load) begin
            valid_q <= 1'b1;
            payload_q <= load_data;
        end else if (clear) begin
            valid_q <= 1'b0;
        end
    end
    assign valid_o = valid_q;
    assign data_o = payload_q;
endmodule

module orig_buffer (
    input logic clk,
    input logic rst,
    input logic enq_valid,
    output logic enq_ready,
    input logic [63:0] enq_data,
    input logic deq_valid,
    output logic deq_ready,
    output logic [63:0] deq_data,
    input logic peek_valid,
    output logic peek_ready,
    output logic [63:0] peek_data,
    input logic pv_peek_valid,
    output logic pv_peek_ready,
    output logic [63:0] pv_peek_data
);
    logic a_valid;
    logic b_valid;
    logic [63:0] a_data;
    logic [63:0] b_data;
    wire forward = a_valid && !b_valid;
    assign enq_ready = !(a_valid && b_valid);
    assign deq_ready = a_valid || b_valid;
    wire deq_fire = deq_valid && deq_ready;
    assign deq_data = deq_fire ? (b_valid ? b_data : a_data) : 64'b0;
    assign peek_ready = a_valid || b_valid;
    assign peek_data = (peek_valid && peek_ready) ? (b_valid ? b_data : a_data) : 64'b0;
    assign pv_peek_ready = a_valid;
    assign pv_peek_data = (pv_peek_valid && a_valid) ? a_data : 64'b0;
    orig_buffer_stage u_first (
        .clk(clk), .rst(rst),
        .load(enq_valid && enq_ready), .clear(forward),
        .load_data(enq_data), .valid_o(a_valid), .data_o(a_data)
    );
    orig_buffer_stage u_second (
        .clk(clk), .rst(rst),
        .load(forward && !deq_fire), .clear(deq_fire && b_valid),
        .load_data(a_data), .valid_o(b_valid), .data_o(b_data)
    );
endmodule
"#;

const ORIGINAL_BUFFER_MANIFEST: &str = r#"{
  "schema": "ratchet.reg-manifest/2",
  "design": "orig_buffer",
  "module": "orig_buffer",
  "clock": "clk",
  "reset": "rst",
  "reset_active_low": false,
  "instances": [
    {"path": "u_first", "sv_path": "u_first", "module": "orig_buffer_stage", "component": ""},
    {"path": "u_second", "sv_path": "u_second", "module": "orig_buffer_stage", "component": ""}
  ],
  "registers": [
    {"origin": "pipe_valid.out.valid", "expr": "u_first.valid_q", "width": 1, "cond": null, "uninit": false},
    {"origin": "pipe_valid.out.payload", "expr": "u_first.payload_q", "width": 64, "cond": "pipe_valid.out.valid", "uninit": true},
    {"origin": "pipe_ready.out.valid", "expr": "u_second.valid_q", "width": 1, "cond": null, "uninit": false},
    {"origin": "pipe_ready.out.payload", "expr": "u_second.payload_q", "width": 64, "cond": "pipe_ready.out.valid", "uninit": true}
  ],
  "exclusions": [],
  "excluded_origins": []
}
"#;

fn buffer_template() -> RegEquivMap {
    let outs = [
        ("enq_ready", 1),
        ("deq_ready", 1),
        ("deq_data", 64),
        ("peek_ready", 1),
        ("peek_data", 64),
        ("pv_peek_ready", 1),
        ("pv_peek_data", 64),
    ];
    let mut wires = Vec::new();
    for (n, w) in outs {
        wires.push((format!("a_{n}"), w));
        wires.push((format!("b_{n}"), w));
    }
    RegEquivMap {
        inputs: vec![
            ("enq_valid".into(), 1),
            ("deq_valid".into(), 1),
            ("peek_valid".into(), 1),
            ("pv_peek_valid".into(), 1),
            ("data".into(), 64),
        ],
        wires,
        a_conns: vec![
            ("enq_valid".into(), "enq_valid".into()),
            ("enq_ready".into(), "a_enq_ready".into()),
            ("enq_data".into(), "data".into()),
            ("deq_valid".into(), "deq_valid".into()),
            ("deq_ready".into(), "a_deq_ready".into()),
            ("deq_data".into(), "a_deq_data".into()),
            ("peek_valid".into(), "peek_valid".into()),
            ("peek_ready".into(), "a_peek_ready".into()),
            ("peek_data".into(), "a_peek_data".into()),
            ("pv_peek_valid".into(), "pv_peek_valid".into()),
            ("pv_peek_ready".into(), "a_pv_peek_ready".into()),
            ("pv_peek_data".into(), "a_pv_peek_data".into()),
        ],
        b_conns: vec![
            ("enq_valid".into(), "enq_valid".into()),
            ("enq_ready".into(), "b_enq_ready".into()),
            ("enq_arg".into(), "data".into()),
            ("deq_valid".into(), "deq_valid".into()),
            ("deq_ready".into(), "b_deq_ready".into()),
            ("deq_ret".into(), "b_deq_data".into()),
            ("peek_valid".into(), "peek_valid".into()),
            ("peek_ready".into(), "b_peek_ready".into()),
            ("peek_ret".into(), "b_peek_data".into()),
            ("pipe_valid_peek_valid".into(), "pv_peek_valid".into()),
            ("pipe_valid_peek_ready".into(), "b_pv_peek_ready".into()),
            ("pipe_valid_peek_ret".into(), "b_pv_peek_data".into()),
        ],
        outputs: outs
            .iter()
            .map(|(n, w)| IoPair {
                origin: (*n).into(),
                a_expr: format!("a_{n}"),
                b_expr: format!("b_{n}"),
                width: *w,
            })
            .collect(),
        ..Default::default()
    }
}

#[test]
fn hierarchy_buffer_proven() {
    let emitted = emit_design_corpus("BufferValidReadyCL");
    let ported = RegManifest::from_emitted_design(&emitted).unwrap();
    // Instance-path origins and qualified expressions;
    // instances recorded (top core + both stages).
    let origins: Vec<&str> = ported.registers.iter().map(|r| r.origin.as_str()).collect();
    assert_eq!(
        origins,
        [
            "pipe_valid.out.valid",
            "pipe_valid.out.payload",
            "pipe_ready.out.valid",
            "pipe_ready.out.payload"
        ]
    );
    let payload = &ported.registers[1];
    assert_eq!(payload.expr, "pipe_valid.out_payload_q");
    assert_eq!(payload.cond.as_deref(), Some("pipe_valid.out.valid"));
    let inst_paths: Vec<&str> = ported.instances.iter().map(|i| i.sv_path.as_str()).collect();
    assert_eq!(inst_paths, ["core", "pipe_valid", "pipe_ready"]);
    assert_eq!(
        RegManifest::from_json(&ported.to_json()).unwrap(),
        ported
    );
    ported.check_census(&emitted.sv).unwrap();

    let original = RegManifest::from_json(ORIGINAL_BUFFER_MANIFEST).unwrap();
    original.check_census(ORIGINAL_BUFFER).unwrap();
    let map = map_from_manifests(&original, &ported, buffer_template()).unwrap();
    assert_eq!(map.registers.len(), 4);
    // Payload condition translated to the qualified
    // observation wire on each side.
    let payload = map
        .registers
        .iter()
        .find(|r| r.origin == "pipe_valid.out.payload")
        .unwrap();
    let cond = payload.cond.as_deref().unwrap();
    assert!(cond.contains("obs_a_h_u__first_valid__q"), "{cond}");
    assert!(cond.contains("obs_b_h_pipe__valid_out__valid__q"), "{cond}");
    let slices = [
        "pipe_valid.out.valid",
        "pipe_valid.out.payload",
        "pipe_ready.out.valid",
        "pipe_ready.out.payload",
        "io",
    ];
    check_slice_coverage(&map, &slices).unwrap();

    let a = original.side(ORIGINAL_BUFFER.into());
    let b = ported.side(emitted.sv.clone());
    for slice in slices {
        let miter = emit_reg_equiv_miter(&a, &b, &map, Some(slice)).unwrap();
        // Observation ports threaded through the hierarchy,
        // no hierarchical references in the miter.
        assert!(miter.sv.contains("__reg_equiv_obs_pipe__valid_out__valid__q"));
        assert!(!miter.sv.contains("u_a.pipe_valid"), "hierarchical ref");
        for engine in ["z3", "cvc5"] {
            let prove = sby_run(&format!("hier-{slice}"), &miter.sv, &miter.top, "prove", 4, engine);
            let bmc = sby_run(&format!("hier-{slice}"), &miter.sv, &miter.top, "bmc", 8, engine);
            if prove == "SKIP" {
                println!("SKIP hierarchy_buffer slice {slice}: sby absent");
                return;
            }
            assert_eq!(prove, "PASS", "slice {slice} prove {engine}");
            assert_eq!(bmc, "PASS", "slice {slice} bmc {engine}");
        }
    }
    // Mutant original (forward ignores the skid slot)
    // fails the auto-mapped hierarchy slices.
    let mutant = ORIGINAL_BUFFER.replace(
        "wire forward = a_valid && !b_valid;",
        "wire forward = a_valid;",
    );
    assert_ne!(mutant, ORIGINAL_BUFFER);
    let a = original.side(mutant);
    let miter = emit_reg_equiv_miter(&a, &b, &map, Some("pipe_ready.out.payload")).unwrap();
    let bmc = sby_run("hier-mutant", &miter.sv, &miter.top, "bmc", 8, "z3");
    if bmc == "SKIP" {
        println!("SKIP hierarchy_buffer mutant: sby absent");
        return;
    }
    assert_eq!(bmc, "FAIL", "mutant original must fail the hierarchy payload slice");
}

#[test]
fn hierarchy_drift_and_refusals() {
    let emitted = emit_design_corpus("BufferValidReadyCL");
    let ported = RegManifest::from_emitted_design(&emitted).unwrap();
    // Renamed instance in regenerated SV: stale manifest
    // refuses, naming the instance.
    let renamed = emitted.sv.replace("PipeValidCL pipe_valid (", "PipeValidCL pipe_valid_x (");
    assert_ne!(renamed, emitted.sv);
    let err = ported.check_census(&renamed).unwrap_err();
    assert!(err.contains("pipe_valid"), "{err}");
    // Module swap at an instance refuses.
    let swapped = emitted.sv.replace("PipeReadyCL pipe_ready (", "PipeValidCL pipe_ready (");
    let err = ported.check_census(&swapped).unwrap_err();
    assert!(err.contains("pipe_ready"), "{err}");
    // Dropped annotation: child register uncovered.
    let mut m = ported.clone();
    m.registers.retain(|r| r.origin != "pipe_ready.out.valid");
    let err = m.check_census(&emitted.sv).unwrap_err();
    assert!(err.contains("pipe_ready.out_valid_q"), "{err}");
    // expose_versions emission refuses by name.
    let entry = STDLIB_CORPUS
        .iter()
        .find(|e| e.name == "BufferValidReadyCL")
        .unwrap();
    let sources: Vec<SourceFile> = stdlib_sources(entry.file)
        .into_iter()
        .enumerate()
        .map(|(i, t)| SourceFile::new(&format!("src{i}.rs"), t))
        .collect();
    let mut design = DesignConfig::new("BufferValidReadyCL").expose_versions();
    design.top = emit_config_for(&corpus_config("BufferValidReadyCL"));
    let exposed = emit_design(&sources, &design).unwrap();
    let err = RegManifest::from_emitted_design(&exposed).unwrap_err();
    assert!(err.contains("expose_versions"), "{err}");

    // Added register inside a child module of the
    // original: unmapped state refuses, qualified.
    let original = RegManifest::from_json(ORIGINAL_BUFFER_MANIFEST).unwrap();
    let added = ORIGINAL_BUFFER
        .replace("    logic valid_q;", "    logic valid_q;\n    logic extra_q;")
        .replace(
            "    assign valid_o = valid_q;",
            "    always_ff @(posedge clk) begin\n        extra_q <= load;\n    end\n    assign valid_o = valid_q;",
        );
    let err = original.check_census(&added).unwrap_err();
    assert!(err.contains("u_first.extra_q") && err.contains("unmapped"), "{err}");

    // Census refusals: unknown module, duplicate instance,
    // generate-region instantiation, recursive module.
    let err = census_design_registers(
        "module top (input logic clk); missing_mod u_x (.clk(clk)); endmodule",
        "top",
    )
    .unwrap_err();
    assert!(err.contains("missing_mod") && err.contains("not defined"), "{err}");
    let err = census_design_registers(
        "module leaf (input logic clk); logic q; always_ff @(posedge clk) begin q <= 1'b0; end endmodule\n\
         module top (input logic clk); leaf u (.clk(clk)); leaf u (.clk(clk)); endmodule",
        "top",
    )
    .unwrap_err();
    assert!(err.contains("duplicate instance"), "{err}");
    let err = census_design_registers(
        "module leaf (input logic clk); logic q; always_ff @(posedge clk) begin q <= 1'b0; end endmodule\n\
         module top (input logic clk); generate leaf u (.clk(clk)); endgenerate endmodule",
        "top",
    )
    .unwrap_err();
    assert!(err.contains("generate"), "{err}");
    let err = census_design_registers(
        "module top (input logic clk); top u (.clk(clk)); endmodule",
        "top",
    )
    .unwrap_err();
    assert!(err.contains("recursive"), "{err}");
}

/// Nested hierarchy with a repeated module (two `nest_mid`
/// instances, each holding a `nest_leaf`) against a flat
/// two-register design: instance paths thread through two
/// levels and the shared leaf module is rewritten once.
#[test]
fn hierarchy_nested_repeated_proven() {
    const NESTED: &str = r#"
module nest_leaf (
    input logic clk,
    input logic rst,
    input logic en,
    output logic [7:0] q_o
);
    logic [7:0] count_q;
    always_ff @(posedge clk or posedge rst) begin
        if (rst) begin
            count_q <= 8'b0;
        end else if (en) begin
            count_q <= count_q + 8'd1;
        end
    end
    assign q_o = count_q;
endmodule

module nest_mid (
    input logic clk,
    input logic rst,
    input logic en,
    output logic [7:0] q_o
);
    nest_leaf u_leaf (.clk(clk), .rst(rst), .en(en), .q_o(q_o));
endmodule

module nest_top (
    input logic clk,
    input logic rst,
    input logic en_l,
    input logic en_r,
    output logic [7:0] q_l,
    output logic [7:0] q_r
);
    nest_mid u_left (.clk(clk), .rst(rst), .en(en_l), .q_o(q_l));
    nest_mid u_right (.clk(clk), .rst(rst), .en(en_r), .q_o(q_r));
endmodule
"#;
    const FLAT: &str = r#"
module flat_pair (
    input logic clk,
    input logic rst,
    input logic en_l,
    input logic en_r,
    output logic [7:0] q_l,
    output logic [7:0] q_r
);
    logic [7:0] left_q;
    logic [7:0] right_q;
    always_ff @(posedge clk or posedge rst) begin
        if (rst) begin
            left_q <= 8'b0;
            right_q <= 8'b0;
        end else begin
            if (en_l) begin
                left_q <= left_q + 8'd1;
            end
            if (en_r) begin
                right_q <= right_q + 8'd1;
            end
        end
    end
    assign q_l = left_q;
    assign q_r = right_q;
endmodule
"#;
    let census = census_design_registers(NESTED, "nest_top").unwrap();
    let keys: Vec<&str> = census.keys().map(|k| k.as_str()).collect();
    assert_eq!(keys, ["u_left.u_leaf.count_q", "u_right.u_leaf.count_q"]);
    assert_eq!(
        census_design_instances(NESTED, "nest_top").unwrap(),
        [
            ("u_left".to_string(), "nest_mid".to_string()),
            ("u_left.u_leaf".to_string(), "nest_leaf".to_string()),
            ("u_right".to_string(), "nest_mid".to_string()),
            ("u_right.u_leaf".to_string(), "nest_leaf".to_string()),
        ]
    );
    let map = RegEquivMap {
        inputs: vec![("en_l".into(), 1), ("en_r".into(), 1)],
        wires: vec![
            ("a_q_l".into(), 8),
            ("a_q_r".into(), 8),
            ("b_q_l".into(), 8),
            ("b_q_r".into(), 8),
        ],
        a_conns: vec![
            ("en_l".into(), "en_l".into()),
            ("en_r".into(), "en_r".into()),
            ("q_l".into(), "a_q_l".into()),
            ("q_r".into(), "a_q_r".into()),
        ],
        b_conns: vec![
            ("en_l".into(), "en_l".into()),
            ("en_r".into(), "en_r".into()),
            ("q_l".into(), "b_q_l".into()),
            ("q_r".into(), "b_q_r".into()),
        ],
        registers: vec![
            RegPair::new("left", "u_left.u_leaf.count_q", "left_q", 8),
            RegPair::new("right", "u_right.u_leaf.count_q", "right_q", 8),
        ],
        outputs: vec![
            IoPair {
                origin: "q_l".into(),
                a_expr: "a_q_l".into(),
                b_expr: "b_q_l".into(),
                width: 8,
            },
            IoPair {
                origin: "q_r".into(),
                a_expr: "a_q_r".into(),
                b_expr: "b_q_r".into(),
                width: 8,
            },
        ],
        ..Default::default()
    };
    check_slice_coverage(&map, &["left", "right", "io"]).unwrap();
    let a = RegEquivSide {
        module: "nest_top".into(),
        sv: NESTED.into(),
        clock_port: "clk".into(),
        reset_port: "rst".into(),
        reset_active_low: false,
    };
    let b = RegEquivSide {
        module: "flat_pair".into(),
        sv: FLAT.into(),
        clock_port: "clk".into(),
        reset_port: "rst".into(),
        reset_active_low: false,
    };
    for slice in ["left", "right", "io"] {
        let miter = emit_reg_equiv_miter(&a, &b, &map, Some(slice)).unwrap();
        assert!(miter.sv.contains("__reg_equiv_obs_u__left_u__leaf_count__q"));
        for engine in ["z3", "cvc5"] {
            let prove = sby_run(&format!("nest-{slice}"), &miter.sv, &miter.top, "prove", 4, engine);
            let bmc = sby_run(&format!("nest-{slice}"), &miter.sv, &miter.top, "bmc", 8, engine);
            if prove == "SKIP" {
                println!("SKIP hierarchy_nested slice {slice}: sby absent");
                return;
            }
            assert_eq!(prove, "PASS", "slice {slice} prove {engine}");
            assert_eq!(bmc, "PASS", "slice {slice} bmc {engine}");
        }
    }
    // Mutant flat design (right counter steps by two).
    let mutant = FLAT.replace("right_q <= right_q + 8'd1;", "right_q <= right_q + 8'd2;");
    let b = RegEquivSide { sv: mutant, ..b };
    let miter = emit_reg_equiv_miter(&a, &b, &map, Some("right")).unwrap();
    let bmc = sby_run("nest-mutant", &miter.sv, &miter.top, "bmc", 8, "z3");
    if bmc == "SKIP" {
        println!("SKIP hierarchy_nested mutant: sby absent");
        return;
    }
    assert_eq!(bmc, "FAIL", "mutant flat design must fail the right slice");
}

#[test]
fn hierarchy_positional_and_header_refusals() {
    // Positional connection lists thread observation ports
    // appended at the end of the child header.
    const POS: &str = r#"
module pos_leaf (
    input logic clk,
    input logic rst,
    input logic en,
    output logic [7:0] q_o
);
    logic [7:0] count_q;
    always_ff @(posedge clk or posedge rst) begin
        if (rst) begin
            count_q <= 8'b0;
        end else if (en) begin
            count_q <= count_q + 8'd1;
        end
    end
    assign q_o = count_q;
endmodule

module pos_top (
    input logic clk,
    input logic rst,
    input logic en,
    output logic [7:0] q_o
);
    pos_leaf u_leaf (clk, rst, en, q_o);
endmodule
"#;
    const FLAT: &str = r#"
module pos_flat (
    input logic clk,
    input logic rst,
    input logic en,
    output logic [7:0] q_o
);
    logic [7:0] count_q;
    always_ff @(posedge clk or posedge rst) begin
        if (rst) begin
            count_q <= 8'b0;
        end else if (en) begin
            count_q <= count_q + 8'd1;
        end
    end
    assign q_o = count_q;
endmodule
"#;
    let map = RegEquivMap {
        inputs: vec![("en".into(), 1)],
        wires: vec![("a_q".into(), 8), ("b_q".into(), 8)],
        a_conns: vec![("en".into(), "en".into()), ("q_o".into(), "a_q".into())],
        b_conns: vec![("en".into(), "en".into()), ("q_o".into(), "b_q".into())],
        registers: vec![RegPair::new("count", "u_leaf.count_q", "count_q", 8)],
        outputs: vec![IoPair {
            origin: "q_o".into(),
            a_expr: "a_q".into(),
            b_expr: "b_q".into(),
            width: 8,
        }],
        ..Default::default()
    };
    let a = RegEquivSide {
        module: "pos_top".into(),
        sv: POS.into(),
        clock_port: "clk".into(),
        reset_port: "rst".into(),
        reset_active_low: false,
    };
    let b = RegEquivSide {
        module: "pos_flat".into(),
        sv: FLAT.into(),
        clock_port: "clk".into(),
        reset_port: "rst".into(),
        reset_active_low: false,
    };
    let miter = emit_reg_equiv_miter(&a, &b, &map, Some("count")).unwrap();
    assert!(miter.sv.contains("pos_leaf u_leaf (clk, rst, en, q_o, __reg_equiv_obs_u__leaf_count__q)"));
    let bmc = sby_run("pos", &miter.sv, &miter.top, "bmc", 8, "z3");
    if bmc != "SKIP" {
        assert_eq!(bmc, "PASS");
    }
    // Empty connection list on a module with ports refuses.
    let empty = POS.replace("pos_leaf u_leaf (clk, rst, en, q_o);", "pos_leaf u_leaf ();");
    let a = RegEquivSide { sv: empty, ..a };
    let err = emit_reg_equiv_miter(&a, &b, &map, Some("count")).err().unwrap();
    assert!(err.contains("empty connection"), "{err}");
    // Non-ANSI header refuses at injection.
    let nonansi = FLAT.replace(
        "module pos_flat (\n    input logic clk,\n    input logic rst,\n    input logic en,\n    output logic [7:0] q_o\n);",
        "module pos_flat (clk, rst, en, q_o);\n    input logic clk;\n    input logic rst;\n    input logic en;\n    output logic [7:0] q_o;",
    );
    assert_ne!(nonansi, FLAT);
    let b2 = RegEquivSide { sv: nonansi, ..b };
    let a2 = RegEquivSide {
        module: "pos_top".into(),
        sv: POS.into(),
        clock_port: "clk".into(),
        reset_port: "rst".into(),
        reset_active_low: false,
    };
    let err = emit_reg_equiv_miter(&a2, &b2, &map, Some("count")).err().unwrap();
    assert!(err.contains("non-ANSI"), "{err}");
}

#[test]
fn hierarchy_hard_cases_compose() {
    // Hard-case expressions compose with hierarchy: a
    // memory inside a child instance pairs whole against
    // a flat packed register, and a concatenation of
    // qualified-path slices pairs against a whole register.
    const HIER: &str = r#"
module hm_leaf (
    input logic clk,
    input logic rst,
    input logic wr,
    input logic addr,
    input logic [7:0] wdata,
    output logic [7:0] q_o
);
    logic [7:0] mem [2];
    logic [7:0] count_q;
    always_ff @(posedge clk or posedge rst) begin
        if (rst) begin
            mem[0] <= 8'b0;
            mem[1] <= 8'b0;
            count_q <= 8'b0;
        end else begin
            if (wr) begin
                mem[addr] <= wdata;
            end
            count_q <= count_q + 8'd1;
        end
    end
    assign q_o = count_q;
endmodule

module hm_top (
    input logic clk,
    input logic rst,
    input logic wr,
    input logic addr,
    input logic [7:0] wdata,
    output logic [7:0] q_o
);
    hm_leaf u_leaf (.clk(clk), .rst(rst), .wr(wr), .addr(addr), .wdata(wdata), .q_o(q_o));
endmodule
"#;
    const FLAT: &str = r#"
module hm_flat (
    input logic clk,
    input logic rst,
    input logic wr,
    input logic addr,
    input logic [7:0] wdata,
    output logic [7:0] q_o
);
    logic [15:0] mem_q;
    logic [7:0] count_q;
    always_ff @(posedge clk or posedge rst) begin
        if (rst) begin
            mem_q <= 16'b0;
            count_q <= 8'b0;
        end else begin
            if (wr) begin
                if (addr) begin
                    mem_q[15:8] <= wdata;
                end else begin
                    mem_q[7:0] <= wdata;
                end
            end
            count_q <= count_q + 8'd1;
        end
    end
    assign q_o = count_q;
endmodule
"#;
    let census = census_design_registers(HIER, "hm_top").unwrap();
    assert_eq!(census.get("u_leaf.mem"), Some(&16));
    assert_eq!(census.get("u_leaf.count_q"), Some(&8));
    let map = RegEquivMap {
        inputs: vec![("wr".into(), 1), ("addr".into(), 1), ("wdata".into(), 8)],
        wires: vec![("a_q".into(), 8), ("b_q".into(), 8)],
        a_conns: vec![
            ("wr".into(), "wr".into()),
            ("addr".into(), "addr".into()),
            ("wdata".into(), "wdata".into()),
            ("q_o".into(), "a_q".into()),
        ],
        b_conns: vec![
            ("wr".into(), "wr".into()),
            ("addr".into(), "addr".into()),
            ("wdata".into(), "wdata".into()),
            ("q_o".into(), "b_q".into()),
        ],
        registers: vec![
            RegPair::new("mem", "u_leaf.mem", "mem_q", 16),
            RegPair::new(
                "count",
                "{u_leaf.count_q[7:4], u_leaf.count_q[3:0]}",
                "count_q",
                8,
            ),
        ],
        outputs: vec![IoPair {
            origin: "q_o".into(),
            a_expr: "a_q".into(),
            b_expr: "b_q".into(),
            width: 8,
        }],
        ..Default::default()
    };
    let a = RegEquivSide {
        module: "hm_top".into(),
        sv: HIER.into(),
        clock_port: "clk".into(),
        reset_port: "rst".into(),
        reset_active_low: false,
    };
    let b = RegEquivSide {
        module: "hm_flat".into(),
        sv: FLAT.into(),
        clock_port: "clk".into(),
        reset_port: "rst".into(),
        reset_active_low: false,
    };
    for slice in ["mem", "count", "io"] {
        let miter = emit_reg_equiv_miter(&a, &b, &map, Some(slice)).unwrap();
        for engine in ["z3", "cvc5"] {
            let bmc = sby_run(
                &format!("hm-{slice}"),
                &miter.sv,
                &miter.top,
                "bmc",
                8,
                engine,
            );
            if bmc != "SKIP" {
                assert_eq!(bmc, "PASS", "{slice} {engine}");
            }
        }
    }
}
