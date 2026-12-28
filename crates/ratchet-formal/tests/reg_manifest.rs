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
//! Tool absence is skip-with-lines, or failure under
//! RATCHET_FORMAL_REQUIRE_TOOLS=1.

use ratchet_formal::corpus::*;
use ratchet_formal::reg_equiv::*;
use ratchet_formal::sv::{emit_config_for, run_tool_env, tool_gate};
use ratchet_sv::{emit, Emitted, SourceFile};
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
    // CI gate: every single-component corpus design's
    // auto-annotation must census exactly against its
    // emitted SV. Hierarchy designs refuse single-component
    // emit by name (manifest is per module; whole-design
    // pairing is the named boundary).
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
            }
        }
    }
    assert_eq!(gated, 57, "hierarchy: {hierarchy:?}");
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
    let err = RegManifest::from_json(&ORIGINAL_MANIFEST.replace("reg-manifest/1", "reg-manifest/2"))
        .unwrap_err();
    assert!(err.contains("schema"), "{err}");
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
