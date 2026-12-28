//! Register-mapped SV<->SV equivalence spike: the real
//! ported pair CounterCL (Ratchet stdlib, translated from
//! PULP common_cells `cc_counter`) against the original
//! cc_counter-form SV, internal registers mapped, per-
//! register slices discharged any-two-engines (z3+cvc5)
//! prove + BMC base, mutant FAIL control, census and
//! coverage refusals. Tool absence is skip-with-lines, or
//! failure under RATCHET_FORMAL_REQUIRE_TOOLS=1.

use ratchet_formal::corpus::*;
use ratchet_formal::reg_equiv::*;
use ratchet_formal::sv::{emit_config_for, run_tool_env, tool_gate};
use ratchet_sv::{emit, SourceFile};
use std::path::PathBuf;
use std::time::Duration;

/// Original cc_counter form (Width=8, transient overflow):
/// Width+1-bit accumulator, priority clear > load > enable,
/// async active-low reset. Semantics as documented in
/// ratchet-stdlib counters.rs (the port source).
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

fn ratchet_counter_sv() -> (String, String) {
    let entry = STDLIB_CORPUS
        .iter()
        .find(|e| e.name == "CounterCL")
        .unwrap();
    let sources: Vec<SourceFile> = stdlib_sources(entry.file)
        .into_iter()
        .enumerate()
        .map(|(i, t)| SourceFile::new(&format!("src{i}.rs"), t))
        .collect();
    let cfg = corpus_config("CounterCL");
    let e = emit(&sources, &emit_config_for(&cfg)).unwrap();
    (e.sv, e.module_name)
}

fn sides(original: &str) -> (RegEquivSide, RegEquivSide) {
    let (sv, module) = ratchet_counter_sv();
    (
        RegEquivSide {
            module: "cc_counter_orig".into(),
            sv: original.into(),
            clock_port: "clk_i".into(),
            reset_port: "rst_ni".into(),
            reset_active_low: true,
        },
        RegEquivSide {
            module,
            sv,
            clock_port: "clk".into(),
            reset_port: "rst".into(),
            reset_active_low: false,
        },
    )
}

fn counter_map() -> RegEquivMap {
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
        // step called every cycle (the interface mapping);
        // q/overflow queried every cycle.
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
        registers: vec![
            // Accumulator split: count low bits + extra bit.
            RegPair::new("q", "count_q[7:0]", "q_q", 8),
            RegPair::new("ext", "count_q[8]", "ext_q", 1),
            // Pending slot: consumed in COMMIT the cycle it
            // is set, so valid is 0 at every boundary and
            // payload equality is conditional on it.
            RegPair::new("req_valid", "1'b0", "req_valid_q", 1),
            RegPair::new("req_payload", "12'b0", "req_payload_q", 12)
                .cond("obs_b_req_valid_q"),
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
        exclude_a: vec![],
        io_phase: 0,
        exclude_b: vec![(
            "sticky_q".into(),
            "unselected overflow bit maintained regardless of STICKY=false; dead state, no original counterpart".into(),
        )],
    }
}

fn sby_run(tag: &str, sv: &str, top: &str, mode: &str, depth: u32, engine: &str) -> String {
    let Some(sby) = tool_gate("reg_equiv", "RATCHET_FORMAL_SBY", "sby") else {
        return "SKIP".into();
    };
    let dir: PathBuf = std::env::temp_dir().join(format!(
        "ratchet-reg-equiv-{tag}-{mode}-{engine}-{}",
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
fn reg_equiv_census_and_refusals() {
    let (a, b) = sides(ORIGINAL);
    let ca = census_registers(&a.sv, &a.module).unwrap();
    assert_eq!(ca.len(), 1);
    assert_eq!(ca["count_q"], 9);
    let cb = census_registers(&b.sv, &b.module).unwrap();
    assert_eq!(cb["q_q"], 8);
    assert_eq!(cb["ext_q"], 1);
    assert_eq!(cb["sticky_q"], 1);
    assert_eq!(cb["req_valid_q"], 1);
    assert_eq!(cb["req_payload_q"], 12);
    assert_eq!(cb.len(), 5, "{cb:?}");

    let map = counter_map();
    let full = emit_reg_equiv_miter(&a, &b, &map, None).unwrap();
    assert!(full.sv.contains("assert (map_q)"));
    assert!(full.sv.contains("assert (io_clause)"));
    let sliced = emit_reg_equiv_miter(&a, &b, &map, Some("q")).unwrap();
    assert!(sliced.sv.contains("assert (map_q)"));
    assert!(!sliced.sv.contains("assert (map_ext)"));
    assert!(!sliced.sv.contains("assert (io_clause)"));
    // Hypothesis identical in every slice.
    assert!(sliced.sv.contains("assume (map_ext)"));

    // Unmapped register refuses by name.
    let mut m = counter_map();
    m.registers.retain(|p| p.origin != "ext");
    let err = emit_reg_equiv_miter(&a, &b, &m, None).err().unwrap();
    assert!(err.contains("ext_q") || err.contains("count_q"), "{err}");
    // Reason-less exclusion refuses.
    let mut m = counter_map();
    m.exclude_b = vec![("sticky_q".into(), "  ".into())];
    let err = emit_reg_equiv_miter(&a, &b, &m, None).err().unwrap();
    assert!(err.contains("no reason"), "{err}");
    // Wrong slice width refuses.
    let mut m = counter_map();
    m.registers[0] = RegPair::new("q", "count_q[8:1]", "q_q", 8);
    let err = emit_reg_equiv_miter(&a, &b, &m, None).err().unwrap();
    assert!(err.contains("uncovered") || err.contains("overlap"), "{err}");
    // Unknown slice refuses.
    let err = emit_reg_equiv_miter(&a, &b, &map, Some("nope")).err().unwrap();
    assert!(err.contains("unknown"), "{err}");
    // Coverage gate: missing slice is an unproven hypothesis.
    check_slice_coverage(&map, &["q", "ext", "req_valid", "req_payload", "io"]).unwrap();
    let err = check_slice_coverage(&map, &["q", "ext", "io"]).err().unwrap();
    assert!(err.contains("req_valid"), "{err}");
}

#[test]
fn reg_equiv_counter_slices_proven() {
    let (a, b) = sides(ORIGINAL);
    let map = counter_map();
    let slices = ["q", "ext", "req_valid", "req_payload", "io"];
    check_slice_coverage(&map, &slices).unwrap();
    for slice in slices {
        let miter = emit_reg_equiv_miter(&a, &b, &map, Some(slice)).unwrap();
        let sv = &miter.sv;
        for engine in ["z3", "cvc5"] {
            let prove = sby_run(slice, sv, &miter.top, "prove", 4, engine);
            let bmc = sby_run(slice, sv, &miter.top, "bmc", 8, engine);
            if prove == "SKIP" {
                println!("SKIP reg_equiv slice {slice}: sby absent");
                return;
            }
            assert_eq!(prove, "PASS", "slice {slice} prove {engine}");
            assert_eq!(bmc, "PASS", "slice {slice} bmc {engine}");
        }
    }
}

#[test]
fn reg_equiv_mutant_fails() {
    // Mutant original: down steps increment instead.
    let mutant = ORIGINAL.replace(
        "down_i ? (count_q - 9'd1) : (count_q + 9'd1)",
        "count_q + 9'd1",
    );
    assert_ne!(mutant, ORIGINAL);
    let (a, b) = sides(&mutant);
    let map = counter_map();
    let miter = emit_reg_equiv_miter(&a, &b, &map, Some("q")).unwrap();
    let sv = &miter.sv;
    let bmc = sby_run("mutant", sv, &miter.top, "bmc", 8, "z3");
    if bmc == "SKIP" {
        println!("SKIP reg_equiv mutant: sby absent");
        return;
    }
    assert_eq!(bmc, "FAIL", "mutant original must fail the q slice");
}
