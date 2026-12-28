//! Register-mapped equivalence hard cases: split/merged
//! state (concatenation expressions both directions),
//! encoding relations (one-hot vs binary), retiming
//! phase offsets (register + io), and memories (banked
//! split, flattened observation, explicit init_assumed).
//! Each scenario proves per slice any-two-engines
//! (z3+cvc5) prove + BMC base, with a mutant FAIL
//! control and named refusals. Tool absence is
//! skip-with-lines, or failure under
//! RATCHET_FORMAL_REQUIRE_TOOLS=1.

use ratchet_formal::reg_equiv::*;
use ratchet_formal::sv::{run_tool_env, tool_gate};
use std::path::PathBuf;
use std::time::Duration;

fn side(module: &str, sv: &str) -> RegEquivSide {
    RegEquivSide {
        module: module.into(),
        sv: sv.into(),
        clock_port: "clk".into(),
        reset_port: "rst".into(),
        reset_active_low: false,
    }
}

fn sby_run(tag: &str, sv: &str, top: &str, mode: &str, depth: u32, engine: &str) -> String {
    let Some(sby) = tool_gate("reg_equiv_hard", "RATCHET_FORMAL_SBY", "sby") else {
        return "SKIP".into();
    };
    let dir: PathBuf = std::env::temp_dir().join(format!(
        "ratchet-reg-equiv-hard-{tag}-{mode}-{engine}-{}",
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

/// Prove + BMC every slice, both engines. Returns false
/// on tool skip (caller stops, skip-with-lines printed).
fn prove_slices(tag: &str, a: &RegEquivSide, b: &RegEquivSide, map: &RegEquivMap, slices: &[&str]) -> bool {
    prove_slices_depth(tag, a, b, map, slices, 8)
}

fn prove_slices_depth(tag: &str, a: &RegEquivSide, b: &RegEquivSide, map: &RegEquivMap, slices: &[&str], bmc_depth: u32) -> bool {
    check_slice_coverage(map, slices).unwrap();
    for slice in slices {
        let miter = emit_reg_equiv_miter(a, b, map, Some(slice)).unwrap();
        for engine in ["z3", "cvc5"] {
            let prove = sby_run(&format!("{tag}-{slice}"), &miter.sv, &miter.top, "prove", 4, engine);
            if prove == "SKIP" {
                println!("SKIP reg_equiv_hard {tag} slice {slice}: sby absent");
                return false;
            }
            assert_eq!(prove, "PASS", "{tag} slice {slice} prove {engine}");
            let bmc = sby_run(&format!("{tag}-{slice}"), &miter.sv, &miter.top, "bmc", bmc_depth, engine);
            assert_eq!(bmc, "PASS", "{tag} slice {slice} bmc {engine}");
        }
    }
    true
}

fn mutant_fails(tag: &str, a: &RegEquivSide, b: &RegEquivSide, map: &RegEquivMap, slice: &str) {
    let miter = emit_reg_equiv_miter(a, b, map, Some(slice)).unwrap();
    let bmc = sby_run(&format!("{tag}-mutant"), &miter.sv, &miter.top, "bmc", 8, "z3");
    if bmc == "SKIP" {
        println!("SKIP reg_equiv_hard {tag} mutant: sby absent");
        return;
    }
    assert_eq!(bmc, "FAIL", "{tag} mutant must fail slice {slice}");
}

// ------------------------------------------------------------------
// Split/merged: A holds a 9-bit accumulator whole and an
// 8-bit counter split; B holds the accumulator split and
// the counter whole. Both directions in one map.

const SPLIT_A: &str = r#"
module split_a (
    input logic clk, input logic rst, input logic en,
    input logic [3:0] d, output logic [7:0] q_o
);
    logic [8:0] acc_q;
    logic [3:0] part_hi_q;
    logic [3:0] part_lo_q;
    always_ff @(posedge clk or posedge rst) begin
        if (rst) begin
            acc_q <= 9'b0;
            part_hi_q <= 4'b0;
            part_lo_q <= 4'b0;
        end else if (en) begin
            acc_q <= acc_q + {5'b0, d};
            {part_hi_q, part_lo_q} <= {part_hi_q, part_lo_q} + {4'b0, d};
        end
    end
    assign q_o = acc_q[7:0];
endmodule
"#;

const SPLIT_B: &str = r#"
module split_b (
    input logic clk, input logic rst, input logic en,
    input logic [3:0] d, output logic [7:0] q_o
);
    logic hi_q;
    logic [7:0] lo_q;
    logic [7:0] whole_q;
    always_ff @(posedge clk or posedge rst) begin
        if (rst) begin
            hi_q <= 1'b0;
            lo_q <= 8'b0;
            whole_q <= 8'b0;
        end else if (en) begin
            {hi_q, lo_q} <= {hi_q, lo_q} + {5'b0, d};
            whole_q <= whole_q + {4'b0, d};
        end
    end
    assign q_o = lo_q;
endmodule
"#;

fn split_map() -> RegEquivMap {
    RegEquivMap {
        inputs: vec![("en".into(), 1), ("d".into(), 4)],
        wires: vec![("a_q".into(), 8), ("b_q".into(), 8)],
        a_conns: vec![
            ("en".into(), "en".into()),
            ("d".into(), "d".into()),
            ("q_o".into(), "a_q".into()),
        ],
        b_conns: vec![
            ("en".into(), "en".into()),
            ("d".into(), "d".into()),
            ("q_o".into(), "b_q".into()),
        ],
        registers: vec![
            // Merged a vs split b.
            RegPair::new("acc", "acc_q", "{hi_q, lo_q}", 9),
            // Split a vs merged b.
            RegPair::new("part", "{part_hi_q, part_lo_q}", "whole_q", 8),
        ],
        outputs: vec![IoPair {
            origin: "q_o".into(),
            a_expr: "a_q".into(),
            b_expr: "b_q".into(),
            width: 8,
        }],
        ..Default::default()
    }
}

#[test]
fn reg_equiv_split_merged() {
    let a = side("split_a", SPLIT_A);
    let b = side("split_b", SPLIT_B);
    let map = split_map();
    let full = emit_reg_equiv_miter(&a, &b, &map, None).unwrap();
    assert!(full.sv.contains("obs_b_hi_q, obs_b_lo_q"), "{}", full.sv);
    assert!(full.sv.contains("obs_a_part_hi_q, obs_a_part_lo_q"));
    if !prove_slices("split", &a, &b, &map, &["acc", "part", "io"]) {
        return;
    }
    // Mutant b: whole counter steps by d+1.
    let mutant = SPLIT_B.replace(
        "whole_q <= whole_q + {4'b0, d};",
        "whole_q <= whole_q + {4'b0, d} + 8'd1;",
    );
    assert_ne!(mutant, SPLIT_B);
    mutant_fails("split", &a, &side("split_b", &mutant), &map, "part");
}

// ------------------------------------------------------------------
// Encoding relation: binary state vs one-hot state.

const ENC_A: &str = r#"
module enc_a (
    input logic clk, input logic rst, input logic en,
    output logic idle_o
);
    logic [1:0] bin_q;
    always_ff @(posedge clk or posedge rst) begin
        if (rst) begin
            bin_q <= 2'b0;
        end else if (en) begin
            bin_q <= bin_q + 2'd1;
        end
    end
    assign idle_o = (bin_q == 2'b0);
endmodule
"#;

const ENC_B: &str = r#"
module enc_b (
    input logic clk, input logic rst, input logic en,
    output logic idle_o
);
    logic [3:0] onehot_q;
    always_ff @(posedge clk or posedge rst) begin
        if (rst) begin
            onehot_q <= 4'b0001;
        end else if (en) begin
            onehot_q <= {onehot_q[2:0], onehot_q[3]};
        end
    end
    assign idle_o = onehot_q[0];
endmodule
"#;

fn enc_map() -> RegEquivMap {
    RegEquivMap {
        inputs: vec![("en".into(), 1)],
        wires: vec![("a_idle".into(), 1), ("b_idle".into(), 1)],
        a_conns: vec![("en".into(), "en".into()), ("idle_o".into(), "a_idle".into())],
        b_conns: vec![("en".into(), "en".into()), ("idle_o".into(), "b_idle".into())],
        registers: vec![RegPair::new("state", "bin_q", "onehot_q", 2)
            .relation(4, "$b == (4'b0001 << $a)")],
        outputs: vec![IoPair {
            origin: "idle".into(),
            a_expr: "a_idle".into(),
            b_expr: "b_idle".into(),
            width: 1,
        }],
        ..Default::default()
    }
}

#[test]
fn reg_equiv_encoding_relation() {
    let a = side("enc_a", ENC_A);
    let b = side("enc_b", ENC_B);
    let map = enc_map();
    let full = emit_reg_equiv_miter(&a, &b, &map, None).unwrap();
    assert!(full.sv.contains("4'b0001 << (obs_a_bin_q)"), "{}", full.sv);
    assert!(
        full.notes.iter().any(|n| n.contains("relation pair `state`")),
        "{:?}",
        full.notes
    );
    if !prove_slices("enc", &a, &b, &map, &["state", "io"]) {
        return;
    }
    // Mutant b: rotates the wrong way (binary decrements).
    let mutant = ENC_B.replace(
        "onehot_q <= {onehot_q[2:0], onehot_q[3]};",
        "onehot_q <= {onehot_q[0], onehot_q[3:1]};",
    );
    assert_ne!(mutant, ENC_B);
    mutant_fails("enc", &a, &side("enc_b", &mutant), &map, "state");
}

// ------------------------------------------------------------------
// Retiming phase: b is a one-cycle-delayed pipeline of a.
// The stage register pairs at phase 0, the output
// register and the io slice at phase 1 (b lags a).

const PHASE_A: &str = r#"
module phase_a (
    input logic clk, input logic rst,
    input logic [7:0] d, output logic [7:0] q_o
);
    logic [7:0] q_q;
    always_ff @(posedge clk or posedge rst) begin
        if (rst) begin
            q_q <= 8'b0;
        end else begin
            q_q <= d;
        end
    end
    assign q_o = q_q;
endmodule
"#;

const PHASE_B: &str = r#"
module phase_b (
    input logic clk, input logic rst,
    input logic [7:0] d, output logic [7:0] q_o
);
    logic [7:0] stage_q;
    logic [7:0] q_q;
    always_ff @(posedge clk or posedge rst) begin
        if (rst) begin
            stage_q <= 8'b0;
            q_q <= 8'b0;
        end else begin
            stage_q <= d;
            q_q <= stage_q;
        end
    end
    assign q_o = q_q;
endmodule
"#;

fn phase_map() -> RegEquivMap {
    RegEquivMap {
        inputs: vec![("d".into(), 8)],
        wires: vec![("a_q".into(), 8), ("b_q".into(), 8)],
        a_conns: vec![("d".into(), "d".into()), ("q_o".into(), "a_q".into())],
        b_conns: vec![("d".into(), "d".into()), ("q_o".into(), "b_q".into())],
        registers: vec![
            RegPair::new("stage", "q_q", "stage_q", 8),
            // Same a register re-observed at phase 1.
            RegPair::new("q", "q_q", "q_q", 8).phase(1),
        ],
        outputs: vec![IoPair {
            origin: "q_o".into(),
            a_expr: "a_q".into(),
            b_expr: "b_q".into(),
            width: 8,
        }],
        io_phase: 1,
        ..Default::default()
    }
}

#[test]
fn reg_equiv_retiming_phase() {
    let a = side("phase_a", PHASE_A);
    let b = side("phase_b", PHASE_B);
    // a_q is re-observed by both pairs (stage at phase 0,
    // q at phase 1): census coverage is at-least-once.
    let map = phase_map();
    let full = emit_reg_equiv_miter(&a, &b, &map, None).unwrap();
    assert!(full.sv.contains("$past(obs_a_q_q, 1)"), "{}", full.sv);
    assert!(full.sv.contains("__reg_equiv_cycles <= 1"));
    assert!(
        full.notes.iter().any(|n| n.contains("phase pair `q`")),
        "{:?}",
        full.notes
    );
    if !prove_slices("phase", &a, &b, &map, &["stage", "q", "io"]) {
        return;
    }
    // Mutant b: output stage increments (delayed +1).
    let mutant = PHASE_B.replace("q_q <= stage_q;", "q_q <= stage_q + 8'd1;");
    assert_ne!(mutant, PHASE_B);
    mutant_fails("phase", &a, &side("phase_b", &mutant), &map, "q");
}

// ------------------------------------------------------------------
// Memories: a holds one 8x2 memory, b holds two 4x2
// banks. Flattened observation, bank concatenation,
// explicit init_assumed (memories are not reset).

const MEM_A: &str = r#"
module mem_a (
    input logic clk, input logic rst, input logic en,
    input logic [2:0] addr, input logic [1:0] wdata,
    output logic [1:0] rdata
);
    logic [1:0] mem [0:7];
    always_ff @(posedge clk) begin
        if (en) begin
            mem[addr] <= wdata;
        end
    end
    assign rdata = mem[addr];
endmodule
"#;

const MEM_B: &str = r#"
module mem_b (
    input logic clk, input logic rst, input logic en,
    input logic [2:0] addr, input logic [1:0] wdata,
    output logic [1:0] rdata
);
    logic [1:0] bank0 [0:3];
    logic [1:0] bank1 [0:3];
    always_ff @(posedge clk) begin
        if (en && !addr[2]) begin
            bank0[addr[1:0]] <= wdata;
        end
        if (en && addr[2]) begin
            bank1[addr[1:0]] <= wdata;
        end
    end
    assign rdata = addr[2] ? bank1[addr[1:0]] : bank0[addr[1:0]];
endmodule
"#;

fn mem_map() -> RegEquivMap {
    RegEquivMap {
        inputs: vec![("en".into(), 1), ("addr".into(), 3), ("wdata".into(), 2)],
        wires: vec![("a_rdata".into(), 2), ("b_rdata".into(), 2)],
        a_conns: vec![
            ("en".into(), "en".into()),
            ("addr".into(), "addr".into()),
            ("wdata".into(), "wdata".into()),
            ("rdata".into(), "a_rdata".into()),
        ],
        b_conns: vec![
            ("en".into(), "en".into()),
            ("addr".into(), "addr".into()),
            ("wdata".into(), "wdata".into()),
            ("rdata".into(), "b_rdata".into()),
        ],
        registers: vec![
            RegPair::new("mem", "mem", "{bank1, bank0}", 16).init_assumed()
        ],
        outputs: vec![IoPair {
            origin: "rdata".into(),
            a_expr: "a_rdata".into(),
            b_expr: "b_rdata".into(),
            width: 2,
        }],
        ..Default::default()
    }
}

#[test]
fn reg_equiv_memories_banked() {
    let a = side("mem_a", MEM_A);
    let b = side("mem_b", MEM_B);
    let ca = census_registers(&a.sv, &a.module).unwrap();
    assert_eq!(ca["mem"], 16, "{ca:?}");
    let cb = census_registers(&b.sv, &b.module).unwrap();
    assert_eq!(cb["bank0"], 8);
    assert_eq!(cb["bank1"], 8);
    let map = mem_map();
    let full = emit_reg_equiv_miter(&a, &b, &map, None).unwrap();
    // Flattened observation, highest index high.
    assert!(
        full.sv.contains(
            "assign __reg_equiv_obs_mem = {mem[7], mem[6], mem[5], mem[4], mem[3], mem[2], mem[1], mem[0]};"
        ),
        "{}",
        full.sv
    );
    assert!(
        full.notes.iter().any(|n| n.contains("init_assumed pair `mem`")),
        "{:?}",
        full.notes
    );
    if !prove_slices_depth("mem", &a, &b, &map, &["mem", "io"], 4) {
        return;
    }
    // Mutant b: bank1 writes wdata+1.
    let mutant = MEM_B.replace(
        "bank1[addr[1:0]] <= wdata;",
        "bank1[addr[1:0]] <= wdata + 2'd1;",
    );
    assert_ne!(mutant, MEM_B);
    mutant_fails("mem", &a, &side("mem_b", &mutant), &map, "mem");
}

// ------------------------------------------------------------------
// Refusals and manifest concatenation pairing.

#[test]
fn reg_equiv_hard_refusals() {
    let a = side("split_a", SPLIT_A);
    let b = side("split_b", SPLIT_B);

    // Concatenation width mismatch.
    let mut m = split_map();
    m.registers[0] = RegPair::new("acc", "acc_q", "{lo_q}", 9);
    let err = emit_reg_equiv_miter(&a, &b, &m, None).err().unwrap();
    assert!(err.contains("8 bits, pair width 9"), "{err}");

    // Unknown concatenation component.
    let mut m = split_map();
    m.registers[0] = RegPair::new("acc", "acc_q", "{hi_q, nope_q}", 9);
    let err = emit_reg_equiv_miter(&a, &b, &m, None).err().unwrap();
    assert!(err.contains("nope_q"), "{err}");

    // Re-observation across pairs emits (coverage is
    // at-least-once; slice coverage gates each pair).
    let mut m = split_map();
    m.registers.push(RegPair::new("again", "acc_q[7:0]", "lo_q", 8));
    emit_reg_equiv_miter(&a, &b, &m, None).unwrap();

    // Replication re-observation emits.
    let mut m = split_map();
    m.registers.push(RegPair::new("sign", "{4{acc_q[8]}}", "{4{hi_q}}", 4));
    let emitted = emit_reg_equiv_miter(&a, &b, &m, None).unwrap();
    assert!(emitted.sv.contains("{4{obs_a_acc_q[8]}}"), "{}", emitted.sv);

    // Negative phase: a lags b, $past on the b side.
    let pa0 = side("phase_a", PHASE_A);
    let pb0 = side("phase_b", PHASE_B);
    let mut m = phase_map();
    m.registers[1] = RegPair::new("q", "q_q", "q_q", 8).phase(-1);
    m.io_phase = -1;
    let emitted = emit_reg_equiv_miter(&pa0, &pb0, &m, None).unwrap();
    assert!(emitted.sv.contains("$past(obs_b_q_q, 1)"), "{}", emitted.sv);

    // Ascending memory range censuses at total width.
    let asc = side(
        "asc_mem",
        "module asc_mem (input logic clk, input logic rst);\n\
         logic [1:0] mem [7:0];\n\
         always_ff @(posedge clk) begin\n mem[0] <= 2'b0;\n end\nendmodule\n",
    );
    assert_eq!(census_registers(&asc.sv, &asc.module).unwrap()["mem"], 16);

    // Relation missing a placeholder / unknown placeholder.
    let ea = side("enc_a", ENC_A);
    let eb = side("enc_b", ENC_B);
    let mut m = enc_map();
    m.registers[0] = RegPair::new("state", "bin_q", "onehot_q", 2).relation(4, "$b != 4'b0");
    let err = emit_reg_equiv_miter(&ea, &eb, &m, None).err().unwrap();
    assert!(err.contains("both $a and $b"), "{err}");
    let mut m = enc_map();
    m.registers[0] =
        RegPair::new("state", "bin_q", "onehot_q", 2).relation(4, "$b == $c");
    let err = emit_reg_equiv_miter(&ea, &eb, &m, None).err().unwrap();
    assert!(err.contains("other than $a/$b"), "{err}");
    // Differing b width without a relation refuses.
    let mut m = enc_map();
    m.registers[0] = RegPair::new("state", "bin_q", "onehot_q", 2);
    m.registers[0].b_width = Some(4);
    let err = emit_reg_equiv_miter(&ea, &eb, &m, None).err().unwrap();
    assert!(err.contains("without a relation"), "{err}");

    // Phase out of bound.
    let pa = side("phase_a", PHASE_A);
    let pb = side("phase_b", PHASE_B);
    let mut m = phase_map();
    m.registers[1] = RegPair::new("q", "q_q", "q_q", 8).phase(9);
    let err = emit_reg_equiv_miter(&pa, &pb, &m, None).err().unwrap();
    assert!(err.contains("outside +-8"), "{err}");

    // Memory with no censused write refuses at census.
    let dead = side(
        "dead_mem",
        "module dead_mem (input logic clk, input logic rst);\n\
         logic [3:0] mem [0:7];\n\
         logic [3:0] q_q;\n\
         always_ff @(posedge clk) begin\n q_q <= mem[0];\n end\nendmodule\n",
    );
    let err = census_registers(&dead.sv, &dead.module).err().unwrap();
    assert!(err.contains("no statement-start nonblocking write"), "{err}");

    // Multi-dimensional array refuses.
    let multi = side(
        "multi_mem",
        "module multi_mem (input logic clk, input logic rst);\n\
         logic [3:0] mem [0:3][0:3];\n\
         always_ff @(posedge clk) begin\n mem[0][0] <= 4'b0;\n end\nendmodule\n",
    );
    let err = census_registers(&multi.sv, &multi.module).err().unwrap();
    assert!(err.contains("multi-dimensional"), "{err}");

    // Unmapped memory refuses (soundness hole named).
    let ma = side("mem_a", MEM_A);
    let mb = side("mem_b", MEM_B);
    let mut m = mem_map();
    m.registers = vec![RegPair::new("half", "mem[7:0]", "bank0", 8).init_assumed()];
    let err = emit_reg_equiv_miter(&ma, &mb, &m, None).err().unwrap();
    assert!(err.contains("uncovered") || err.contains("unmapped"), "{err}");

    // Manifest concatenation pairing: split annotation on
    // b pairs against merged annotation on a by origin.
    let ann = |origin: &str, expr: &str, width: u32| RegAnnotation {
        origin: origin.into(),
        expr: expr.into(),
        width,
        cond: None,
        uninit: false,
    };
    let manifest_a = RegManifest {
        design: "split_a".into(),
        module: "split_a".into(),
        clock: "clk".into(),
        reset: "rst".into(),
        reset_active_low: false,
        instances: vec![],
        registers: vec![
            ann("acc", "acc_q", 9),
            ann("part", "{part_hi_q, part_lo_q}", 8),
        ],
        exclusions: vec![],
        excluded_origins: vec![],
    };
    let manifest_b = RegManifest {
        design: "split_b".into(),
        module: "split_b".into(),
        clock: "clk".into(),
        reset: "rst".into(),
        reset_active_low: false,
        instances: vec![],
        registers: vec![
            ann("acc", "{hi_q, lo_q}", 9),
            ann("part", "whole_q", 8),
        ],
        exclusions: vec![],
        excluded_origins: vec![],
    };
    manifest_a.check_census(SPLIT_A).unwrap();
    manifest_b.check_census(SPLIT_B).unwrap();
    let mut template = split_map();
    template.registers = vec![];
    let map = map_from_manifests(&manifest_a, &manifest_b, template).unwrap();
    assert_eq!(map.registers.len(), 2);
    assert_eq!(map.registers[0].b_expr, "{hi_q, lo_q}");
    emit_reg_equiv_miter(&a, &b, &map, None).unwrap();
}
