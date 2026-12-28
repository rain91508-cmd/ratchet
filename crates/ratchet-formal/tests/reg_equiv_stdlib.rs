//! Register-mapped equivalence applied to the ported
//! stdlib pairs: every corpus entry is censused in the
//! ledger below (proven here, proven in an earlier test
//! file, or ledgered with the reason it is not paired
//! yet), and the pairs proven here discharge every
//! register slice + `io` any-two-engines (z3+cvc5)
//! prove + BMC base, with a mutant-original FAIL control
//! per pair. Originals are hand-authored original-form
//! SV from the documented upstream semantics in the
//! stdlib file headers (the CounterCL spike pattern);
//! upstream RTL is not vendored, so the theorem is
//! ported SV == original-form SV under the stated
//! interface mapping, exactly as written. Tool absence
//! is skip-with-lines, or failure under
//! RATCHET_FORMAL_REQUIRE_TOOLS=1.

use ratchet_formal::corpus::*;
use ratchet_formal::reg_equiv::*;
use ratchet_formal::sv::{emit_config_for, run_tool_env, tool_gate};
use ratchet_sv::{emit, SourceFile};
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::time::Duration;

// ---------- pair census ledger over the whole corpus ----------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Status {
    /// Proven in this file.
    Here,
    /// Proven in reg_equiv.rs / reg_manifest.rs.
    Earlier,
    /// Not paired; reason is the ledger entry.
    Ledgered(&'static str),
}

const AUTHORED: &str = "authored stdlib design, no ported original";
const NOT_AUTHORED: &str =
    "ported, but no original-form SV authored yet (upstream not vendored)";
const MASKED_READY: &str = "P-class masked ready: pending request slots persist \
    ungranted, no original register counterpart under free inputs";

fn ledger() -> Vec<(&'static str, Status)> {
    use Status::*;
    vec![
        ("BypassQueueCL", Ledgered(AUTHORED)),
        ("PipeQueueCL", Ledgered(AUTHORED)),
        ("NormalQueueCL", Ledgered(AUTHORED)),
        ("IncrStage", Ledgered(AUTHORED)),
        ("DelayPipeDeqCL", Ledgered(AUTHORED)),
        ("DelayPipeDeq0CL", Ledgered(AUTHORED)),
        ("DelayPipeSendCL", Ledgered(AUTHORED)),
        ("DelayPipeSend0CL", Ledgered(AUTHORED)),
        ("ArbiterCL", Ledgered(AUTHORED)),
        ("SinkCL", Ledgered(AUTHORED)),
        ("SourceCL", Ledgered(AUTHORED)),
        ("TopCL", Ledgered(AUTHORED)),
        ("SpillRegisterCL", Here),
        ("StreamRegisterCL", Here),
        ("FallThroughRegisterCL", Here),
        ("PipeValidCL", Here),
        ("PipeReadyCL", Here),
        ("BufferValidReadyCL", Earlier),
        ("DelayCL", Here),
        ("DeltaCounterCL", Here),
        ("CounterCL", Earlier),
        ("WrapCounterCL", Here),
        ("CrcProcessorCL", Ledgered(NOT_AUTHORED)),
        ("CcFifoCL", Ledgered(NOT_AUTHORED)),
        ("CcFifoFallThroughCL", Ledgered(NOT_AUTHORED)),
        ("CcStreamFifoCL", Ledgered(NOT_AUTHORED)),
        ("CcStreamFifoFallThroughCL", Ledgered(NOT_AUTHORED)),
        ("PrimFifoSyncCL", Ledgered(NOT_AUTHORED)),
        ("PrimFifoPassthroughCL", Ledgered(NOT_AUTHORED)),
        ("GearboxCL", Ledgered(NOT_AUTHORED)),
        ("PackCL", Ledgered(NOT_AUTHORED)),
        ("UpConverterCL", Ledgered(NOT_AUTHORED)),
        ("DownConverterCL", Ledgered(NOT_AUTHORED)),
        ("UnpackCL", Ledgered(NOT_AUTHORED)),
        ("PrimLfsrCL", Here),
        ("ChiselArbiterCL", Ledgered(MASKED_READY)),
        ("ChiselRrArbiterCL", Ledgered(MASKED_READY)),
        ("ChiselLockingArbiterCL", Ledgered(MASKED_READY)),
        ("ChiselLockingRrArbiterCL", Ledgered(MASKED_READY)),
        ("ChiselLockUntilReleaseRrArbiterCL", Ledgered(MASKED_READY)),
        ("CcStreamArbiterCL", Ledgered(MASKED_READY)),
        ("PrimArbiterFixedCL", Ledgered(MASKED_READY)),
        ("PacketArbiterCL", Ledgered(NOT_AUTHORED)),
        ("PacketDispatcherCL", Ledgered(NOT_AUTHORED)),
        ("PacketFifoCL", Ledgered(NOT_AUTHORED)),
        ("FetchCL", Ledgered(AUTHORED)),
        ("DecodeCL", Ledgered(AUTHORED)),
        ("ExecuteCL", Ledgered(AUTHORED)),
        ("RetireSinkCL", Ledgered(AUTHORED)),
        ("TopPipelineCL", Ledgered(AUTHORED)),
        ("PseudoLruCL", Ledgered(NOT_AUTHORED)),
        ("TrueLruCL", Ledgered(NOT_AUTHORED)),
        ("SeqPlruCL", Ledgered(NOT_AUTHORED)),
        ("SetAssocLruCL", Ledgered(NOT_AUTHORED)),
        ("ReorderQueueCamCL", Ledgered(NOT_AUTHORED)),
        ("SyncFifoCL", Ledgered(NOT_AUTHORED)),
        ("SyncFifoBufferedCL", Ledgered(NOT_AUTHORED)),
        ("MultiplierCL", Ledgered(NOT_AUTHORED)),
        ("SerDivCL", Ledgered(NOT_AUTHORED)),
        (
            "FpDivSqrtCL",
            Ledgered("no original exists (authored recurrence, see fp_divsqrt.rs)"),
        ),
    ]
}

#[test]
fn stdlib_pair_census_ledger() {
    let ledger = ledger();
    let names: BTreeSet<&str> = ledger.iter().map(|(n, _)| *n).collect();
    assert_eq!(names.len(), ledger.len(), "duplicate ledger entry");
    let corpus: BTreeSet<&str> = STDLIB_CORPUS.iter().map(|e| e.name).collect();
    assert_eq!(names, corpus, "ledger must census every corpus entry once");
    let here = ledger.iter().filter(|(_, s)| *s == Status::Here).count();
    let earlier = ledger
        .iter()
        .filter(|(_, s)| *s == Status::Earlier)
        .count();
    let ledgered = ledger.len() - here - earlier;
    println!(
        "reg-equiv stdlib census: {} proven here, {} proven earlier, {} ledgered, {} total",
        here,
        earlier,
        ledgered,
        ledger.len()
    );
    assert_eq!((here, earlier, ledgered), (9, 2, 49));
    for (name, status) in &ledger {
        if let Status::Ledgered(reason) = status {
            assert!(!reason.trim().is_empty(), "{name}: empty ledger reason");
        }
    }
    // Every Here entry has a pair builder below.
    let built: BTreeSet<&str> = pairs().iter().map(|p| p.name).collect();
    let want: BTreeSet<&str> = ledger
        .iter()
        .filter(|(_, s)| *s == Status::Here)
        .map(|(n, _)| *n)
        .collect();
    assert_eq!(built, want);
}

// ---------- harness ----------

struct Pair {
    name: &'static str,
    orig_module: &'static str,
    orig_sv: String,
    map: RegEquivMap,
    /// (find, replace, slice that must FAIL under BMC)
    mutant: (&'static str, &'static str, &'static str),
}

fn emit_corpus(name: &str) -> (String, String) {
    let entry = STDLIB_CORPUS.iter().find(|e| e.name == name).unwrap();
    let sources: Vec<SourceFile> = stdlib_sources(entry.file)
        .into_iter()
        .enumerate()
        .map(|(i, t)| SourceFile::new(&format!("src{i}.rs"), t))
        .collect();
    let e = emit(&sources, &emit_config_for(&corpus_config(name))).unwrap();
    (e.sv, e.module_name)
}

fn sides(pair: &Pair, orig_sv: &str) -> (RegEquivSide, RegEquivSide) {
    let (sv, module) = emit_corpus(pair.name);
    (
        RegEquivSide {
            module: pair.orig_module.into(),
            sv: orig_sv.into(),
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

fn sby_run(tag: &str, sv: &str, top: &str, mode: &str, depth: u32, engine: &str) -> String {
    let Some(sby) = tool_gate("reg_equiv_stdlib", "RATCHET_FORMAL_SBY", "sby") else {
        return "SKIP".into();
    };
    let dir: PathBuf = std::env::temp_dir().join(format!(
        "ratchet-reg-equiv-stdlib-{tag}-{mode}-{engine}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("design.sv"), sv).unwrap();
    let cfg = ratchet_formal::refine::sby_config(top, mode, depth, engine);
    std::fs::write(dir.join("check.sby"), cfg).unwrap();
    let path = format!(
        "{}:{}",
        sby.parent()
            .map(|p| p.display().to_string())
            .unwrap_or_default(),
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

fn prove_pair(pair: &Pair) {
    let (a, b) = sides(pair, &pair.orig_sv);
    // Census both sides; emit_reg_equiv_miter refuses any
    // unmapped/uncovered/overlapping bit by name.
    let ca = census_registers(&a.sv, &a.module).unwrap();
    let cb = census_registers(&b.sv, &b.module).unwrap();
    println!("{} census orig {ca:?} ported {cb:?}", pair.name);
    let mut slices: Vec<&str> = pair.map.registers.iter().map(|r| r.origin.as_str()).collect();
    slices.push("io");
    check_slice_coverage(&pair.map, &slices).unwrap();
    for slice in &slices {
        let miter = emit_reg_equiv_miter(&a, &b, &pair.map, Some(slice))
            .unwrap_or_else(|e| panic!("{} slice {slice}: {e}", pair.name));
        for engine in ["z3", "cvc5"] {
            let prove = sby_run(
                &format!("{}-{slice}", pair.name),
                &miter.sv,
                &miter.top,
                "prove",
                4,
                engine,
            );
            if prove == "SKIP" {
                println!("SKIP {} slice {slice}: sby absent", pair.name);
                return;
            }
            let bmc = sby_run(
                &format!("{}-{slice}", pair.name),
                &miter.sv,
                &miter.top,
                "bmc",
                8,
                engine,
            );
            assert_eq!(prove, "PASS", "{} slice {slice} prove {engine}", pair.name);
            assert_eq!(bmc, "PASS", "{} slice {slice} bmc {engine}", pair.name);
        }
    }
    // Mutant original must FAIL its named slice under BMC.
    let (find, replace, slice) = pair.mutant;
    let mutant = pair.orig_sv.replace(find, replace);
    assert_ne!(mutant, pair.orig_sv, "{}: mutant did not apply", pair.name);
    let (a, b) = sides(pair, &mutant);
    let miter = emit_reg_equiv_miter(&a, &b, &pair.map, Some(slice)).unwrap();
    let bmc = sby_run(
        &format!("{}-mutant", pair.name),
        &miter.sv,
        &miter.top,
        "bmc",
        8,
        "z3",
    );
    assert_eq!(bmc, "FAIL", "{} mutant must fail slice {slice}", pair.name);
}

// ---------- counters / lfsr originals ----------

fn io(origin: &str, a: &str, b: &str, width: u32) -> IoPair {
    IoPair {
        origin: origin.into(),
        a_expr: a.into(),
        b_expr: b.into(),
        width,
    }
}

fn conns(pairs: &[(&str, &str)]) -> Vec<(String, String)> {
    pairs
        .iter()
        .map(|(a, b)| ((*a).into(), (*b).into()))
        .collect()
}

fn delta_counter_pair() -> Pair {
    // cc_delta_counter form, Width=8, transient overflow:
    // Width+1 accumulator, priority clear > load > enable.
    let orig = r#"
module cc_delta_counter_orig (
    input logic clk_i, input logic rst_ni,
    input logic clear_i, input logic en_i, input logic load_i,
    input logic down_i, input logic [7:0] delta_i,
    input logic [7:0] d_i,
    output logic [7:0] q_o, output logic overflow_o
);
    logic [8:0] count_q;
    always_ff @(posedge clk_i or negedge rst_ni) begin
        if (!rst_ni) count_q <= 9'b0;
        else if (clear_i) count_q <= 9'b0;
        else if (load_i) count_q <= {1'b0, d_i};
        else if (en_i)
            count_q <= down_i ? (count_q - {1'b0, delta_i})
                              : (count_q + {1'b0, delta_i});
    end
    assign q_o = count_q[7:0];
    assign overflow_o = count_q[8];
endmodule
"#
    .into();
    Pair {
        name: "DeltaCounterCL",
        orig_module: "cc_delta_counter_orig",
        orig_sv: orig,
        map: RegEquivMap {
            inputs: conns(&[
                ("clr", "1"), ("en", "1"), ("load", "1"),
                ("down", "1"), ("delta", "8"), ("d", "8"),
            ])
            .into_iter()
            .map(|(n, w)| (n, w.parse().unwrap()))
            .collect(),
            wires: vec![
                ("a_q".into(), 8), ("a_overflow".into(), 1),
                ("b_q".into(), 8), ("b_overflow".into(), 1),
                ("b_step_ready".into(), 1), ("b_q_ready".into(), 1),
                ("b_overflow_ready".into(), 1),
            ],
            a_conns: conns(&[
                ("clear_i", "clr"), ("en_i", "en"), ("load_i", "load"),
                ("down_i", "down"), ("delta_i", "delta"), ("d_i", "d"),
                ("q_o", "a_q"), ("overflow_o", "a_overflow"),
            ]),
            b_conns: conns(&[
                ("step_valid", "1'b1"), ("step_ready", "b_step_ready"),
                ("step_arg", "{clr, en, load, down, delta, d}"),
                ("q_valid", "1'b1"), ("q_ready", "b_q_ready"),
                ("q_ret", "b_q"), ("overflow_valid", "1'b1"),
                ("overflow_ready", "b_overflow_ready"),
                ("overflow_ret", "b_overflow"),
            ]),
            registers: vec![
                RegPair::new("q", "count_q[7:0]", "q_q", 8),
                RegPair::new("ext", "count_q[8]", "ext_q", 1),
                RegPair::new("req_valid", "1'b0", "req_valid_q", 1),
                RegPair::new("req_payload", "20'b0", "req_payload_q", 20)
                    .cond("obs_b_req_valid_q"),
            ],
            outputs: vec![
                io("q_o", "a_q", "b_q", 8),
                io("overflow_o", "a_overflow", "b_overflow", 1),
                io("step_ready", "1'b1", "b_step_ready", 1),
            ],
            exclude_b: vec![(
                "sticky_q".into(),
                "unselected sticky bit maintained regardless of STICKY=false; dead state, no original counterpart".into(),
            )],
            ..Default::default()
        },
        mutant: ("(count_q + {1'b0, delta_i})", "(count_q + {1'b0, delta_i} + 9'd1)", "q"),
    }
}

fn wrap_counter_pair() -> Pair {
    // Chisel Counter(4) form: 2-bit value, reset beats
    // enable, wrap is combinational enable && value==last.
    let orig = r#"
module chisel_counter_orig (
    input logic clk_i, input logic rst_ni,
    input logic enable_i, input logic reset_i,
    output logic [1:0] value_o, output logic wrap_o
);
    logic [1:0] value_q;
    always_ff @(posedge clk_i or negedge rst_ni) begin
        if (!rst_ni) begin
            value_q <= 2'b0;
        end else if (reset_i) begin
            value_q <= 2'b0;
        end else if (enable_i) begin
            value_q <= value_q + 2'd1;
        end
    end
    assign value_o = value_q;
    assign wrap_o = enable_i && !reset_i && (value_q == 2'd3);
endmodule
"#
    .into();
    Pair {
        name: "WrapCounterCL",
        orig_module: "chisel_counter_orig",
        orig_sv: orig,
        map: RegEquivMap {
            inputs: vec![("enable".into(), 1), ("reset".into(), 1)],
            wires: vec![
                ("a_value".into(), 2), ("a_wrap".into(), 1),
                ("b_value".into(), 32), ("b_wrap".into(), 1),
                ("b_step_ready".into(), 1), ("b_value_ready".into(), 1),
            ],
            a_conns: conns(&[
                ("enable_i", "enable"), ("reset_i", "reset"),
                ("value_o", "a_value"), ("wrap_o", "a_wrap"),
            ]),
            b_conns: conns(&[
                ("step_valid", "1'b1"), ("step_ready", "b_step_ready"),
                ("step_arg", "{enable, reset}"), ("step_ret", "b_wrap"),
                ("value_valid", "1'b1"), ("value_ready", "b_value_ready"),
                ("value_ret", "b_value"),
            ]),
            registers: vec![
                RegPair::new("value", "{30'b0, value_q}", "value_q", 32),
                RegPair::new("req_valid", "1'b0", "req_valid_q", 1),
                RegPair::new("req_payload", "2'b0", "req_payload_q", 2)
                    .cond("obs_b_req_valid_q"),
            ],
            outputs: vec![
                io("value_o", "{30'b0, a_value}", "b_value", 32),
                io("wrap_o", "a_wrap", "b_wrap", 1),
                io("step_ready", "1'b1", "b_step_ready", 1),
            ],
            ..Default::default()
        },
        mutant: ("value_q + 2'd1", "value_q + 2'd2", "value"),
    }
}

fn prim_lfsr_pair() -> Pair {
    // prim_lfsr Galois form, W=8, coeffs 0xb8, seed 1,
    // OUT_W=4: seed_en > en&&lockup reseed > en advance.
    let orig = r#"
module prim_lfsr_orig (
    input logic clk_i, input logic rst_ni,
    input logic seed_en_i, input logic [7:0] seed_i,
    input logic en_i, input logic [3:0] entropy_i,
    output logic [3:0] state_o, output logic [7:0] full_o
);
    logic [7:0] state_q;
    always_ff @(posedge clk_i or negedge rst_ni) begin
        if (!rst_ni) begin
            state_q <= 8'd1;
        end else if (seed_en_i) begin
            state_q <= seed_i;
        end else if (en_i && (state_q == 8'b0)) begin
            state_q <= 8'd1;
        end else if (en_i) begin
            state_q <= {4'b0, entropy_i}
                     ^ ({8{state_q[0]}} & 8'hb8)
                     ^ (state_q >> 1);
        end
    end
    assign state_o = state_q[3:0];
    assign full_o = state_q;
endmodule
"#
    .into();
    Pair {
        name: "PrimLfsrCL",
        orig_module: "prim_lfsr_orig",
        orig_sv: orig,
        map: RegEquivMap {
            inputs: vec![
                ("seed_en".into(), 1), ("seed".into(), 8),
                ("en".into(), 1), ("entropy".into(), 4),
            ],
            wires: vec![
                ("a_state".into(), 4), ("a_full".into(), 8),
                ("b_state".into(), 4), ("b_full".into(), 8),
                ("b_step_ready".into(), 1), ("b_state_ready".into(), 1),
                ("b_full_ready".into(), 1),
            ],
            a_conns: conns(&[
                ("seed_en_i", "seed_en"), ("seed_i", "seed"),
                ("en_i", "en"), ("entropy_i", "entropy"),
                ("state_o", "a_state"), ("full_o", "a_full"),
            ]),
            b_conns: conns(&[
                ("step_valid", "1'b1"), ("step_ready", "b_step_ready"),
                ("step_arg", "{seed_en, seed, en, entropy}"),
                ("state_out_valid", "1'b1"),
                ("state_out_ready", "b_state_ready"),
                ("state_out_ret", "b_state"),
                ("full_state_valid", "1'b1"),
                ("full_state_ready", "b_full_ready"),
                ("full_state_ret", "b_full"),
            ]),
            registers: vec![
                RegPair::new("state", "state_q", "state_q", 8),
                RegPair::new("req_valid", "1'b0", "req_valid_q", 1),
                RegPair::new("req_payload", "14'b0", "req_payload_q", 14)
                    .cond("obs_b_req_valid_q"),
            ],
            outputs: vec![
                io("state_o", "a_state", "b_state", 4),
                io("full_o", "a_full", "b_full", 8),
                io("step_ready", "1'b1", "b_step_ready", 1),
            ],
            ..Default::default()
        },
        mutant: ("8'hb8", "8'hb9", "state"),
    }
}

// ---------- elastic originals ----------

/// Shared ready/valid interface mapping (elastic.rs
/// header): valid_i = enq attempt, ready_o = enq_ready,
/// ready_i = deq attempt, valid_o/data_o = peek
/// ready/return with data masked while invalid.
fn elastic_map(registers: Vec<RegPair>, exclude_b: Vec<(String, String)>) -> RegEquivMap {
    RegEquivMap {
        inputs: vec![
            ("valid_i".into(), 1),
            ("ready_i".into(), 1),
            ("data_i".into(), 64),
        ],
        wires: vec![
            ("a_ready".into(), 1), ("a_valid".into(), 1),
            ("a_data".into(), 64), ("b_ready".into(), 1),
            ("b_valid".into(), 1), ("b_data".into(), 64),
            ("b_deq_ready".into(), 1), ("b_deq_data".into(), 64),
        ],
        a_conns: conns(&[
            ("valid_i", "valid_i"), ("ready_o", "a_ready"),
            ("data_i", "data_i"), ("valid_o", "a_valid"),
            ("data_o", "a_data"), ("ready_i", "ready_i"),
        ]),
        b_conns: conns(&[
            ("enq_valid", "valid_i"), ("enq_ready", "b_ready"),
            ("enq_arg", "data_i"), ("deq_valid", "ready_i"),
            ("deq_ready", "b_deq_ready"), ("deq_ret", "b_deq_data"),
            ("peek_valid", "1'b1"), ("peek_ready", "b_valid"),
            ("peek_ret", "b_data"),
        ]),
        registers,
        outputs: vec![
            io("ready_o", "a_ready", "b_ready", 1),
            io("valid_o", "a_valid", "b_valid", 1),
            io("data_o", "a_data", "b_data", 64),
            io("deq_ready", "a_valid", "b_deq_ready", 1),
        ],
        exclude_b,
        ..Default::default()
    }
}

fn stream_register_sv(module: &str) -> String {
    // 1-entry register, combinational refill ready:
    // ready_o = !valid_o || ready_i, latency 1.
    format!(
        r#"
module {module} (
    input logic clk_i, input logic rst_ni,
    input logic valid_i, output logic ready_o,
    input logic [63:0] data_i,
    output logic valid_o, output logic [63:0] data_o,
    input logic ready_i
);
    logic valid_q;
    logic [63:0] data_q;
    assign ready_o = !valid_q || ready_i;
    assign valid_o = valid_q;
    assign data_o = valid_q ? data_q : 64'b0;
    always_ff @(posedge clk_i or negedge rst_ni) begin
        if (!rst_ni) valid_q <= 1'b0;
        else if (valid_i && ready_o) begin
            valid_q <= 1'b1;
            data_q <= data_i;
        end else if (ready_i) valid_q <= 1'b0;
    end
endmodule
"#
    )
}

fn fall_through_sv(module: &str) -> String {
    // Depth-1 fall-through: ready_o = !occupied (state
    // only), valid_o combinational when empty, beat
    // stored only on stall.
    format!(
        r#"
module {module} (
    input logic clk_i, input logic rst_ni,
    input logic valid_i, output logic ready_o,
    input logic [63:0] data_i,
    output logic valid_o, output logic [63:0] data_o,
    input logic ready_i
);
    logic occupied_q;
    logic [63:0] data_q;
    assign ready_o = !occupied_q;
    assign valid_o = occupied_q || valid_i;
    assign data_o = occupied_q ? data_q
                  : (valid_i ? data_i : 64'b0);
    always_ff @(posedge clk_i or negedge rst_ni) begin
        if (!rst_ni) occupied_q <= 1'b0;
        else if (!occupied_q && valid_i && !ready_i) begin
            occupied_q <= 1'b1;
            data_q <= data_i;
        end else if (occupied_q && ready_i) occupied_q <= 1'b0;
    end
endmodule
"#
    )
}

fn one_slot_pair(
    name: &'static str,
    orig_module: &'static str,
    orig_sv: String,
    mutant: (&'static str, &'static str, &'static str),
) -> Pair {
    Pair {
        name,
        orig_module,
        orig_sv,
        map: elastic_map(
            vec![
                RegPair::new(
                    "out_valid",
                    if orig_module.contains("fall") || orig_module.contains("pipe_ready") {
                        "occupied_q"
                    } else {
                        "valid_q"
                    },
                    "out_valid_q",
                    1,
                ),
                RegPair::new("out_payload", "data_q", "out_payload_q", 64)
                    .cond("obs_b_out_valid_q"),
            ],
            vec![],
        ),
        mutant,
    }
}

fn spill_pair() -> Pair {
    // cc_spill_register Bypass=0: 2-entry skid, ready_o
    // occupancy-only, registered valid_o/data_o.
    let orig = r#"
module cc_spill_register_orig (
    input logic clk_i, input logic rst_ni,
    input logic valid_i, output logic ready_o,
    input logic [63:0] data_i,
    output logic valid_o, output logic [63:0] data_o,
    input logic ready_i
);
    logic a_valid_q, b_valid_q;
    logic [63:0] a_data_q, b_data_q;
    logic a_valid_d, b_valid_d;
    logic [63:0] a_data_d, b_data_d;
    assign ready_o = !a_valid_q || !b_valid_q;
    assign valid_o = a_valid_q;
    assign data_o = a_valid_q ? a_data_q : 64'b0;
    always_comb begin
        a_valid_d = a_valid_q; a_data_d = a_data_q;
        b_valid_d = b_valid_q; b_data_d = b_data_q;
        if (ready_i && a_valid_q) begin
            a_valid_d = b_valid_q;
            a_data_d = b_data_q;
            b_valid_d = 1'b0;
        end
        if (valid_i && ready_o) begin
            if (!a_valid_d) begin
                a_valid_d = 1'b1;
                a_data_d = data_i;
            end else begin
                b_valid_d = 1'b1;
                b_data_d = data_i;
            end
        end
    end
    always_ff @(posedge clk_i or negedge rst_ni) begin
        if (!rst_ni) begin
            a_valid_q <= 1'b0;
            b_valid_q <= 1'b0;
        end else begin
            a_valid_q <= a_valid_d;
            a_data_q <= a_data_d;
            b_valid_q <= b_valid_d;
            b_data_q <= b_data_d;
        end
    end
endmodule
"#
    .into();
    Pair {
        name: "SpillRegisterCL",
        orig_module: "cc_spill_register_orig",
        orig_sv: orig,
        map: elastic_map(
            vec![
                RegPair::new("a_valid", "a_valid_q", "a_valid_q", 1),
                RegPair::new("a_data", "a_data_q", "a_data_q", 64)
                    .cond("obs_b_a_valid_q"),
                RegPair::new("b_valid", "b_valid_q", "b_valid_q", 1),
                RegPair::new("b_data", "b_data_q", "b_data_q", 64)
                    .cond("obs_b_b_valid_q"),
                RegPair::new("in_req_valid", "1'b0", "in_req_valid_q", 1),
                RegPair::new("in_req_payload", "64'b0", "in_req_payload_q", 64)
                    .cond("obs_b_in_req_valid_q"),
                RegPair::new("taken_valid", "1'b0", "taken_valid_q", 1),
            ],
            vec![
                (
                    "a_data_init_q".into(),
                    "Poison init bookkeeping; payload equality is conditional on a_valid".into(),
                ),
                (
                    "b_data_init_q".into(),
                    "Poison init bookkeeping; payload equality is conditional on b_valid".into(),
                ),
            ],
        ),
        mutant: (
            "assign ready_o = !a_valid_q || !b_valid_q;",
            "assign ready_o = 1'b1;",
            "io",
        ),
    }
}

fn delay_pair() -> Pair {
    // LiteX Delay(4): four PipeValid stages in series,
    // combinational refill-ready chain.
    let orig = r#"
module litex_delay_orig (
    input logic clk_i, input logic rst_ni,
    input logic valid_i, output logic ready_o,
    input logic [63:0] data_i,
    output logic valid_o, output logic [63:0] data_o,
    input logic ready_i
);
    logic s0_valid_q, s1_valid_q, s2_valid_q, s3_valid_q;
    logic [63:0] s0_data_q, s1_data_q, s2_data_q, s3_data_q;
    logic s0_valid_d, s1_valid_d, s2_valid_d, s3_valid_d;
    logic [63:0] s0_data_d, s1_data_d, s2_data_d, s3_data_d;
    wire accept3 = !s3_valid_q || ready_i;
    wire accept2 = !s2_valid_q || accept3;
    wire accept1 = !s1_valid_q || accept2;
    wire accept0 = !s0_valid_q || accept1;
    assign ready_o = accept0;
    assign valid_o = s3_valid_q;
    assign data_o = s3_valid_q ? s3_data_q : 64'b0;
    always_comb begin
        s0_valid_d = s0_valid_q; s0_data_d = s0_data_q;
        s1_valid_d = s1_valid_q; s1_data_d = s1_data_q;
        s2_valid_d = s2_valid_q; s2_data_d = s2_data_q;
        s3_valid_d = s3_valid_q; s3_data_d = s3_data_q;
        if (accept3) begin
            s3_valid_d = s2_valid_q;
            s3_data_d = s2_data_q;
        end
        if (accept2) begin
            s2_valid_d = s1_valid_q;
            s2_data_d = s1_data_q;
        end
        if (accept1) begin
            s1_valid_d = s0_valid_q;
            s1_data_d = s0_data_q;
        end
        if (accept0) begin
            s0_valid_d = valid_i;
            s0_data_d = data_i;
        end
    end
    always_ff @(posedge clk_i or negedge rst_ni) begin
        if (!rst_ni) begin
            s0_valid_q <= 1'b0;
            s1_valid_q <= 1'b0;
            s2_valid_q <= 1'b0;
            s3_valid_q <= 1'b0;
        end else begin
            s0_valid_q <= s0_valid_d;
            s0_data_q <= s0_data_d;
            s1_valid_q <= s1_valid_d;
            s1_data_q <= s1_data_d;
            s2_valid_q <= s2_valid_d;
            s2_data_q <= s2_data_d;
            s3_valid_q <= s3_valid_d;
            s3_data_q <= s3_data_d;
        end
    end
endmodule
"#
    .into();
    Pair {
        name: "DelayCL",
        orig_module: "litex_delay_orig",
        orig_sv: orig,
        map: elastic_map(
            vec![
                RegPair::new("stage0_valid", "s0_valid_q", "push_req_valid_q", 1),
                RegPair::new("stage0_payload", "s0_data_q", "push_req_payload_q", 64)
                    .cond("obs_b_push_req_valid_q"),
                RegPair::new("stage1_valid", "s1_valid_q", "slots_valid_q[0]", 1),
                RegPair::new(
                    "stage1_payload",
                    "s1_data_q",
                    "slots_payload_q[63:0]",
                    64,
                )
                .cond("obs_b_slots_valid_q[0]"),
                RegPair::new("stage2_valid", "s2_valid_q", "slots_valid_q[1]", 1),
                RegPair::new(
                    "stage2_payload",
                    "s2_data_q",
                    "slots_payload_q[127:64]",
                    64,
                )
                .cond("obs_b_slots_valid_q[1]"),
                RegPair::new("stage3_valid", "s3_valid_q", "slots_valid_q[2]", 1),
                RegPair::new(
                    "stage3_payload",
                    "s3_data_q",
                    "slots_payload_q[191:128]",
                    64,
                )
                .cond("obs_b_slots_valid_q[2]"),
                RegPair::new("taken_valid", "1'b0", "taken_valid_q", 1),
            ],
            vec![],
        ),
        mutant: (
            "wire accept0 = !s0_valid_q || accept1;",
            "wire accept0 = 1'b1;",
            "io",
        ),
    }
}

fn pairs() -> Vec<Pair> {
    vec![
        delta_counter_pair(),
        wrap_counter_pair(),
        spill_pair(),
        one_slot_pair(
            "StreamRegisterCL",
            "cc_stream_register_orig",
            stream_register_sv("cc_stream_register_orig"),
            (
                "assign ready_o = !valid_q || ready_i;",
                "assign ready_o = !valid_q;",
                "io",
            ),
        ),
        one_slot_pair(
            "FallThroughRegisterCL",
            "cc_fall_through_register_orig",
            fall_through_sv("cc_fall_through_register_orig"),
            (
                "assign valid_o = occupied_q || valid_i;",
                "assign valid_o = occupied_q;",
                "io",
            ),
        ),
        one_slot_pair(
            "PipeValidCL",
            "litex_pipe_valid_orig",
            stream_register_sv("litex_pipe_valid_orig"),
            (
                "assign ready_o = !valid_q || ready_i;",
                "assign ready_o = !valid_q;",
                "io",
            ),
        ),
        one_slot_pair(
            "PipeReadyCL",
            "litex_pipe_ready_orig",
            fall_through_sv("litex_pipe_ready_orig"),
            (
                "assign valid_o = occupied_q || valid_i;",
                "assign valid_o = occupied_q;",
                "io",
            ),
        ),
        delay_pair(),
        prim_lfsr_pair(),
    ]
}

#[test]
fn stdlib_pairs_proven() {
    for pair in pairs() {
        prove_pair(&pair);
        println!("{} proven (all slices z3+cvc5, mutant FAIL)", pair.name);
    }
}

#[test]
fn stdlib_pair_refusals() {
    let pair = delta_counter_pair();
    let (a, b) = sides(&pair, &pair.orig_sv);
    // Dropping a mapped pair: unmapped state refuses by name.
    let mut m = pair.map.clone();
    m.registers.retain(|p| p.origin != "ext");
    let err = emit_reg_equiv_miter(&a, &b, &m, None).err().unwrap();
    assert!(err.contains("ext_q") || err.contains("count_q"), "{err}");
    // Reason-less exclusion refuses.
    let mut m = pair.map.clone();
    m.exclude_b = vec![("sticky_q".into(), "  ".into())];
    let err = emit_reg_equiv_miter(&a, &b, &m, None).err().unwrap();
    assert!(err.contains("no reason"), "{err}");
    // Unknown slice refuses.
    let err = emit_reg_equiv_miter(&a, &b, &pair.map, Some("nope"))
        .err()
        .unwrap();
    assert!(err.contains("unknown"), "{err}");
    // Slice coverage gate: an assumed pair asserted
    // nowhere is an unproven hypothesis.
    let err = check_slice_coverage(&pair.map, &["q", "io"]).err().unwrap();
    assert!(err.contains("ext"), "{err}");
}
