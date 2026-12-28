//! Unknowns sliced proving (2026-12-24): SM-style
//! decomposition applied to the tabled C1/C3 Unknowns
//! (arbiter family, ExecuteCL, CrcProcessorCL, SeqPlruCL,
//! SetAssocLruCL, GearboxCL, FpDivSqrtCL). Pair-required z3+cvc5 at the
//! original caps (C1 20 s/query, C3 60 s/engine); a timeout
//! is Unknown, tabled, never green. Decomposition:
//! per-obligation-class sliced safety, cone-of-influence
//! sliced BMC (`bmc_sliced`, optionally invariant-
//! strengthened), and per-group/per-clause sliced
//! refinement miters (`emit_miter_sliced`). Heavy legs
//! (known-Unknown oob/overflow cones, C3 group sweep) are
//! env-gated like the C3 sweep; verdicts are recorded in
//! docs/FORMAL_C1.md / FORMAL_C3.md addenda.

use ratchet_formal::corpus::*;
use ratchet_formal::smt::Expr;
use ratchet_formal::sv::{emit_config_for, run_tool_env, tool_gate};
use ratchet_formal::{
    solver_gate, Encoded, EngineConfig, EngineKind, SlicedProof, SolverConfig,
};
use ratchet_sv::{emit, emit_design, DesignConfig, PortGroup, SourceFile, VersionSignal};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::time::Duration;

fn corpus_enc(name: &str) -> (Encoded, &'static CorpusEntry) {
    let entry = STDLIB_CORPUS
        .iter()
        .find(|e| e.name == name)
        .unwrap_or_else(|| panic!("corpus entry {name}"));
    let enc = encode_corpus_entry(entry).unwrap_or_else(|e| panic!("encode {name}: {e}"));
    (enc, entry)
}

fn set_c1_cap() {
    if std::env::var("RATCHET_FORMAL_SOLVER_TIMEOUT_SECS").is_err() {
        std::env::set_var("RATCHET_FORMAL_SOLVER_TIMEOUT_SECS", "20");
    }
}

fn assert_unsat(what: &str, p: &SlicedProof) {
    println!("{what}: {}", p.summary());
    assert!(
        p.proven(),
        "{what} must be UNSAT both solvers: {}",
        p.summary()
    );
}

fn assert_sat(what: &str, p: &SlicedProof) {
    println!("{what}: {}", p.summary());
    assert!(
        p.result.0.is_sat() && p.result.1.is_sat(),
        "{what} must be SAT both solvers: {}",
        p.summary()
    );
}

fn class_expr<'a>(enc: &'a Encoded, class: &str) -> &'a Expr {
    &enc.ts
        .obligations
        .iter()
        .find(|(c, _)| c == class)
        .unwrap_or_else(|| panic!("{} obligation class {class}", enc.ts.name))
        .1
}

fn inv_of(enc: &Encoded) -> Expr {
    enc.ts.auto_invariant.clone().unwrap_or(Expr::Bool(true))
}

/// Differential gate: sliced BMC agrees with unsliced BMC
/// on a SAT shape and an UNSAT shape, both solvers.
#[test]
fn unknowns_bmc_sliced_differential() {
    if !solver_gate("unknowns_bmc_sliced_differential") {
        return;
    }
    set_c1_cap();
    for (name, expect_sat) in [("IncrStage", true), ("BypassQueueCL", false)] {
        let (enc, _) = corpus_enc(name);
        let bad = enc.ts.obligations_bad();
        let (z, c) = enc.ts.bmc(6, &bad);
        let sliced = enc.ts.bmc_sliced(6, &bad);
        println!(
            "{name} unsliced z3 sat={} cvc5 sat={}; sliced {}",
            z.is_sat(),
            c.is_sat(),
            sliced.summary()
        );
        assert_eq!(z.is_sat(), expect_sat, "{name} unsliced z3");
        assert_eq!(c.is_sat(), expect_sat, "{name} unsliced cvc5");
        if expect_sat {
            assert_sat(&format!("{name} sliced bmc"), &sliced);
        } else {
            assert_unsat(&format!("{name} sliced bmc"), &sliced);
        }
        assert!(
            sliced.assignments <= enc.ts.step.len() * 6,
            "{name} sliced assignments {} exceed unsliced step total",
            sliced.assignments
        );
    }
    // Negative control: planted bad (true) is SAT sliced;
    // planted unreachable bad (false) is UNSAT sliced.
    let (enc, _) = corpus_enc("BypassQueueCL");
    assert_sat("planted true bad", &enc.ts.bmc_sliced(6, &Expr::Bool(true)));
    assert_unsat(
        "planted false bad",
        &enc.ts.bmc_sliced(6, &Expr::Bool(false)),
    );
}

/// C1 sliced legs for the tabled Unknowns. ExecuteCL and
/// the LRU wrappers resolve from Unknown to per-class
/// verdicts; arbiter-family safety is UNSAT per class
/// (their C1 Unknown was BMC load sensitivity, not safety).
#[test]
fn unknowns_c1_sliced_legs() {
    if !solver_gate("unknowns_c1_sliced_legs") {
        return;
    }
    set_c1_cap();
    // ExecuteCL: caller-environment obligations reachable
    // within BMC-6, both solvers, per class (was BMC
    // Unknown). Slot-lifecycle unreachable.
    let (enc, _) = corpus_enc("ExecuteCL");
    let inv = inv_of(&enc);
    for class in ["assert", "div-zero", "oob", "overflow"] {
        let p = enc
            .ts
            .bmc_sliced_with_invariant(6, class_expr(&enc, class), &inv);
        assert_sat(&format!("ExecuteCL inv-bmc6[{class}]"), &p);
    }
    let p = enc
        .ts
        .bmc_sliced_with_invariant(6, class_expr(&enc, "slot-lifecycle"), &inv);
    assert_unsat("ExecuteCL inv-bmc6[slot-lifecycle]", &p);

    // SeqPlruCL / SetAssocLruCL: assert is the documented
    // caller precondition `set < SETS`, reachable sliced;
    // div-zero/slot-lifecycle unreachable. The oob cone
    // (whole helper unroll) remains Unknown, tabled in
    // the env-gated sweep below.
    for name in ["SeqPlruCL", "SetAssocLruCL"] {
        let (enc, _) = corpus_enc(name);
        let inv = inv_of(&enc);
        let p = enc
            .ts
            .bmc_sliced_with_invariant(6, class_expr(&enc, "assert"), &inv);
        assert_sat(&format!("{name} inv-bmc6[assert]"), &p);
        let p = enc
            .ts
            .bmc_sliced_with_invariant(6, class_expr(&enc, "slot-lifecycle"), &inv);
        assert_unsat(&format!("{name} inv-bmc6[slot-lifecycle]"), &p);
        if name == "SetAssocLruCL" {
            let p = enc
                .ts
                .bmc_sliced_with_invariant(6, class_expr(&enc, "div-zero"), &inv);
            assert_unsat("SetAssocLruCL inv-bmc6[div-zero]", &p);
        }
    }

    // GearboxCL: div-zero/slot-lifecycle unreachable sliced.
    // oob/overflow BMC cones are the cvc5-hard legs, in
    // the env-gated sweep.
    let (enc, _) = corpus_enc("GearboxCL");
    let inv = inv_of(&enc);
    for class in ["div-zero", "slot-lifecycle"] {
        let p = enc
            .ts
            .bmc_sliced_with_invariant(6, class_expr(&enc, class), &inv);
        assert_unsat(&format!("GearboxCL inv-bmc6[{class}]"), &p);
    }

    // PacketArbiterCL: invariant-strengthened sliced BMC
    // clean on every class, both solvers.
    let (enc, _) = corpus_enc("PacketArbiterCL");
    let inv = inv_of(&enc);
    let bad = enc.ts.obligations_bad();
    let p = enc.ts.bmc_sliced_with_invariant(6, &bad, &inv);
    assert_unsat("PacketArbiterCL inv-bmc6[all]", &p);

    // Arbiter family + CrcProcessorCL: per-class sliced
    // safety UNSAT under the auto-invariant where the
    // class is safety-provable (no BMC needed).
    for name in ["ChiselArbiterCL", "ChiselRrArbiterCL", "PrimArbiterFixedCL"] {
        let (enc, _) = corpus_enc(name);
        let inv = inv_of(&enc);
        for (class, e) in &enc.ts.obligations {
            let p = enc
                .ts
                .prove_safety_sliced(&BTreeMap::new(), &[inv.clone()], &[], e);
            assert_unsat(&format!("{name} sliced safety[{class}]"), &p);
        }
    }
    let (enc, _) = corpus_enc("CrcProcessorCL");
    let inv = inv_of(&enc);
    let p = enc
        .ts
        .prove_safety_sliced(&BTreeMap::new(), &[inv], &[], class_expr(&enc, "assert"));
    assert_unsat("CrcProcessorCL sliced safety[assert]", &p);
}

/// FpDivSqrtCL sliced legs (2026-12-24): slot-lifecycle
/// was safety-Unknown both engines and BMC-6 cvc5-Unknown
/// unsliced. Sliced, BMC-6 is UNSAT both engines (clean);
/// sliced safety is SAT both, i.e. the auto-invariant is
/// too weak to prove slot-lifecycle inductively — a
/// named induction failure, not a reachable violation
/// (BMC-6 clean sliced). div-zero/loop-bound sliced
/// safety UNSAT both, differential against their
/// unsliced inductive proofs.
#[test]
fn unknowns_fpdivsqrt_c1_sliced_legs() {
    if !solver_gate("unknowns_fpdivsqrt_c1_sliced_legs") {
        return;
    }
    set_c1_cap();
    let (enc, _) = corpus_enc("FpDivSqrtCL");
    let inv = inv_of(&enc);
    for class in ["div-zero", "loop-bound"] {
        let p = enc.ts.prove_safety_sliced(
            &BTreeMap::new(),
            &[inv.clone()],
            &[],
            class_expr(&enc, class),
        );
        assert_unsat(&format!("FpDivSqrtCL sliced safety[{class}]"), &p);
    }
    let slot = class_expr(&enc, "slot-lifecycle");
    let p = enc
        .ts
        .prove_safety_sliced(&BTreeMap::new(), &[inv.clone()], &[], slot);
    assert_sat(
        "FpDivSqrtCL sliced safety[slot-lifecycle] (auto-inv too weak)",
        &p,
    );
    let p = enc.ts.bmc_sliced(6, slot);
    assert_unsat("FpDivSqrtCL bmc6 sliced[slot-lifecycle]", &p);
    assert!(
        p.assignments < enc.ts.step.len() * 6,
        "sliced assignments {} must be below unsliced step total",
        p.assignments
    );
    let p = enc.ts.bmc_sliced_with_invariant(6, slot, &inv);
    assert_unsat("FpDivSqrtCL inv-bmc6 sliced[slot-lifecycle]", &p);
    // Negative controls: planted reachable bad is SAT
    // sliced; planted unreachable bad is UNSAT sliced.
    assert_sat(
        "FpDivSqrtCL planted true bad",
        &enc.ts.bmc_sliced(6, &Expr::Bool(true)),
    );
    assert_unsat(
        "FpDivSqrtCL planted false bad",
        &enc.ts.bmc_sliced(6, &Expr::Bool(false)),
    );
}

/// Heavy known-Unknown legs, env-gated: recorded as
/// Unknown in the addenda; this sweep re-measures them
/// and asserts no FAIL/SAT surprise. Set
/// RATCHET_FORMAL_UNKNOWNS_SWEEP=1.
#[test]
fn unknowns_c1_heavy_sweep() {
    if std::env::var("RATCHET_FORMAL_UNKNOWNS_SWEEP").is_err() {
        println!("SKIP unknowns_c1_heavy_sweep (set RATCHET_FORMAL_UNKNOWNS_SWEEP=1)");
        return;
    }
    if !solver_gate("unknowns_c1_heavy_sweep") {
        return;
    }
    set_c1_cap();
    for (name, class) in [
        ("GearboxCL", "oob"),
        ("GearboxCL", "overflow"),
        ("SeqPlruCL", "oob"),
        ("SetAssocLruCL", "oob"),
        ("CcStreamArbiterCL", "slot-lifecycle"),
    ] {
        let (enc, _) = corpus_enc(name);
        let inv = inv_of(&enc);
        let p = enc
            .ts
            .bmc_sliced_with_invariant(6, class_expr(&enc, class), &inv);
        println!("{name} inv-bmc6[{class}]: {}", p.summary());
        assert!(
            !p.result.0.is_sat() && !p.result.1.is_sat(),
            "{name} {class} unexpectedly SAT: {}",
            p.summary()
        );
    }
}

// ---------- C3 sliced refinement ----------

struct Dut {
    sv: String,
    module: String,
    ports: Vec<PortGroup>,
    signals: Vec<VersionSignal>,
}

fn all_halt_imem_literal() -> String {
    // Mirrors tests/c3.rs: Instr 123 bits MSB-first,
    // Halt tag 6, [Instr; 16] element 0 at LSB.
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
    let sources: Vec<SourceFile> = stdlib_sources(entry.file)
        .into_iter()
        .enumerate()
        .map(|(i, t)| SourceFile::new(&format!("src{i}.rs"), t))
        .collect();
    let cfg = corpus_config(name);
    if name == "TopPipelineCL" {
        // Hierarchy top (mirrors tests/c3.rs emit_dut):
        // fetch imem is the corpus all-Halt literal.
        let mut design = DesignConfig::new(name).expose_versions();
        design.top = emit_config_for(&cfg);
        let design = design.instance(
            "fetch",
            ratchet_sv::EmitConfig::new("FetchCL")
                .config_value("imem", &all_halt_imem_literal()),
        );
        let e = emit_design(&sources, &design)
            .unwrap_or_else(|err| panic!("emit_design {name}: {err}"));
        return Dut {
            sv: e.sv,
            module: e.top_module,
            ports: e.ports,
            signals: e.signals,
        };
    }
    let e = emit(&sources, &emit_config_for(&cfg).expose_versions())
        .unwrap_or_else(|err| panic!("emit {name}: {err}"));
    Dut {
        sv: e.sv,
        module: e.module_name,
        ports: e.ports,
        signals: e.signals,
    }
}

/// FpDivSqrtCL strengthened boundary invariant, bounds form
/// (2026-12-25): slot-lifecycle clauses from
/// `unknowns_fpdivsqrt_strengthened_invariant` plus reachable
/// engine bounds at the corpus specialization (W=8, EXP=4,
/// MAN=3): count/rm/exp/rem/quo/divisor/result/fflags bounds,
/// dvd low-bit alignment, phase shapes for `eng` and (when
/// valid) `eng_next.value`, quotient bits produced so far
/// (`quo < 2^(7-count)`), sqrt remainder `rem <= 2*quo`, div
/// remainder below divisor (below twice divisor at the
/// leading digit). Depth-2 k-induction under the slang
/// frontend is the preservation gate
/// (`unknowns_c3_fpdivsqrt_slang`); earlier weaker bounds
/// failed depth-2 induction on exactly the count/quo and
/// leading-digit remainder relations.
fn fpdivsqrt_invariant() -> Expr {
    let phase = Expr::bv_var("eng.phase", 32);
    let resp = Expr::bool_var("resp_slot.valid");
    let bounds = |pfx: &str| -> Vec<Expr> {
        let v = |n: &str, w: u32| Expr::bv_var(format!("{pfx}{n}"), w);
        vec![
            Expr::ule(v("count",32), Expr::bv(7,32)),
            Expr::ule(v("rm",3), Expr::bv(4,3)),
            Expr::sge(v("exp",32), Expr::bv((-20i64) as u64 as u128,32)),
            Expr::sle(v("exp",32), Expr::bv(20,32)),
            Expr::ult(v("rem",64), Expr::bv(1024,64)),
            Expr::ult(v("quo",64), Expr::bv(128,64)),
            Expr::ult(v("divisor",64), Expr::bv(16,64)),
            Expr::ult(v("result",64), Expr::bv(256,64)),
            Expr::ult(v("fflags",32), Expr::bv(32,32)),
            Expr::eq(Expr::Extract(Box::new(v("dvd",128)),101,0), Expr::bv(0,102)),
        ]
    };
    let mut clauses = bounds("eng.");
    clauses.extend(bounds("eng_next.value.").into_iter().map(|c| Expr::implies(Expr::bool_var("eng_next.valid"), c)));
    // phase shapes, for eng and (when valid) eng_next.value
    for (pfx, valid) in [("eng.", None), ("eng_next.value.", Some(Expr::bool_var("eng_next.valid")))] {
        let v = |n: &str, w: u32| Expr::bv_var(format!("{pfx}{n}"), w);
        let b = |n: &str| Expr::bool_var(format!("{pfx}{n}"));
        let zero = Expr::and(vec![
            Expr::eq(v("count",32), Expr::bv(0,32)),
            Expr::eq(v("rem",64), Expr::bv(0,64)),
            Expr::eq(v("quo",64), Expr::bv(0,64)),
            Expr::eq(v("divisor",64), Expr::bv(0,64)),
            Expr::eq(v("dvd",128), Expr::bv(0,128)),
            Expr::eq(v("exp",32), Expr::bv(0,32)),
            Expr::eq(v("rm",3), Expr::bv(0,3)),
            b("is_sqrt").not(),
            b("sign").not(),
        ]);
        let shape = Expr::and(vec![
            Expr::implies(Expr::eq(v("phase",32), Expr::bv(0,32)),
                Expr::and(vec![zero.clone(), Expr::eq(v("result",64), Expr::bv(0,64)), Expr::eq(v("fflags",32), Expr::bv(0,32))])),
            Expr::implies(Expr::eq(v("phase",32), Expr::bv(2,32)), Expr::eq(v("count",32), Expr::bv(0,32))),
            Expr::implies(Expr::eq(v("phase",32), Expr::bv(1,32)), Expr::and(vec![
                Expr::ule(Expr::bv(1,32), v("count",32)),
                Expr::eq(v("result",64), Expr::bv(0,64)),
                Expr::eq(v("fflags",32), Expr::bv(0,32)),
                // quo has 7-count bits produced so far
                Expr::and((1..=7u128).map(|k| Expr::implies(
                    Expr::eq(v("count",32), Expr::bv(k,32)),
                    Expr::ult(v("quo",64), Expr::bv(1u128 << (7-k),64)))).collect()),
                Expr::implies(b("is_sqrt"), Expr::and(vec![
                    Expr::eq(v("divisor",64), Expr::bv(0,64)),
                    Expr::ule(v("rem",64), Expr::mul(Expr::bv(2,64), v("quo",64))),
                ])),
                Expr::implies(b("is_sqrt").not(), Expr::and(vec![
                    Expr::eq(v("dvd",128), Expr::bv(0,128)),
                    Expr::ule(Expr::bv(8,64), v("divisor",64)),
                    Expr::implies(Expr::ult(v("count",32), Expr::bv(7,32)),
                        Expr::ult(v("rem",64), v("divisor",64))),
                    Expr::implies(Expr::eq(v("count",32), Expr::bv(7,32)),
                        Expr::and(vec![Expr::ule(v("divisor",64), v("rem",64)),
                                       Expr::ult(v("rem",64), Expr::mul(Expr::bv(2,64), v("divisor",64)))])),
                ])),
            ])),
        ]);
        clauses.push(match valid { Some(g) => Expr::implies(g, shape), None => shape });
    }
    clauses.push(Expr::implies(Expr::bool_var("req_slot.valid"),
        Expr::ult(Expr::bv_var("req_slot.payload.op.tag",8), Expr::bv(2,8))));
    Expr::and(clauses.into_iter().chain(vec![
        Expr::ule(phase.clone(), Expr::bv(2,32)),
        Expr::implies(resp.clone(), Expr::or(vec![
            Expr::and(vec![Expr::eq(phase.clone(), Expr::bv(0,32)), Expr::bool_var("eng_next.valid").not()]),
            Expr::and(vec![Expr::bool_var("eng_next.valid"), Expr::eq(Expr::bv_var("eng_next.value.phase",32), Expr::bv(0,32))]),
        ])),
        Expr::implies(Expr::bool_var("taken.valid"), resp),
        Expr::implies(Expr::bool_var("req_slot.valid"), Expr::bool_var("req_slot.consumed")),
        Expr::bool_var("resp_slot.consumed").not(),
        Expr::bool_var("taken.consumed").not(),
        Expr::implies(Expr::bool_var("eng_next.valid"), Expr::ule(Expr::bv_var("eng_next.value.phase",32), Expr::bv(2,32))),
    ]).collect())
}

/// PacketFifoCL corpus-point invariant (PAYLOAD_DEPTH=4,
/// PARAM_DEPTH=2, BUFFERED=false): FIFO head/tail/level
/// relations, occupied-entry Poison init (offset as
/// (i + depth - head) % depth; BV subtraction wrap residue
/// mod 3 is nonzero), unbuffered output registers never
/// loading, pending accepted beat riding a non-full FIFO.
/// Per-clause step preservation pair-required in
/// `unknowns_c3_refused_class_invariant`.
fn packet_fifo_invariant() -> Expr {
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
            Expr::urem(Expr::add(bv("param_head"), bv("param_level")), lit(3)),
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
    Expr::and(parts)
}


/// SyncFifoBufferedCL corpus-point invariant (DEPTH=4,
/// T=u64): inner FIFO depth 3 head/tail/inner_level
/// relation, occupied inner entries Poison-initialized,
/// the unused fourth storage slot never initialized,
/// output register initialized when valid, and pending
/// claims riding their guards (push presented only
/// inner-not-full, pop only out_valid; neither consumed
/// at the post-ONCE boundary). Without it state
/// correspondence is not inductive (prove FAIL, BMC
/// base PASS -- the harness-only class). Per-clause step
/// preservation pair-required via
/// `unknowns_c3_unknown5_invariant_gate` with
/// RATCHET_FORMAL_UNK5_INV_TARGETS=SyncFifoBufferedCL.
fn sync_fifo_buffered_invariant() -> Expr {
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
    Expr::and(parts)
}

/// Unknown-5 strengthened boundary invariants
/// (2026-12-26). Boundary is post-ONCE: pending and
/// `Next` slots presented this tick ride to next tick's
/// COMMIT, so clauses are over effective/conditional
/// values, not slot invalidity. Component clauses are
/// reachable-state facts at the corpus specialization,
/// preserved under legal inputs with no fault obligation
/// violated; the gate test below checks init and
/// per-component step preservation sliced pair-required,
/// and the miter asserts the invariant thereafter, so a
/// non-inductive clause fails the prove leg rather than
/// silently strengthening it.
fn execute_invariant() -> Expr {
    // Boundary is post-ONCE: `div_rem_next` may hold the
    // value COMMIT applies next tick, so the relation is
    // over the effective countdown. A consumed `cur` is
    // the completing packet (effective countdown zero);
    // an unconsumed riding packet has effective countdown
    // at least one and below its latency (set from
    // `latency - 1`, decremented while it rides).
    let cur = Expr::bool_var("cur.valid");
    let consumed = Expr::bool_var("cur.consumed");
    let eff = Expr::ite(
        Expr::bool_var("div_rem_next.valid"),
        Expr::bv_var("div_rem_next.value", 32),
        Expr::bv_var("div_rem", 32),
    );
    Expr::and(vec![
        Expr::implies(
            Expr::and(vec![cur.clone(), consumed.clone().not()]),
            Expr::and(vec![
                Expr::ule(Expr::bv(1, 32), eff.clone()),
                Expr::ult(eff.clone(), Expr::bv_var("cur.payload.latency", 32)),
                Expr::ult(Expr::bv_var("cur.payload.instr.op.tag", 8), Expr::bv(7, 8)),
            ]),
        ),
        Expr::implies(
            Expr::or(vec![cur.not(), consumed]),
            Expr::eq(eff, Expr::bv(0, 32)),
        ),
    ])
}

fn multiplier_invariant() -> Expr {
    Expr::and(vec![
        // Presented in ONCE, consumed by COMMIT next tick;
        // never claimed at the boundary.
        Expr::bool_var("req.consumed").not(),
        // Loaded only from a representable issue tag.
        Expr::ult(Expr::bv_var("op_q.tag", 8), Expr::bv(8, 8)),
        Expr::implies(
            Expr::bool_var("req.valid"),
            Expr::ult(Expr::bv_var("req.payload.op.tag", 8), Expr::bv(8, 8)),
        ),
    ])
}

/// TrueLRU WAYS=4 reachable packed states are exactly the
/// transitive tournaments (total orders, 24 of 64): pair
/// bit (i, j), i < j, set means j is more recent than i,
/// and `lru_next` makes the touched way most recent,
/// preserving transitivity for any touch value.
fn lru_transitive(state: &str) -> Expr {
    let bit = |i: u32| {
        Expr::eq(
            Expr::Extract(Box::new(Expr::bv_var(state, 32)), i, i),
            Expr::bv(1, 1),
        )
    };
    // Pair-bit indices (0,1)=0 (0,2)=1 (0,3)=2 (1,2)=3
    // (1,3)=4 (2,3)=5; forbid both directed 3-cycles.
    let mut parts = Vec::new();
    for (ij, jk, ik) in [(0u32, 3u32, 1u32), (0, 4, 2), (1, 5, 2), (3, 5, 4)] {
        parts.push(
            Expr::and(vec![bit(ij), bit(jk), bit(ik).not()]).not(),
        );
        parts.push(
            Expr::and(vec![bit(ij).not(), bit(jk).not(), bit(ik)]).not(),
        );
    }
    Expr::and(parts)
}

fn seq_plru_invariant() -> Expr {
    let mut parts: Vec<Expr> = (0..4)
        .map(|i| Expr::ult(Expr::bv_var(format!("state[{i}]"), 32), Expr::bv(8, 32)))
        .collect();
    parts.push(Expr::ult(Expr::bv_var("cur_state", 32), Expr::bv(8, 32)));
    // Presented in ONCE, consumed by COMMIT next tick;
    // never claimed at the boundary.
    for n in ["access_req", "update_req"] {
        parts.push(Expr::bool_var(format!("{n}.consumed")).not());
    }
    parts.push(Expr::implies(
        Expr::bool_var("access_req.valid"),
        Expr::ult(Expr::bv_var("access_req.payload", 32), Expr::bv(4, 32)),
    ));
    parts.push(Expr::implies(
        Expr::and(vec![
            Expr::bool_var("update_req.valid"),
            Expr::bool_var("update_req.payload.valid"),
        ]),
        Expr::ult(Expr::bv_var("update_req.payload.set", 32), Expr::bv(4, 32)),
    ));
    Expr::and(parts)
}

fn set_assoc_lru_invariant() -> Expr {
    let mut parts = Vec::new();
    for i in 0..2 {
        parts.push(Expr::ult(
            Expr::bv_var(format!("state[{i}]"), 32),
            Expr::bv(64, 32),
        ));
        parts.push(lru_transitive(&format!("state[{i}]")));
    }
    // Presented in ONCE, consumed by COMMIT next tick;
    // never claimed at the boundary.
    parts.push(Expr::bool_var("access_req.consumed").not());
    parts.push(Expr::implies(
        Expr::bool_var("access_req.valid"),
        Expr::ult(Expr::bv_var("access_req.payload.set", 32), Expr::bv(2, 32)),
    ));
    for lane in 0..3 {
        parts.push(Expr::bool_var(format!("lane_req[{lane}].consumed")).not());
        parts.push(Expr::implies(
            Expr::and(vec![
                Expr::bool_var(format!("lane_req[{lane}].valid")),
                Expr::bool_var(format!("lane_req[{lane}].payload.is_some")),
            ]),
            Expr::ult(
                Expr::bv_var(format!("lane_req[{lane}].payload.value.set"), 32),
                Expr::bv(2, 32),
            ),
        ));
    }
    Expr::and(parts)
}

/// TopPipelineCL at the corpus point: fetch imem is the
/// all-Halt literal, so every packet that can occupy a
/// queue/held/cur slot is the pc-0 Halt packet with
/// latency 1, execute never holds a multi-cycle packet,
/// never flushes or drops, the register file stays zero,
/// and the retire log stays zero. Fetch issues at most
/// the pc-0 Halt before halting. Queue shape clauses
/// mirror the standalone queue invariants at depth 2.
fn top_pipeline_invariant() -> Expr {
    let bv = |n: String, w: u32| Expr::bv_var(n, w);
    let eq0 = |n: String, w: u32| Expr::eq(bv(n, w), Expr::bv(0, w));
    let mut parts: Vec<Expr> = Vec::new();
    // Packet shape under a guard (occupied / valid slot).
    let packet = |parts: &mut Vec<Expr>, prefix: &str, guard: Expr, latency: bool| {
        let mut clauses = vec![
            eq0(format!("{prefix}.pc"), 32),
            Expr::eq(bv(format!("{prefix}.instr.op.tag"), 8), Expr::bv(6, 8)),
            eq0(format!("{prefix}.instr.rd"), 8),
            eq0(format!("{prefix}.instr.rs1"), 8),
            eq0(format!("{prefix}.instr.rs2"), 8),
            eq0(format!("{prefix}.instr.imm"), 64),
            eq0(format!("{prefix}.instr.target"), 32),
            Expr::bool_var(format!("{prefix}.fresh")).not(),
        ];
        if latency {
            clauses.push(Expr::eq(
                bv(format!("{prefix}.latency"), 32),
                Expr::bv(1, 32),
            ));
        }
        parts.push(Expr::implies(guard, Expr::and(clauses)));
    };
    // Fetch: at most the pc-0 Halt issues before halting;
    // no redirect is ever presented (Halt is not taken).
    parts.push(Expr::ule(bv("fetch.pc".into(), 32), Expr::bv(1, 32)));
    parts.push(Expr::implies(
        Expr::eq(bv("fetch.pc".into(), 32), Expr::bv(1, 32)),
        Expr::bool_var("fetch.halted"),
    ));
    parts.push(Expr::implies(
        Expr::bool_var("fetch.halted").not(),
        eq0("fetch.pc".into(), 32),
    ));
    parts.push(Expr::bool_var("fetch.need_fresh").not());
    parts.push(Expr::bool_var("fetch.redir.valid").not());
    parts.push(Expr::bool_var("fetch.redir.consumed").not());
    parts.push(Expr::implies(
        Expr::bool_var("fetch.pc_next.valid"),
        Expr::ule(bv("fetch.pc_next.value".into(), 32), Expr::bv(1, 32)),
    ));
    parts.push(Expr::implies(
        Expr::bool_var("fetch.halted_next.valid"),
        Expr::bool_var("fetch.halted_next.value"),
    ));
    // Issuing the pc-0 Halt sets pc_next and halted_next
    // together; no other path sets pc_next to 1.
    parts.push(Expr::implies(
        Expr::and(vec![
            Expr::bool_var("fetch.pc_next.valid"),
            Expr::eq(bv("fetch.pc_next.value".into(), 32), Expr::bv(1, 32)),
        ]),
        Expr::and(vec![
            Expr::bool_var("fetch.halted_next.valid"),
            Expr::bool_var("fetch.halted_next.value"),
        ]),
    ));
    parts.push(Expr::implies(
        Expr::bool_var("fetch.need_fresh_next.valid"),
        Expr::bool_var("fetch.need_fresh_next.value").not(),
    ));
    // Queues at depth 2.
    for q in ["fd_queue", "de_queue"] {
        let count = bv(format!("{q}.count"), 32);
        let head = bv(format!("{q}.head"), 32);
        let tail = bv(format!("{q}.tail"), 32);
        parts.push(Expr::ule(count.clone(), Expr::bv(2, 32)));
        parts.push(Expr::ult(head.clone(), Expr::bv(2, 32)));
        parts.push(Expr::ult(tail.clone(), Expr::bv(2, 32)));
        parts.push(Expr::eq(
            tail,
            Expr::urem(Expr::add(head.clone(), count.clone()), Expr::bv(2, 32)),
        ));
        for n in ["push_req", "pop_req", "bypassed"] {
            parts.push(Expr::bool_var(format!("{q}.{n}.consumed")).not());
        }
        // Pending-slot shape at depth 2: a pop rides a
        // non-empty queue; a bypass push rides an empty
        // queue with its push still pending; a normal
        // queue push rides room or a pending pop, a bypass
        // queue push rides room.
        parts.push(Expr::implies(
            Expr::bool_var(format!("{q}.pop_req.valid")),
            Expr::ugt(count.clone(), Expr::bv(0, 32)),
        ));
        if q == "fd_queue" {
            parts.push(Expr::implies(
                Expr::bool_var("fd_queue.push_req.valid"),
                Expr::ult(count.clone(), Expr::bv(2, 32)),
            ));
            parts.push(Expr::implies(
                Expr::bool_var("fd_queue.bypassed.valid"),
                Expr::and(vec![
                    Expr::eq(count.clone(), Expr::bv(0, 32)),
                    Expr::bool_var("fd_queue.push_req.valid"),
                ]),
            ));
        } else {
            parts.push(Expr::implies(
                Expr::bool_var("de_queue.push_req.valid"),
                Expr::or(vec![
                    Expr::ult(count.clone(), Expr::bv(2, 32)),
                    Expr::bool_var("de_queue.pop_req.valid"),
                ]),
            ));
            // NormalQueueCL never sets `bypassed`.
            parts.push(Expr::bool_var("de_queue.bypassed.valid").not());
        }
        for i in 0..2u128 {
            // Occupied entries are initialized (Poison set
            // on push, never cleared).
            let off = Expr::urem(
                Expr::sub(Expr::add(Expr::bv(i, 32), Expr::bv(2, 32)), head.clone()),
                Expr::bv(2, 32),
            );
            parts.push(Expr::implies(
                Expr::ult(off, count.clone()),
                Expr::bool_var(format!("{q}.data.init[{i}]")),
            ));
        }
    }
    for i in 0..2 {
        packet(
            &mut parts,
            &format!("fd_queue.data[{i}]"),
            Expr::bool_var(format!("fd_queue.data.init[{i}]")),
            false,
        );
        packet(
            &mut parts,
            &format!("de_queue.data[{i}]"),
            Expr::bool_var(format!("de_queue.data.init[{i}]")),
            true,
        );
    }
    packet(
        &mut parts,
        "fd_queue.push_req.payload",
        Expr::bool_var("fd_queue.push_req.valid"),
        false,
    );
    packet(
        &mut parts,
        "de_queue.push_req.payload",
        Expr::bool_var("de_queue.push_req.valid"),
        true,
    );
    // Decode held packet.
    packet(
        &mut parts,
        "decode.held.payload",
        Expr::bool_var("decode.held.valid"),
        true,
    );
    // Execute: latency-1 Halt only, register file zero.
    parts.push(Expr::bool_var("execute.cur.valid").not());
    parts.push(Expr::bool_var("execute.cur.consumed").not());
    parts.push(eq0("execute.div_rem".into(), 32));
    parts.push(Expr::bool_var("execute.flushing").not());
    parts.push(eq0("execute.dropped".into(), 64));
    for i in 0..8 {
        parts.push(eq0(format!("execute.regs[{i}]"), 64));
    }
    parts.push(Expr::implies(
        Expr::bool_var("execute.div_rem_next.valid"),
        eq0("execute.div_rem_next.value".into(), 32),
    ));
    parts.push(Expr::implies(
        Expr::bool_var("execute.flushing_next.valid"),
        Expr::bool_var("execute.flushing_next.value").not(),
    ));
    parts.push(Expr::implies(
        Expr::bool_var("execute.dropped_next.valid"),
        eq0("execute.dropped_next.value".into(), 64),
    ));
    for i in 0..8 {
        parts.push(Expr::implies(
            Expr::bool_var("execute.regs_next.valid"),
            eq0(format!("execute.regs_next.value[{i}]"), 64),
        ));
    }
    packet(
        &mut parts,
        "execute.cur.payload",
        Expr::bool_var("execute.cur.valid"),
        true,
    );
    // Retire sink: request presented in ONCE, consumed
    // by COMMIT next tick; log zero.
    parts.push(Expr::bool_var("sink.req.consumed").not());
    parts.push(Expr::implies(
        Expr::bool_var("sink.req.valid"),
        Expr::and(vec![
            eq0("sink.req.payload.pc".into(), 32),
            eq0("sink.req.payload.result".into(), 64),
            Expr::bool_var("sink.req.payload.halt"),
        ]),
    ));
    parts.push(Expr::ule(bv("sink.count".into(), 64), Expr::bv(64, 64)));
    for i in 0..64 {
        parts.push(eq0(format!("sink.log_pc[{i}]"), 32));
        parts.push(eq0(format!("sink.log_result[{i}]"), 64));
    }
    Expr::and(parts)
}

fn invariant_for(name: &str) -> Option<Expr> {
    match name {
        "SeqPlruCL" => Some(seq_plru_invariant()),
        "SetAssocLruCL" => Some(set_assoc_lru_invariant()),
        "ExecuteCL" => Some(execute_invariant()),
        "MultiplierCL" => Some(multiplier_invariant()),
        "TopPipelineCL" => Some(top_pipeline_invariant()),
        // Packed-state mask bounds, same class as the
        // SeqPlruCL/SetAssocLruCL wrappers: PseudoLruCL
        // WAYS=4 state is WAYS-1=3 bits, TrueLruCL WAYS=4
        // state is WAYS*(WAYS-1)/2=6 bits; both next-state
        // helpers mask on every write, so the bound is
        // inductive for any touch value.
        "PseudoLruCL" => Some(Expr::ult(
            Expr::bv_var("state", 32),
            Expr::bv(8, 32),
        )),
        "TrueLruCL" => Some(Expr::ult(
            Expr::bv_var("state", 32),
            Expr::bv(64, 32),
        )),
        // Arbiter index/count bounds at the corpus point
        // N=4, COUNT=2: choice helpers return an index
        // below N (fall-through N-1), lock_count cycles
        // modulo COUNT, grant/rr registers hold or load a
        // requesting index below N. Inductive from the
        // zero reset state for any request pattern.
        "ChiselRrArbiterCL" => Some(Expr::ult(
            Expr::bv_var("last_grant", 32),
            Expr::bv(4, 32),
        )),
        "ChiselLockingArbiterCL" => Some(Expr::and(vec![
            Expr::ult(Expr::bv_var("lock_idx", 32), Expr::bv(4, 32)),
            Expr::ult(Expr::bv_var("lock_count", 32), Expr::bv(2, 32)),
        ])),
        "ChiselLockingRrArbiterCL" => Some(Expr::and(vec![
            Expr::ult(Expr::bv_var("last_grant", 32), Expr::bv(4, 32)),
            Expr::ult(Expr::bv_var("lock_idx", 32), Expr::bv(4, 32)),
            Expr::ult(Expr::bv_var("lock_count", 32), Expr::bv(2, 32)),
        ])),
        "ChiselLockUntilReleaseRrArbiterCL" => Some(Expr::and(vec![
            Expr::ult(Expr::bv_var("last_grant", 32), Expr::bv(4, 32)),
            Expr::ult(Expr::bv_var("locked_grant", 32), Expr::bv(4, 32)),
        ])),
        "CcStreamArbiterCL" => Some(Expr::and(vec![
            Expr::ult(Expr::bv_var("rr_q", 32), Expr::bv(4, 32)),
            Expr::ult(Expr::bv_var("lock_idx", 32), Expr::bv(4, 32)),
        ])),
        "PacketArbiterCL" => Some(Expr::ult(
            Expr::bv_var("grant_state", 32),
            Expr::bv(4, 32),
        )),
        // Strengthened bounds invariant (see
        // `fpdivsqrt_invariant`); the miter assumes it at
        // $initstate and asserts it thereafter.
        "FpDivSqrtCL" => Some(fpdivsqrt_invariant()),
        // Refused-class attack (2026-12-25) invariants,
        // mirroring tests/c3.rs `invariant_for`.
        "DownConverterCL" => Some(Expr::and(vec![
            Expr::ule(Expr::bv_var("mux", 32), Expr::bv(1, 32)),
            Expr::implies(
                Expr::bool_var("taken.valid"),
                Expr::bool_var("in_req.valid"),
            ),
        ])),
        "UpConverterCL" => Some(Expr::and(vec![
            Expr::ule(Expr::bv_var("demux", 32), Expr::bv(1, 32)),
            Expr::implies(
                Expr::bool_var("taken.valid"),
                Expr::bool_var("strobe"),
            ),
        ])),
        "PacketFifoCL" => Some(packet_fifo_invariant()),
        "SyncFifoBufferedCL" => Some(sync_fifo_buffered_invariant()),
        _ => None,
    }
}

fn sby_run(
    tag: &str,
    sv: &str,
    top: &str,
    mode: &str,
    depth: u32,
    engine: &str,
    timeout_s: u64,
) -> (String, Duration, String) {
    let Some(sby) = tool_gate("unknowns_c3", "RATCHET_FORMAL_SBY", "sby") else {
        return ("SKIP".to_string(), Duration::ZERO, String::new());
    };
    let dir: PathBuf = std::env::temp_dir().join(format!(
        "ratchet-unknowns-{tag}-{mode}-{engine}-{}",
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
        Duration::from_secs(timeout_s),
        &[("PATH", path)],
    );
    let v = if run.timed_out {
        "UNKNOWN"
    } else if run.success {
        "PASS"
    } else {
        "FAIL"
    };
    (
        v.to_string(),
        run.elapsed,
        format!("{}\n{}", run.stdout, run.stderr),
    )
}

/// Slice-name refusal + full-miter text unchanged by the
/// sliced API (differential: `emit_miter` output contains
/// every group assertion; a slice asserts only its group).
#[test]
fn unknowns_miter_slice_refusals() {
    let (enc, _) = corpus_enc("PipeValidCL");
    let dut = emit_dut("PipeValidCL");
    let full = ratchet_formal::refine::emit_miter(
        &enc,
        &dut.sv,
        &dut.module,
        &dut.ports,
        &dut.signals,
        None,
    )
    .unwrap();
    for w in [
        "assert (corr_r)",
        "assert (auto_inv)",
        "assert (corr_io)",
        "assert (corr_rnext)",
    ] {
        assert!(full.sv.contains(w), "full miter must contain {w}");
    }
    let sliced = ratchet_formal::refine::emit_miter_sliced(
        &enc,
        &dut.sv,
        &dut.module,
        &dut.ports,
        &dut.signals,
        None,
        "corr_io",
    )
    .unwrap();
    assert!(sliced.sv.contains("assert (corr_io)"));
    assert!(!sliced.sv.contains("assert (corr_rnext)"));
    assert!(sliced.sv.contains("assert (corr_r);"));
    // Assumptions identical: full corr_r assumed in prove.
    assert!(sliced.sv.contains("assume (corr_r)"));
    // Multi-term decomposition: hypothesis is exactly the
    // named corr_r clauses, not full corr_r, in both the
    // past assertion and the initstate assumption.
    let decomp = ratchet_formal::refine::emit_miter_sliced(
        &enc,
        &dut.sv,
        &dut.module,
        &dut.ports,
        &dut.signals,
        None,
        "corr_r[0]+corr_r[0]+corr_io[0]",
    )
    .unwrap();
    assert!(decomp.sv.contains("assert (corr_r_0);"), "{}", decomp.sv);
    assert!(decomp.sv.contains("assert (corr_io_0);"));
    assert!(decomp.sv.contains("assume (corr_r_0);"));
    assert!(!decomp.sv.contains("assert (corr_r);"));
    assert!(!decomp.sv.contains("assume (corr_r);"));
    assert_eq!(
        decomp.sv.matches("wire corr_r_0 =").count(),
        1,
        "duplicate term must define its wire once"
    );
    // Assume-only hypothesis term: assumed past, never
    // asserted; output slice does not re-prove register
    // preservation.
    let hyp = ratchet_formal::refine::emit_miter_sliced(
        &enc,
        &dut.sv,
        &dut.module,
        &dut.ports,
        &dut.signals,
        None,
        "assume:corr_r[0]+corr_io[0]",
    )
    .unwrap();
    assert!(hyp.sv.contains("assume (corr_r_0);"));
    assert!(!hyp.sv.contains("assert (corr_r_0);"));
    assert!(hyp.sv.contains("assert (corr_io_0);"));
    assert!(!hyp.sv.contains("assert (corr_r);"));
    let hyp2 = ratchet_formal::refine::emit_miter_sliced(
        &enc,
        &dut.sv,
        &dut.module,
        &dut.ports,
        &dut.signals,
        None,
        "assume:corr_rnext[0]+corr_r[0]",
    )
    .unwrap();
    assert!(hyp2.sv.contains("assume (corr_rnext_0);"));
    assert!(!hyp2.sv.contains("assert (corr_rnext_0);"));
    assert!(hyp2.sv.contains("assert (corr_r_0);"));
    for bad in [
        "assume:corr_io",
        "assume:corr_r[999]",
        "corr_x",
        "corr_r[999]",
        "corr_r[abc]",
        "inv",
        "corr_r[0]+corr_x",
        "corr_r[0]+",
        "+corr_io",
        "corr_r[0]+corr_io[999]",
    ] {
        let err = ratchet_formal::refine::emit_miter_sliced(
            &enc,
            &dut.sv,
            &dut.module,
            &dut.ports,
            &dut.signals,
            None,
            bad,
        )
        .err()
        .unwrap_or_else(|| panic!("slice {bad} must refuse by name"));
        println!("slice {bad} refused: {err}");
        assert!(err.contains("refused by name"), "{err}");
    }
}

/// C3 group-slice sweep for the tabled Unknowns,
/// env-gated (60 s/engine original cap per query).
/// Asserts no FAIL; PASS/UNKNOWN per group printed for
/// the addendum. Set RATCHET_FORMAL_UNKNOWNS_SWEEP=1 and
/// RATCHET_FORMAL_UNKNOWNS_TARGETS=Name:slice,slice;Name:...
#[test]
fn unknowns_c3_sliced_sweep() {
    if std::env::var("RATCHET_FORMAL_UNKNOWNS_SWEEP").is_err() {
        println!("SKIP unknowns_c3_sliced_sweep (set RATCHET_FORMAL_UNKNOWNS_SWEEP=1)");
        return;
    }
    let targets = std::env::var("RATCHET_FORMAL_UNKNOWNS_TARGETS").unwrap_or_else(|_| {
        "CrcProcessorCL:corr_r,corr_rnext,corr_io,auto_inv;\
         GearboxCL:corr_r,corr_rnext,corr_io,auto_inv;\
         ExecuteCL:corr_r,corr_rnext,corr_io,auto_inv;\
         SeqPlruCL:corr_r,corr_rnext,corr_io,auto_inv,inv;\
         SetAssocLruCL:corr_r,corr_rnext,corr_io,auto_inv,inv;\
         FpDivSqrtCL:corr_r,corr_rnext,corr_io,auto_inv"
            .to_string()
    });
    for part in targets.split(';') {
        let (name, slices) = part.split_once(':').expect("Name:slices");
        let (enc, _) = corpus_enc(name);
        let dut = emit_dut(name);
        let inv = invariant_for(name);
        for slice in slices.split(',') {
            let miter = ratchet_formal::refine::emit_miter_sliced(
                &enc,
                &dut.sv,
                &dut.module,
                &dut.ports,
                &dut.signals,
                inv.as_ref(),
                slice,
            )
            .unwrap_or_else(|e| panic!("{name} slice {slice}: {e}"));
            for engine in ["z3", "cvc5"] {
                let (v, t, out) = sby_run(
                    &format!("{name}-{slice}"),
                    &miter.sv,
                    &miter.top,
                    "prove",
                    4,
                    engine,
                    60,
                );
                println!(
                    "{name} slice={slice} prove {engine} {v} {:.1}s",
                    t.as_secs_f64()
                );
                assert_ne!(v, "FAIL", "{name} {slice} {engine} FAIL\n{out}");
            }
            let (v, t, out) = sby_run(
                &format!("{name}-{slice}"),
                &miter.sv,
                &miter.top,
                "bmc",
                6,
                "z3",
                60,
            );
            println!("{name} slice={slice} bmc z3 {v} {:.1}s", t.as_secs_f64());
            assert_ne!(v, "FAIL", "{name} {slice} bmc FAIL\n{out}");
        }
    }
}

// ---------- disjunct-chunked decomposition (2026-12-24) ----------

/// Obligation classes are disjunctions of per-site
/// conjuncts (); the whole-class cone is the
/// helper unroll. Chunking the disjunction and splitting
/// Unknown chunks adaptively keeps every query at the
/// original cap while shrinking each cone; conjunction of
/// chunk UNSAT verdicts is exactly whole-class UNSAT.
/// Returns (queries, proven ranges); asserts every range
/// proven pair-required (SAT or size-1 Unknown fails).
fn prove_disjuncts_adaptive(
    what: &str,
    enc: &Encoded,
    bad: &Expr,
    chunk: usize,
    mode: &str,
    assume: &[Expr],
    env: &[Expr],
) -> (usize, usize, usize) {
    let Expr::Or(ds) = bad else {
        panic!("{what}: obligation class is not a disjunction");
    };
    // Ranges are independent queries; fan out over scoped
    // workers (each query still pair-required at the cap).
    let workers = 8usize.min(ds.len().div_ceil(chunk).max(1));
    let block = ds.len().div_ceil(workers);
    let results: Vec<(usize, usize, usize)> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|w| {
                let lo0 = w * block;
                let hi0 = ((w + 1) * block).min(ds.len());
                let ts = enc.ts.clone();
                let inv = inv_of(enc);
                let assume: Vec<Expr> = assume.to_vec();
                let env: Vec<Expr> = env.to_vec();
                let ds: Vec<Expr> = ds[lo0..hi0].to_vec();
                scope.spawn(move || {
                    let mut stack: Vec<(usize, usize)> = (0..ds.len())
                        .step_by(chunk)
                        .map(|i| (i, (i + chunk).min(ds.len())))
                        .collect();
                    stack.reverse();
                    let (mut queries, mut ranges, mut unknowns) = (0usize, 0usize, 0usize);
                    while let Some((lo, hi)) = stack.pop() {
                        let b = Expr::or(ds[lo..hi].to_vec());
                        let p = if mode == "bmc" {
                            ts.bmc_sliced_with_invariant(6, &b, &inv)
                        } else {
                            ts.prove_safety_sliced(
                                &BTreeMap::new(),
                                &assume,
                                &env,
                                &b,
                            )
                        };
                        queries += 1;
                        if p.proven() {
                            ranges += 1;
                        } else if p.result.0.is_sat() || p.result.1.is_sat() {
                            panic!(
                                "disjuncts [{}..{}) SAT: {}",
                                lo0 + lo,
                                lo0 + hi,
                                p.summary()
                            );
                        } else if hi - lo > 1 {
                            let mid = (lo + hi) / 2;
                            stack.push((mid, hi));
                            stack.push((lo, mid));
                        } else {
                            unknowns += 1;
                            println!(
                                "disjunct {} Unknown at cap: {}",
                                lo0 + lo,
                                p.summary()
                            );
                        }
                    }
                    (queries, ranges, unknowns)
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or_else(|e| std::panic::resume_unwind(e)))
            .collect()
    });
    let queries: usize = results.iter().map(|r| r.0).sum();
    let ranges: usize = results.iter().map(|r| r.1).sum();
    let unknowns: usize = results.iter().map(|r| r.2).sum();
    println!(
        "{what}: {} disjuncts, {queries} queries, {ranges} proven ranges, {unknowns} unknown disjuncts",
        ds.len()
    );
    (queries, ranges, unknowns)
}

fn ult_var(name: &str, bound: u128) -> Expr {
    Expr::ult(Expr::bv_var(name, 32), Expr::bv(bound, 32))
}

/// LRU wrapper bounds: component state invariant plus
/// pending-payload bounds (stored caller indices), and the
/// caller precondition on input indices. The oob safety
/// leg is proven under these; preservation + base legs
/// below make it an inductive invariant, not an assumption
/// of convenience. Assert-class SAT remains the named
/// caller-precondition violation when inputs break bounds.
fn lru_bounds(name: &str) -> (Expr, Vec<Expr>) {
    match name {
        "SeqPlruCL" => (
            Expr::and(
                (0..4)
                    .map(|i| ult_var(&format!("state[{i}]"), 8))
                    .chain([
                        ult_var("cur_state", 8),
                        ult_var("access_req.payload", 4),
                        ult_var("update_req.payload.set", 4),
                        ult_var("update_req.payload.way", 4),
                    ])
                    .collect(),
            ),
            vec![
                ult_var("access_arg0", 4),
                ult_var("update_arg0.set", 4),
                ult_var("update_arg0.way", 4),
            ],
        ),
        "SetAssocLruCL" => (
            Expr::and(
                (0..2)
                    .map(|i| ult_var(&format!("state[{i}]"), 64))
                    .chain([
                        ult_var("access_req.payload.set", 2),
                        ult_var("access_req.payload.touch_way", 4),
                    ])
                    .chain((0..3).flat_map(|i| {
                        [
                            ult_var(&format!("lane_req[{i}].payload.value.set"), 2),
                            ult_var(
                                &format!("lane_req[{i}].payload.value.touch_way"),
                                4,
                            ),
                        ]
                    }))
                    .collect(),
            ),
            vec![
                ult_var("access_arg0.set", 2),
                ult_var("access_arg0.touch_way", 4),
                ult_var("state_read_arg0", 2),
                ult_var("way_arg0", 2),
            ]
            .into_iter()
            .chain((0..3).flat_map(|i| {
                [
                    ult_var(&format!("access_lane_{i}_arg0.value.set"), 2),
                    ult_var(&format!("access_lane_{i}_arg0.value.touch_way"), 4),
                ]
            }))
            .collect(),
        ),
        _ => panic!("lru_bounds {name}"),
    }
}

fn assert_init_holds(what: &str, enc: &Encoded, inv: &Expr) {
    let init: BTreeMap<String, u128> = enc
        .ts
        .init
        .iter()
        .map(|(n, e)| (n.clone(), e.eval(&BTreeMap::new())))
        .collect();
    assert_eq!(inv.eval(&init), 1, "{what}: init must satisfy invariant");
}

/// GearboxCL overflow: whole-class BMC cvc5 Unknown at cap
/// resolves disjunct-chunked (135 disjuncts, chunk 16):
/// every chunk invariant-sliced BMC-6 UNSAT both engines.
#[test]
fn unknowns_gearbox_overflow_chunked() {
    if !solver_gate("unknowns_gearbox_overflow_chunked") {
        return;
    }
    set_c1_cap();
    let (enc, _) = corpus_enc("GearboxCL");
    let bad = class_expr(&enc, "overflow").clone();
    let (_, _, unknowns) = prove_disjuncts_adaptive(
        "GearboxCL overflow inv-bmc6 chunked",
        &enc,
        &bad,
        16,
        "bmc",
        &[],
        &[],
    );
    assert_eq!(unknowns, 0, "GearboxCL overflow chunked unknowns");
    // Negative control: planted reachable disjunct is SAT
    // chunked (decomposition does not mask SAT).
    let planted = Expr::or(vec![Expr::Bool(false), Expr::Bool(true)]);
    let p = enc.ts.bmc_sliced_with_invariant(6, &planted, &inv_of(&enc));
    assert_sat("GearboxCL planted disjunct", &p);
}

/// FpDivSqrtCL strengthened invariant: slot-lifecycle
/// safety was SAT under the auto-invariant (induction
/// failure). Boundary clauses: phase <= 2, resp held only
/// idle-or-pending-idle, taken => resp, req => consumed,
/// resp/taken not consumed at the boundary (commit clears
/// claims), eng_next phase <= 2. Base + per-clause step +
/// safety for every obligation class, pair-required.
#[test]
fn unknowns_fpdivsqrt_strengthened_invariant() {
    if !solver_gate("unknowns_fpdivsqrt_strengthened_invariant") {
        return;
    }
    set_c1_cap();
    let (enc, _) = corpus_enc("FpDivSqrtCL");
    let phase = Expr::bv_var("eng.phase", 32);
    let resp = Expr::bool_var("resp_slot.valid");
    let clauses: Vec<(&str, Expr)> = vec![
        ("phase<=2", Expr::ule(phase.clone(), Expr::bv(2, 32))),
        (
            "resp->idle-or-pending-idle",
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
        ),
        (
            "taken->resp",
            Expr::implies(Expr::bool_var("taken.valid"), resp.clone()),
        ),
        (
            "req->consumed",
            Expr::implies(
                Expr::bool_var("req_slot.valid"),
                Expr::bool_var("req_slot.consumed"),
            ),
        ),
        (
            "resp-not-consumed",
            Expr::bool_var("resp_slot.consumed").not(),
        ),
        (
            "taken-not-consumed",
            Expr::bool_var("taken.consumed").not(),
        ),
        (
            "engnext-phase<=2",
            Expr::implies(
                Expr::bool_var("eng_next.valid"),
                Expr::ule(Expr::bv_var("eng_next.value.phase", 32), Expr::bv(2, 32)),
            ),
        ),
    ];
    let auto = inv_of(&enc);
    let inv = Expr::and(
        std::iter::once(auto.clone())
            .chain(clauses.iter().map(|(_, c)| c.clone()))
            .collect(),
    );
    assert_init_holds("FpDivSqrtCL strengthened", &enc, &inv);
    for (name, clause) in &clauses {
        let p = enc
            .ts
            .prove_step_sliced(&BTreeMap::new(), &[inv.clone()], &[], &[clause.clone()]);
        assert_unsat(&format!("FpDivSqrtCL step[{name}]"), &p);
    }
    let p = enc
        .ts
        .prove_step_sliced(&BTreeMap::new(), &[inv.clone()], &[], &[auto]);
    assert_unsat("FpDivSqrtCL step[auto]", &p);
    for class in ["slot-lifecycle", "div-zero", "loop-bound"] {
        let p = enc.ts.prove_safety_sliced(
            &BTreeMap::new(),
            &[inv.clone()],
            &[],
            class_expr(&enc, class),
        );
        assert_unsat(&format!("FpDivSqrtCL safety[{class}] strengthened"), &p);
    }
    // Negative control: dropping resp/taken-not-consumed
    // re-admits the double-consume witness (safety SAT),
    // so those clauses are load-bearing, not decoration.
    let weak = Expr::and(
        std::iter::once(inv_of(&enc))
            .chain(
                clauses
                    .iter()
                    .filter(|(n, _)| !n.ends_with("not-consumed"))
                    .map(|(_, c)| c.clone()),
            )
            .collect(),
    );
    let p = enc.ts.prove_safety_sliced(
        &BTreeMap::new(),
        &[weak],
        &[],
        class_expr(&enc, "slot-lifecycle"),
    );
    assert_sat("FpDivSqrtCL safety[slot] without not-consumed", &p);
}

/// SeqPlruCL / SetAssocLruCL oob: whole-class cone is the
/// helper unroll (2,005 / 525 disjuncts). Disjunct-chunked
/// adaptive safety under the bounds invariant + caller
/// precondition, with base and preservation legs, is an
/// inductive oob proof. Heavy: env-gated like the other
/// Unknown sweeps; measured verdicts in the addendum.
#[test]
fn unknowns_lru_oob_chunked() {
    if std::env::var("RATCHET_FORMAL_UNKNOWNS_SWEEP").is_err() {
        println!("SKIP unknowns_lru_oob_chunked (set RATCHET_FORMAL_UNKNOWNS_SWEEP=1)");
        return;
    }
    if !solver_gate("unknowns_lru_oob_chunked") {
        return;
    }
    set_c1_cap();
    for (name, chunk) in [("SeqPlruCL", 32usize), ("SetAssocLruCL", 16usize)] {
        let (enc, _) = corpus_enc(name);
        let (bounds, env) = lru_bounds(name);
        let inv = Expr::and(vec![inv_of(&enc), bounds.clone()]);
        assert_init_holds(name, &enc, &inv);
        // Preservation: bounds and auto-invariant survive a
        // tick under the caller precondition.
        let p = enc.ts.prove_step_sliced(
            &BTreeMap::new(),
            &[inv.clone()],
            &env,
            &[bounds.clone()],
        );
        assert_unsat(&format!("{name} step[bounds]"), &p);
        let p = enc.ts.prove_step_sliced(
            &BTreeMap::new(),
            &[inv.clone()],
            &env,
            &[inv_of(&enc)],
        );
        assert_unsat(&format!("{name} step[auto]"), &p);
        let bad = class_expr(&enc, "oob").clone();
        let (_, _, unknowns) = prove_disjuncts_adaptive(
            &format!("{name} oob safety chunked"),
            &enc,
            &bad,
            chunk,
            "safety",
            &[inv],
            &env,
        );
        if name == "SetAssocLruCL" {
            assert_eq!(unknowns, 0, "SetAssocLruCL oob chunked unknowns");
        }
    }
}


/// SeqPlruCL oob cluster (disjuncts 995, 996, 1003,
/// 1004, 1007, 1008, 1009, 1011 of 2,005): chunked
/// adaptive left these single disjuncts cvc5-Unknown at
/// the 20 s cap (z3 UNSAT; cones 2,157-2,654
/// assignments, the plru_next helper unroll). Case split
/// on boundary leaves the cone actually branches on:
/// pending payload valid/hit, and in the hard
/// valid-and-miss case cur_state (exhaustive under the
/// bounds invariant cur_state < 8). Payload-invalid
/// collapses the cone to single digits, valid-hit to
/// ~509 assignments; valid-miss per cur_state value is
/// UNSAT both engines with cvc5 margin under the cap
/// (measured worst 10.8 s at load ~6-9, vs Unknown
/// unsplit). Conjunction over the exhaustive cases is
/// the disjunct UNSAT; with the chunked ranges in
/// `unknowns_lru_oob_chunked` this closes SeqPlruCL oob
/// inductive under bounds + caller precondition.
/// Heavy: env-gated like the other Unknown sweeps.
#[test]
fn unknowns_seqplru_cluster_split() {
    if std::env::var("RATCHET_FORMAL_UNKNOWNS_SWEEP").is_err() {
        println!("SKIP unknowns_seqplru_cluster_split (set RATCHET_FORMAL_UNKNOWNS_SWEEP=1)");
        return;
    }
    if !solver_gate("unknowns_seqplru_cluster_split") {
        return;
    }
    set_c1_cap();
    let (enc, _) = corpus_enc("SeqPlruCL");
    let (bounds, env) = lru_bounds("SeqPlruCL");
    let inv = Expr::and(vec![inv_of(&enc), bounds]);
    assert_init_holds("SeqPlruCL", &enc, &inv);
    let bad = class_expr(&enc, "oob").clone();
    let Expr::Or(ds) = &bad else {
        panic!("SeqPlruCL oob is not a disjunction");
    };
    assert_eq!(ds.len(), 2005, "SeqPlruCL oob disjunct count");
    // Exhaustive cases: payload invalid (hit free),
    // payload valid+hit, payload valid+miss per cur_state
    // value 0..8 (bounds invariant: cur_state < 8).
    let mut cases: Vec<BTreeMap<String, Expr>> = Vec::new();
    let mut c = BTreeMap::new();
    c.insert("update_req.payload.valid".to_string(), Expr::Bool(false));
    cases.push(c);
    let mut c = BTreeMap::new();
    c.insert("update_req.payload.valid".to_string(), Expr::Bool(true));
    c.insert("update_req.payload.hit".to_string(), Expr::Bool(true));
    cases.push(c);
    for cur in 0..8u128 {
        let mut c = BTreeMap::new();
        c.insert("update_req.payload.valid".to_string(), Expr::Bool(true));
        c.insert("update_req.payload.hit".to_string(), Expr::Bool(false));
        c.insert("cur_state".to_string(), Expr::bv(cur, 32));
        cases.push(c);
    }
    assert_eq!(cases.len(), 10);
    let cluster = [995usize, 996, 1003, 1004, 1007, 1008, 1009, 1011];
    // Four workers, cases sequential inside each
    // disjunct, adaptive refinement on Unknown (below):
    // measured worst cvc5 18.7 s with 8 workers,
    // Unknowns at 2-4 workers under parallel load
    // ~17-34, ~10.8 s sequential hard case. Refinement
    // splits only Unknown cases, cap unchanged.
    for chunk in cluster.chunks(4) {
    std::thread::scope(|scope| {
        let handles: Vec<_> = chunk
            .iter()
            .map(|&i| {
                let ts = enc.ts.clone();
                let inv = inv.clone();
                let env = env.clone();
                let cases = cases.clone();
                let d = ds[i].clone();
                scope.spawn(move || {
                    // Adaptive refinement: a case Unknown at
                    // cap under load splits further on
                    // access payload (exhaustive < 4 under
                    // bounds), then update consumed, then
                    // access valid. Cap unchanged per query;
                    // conjunction of subcases is the case.
                    let mut stack: Vec<(usize, BTreeMap<String, Expr>, usize)> =
                        cases.into_iter().enumerate().map(|(ci, c)| (ci, c, 0)).collect();
                    while let Some((ci, consts, depth)) = stack.pop() {
                        let p = ts.prove_safety_sliced(
                            &consts,
                            &[inv.clone()],
                            &env,
                            &d,
                        );
                        println!(
                            "SeqPlruCL disjunct {i} case {ci} depth {depth}: {}",
                            p.summary()
                        );
                        if p.proven() {
                            continue;
                        }
                        assert!(
                            !p.result.0.is_sat() && !p.result.1.is_sat(),
                            "SeqPlruCL disjunct {i} case {ci} SAT: {}",
                            p.summary()
                        );
                        match depth {
                            0 => {
                                for v in 0..4u128 {
                                    let mut c = consts.clone();
                                    c.insert(
                                        "access_req.payload".to_string(),
                                        Expr::bv(v, 32),
                                    );
                                    stack.push((ci, c, 1));
                                }
                            }
                            1 => {
                                for v in [false, true] {
                                    let mut c = consts.clone();
                                    c.insert(
                                        "update_req.consumed".to_string(),
                                        Expr::Bool(v),
                                    );
                                    stack.push((ci, c, 2));
                                }
                            }
                            2 => {
                                for v in [false, true] {
                                    let mut c = consts.clone();
                                    c.insert(
                                        "access_req.valid".to_string(),
                                        Expr::Bool(v),
                                    );
                                    stack.push((ci, c, 3));
                                }
                            }
                            _ => panic!(
                                "SeqPlruCL disjunct {i} case {ci} Unknown after refinement: {}",
                                p.summary()
                            ),
                        }
                    }
                })
            })
            .collect();
        for h in handles {
            h.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
        }
    });
    }
    // Negative control: planted true bad is SAT under the
    // hard-case constants, so the split does not vacuously
    // discharge.
    let p = enc.ts.prove_safety_sliced(
        &cases[9],
        &[inv],
        &env,
        &Expr::Bool(true),
    );
    assert_sat("SeqPlruCL cluster planted true bad", &p);
}

/// C3 per-clause sweep: corr_rnext[i] / corr_io[i] slices
/// retain the full corr_r past assertion (induction
/// hypothesis), so conjunction of clause PASS verdicts is
/// the group PASS. Env-gated; targets via
/// RATCHET_FORMAL_UNKNOWNS_TARGETS=Name,Name (default
/// CrcProcessorCL,FpDivSqrtCL), engines via
/// RATCHET_FORMAL_UNKNOWNS_ENGINES=z3,cvc5 (default both).
/// Asserts no FAIL; PASS/UNKNOWN per clause printed.
#[test]
fn unknowns_c3_clause_sweep() {
    if std::env::var("RATCHET_FORMAL_UNKNOWNS_SWEEP").is_err() {
        println!("SKIP unknowns_c3_clause_sweep (set RATCHET_FORMAL_UNKNOWNS_SWEEP=1)");
        return;
    }
    let targets = std::env::var("RATCHET_FORMAL_UNKNOWNS_TARGETS")
        .unwrap_or_else(|_| "CrcProcessorCL,FpDivSqrtCL".to_string());
    let engines = std::env::var("RATCHET_FORMAL_UNKNOWNS_ENGINES")
        .unwrap_or_else(|_| "z3,cvc5".to_string());
    for name in targets.split(" , ".trim()) {
        let (enc, _) = corpus_enc(name);
        let dut = emit_dut(name);
        let inv = invariant_for(name);
        for group in ["corr_rnext", "corr_io"] {
            let mut i = 0usize;
            loop {
                let slice = format!("{group}[{i}]");
                let miter = match ratchet_formal::refine::emit_miter_sliced(
                    &enc,
                    &dut.sv,
                    &dut.module,
                    &dut.ports,
                    &dut.signals,
                    inv.as_ref(),
                    &slice,
                ) {
                    Ok(m) => m,
                    Err(e) => {
                        println!("{name} {group}: {i} clauses ({e})");
                        break;
                    }
                };
                for engine in engines.split(" , ".trim()) {
                    let (v, t, out) = sby_run(
                        &format!("{name}-{slice}"),
                        &miter.sv,
                        &miter.top,
                        "prove",
                        4,
                        engine,
                        60,
                    );
                    println!(
                        "{name} slice={slice} prove {engine} {v} {:.1}s",
                        t.as_secs_f64()
                    );
                    assert_ne!(v, "FAIL", "{name} {slice} {engine} FAIL\n{out}");
                }
                i += 1;
            }
        }
    }
}

/// CrcProcessorCL C3 proven pair-required under the
/// flattened+optimized sby script (`refine::sby_config`):
/// full miter prove PASS z3+cvc5 and BMC base PASS z3 at
/// the original 60 s/engine cap. Differential control:
/// the same miter with `corr_io` negated must FAIL both
/// engines under the same script, so flatten/opt does
/// not mask assertions. FpDivSqrtCL legs under the same
/// script + strengthened invariant stay Unknown at cap
/// (env-gated sweep; measured in the FORMAL_C3
/// addendum, no PASS claimed).
#[test]
fn unknowns_c3_crc_opt_proven() {
    if tool_gate("unknowns_c3_crc_opt_proven", "RATCHET_FORMAL_SBY", "sby").is_none() {
        return;
    }
    let (enc, _) = corpus_enc("CrcProcessorCL");
    let dut = emit_dut("CrcProcessorCL");
    let miter = ratchet_formal::refine::emit_miter(
        &enc,
        &dut.sv,
        &dut.module,
        &dut.ports,
        &dut.signals,
        None,
    )
    .unwrap();
    for engine in ["z3", "cvc5"] {
        let (v, t, out) = sby_run(
            "CrcProcessorCL-opt",
            &miter.sv,
            &miter.top,
            "prove",
            4,
            engine,
            60,
        );
        println!("CrcProcessorCL full prove {engine} {v} {:.1}s", t.as_secs_f64());
        assert_eq!(v, "PASS", "CrcProcessorCL prove {engine}\n{out}");
    }
    let (v, t, out) = sby_run(
        "CrcProcessorCL-opt",
        &miter.sv,
        &miter.top,
        "bmc",
        6,
        "z3",
        60,
    );
    println!("CrcProcessorCL bmc z3 {v} {:.1}s", t.as_secs_f64());
    assert_eq!(v, "PASS", "CrcProcessorCL bmc\n{out}");
    // Negative control: negated corr_io assertion.
    let mutated = miter.sv.replace("assert (corr_io);", "assert (!corr_io);");
    assert_ne!(mutated, miter.sv, "mutation must apply");
    for engine in ["z3", "cvc5"] {
        let (v, t, out) = sby_run(
            "CrcProcessorCL-opt-mut",
            &mutated,
            &miter.top,
            "prove",
            4,
            engine,
            60,
        );
        println!(
            "CrcProcessorCL mutated prove {engine} {v} {:.1}s",
            t.as_secs_f64()
        );
        assert_eq!(v, "FAIL", "mutated CrcProcessorCL prove {engine}\n{out}");
    }
}

/// Slang-frontend sby run: same cap/verdict shape as
/// `sby_run`, script from `refine::sby_config_slang` over
/// `refine::slang_compatible_sv` text.
fn sby_run_slang(
    tag: &str,
    sv: &str,
    top: &str,
    mode: &str,
    depth: u32,
    engine: &str,
    timeout_s: u64,
) -> (String, Duration, String) {
    let Some(sby) = tool_gate("unknowns_c3_slang", "RATCHET_FORMAL_SBY", "sby") else {
        return ("SKIP".to_string(), Duration::ZERO, String::new());
    };
    let dir: PathBuf = std::env::temp_dir().join(format!(
        "ratchet-unknowns-slang-{tag}-{mode}-{engine}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("design.sv"),
        ratchet_formal::refine::slang_compatible_sv(sv),
    )
    .unwrap();
    let cfg = ratchet_formal::refine::sby_config_slang(top, mode, depth, engine);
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
        Duration::from_secs(timeout_s),
        &[("PATH", path)],
    );
    let v = if run.timed_out {
        "UNKNOWN"
    } else if run.success {
        "PASS"
    } else {
        "FAIL"
    };
    (
        v.to_string(),
        run.elapsed,
        format!("{}\n{}", run.stdout, run.stderr),
    )
}

/// Slang frontend differential: CrcProcessorCL full miter
/// proves under slang with the pair engines at the original
/// 60 s/engine cap (same verdict as the yosys frontend in
/// `unknowns_c3_crc_opt_proven`), and the negated-`corr_io`
/// mutant FAILs both engines under slang, so the frontend
/// change does not mask assertions.
#[test]
fn unknowns_c3_slang_differential() {
    if tool_gate("unknowns_c3_slang_differential", "RATCHET_FORMAL_SBY", "sby").is_none() {
        return;
    }
    let (enc, _) = corpus_enc("CrcProcessorCL");
    let dut = emit_dut("CrcProcessorCL");
    let miter = ratchet_formal::refine::emit_miter(
        &enc,
        &dut.sv,
        &dut.module,
        &dut.ports,
        &dut.signals,
        None,
    )
    .unwrap();
    for engine in ["z3", "cvc5"] {
        let (v, t, out) = sby_run_slang(
            "CrcProcessorCL-slang",
            &miter.sv,
            &miter.top,
            "prove",
            4,
            engine,
            60,
        );
        println!(
            "CrcProcessorCL slang prove {engine} {v} {:.1}s",
            t.as_secs_f64()
        );
        assert_eq!(v, "PASS", "CrcProcessorCL slang prove {engine}\n{out}");
    }
    let mutated = miter.sv.replace("assert (corr_io);", "assert (!corr_io);");
    assert_ne!(mutated, miter.sv, "mutation must apply");
    for engine in ["z3", "cvc5"] {
        let (v, t, out) = sby_run_slang(
            "CrcProcessorCL-slang-mut",
            &mutated,
            &miter.top,
            "prove",
            4,
            engine,
            60,
        );
        println!(
            "CrcProcessorCL slang mutated prove {engine} {v} {:.1}s",
            t.as_secs_f64()
        );
        assert_eq!(v, "FAIL", "mutated CrcProcessorCL slang {engine}\n{out}");
    }
}

/// SSA combinational transform differential: a small
/// proven component's full miter proves under the SSA
/// text + muxtree script, and the negated-clause mutant
/// still FAILs, so the transform neither masks faults
/// nor changes the verdict. Refusals are named:
/// unparsed combinational line, latch-risk variable,
/// `assume:inv` with no supplied invariant.
#[test]
fn unknowns_c3_ssa_differential() {
    let bad = "module M (input logic clk);\n    logic x;\n    always_comb begin : once_phase\n        x = clk;\n        case (x)\n        endcase\n    end\nendmodule\n";
    let err = ratchet_formal::refine::ssa_comb_sv(bad).unwrap_err();
    assert!(err.contains("unparsed comb line"), "{err}");
    let latch = "module M (input logic clk);\n    logic x;\n    always_comb begin : once_phase\n        if (clk) begin\n            x = 1'b1;\n        end\n    end\nendmodule\n";
    let err = ratchet_formal::refine::ssa_comb_sv(latch).unwrap_err();
    assert!(err.contains("latch-risk"), "{err}");
    let (enc, _) = corpus_enc("PipeValidCL");
    let dut = emit_dut("PipeValidCL");
    let err = ratchet_formal::refine::emit_miter_sliced(
        &enc, &dut.sv, &dut.module, &dut.ports, &dut.signals, None,
        "corr_io+assume:inv",
    )
    .err()
    .expect("assume:inv without invariant must refuse");
    assert!(err.contains("assume:inv"), "{err}");
    if tool_gate("unknowns_c3_ssa_differential", "RATCHET_FORMAL_SBY", "sby").is_none() {
        return;
    }
    let miter = ratchet_formal::refine::emit_miter(
        &enc, &dut.sv, &dut.module, &dut.ports, &dut.signals, None,
    )
    .unwrap();
    let ssa = ratchet_formal::refine::ssa_comb_sv(
        &ratchet_formal::refine::slang_compatible_sv(&miter.sv),
    )
    .unwrap();
    assert!(!ssa.contains("always_comb"), "SSA text must have no combinational processes");
    for engine in ["bitwuzla", "boolector"] {
        let (v, t, out) = sby_run_slang_ssa(
            "PipeValidCL-ssa", &miter.sv, &miter.top, "prove", 2, engine, 60,
        );
        println!("PipeValidCL ssa prove {engine} {v} {:.1}s", t.as_secs_f64());
        assert_eq!(v, "PASS", "PipeValidCL ssa prove {engine}\n{out}");
    }
    let mutated = miter.sv.replace("assert (corr_io);", "assert (!corr_io);");
    assert_ne!(mutated, miter.sv, "mutation must apply");
    let (v, t, out) = sby_run_slang_ssa(
        "PipeValidCL-ssa-mut", &mutated, &miter.top, "bmc", 6, "bitwuzla", 60,
    );
    println!("PipeValidCL ssa mutated bmc6 bitwuzla {v} {:.1}s", t.as_secs_f64());
    assert_eq!(v, "FAIL", "mutated PipeValidCL ssa\n{out}");
}

/// FpDivSqrtCL C3 under the slang frontend with the bounds
/// invariant: depth-2 k-induction (basecase + one-transition
/// induction; the bounds invariant is the preservation
/// content) and BMC-6 base, at the original 60 s/engine cap.
/// Engines bitwuzla+yices PASS measured 2026-12-25; the
/// z3/cvc5 legs remain Unknown at cap (induction cone).
/// Under the engine-pair ruling (2026-12-25, any two
/// independent engines) these legs count proven -- see
/// `unknowns_c3_engine_pair_ruling`. This test pins the
/// bitwuzla/yices proof and the
/// signed-division reference spelling it exposed: with the
/// pre-fix `expr_to_sv` bvsdiv form the basecase FAILed at
/// step 2 (`eng.exp` -1 vs 0x7fffffff).
#[test]
fn unknowns_c3_fpdivsqrt_slang() {
    if tool_gate("unknowns_c3_fpdivsqrt_slang", "RATCHET_FORMAL_SBY", "sby").is_none() {
        return;
    }
    // Heavy legs (four ~40 s solver runs): env-gated like
    // the other Unknown sweeps so the default suite stays
    // load-robust; measured PASS 2026-12-25 debug profile.
    if std::env::var_os("RATCHET_FORMAL_FPDIV_SLANG").is_none() {
        println!("unknowns_c3_fpdivsqrt_slang: skip (set RATCHET_FORMAL_FPDIV_SLANG=1)");
        return;
    }
    let (enc, _) = corpus_enc("FpDivSqrtCL");
    let dut = emit_dut("FpDivSqrtCL");
    let inv = invariant_for("FpDivSqrtCL");
    let miter = ratchet_formal::refine::emit_miter(
        &enc,
        &dut.sv,
        &dut.module,
        &dut.ports,
        &dut.signals,
        inv.as_ref(),
    )
    .unwrap();
    for engine in ["bitwuzla", "yices"] {
        let (v, t, out) = sby_run_slang(
            "FpDivSqrtCL-slang",
            &miter.sv,
            &miter.top,
            "prove",
            2,
            engine,
            60,
        );
        println!(
            "FpDivSqrtCL slang prove2 {engine} {v} {:.1}s",
            t.as_secs_f64()
        );
        assert_eq!(v, "PASS", "FpDivSqrtCL slang prove2 {engine}\n{out}");
    }
    let (v, t, out) = sby_run_slang(
        "FpDivSqrtCL-slang",
        &miter.sv,
        &miter.top,
        "bmc",
        6,
        "bitwuzla",
        60,
    );
    println!("FpDivSqrtCL slang bmc6 bitwuzla {v} {:.1}s", t.as_secs_f64());
    assert_eq!(v, "PASS", "FpDivSqrtCL slang bmc6 bitwuzla\n{out}");
    // Negative control: negated corr_io must FAIL under
    // slang (frontend/invariant do not mask assertions).
    let mutated = miter.sv.replace("assert (corr_io);", "assert (!corr_io);");
    assert_ne!(mutated, miter.sv, "mutation must apply");
    let (v, t, out) = sby_run_slang(
        "FpDivSqrtCL-slang-mut",
        &mutated,
        &miter.top,
        "bmc",
        6,
        "bitwuzla",
        60,
    );
    println!(
        "FpDivSqrtCL slang mutated bmc6 bitwuzla {v} {:.1}s",
        t.as_secs_f64()
    );
    assert_eq!(v, "FAIL", "mutated FpDivSqrtCL slang\n{out}");
}

/// ExecuteCL/GearboxCL C3 re-measure under the slang
/// frontend (2026-12-25), after the signed-division
/// reference spelling fix: full miter prove depth 4 and
/// BMC depth 6, pair-required z3+cvc5 at the original
/// 60 s/engine cap. A timeout is Unknown, tabled, never
/// green; a FAIL on the unmutated miter is a real
/// divergence and fails this test. Differential control:
/// negated `corr_io` must FAIL BMC both engines under
/// slang, so the frontend does not mask assertions.
/// Heavy legs env-gated like the other Unknown sweeps.
#[test]
fn unknowns_c3_execute_gearbox_slang() {
    if tool_gate("unknowns_c3_execute_gearbox_slang", "RATCHET_FORMAL_SBY", "sby").is_none() {
        return;
    }
    if std::env::var_os("RATCHET_FORMAL_SLANG_REMEASURE").is_none() {
        println!("unknowns_c3_execute_gearbox_slang: skip (set RATCHET_FORMAL_SLANG_REMEASURE=1)");
        return;
    }
    for name in ["ExecuteCL", "GearboxCL"] {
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
        .unwrap();
        for (mode, depth) in [("prove", 4), ("bmc", 6)] {
            for engine in ["z3", "cvc5"] {
                let (v, t, out) = sby_run_slang(
                    &format!("{name}-slang"),
                    &miter.sv,
                    &miter.top,
                    mode,
                    depth,
                    engine,
                    60,
                );
                println!("{name} slang {mode}{depth} {engine} {v} {:.1}s", t.as_secs_f64());
                assert_ne!(v, "FAIL", "{name} slang {mode} {engine} divergence\n{out}");
            }
        }
        let mutated = miter.sv.replace("assert (corr_io);", "assert (!corr_io);");
        assert_ne!(mutated, miter.sv, "mutation must apply");
        for engine in ["z3", "cvc5"] {
            let (v, t, out) = sby_run_slang(
                &format!("{name}-slang-mut"),
                &mutated,
                &miter.top,
                "bmc",
                6,
                engine,
                60,
            );
            println!("{name} slang mutated bmc6 {engine} {v} {:.1}s", t.as_secs_f64());
            assert_eq!(v, "FAIL", "mutated {name} slang {engine}\n{out}");
        }
        // GearboxCL proves depth-2 and BMC-6 under
        // bitwuzla (~5 s each, measured 2026-12-25); one
        // engine alone never counts proven under the
        // engine-pair ruling -- second-engine legs are
        // probed in `unknowns_c3_engine_pair_second_probe`.
        // ExecuteCL
        // bitwuzla/yices legs stay Unknown at cap.
        if name == "GearboxCL" {
            for (mode, depth) in [("prove", 2), ("bmc", 6)] {
                let (v, t, out) = sby_run_slang(
                    &format!("{name}-slang"),
                    &miter.sv,
                    &miter.top,
                    mode,
                    depth,
                    "bitwuzla",
                    60,
                );
                println!("{name} slang {mode}{depth} bitwuzla {v} {:.1}s", t.as_secs_f64());
                assert_eq!(v, "PASS", "{name} slang {mode} bitwuzla\n{out}");
            }
        }
    }
}

/// Signed-div census re-verification (2026-12-25): the
/// `expr_to_sv` bvsdiv/bvsrem/bvashr spelling fix (cast
/// hugs the operation; SV signedness propagates through
/// ternary branches, and the div/rem zero-guard ternary
/// alone poisoned the pre-fix form in every context --
/// measured iverilog: root `-2/2 = 0x7fffffff`,
/// `-7%2 = 1`; bvashr wrong only under a propagating
/// ancestor). Census over all 60 corpus transition
/// systems (`examples/signdiv_census.rs`): exactly three
/// components carry a signed op in the reference step,
/// one `bvsdiv` each, all under ternary branches --
/// ExecuteCL, TopPipelineCL, FpDivSqrtCL; no
/// bvsrem/bvashr anywhere in the corpus. The other 57
/// reference modules are byte-identical pre/post fix, so
/// no other C3 verdict is touched. TopPipelineCL is
/// SV-emission-refused (never spelled); FpDivSqrtCL was
/// re-measured post-fix in the slang addendum. ExecuteCL
/// is the one exposed verdict re-run here (env-gated
/// heavy legs, original 60 s/engine cap, prove depth 4
/// pair-required + BMC depth 6).
#[test]
fn unknowns_c3_signdiv_census() {
    fn count(e: &Expr, under_ite: bool, out: &mut Vec<(&'static str, bool)>) {
        match e {
            Expr::Bool(_) | Expr::Bv(..) | Expr::Var(..) => {}
            Expr::Not(a) | Expr::BvNot(a) | Expr::BvNeg(a) => count(a, under_ite, out),
            Expr::And(v) | Expr::Or(v) => {
                for x in v {
                    count(x, under_ite, out);
                }
            }
            Expr::Implies(a, b) | Expr::Eq(a, b) | Expr::Concat(a, b) => {
                count(a, under_ite, out);
                count(b, under_ite, out);
            }
            Expr::Ite(c, a, b) => {
                count(c, under_ite, out);
                count(a, true, out);
                count(b, true, out);
            }
            Expr::BvBin(op, a, b) => {
                if matches!(*op, "bvsdiv" | "bvsrem" | "bvashr") {
                    out.push((op, under_ite));
                }
                count(a, under_ite, out);
                count(b, under_ite, out);
            }
            Expr::BvCmp(_, a, b) => {
                count(a, under_ite, out);
                count(b, under_ite, out);
            }
            Expr::ZExt(a, _) | Expr::SExt(a, _) | Expr::Extract(a, ..) => {
                count(a, under_ite, out)
            }
                        Expr::App(_, args, _) | Expr::DataApp(_, args, _) => {
                for x in args {
                    count(x, under_ite, out);
                }
            }
            Expr::Forall(_, body) | Expr::Exists(_, body) => {
                count(body, under_ite, out)
            }
        }
    }
    let mut exposed: Vec<(&str, Vec<(&'static str, bool)>)> = Vec::new();
    for entry in STDLIB_CORPUS {
        let enc = encode_corpus_entry(entry)
            .unwrap_or_else(|e| panic!("encode {}: {e}", entry.name));
        let mut out = Vec::new();
        for a in &enc.ts.step {
            count(&a.expr, false, &mut out);
        }
        if !out.is_empty() {
            exposed.push((entry.name, out));
        }
    }
    assert_eq!(
        exposed,
        vec![
            ("ExecuteCL", vec![("bvsdiv", true)]),
            ("TopPipelineCL", vec![("bvsdiv", true)]),
            ("FpDivSqrtCL", vec![("bvsdiv", true)]),
        ],
        "signed-op census changed; re-verify exposed C3 verdicts"
    );
    // Spelling gate: the cast hugs the operation for all
    // three ops (pre-fix forms divided/shifted unsigned
    // under a ternary).
    let vars = |n: &str, s: ratchet_formal::smt::Sort| {
        let w = match s {
            ratchet_formal::smt::Sort::Bv(w) => w,
            _ => 32,
        };
        Ok::<(String, u32), String>((n.to_string(), w))
    };
    let a = Expr::bv_var("a", 32);
    let b = Expr::bv_var("b", 32);
    for (e, want) in [
        (
            Expr::sdiv(a.clone(), b.clone()),
            "$unsigned($signed(a) / $signed(b))",
        ),
        (
            Expr::srem(a.clone(), b.clone()),
            "$unsigned($signed(a) % $signed(b))",
        ),
        (Expr::ashr(a, b), "$unsigned($signed(a) >>> b)"),
    ] {
        let (sv, _) = ratchet_formal::sv::expr_to_sv(&e, &vars, Some(32)).unwrap();
        assert!(sv.contains(want), "spelling {sv} must contain {want}");
    }
    // ExecuteCL exposed-verdict re-run, env-gated heavy
    // legs at the original cap; no FAIL is the gate,
    // PASS/UNKNOWN printed for the addendum.
    if std::env::var_os("RATCHET_FORMAL_SIGNDIV").is_none() {
        println!("unknowns_c3_signdiv_census: ExecuteCL legs skip (set RATCHET_FORMAL_SIGNDIV=1)");
        return;
    }
    if tool_gate("unknowns_c3_signdiv_census", "RATCHET_FORMAL_SBY", "sby").is_none() {
        return;
    }
    let (enc, _) = corpus_enc("ExecuteCL");
    let dut = emit_dut("ExecuteCL");
    let inv = invariant_for("ExecuteCL");
    let miter = ratchet_formal::refine::emit_miter(
        &enc,
        &dut.sv,
        &dut.module,
        &dut.ports,
        &dut.signals,
        inv.as_ref(),
    )
    .unwrap();
    assert!(
        miter.sv.contains("$unsigned($signed("),
        "ExecuteCL reference must carry the hug spelling"
    );
    for engine in ["z3", "cvc5"] {
        let (v, t, out) = sby_run(
            "ExecuteCL-signdiv",
            &miter.sv,
            &miter.top,
            "prove",
            4,
            engine,
            60,
        );
        println!("ExecuteCL signdiv prove {engine} {v} {:.1}s", t.as_secs_f64());
        assert_ne!(v, "FAIL", "ExecuteCL signdiv prove {engine} FAIL\n{out}");
    }
    let (v, t, out) = sby_run(
        "ExecuteCL-signdiv",
        &miter.sv,
        &miter.top,
        "bmc",
        6,
        "z3",
        60,
    );
    println!("ExecuteCL signdiv bmc z3 {v} {:.1}s", t.as_secs_f64());
    assert_ne!(v, "FAIL", "ExecuteCL signdiv bmc FAIL\n{out}");
}

/// PacketFifoCL invariant per-clause step preservation,
/// pair-required (the invariant the C3 miter assumes;
/// without it correspondence prove FAILs both engines
/// with basecase PASS).
#[test]
fn unknowns_c3_refused_class_invariant() {
    if !solver_gate("unknowns_c3_refused_class_invariant") {
        return;
    }
    set_c1_cap();
    let (enc, _) = corpus_enc("PacketFifoCL");
    let inv = packet_fifo_invariant();
    let full = Expr::and(vec![inv_of(&enc), inv.clone()]);
    assert_init_holds("PacketFifoCL", &enc, &full);
    let clauses = match &inv {
        Expr::And(v) => v.clone(),
        _ => vec![inv.clone()],
    };
    for (i, clause) in clauses.iter().enumerate() {
        let p = enc.ts.prove_step_sliced(
            &BTreeMap::new(),
            &[full.clone()],
            &[],
            &[clause.clone()],
        );
        assert_unsat(&format!("PacketFifoCL step[clause {i}]"), &p);
    }
    // Negative control: dropping the pending-acceptance
    // clauses makes the level bound non-inductive (SAT).
    let weak = Expr::and(
        clauses
            .iter()
            .filter(|c| {
                !format!("{c:?}").contains("in_req.valid")
            })
            .cloned()
            .collect(),
    );
    let weak_full = Expr::and(vec![inv_of(&enc), weak]);
    let level = Expr::ule(Expr::bv_var("pay_level", 32), Expr::bv(4, 32));
    let p = enc.ts.prove_step_sliced(
        &BTreeMap::new(),
        &[weak_full],
        &[],
        &[level],
    );
    assert_sat("PacketFifoCL weak-invariant level control", &p);
}

/// Refused-class C3 legs (2026-12-25), env-gated heavy:
/// full miters for the six formerly refused components at
/// the original 60 s/engine cap, prove depth 4 both
/// engines + BMC depth 6 z3. Asserts no FAIL and
/// DownConverterCL proven; PASS/UNKNOWN printed for the
/// FORMAL_C3 addendum (load-sensitive Unknowns tabled,
/// never green).
#[test]
fn unknowns_c3_refused_class() {
    if std::env::var("RATCHET_FORMAL_C3REF").is_err() {
        println!("SKIP unknowns_c3_refused_class (set RATCHET_FORMAL_C3REF=1)");
        return;
    }
    for name in [
        "ArbiterCL",
        "UpConverterCL",
        "DownConverterCL",
        "PacketFifoCL",
        "MultiplierCL",
        "PacketDispatcherCL",
    ] {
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
        let mut verdicts = Vec::new();
        for engine in ["z3", "cvc5"] {
            let (v, t, out) = sby_run(
                &format!("{name}-refused"),
                &miter.sv,
                &miter.top,
                "prove",
                4,
                engine,
                60,
            );
            println!("{name} prove {engine} {v} {:.1}s", t.as_secs_f64());
            assert_ne!(v, "FAIL", "{name} prove {engine} FAIL\n{out}");
            verdicts.push(v);
        }
        let (v, t, out) = sby_run(
            &format!("{name}-refused"),
            &miter.sv,
            &miter.top,
            "bmc",
            6,
            "z3",
            60,
        );
        println!("{name} bmc z3 {v} {:.1}s", t.as_secs_f64());
        assert_ne!(v, "FAIL", "{name} bmc FAIL\n{out}");
        verdicts.push(v);
        if name == "DownConverterCL" {
            assert!(
                verdicts.iter().all(|v| v == "PASS"),
                "DownConverterCL must prove pair-required + BMC: {verdicts:?}"
            );
        }
    }
}

/// Frontend selection for the Unknown-13 decomposition:
/// `yosys` (default; flattened-opt script, the CrcProcessorCL
/// closure route) or `slang` (read_slang, the FpDivSqrtCL
/// route). Measured 2026-12-25: PseudoLruCL under slang
/// spends ~30 s of the 60 s cap in the frontend alone and
/// every leg including the mutated control is Unknown, so
/// the yosys frontend is the first decomposition axis for
/// the arbiter/LRU shapes and slang the second.
fn c3unk_run(
    tag: &str,
    sv: &str,
    top: &str,
    mode: &str,
    depth: u32,
    engine: &str,
) -> (String, Duration, String) {
    if std::env::var("RATCHET_FORMAL_C3UNK_FRONTEND").as_deref() == Ok("slang") {
        sby_run_slang(tag, sv, top, mode, depth, engine, 60)
    } else {
        sby_run(tag, sv, top, mode, depth, engine, 60)
    }
}

/// C3 Unknown-13 decomposition (2026-12-25): the ten
/// Unknowns not yet re-measured under the flattened-opt
/// script that closed CrcProcessorCL (arbiter family +
/// LRU shapes; ExecuteCL, GearboxCL, FpDivSqrtCL were
/// re-measured in the slang addenda and stay Unknown
/// pair-required). Axes, all at the original 60 s/engine
/// cap: frontend (`RATCHET_FORMAL_C3UNK_FRONTEND=yosys`
/// default flattened-opt, or `slang`), bounds invariant
/// (`invariant_for`: arbiter index/count, LRU packed-state
/// mask), prove/BMC depth
/// (`RATCHET_FORMAL_C3UNK_PROVE_DEPTH`/`_BMC_DEPTH`,
/// defaults 4/6; a reduced-depth FAIL is an induction
/// failure, tabled, not a divergence), and engine
/// (`RATCHET_FORMAL_C3UNK_ENGINES`, default z3,cvc5;
/// bitwuzla/yices legs measured here count under the
/// engine-pair ruling 2026-12-25 -- re-verified counted
/// in `unknowns_c3_engine_pair_ruling`). A timeout is
/// Unknown, tabled, never green;
/// an unmutated FAIL at depth 4 is a real divergence.
/// Differential control per component: negated `corr_io`
/// BMC-6 -- must FAIL where the selected engines prove,
/// must not PASS anywhere (an Unknown mutant leg is an
/// inconclusive control, recorded as such). Heavy legs
/// env-gated like the other Unknown sweeps; targets via
/// RATCHET_FORMAL_C3UNK_TARGETS=Name,Name. Measured
/// verdicts in docs/FORMAL_C3.md (Unknown-13 addendum).
#[test]
fn unknowns_c3_unknown13_decomp() {
    if tool_gate("unknowns_c3_unknown13_decomp", "RATCHET_FORMAL_SBY", "sby").is_none() {
        return;
    }
    if std::env::var_os("RATCHET_FORMAL_C3UNK").is_none() {
        println!("unknowns_c3_unknown13_decomp: skip (set RATCHET_FORMAL_C3UNK=1)");
        return;
    }
    let targets = std::env::var("RATCHET_FORMAL_C3UNK_TARGETS").unwrap_or_else(|_| {
        "ChiselRrArbiterCL,ChiselLockingArbiterCL,ChiselLockingRrArbiterCL,\
         ChiselLockUntilReleaseRrArbiterCL,CcStreamArbiterCL,PacketArbiterCL,\
         PseudoLruCL,TrueLruCL,SeqPlruCL,SetAssocLruCL"
            .to_string()
    });
    let prove_depth: u32 = std::env::var("RATCHET_FORMAL_C3UNK_PROVE_DEPTH")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(4);
    let bmc_depth: u32 = std::env::var("RATCHET_FORMAL_C3UNK_BMC_DEPTH")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(6);
    for name in targets.split(',') {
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
        let engines: Vec<String> = std::env::var("RATCHET_FORMAL_C3UNK_ENGINES")
            .unwrap_or_else(|_| "z3,cvc5".to_string())
            .split(',')
            .map(|e| e.to_string())
            .collect();
        let mut pair_proven = true;
        for engine in &engines {
            let (v, t, out) = c3unk_run(
                &format!("{name}-c3unk"),
                &miter.sv,
                &miter.top,
                "prove",
                prove_depth,
                engine,
            );
            println!(
                "{name} c3unk prove{prove_depth} {engine} {v} {:.1}s",
                t.as_secs_f64()
            );
            if prove_depth >= 4 {
                assert_ne!(v, "FAIL", "{name} prove {engine} divergence\n{out}");
            }
            pair_proven &= v == "PASS";
        }
        let (v, t, out) = c3unk_run(
            &format!("{name}-c3unk"),
            &miter.sv,
            &miter.top,
            "bmc",
            bmc_depth,
            &engines[0],
        );
        println!(
            "{name} c3unk bmc{bmc_depth} {} {v} {:.1}s",
            engines[0],
            t.as_secs_f64()
        );
        assert_ne!(v, "FAIL", "{name} bmc divergence\n{out}");
        let mutated = miter.sv.replace("assert (corr_io);", "assert (!corr_io);");
        assert_ne!(mutated, miter.sv, "{name} mutation must apply");
        for engine in &engines {
            let (v, t, out) = c3unk_run(
                &format!("{name}-c3unk-mut"),
                &mutated,
                &miter.top,
                "bmc",
                6,
                engine,
            );
            println!(
                "{name} c3unk mutated bmc6 {engine} {v} {:.1}s",
                t.as_secs_f64()
            );
            // Differential control: where the pair proves,
            // the mutant must FAIL (frontend/invariant do
            // not mask assertions); where the cone is
            // Unknown at cap the mutant leg is itself
            // Unknown and only must not PASS -- recorded
            // as an inconclusive control in the addendum.
            if pair_proven {
                assert_eq!(v, "FAIL", "mutated {name} {engine}\n{out}");
            } else {
                assert_ne!(v, "PASS", "mutated {name} {engine} masked\n{out}");
            }
        }
    }
}

/// Group-slice decomposition for Unknown-13 components
/// whose full miter stays Unknown under slang: per-group
/// sliced miters (`emit_miter_sliced`, hypothesis
/// retained) under the slang frontend, prove depth 4
/// pair-required, BMC depth 6 z3, original 60 s/engine
/// cap. Conjunction of slice PASS verdicts is exactly
/// the full-miter PASS. Env-gated; targets via
/// RATCHET_FORMAL_C3UNK_SLICE_TARGETS=Name:slice,slice;Name:...
#[test]
fn unknowns_c3_unknown13_slices() {
    if tool_gate("unknowns_c3_unknown13_slices", "RATCHET_FORMAL_SBY", "sby").is_none() {
        return;
    }
    if std::env::var_os("RATCHET_FORMAL_C3UNK").is_none() {
        println!("unknowns_c3_unknown13_slices: skip (set RATCHET_FORMAL_C3UNK=1)");
        return;
    }
    let targets = std::env::var("RATCHET_FORMAL_C3UNK_SLICE_TARGETS").unwrap_or_else(|_| {
        "ChiselRrArbiterCL:corr_r,corr_rnext,corr_io,auto_inv;\
         PacketArbiterCL:corr_r,corr_rnext,corr_io,auto_inv;\
         PseudoLruCL:corr_r,corr_rnext,corr_io,auto_inv,inv;\
         TrueLruCL:corr_r,corr_rnext,corr_io,auto_inv,inv"
            .to_string()
    });
    for part in targets.split(';') {
        let (name, slices) = part.split_once(':').expect("Name:slices");
        let (enc, _) = corpus_enc(name);
        let dut = emit_dut(name);
        let inv = invariant_for(name);
        for slice in slices.split(',') {
            let miter = ratchet_formal::refine::emit_miter_sliced(
                &enc,
                &dut.sv,
                &dut.module,
                &dut.ports,
                &dut.signals,
                inv.as_ref(),
                slice,
            )
            .unwrap_or_else(|e| panic!("{name} slice {slice}: {e}"));
            let engines: Vec<String> = std::env::var("RATCHET_FORMAL_C3UNK_ENGINES")
                .unwrap_or_else(|_| "z3,cvc5".to_string())
                .split(",")
                .map(|e| e.to_string())
                .collect();
            for engine in &engines {
                let engine = engine.as_str();
                let (v, t, out) = c3unk_run(
                    &format!("{name}-{slice}-c3unk"),
                    &miter.sv,
                    &miter.top,
                    "prove",
                    4,
                    engine,
                );
                println!(
                    "{name} slice={slice} c3unk prove4 {engine} {v} {:.1}s",
                    t.as_secs_f64()
                );
                assert_ne!(v, "FAIL", "{name} {slice} {engine} FAIL\n{out}");
            }
            let (v, t, out) = c3unk_run(
                &format!("{name}-{slice}-c3unk"),
                &miter.sv,
                &miter.top,
                "bmc",
                6,
                &engines[0],
            );
            println!(
                "{name} slice={slice} c3unk bmc6 {} {v} {:.1}s",
                engines[0],
                t.as_secs_f64()
            );
            assert_ne!(v, "FAIL", "{name} {slice} bmc FAIL\n{out}");
        }
    }
}

/// Engine-pair ruling re-verification (2026-12-25, ruling
/// (a): pair-required = any two independent engines).
/// Counted legs at the original 60 s/engine cap for the
/// components whose z3/cvc5 legs are Unknown at cap but
/// two other independent engines PASS: FpDivSqrtCL
/// (slang, prove-2 bitwuzla+yices, BMC-6 bitwuzla) and
/// the five Chisel/CcStream arbiters (flattened-opt,
/// prove-4 bitwuzla+yices, BMC-6 bitwuzla), each with the
/// negated-`corr_io` mutant FAILing under bitwuzla (the
/// frontend/invariant do not mask assertions). Heavy legs
/// env-gated like the other Unknown sweeps; measured
/// verdicts and coverage counts in docs/FORMAL_C3.md
/// (engine-pair addendum). GearboxCL and PacketArbiterCL
/// counted legs are in the companion test below (their
/// second engines were measured there: PacketArbiterCL
/// yices, GearboxCL boolector -- a single engine's PASS
/// never counts).
#[test]
fn unknowns_c3_engine_pair_ruling() {
    if tool_gate("unknowns_c3_engine_pair_ruling", "RATCHET_FORMAL_SBY", "sby").is_none() {
        return;
    }
    if std::env::var_os("RATCHET_FORMAL_ENGPAIR").is_none() {
        println!("unknowns_c3_engine_pair_ruling: skip (set RATCHET_FORMAL_ENGPAIR=1)");
        return;
    }
    // Five arbiters: prove-4 two engines, BMC-6 + mutant
    // under bitwuzla.
    for name in [
        "ChiselRrArbiterCL",
        "ChiselLockingArbiterCL",
        "ChiselLockingRrArbiterCL",
        "ChiselLockUntilReleaseRrArbiterCL",
        "CcStreamArbiterCL",
    ] {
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
        for engine in ["bitwuzla", "yices"] {
            let (v, t, out) = sby_run(
                &format!("{name}-engpair"),
                &miter.sv,
                &miter.top,
                "prove",
                4,
                engine,
                60,
            );
            println!("{name} engpair prove4 {engine} {v} {:.1}s", t.as_secs_f64());
            assert_eq!(v, "PASS", "{name} prove4 {engine}\n{out}");
        }
        let (v, t, out) = sby_run(
            &format!("{name}-engpair"),
            &miter.sv,
            &miter.top,
            "bmc",
            6,
            "bitwuzla",
            60,
        );
        println!("{name} engpair bmc6 bitwuzla {v} {:.1}s", t.as_secs_f64());
        assert_eq!(v, "PASS", "{name} bmc6 bitwuzla\n{out}");
        let mutated = miter.sv.replace("assert (corr_io);", "assert (!corr_io);");
        assert_ne!(mutated, miter.sv, "{name} mutation must apply");
        let (v, t, out) = sby_run(
            &format!("{name}-engpair-mut"),
            &mutated,
            &miter.top,
            "bmc",
            6,
            "bitwuzla",
            60,
        );
        println!("{name} engpair mutated bmc6 bitwuzla {v} {:.1}s", t.as_secs_f64());
        assert_eq!(v, "FAIL", "mutated {name} bitwuzla\n{out}");
    }
    // FpDivSqrtCL: slang prove-2 two engines, BMC-6 +
    // mutant under bitwuzla (same legs as
    // unknowns_c3_fpdivsqrt_slang, now counted).
    let name = "FpDivSqrtCL";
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
    .unwrap();
    for engine in ["bitwuzla", "yices"] {
        let (v, t, out) = sby_run_slang(
            "FpDivSqrtCL-engpair",
            &miter.sv,
            &miter.top,
            "prove",
            2,
            engine,
            60,
        );
        println!("{name} engpair prove2 {engine} {v} {:.1}s", t.as_secs_f64());
        assert_eq!(v, "PASS", "{name} prove2 {engine}\n{out}");
    }
    let (v, t, out) = sby_run_slang(
        "FpDivSqrtCL-engpair",
        &miter.sv,
        &miter.top,
        "bmc",
        6,
        "bitwuzla",
        60,
    );
    println!("{name} engpair bmc6 bitwuzla {v} {:.1}s", t.as_secs_f64());
    assert_eq!(v, "PASS", "{name} bmc6 bitwuzla\n{out}");
    let mutated = miter.sv.replace("assert (corr_io);", "assert (!corr_io);");
    assert_ne!(mutated, miter.sv, "{name} mutation must apply");
    let (v, t, out) = sby_run_slang(
        "FpDivSqrtCL-engpair-mut",
        &mutated,
        &miter.top,
        "bmc",
        6,
        "bitwuzla",
        60,
    );
    println!("{name} engpair mutated bmc6 bitwuzla {v} {:.1}s", t.as_secs_f64());
    assert_eq!(v, "FAIL", "mutated {name} bitwuzla\n{out}");
}

/// Counted legs for the two shapes that were
/// single-engine under the old pair: PacketArbiterCL
/// (bitwuzla prove-4/BMC-6 PASS recorded; second engine
/// yices PASS measured 2026-12-25, cvc5 and boolector
/// also PASS printed) and GearboxCL (bitwuzla
/// prove-2/BMC-6 PASS recorded; yices Unknown at cap,
/// second engine boolector PASS measured 2026-12-25).
/// Under the engine-pair ruling both count proven.
/// Env-gated heavy legs, original 60 s/engine cap.
#[test]
fn unknowns_c3_engine_pair_second_probe() {
    if tool_gate("unknowns_c3_engine_pair_second_probe", "RATCHET_FORMAL_SBY", "sby").is_none() {
        return;
    }
    if std::env::var_os("RATCHET_FORMAL_ENGPAIR").is_none() {
        println!("unknowns_c3_engine_pair_second_probe: skip (set RATCHET_FORMAL_ENGPAIR=1)");
        return;
    }
    // PacketArbiterCL flattened-opt prove-4: bitwuzla
    // (counted leg of record) + cvc5/yices/boolector
    // second-engine candidates, BMC-6 + mutant bitwuzla.
    let name = "PacketArbiterCL";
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
    .unwrap();
    for engine in ["bitwuzla", "cvc5", "yices", "boolector"] {
        let (v, t, out) = sby_run(
            &format!("{name}-engpair"),
            &miter.sv,
            &miter.top,
            "prove",
            4,
            engine,
            60,
        );
        println!("{name} engpair prove4 {engine} {v} {:.1}s", t.as_secs_f64());
        assert_ne!(v, "FAIL", "{name} prove4 {engine} divergence\n{out}");
        if engine == "bitwuzla" || engine == "yices" {
            assert_eq!(v, "PASS", "{name} prove4 {engine} counted leg\n{out}");
        }
    }
    let (v, t, out) = sby_run(
        &format!("{name}-engpair"),
        &miter.sv,
        &miter.top,
        "bmc",
        6,
        "bitwuzla",
        60,
    );
    println!("{name} engpair bmc6 bitwuzla {v} {:.1}s", t.as_secs_f64());
    assert_eq!(v, "PASS", "{name} bmc6 bitwuzla\n{out}");
    let mutated = miter.sv.replace("assert (corr_io);", "assert (!corr_io);");
    assert_ne!(mutated, miter.sv, "{name} mutation must apply");
    let (v, t, out) = sby_run(
        &format!("{name}-engpair-mut"),
        &mutated,
        &miter.top,
        "bmc",
        6,
        "bitwuzla",
        60,
    );
    println!("{name} engpair mutated bmc6 bitwuzla {v} {:.1}s", t.as_secs_f64());
    assert_eq!(v, "FAIL", "mutated {name} bitwuzla\n{out}");
    // GearboxCL slang prove-2: bitwuzla (leg of record) +
    // yices/boolector second-engine candidates, BMC-6 +
    // mutant bitwuzla.
    let name = "GearboxCL";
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
    .unwrap();
    for engine in ["bitwuzla", "yices", "boolector"] {
        let (v, t, out) = sby_run_slang(
            &format!("{name}-engpair"),
            &miter.sv,
            &miter.top,
            "prove",
            2,
            engine,
            60,
        );
        println!("{name} engpair prove2 {engine} {v} {:.1}s", t.as_secs_f64());
        assert_ne!(v, "FAIL", "{name} prove2 {engine} divergence\n{out}");
        if engine == "bitwuzla" || engine == "boolector" {
            assert_eq!(v, "PASS", "{name} prove2 {engine} counted leg\n{out}");
        }
    }
    let (v, t, out) = sby_run_slang(
        &format!("{name}-engpair"),
        &miter.sv,
        &miter.top,
        "bmc",
        6,
        "bitwuzla",
        60,
    );
    println!("{name} engpair bmc6 bitwuzla {v} {:.1}s", t.as_secs_f64());
    assert_eq!(v, "PASS", "{name} bmc6 bitwuzla\n{out}");
    let mutated = miter.sv.replace("assert (corr_io);", "assert (!corr_io);");
    assert_ne!(mutated, miter.sv, "{name} mutation must apply");
    let (v, t, out) = sby_run_slang(
        &format!("{name}-engpair-mut"),
        &mutated,
        &miter.top,
        "bmc",
        6,
        "bitwuzla",
        60,
    );
    println!("{name} engpair mutated bmc6 bitwuzla {v} {:.1}s", t.as_secs_f64());
    assert_eq!(v, "FAIL", "mutated {name} bitwuzla\n{out}");
}

/// LRU C3 under the lean slang script (2026-12-25):
/// the four LRU Unknowns were frontend-bound, not
/// cone-bound -- `obligations_bad` spelled as one
/// 398k-char inlined disjunction (now constant-folded
/// + per-term wires in `refine::emit_miter`) and
/// `opt -full`/`prep` eating the cap after ~30 s of
/// `read_slang` DUT elaboration (lean script:
/// `refine::sby_config_slang_min`). Counted legs at
/// the original 60 s/engine cap, any two independent
/// engines (ruling 2026-12-25): PseudoLruCL and
/// TrueLruCL prove-4 PASS, BMC-6 PASS, negated
/// `corr_io` mutant FAILs BMC (frontend/script do not
/// mask assertions). SeqPlruCL/SetAssocLruCL DUT text
/// (3.0 MB/5.4 MB) elaborates >60 s alone under
/// read_slang, so their legs stay Unknown, tabled,
/// mutant inconclusive -- printed, never green.
/// Env-gated heavy legs; targets/engines selectable.
#[test]
fn unknowns_c3_lru_slang_min() {
    if tool_gate("unknowns_c3_lru_slang_min", "RATCHET_FORMAL_SBY", "sby").is_none() {
        return;
    }
    if std::env::var_os("RATCHET_FORMAL_LRU").is_none() {
        println!("unknowns_c3_lru_slang_min: skip (set RATCHET_FORMAL_LRU=1)");
        return;
    }
    let targets = std::env::var("RATCHET_FORMAL_LRU_TARGETS")
        .unwrap_or_else(|_| "PseudoLruCL,TrueLruCL".to_string());
    let engines: Vec<String> = std::env::var("RATCHET_FORMAL_LRU_ENGINES")
        .unwrap_or_else(|_| "bitwuzla,boolector".to_string())
        .split(',')
        .map(|e| e.to_string())
        .collect();
    for name in targets.split(',') {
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
        let counted = matches!(name, "PseudoLruCL" | "TrueLruCL");
        for engine in &engines {
            let (v, t, out) = sby_run_slang_min(
                &format!("{name}-lru"),
                &miter.sv,
                &miter.top,
                "prove",
                4,
                engine,
                60,
            );
            println!("{name} lru prove4 {engine} {v} {:.1}s", t.as_secs_f64());
            assert_ne!(v, "FAIL", "{name} prove4 {engine} divergence\n{out}");
            if counted {
                assert_eq!(v, "PASS", "{name} prove4 {engine} counted leg\n{out}");
            }
        }
        let (v, t, out) = sby_run_slang_min(
            &format!("{name}-lru"),
            &miter.sv,
            &miter.top,
            "bmc",
            6,
            &engines[0],
            60,
        );
        println!("{name} lru bmc6 {} {v} {:.1}s", engines[0], t.as_secs_f64());
        assert_ne!(v, "FAIL", "{name} bmc6 divergence\n{out}");
        if counted {
            assert_eq!(v, "PASS", "{name} bmc6 counted leg\n{out}");
        }
        let mutated = miter.sv.replace("assert (corr_io);", "assert (!corr_io);");
        assert_ne!(mutated, miter.sv, "{name} mutation must apply");
        let (v, t, out) = sby_run_slang_min(
            &format!("{name}-lru-mut"),
            &mutated,
            &miter.top,
            "bmc",
            6,
            &engines[0],
            60,
        );
        println!(
            "{name} lru mutated bmc6 {} {v} {:.1}s",
            engines[0],
            t.as_secs_f64()
        );
        assert_ne!(v, "PASS", "mutated {name} masked\n{out}");
        if counted {
            assert_eq!(v, "FAIL", "mutated {name} differential control\n{out}");
        }
    }
}

/// `sby_run_slang` under the lean script
/// (`refine::sby_config_slang_min`).
fn sby_run_slang_min(
    tag: &str,
    sv: &str,
    top: &str,
    mode: &str,
    depth: u32,
    engine: &str,
    timeout_s: u64,
) -> (String, Duration, String) {
    let Some(sby) = tool_gate("unknowns_c3_lru", "RATCHET_FORMAL_SBY", "sby") else {
        return ("SKIP".to_string(), Duration::ZERO, String::new());
    };
    let dir: PathBuf = std::env::temp_dir().join(format!(
        "ratchet-unknowns-slangmin-{tag}-{mode}-{engine}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("design.sv"),
        ratchet_formal::refine::slang_compatible_sv(sv),
    )
    .unwrap();
    let cfg = ratchet_formal::refine::sby_config_slang_min(top, mode, depth, engine);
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
        Duration::from_secs(timeout_s),
        &[("PATH", path)],
    );
    let v = if run.timed_out {
        "UNKNOWN"
    } else if run.success {
        "PASS"
    } else {
        "FAIL"
    };
    (
        v.to_string(),
        run.elapsed,
        format!("{}\n{}", run.stdout, run.stderr),
    )
}


fn sby_run_slang_fast(
    tag: &str,
    sv: &str,
    top: &str,
    mode: &str,
    depth: u32,
    engine: &str,
    timeout_s: u64,
) -> (String, Duration, String) {
    let Some(sby) = tool_gate("unknowns_c3_slang_fast", "RATCHET_FORMAL_SBY", "sby") else {
        return ("SKIP".to_string(), Duration::ZERO, String::new());
    };
    let dir: PathBuf = std::env::temp_dir().join(format!(
        "ratchet-unknowns-slangfast-{tag}-{mode}-{engine}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("design.sv"),
        ratchet_formal::refine::slang_compatible_sv(sv),
    )
    .unwrap();
    let cfg = ratchet_formal::refine::sby_config_slang_fast(top, mode, depth, engine);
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
        Duration::from_secs(timeout_s),
        &[("PATH", path)],
    );
    let v = if run.timed_out {
        "UNKNOWN"
    } else if run.success {
        "PASS"
    } else {
        "FAIL"
    };
    (
        v.to_string(),
        run.elapsed,
        format!("{}\n{}", run.stdout, run.stderr),
    )
}

fn sby_run_slang_optfull(
    tag: &str,
    sv: &str,
    top: &str,
    mode: &str,
    depth: u32,
    engine: &str,
    timeout_s: u64,
) -> (String, Duration, String) {
    let Some(sby) = tool_gate("unknowns_c3_slang_optfull", "RATCHET_FORMAL_SBY", "sby") else {
        return ("SKIP".to_string(), Duration::ZERO, String::new());
    };
    let dir: PathBuf = std::env::temp_dir().join(format!(
        "ratchet-unknowns-slangoptfull-{tag}-{mode}-{engine}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("design.sv"),
        ratchet_formal::refine::slang_compatible_sv(sv),
    )
    .unwrap();
    let cfg = ratchet_formal::refine::sby_config_slang_optfull(top, mode, depth, engine);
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
        Duration::from_secs(timeout_s),
        &[("PATH", path)],
    );
    let v = if run.timed_out {
        "UNKNOWN"
    } else if run.success {
        "PASS"
    } else {
        "FAIL"
    };
    (
        v.to_string(),
        run.elapsed,
        format!("{}\n{}", run.stdout, run.stderr),
    )
}

fn sby_run_slang_abc(
    tag: &str,
    sv: &str,
    top: &str,
    mode: &str,
    depth: u32,
    engine: &str,
    timeout_s: u64,
) -> (String, Duration, String) {
    let Some(sby) = tool_gate("unknowns_c3_slang_abc", "RATCHET_FORMAL_SBY", "sby") else {
        return ("SKIP".to_string(), Duration::ZERO, String::new());
    };
    let dir: PathBuf = std::env::temp_dir().join(format!(
        "ratchet-unknowns-slangabc-{tag}-{mode}-{engine}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("design.sv"),
        ratchet_formal::refine::slang_compatible_sv(sv),
    )
    .unwrap();
    let cfg = ratchet_formal::refine::sby_config_slang_abc(top, mode, depth, engine);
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
        Duration::from_secs(timeout_s),
        &[("PATH", path)],
    );
    let v = if run.timed_out {
        "UNKNOWN"
    } else if run.success {
        "PASS"
    } else {
        "FAIL"
    };
    (
        v.to_string(),
        run.elapsed,
        format!("{}\n{}", run.stdout, run.stderr),
    )
}

fn sby_run_slang_ssa_text(
    tag: &str,
    sv: &str,
    top: &str,
    mode: &str,
    depth: u32,
    engine: &str,
    timeout_s: u64,
) -> (String, Duration, String) {
    let Some(sby) = tool_gate("unknowns_c3_slang_ssa", "RATCHET_FORMAL_SBY", "sby") else {
        return ("SKIP".to_string(), Duration::ZERO, String::new());
    };
    let dir: PathBuf = std::env::temp_dir().join(format!(
        "ratchet-unknowns-slangssa-{tag}-{mode}-{engine}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("design.sv"), sv).unwrap();
    let cfg = ratchet_formal::refine::sby_config_slang_ssa(top, mode, depth, engine);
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
        Duration::from_secs(timeout_s),
        &[("PATH", path)],
    );
    let v = if run.timed_out {
        "UNKNOWN"
    } else if run.success {
        "PASS"
    } else {
        "FAIL"
    };
    (
        v.to_string(),
        run.elapsed,
        format!("{}\n{}", run.stdout, run.stderr),
    )
}


fn sby_run_slang_ssa(
    tag: &str,
    sv: &str,
    top: &str,
    mode: &str,
    depth: u32,
    engine: &str,
    timeout_s: u64,
) -> (String, Duration, String) {
    let ssa = ratchet_formal::refine::ssa_comb_sv(
        &ratchet_formal::refine::slang_compatible_sv(sv),
    )
    .unwrap_or_else(|e| panic!("{tag} ssa transform: {e}"));
    sby_run_slang_ssa_text(tag, &ssa, top, mode, depth, engine, timeout_s)
}

/// Unknown-5 strengthened invariant gate: init satisfies
/// each invariant and one tick preserves it sliced
/// pair-required under the auto-invariant, legality, no
/// fault obligation, and the same enum-tag
/// representability assumptions the miter packs on
/// environment leaves. A planted false conjunct fails
/// init, so the gate is not vacuous.
#[test]
fn unknowns_c3_unknown5_invariant_gate() {
    if !solver_gate("unknowns_c3_unknown5_invariant_gate") {
        return;
    }
    set_c1_cap();
    let targets = std::env::var("RATCHET_FORMAL_UNK5_INV_TARGETS").unwrap_or_else(|_| {
        "ExecuteCL,MultiplierCL,SeqPlruCL,SetAssocLruCL,TopPipelineCL".to_string()
    });
    for name in targets.split(',') {
        let (enc, _) = corpus_enc(name);
        let inv = invariant_for(name).unwrap_or_else(|| panic!("{name} invariant"));
        assert_init_holds(name, &enc, &inv);
        let env: Vec<Expr> = match name {
            "ExecuteCL" => vec![Expr::ult(
                Expr::bv_var("deq_in_site0_ret.instr.op.tag", 8),
                Expr::bv(7, 8),
            )],
            "MultiplierCL" => vec![Expr::ult(
                Expr::bv_var("issue_arg0.op.tag", 8),
                Expr::bv(8, 8),
            )],
            // LRU preservation is discharged without the
            // no-fault assumption (below), so the caller
            // precondition the safety legs use -- input
            // set/way indices in range -- is explicit env.
            "SeqPlruCL" | "SetAssocLruCL" => lru_bounds(name).1,
            _ => Vec::new(),
        };
        // LRU pair: z3 + bitwuzla (any two independent
        // engines). cvc5 is Unknown at the 20 s cap on
        // the state-clause helper cone even sliced and
        // case-split; bitwuzla discharges each clause in
        // well under a second. Timeout stays the env cap.
        let lru_cfg = {
            let mut cfg = SolverConfig::from_env()
                .unwrap_or_else(|e| panic!("solver configuration: {e}"));
            cfg.engines = vec![
                EngineConfig::new(EngineKind::Z3),
                EngineConfig::new(EngineKind::Bitwuzla),
            ];
            cfg
        };
        if std::env::var_os("RATCHET_FORMAL_UNK5_INV").is_none() {
            println!("{name} invariant preservation skip (set RATCHET_FORMAL_UNK5_INV=1)");
            continue;
        }
        // Per-clause preservation: whole-invariant goal
        // cone is the tabled Unknown cone; each clause
        // sliced against the full invariant assumption is
        // the decomposition that discharges.
        let clauses: Vec<Expr> = match &inv {
            Expr::And(cs) => cs.clone(),
            other => vec![other.clone()],
        };
        let clause_filter = std::env::var("RATCHET_FORMAL_UNK5_INV_CLAUSES").ok();
        for (i, clause) in clauses.iter().enumerate() {
            if let Some(f) = &clause_filter {
                if !f.split(',').any(|x| x == i.to_string()) {
                    continue;
                }
            }
            // LRU: the conditional query's slice is the
            // obligations cone (3,125 / 7,203 assignments;
            // state clauses z3 UNSAT, cvc5 Unknown at the
            // 20 s cap, SetAssoc transitive Unknown both).
            // Preservation in fact holds unconditionally
            // under the caller precondition, so the
            // goal-cone-only unconditional slice is the
            // decomposition that discharges pair-required
            // (z3+bitwuzla; cvc5 Unknown at cap on the
            // helper cone, sliced and case-split alike);
            // safety stays with the C1 legs.
            let p = if matches!(name, "SeqPlruCL" | "SetAssocLruCL") {
                enc.ts.prove_step_sliced_unconditional_with_config(
                    &BTreeMap::new(),
                    &[inv_of(&enc), inv.clone()],
                    &env,
                    std::slice::from_ref(clause),
                    &lru_cfg,
                )
            } else {
                enc.ts.prove_step_sliced(
                    &BTreeMap::new(),
                    &[inv_of(&enc), inv.clone()],
                    &env,
                    std::slice::from_ref(clause),
                )
            };
            if std::env::var_os("RATCHET_FORMAL_UNK5_INV_PROBE").is_some() {
                println!("{name} clause {i}: {}", p.summary());
            } else {
                assert_unsat(
                    &format!("{name} strengthened invariant step clause {i}"),
                    &p,
                );
            }
        }
    }
    // Negative control: a false conjunct fails init.
    let (enc, _) = corpus_enc("ExecuteCL");
    let bad = Expr::and(vec![
        invariant_for("ExecuteCL").unwrap(),
        Expr::eq(Expr::bv_var("div_rem", 32), Expr::bv(1, 32)),
    ]);
    let init: BTreeMap<String, u128> = enc
        .ts
        .init
        .iter()
        .map(|(n, e)| (n.clone(), e.eval(&BTreeMap::new())))
        .collect();
    assert_eq!(bad.eval(&init), 0, "planted invariant must fail init");
}

/// Differential gate for the unconditional slice:
/// on a clause both forms discharge (SeqPlruCL pending
/// not-consumed) verdicts agree pair-required and the
/// goal-cone slice is strictly smaller; a planted false
/// goal is SAT under the unconditional form, so dropping
/// the fault/legality cones does not vacuously discharge.
#[test]
fn unknowns_lru_preservation_unconditional_differential() {
    if !solver_gate("unknowns_lru_preservation_unconditional_differential") {
        return;
    }
    set_c1_cap();
    let (enc, _) = corpus_enc("SeqPlruCL");
    let inv = seq_plru_invariant();
    let env = lru_bounds("SeqPlruCL").1;
    let clauses: Vec<Expr> = match &inv {
        Expr::And(cs) => cs.clone(),
        other => vec![other.clone()],
    };
    let clause = &clauses[5];
    let cond = enc.ts.prove_step_sliced(
        &BTreeMap::new(),
        &[inv_of(&enc), inv.clone()],
        &env,
        std::slice::from_ref(clause),
    );
    let uncond = enc.ts.prove_step_sliced_unconditional(
        &BTreeMap::new(),
        &[inv_of(&enc), inv.clone()],
        &env,
        std::slice::from_ref(clause),
    );
    assert_unsat("SeqPlruCL clause5 conditional", &cond);
    assert_unsat("SeqPlruCL clause5 unconditional", &uncond);
    assert!(
        uncond.assignments < cond.assignments,
        "goal-cone slice {} must be below fault-cone slice {}",
        uncond.assignments,
        cond.assignments
    );
    // Planted false goal with a small cone: a pending
    // slot presented this tick is never consumed at the
    // next boundary, so this goal is false on every tick.
    let false_goal = Expr::bool_var("access_req.consumed");
    let p = enc.ts.prove_step_sliced_unconditional(
        &BTreeMap::new(),
        &[inv_of(&enc), inv.clone()],
        &env,
        std::slice::from_ref(&false_goal),
    );
    assert_sat("SeqPlruCL planted false goal unconditional", &p);
}

/// Unknown-5 decomposition (2026-12-25): ExecuteCL,
/// MultiplierCL, SeqPlruCL, SetAssocLruCL,
/// TopPipelineCL under the lean slang script
/// (`sby_config_slang_min`, the LRU frontend fix) and
/// the obligation-simplified miter, any two independent
/// engines at the original 60 s/engine cap. Selectable
/// targets/engines/depth/script/slice for probing;
/// counted legs asserted per component once measured.
/// Mutant = negated `corr_io` BMC-6 differential control.
#[test]
fn unknowns_c3_unknown5() {
    if tool_gate("unknowns_c3_unknown5", "RATCHET_FORMAL_SBY", "sby").is_none() {
        return;
    }
    if std::env::var_os("RATCHET_FORMAL_UNK5").is_none() {
        println!("unknowns_c3_unknown5: skip (set RATCHET_FORMAL_UNK5=1)");
        return;
    }
    let targets = std::env::var("RATCHET_FORMAL_UNK5_TARGETS").unwrap_or_else(|_| {
        "ExecuteCL,MultiplierCL,SeqPlruCL,SetAssocLruCL,TopPipelineCL".to_string()
    });
    let engines: Vec<String> = std::env::var("RATCHET_FORMAL_UNK5_ENGINES")
        .unwrap_or_else(|_| "bitwuzla,boolector".to_string())
        .split(',')
        .map(|e| e.to_string())
        .collect();
    let depth: u32 = std::env::var("RATCHET_FORMAL_UNK5_DEPTH")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(4);
    let script = std::env::var("RATCHET_FORMAL_UNK5_SCRIPT")
        .unwrap_or_else(|_| "min".to_string());
    let slice = std::env::var("RATCHET_FORMAL_UNK5_SLICE").ok();
    let legs = std::env::var("RATCHET_FORMAL_UNK5_LEGS")
        .unwrap_or_else(|_| "prove,bmc,mutant".to_string());
    let run = |tag: &str, sv: &str, top: &str, mode: &str, d: u32, engine: &str| {
        match script.as_str() {
            "min" => sby_run_slang_min(tag, sv, top, mode, d, engine, 60),
            "slang" => sby_run_slang(tag, sv, top, mode, d, engine, 60),
            "fast" => sby_run_slang_fast(tag, sv, top, mode, d, engine, 60),
            "optfull" => sby_run_slang_optfull(tag, sv, top, mode, d, engine, 60),
            "abc" => sby_run_slang_abc(tag, sv, top, mode, d, engine, 60),
            _ => sby_run(tag, sv, top, mode, d, engine, 60),
        }
    };
    for name in targets.split(',') {
        let (enc, _) = corpus_enc(name);
        let dut = emit_dut(name);
        let inv = invariant_for(name);
        let miter = match &slice {
            Some(s) => ratchet_formal::refine::emit_miter_sliced(
                &enc, &dut.sv, &dut.module, &dut.ports, &dut.signals,
                inv.as_ref(), s,
            ),
            None => ratchet_formal::refine::emit_miter(
                &enc, &dut.sv, &dut.module, &dut.ports, &dut.signals,
                inv.as_ref(),
            ),
        }
        .unwrap_or_else(|e| panic!("{name} miter: {e}"));
        println!(
            "{name} unk5 dut {} B miter {} B script {script} depth {depth} slice {:?}",
            dut.sv.len(),
            miter.sv.len(),
            slice
        );
        if legs.contains("prove") {
            for engine in &engines {
                let (v, t, out) = run(
                    &format!("{name}-unk5"), &miter.sv, &miter.top,
                    "prove", depth, engine,
                );
                println!("{name} unk5 prove{depth} {engine} {v} {:.1}s", t.as_secs_f64());
                assert_ne!(v, "FAIL", "{name} prove {engine} divergence\n{out}");
            }
        }
        if legs.contains("bmc") {
            let (v, t, out) = run(
                &format!("{name}-unk5"), &miter.sv, &miter.top,
                "bmc", 6, &engines[0],
            );
            println!("{name} unk5 bmc6 {} {v} {:.1}s", engines[0], t.as_secs_f64());
            assert_ne!(v, "FAIL", "{name} bmc6 divergence\n{out}");
        }
        if legs.contains("mutant") {
            // Mutant wire: `corr_io` for the full/group
            // miter; a decomposed slice names one of its
            // asserted clause wires instead.
            let wire = std::env::var("RATCHET_FORMAL_UNK5_MUTANT_WIRE")
                .unwrap_or_else(|_| "corr_io".to_string());
            let mutated = miter.sv.replace(
                &format!("assert ({wire});"),
                &format!("assert (!{wire});"),
            );
            assert_ne!(mutated, miter.sv, "{name} mutation must apply");
            let (v, t, out) = run(
                &format!("{name}-unk5-mut"), &mutated, &miter.top,
                "bmc", 6, &engines[0],
            );
            println!("{name} unk5 mutated bmc6 {} {v} {:.1}s", engines[0], t.as_secs_f64());
            assert_ne!(v, "PASS", "mutated {name} masked\n{out}");
        }
    }
}

/// Decomposed-slice counted legs (2026-12-26):
/// ExecuteCL and MultiplierCL full/group/group-slice
/// miters are Unknown at the 60 s/engine cap under
/// every script (lean-min, opt-fast, opt-full, full
/// slang, abc; depth 2 and 4; bitwuzla/boolector/z3/
/// cvc5/yices), because a group slice still asserts
/// full `corr_r` and its cone is the full cone.
/// Multi-term decomposed slices (`emit_miter_sliced`)
/// split the asserted conjunction by clause with
/// hypothesis subsets (`assume:` terms). Coverage is
/// checked below: every `corr_r`/`corr_rnext`/
/// `corr_io` clause is asserted in some slice, and
/// every assumed clause is asserted in some slice, so
/// the conjunction is the full-miter statement by
/// simultaneous induction (see `emit_miter_sliced`).
///
/// ExecuteCL: all four slices prove any-two
/// (bitwuzla+boolector, opt-full, depth 4), BMC-6
/// PASS, negated-clause mutant FAIL -- any-two proven
/// by decomposition. MultiplierCL: control, io,
/// clmul, and clmulr slices prove any-two. The
/// prod_hi/prod_lo slices with a request-slot-only
/// hypothesis (`assume:corr_r[7..11]`) are Unknown on
/// every engine/script/depth tried (64-bit multiply
/// equivalence); with the full correspondence
/// hypothesis (`assume:corr_r`, every clause asserted
/// in some slice of this decomposition, so the
/// simultaneous-induction composition is unchanged)
/// both prod slices prove any-two (lean-min, depth 4),
/// BMC-6 PASS, negated-clause mutant FAIL --
/// MultiplierCL any-two proven by decomposition. The
/// full hypothesis is the decomposition lemma: the
/// prod clause follows from full state correspondence,
/// and the remaining slices discharge that hypothesis
/// clause by clause. A congruence-lemma assumption
/// instance (equal operands => equal 128-bit product,
/// standalone SMT UNSAT any-two) also closes the prod
/// slices with the full hypothesis, but is unnecessary:
/// the full hypothesis alone suffices, so no lemma
/// assumption is carried.
///
/// SeqPlruCL/SetAssocLruCL (2026-12-26): SSA text
/// (`ssa_comb_sv`) + muxtree script + `assume:inv`
/// (composed with the pair-required preservation
/// gate), prove-2/BMC-4 -- all slices any-two PASS,
/// BMC-4 PASS, mutant FAIL; both any-two proven by
/// decomposition. See docs/FORMAL_C3.md addendum.

/// Env-gated heavy: RATCHET_FORMAL_DECOMP=1, optional
/// RATCHET_FORMAL_DECOMP_ONLY=<label-or-prefix> to run
/// one slice or a prefix family (e.g. `seq-`, `set-`).
#[test]
fn unknowns_c3_decomposed() {
    if tool_gate("unknowns_c3_decomposed", "RATCHET_FORMAL_SBY", "sby").is_none() {
        return;
    }
    if std::env::var_os("RATCHET_FORMAL_DECOMP").is_none() {
        println!("unknowns_c3_decomposed: skip (set RATCHET_FORMAL_DECOMP=1)");
        return;
    }
    fn terms(group: &str, idx: &[usize], assume: bool) -> Vec<String> {
        idx.iter()
            .map(|i| {
                if assume {
                    format!("assume:{group}[{i}]")
                } else {
                    format!("{group}[{i}]")
                }
            })
            .collect()
    }
    fn rng(a: usize, b: usize) -> Vec<usize> {
        (a..=b).collect()
    }
    fn join(parts: Vec<Vec<String>>) -> String {
        parts.concat().join("+")
    }
    // (component, label, slice, script, mutant wire,
    // prove expected PASS any-two, BMC-6 expected PASS)
    let slices: Vec<(&str, &str, String, &str, &str, bool, bool)> = vec![
        (
            "ExecuteCL",
            "exec-datapath",
            join(vec![
                terms("corr_r", &rng(0, 19), true),
                terms("corr_io", &[1, 3], false),
                terms("corr_rnext", &rng(8, 16), false),
            ]),
            "optfull",
            "corr_io_3",
            true,
            true,
        ),
        (
            "ExecuteCL",
            "exec-ctrl-b1",
            join(vec![
                terms("corr_r", &rng(0, 7), true),
                terms("corr_r", &rng(8, 21), false),
                terms("corr_io", &[0, 1, 2, 4, 5, 6], false),
                terms("corr_rnext", &rng(17, 39), false),
            ]),
            "optfull",
            "corr_io_0",
            true,
            true,
        ),
        (
            "ExecuteCL",
            "exec-ctrl-b2",
            join(vec![
                terms("corr_r", &rng(0, 19), true),
                terms("corr_rnext", &rng(0, 7), false),
            ]),
            "optfull",
            "corr_rnext_0",
            true,
            true,
        ),
        (
            "ExecuteCL",
            "exec-regs-rnext",
            join(vec![
                terms("corr_r", &rng(0, 7), false),
                terms("corr_rnext", &rng(0, 7), true),
                terms("corr_r", &rng(8, 19), true),
            ]),
            "optfull",
            "corr_r_0",
            true,
            true,
        ),
        (
            "MultiplierCL",
            "mul-control",
            join(vec![
                terms("corr_r", &[0, 1, 2, 7, 8, 9, 10, 11], false),
                terms("corr_rnext", &[0, 1, 2, 7, 8, 9, 10, 11, 12], false),
            ]),
            "optfull",
            "corr_rnext_0",
            true,
            true,
        ),
        (
            "MultiplierCL",
            "mul-io",
            join(vec![
                terms("corr_r", &rng(0, 6), true),
                vec!["corr_io".to_string()],
            ]),
            "min",
            "corr_io",
            true,
            true,
        ),
        (
            "MultiplierCL",
            "mul-clmul",
            join(vec![
                terms("corr_r", &[5], false),
                terms("corr_r", &rng(7, 11), true),
                terms("corr_rnext", &[5], false),
            ]),
            "min",
            "corr_rnext_5",
            true,
            false,
        ),
        (
            "MultiplierCL",
            "mul-clmulr",
            join(vec![
                terms("corr_r", &[6], false),
                terms("corr_r", &rng(7, 11), true),
                terms("corr_rnext", &[6], false),
            ]),
            "min",
            "corr_rnext_6",
            true,
            false,
        ),
        (
            "MultiplierCL",
            "mul-prodlo",
            join(vec![
                terms("corr_r", &[4], false),
                vec!["assume:corr_r".to_string()],
                terms("corr_rnext", &[4], false),
            ]),
            "min",
            "corr_rnext_4",
            true,
            true,
        ),
        (
            "MultiplierCL",
            "mul-prodhi",
            join(vec![
                terms("corr_r", &[3], false),
                vec!["assume:corr_r".to_string()],
                terms("corr_rnext", &[3], false),
            ]),
            "min",
            "corr_rnext_3",
            true,
            true,
        ),
        // LRU slices (2026-12-26): SSA text + muxtree
        // script, invariant assumed (`assume:inv`,
        // composed with the pair-required preservation
        // gate), prove depth 2. SeqPlruCL state slices
        // assume cur_state + slots (update writes
        // plru_next(current_state, ...)); cur slice
        // assumes state + access slot; slots slice
        // assumes state + cur. SetAssocLruCL state
        // slices assume slots; slots slice assumes
        // state.
        (
            "SeqPlruCL",
            "seq-state0",
            join(vec![
                terms("corr_r", &[0], false),
                terms("corr_r", &rng(4, 11), true),
                terms("corr_rnext", &[0], false),
                vec!["assume:inv".to_string()],
            ]),
            "ssa",
            "corr_rnext_0",
            true,
            true,
        ),
        (
            "SeqPlruCL",
            "seq-state1",
            join(vec![
                terms("corr_r", &[1], false),
                terms("corr_r", &rng(4, 11), true),
                terms("corr_rnext", &[1], false),
                vec!["assume:inv".to_string()],
            ]),
            "ssa",
            "corr_rnext_1",
            true,
            true,
        ),
        (
            "SeqPlruCL",
            "seq-state2",
            join(vec![
                terms("corr_r", &[2], false),
                terms("corr_r", &rng(4, 11), true),
                terms("corr_rnext", &[2], false),
                vec!["assume:inv".to_string()],
            ]),
            "ssa",
            "corr_rnext_2",
            true,
            true,
        ),
        (
            "SeqPlruCL",
            "seq-state3",
            join(vec![
                terms("corr_r", &[3], false),
                terms("corr_r", &rng(4, 11), true),
                terms("corr_rnext", &[3], false),
                vec!["assume:inv".to_string()],
            ]),
            "ssa",
            "corr_rnext_3",
            true,
            true,
        ),
        (
            "SeqPlruCL",
            "seq-cur",
            join(vec![
                terms("corr_r", &[4], false),
                terms("corr_r", &rng(0, 3), true),
                terms("corr_r", &rng(5, 6), true),
                terms("corr_rnext", &[4], false),
                vec!["assume:inv".to_string()],
            ]),
            "ssa",
            "corr_rnext_4",
            true,
            true,
        ),
        (
            "SeqPlruCL",
            "seq-slots",
            join(vec![
                terms("corr_r", &rng(0, 4), true),
                terms("corr_r", &rng(5, 11), false),
                terms("corr_rnext", &rng(5, 13), false),
                terms("corr_io", &rng(0, 5), false),
                vec!["assume:inv".to_string()],
            ]),
            "ssa",
            "corr_io_0",
            true,
            true,
        ),
        (
            "SetAssocLruCL",
            "set-state0",
            join(vec![
                terms("corr_r", &[0], false),
                terms("corr_r", &rng(2, 16), true),
                terms("corr_rnext", &[0], false),
                vec!["assume:inv".to_string()],
            ]),
            "ssa",
            "corr_rnext_0",
            true,
            true,
        ),
        (
            "SetAssocLruCL",
            "set-state1",
            join(vec![
                terms("corr_r", &[1], false),
                terms("corr_r", &rng(2, 16), true),
                terms("corr_rnext", &[1], false),
                vec!["assume:inv".to_string()],
            ]),
            "ssa",
            "corr_rnext_1",
            true,
            true,
        ),
        (
            "SetAssocLruCL",
            "set-slots",
            join(vec![
                terms("corr_r", &rng(0, 1), true),
                terms("corr_r", &rng(2, 16), false),
                terms("corr_rnext", &rng(2, 20), false),
                terms("corr_io", &rng(0, 7), false),
                vec!["assume:inv".to_string()],
            ]),
            "ssa",
            "corr_io_0",
            true,
            true,
        ),
    ];
    // Coverage checklist: asserted clauses cover every
    // group clause of each component (ExecuteCL corr_r
    // 22 / corr_rnext 40 / corr_io 7; MultiplierCL
    // corr_r 12 / corr_rnext 13 / corr_io 7 via the
    // corr_io group term), and every assumed clause is
    // asserted somewhere in the same component.
    for (name, nr, nrn, nio) in [("ExecuteCL", 22, 40, 7), ("MultiplierCL", 12, 13, 7), ("SeqPlruCL", 12, 14, 6), ("SetAssocLruCL", 17, 21, 8)] {
        let mut asserted: Vec<String> = Vec::new();
        let mut assumed: Vec<String> = Vec::new();
        for (comp, _, slice, _, _, _, _) in &slices {
            if *comp != name {
                continue;
            }
            for term in slice.split('+') {
                if term == "assume:corr_r" {
                    // Full-hypothesis decomposition lemma
                    // (prod slices): every corr_r clause is
                    // assumed, so every one must be asserted
                    // in some slice, checked below.
                    assumed.extend(terms("corr_r", &rng(0, nr - 1), false));
                } else if let Some(t) = term.strip_prefix("assume:") {
                    assumed.push(t.to_string());
                } else if term == "corr_io" {
                    asserted.extend(terms("corr_io", &rng(0, nio - 1), false));
                } else {
                    asserted.push(term.to_string());
                }
            }
        }
        for (group, n) in [("corr_r", nr), ("corr_rnext", nrn), ("corr_io", nio)] {
            for i in 0..n {
                let clause = format!("{group}[{i}]");
                assert!(
                    asserted.contains(&clause),
                    "{name} decomposition does not assert {clause}"
                );
            }
        }
        for clause in &assumed {
            if clause == "inv" {
                // Invariant hypothesis: discharged by the
                // pair-required preservation gate, not by
                // a slice assertion.
                continue;
            }
            assert!(
                asserted.contains(clause),
                "{name} decomposition assumes {clause} asserted nowhere"
            );
        }
        println!("{name} decomposition coverage complete");
    }
    let only = std::env::var("RATCHET_FORMAL_DECOMP_ONLY").ok();
    for (name, label, slice, script, mutant_wire, prove_pass, bmc_pass) in &slices {
        if let Some(only) = &only {
            if only != label && !label.starts_with(only.as_str()) {
                continue;
            }
        }
        let (enc, _) = corpus_enc(name);
        let dut = emit_dut(name);
        let inv = invariant_for(name);
        let miter = ratchet_formal::refine::emit_miter_sliced(
            &enc,
            &dut.sv,
            &dut.module,
            &dut.ports,
            &dut.signals,
            inv.as_ref(),
            slice,
        )
        .unwrap_or_else(|e| panic!("{label} miter: {e}"));
        // SSA text is transformed once per slice (the
        // transform is the expensive step in debug).
        let ssa_text = if *script == "ssa" {
            Some(
                ratchet_formal::refine::ssa_comb_sv(
                    &ratchet_formal::refine::slang_compatible_sv(&miter.sv),
                )
                .unwrap_or_else(|e| panic!("{label} ssa transform: {e}")),
            )
        } else {
            None
        };
        let run = |tag: &str, sv: &str, mode: &str, d: u32, engine: &str| match *script {
            "min" => sby_run_slang_min(tag, sv, &miter.top, mode, d, engine, 60),
            "abc" => sby_run_slang_abc(tag, sv, &miter.top, mode, d, engine, 60),
            "ssa" => sby_run_slang_ssa_text(
                tag,
                if tag.ends_with("-mut") { sv } else { ssa_text.as_deref().unwrap_or(sv) },
                &miter.top,
                mode,
                d,
                engine,
                60,
            ),
            _ => sby_run_slang_optfull(tag, sv, &miter.top, mode, d, engine, 60),
        };
        let prove_depth = if *script == "ssa" { 2 } else { 4 };
        for engine in ["bitwuzla", "boolector"] {
            let (v, t, out) = run(label, &miter.sv, "prove", prove_depth, engine);
            println!("{label} prove{prove_depth} {engine} {v} {:.1}s", t.as_secs_f64());
            assert_ne!(v, "FAIL", "{label} prove {engine} divergence\n{out}");
            if *prove_pass {
                assert_eq!(v, "PASS", "{label} prove {engine} must PASS\n{out}");
            }
        }
        let bmc_depth = if *script == "ssa" { 4 } else { 6 };
        let (v, t, out) = run(label, &miter.sv, "bmc", bmc_depth, "bitwuzla");
        println!("{label} bmc{bmc_depth} bitwuzla {v} {:.1}s", t.as_secs_f64());
        assert_ne!(v, "FAIL", "{label} bmc{bmc_depth} divergence\n{out}");
        if *bmc_pass {
            assert_eq!(v, "PASS", "{label} bmc{bmc_depth} must PASS\n{out}");
        }
        let mutated = miter.sv.replace(
            &format!("assert ({mutant_wire});"),
            &format!("assert (!{mutant_wire});"),
        );
        assert_ne!(mutated, miter.sv, "{label} mutation must apply");
        let mutated = if *script == "ssa" {
            ratchet_formal::refine::ssa_comb_sv(
                &ratchet_formal::refine::slang_compatible_sv(&mutated),
            )
            .unwrap_or_else(|e| panic!("{label} mutant ssa transform: {e}"))
        } else {
            mutated
        };
        let (v, t, out) = run(
            &format!("{label}-mut"),
            &mutated,
            "bmc",
            bmc_depth,
            "bitwuzla",
        );
        println!("{label} mutated bmc{bmc_depth} bitwuzla {v} {:.1}s", t.as_secs_f64());
        assert_eq!(v, "FAIL", "{label} mutant differential control\n{out}");
    }
}

/// Remaining-8 closure (2026-12-27): the last C3 classes
/// after Unknown reached 0 -- prove-only 3
/// (ChiselArbiterCL, PrimArbiterFixedCL, ArbiterCL: both
/// original engines prove, BMC base Unknown under load),
/// z3-only 4 (SerDivCL, UpConverterCL,
/// PacketDispatcherCL, PacketFifoCL: z3 prove + BMC,
/// cvc5 Unknown), harness-only 1 (SyncFifoBufferedCL:
/// induction FAIL, BMC-clean, invariant gap). Under the
/// any-two-engines ruling with the lean slang script
/// (`sby_config_slang_min`) the full miter of each of
/// the first seven proves bitwuzla+boolector at the
/// original 60 s/engine cap, BMC-6 PASS, negated
/// `corr_io` mutant FAIL -- no decomposition needed;
/// their tabled classes were z3/cvc5-and-load artifacts,
/// not cone walls. SyncFifoBufferedCL closes with the
/// strengthened boundary invariant
/// (`sync_fifo_buffered_invariant`, init-checked here,
/// per-clause preservation pair-required in
/// `unknowns_c3_unknown5_invariant_gate`): prove
/// bitwuzla+boolector PASS, BMC-6 PASS, mutant FAIL.
/// Differential controls: the same SyncFifoBufferedCL
/// miter without the invariant FAILs induction
/// (bitwuzla), so the invariant is load-bearing and
/// the script does not mask assertions; SerDivCL (the
/// largest cone) also proves under the opt-full script,
/// so the verdict is not a lean-script artifact.
/// Env-gated heavy: RATCHET_FORMAL_REM8=1, optional
/// RATCHET_FORMAL_REM8_ONLY=<component>.
#[test]
fn unknowns_c3_remaining8() {
    if tool_gate("unknowns_c3_remaining8", "RATCHET_FORMAL_SBY", "sby").is_none() {
        return;
    }
    if std::env::var_os("RATCHET_FORMAL_REM8").is_none() {
        println!("unknowns_c3_remaining8: skip (set RATCHET_FORMAL_REM8=1)");
        return;
    }
    let only = std::env::var("RATCHET_FORMAL_REM8_ONLY").ok();
    for name in [
        "ChiselArbiterCL",
        "PrimArbiterFixedCL",
        "ArbiterCL",
        "SerDivCL",
        "UpConverterCL",
        "PacketDispatcherCL",
        "PacketFifoCL",
        "SyncFifoBufferedCL",
    ] {
        if let Some(only) = &only {
            if only != name {
                continue;
            }
        }
        let (enc, _) = corpus_enc(name);
        let dut = emit_dut(name);
        let inv = invariant_for(name);
        if name == "SyncFifoBufferedCL" {
            assert_init_holds(name, &enc, inv.as_ref().unwrap());
        }
        let miter = ratchet_formal::refine::emit_miter(
            &enc,
            &dut.sv,
            &dut.module,
            &dut.ports,
            &dut.signals,
            inv.as_ref(),
        )
        .unwrap_or_else(|e| panic!("{name} miter: {e}"));
        println!(
            "{name} rem8 dut {} B miter {} B",
            dut.sv.len(),
            miter.sv.len()
        );
        for engine in ["bitwuzla", "boolector"] {
            let (v, t, out) = sby_run_slang_min(
                &format!("{name}-rem8"),
                &miter.sv,
                &miter.top,
                "prove",
                4,
                engine,
                60,
            );
            println!("{name} rem8 prove4 {engine} {v} {:.1}s", t.as_secs_f64());
            assert_eq!(v, "PASS", "{name} prove {engine} must PASS\n{out}");
        }
        let (v, t, out) = sby_run_slang_min(
            &format!("{name}-rem8"),
            &miter.sv,
            &miter.top,
            "bmc",
            6,
            "bitwuzla",
            60,
        );
        println!("{name} rem8 bmc6 bitwuzla {v} {:.1}s", t.as_secs_f64());
        assert_eq!(v, "PASS", "{name} bmc6 must PASS\n{out}");
        let mutated = miter.sv.replace("assert (corr_io);", "assert (!corr_io);");
        assert_ne!(mutated, miter.sv, "{name} mutation must apply");
        let (v, t, out) = sby_run_slang_min(
            &format!("{name}-rem8-mut"),
            &mutated,
            &miter.top,
            "bmc",
            6,
            "bitwuzla",
            60,
        );
        println!(
            "{name} rem8 mutated bmc6 bitwuzla {v} {:.1}s",
            t.as_secs_f64()
        );
        assert_eq!(v, "FAIL", "{name} mutant differential control\n{out}");
        if name == "SyncFifoBufferedCL" {
            // Differential: without the strengthened
            // invariant the induction step FAILs (the
            // harness-only gap), so the invariant above
            // is what closes it.
            let bare = ratchet_formal::refine::emit_miter(
                &enc,
                &dut.sv,
                &dut.module,
                &dut.ports,
                &dut.signals,
                None,
            )
            .unwrap_or_else(|e| panic!("{name} bare miter: {e}"));
            let (v, t, out) = sby_run_slang_min(
                &format!("{name}-rem8-bare"),
                &bare.sv,
                &bare.top,
                "prove",
                4,
                "bitwuzla",
                60,
            );
            println!(
                "{name} rem8 bare prove4 bitwuzla {v} {:.1}s",
                t.as_secs_f64()
            );
            assert_eq!(v, "FAIL", "{name} bare induction must FAIL\n{out}");
        }
        if name == "SerDivCL" {
            // Differential: opt-full script agrees.
            let (v, t, out) = sby_run_slang_optfull(
                &format!("{name}-rem8-optfull"),
                &miter.sv,
                &miter.top,
                "prove",
                4,
                "bitwuzla",
                60,
            );
            println!(
                "{name} rem8 optfull prove4 bitwuzla {v} {:.1}s",
                t.as_secs_f64()
            );
            assert_eq!(v, "PASS", "{name} optfull prove must PASS\n{out}");
        }
    }
}
