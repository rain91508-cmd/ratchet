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
use ratchet_formal::{solver_gate, Encoded, SlicedProof};
use ratchet_sv::{emit, PortGroup, SourceFile, VersionSignal};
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

fn emit_dut(name: &str) -> Dut {
    let (_, entry) = corpus_enc(name);
    let sources: Vec<SourceFile> = stdlib_sources(entry.file)
        .into_iter()
        .enumerate()
        .map(|(i, t)| SourceFile::new(&format!("src{i}.rs"), t))
        .collect();
    let cfg = corpus_config(name);
    let e = emit(&sources, &emit_config_for(&cfg).expose_versions())
        .unwrap_or_else(|err| panic!("emit {name}: {err}"));
    Dut {
        sv: e.sv,
        module: e.module_name,
        ports: e.ports,
        signals: e.signals,
    }
}

fn invariant_for(name: &str) -> Option<Expr> {
    match name {
        "SeqPlruCL" => {
            let mut parts: Vec<Expr> = (0..4)
                .map(|i| Expr::ult(Expr::bv_var(format!("state[{i}]"), 32), Expr::bv(8, 32)))
                .collect();
            parts.push(Expr::ult(Expr::bv_var("cur_state", 32), Expr::bv(8, 32)));
            Some(Expr::and(parts))
        }
        "SetAssocLruCL" => Some(Expr::and(
            (0..2)
                .map(|i| Expr::ult(Expr::bv_var(format!("state[{i}]"), 32), Expr::bv(64, 32)))
                .collect(),
        )),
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
    let defines = if mode == "prove" {
        "verilog_defines -D RATCHET_FORMAL_ASSERT -D RATCHET_FORMAL_PROVE"
    } else {
        "verilog_defines -D RATCHET_FORMAL_ASSERT"
    };
    let cfg = format!(
        "[options]\nmode {mode}\ndepth {depth}\n\n[engines]\nsmtbmc {engine}\n\n[script]\n{defines}\nread -sv design.sv\nprep -top {top}\n\n[files]\ndesign.sv\n"
    );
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
    for bad in ["corr_x", "corr_r[999]", "corr_r[abc]", "inv"] {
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
