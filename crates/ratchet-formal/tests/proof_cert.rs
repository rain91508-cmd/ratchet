//! Proof certificate gates: capture binds query/legs/
//! evidence by SHA-256; independent check replays SAT
//! models, verifies the Alethe propositional/equality
//! fragment (including anchor subproofs) step by step,
//! bit-blasts BV theory steps (`trust`/`undefined`) and
//! decides their entailment with the in-tree CDCL
//! solver, decides Int/array/datatype/FP theory steps
//! with the ground theory checker, kernel-checks Lean
//! exports, and names every unchecked route (abstracted
//! theory steps, z3 native proofs, absent Lean) instead
//! of folding it into Checked. Mutations (tampered
//! query/proof/model, broken resolution, foreign
//! assume, false BV/FP theory lemma) must fail by name.

use ratchet_formal::cert::{
    certify_query, check_certificate, check_certificate_with_lean, lean_export_query, sha256_hex,
    CertCheckStatus, CertVerdict, ProofCertificate,
};
use ratchet_formal::signoff::{SignoffBundle, SignoffObligationStatus, SignoffStatus};
use ratchet_formal::smt::{Expr, Query};
use ratchet_formal::{solver_gate, EngineConfig, EngineKind, SolverConfig};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn bool_unsat_query() -> Query {
    let a = Expr::bool_var("a");
    let b = Expr::bool_var("b");
    let mut q = Query::new();
    q.assert(Expr::or(vec![a.clone(), b.clone()]));
    q.assert(a.not());
    q.assert(b.not());
    q
}

fn bv_unsat_query() -> Query {
    let x = Expr::bv_var("x", 8);
    let mut q = Query::new();
    q.assert(Expr::eq(x.clone(), Expr::bv(3, 8)));
    q.assert(Expr::eq(x, Expr::bv(4, 8)));
    q
}

fn lia_unsat_query() -> Query {
    let x = Expr::int_var("x");
    let y = Expr::int_var("y");
    let mut q = Query::new();
    q.assert(Expr::ugt(x.clone(), Expr::add(y.clone(), Expr::int(1))));
    q.assert(Expr::ult(x, y));
    q
}

fn lean_program() -> Option<String> {
    if let Ok(p) = std::env::var("RATCHET_FORMAL_LEAN") {
        return Some(p);
    }
    for candidate in ["/Local/chenpeng/elan/bin/lean", "lean"] {
        if std::process::Command::new(candidate)
            .arg("--version")
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .status()
            .map(|s| s.success())
            .unwrap_or(false)
        {
            return Some(candidate.to_string());
        }
    }
    None
}

#[test]
fn sha256_standard_vectors() {
    assert_eq!(
        sha256_hex(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
}

#[test]
fn boolean_unsat_certificate_checks_and_roundtrips() {
    if !solver_gate("boolean_unsat_certificate") {
        return;
    }
    let cfg = SolverConfig::from_env().expect("env config");
    let q = bool_unsat_query();
    let cert = certify_query(&cfg, "bool-unsat", &q).expect("certify");
    assert_eq!(cert.verdict, CertVerdict::Unsat);
    assert_eq!(cert.policy, "pair");
    assert!(cert.legs.iter().all(|l| l.is_unsat()), "{}", cert.summary());
    // cvc5 Alethe evidence captured and fully verified;
    // z3 native recorded-unchecked, named.
    let report = check_certificate(&cert, Some(&q));
    assert_eq!(
        report.status,
        CertCheckStatus::Checked,
        "{}",
        report.summary()
    );
    assert!(
        report.checked_legs.iter().any(|e| e == "cvc5"),
        "{}",
        report.summary()
    );
    assert!(report.steps >= 3, "{}", report.summary());
    assert_eq!(report.trust_steps, 0, "{}", report.summary());
    assert!(
        report.rule_census.get("resolution").copied().unwrap_or(0) >= 2,
        "{}",
        report.summary()
    );
    // JSON roundtrip is exact and re-checks identically.
    let json = cert.to_json();
    assert!(json.contains("ratchet.proof-cert/1"), "{json}");
    let back = ProofCertificate::from_json(&json).expect("parse");
    assert_eq!(back, cert);
    let report2 = check_certificate(&back, Some(&q));
    assert_eq!(
        report2.status,
        CertCheckStatus::Checked,
        "{}",
        report2.summary()
    );

    // CLI checker: exit 0 checked, exit 2 on tamper.
    let n = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir: PathBuf =
        std::env::temp_dir().join(format!("ratchet-proof-cert-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let path = dir.join("bool.json");
    cert.export_json_to(&path).expect("export");
    let bin = env!("CARGO_BIN_EXE_ratchet-cert-check");
    let out = std::process::Command::new(bin)
        .arg(&path)
        .output()
        .expect("run cert-check");
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let tampered = json.replace("(or a b)", "(or a a)");
    std::fs::write(&path, tampered).expect("write tampered");
    let out = std::process::Command::new(bin)
        .arg(&path)
        .output()
        .expect("run cert-check tampered");
    assert_eq!(out.status.code(), Some(2));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn sat_model_replay_differential_and_mutation() {
    if !solver_gate("sat_model_replay") {
        return;
    }
    let cfg = SolverConfig::from_env().expect("env config");
    let a = Expr::bool_var("a");
    let b = Expr::bool_var("b");
    let mut q = Query::new();
    q.assert(Expr::or(vec![a.clone(), b.clone()]));
    q.assert(a.not());
    let cert = certify_query(&cfg, "bool-sat", &q).expect("certify");
    assert_eq!(cert.verdict, CertVerdict::Sat);
    let report = check_certificate(&cert, Some(&q));
    assert_eq!(
        report.status,
        CertCheckStatus::Checked,
        "{}",
        report.summary()
    );
    assert!(report.model_replayed, "{}", report.summary());
    // Without the Query the model cannot replay: unchecked,
    // named, never silently checked.
    let report = check_certificate(&cert, None);
    assert_eq!(
        report.status,
        CertCheckStatus::Unchecked,
        "{}",
        report.summary()
    );
    assert!(
        report
            .unchecked_reasons
            .iter()
            .any(|r| r.contains("not replayed")),
        "{}",
        report.summary()
    );
    // Differential: every a/b assignment as the model;
    // Checked exactly when the assignment satisfies both
    // asserts (independent oracle), Failed otherwise.
    for av in [0u128, 1] {
        for bv in [0u128, 1] {
            let mut mutated = cert.clone();
            for leg in &mut mutated.legs {
                leg.model = BTreeMap::from([("a".to_string(), av), ("b".to_string(), bv)]);
            }
            let satisfies = (av == 1 || bv == 1) && av == 0;
            let report = check_certificate(&mutated, Some(&q));
            if satisfies {
                assert_eq!(
                    report.status,
                    CertCheckStatus::Checked,
                    "a={av} b={bv}: {}",
                    report.summary()
                );
            } else {
                assert_eq!(
                    report.status,
                    CertCheckStatus::Failed,
                    "a={av} b={bv}: {}",
                    report.summary()
                );
                assert!(
                    report
                        .failures
                        .iter()
                        .any(|f| f.contains("evaluates false")),
                    "{}",
                    report.summary()
                );
            }
        }
    }
    // Missing model variable fails by name.
    let mut mutated = cert.clone();
    for leg in &mut mutated.legs {
        leg.model.remove("b");
    }
    let report = check_certificate(&mutated, Some(&q));
    assert_eq!(
        report.status,
        CertCheckStatus::Failed,
        "{}",
        report.summary()
    );
    assert!(
        report
            .failures
            .iter()
            .any(|f| f.contains("no value for variable `b`")),
        "{}",
        report.summary()
    );
}

#[test]
fn bv_unsat_theory_steps_are_checked_by_bit_blasting() {
    if !solver_gate("bv_unsat_theory_steps") {
        return;
    }
    let cfg = SolverConfig::from_env().expect("env config");
    let q = bv_unsat_query();
    let cert = certify_query(&cfg, "bv-unsat", &q).expect("certify");
    assert_eq!(cert.verdict, CertVerdict::Unsat);
    // BV still refuses the Lean export by name, recorded
    // as a note; the Alethe route now checks instead.
    assert!(cert.lean_text.is_none(), "{}", cert.summary());
    assert!(
        cert.notes.iter().any(|n| n.contains("BitVec 8")),
        "{:?}",
        cert.notes
    );
    let report = check_certificate(&cert, Some(&q));
    // Pinned cvc5 emits an `undefined` BV theory step;
    // bit-blasting its premises-entail-conclusion
    // obligation and deciding it with the in-tree CDCL
    // solver checks the leg independently.
    assert_eq!(
        report.status,
        CertCheckStatus::Checked,
        "{}",
        report.summary()
    );
    assert!(
        report.checked_legs.iter().any(|e| e == "cvc5"),
        "{}",
        report.summary()
    );
    assert!(report.bv_theory_steps >= 1, "{}", report.summary());
    assert_eq!(report.trust_steps, 0, "{}", report.summary());

    // Mutation: rewrite the theory lemma's constant so
    // the step no longer holds (premise x = 3, conclusion
    // claims (= 3 x) is false), recompute the proof hash
    // so only the theory checker can catch it. A
    // counterexample assignment exists, so Failed by
    // name -- not Unchecked.
    let mut mutated = cert.clone();
    let leg = mutated
        .legs
        .iter_mut()
        .find(|l| l.proof_format.as_deref() == Some("alethe"))
        .expect("alethe leg");
    let proof = leg.proof_text.clone().unwrap();
    assert!(proof.contains("undefined"), "{proof}");
    let proof = proof.replacen(
        "(= (= #b00000100 x) false)",
        "(= (= #b00000011 x) false)",
        1,
    );
    leg.proof_sha256 = Some(sha256_hex(proof.as_bytes()));
    leg.proof_text = Some(proof);
    let report = check_certificate(&mutated, Some(&q));
    assert_eq!(
        report.status,
        CertCheckStatus::Failed,
        "{}",
        report.summary()
    );
    assert!(
        report
            .failures
            .iter()
            .any(|f| f.contains("BV theory step does not hold")),
        "{}",
        report.summary()
    );

    // Variety: BV facts whose cvc5 proof is one undefined
    // theory lemma over arithmetic, comparison, shift,
    // and division circuits all check independently.
    let x8 = Expr::bv_var("x", 8);
    let y8 = Expr::bv_var("y", 8);
    let w64 = Expr::bv_var("w", 64);
    let mut queries: Vec<(&str, Query)> = Vec::new();
    let mut add_comm = Query::new();
    add_comm.assert(Expr::eq(
        Expr::add(x8.clone(), y8.clone()),
        Expr::add(y8.clone(), x8.clone()),
    ));
    add_comm.assert(
        Expr::eq(
            Expr::add(x8.clone(), y8.clone()),
            Expr::add(y8.clone(), x8.clone()),
        )
        .not(),
    );
    queries.push(("bv-add-comm", add_comm));
    let mut cmp = Query::new();
    cmp.assert(Expr::ult(x8.clone(), Expr::bv(5, 8)));
    cmp.assert(Expr::uge(x8.clone(), Expr::bv(5, 8)));
    queries.push(("bv-cmp", cmp));
    let mut shift = Query::new();
    shift.assert(Expr::eq(Expr::shl(x8.clone(), Expr::bv(8, 8)), Expr::bv(0, 8)).not());
    queries.push(("bv-shift", shift));
    let mut div = Query::new();
    div.assert(Expr::eq(Expr::udiv(x8.clone(), Expr::bv(1, 8)), x8.clone()).not());
    queries.push(("bv-div", div));
    let mut wide = Query::new();
    wide.assert(Expr::eq(Expr::add(w64.clone(), Expr::bv(1, 64)), w64));
    queries.push(("bv-wide-add", wide));
    for (name, query) in &queries {
        let cert = certify_query(&cfg, name, query).expect("certify variety");
        let report = check_certificate(&cert, Some(query));
        assert_eq!(
            report.status,
            CertCheckStatus::Checked,
            "{name}: {}",
            report.summary()
        );
        assert!(report.bv_theory_steps >= 1, "{name}: {}", report.summary());
        assert_eq!(report.trust_steps, 0, "{name}: {}", report.summary());
    }
}

#[test]
fn lia_unsat_lean_export_kernel_checks() {
    if !solver_gate("lia_unsat_lean_export") {
        return;
    }
    let cfg = SolverConfig::from_env().expect("env config");
    let q = lia_unsat_query();
    let cert = certify_query(&cfg, "lia-unsat", &q).expect("certify");
    assert!(cert.lean_text.is_some(), "{}", cert.summary());
    match lean_program() {
        Some(program) => {
            let report = check_certificate_with_lean(&cert, Some(&q), Some(&program));
            assert_eq!(
                report.status,
                CertCheckStatus::Checked,
                "{}",
                report.summary()
            );
            assert!(report.lean_checked, "{}", report.summary());
            for axiom in &report.lean_axioms {
                assert!(
                    ["propext", "Classical.choice", "Quot.sound"].contains(&axiom.as_str()),
                    "axiom {axiom} outside gate"
                );
            }
        }
        None => {
            eprintln!("SKIP lia_unsat_lean_export lean leg: lean absent");
            let report = check_certificate_with_lean(&cert, Some(&q), Some("/nonexistent/lean"));
            assert!(
                report
                    .unchecked_reasons
                    .iter()
                    .any(|r| r.contains("lean absent")),
                "{}",
                report.summary()
            );
        }
    }
    // Bool fragment exports and kernel-checks too.
    let bool_q = bool_unsat_query();
    let lean = lean_export_query("bool-unsat", &bool_q).expect("bool lean export");
    assert!(lean.contains("cases a"), "{lean}");
    // Refusals by name: BV sort, Int div.
    let err = lean_export_query("bv", &bv_unsat_query()).expect_err("bv refuses");
    assert!(err.contains("BitVec 8"), "{err}");
    let x = Expr::int_var("x");
    let mut div_q = Query::new();
    div_q.assert(Expr::eq(Expr::udiv(x.clone(), Expr::int(2)), Expr::int(1)));
    div_q.assert(Expr::ult(x, Expr::int(0)));
    let err = lean_export_query("div", &div_q).expect_err("div refuses");
    assert!(
        err.contains("outside the Lean certificate fragment"),
        "{err}"
    );
}

#[test]
fn tamper_and_shape_mutations_refuse_by_name() {
    if !solver_gate("cert_tamper_mutations") {
        return;
    }
    let cfg = SolverConfig::from_env().expect("env config");
    let q = bool_unsat_query();
    let cert = certify_query(&cfg, "bool-unsat", &q).expect("certify");
    let json = cert.to_json();

    // Tampered query text: hash mismatch at import.
    let err = ProofCertificate::from_json(&json.replace("(or a b)", "(or a a)"))
        .expect_err("tampered query");
    assert!(err.contains("query hash mismatch"), "{err}");
    // Wrong schema / unknown field.
    let err =
        ProofCertificate::from_json(&json.replace("ratchet.proof-cert/1", "ratchet.proof-cert/2"))
            .expect_err("wrong schema");
    assert!(err.contains("schema"), "{err}");
    let err =
        ProofCertificate::from_json(&json.replacen("\"name\":", "\"bogus\": 1, \"name\":", 1))
            .expect_err("unknown field");
    assert!(err.contains("unknown"), "{err}");
    // Dropping a leg breaks pair-required counting.
    let mut dropped = cert.clone();
    dropped.legs.retain(|l| l.engine != "z3");
    let err = dropped.validate_shape().expect_err("dropped leg");
    assert!(err.contains("pair-required"), "{err}");
    // Flipping a leg verdict is definite disagreement.
    let mut flipped = cert.clone();
    flipped.legs[0].verdict = "sat".into();
    let err = flipped.validate_shape().expect_err("flipped leg");
    assert!(err.contains("disagrees"), "{err}");
    // Duplicate engine cannot satisfy pair-required.
    let mut dup = cert.clone();
    dup.legs[1].engine = dup.legs[0].engine.clone();
    let err = dup.validate_shape().expect_err("duplicate engine");
    assert!(err.contains("twice"), "{err}");

    // Broken resolution: rewrite the cvc5 proof's final
    // resolvent, recompute its hash so only the step
    // checker can catch it.
    let mut broken = cert.clone();
    let leg = broken
        .legs
        .iter_mut()
        .find(|l| l.proof_format.as_deref() == Some("alethe"))
        .expect("alethe leg");
    let proof = leg.proof_text.clone().unwrap();
    assert!(proof.contains("(cl)"), "{proof}");
    let proof = proof.replacen("(cl)", "(cl a)", 1);
    leg.proof_sha256 = Some(sha256_hex(proof.as_bytes()));
    leg.proof_text = Some(proof);
    let report = check_certificate(&broken, Some(&q));
    assert_eq!(
        report.status,
        CertCheckStatus::Failed,
        "{}",
        report.summary()
    );

    // Foreign assume: proof assumes a formula the query
    // never asserted.
    let mut foreign = cert.clone();
    let leg = foreign
        .legs
        .iter_mut()
        .find(|l| l.proof_format.as_deref() == Some("alethe"))
        .expect("alethe leg");
    let proof =
        leg.proof_text
            .clone()
            .unwrap()
            .replacen("(assume a0 (or a b))", "(assume a0 (or a a))", 1);
    leg.proof_sha256 = Some(sha256_hex(proof.as_bytes()));
    leg.proof_text = Some(proof);
    let report = check_certificate(&foreign, Some(&q));
    assert_eq!(
        report.status,
        CertCheckStatus::Failed,
        "{}",
        report.summary()
    );
    assert!(
        report
            .failures
            .iter()
            .any(|f| f.contains("not a query assert")),
        "{}",
        report.summary()
    );
}

#[test]
fn single_policy_and_unknown_refusal_and_signoff() {
    if !solver_gate("cert_single_and_signoff") {
        return;
    }
    // Explicit single-engine cvc5: evidence checks, policy
    // named single, signoff Bounded (never Proven/Clean).
    let cfg = SolverConfig::single(EngineKind::Cvc5);
    let q = bool_unsat_query();
    let cert = certify_query(&cfg, "bool-single", &q).expect("certify single");
    assert_eq!(cert.policy, "single");
    let report = check_certificate(&cert, Some(&q));
    assert_eq!(
        report.status,
        CertCheckStatus::Checked,
        "{}",
        report.summary()
    );
    let mut bundle = SignoffBundle::new("release");
    bundle.add_certificate("bool-single", &cert, &report);
    assert_eq!(
        bundle.status(),
        SignoffStatus::Conditional,
        "{}",
        bundle.summary()
    );
    assert_eq!(bundle.census().bounded, 1);
    assert_eq!(bundle.census().proven, 0);

    // Pair-checked certificates sign off Proven/Clean --
    // including BV (theory steps check by bit-blasting)
    // and Int (theory steps check by the ground theory
    // checker). An unchecked certificate (here: cvc5
    // captures no proof text for the LIA query, so the
    // verdict rests on the engine pair) is Bounded with
    // ledger.
    let pair_cfg = SolverConfig::from_env().expect("env config");
    let pair_cert = certify_query(&pair_cfg, "bool-pair", &q).expect("certify pair");
    let pair_report = check_certificate(&pair_cert, Some(&q));
    let mut bundle = SignoffBundle::new("release");
    bundle.add_certificate("bool-pair", &pair_cert, &pair_report);
    assert_eq!(bundle.census().proven, 1, "{}", bundle.summary());
    let bv_q = bv_unsat_query();
    let bv_cert = certify_query(&pair_cfg, "bv-pair", &bv_q).expect("certify bv");
    let bv_report = check_certificate(&bv_cert, Some(&bv_q));
    assert_eq!(
        bv_report.status,
        CertCheckStatus::Checked,
        "{}",
        bv_report.summary()
    );
    bundle.add_certificate("bv-pair", &bv_cert, &bv_report);
    assert_eq!(bundle.census().proven, 2, "{}", bundle.summary());
    let int_cert = ratchet_formal::cert::certify_smtlib(
        &pair_cfg,
        "int-pair",
        "(set-logic QF_LIA)\n(declare-const x Int)\n(declare-const y Int)\n\
         (assert (> x 3))\n(assert (<= x y))\n(assert (<= y 3))\n(check-sat)\n",
        ratchet_formal::QueryNeeds::from_logic_name("QF_LIA").expect("logic"),
    )
    .expect("certify int");
    let int_report = check_certificate(&int_cert, None);
    assert_eq!(
        int_report.status,
        CertCheckStatus::Checked,
        "{}",
        int_report.summary()
    );
    assert!(int_report.theory_steps >= 1, "{}", int_report.summary());
    bundle.add_certificate("int-pair", &int_cert, &int_report);
    assert_eq!(bundle.census().proven, 3, "{}", bundle.summary());
    let lia_q = lia_unsat_query();
    let lia_cert = certify_query(&pair_cfg, "lia-pair", &lia_q).expect("certify lia");
    let lia_report = check_certificate(&lia_cert, Some(&lia_q));
    assert_eq!(
        lia_report.status,
        CertCheckStatus::Unchecked,
        "{}",
        lia_report.summary()
    );
    bundle.add_certificate("lia-pair", &lia_cert, &lia_report);
    assert_eq!(bundle.census().bounded, 1, "{}", bundle.summary());
    assert!(bundle.census().assumptions >= 1, "{}", bundle.summary());
    assert_eq!(
        bundle.status(),
        SignoffStatus::Conditional,
        "{}",
        bundle.summary()
    );
    let _ = SignoffObligationStatus::Proven;

    // No counted verdict (absent engine) refuses
    // certification by name: Unknown is not a certificate.
    let absent = SolverConfig {
        engines: vec![EngineConfig::with_program(
            EngineKind::Z3,
            "/nonexistent/z3",
        )],
        timeout: std::time::Duration::from_secs(5),
        policy: ratchet_formal::AgreementPolicy::SingleEngine,
        proof_cache: None,
        portfolio_workers: 1,
    };
    let err = certify_query(&absent, "absent", &q).expect_err("absent refuses");
    assert!(err.contains("no counted definite verdict"), "{err}");
}

#[test]
fn theory_certificates_int_array_fp_datatype_check() {
    if !solver_gate("theory_certificates") {
        return;
    }
    let cfg = SolverConfig::from_env().expect("env config");
    // Real cvc5 Alethe proofs for Int (linear and
    // nonlinear) / array / FP (classification and exact
    // arithmetic circuits) / datatype UNSAT queries:
    // anchor subproofs, theory
    // lemmas (`la_generic`, `cong`, `undefined`, ...)
    // checked by the ground theory checker, never by
    // rule name. Each certificate must reach Checked
    // with at least one ground-theory step and no trust.
    let cases: &[(&str, &str, &str)] = &[
        (
            "int-lia",
            "QF_LIA",
            "(set-logic QF_LIA)\n(declare-const x Int)\n(declare-const y Int)\n\
             (assert (> x 3))\n(assert (<= x y))\n(assert (<= y 3))\n(check-sat)\n",
        ),
        (
            "array-row",
            "QF_ABV",
            "(set-logic QF_ABV)\n(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))\n\
             (declare-const i (_ BitVec 8))\n(declare-const j (_ BitVec 8))\n\
             (assert (distinct i j))\n\
             (assert (not (= (select (store a i #x01) j) (select a j))))\n(check-sat)\n",
        ),
        (
            "array-cong",
            "QF_ALIA",
            "(set-logic QF_ALIA)\n(declare-const a (Array Int Int))\n\
             (declare-const b (Array Int Int))\n(assert (= a b))\n\
             (assert (not (= (select a 3) (select b 3))))\n(check-sat)\n",
        ),
        (
            "array-quantified",
            "ALL",
            "(set-logic ALL)\n(declare-const a (Array Int Int))\n\
             (declare-const b (Array Int Int))\n(assert (not (= a b)))\n\
             (assert (forall ((i Int)) (= (select a i) (select b i))))\n(check-sat)\n",
        ),
        (
            "fp-classify",
            "QF_FP",
            "(set-logic QF_FP)\n(declare-const x (_ FloatingPoint 8 24))\n\
             (assert (fp.isNaN x))\n(assert (fp.eq x x))\n(check-sat)\n",
        ),
        (
            "nia-square",
            "QF_NIA",
            "(set-logic QF_NIA)\n(declare-const x Int)\n\
             (assert (= (* x x) 2))\n(check-sat)\n",
        ),
        (
            "nia-commute",
            "QF_NIA",
            "(set-logic QF_NIA)\n(declare-const x Int)\n(declare-const y Int)\n\
             (assert (distinct (* x y) (* y x)))\n(check-sat)\n",
        ),
        (
            "nia-mono",
            "QF_NIA",
            "(set-logic QF_NIA)\n(declare-const x Int)\n\
             (assert (> x 2))\n(assert (< (* x x) (* 2 x)))\n(check-sat)\n",
        ),
        (
            "fp-add-inf",
            "QF_FP",
            "(set-logic QF_FP)\n\
             (assert (not (fp.isNaN (fp.add roundNearestTiesToEven (_ +oo 8 24) (_ -oo 8 24)))))\n(check-sat)\n",
        ),
        // Concrete FP arithmetic: cvc5's proof steps carry
        // the arithmetic equation, decided by the exact
        // circuit. (Symbolic FP arithmetic proofs from
        // cvc5 let-bind an exponential bit-blast DAG; those
        // steps are unchecked by name at the let-expansion
        // cap rather than expanded.)
        (
            "fp-add-concrete",
            "QF_FP",
            "(set-logic QF_FP)\n\
             (assert (not (= (fp.add roundNearestTiesToEven (fp #b0 #b01111111 #b00000000000000000000000) (fp #b0 #b01111111 #b00000000000000000000000)) (fp #b0 #b10000000 #b00000000000000000000000))))\n(check-sat)\n",
        ),
        (
            "fp-mul-concrete",
            "QF_FP",
            "(set-logic QF_FP)\n\
             (assert (not (= (fp.mul roundNearestTiesToEven (fp #b0 #b10000000 #b00000000000000000000000) (fp #b0 #b10000000 #b10000000000000000000000)) (fp #b0 #b10000001 #b10000000000000000000000))))\n(check-sat)\n",
        ),
        (
            "fp-sqrt-concrete",
            "QF_FP",
            "(set-logic QF_FP)\n\
             (assert (not (= (fp.sqrt roundNearestTiesToEven (fp #b0 #b10000001 #b00000000000000000000000)) (fp #b0 #b10000000 #b00000000000000000000000))))\n(check-sat)\n",
        ),
        (
            "fp-rem-concrete",
            "QF_FP",
            "(set-logic QF_FP)\n\
             (assert (not (= (fp.rem (fp #b0 #b10000001 #b01000000000000000000000) (fp #b0 #b10000000 #b00000000000000000000000)) (fp #b0 #b01111111 #b00000000000000000000000))))\n(check-sat)\n",
        ),
        (
            "fp-fma-concrete",
            "QF_FP",
            "(set-logic QF_FP)\n\
             (assert (not (= (fp.fma roundNearestTiesToEven (fp #b0 #b10000000 #b00000000000000000000000) (fp #b0 #b10000000 #b10000000000000000000000) (fp #b0 #b01111111 #b00000000000000000000000)) (fp #b0 #b10000001 #b11000000000000000000000))))\n(check-sat)\n",
        ),
        (
            "fp-tofp-concrete",
            "QF_FP",
            "(set-logic QF_FP)\n\
             (assert (not (= ((_ to_fp 8 24) roundNearestTiesToEven #x00000003) (fp #b0 #b10000000 #b10000000000000000000000))))\n(check-sat)\n",
        ),
        (
            "datatype-tester",
            "ALL",
            "(set-logic ALL)\n(declare-datatypes ((Lst 0)) (((nil) (cons (head Int) (tail Lst)))))\n\
             (declare-const xs Lst)\n(assert ((_ is cons) xs))\n\
             (assert ((_ is nil) xs))\n(check-sat)\n",
        ),
        (
            "datatype-selector",
            "ALL",
            "(set-logic ALL)\n(declare-datatypes ((Lst 0)) (((nil) (cons (head Int) (tail Lst)))))\n\
             (declare-const xs Lst)\n(assert (= xs (cons 3 nil)))\n\
             (assert (= (head xs) 4))\n(check-sat)\n",
        ),
    ];
    let mut fp_cert = None;
    let mut nia_cert = None;
    for (name, logic, text) in cases {
        let needs = ratchet_formal::QueryNeeds::from_logic_name(logic).expect("logic");
        let cert = ratchet_formal::cert::certify_smtlib(&cfg, name, text, needs)
            .unwrap_or_else(|e| panic!("certify {name}: {e}"));
        assert_eq!(cert.verdict, CertVerdict::Unsat, "{name}");
        let report = check_certificate(&cert, None);
        assert_eq!(
            report.status,
            CertCheckStatus::Checked,
            "{name}: {}",
            report.summary()
        );
        assert!(
            report.theory_steps >= 1,
            "{name}: ground-theory step counted: {}",
            report.summary()
        );
        assert_eq!(report.trust_steps, 0, "{name}: {}", report.summary());
        if *name == "fp-classify" {
            fp_cert = Some(cert);
        } else if *name == "nia-commute" {
            nia_cert = Some(cert);
        }
    }

    // Mutation: flip the FP theory lemma's sign inside
    // the cvc5 proof and recompute the proof hash. The
    // mutated lemma is false, so checking must Fail by
    // name -- not degrade to Unchecked.
    let mut mutated = fp_cert.expect("fp cert");
    let leg = mutated
        .legs
        .iter_mut()
        .find(|l| l.engine == "cvc5")
        .expect("cvc5 leg");
    let proof = leg.proof_text.clone().expect("cvc5 proof");
    let flipped = proof.replace(
        "(= (fp.eq x x) (not (fp.isNaN x)))",
        "(= (fp.eq x x) (fp.isNaN x))",
    );
    assert_ne!(flipped, proof, "mutation anchor present in proof:\n{proof}");
    leg.proof_sha256 = Some(sha256_hex(flipped.as_bytes()));
    leg.proof_text = Some(flipped);
    let report = check_certificate(&mutated, None);
    assert_eq!(
        report.status,
        CertCheckStatus::Failed,
        "mutated FP lemma must fail: {}",
        report.summary()
    );

    // Mutation: flip the nonlinear commutativity lemma
    // in the cvc5 proof. `distinct (x*y) (y*x)` is false,
    // so claiming it equals `true` must Fail by name.
    let mut mutated = nia_cert.expect("nia cert");
    let leg = mutated
        .legs
        .iter_mut()
        .find(|l| l.engine == "cvc5")
        .expect("cvc5 leg");
    let proof = leg.proof_text.clone().expect("cvc5 proof");
    let flipped = proof.replace(
        "(= (distinct (* x y) (* y x)) false)",
        "(= (distinct (* x y) (* y x)) true)",
    );
    assert_ne!(flipped, proof, "mutation anchor present in proof:\n{proof}");
    leg.proof_sha256 = Some(sha256_hex(flipped.as_bytes()));
    leg.proof_text = Some(flipped);
    let report = check_certificate(&mutated, None);
    assert_eq!(
        report.status,
        CertCheckStatus::Failed,
        "mutated nonlinear lemma must fail: {}",
        report.summary()
    );
}
