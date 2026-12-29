//! C2 Gate S: solver-selection configuration.
//!
//! Config parsing and policy shape are pure (env-map lookup,
//! no process-env mutation). Capability and verdict tests run
//! real engines when present, with the standing skip
//! discipline: absent = explicit SKIP lines, and
//! RATCHET_FORMAL_REQUIRE_SOLVERS=1 makes absence a failure.
//! Bitwuzla is required only when RATCHET_FORMAL_BITWUZLA is
//! set (a parallel stream sets it); then its BV verdicts must
//! agree with the pair and its QF_LIA refusal must be named
//! by the capability gate, not surface mid-discharge.

use ratchet_formal::smt::{Expr, Query};
use ratchet_formal::{
    solver_gate, AgreementPolicy, EngineKind, QueryNeeds, SolverConfig,
};
use std::collections::BTreeMap;
use std::time::Duration;

fn cfg_from(pairs: &[(&str, &str)]) -> Result<SolverConfig, String> {
    let map: BTreeMap<String, String> = pairs
        .iter()
        .map(|(k, v)| (k.to_string(), v.to_string()))
        .collect();
    SolverConfig::from_env_map(&|k| map.get(k).cloned())
}

#[test]
fn gate_s_default_is_z3_cvc5_pair() {
    let cfg = cfg_from(&[]).expect("default config");
    assert_eq!(cfg.engine_names(), "z3, cvc5");
    assert_eq!(cfg.policy, AgreementPolicy::PairRequired);
    assert_eq!(cfg.timeout, Duration::from_secs(120));
}

#[test]
fn gate_s_env_path_overrides_do_not_change_selection() {
    // Compat: existing invocations setting only paths (incl.
    // BITWUZLA, set by a parallel stream) keep the pair.
    let cfg = cfg_from(&[
        ("RATCHET_FORMAL_Z3", "/opt/z3"),
        ("RATCHET_FORMAL_CVC5", "/opt/cvc5"),
        ("RATCHET_FORMAL_BITWUZLA", "/opt/bitwuzla"),
    ])
    .expect("path overrides");
    assert_eq!(cfg.engine_names(), "z3, cvc5");
    assert_eq!(cfg.policy, AgreementPolicy::PairRequired);
    assert_eq!(cfg.engines[0].program, "/opt/z3");
    assert_eq!(cfg.engines[1].program, "/opt/cvc5");
}

#[test]
fn gate_s_selection_and_policy_parsing() {
    let cfg = cfg_from(&[
        ("RATCHET_FORMAL_SOLVERS", "bitwuzla,z3"),
        ("RATCHET_FORMAL_BITWUZLA", "/opt/bitwuzla"),
        ("RATCHET_FORMAL_SOLVER_TIMEOUT_SECS", "7"),
    ])
    .expect("selection");
    assert_eq!(cfg.engine_names(), "bitwuzla, z3");
    assert_eq!(cfg.engines[0].program, "/opt/bitwuzla");
    assert_eq!(cfg.timeout, Duration::from_secs(7));

    let cfg = cfg_from(&[
        ("RATCHET_FORMAL_SOLVERS", "bitwuzla"),
        ("RATCHET_FORMAL_AGREEMENT", "single"),
    ])
    .expect("single-engine selection");
    assert_eq!(cfg.policy, AgreementPolicy::SingleEngine);
    assert!(cfg.describe().contains("single"), "{}", cfg.describe());
}

#[test]
fn gate_s_malformed_config_refuses_by_name() {
    // One engine without explicit single policy: refused,
    // never silently weakened.
    let e = cfg_from(&[("RATCHET_FORMAL_SOLVERS", "z3")]).unwrap_err();
    assert!(e.contains("pair-required"), "{e}");
    // Single policy with two engines.
    let e = cfg_from(&[("RATCHET_FORMAL_AGREEMENT", "single")]).unwrap_err();
    assert!(e.contains("single-engine"), "{e}");
    // Unknown engine / policy / timeout / duplicate / empty.
    for pairs in [
        vec![("RATCHET_FORMAL_SOLVERS", "boolector")],
        vec![("RATCHET_FORMAL_AGREEMENT", "majority")],
        vec![("RATCHET_FORMAL_SOLVER_TIMEOUT_SECS", "soon")],
        vec![("RATCHET_FORMAL_SOLVERS", "z3,z3")],
        vec![("RATCHET_FORMAL_SOLVERS", "")],
    ] {
        assert!(cfg_from(&pairs).is_err(), "{pairs:?} must refuse");
    }
}

fn bv_query(sat: bool) -> Query {
    let mut q = Query::new();
    let x = Expr::bv_var("x", 8);
    q.assert(Expr::eq(x.clone(), Expr::bv(3, 8)));
    if !sat {
        q.assert(Expr::eq(x, Expr::bv(4, 8)));
    }
    q
}

fn lia_query() -> Query {
    let mut q = Query::new();
    let y = Expr::int_var("y");
    q.assert(Expr::ugt(y, Expr::int(3)));
    q
}

#[test]
fn gate_s_pair_and_single_verdicts() {
    if !solver_gate("gate_s_pair_and_single_verdicts") {
        return;
    }
    let pair = SolverConfig::from_env().expect("env config");
    let rs = pair.check(&bv_query(true)).expect("pair sat");
    assert_eq!(rs.len(), 2);
    assert!(rs.iter().all(|r| r.is_sat()), "{rs:?}");
    let rs = pair.check(&bv_query(false)).expect("pair unsat");
    assert!(rs.iter().all(|r| r.is_unsat()), "{rs:?}");
    // Int-sorted query under the default pair.
    let rs = pair.check(&lia_query()).expect("pair lia");
    assert!(rs.iter().all(|r| r.is_sat()), "{rs:?}");

    let single = SolverConfig::single(EngineKind::Z3);
    let rs = single.check(&bv_query(false)).expect("single unsat");
    assert_eq!(rs.len(), 1);
    assert!(rs[0].is_unsat());
}

#[test]
fn gate_s_bitwuzla_bv_verdicts_and_lia_capability_refusal() {
    // Bitwuzla runs only when configured by path (parallel
    // stream sets RATCHET_FORMAL_BITWUZLA); absence without
    // the variable is an explicit skip, with it a failure.
    let Some(path) = std::env::var("RATCHET_FORMAL_BITWUZLA").ok() else {
        eprintln!(
            "SKIP gate_s_bitwuzla: RATCHET_FORMAL_BITWUZLA unset; bitwuzla verdict set not run"
        );
        return;
    };
    let single = SolverConfig {
        engines: vec![ratchet_formal::EngineConfig::with_program(
            EngineKind::Bitwuzla,
            path.clone(),
        )],
        timeout: Duration::from_secs(30),
        policy: AgreementPolicy::SingleEngine,
        proof_cache: None,
        portfolio_workers: 1,
    };
    let caps = single.probe();
    assert_eq!(caps.len(), 1);
    assert!(caps[0].available, "bitwuzla at {path}: {}", caps[0].detail);
    assert!(caps[0].qf_bv, "bitwuzla QF_BV probe: {}", caps[0].detail);
    // BV verdict set: SAT + UNSAT through the same emission.
    let rs = single.check(&bv_query(true)).expect("bitwuzla bv sat");
    assert!(rs[0].is_sat(), "{rs:?}");
    let rs = single.check(&bv_query(false)).expect("bitwuzla bv unsat");
    assert!(rs[0].is_unsat(), "{rs:?}");
    // QF_LIA: bitwuzla is BV-only. The capability gate must
    // refuse by name at startup / before discharge.
    assert!(
        !caps[0].qf_lia,
        "bitwuzla unexpectedly supports QF_LIA; update the ledger"
    );
    let e = single
        .validate(QueryNeeds { lia: true, bv: false, quantified: false, mutual_rec: false, datatypes: false, fp: false, arrays: false })
        .unwrap_err();
    assert!(e.contains("bitwuzla"), "{e}");
    assert!(e.contains("QF_LIA"), "{e}");
    let e = single.check(&lia_query()).unwrap_err();
    assert!(e.contains("bitwuzla"), "{e}");
    // Pairing bitwuzla for Int-sorted discharge is likewise
    // a named configuration error, not a mid-proof Unknown.
    let pair = SolverConfig {
        engines: vec![
            ratchet_formal::EngineConfig::with_program(EngineKind::Bitwuzla, path),
            ratchet_formal::EngineConfig::new(EngineKind::Z3),
        ],
        timeout: Duration::from_secs(30),
        policy: AgreementPolicy::PairRequired,
        proof_cache: None,
        portfolio_workers: 1,
    };
    if solver_gate("gate_s_bitwuzla_pair_lia") {
        let e = pair.check(&lia_query()).unwrap_err();
        assert!(e.contains("bitwuzla"), "{e}");
        // ... while a BV-only pair discharge agrees.
        let rs = pair.check(&bv_query(false)).expect("bitwuzla+z3 bv");
        assert!(rs.iter().all(|r| r.is_unsat()), "{rs:?}");
    }
}

/// Engine-pair ruling (2026-12-25): pair-required is any
/// two independent engines, not specifically z3+cvc5.
/// Yices is a supported engine kind (SMT-LIB via
/// yices-smt2); the default pair is unchanged.
#[test]
fn engpair_yices_selection_and_independence() {
    let cfg = cfg_from(&[
        ("RATCHET_FORMAL_SOLVERS", "bitwuzla,yices"),
        ("RATCHET_FORMAL_YICES", "/opt/yices-smt2"),
    ])
    .expect("bitwuzla+yices selection");
    assert_eq!(cfg.engine_names(), "bitwuzla, yices");
    assert_eq!(cfg.policy, AgreementPolicy::PairRequired);
    assert_eq!(cfg.engines[1].program, "/opt/yices-smt2");
    // Default program for yices is the SMT-LIB front end
    // (a path-env override in the process env may replace
    // it in the built config, so assert the kind default).
    assert_eq!(EngineKind::Yices.default_program(), "yices-smt2");
    let cfg = cfg_from(&[("RATCHET_FORMAL_SOLVERS", "yices,z3")])
        .expect("yices+z3 selection");
    assert_eq!(cfg.engine_names(), "yices, z3");
    // Same kind twice is one engine agreeing with itself:
    // refused by name even hand-built past env parsing.
    let dup = SolverConfig {
        engines: vec![
            ratchet_formal::EngineConfig::new(EngineKind::Z3),
            ratchet_formal::EngineConfig::with_program(
                EngineKind::Z3,
                "/opt/other-z3",
            ),
        ],
        timeout: Duration::from_secs(30),
        policy: AgreementPolicy::PairRequired,
        proof_cache: None,
        portfolio_workers: 1,
    };
    let e = dup.check_shape().unwrap_err();
    assert!(e.contains("independent"), "{e}");
}

/// Counted verdict under the ruling: two agreeing definite
/// legs count, Unknown legs neither count nor veto, one
/// definite leg alone never counts, disagreement never
/// counts.
#[test]
fn engpair_agreed_verdict() {
    use ratchet_formal::smt::{SolverResult, Verdict};
    use std::collections::BTreeMap;
    let r = |name: &str, v: Verdict| SolverResult {
        solver: name.to_string(),
        verdict: v,
        elapsed: Duration::ZERO,
        cached: false,
    };
    let sat = || Verdict::Sat(BTreeMap::new());
    let unk = || Verdict::Unknown("timeout".into());
    assert_eq!(
        SolverConfig::agreed_verdict(&[r("bitwuzla", Verdict::Unsat), r("yices", Verdict::Unsat)]),
        Some(false)
    );
    assert_eq!(
        SolverConfig::agreed_verdict(&[
            r("z3", unk()),
            r("bitwuzla", Verdict::Unsat),
            r("yices", Verdict::Unsat),
        ]),
        Some(false)
    );
    assert_eq!(
        SolverConfig::agreed_verdict(&[r("bitwuzla", Verdict::Unsat), r("yices", unk())]),
        None
    );
    assert_eq!(
        SolverConfig::agreed_verdict(&[r("bitwuzla", sat()), r("yices", Verdict::Unsat)]),
        None
    );
    assert_eq!(
        SolverConfig::agreed_verdict(&[r("z3", sat()), r("cvc5", sat())]),
        Some(true)
    );
}

/// Yices verdicts through the same SMT-LIB emission when
/// configured by path (absence without the variable is an
/// explicit skip, with it a failure -- bitwuzla discipline).
#[test]
fn engpair_yices_verdicts() {
    let Some(path) = std::env::var("RATCHET_FORMAL_YICES").ok() else {
        eprintln!(
            "SKIP engpair_yices: RATCHET_FORMAL_YICES unset; yices verdict set not run"
        );
        return;
    };
    let pair = SolverConfig {
        engines: vec![
            ratchet_formal::EngineConfig::with_program(EngineKind::Yices, path),
            ratchet_formal::EngineConfig::new(EngineKind::Z3),
        ],
        timeout: Duration::from_secs(30),
        policy: AgreementPolicy::PairRequired,
        proof_cache: None,
        portfolio_workers: 1,
    };
    let caps = pair.probe();
    assert!(caps[0].available, "yices: {}", caps[0].detail);
    assert!(caps[0].qf_bv, "yices QF_BV probe: {}", caps[0].detail);
    assert!(caps[0].qf_lia, "yices QF_LIA probe: {}", caps[0].detail);
    for (q, want_sat) in [(bv_query(true), true), (bv_query(false), false)] {
        let rs = pair.check(&q).expect("yices+z3 bv");
        assert_eq!(
            SolverConfig::agreed_verdict(&rs),
            Some(want_sat),
            "{rs:?}"
        );
    }
    let rs = pair.check(&lia_query()).expect("yices+z3 lia");
    assert_eq!(SolverConfig::agreed_verdict(&rs), Some(true), "{rs:?}");
}
