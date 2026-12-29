//! Info-flow / noninterference: bounded self-composition
//! and inductive unwinding, checked against exhaustive
//! concrete pair enumeration; explicit, implicit (timing),
//! and declassified flows; classification census refusals
//! and vacuous assumptions refuse by name.

use ratchet_formal::corpus::{encode_corpus_entry, STDLIB_CORPUS};
use ratchet_formal::info_flow::{
    check_info_flow_with, prove_info_flow_step_with, taint_report, Declassification,
    InfoFlowOptions, InfoFlowPolicy, InfoFlowVerdict, TaintKind,
};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::solver_gate;
use ratchet_formal::ts::{Assign, TransitionSystem, Var};
use std::collections::BTreeMap;

fn var(name: &str) -> Var {
    Var {
        name: name.into(),
        sort: Sort::Int,
    }
}
fn iv(name: &str) -> Expr {
    Expr::int_var(name)
}
fn eq1(name: &str) -> Expr {
    Expr::eq(iv(name), Expr::int(1))
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Safe,
    ExplicitLeak,
    TimingLeak,
    Declassifiable,
}

/// key_q is secret state loaded from secret key_in under en.
/// grant_q / valid / data are the public observables.
fn fixture(mode: Mode) -> TransitionSystem {
    let match_expr = Expr::eq(iv("key_q"), iv("guess"));
    let grant_next = match mode {
        Mode::Safe | Mode::TimingLeak => iv("en"),
        Mode::ExplicitLeak => Expr::ite(match_expr.clone(), Expr::int(1), Expr::int(0)),
        Mode::Declassifiable => Expr::ite(
            eq1("en"),
            Expr::ite(match_expr.clone(), Expr::int(1), Expr::int(0)),
            Expr::int(0),
        ),
    };
    let valid = match mode {
        Mode::TimingLeak => Expr::ite(match_expr, Expr::int(1), Expr::int(0)),
        _ => iv("en"),
    };
    let mut leaves = BTreeMap::new();
    leaves.insert("grant".to_string(), eq1("grant_q"));
    TransitionSystem {
        name: "info-flow-fixture".into(),
        state: vec![var("key_q"), var("count"), var("grant_q")],
        inputs: vec![var("key_in"), var("guess"), var("en"), var("pub_data")],
        init: vec![
            ("key_q".into(), Expr::int(0)),
            ("count".into(), Expr::int(0)),
            ("grant_q".into(), Expr::int(0)),
        ],
        step: vec![
            // Implicit-flow shape: value independent of the
            // secret, control dependent on it.
            Assign {
                target: "muxed".into(),
                sort: Sort::Int,
                expr: Expr::ite(
                    Expr::eq(iv("key_q"), Expr::int(0)),
                    iv("pub_data"),
                    iv("pub_data"),
                ),
            },
            Assign {
                target: "direct".into(),
                sort: Sort::Int,
                expr: iv("key_q"),
            },
        ],
        constraints: vec![],
        next_state: vec![
            (
                "key_q".into(),
                Expr::ite(eq1("en"), iv("key_in"), iv("key_q")),
            ),
            ("count".into(), Expr::add(iv("count"), iv("en"))),
            ("grant_q".into(), grant_next),
        ],
        post_commit: vec![],
        outputs: vec![
            ("valid".into(), valid),
            ("data".into(), iv("muxed")),
            ("raw".into(), iv("direct")),
            (
                "grant_now".into(),
                Expr::ite(
                    eq1("en"),
                    Expr::ite(
                        Expr::eq(iv("key_q"), iv("guess")),
                        Expr::int(1),
                        Expr::int(0),
                    ),
                    Expr::int(0),
                ),
            ),
        ],
        leaves,
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    }
}

fn policy() -> InfoFlowPolicy {
    InfoFlowPolicy::new(
        vec!["key_in".into()],
        vec!["grant".into(), "valid".into(), "data".into()],
    )
    .with_secret_state(vec!["key_q".into()])
}

fn options(depth: usize) -> InfoFlowOptions {
    InfoFlowOptions {
        depth,
        ..Default::default()
    }
}

/// Exhaustive concrete pair enumeration, depth 2, small
/// domains: public inputs shared, secret key_in and initial
/// key_q differ freely. Returns true iff some pair's
/// observable sequence differs.
fn concrete_leak(mode: Mode) -> bool {
    let ts = fixture(mode);
    let obs = ["grant", "valid", "data"];
    let run = |key0: u128, secrets: [u128; 2], public: [(u128, u128, u128); 2]| {
        let mut state: BTreeMap<String, u128> = [
            ("key_q".into(), key0),
            ("count".into(), 0),
            ("grant_q".into(), 0),
        ]
        .into_iter()
        .collect();
        let mut seq = Vec::new();
        for t in 0..2 {
            let (guess, en, pub_data) = public[t];
            let inputs: BTreeMap<String, u128> = [
                ("key_in".into(), secrets[t]),
                ("guess".into(), guess),
                ("en".into(), en),
                ("pub_data".into(), pub_data),
            ]
            .into_iter()
            .collect();
            let (env, next, outs, legal, _) = ts.eval_tick(&state, &inputs);
            assert!(legal);
            seq.push((eq1("grant_q").eval(&env), outs["valid"], outs["data"]));
            state = next;
        }
        let _ = obs;
        seq
    };
    for guess0 in 0..2 {
        for en0 in 0..2 {
            for guess1 in 0..2 {
                for en1 in 0..2 {
                    let public = [(guess0, en0, 7), (guess1, en1, 9)];
                    let base = run(0, [0, 0], public);
                    for key0 in 0..2 {
                        for s0 in 0..2 {
                            for s1 in 0..2 {
                                if run(key0, [s0, s1], public) != base {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    false
}

#[test]
fn bounded_matches_concrete_enumeration() {
    if !solver_gate("info_flow_bounded") {
        return;
    }
    for (mode, want_leak) in [
        (Mode::Safe, false),
        (Mode::ExplicitLeak, true),
        (Mode::TimingLeak, true),
    ] {
        assert_eq!(concrete_leak(mode), want_leak, "concrete oracle");
        let report = check_info_flow_with(&fixture(mode), &policy(), &options(2)).unwrap();
        if want_leak {
            assert_eq!(
                report.verdict,
                InfoFlowVerdict::Leak,
                "{}",
                report.summary()
            );
            let cex = report.counterexample.expect("leak counterexample");
            assert!(cex.replay_verified, "leak must replay: {cex:?}");
        } else {
            assert_eq!(
                report.verdict,
                InfoFlowVerdict::ProvenBounded,
                "{}",
                report.summary()
            );
        }
    }
}

#[test]
fn unwinding_proves_safe_and_catches_mutant() {
    if !solver_gate("info_flow_unwinding") {
        return;
    }
    let report = prove_info_flow_step_with(&fixture(Mode::Safe), &policy(), &options(8)).unwrap();
    assert_eq!(
        report.verdict,
        InfoFlowVerdict::ProvenInductive,
        "{}",
        report.summary()
    );
    // Mutant: grant registers the secret comparison.
    let report =
        prove_info_flow_step_with(&fixture(Mode::ExplicitLeak), &policy(), &options(8)).unwrap();
    assert_eq!(
        report.verdict,
        InfoFlowVerdict::Leak,
        "{}",
        report.summary()
    );
    assert!(report.counterexample.unwrap().replay_verified);
}

#[test]
fn declassification_is_named_and_scoped() {
    if !solver_gate("info_flow_declassify") {
        return;
    }
    let ts = fixture(Mode::Declassifiable);
    let policy = || {
        let mut p = policy();
        p.observables = vec!["grant_now".into(), "valid".into(), "data".into()];
        p
    };
    // Without declassification the grant bit leaks.
    let report = check_info_flow_with(&ts, &policy(), &options(3)).unwrap();
    assert_eq!(report.verdict, InfoFlowVerdict::Leak);
    // Declassify grant exactly on en cycles: proven, named.
    let mut p = policy();
    p.declassifications.push(Declassification {
        name: "grant-on-enable".into(),
        observable: Some("grant_now".into()),
        condition: eq1("en"),
    });
    let report = check_info_flow_with(&ts, &p, &options(3)).unwrap();
    assert_eq!(
        report.verdict,
        InfoFlowVerdict::ProvenBounded,
        "{}",
        report.summary()
    );
    assert_eq!(
        report.declassifications,
        vec!["grant-on-enable".to_string()]
    );
    // A declassification whose condition never covers the
    // leaking cycle does not hide the leak.
    let mut p2 = policy();
    p2.declassifications.push(Declassification {
        name: "wrong-window".into(),
        observable: Some("grant_now".into()),
        condition: Expr::eq(iv("en"), Expr::int(0)),
    });
    let report = check_info_flow_with(&ts, &p2, &options(3)).unwrap();
    assert_eq!(report.verdict, InfoFlowVerdict::Leak);
}

#[test]
fn taint_distinguishes_explicit_and_implicit() {
    let flows = taint_report(&fixture(Mode::Safe), &policy()).unwrap();
    assert!(
        flows
            .iter()
            .any(|f| f.source == "key_q" && f.sink == "data" && f.kind == TaintKind::Implicit),
        "implicit flow key_q -> data: {flows:?}"
    );
    assert!(
        !flows.iter().any(|f| f.sink == "valid"),
        "valid is clean in safe mode: {flows:?}"
    );
    let mut p = policy();
    p.observables.push("raw".into());
    let flows = taint_report(&fixture(Mode::Safe), &p).unwrap();
    assert!(
        flows
            .iter()
            .any(|f| f.source == "key_q" && f.sink == "raw" && f.kind == TaintKind::Explicit),
        "explicit flow key_q -> raw: {flows:?}"
    );
}

#[test]
fn invariant_discharged_and_vacuity_refused() {
    if !solver_gate("info_flow_invariant") {
        return;
    }
    let ts = fixture(Mode::Safe);
    let mut o = options(3);
    o.assumptions = vec![("en-nonneg".into(), Expr::sge(iv("en"), Expr::int(0)))];
    o.invariant = Some(Expr::sge(iv("count"), Expr::int(0)));
    let report = check_info_flow_with(&ts, &policy(), &o).unwrap();
    assert_eq!(report.verdict, InfoFlowVerdict::ProvenBounded);
    assert!(report.legs.iter().any(|l| l.name == "invariant-step"));
    // False invariant: not discharged, verdict Unknown,
    // never a proof resting on it.
    let mut o = options(3);
    o.assumptions = vec![("en-nonneg".into(), Expr::sge(iv("en"), Expr::int(0)))];
    o.invariant = Some(Expr::sle(iv("count"), Expr::int(0)));
    // count increments by en; with en free the step fails.
    let report = check_info_flow_with(&ts, &policy(), &o).unwrap();
    assert_eq!(report.verdict, InfoFlowVerdict::Unknown);
    // Vacuous assumptions refuse by name.
    let mut o = options(2);
    o.assumptions = vec![
        ("en-on".into(), eq1("en")),
        ("en-off".into(), Expr::eq(iv("en"), Expr::int(0))),
    ];
    let err = check_info_flow_with(&ts, &policy(), &o).unwrap_err();
    assert!(err.contains("vacuous"), "{err}");
}

#[test]
fn classification_census_refusals() {
    let ts = fixture(Mode::Safe);
    // Explicit public list leaving an input unclassified.
    let mut p = policy();
    p.public_inputs = Some(vec!["guess".into(), "en".into()]);
    let err = check_info_flow_with(&ts, &p, &options(2)).unwrap_err();
    assert!(err.contains("unclassified"), "{err}");
    // Unknown observable.
    let mut p = policy();
    p.observables.push("nope".into());
    let err = check_info_flow_with(&ts, &p, &options(2)).unwrap_err();
    assert!(err.contains("does not resolve"), "{err}");
    // Secret input that is not an input.
    let mut p = policy();
    p.secret_inputs.push("ghost".into());
    let err = check_info_flow_with(&ts, &p, &options(2)).unwrap_err();
    assert!(err.contains("not a input"), "{err}");
    // Depth out of range.
    let err = check_info_flow_with(&ts, &policy(), &options(0)).unwrap_err();
    assert!(err.contains("depth"), "{err}");
    // No observables.
    let mut p = policy();
    p.observables.clear();
    let err = check_info_flow_with(&ts, &p, &options(2)).unwrap_err();
    assert!(err.contains("no observables"), "{err}");
}

#[test]
fn encoded_pipe_valid_payload_does_not_flow_to_valid() {
    if !solver_gate("info_flow_encoded") {
        return;
    }
    let entry = STDLIB_CORPUS
        .iter()
        .find(|e| e.name == "PipeValidCL")
        .expect("PipeValidCL in corpus");
    let enc = encode_corpus_entry(entry).expect("encode PipeValidCL");
    let ts = &enc.ts;
    let secret_inputs: Vec<String> = ts
        .inputs
        .iter()
        .map(|v| v.name.clone())
        .filter(|n| n.contains("payload") || n.contains("data"))
        .collect();
    let secret_state: Vec<String> = ts
        .state
        .iter()
        .map(|v| v.name.clone())
        .filter(|n| n.contains("payload") || n.contains("data"))
        .collect();
    let valid_leaf = ts
        .leaves
        .keys()
        .find(|n| n.contains("valid"))
        .cloned()
        .expect("valid leaf");
    println!(
        "PipeValidCL secret_inputs={secret_inputs:?} secret_state={secret_state:?} observable={valid_leaf}"
    );
    assert!(!secret_inputs.is_empty() || !secret_state.is_empty());
    let p = InfoFlowPolicy::new(secret_inputs, vec![format!("leaf:{valid_leaf}")])
        .with_secret_state(secret_state);
    let report = check_info_flow_with(ts, &p, &options(4)).unwrap();
    println!("PipeValidCL info-flow: {}", report.summary());
    assert_eq!(
        report.verdict,
        InfoFlowVerdict::ProvenBounded,
        "{}",
        report.summary()
    );
}
