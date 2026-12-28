//! IC3 / PDR invariant strengthening (2026-12-28):
//! safety whose statement is not inductive, discovered
//! strengthening checked against a concrete reachable-
//! state oracle, counterexample replay, seed/auto
//! invariant validation, caps and named refusals as
//! mutation controls. Tool/solver absence is
//! skip-with-lines (failure under the REQUIRE gates).

use ratchet_formal::corpus::{encode_corpus_entry, STDLIB_CORPUS};
use ratchet_formal::ic3::{prove_safety_ic3, prove_safety_ic3_with, Ic3Options, Ic3Verdict};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::solver::{EngineKind, SolverConfig};
use ratchet_formal::solver_gate;
use ratchet_formal::ts::{TransitionSystem, Var};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

fn var(name: &str, sort: Sort) -> Var {
    Var {
        name: name.into(),
        sort,
    }
}

fn ts_shell(
    name: &str,
    state: Vec<Var>,
    inputs: Vec<Var>,
    init: Vec<(String, Expr)>,
    next_state: Vec<(String, Expr)>,
) -> TransitionSystem {
    TransitionSystem {
        name: name.into(),
        state,
        inputs,
        init,
        step: Vec::new(),
        constraints: Vec::new(),
        next_state,
        post_commit: Vec::new(),
        outputs: Vec::new(),
        leaves: BTreeMap::new(),
        obligations: Vec::new(),
        auto_invariant: None,
        schedule: Vec::new(),
        assumptions: Vec::new(),
        shapes: Vec::new(),
    }
}

/// Phase/count machine. Safe form cycles
/// (F,0)->(T,1)->(F,1)->(T,2)->(F,0) on `en` ticks.
/// `count <= 2` is true but not inductive: an arbitrary
/// (F,2) state increments to 3. The strengthening
/// `phase || count <= 1` is what IC3 must discover.
/// Unsafe form increments on every `en` tick and
/// reaches count 3 in three ticks.
fn phase_counter_ts(unsafe_form: bool) -> TransitionSystem {
    let phase = Expr::bool_var("phase");
    let count = Expr::int_var("count");
    let en = Expr::bool_var("en");
    let next_phase = Expr::ite(en.clone(), phase.clone().not(), phase.clone());
    let stepped = if unsafe_form {
        Expr::add(count.clone(), Expr::int(1))
    } else {
        Expr::ite(
            phase.clone().not(),
            Expr::add(count.clone(), Expr::int(1)),
            Expr::ite(
                Expr::uge(count.clone(), Expr::int(2)),
                Expr::int(0),
                count.clone(),
            ),
        )
    };
    let next_count = Expr::ite(en, stepped, count);
    ts_shell(
        if unsafe_form {
            "phase-counter-unsafe"
        } else {
            "phase-counter"
        },
        vec![var("phase", Sort::Bool), var("count", Sort::Int)],
        vec![var("en", Sort::Bool)],
        vec![
            ("phase".into(), Expr::Bool(false)),
            ("count".into(), Expr::int(0)),
        ],
        vec![("phase".into(), next_phase), ("count".into(), next_count)],
    )
}

fn bad_count() -> Expr {
    Expr::ugt(Expr::int_var("count"), Expr::int(2))
}

/// Independent oracle: concrete reachable states under
/// every input combination, BFS to `max_depth` ticks
/// (bounded: the unsafe form's reachable set is
/// infinite over Int count).
fn reachable(ts: &TransitionSystem, max_depth: usize) -> BTreeSet<Vec<u128>> {
    let key = |state: &BTreeMap<String, u128>| {
        ts.state
            .iter()
            .map(|v| state.get(&v.name).copied().unwrap_or(0))
            .collect::<Vec<_>>()
    };
    let init = ts.initial_state();
    let mut seen = BTreeSet::from([key(&init)]);
    let mut queue = VecDeque::from([(init, 0usize)]);
    while let Some((state, depth)) = queue.pop_front() {
        if depth >= max_depth {
            continue;
        }
        for bits in 0..(1usize << ts.inputs.len()) {
            let inputs: BTreeMap<String, u128> = ts
                .inputs
                .iter()
                .enumerate()
                .map(|(i, v)| (v.name.clone(), ((bits >> i) & 1) as u128))
                .collect();
            let (_env, next, _out, legal, _violated) = ts.eval_tick(&state, &inputs);
            if legal && seen.insert(key(&next)) {
                queue.push_back((next, depth + 1));
            }
        }
    }
    seen
}

#[test]
fn ic3_discovers_strengthening() {
    if !solver_gate("ic3_discovers_strengthening") {
        return;
    }
    let ts = phase_counter_ts(false);
    let bad = bad_count();

    // The safety statement alone is not inductive:
    // one-step induction must fail on the step leg.
    let direct = ts.prove_safety(&bad.clone().not(), &bad);
    println!("direct induction: {}", direct.summary());
    assert!(!direct.proven(), "count<=2 must not be inductive alone");
    assert!(
        direct.step.0.is_sat() || direct.step.1.is_sat(),
        "direct step leg must be SAT: {}",
        direct.summary()
    );

    let report = prove_safety_ic3(&ts, &bad).unwrap();
    println!("{}", report.summary());
    for (i, frame) in report.frames.iter().enumerate() {
        for clause in frame {
            println!("  F{} clause: {clause}", i + 1);
        }
    }
    assert!(report.proven(), "{}", report.summary());
    assert!(report.learned_clauses >= 1, "{}", report.summary());
    assert_eq!(report.final_obligations.len(), 3);
    for obligation in &report.final_obligations {
        assert!(
            obligation.results.iter().all(|r| r.is_unsat()),
            "{} not pair-UNSAT: {:?}",
            obligation.name,
            obligation.results
        );
    }
    let invariant = report.invariant.clone().expect("invariant");

    // Differential oracle: every concretely reachable
    // state satisfies the discovered invariant and is
    // not bad; the invariant is strictly stronger than
    // the safety statement (it excludes (F,2)).
    let reach = reachable(&ts, 16);
    assert!(reach.len() >= 4, "reachable set too small: {reach:?}");
    for key in &reach {
        let state: BTreeMap<String, u128> = ts
            .state
            .iter()
            .map(|v| v.name.clone())
            .zip(key.iter().copied())
            .collect();
        assert_eq!(bad.eval(&state), 0, "reachable bad state {state:?}");
        assert_ne!(
            invariant.eval(&state),
            0,
            "reachable state violates discovered invariant {state:?}"
        );
    }
    let excluded: BTreeMap<String, u128> =
        BTreeMap::from([("phase".into(), 0), ("count".into(), 2)]);
    assert_eq!(bad.eval(&excluded), 0, "(F,2) satisfies safety");
    assert_eq!(
        invariant.eval(&excluded),
        0,
        "discovered invariant must exclude the non-inductive (F,2) state"
    );
}

#[test]
fn ic3_counterexample_replays() {
    if !solver_gate("ic3_counterexample_replays") {
        return;
    }
    let ts = phase_counter_ts(true);
    let bad = bad_count();
    // Oracle agrees the unsafe form reaches bad.
    assert!(
        reachable(&ts, 4).iter().any(|key| key[1] > 2),
        "oracle must reach bad in the unsafe form"
    );
    let report = prove_safety_ic3(&ts, &bad).unwrap();
    println!("{}", report.summary());
    let cex = match &report.verdict {
        Ic3Verdict::Counterexample(cex) => cex,
        other => panic!(
            "expected counterexample, got {other:?}: {}",
            report.summary()
        ),
    };
    assert_eq!(cex.states.len(), 4, "three en ticks to count 3: {cex:?}");
    assert_eq!(cex.inputs.len(), 3);
    assert!(cex.inputs.iter().all(|i| i["en"] == 1), "{cex:?}");
    assert_eq!(cex.states.last().unwrap()["count"], 3);
    // Independent replay in the test, not only inside
    // the library.
    let mut state = ts.initial_state();
    assert_eq!(state, cex.states[0]);
    for (i, inputs) in cex.inputs.iter().enumerate() {
        let (_env, next, _out, legal, _violated) = ts.eval_tick(&state, inputs);
        assert!(legal, "tick {i} illegal");
        assert_eq!(next, cex.states[i + 1], "tick {i} next state");
        state = next;
    }
    assert_ne!(bad.eval(&state), 0, "last state must be bad");

    // Initial bad state: zero-tick counterexample.
    let mut ts_init_bad = phase_counter_ts(false);
    ts_init_bad.init[1].1 = Expr::int(3);
    let report = prove_safety_ic3(&ts_init_bad, &bad).unwrap();
    println!("init-bad: {}", report.summary());
    match &report.verdict {
        Ic3Verdict::Counterexample(cex) => {
            assert_eq!(cex.states.len(), 1);
            assert!(cex.inputs.is_empty());
        }
        other => panic!("expected zero-tick counterexample, got {other:?}"),
    }
}

#[test]
fn ic3_seed_and_auto_invariant() {
    if !solver_gate("ic3_seed_and_auto_invariant") {
        return;
    }
    // Relational seed: x <= y /\ y <= 2 proves x <= 2,
    // which is not inductive alone (x=2,y=3 steps to 3).
    let x = Expr::int_var("x");
    let y = Expr::int_var("y");
    let inc = Expr::bool_var("inc");
    let ts = ts_shell(
        "xy",
        vec![var("x", Sort::Int), var("y", Sort::Int)],
        vec![var("inc", Sort::Bool)],
        vec![("x".into(), Expr::int(0)), ("y".into(), Expr::int(0))],
        vec![
            (
                "x".into(),
                Expr::ite(
                    Expr::ult(x.clone(), y.clone()),
                    Expr::add(x.clone(), Expr::int(1)),
                    x.clone(),
                ),
            ),
            (
                "y".into(),
                Expr::ite(
                    Expr::and(vec![inc, Expr::ult(y.clone(), Expr::int(2))]),
                    Expr::add(y.clone(), Expr::int(1)),
                    y.clone(),
                ),
            ),
        ],
    );
    let bad = Expr::ugt(x.clone(), Expr::int(2));
    let direct = ts.prove_safety(&bad.clone().not(), &bad);
    assert!(!direct.proven(), "x<=2 must not be inductive alone");
    let options = Ic3Options {
        predicates: vec![Expr::ule(x.clone(), y.clone())],
        seed_invariant: Some(Expr::and(vec![
            Expr::ule(x.clone(), y.clone()),
            Expr::ule(y.clone(), Expr::int(2)),
        ])),
        ..Ic3Options::default()
    };
    let report = prove_safety_ic3_with(&ts, &bad, &options).unwrap();
    println!("seeded xy: {}", report.summary());
    assert!(report.proven(), "{}", report.summary());
    assert!(
        report
            .seed_notes
            .iter()
            .any(|n| n.contains("seed invariant discharged")),
        "{:?}",
        report.seed_notes
    );

    // A seed that does not discharge refuses by name --
    // seed material is never assumed.
    let options = Ic3Options {
        seed_invariant: Some(Expr::ule(x.clone(), Expr::int(1))),
        ..Ic3Options::default()
    };
    let err = prove_safety_ic3_with(&ts, &bad, &options).unwrap_err();
    assert!(err.contains("seed invariant does not discharge"), "{err}");
    let options = Ic3Options {
        seed_clauses: vec![Expr::ule(y.clone(), Expr::int(1))],
        ..Ic3Options::default()
    };
    let err = prove_safety_ic3_with(&ts, &bad, &options).unwrap_err();
    assert!(err.contains("seed clause[0] does not discharge"), "{err}");

    // Auto-invariant: discharged one is used; a false
    // one is rejected with a note and the search still
    // proves without assuming it.
    let mut ts_auto = phase_counter_ts(false);
    ts_auto.auto_invariant = Some(Expr::or(vec![
        Expr::bool_var("phase"),
        Expr::ule(Expr::int_var("count"), Expr::int(1)),
    ]));
    let report = prove_safety_ic3(&ts_auto, &bad_count()).unwrap();
    println!("auto seed: {}", report.summary());
    assert!(report.proven(), "{}", report.summary());
    assert!(
        report
            .seed_notes
            .iter()
            .any(|n| n.contains("auto-invariant discharged")),
        "{:?}",
        report.seed_notes
    );

    let mut ts_false_auto = phase_counter_ts(false);
    ts_false_auto.auto_invariant = Some(Expr::ule(Expr::int_var("count"), Expr::int(0)));
    let report = prove_safety_ic3(&ts_false_auto, &bad_count()).unwrap();
    println!("false auto seed: {}", report.summary());
    assert!(report.proven(), "{}", report.summary());
    assert!(
        report
            .seed_notes
            .iter()
            .any(|n| n.contains("auto-invariant did not discharge")),
        "{:?}",
        report.seed_notes
    );
}

#[test]
fn ic3_caps_refusals_and_single_engine() {
    if !solver_gate("ic3_caps_refusals_and_single_engine") {
        return;
    }
    let ts = phase_counter_ts(false);
    let bad = bad_count();

    // Frame cap: Unknown with the cap named, never a
    // proof.
    let options = Ic3Options {
        max_frames: 1,
        ..Ic3Options::default()
    };
    let report = prove_safety_ic3_with(&ts, &bad, &options).unwrap();
    println!("frame cap: {}", report.summary());
    assert!(!report.proven());
    match &report.verdict {
        Ic3Verdict::Unknown(why) => assert!(why.contains("frame cap"), "{why}"),
        other => panic!("expected cap Unknown, got {other:?}"),
    }

    // Query cap likewise.
    let options = Ic3Options {
        max_queries: 2,
        ..Ic3Options::default()
    };
    let report = prove_safety_ic3_with(&ts, &bad, &options).unwrap();
    println!("query cap: {}", report.summary());
    assert!(!report.proven());
    match &report.verdict {
        Ic3Verdict::Unknown(why) => assert!(why.contains("cap"), "{why}"),
        other => panic!("expected cap Unknown, got {other:?}"),
    }

    // Input-dependent bad refuses by name.
    let err = prove_safety_ic3(&ts, &Expr::bool_var("en")).unwrap_err();
    assert!(err.contains("not boundary state"), "{err}");
    // Unknown state name refuses by name.
    let err = prove_safety_ic3(&ts, &Expr::bool_var("nope")).unwrap_err();
    assert!(err.contains("not boundary state"), "{err}");
    // Non-Bool bad refuses by name.
    let err = prove_safety_ic3(&ts, &Expr::int_var("count")).unwrap_err();
    assert!(err.contains("not Bool"), "{err}");

    // Explicit single-engine configuration proves and
    // is named as single in the summary -- never
    // mistaken for a pair verdict.
    let options = Ic3Options {
        solver: SolverConfig::single(EngineKind::Z3),
        ..Ic3Options::default()
    };
    let report = prove_safety_ic3_with(&ts, &bad, &options).unwrap();
    println!("single engine: {}", report.summary());
    assert!(report.proven(), "{}", report.summary());
    assert!(report.summary().contains("single"), "{}", report.summary());
}

#[test]
fn ic3_encoded_corpus_pipe_valid() {
    if !solver_gate("ic3_encoded_corpus_pipe_valid") {
        return;
    }
    // Real encoded design: PipeValidCL slot lifecycle.
    // Bad = consumed while invalid, over boundary
    // state. (Payload is retained while invalid, so
    // payload-while-invalid is reachable and not a
    // safety property -- checked by the first run of
    // this test, which returned that counterexample.)
    let entry = STDLIB_CORPUS
        .iter()
        .find(|e| e.name == "PipeValidCL")
        .expect("PipeValidCL in corpus");
    let enc = encode_corpus_entry(entry).expect("encode PipeValidCL");
    let ts = &enc.ts;
    println!(
        "PipeValidCL state: {:?}",
        ts.state
            .iter()
            .map(|v| (v.name.as_str(), v.sort))
            .collect::<Vec<_>>()
    );
    assert_eq!(ts.state_sort("out.valid"), Some(Sort::Bool));
    assert_eq!(ts.state_sort("out.consumed"), Some(Sort::Bool));
    let bad = Expr::and(vec![
        Expr::bool_var("out.consumed"),
        Expr::bool_var("out.valid").not(),
    ]);
    // Auto-invariant seed disabled: IC3 must discover
    // the lifecycle clause on the encoded transition
    // itself, not inherit it from the encoder.
    let options = Ic3Options {
        use_auto_invariant: false,
        ..Ic3Options::default()
    };
    let report = prove_safety_ic3_with(ts, &bad, &options).unwrap();
    println!("PipeValidCL IC3: {}", report.summary());
    assert!(report.learned_clauses >= 1, "{}", report.summary());
    for note in &report.seed_notes {
        println!("  seed: {note}");
    }
    assert!(report.proven(), "{}", report.summary());
    assert!(
        report
            .final_obligations
            .iter()
            .all(|o| o.results.iter().all(|r| r.is_unsat())),
        "final obligations must be pair-UNSAT"
    );
}
