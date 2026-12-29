//! CEGAR slicing automation (2026-12-28): spurious
//! abstract counterexample refinement, legality-
//! constraint refinement, real counterexample replay,
//! cone/slice differential against concrete
//! projection, encoded corpus design, caps and named
//! refusals as mutation controls. Tool/solver absence
//! is skip-with-lines (failure under REQUIRE gates).

use ratchet_formal::cegar::{
    cone_of_influence, prove_safety_cegar, prove_safety_cegar_with, slice_transition_system,
    CegarOptions, CegarVerdict,
};
use ratchet_formal::corpus::{encode_corpus_entry, STDLIB_CORPUS};
use ratchet_formal::ic3::Ic3Options;
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::solver_gate;
use ratchet_formal::ts::{Assign, TransitionSystem, Var};
use std::collections::BTreeMap;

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

/// Phase/count machine plus junk state outside the
/// cone: a noise counter and a payload that evolve
/// independently. Safe form cycles count 0,1,1,2,0
/// on `en` ticks; `count <= 2` needs `phase`.
/// Unsafe form increments every `en` tick.
fn phase_counter_junk_ts(unsafe_form: bool) -> TransitionSystem {
    let phase = Expr::bool_var("phase");
    let count = Expr::int_var("count");
    let en = Expr::bool_var("en");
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
    ts_shell(
        if unsafe_form {
            "phase-counter-junk-unsafe"
        } else {
            "phase-counter-junk"
        },
        vec![
            var("phase", Sort::Bool),
            var("count", Sort::Int),
            var("noise", Sort::Int),
            var("payload", Sort::Bv(8)),
        ],
        vec![var("en", Sort::Bool)],
        vec![
            ("phase".into(), Expr::Bool(false)),
            ("count".into(), Expr::int(0)),
            ("noise".into(), Expr::int(7)),
            ("payload".into(), Expr::bv(0x5a, 8)),
        ],
        vec![
            (
                "phase".into(),
                Expr::ite(en.clone(), phase.clone().not(), phase),
            ),
            ("count".into(), Expr::ite(en, stepped, count)),
            (
                "noise".into(),
                Expr::add(Expr::int_var("noise"), Expr::int(3)),
            ),
            (
                "payload".into(),
                Expr::add(Expr::bv_var("payload", 8), Expr::bv(1, 8)),
            ),
        ],
    )
}

fn bad_count() -> Expr {
    Expr::ugt(Expr::int_var("count"), Expr::int(2))
}

#[test]
fn cegar_refines_spurious_and_excludes_junk() {
    if !solver_gate("cegar_refines_spurious_and_excludes_junk") {
        return;
    }
    let ts = phase_counter_junk_ts(false);
    let bad = bad_count();

    // Cone: phase+count only; junk cannot influence.
    let cone = cone_of_influence(&ts, &bad).unwrap();
    assert_eq!(cone, vec!["phase".to_string(), "count".to_string()]);

    let report = prove_safety_cegar(&ts, &bad).unwrap();
    println!("{}", report.summary());
    for it in &report.iterations {
        println!(
            "  tracked={:?} constraints={:?} outcome={} added={:?}/{:?} note={}",
            it.tracked,
            it.included_constraints,
            it.outcome,
            it.added_tracked,
            it.added_constraints,
            it.note
        );
    }
    assert!(report.proven(), "{}", report.summary());
    // First abstraction tracks only count; phase is
    // havoc, the abstract counterexample is spurious,
    // refinement must add exactly phase.
    assert_eq!(report.iterations[0].tracked, vec!["count".to_string()]);
    assert_eq!(report.iterations[0].outcome, "counterexample");
    assert_eq!(
        report.iterations[0].added_tracked,
        vec!["phase".to_string()]
    );
    assert!(report.refinements >= 1);
    assert_eq!(
        report.tracked,
        vec!["phase".to_string(), "count".to_string()]
    );
    assert!(
        !report
            .tracked
            .iter()
            .any(|n| n == "noise" || n == "payload"),
        "junk state must never be tracked: {:?}",
        report.tracked
    );
    // Concrete final verification pair-UNSAT.
    assert_eq!(report.final_obligations.len(), 3);
    for obligation in &report.final_obligations {
        assert!(
            obligation.results.iter().all(|r| r.is_unsat()),
            "{} not pair-UNSAT: {:?}",
            obligation.name,
            obligation.results
        );
    }
    // Invariant excludes the non-inductive (F,2).
    let invariant = report.invariant.expect("invariant");
    let excluded: BTreeMap<String, u128> = BTreeMap::from([
        ("phase".into(), 0),
        ("count".into(), 2),
        ("noise".into(), 0),
        ("payload".into(), 0),
    ]);
    assert_eq!(invariant.eval(&excluded), 0);
}

#[test]
fn cegar_constraint_refinement() {
    if !solver_gate("cegar_constraint_refinement") {
        return;
    }
    // count increments on en, but en is legal only
    // while armed, and armed is never true after
    // init. Without the constraint the abstraction
    // reaches bad in one tick; refinement must
    // include the constraint and track armed.
    let en = Expr::bool_var("en");
    let mut ts = ts_shell(
        "armed-counter",
        vec![var("count", Sort::Int), var("armed", Sort::Bool)],
        vec![var("en", Sort::Bool)],
        vec![
            ("count".into(), Expr::int(0)),
            ("armed".into(), Expr::Bool(false)),
        ],
        vec![
            (
                "count".into(),
                Expr::ite(
                    en.clone(),
                    Expr::add(Expr::int_var("count"), Expr::int(1)),
                    Expr::int_var("count"),
                ),
            ),
            ("armed".into(), Expr::Bool(false)),
        ],
    );
    ts.constraints = vec![Expr::or(vec![en.not(), Expr::bool_var("armed")])];
    let bad = Expr::ugt(Expr::int_var("count"), Expr::int(0));
    // Constraint guards a cone input, so armed is in
    // the cone even though count's next expression
    // never reads it.
    assert_eq!(
        cone_of_influence(&ts, &bad).unwrap(),
        vec!["count".to_string(), "armed".to_string()]
    );
    let report = prove_safety_cegar(&ts, &bad).unwrap();
    println!("{}", report.summary());
    assert!(report.proven(), "{}", report.summary());
    assert_eq!(report.iterations[0].outcome, "counterexample");
    assert_eq!(report.iterations[0].added_constraints, vec![0]);
    assert_eq!(
        report.iterations[0].added_tracked,
        vec!["armed".to_string()]
    );
    assert!(
        report.iterations[0].note.contains("legality constraint"),
        "{}",
        report.iterations[0].note
    );
}

#[test]
fn cegar_real_counterexample_replays() {
    if !solver_gate("cegar_real_counterexample_replays") {
        return;
    }
    // Mutation control: unsafe form reaches count 3.
    // The first abstract counterexample may be
    // spurious in shape, but the loop must end in a
    // concretely replayed real counterexample.
    let ts = phase_counter_junk_ts(true);
    let bad = bad_count();
    let report = prove_safety_cegar(&ts, &bad).unwrap();
    println!("{}", report.summary());
    let cex = match &report.verdict {
        CegarVerdict::Counterexample(cex) => cex,
        other => panic!(
            "expected counterexample, got {other:?}: {}",
            report.summary()
        ),
    };
    assert_eq!(cex.states.last().unwrap()["count"], 3);
    // Independent replay in the test.
    let mut state = ts.initial_state();
    assert_eq!(state, cex.states[0]);
    for (i, inputs) in cex.inputs.iter().enumerate() {
        let (_env, next, _out, legal, _violated) = ts.eval_tick(&state, inputs);
        assert!(legal, "tick {i} illegal");
        assert_eq!(next, cex.states[i + 1], "tick {i} next state");
        state = next;
    }
    assert_ne!(bad.eval(&state), 0, "last state must be bad");
}

#[test]
fn cegar_slice_differential_projection() {
    // No solver needed: exhaustive concrete ticks vs
    // sliced abstraction with havoc inputs set to the
    // concrete untracked values must agree on the
    // tracked projection, and the slice must drop
    // out-of-cone step assignments.
    let mut ts = phase_counter_junk_ts(false);
    // Route count through a step internal, and add
    // a junk internal only noise reads.
    ts.step = vec![
        Assign {
            target: "stepped#1".into(),
            sort: Sort::Int,
            expr: Expr::ite(
                Expr::bool_var("phase").not(),
                Expr::add(Expr::int_var("count"), Expr::int(1)),
                Expr::ite(
                    Expr::uge(Expr::int_var("count"), Expr::int(2)),
                    Expr::int(0),
                    Expr::int_var("count"),
                ),
            ),
        },
        Assign {
            target: "junk#1".into(),
            sort: Sort::Int,
            expr: Expr::add(Expr::int_var("noise"), Expr::int(100)),
        },
    ];
    ts.next_state[1].1 = Expr::ite(
        Expr::bool_var("en"),
        Expr::int_var("stepped#1"),
        Expr::int_var("count"),
    );
    ts.next_state[2].1 = Expr::int_var("junk#1");

    let slice = slice_transition_system(&ts, &["count".into()], &[]).unwrap();
    assert_eq!(slice.state.len(), 1);
    assert_eq!(slice.step.len(), 1, "junk internal must be sliced out");
    assert_eq!(slice.step[0].target, "stepped#1");
    // Havoc inputs: en (original) + phase (untracked
    // state the slice reads); noise/payload absent.
    let input_names: Vec<&str> = slice.inputs.iter().map(|v| v.name.as_str()).collect();
    assert_eq!(input_names, vec!["en", "phase"]);

    for phase in [0u128, 1] {
        for count in 0..=3u128 {
            for en in [0u128, 1] {
                let concrete_state: BTreeMap<String, u128> = BTreeMap::from([
                    ("phase".into(), phase),
                    ("count".into(), count),
                    ("noise".into(), 41),
                    ("payload".into(), 9),
                ]);
                let concrete_inputs: BTreeMap<String, u128> = BTreeMap::from([("en".into(), en)]);
                let (_e, concrete_next, _o, legal, _v) =
                    ts.eval_tick(&concrete_state, &concrete_inputs);
                assert!(legal);
                let abstract_state: BTreeMap<String, u128> =
                    BTreeMap::from([("count".into(), count)]);
                let abstract_inputs: BTreeMap<String, u128> =
                    BTreeMap::from([("en".into(), en), ("phase".into(), phase)]);
                let (_e, abstract_next, _o, legal, _v) =
                    slice.eval_tick(&abstract_state, &abstract_inputs);
                assert!(legal);
                assert_eq!(
                    abstract_next["count"], concrete_next["count"],
                    "projection mismatch phase={phase} count={count} en={en}"
                );
            }
        }
    }
}

#[test]
fn cegar_caps_refusals_and_seed_tracking() {
    if !solver_gate("cegar_caps_refusals_and_seed_tracking") {
        return;
    }
    let ts = phase_counter_junk_ts(false);
    let bad = bad_count();

    // Refinement cap 0: spurious counterexample is
    // Unknown with the cap named, never a verdict.
    let options = CegarOptions {
        max_refinements: 0,
        ..CegarOptions::default()
    };
    let report = prove_safety_cegar_with(&ts, &bad, &options).unwrap();
    assert!(!report.proven());
    match &report.verdict {
        CegarVerdict::Unknown(why) => {
            assert!(why.contains("refinement cap 0"), "{why}")
        }
        other => panic!("expected cap Unknown, got {other:?}"),
    }

    // Named refusals.
    let err = prove_safety_cegar(&ts, &Expr::bool_var("en")).unwrap_err();
    assert!(err.contains("not boundary state"), "{err}");
    let err = prove_safety_cegar(&ts, &Expr::int_var("count")).unwrap_err();
    assert!(err.contains("not Bool"), "{err}");
    let options = CegarOptions {
        initial_tracked: vec!["nope".into()],
        ..CegarOptions::default()
    };
    let err = prove_safety_cegar_with(&ts, &bad, &options).unwrap_err();
    assert!(err.contains("initial tracked variable `nope`"), "{err}");
    let err = slice_transition_system(&ts, &["count".into()], &[9]).unwrap_err();
    assert!(err.contains("out of range"), "{err}");

    // Seed material force-tracks its variables: a
    // relational predicate over phase+count tracks
    // phase from the start, noted in the report.
    let options = CegarOptions {
        ic3: Ic3Options {
            predicates: vec![Expr::or(vec![
                Expr::bool_var("phase"),
                Expr::ule(Expr::int_var("count"), Expr::int(1)),
            ])],
            ..Ic3Options::default()
        },
        ..CegarOptions::default()
    };
    let report = prove_safety_cegar_with(&ts, &bad, &options).unwrap();
    println!("seed-tracked: {}", report.summary());
    assert!(report.proven(), "{}", report.summary());
    assert_eq!(
        report.iterations[0].tracked,
        vec!["phase".to_string(), "count".to_string()]
    );
    assert!(
        report.notes.iter().any(|n| n.contains("force-tracked")),
        "{:?}",
        report.notes
    );
}

#[test]
fn cegar_encoded_corpus_pipe_valid() {
    if !solver_gate("cegar_encoded_corpus_pipe_valid") {
        return;
    }
    // Real encoded design, same property as the IC3
    // corpus gate: consumed while invalid. CEGAR
    // starts from the two bad variables and must
    // not need the whole encoded state.
    let entry = STDLIB_CORPUS
        .iter()
        .find(|e| e.name == "PipeValidCL")
        .expect("PipeValidCL in corpus");
    let enc = encode_corpus_entry(entry).expect("encode PipeValidCL");
    let ts = &enc.ts;
    let bad = Expr::and(vec![
        Expr::bool_var("out.consumed"),
        Expr::bool_var("out.valid").not(),
    ]);
    let cone = cone_of_influence(ts, &bad).unwrap();
    println!("PipeValidCL state {} cone {:?}", ts.state.len(), cone);
    let options = CegarOptions {
        ic3: Ic3Options {
            use_auto_invariant: false,
            ..Ic3Options::default()
        },
        ..CegarOptions::default()
    };
    let report = prove_safety_cegar_with(ts, &bad, &options).unwrap();
    println!("PipeValidCL CEGAR: {}", report.summary());
    for it in &report.iterations {
        println!(
            "  tracked={:?} assignments={} outcome={} added={:?}/{:?}",
            it.tracked, it.sliced_assignments, it.outcome, it.added_tracked, it.added_constraints
        );
    }
    assert!(report.proven(), "{}", report.summary());
    assert!(
        report.tracked.len() <= cone.len(),
        "tracked {:?} exceeds cone {cone:?}",
        report.tracked
    );
    assert!(
        report
            .final_obligations
            .iter()
            .all(|o| o.results.iter().all(|r| r.is_unsat())),
        "final obligations must be pair-UNSAT"
    );
}
