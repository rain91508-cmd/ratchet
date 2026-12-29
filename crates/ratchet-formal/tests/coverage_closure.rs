//! Coverage closure proof (2026-12-28): hit / reachable
//! (replay-verified witness) / proven-unreachable
//! classification of bins, crosses, and illegal targets,
//! checked against a concrete reachable-state oracle and
//! an unsafe mutant; exact sampling-precedence target
//! expressions checked exhaustively against `sample`;
//! vacuous assumptions and malformed targets refuse by
//! name. Tool/solver absence is skip-with-lines (failure
//! under the REQUIRE gates).

use ratchet_formal::closure::{
    check_coverage_closure_with, ClosureKind, ClosureOptions, ClosureStatus,
};
use ratchet_formal::coverage::{Bin, Covergroup, Coverpoint, Cross};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::solver_gate;
use ratchet_formal::ts::{TransitionSystem, Var};
use std::collections::{BTreeMap, BTreeSet};

fn var(name: &str, sort: Sort) -> Var {
    Var {
        name: name.into(),
        sort,
    }
}

/// Phase/count machine (the IC3 fixture): safe form
/// cycles (F,0)->(T,1)->(F,1)->(T,2)->(F,0) on `en`
/// ticks, so count 3 is unreachable but `count <= 2` is
/// not inductive. Unsafe form increments on every `en`
/// tick and reaches 3, 4, ... .
fn phase_counter_ts(unsafe_form: bool) -> TransitionSystem {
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
    let mut leaves = BTreeMap::new();
    leaves.insert("count".to_string(), Expr::int_var("count"));
    leaves.insert("phase".to_string(), Expr::bool_var("phase"));
    leaves.insert("en".to_string(), Expr::bool_var("en"));
    TransitionSystem {
        name: if unsafe_form {
            "phase-counter-unsafe".into()
        } else {
            "phase-counter".into()
        },
        state: vec![var("phase", Sort::Bool), var("count", Sort::Int)],
        inputs: vec![var("en", Sort::Bool)],
        init: vec![
            ("phase".into(), Expr::Bool(false)),
            ("count".into(), Expr::int(0)),
        ],
        step: Vec::new(),
        constraints: Vec::new(),
        next_state: vec![
            (
                "phase".into(),
                Expr::ite(en.clone(), phase.clone().not(), phase),
            ),
            ("count".into(), Expr::ite(en, stepped, count)),
        ],
        post_commit: Vec::new(),
        outputs: Vec::new(),
        leaves,
        obligations: Vec::new(),
        auto_invariant: None,
        schedule: Vec::new(),
        assumptions: Vec::new(),
        shapes: Vec::new(),
    }
}

fn count_group() -> Covergroup {
    let mut g = Covergroup::new("cg");
    g.add_point(
        Coverpoint::new("count_cp", "count")
            .bin(Bin::value("zero", 0))
            .bin(Bin::value("one", 1))
            .bin(Bin::value("two", 2))
            .bin(Bin::value("three", 3))
            .illegal_bin(Bin::range("overflow", 4, 9)),
    )
    .unwrap();
    g.add_point(
        Coverpoint::new("en_cp", "en")
            .bin(Bin::value("idle", 0))
            .bin(Bin::value("active", 1)),
    )
    .unwrap();
    g
}

fn leg<'a>(
    report: &'a ratchet_formal::closure::ClosureReport,
    label: &str,
) -> &'a ratchet_formal::closure::ClosureLeg {
    report
        .legs
        .iter()
        .find(|l| l.label == label)
        .unwrap_or_else(|| panic!("no leg {label}: {}", report.summary()))
}

/// Concrete oracle: count values sampled over every `en`
/// sequence of `depth` ticks.
fn sampled_counts(ts: &TransitionSystem, depth: usize) -> BTreeSet<u128> {
    let mut seen = BTreeSet::new();
    for bits in 0..(1usize << depth) {
        let mut state = ts.initial_state();
        for t in 0..depth {
            let inputs = BTreeMap::from([("en".to_string(), ((bits >> t) & 1) as u128)]);
            let (env, next, _out, legal, _violated) = ts.eval_tick(&state, &inputs);
            assert!(legal);
            seen.insert(env["count"]);
            state = next;
        }
    }
    seen
}

#[test]
fn closure_classifies_hit_reachable_proven() {
    if !solver_gate("closure_classifies_hit_reachable_proven") {
        return;
    }
    let ts = phase_counter_ts(false);
    // Oracle: exactly counts 0,1,2 are ever sampled.
    assert_eq!(sampled_counts(&ts, 8), BTreeSet::from([0, 1, 2]));

    let mut g = count_group();
    g.sample(&BTreeMap::from([
        ("count".to_string(), 0u128),
        ("en".to_string(), 0u128),
    ]))
    .unwrap();
    let report = check_coverage_closure_with(
        &ts,
        &g,
        &ClosureOptions {
            depth: 6,
            ..ClosureOptions::default()
        },
    )
    .unwrap();
    println!("{}", report.summary());
    assert_eq!(leg(&report, "count_cp.zero").status, ClosureStatus::Hit);
    assert_eq!(leg(&report, "en_cp.idle").status, ClosureStatus::Hit);
    for label in ["count_cp.one", "count_cp.two", "en_cp.active"] {
        let l = leg(&report, label);
        assert_eq!(l.status, ClosureStatus::Reachable, "{}", report.summary());
        let witness = l.witness.as_ref().expect("replay-verified witness");
        // The witness rows actually close the bin when
        // sampled into a fresh group.
        let mut fresh = count_group();
        fresh.sample_trace(&witness.rows).unwrap();
        let detail = &fresh.report().point_details;
        let (point, bin) = label.split_once('.').unwrap();
        let count = detail
            .iter()
            .find(|d| d.name == point)
            .unwrap()
            .bins
            .iter()
            .find(|b| b.name == bin)
            .unwrap()
            .count;
        assert!(count > 0, "witness for {label} did not close it");
    }
    // count 3 needs the IC3 strengthening (count <= 2 is
    // not inductive); overflow likewise.
    for label in ["count_cp.three", "count_cp.overflow"] {
        let l = leg(&report, label);
        assert_eq!(
            l.status,
            ClosureStatus::ProvenUnreachable,
            "{}",
            report.summary()
        );
        let proof = l.proof.as_ref().expect("proof");
        assert!(
            proof
                .obligations
                .iter()
                .all(|o| o.results.iter().all(|r| r.is_unsat())),
            "{label} proof obligations not pair-UNSAT: {proof:?}"
        );
    }
    assert_eq!(
        leg(&report, "count_cp.overflow").kind,
        ClosureKind::IllegalBin
    );
    assert!(report.closable(), "{}", report.summary());
    assert!(!report.closed(), "reachable legs are not closed yet");

    // Mutation control: the unsafe form reaches three
    // and the illegal overflow; neither may be proven
    // unreachable, and a reachable illegal leg is never
    // closable.
    let ts = phase_counter_ts(true);
    assert!(sampled_counts(&ts, 8).contains(&4));
    let report = check_coverage_closure_with(
        &ts,
        &count_group(),
        &ClosureOptions {
            depth: 6,
            ..ClosureOptions::default()
        },
    )
    .unwrap();
    println!("{}", report.summary());
    assert_eq!(
        leg(&report, "count_cp.three").status,
        ClosureStatus::Reachable
    );
    assert_eq!(
        leg(&report, "count_cp.overflow").status,
        ClosureStatus::Reachable
    );
    assert!(!report.closable());
    assert!(!report.closed());
}

#[test]
fn closure_cross_and_precedence() {
    if !solver_gate("closure_cross_and_precedence") {
        return;
    }
    // low = 0..=1 but 1 is ignored (ignore precedence);
    // 3 is illegal (illegal precedence); cross ignores
    // on+low and makes off+high illegal.
    let build = || {
        let mut g = Covergroup::new("xcg");
        g.add_point(
            Coverpoint::new("phase_cp", "phase")
                .bin(Bin::value("off", 0))
                .bin(Bin::value("on", 1)),
        )
        .unwrap();
        g.add_point(
            Coverpoint::new("count_cp", "count")
                .bin(Bin::range("low", 0, 1))
                .bin(Bin::value("high", 2))
                .ignore_bin(Bin::value("one", 1))
                .illegal_bin(Bin::value("three", 3)),
        )
        .unwrap();
        g.add_cross(
            Cross::new("phase_x_count", &["phase_cp", "count_cp"])
                .ignore_combo(&["on", "low"])
                .illegal_combo(&["off", "high"]),
        )
        .unwrap();
        g
    };
    let ts = phase_counter_ts(false);
    let report = check_coverage_closure_with(
        &ts,
        &build(),
        &ClosureOptions {
            depth: 6,
            ..ClosureOptions::default()
        },
    )
    .unwrap();
    println!("{}", report.summary());
    assert_eq!(report.excluded_ignore, 2, "ignore bin + ignore combo");
    assert_eq!(
        leg(&report, "count_cp.low").status,
        ClosureStatus::Reachable
    );
    assert_eq!(
        leg(&report, "count_cp.high").status,
        ClosureStatus::Reachable
    );
    assert_eq!(
        leg(&report, "count_cp.three").status,
        ClosureStatus::ProvenUnreachable
    );
    assert_eq!(
        leg(&report, "phase_x_count[off,low]").status,
        ClosureStatus::Reachable
    );
    // on+high is sampled at (T,2); off+high is the
    // non-inductive (F,2) state: illegal and proven
    // unreachable.
    assert_eq!(
        leg(&report, "phase_x_count[on,high]").status,
        ClosureStatus::Reachable
    );
    let illegal_cross = leg(&report, "phase_x_count[off,high]");
    assert_eq!(illegal_cross.kind, ClosureKind::IllegalCross);
    assert_eq!(illegal_cross.status, ClosureStatus::ProvenUnreachable);
    assert!(report.closable(), "{}", report.summary());

    // Differential: target expressions spell sampling
    // classification exactly, over every row.
    for phase in 0..=1u128 {
        for count in 0..=4u128 {
            for en in 0..=1u128 {
                let row = BTreeMap::from([
                    ("phase".to_string(), phase),
                    ("count".to_string(), count),
                    ("en".to_string(), en),
                ]);
                let env = row.clone();
                let mut fresh = build();
                let sampled = fresh.sample(&row);
                let detail = fresh.report();
                for l in &report.legs {
                    let expr_true = l.expr.as_ref().unwrap().eval(&env) != 0;
                    let sampled_hit = match l.kind {
                        ClosureKind::Bin => {
                            let (point, bin) = l.label.split_once('.').unwrap();
                            detail
                                .point_details
                                .iter()
                                .find(|d| d.name == point)
                                .unwrap()
                                .bins
                                .iter()
                                .find(|b| b.name == bin)
                                .unwrap()
                                .count
                                > 0
                        }
                        ClosureKind::Cross => detail
                            .cross_details
                            .iter()
                            .flat_map(|d| d.combos.iter())
                            .any(|c| {
                                c.count > 0
                                    && l.label == format!("phase_x_count[{}]", c.bins.join(","))
                            }),
                        ClosureKind::IllegalBin | ClosureKind::IllegalCross => {
                            sampled.is_err() && expr_true
                        }
                        ClosureKind::TemporalBin
                        | ClosureKind::IllegalTemporalBin
                        | ClosureKind::TemporalCross
                        | ClosureKind::IllegalTemporalCross => {
                            unreachable!("no temporal legs in this fixture")
                        }
                    };
                    if l.kind.is_illegal() {
                        // An illegal leg fires exactly when
                        // sampling errors on that leg; a
                        // point illegal preempts the cross.
                        if expr_true {
                            assert!(
                                sampled.is_err(),
                                "{} expr true but sample ok at {row:?}",
                                l.label
                            );
                        }
                    } else {
                        assert_eq!(
                            expr_true, sampled_hit,
                            "{} classification mismatch at {row:?}",
                            l.label
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn closure_invariant_routes_and_bounded_only() {
    if !solver_gate("closure_invariant_routes_and_bounded_only") {
        return;
    }
    let ts = phase_counter_ts(false);
    // User invariant count <= 2 /\ (phase || count <= 1)
    // closes three without IC3.
    let inv = Expr::and(vec![
        Expr::ule(Expr::int_var("count"), Expr::int(2)),
        Expr::or(vec![
            Expr::bool_var("phase"),
            Expr::ule(Expr::int_var("count"), Expr::int(1)),
        ]),
    ]);
    let report = check_coverage_closure_with(
        &ts,
        &count_group(),
        &ClosureOptions {
            depth: 4,
            invariant: Some(inv.clone()),
            use_ic3: false,
            ..ClosureOptions::default()
        },
    )
    .unwrap();
    let three = leg(&report, "count_cp.three");
    assert_eq!(three.status, ClosureStatus::ProvenUnreachable);
    assert_eq!(three.proof.as_ref().unwrap().route, "invariant");

    // Auto-invariant route, same strengthening carried
    // by the transition system.
    let mut ts_auto = phase_counter_ts(false);
    ts_auto.auto_invariant = Some(inv);
    let report = check_coverage_closure_with(
        &ts_auto,
        &count_group(),
        &ClosureOptions {
            depth: 4,
            use_ic3: false,
            ..ClosureOptions::default()
        },
    )
    .unwrap();
    let three = leg(&report, "count_cp.three");
    assert_eq!(three.status, ClosureStatus::ProvenUnreachable);
    assert_eq!(three.proof.as_ref().unwrap().route, "auto-invariant");

    // No invariant, no IC3: bounded absence only, never
    // closure.
    let report = check_coverage_closure_with(
        &ts,
        &count_group(),
        &ClosureOptions {
            depth: 4,
            use_ic3: false,
            ..ClosureOptions::default()
        },
    )
    .unwrap();
    assert_eq!(
        leg(&report, "count_cp.three").status,
        ClosureStatus::UnreachableWithinBound
    );
    assert!(!report.closable());
}

#[test]
fn closure_assumptions_and_refusals() {
    if !solver_gate("closure_assumptions_and_refusals") {
        return;
    }
    let ts = phase_counter_ts(false);
    // Modulo !en, active is one-tick unreachable and the
    // group closes once idle is sampled.
    let mut g = Covergroup::new("en_cg");
    g.add_point(
        Coverpoint::new("en_cp", "en")
            .bin(Bin::value("idle", 0))
            .bin(Bin::value("active", 1)),
    )
    .unwrap();
    g.sample(&BTreeMap::from([("en".to_string(), 0u128)]))
        .unwrap();
    let report = check_coverage_closure_with(
        &ts,
        &g,
        &ClosureOptions {
            depth: 4,
            assumptions: vec![Expr::bool_var("en").not()],
            ..ClosureOptions::default()
        },
    )
    .unwrap();
    println!("{}", report.summary());
    assert_eq!(
        leg(&report, "en_cp.active").status,
        ClosureStatus::ProvenUnreachable
    );
    assert!(report.closed(), "{}", report.summary());
    assert!(report
        .assumptions
        .iter()
        .any(|a| a.contains("closure assumption[0]")));

    // Contradictory assumptions refuse by name instead
    // of vacuously closing everything.
    let err = check_coverage_closure_with(
        &ts,
        &g,
        &ClosureOptions {
            depth: 4,
            assumptions: vec![Expr::bool_var("en"), Expr::bool_var("en").not()],
            ..ClosureOptions::default()
        },
    )
    .unwrap_err();
    assert!(err.contains("vacuous"), "{err}");

    // Depth and shape refusals.
    let err = check_coverage_closure_with(
        &ts,
        &g,
        &ClosureOptions {
            depth: 0,
            ..ClosureOptions::default()
        },
    )
    .unwrap_err();
    assert!(err.contains("depth 0"), "{err}");
    let err = check_coverage_closure_with(
        &ts,
        &g,
        &ClosureOptions {
            depth: 4,
            invariant: Some(Expr::bool_var("en")),
            ..ClosureOptions::default()
        },
    )
    .unwrap_err();
    assert!(err.contains("invariant"), "{err}");

    // Duplicate bin name across categories and duplicate
    // cross name refuse by name.
    let mut dup = Covergroup::new("dup");
    dup.add_point(
        Coverpoint::new("count_cp", "count")
            .bin(Bin::value("a", 0))
            .ignore_bin(Bin::value("a", 1)),
    )
    .unwrap();
    let err = check_coverage_closure_with(&ts, &dup, &ClosureOptions::default()).unwrap_err();
    assert!(err.contains("more than once"), "{err}");

    // Out-of-domain / datatype bins refuse per leg, other
    // legs still classify.
    let mut ts2 = phase_counter_ts(false);
    ts2.leaves
        .insert("x".to_string(), Expr::var("x", Sort::Data("T")));
    ts2.leaves
        .insert("data".to_string(), Expr::bv_var("data", 8));
    let mut g2 = Covergroup::new("bad_bins");
    g2.add_point(Coverpoint::new("x_cp", "x").bin(Bin::value("zero", 0)))
        .unwrap();
    g2.add_point(Coverpoint::new("en_cp", "en").bin(Bin::value("bad", 2)))
        .unwrap();
    g2.add_point(Coverpoint::new("data_cp", "data").bin(Bin::value("big", 256)))
        .unwrap();
    let report = check_coverage_closure_with(&ts2, &g2, &ClosureOptions::default()).unwrap();
    for label in ["x_cp.zero", "en_cp.bad", "data_cp.big"] {
        match &leg(&report, label).status {
            ClosureStatus::Refused(e) => {
                assert!(e.contains("refused by name"), "{label}: {e}")
            }
            other => panic!("{label} expected refusal, got {other:?}"),
        }
    }
    assert!(!report.closable());
}
