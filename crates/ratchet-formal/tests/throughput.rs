//! Throughput bound proof (2026-12-30): at-least /
//! at-most event count in every demand-complete
//! window, unbounded (history monitor + IC3) and
//! bounded (BMC), plus the protocol-pack spelling.
//! Differential: concrete window predicate and pack
//! evaluator vs independent hand predicates over
//! exhaustive traces; BMC verdict vs exhaustive legal
//! trace enumeration. Mutation controls: grant period
//! stretched past the window (at-least fails, window
//! named), grant stuck on (at-most fails), demand
//! never completing a window (vacuous, never proven),
//! assumption dropped (bound fails). Named refusals
//! for trivial / over-cap / ill-sorted bounds.
//! Tool/solver absence is skip-with-lines (failure
//! under the REQUIRE gates).

use ratchet_formal::protocol::{throughput_at_least, throughput_at_most};
use ratchet_formal::signoff::{SignoffBundle, SignoffObligationStatus, SignoffStatus};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::solver_gate;
use ratchet_formal::throughput::*;
use ratchet_formal::ts::{TransitionSystem, Var};
use std::collections::BTreeMap;

fn var(name: &str, sort: Sort) -> Var {
    Var {
        name: name.into(),
        sort,
    }
}

fn shell(
    name: &str,
    state: Vec<Var>,
    inputs: Vec<Var>,
    init: Vec<(String, Expr)>,
    next_state: Vec<(String, Expr)>,
    leaves: BTreeMap<String, Expr>,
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
        leaves,
        obligations: Vec::new(),
        auto_invariant: None,
        schedule: Vec::new(),
        assumptions: Vec::new(),
        shapes: Vec::new(),
    }
}

/// Grant toggles every cycle (fires on odd cycles);
/// demand is the `pending` input. Every 2-cycle
/// window has exactly one grant, every 4-cycle window
/// exactly two.
fn alternating_ts() -> TransitionSystem {
    shell(
        "alternating-grant",
        vec![var("grant_q", Sort::Bool)],
        vec![var("pending", Sort::Bool)],
        vec![("grant_q".into(), Expr::Bool(false))],
        vec![("grant_q".into(), Expr::bool_var("grant_q").not())],
        BTreeMap::from([("grant".into(), Expr::bool_var("grant_q"))]),
    )
}

/// Mutation: grant period 4 (fires cycle 3, 7, ...).
/// At-least 1-in-3 under pending fails on window
/// 0..=2.
fn period4_ts() -> TransitionSystem {
    shell(
        "period4-grant",
        vec![var("phase", Sort::Bv(2))],
        vec![var("pending", Sort::Bool)],
        vec![("phase".into(), Expr::bv(0, 2))],
        vec![(
            "phase".into(),
            Expr::add(Expr::bv_var("phase", 2), Expr::bv(1, 2)),
        )],
        BTreeMap::from([(
            "grant".into(),
            Expr::eq(Expr::bv_var("phase", 2), Expr::bv(3, 2)),
        )]),
    )
}

/// Mutation: grant stuck on. At-most 1-in-2 fails on
/// window 0..=1.
fn stuck_ts() -> TransitionSystem {
    shell(
        "stuck-grant",
        vec![var("grant_q", Sort::Bool)],
        vec![var("pending", Sort::Bool)],
        vec![("grant_q".into(), Expr::Bool(true))],
        vec![("grant_q".into(), Expr::Bool(true))],
        BTreeMap::from([("grant".into(), Expr::bool_var("grant_q"))]),
    )
}

fn hand_violation(
    rows: &[BTreeMap<String, u128>],
    count: u32,
    window: u32,
    at_least: bool,
    demand: bool,
) -> Option<(usize, usize)> {
    let w = window as usize;
    if rows.len() < w {
        return None;
    }
    for start in 0..=rows.len() - w {
        if demand && !(start..start + w).all(|t| rows[t]["pending"] == 1) {
            continue;
        }
        let events = (start..start + w).filter(|&t| rows[t]["grant"] == 1).count();
        let bad = if at_least {
            (events as u32) < count
        } else {
            (events as u32) > count
        };
        if bad {
            return Some((start, events));
        }
    }
    None
}

#[test]
fn throughput_concrete_and_pack_exhaustive_differential() {
    // Concrete predicate vs hand predicate, every
    // 4-cycle grant/pending trace.
    let bounds = [
        (ThroughputBound::at_least("a", Expr::bool_var("grant"), Some(Expr::bool_var("pending")), 2, 3), true, true),
        (ThroughputBound::at_most("b", Expr::bool_var("grant"), Some(Expr::bool_var("pending")), 1, 3), false, true),
        (ThroughputBound::at_least("c", Expr::bool_var("grant"), None, 1, 2), true, false),
        (ThroughputBound::at_most("d", Expr::bool_var("grant"), None, 0, 2), false, false),
    ];
    for bits in 0..(1u32 << 8) {
        let rows: Vec<BTreeMap<String, u128>> = (0..4)
            .map(|t| {
                BTreeMap::from([
                    ("grant".into(), ((bits >> (t * 2)) & 1) as u128),
                    ("pending".into(), ((bits >> (t * 2 + 1)) & 1) as u128),
                ])
            })
            .collect();
        for (bound, at_least, demand) in &bounds {
            let got = bound
                .trace_violation(&rows)
                .map(|w| (w.start, w.count));
            let want = hand_violation(&rows, bound.count, bound.window, *at_least, *demand);
            assert_eq!(got, want, "{} trace {rows:?}", bound.name);
        }
    }

    // Protocol-pack spelling vs hand predicate at
    // every attempt with a full window in a 6-cycle
    // trace (goto bound = window cycles, demand at
    // every offset).
    // (pack, count, window, at_least, demand)
    let packs = [
        (throughput_at_least("tp", "grant", Some("pending"), 2, 4).unwrap(), 2, 4, true, true),
        (throughput_at_most("tp", "grant", Some("pending"), 1, 4).unwrap(), 1, 4, false, true),
        (throughput_at_least("tp", "grant", None, 1, 3).unwrap(), 1, 3, true, false),
        (throughput_at_most("tp", "grant", None, 2, 3).unwrap(), 2, 3, false, false),
    ];
    for bits in 0..(1u32 << 12) {
        let rows: Vec<BTreeMap<String, u128>> = (0..6)
            .map(|t| {
                BTreeMap::from([
                    ("grant".into(), ((bits >> (t * 2)) & 1) as u128),
                    ("pending".into(), ((bits >> (t * 2 + 1)) & 1) as u128),
                ])
            })
            .collect();
        for (pack, count, window, at_least, demand) in &packs {
            let w = *window as usize;
            for start in 0..=6 - w {
                let demand_complete =
                    !demand || (start..start + w).all(|t| rows[t]["pending"] == 1);
                let events = (start..start + w)
                    .filter(|&t| rows[t]["grant"] == 1)
                    .count() as u32;
                let want = !demand_complete
                    || if *at_least {
                        events >= *count
                    } else {
                        events <= *count
                    };
                assert_eq!(
                    pack.props[0].prop.eval(&rows, start),
                    Some(want),
                    "{} attempt {start} trace {rows:?}",
                    pack.props[0].name.as_deref().unwrap_or("?")
                );
            }
        }
    }
    println!("throughput: concrete + pack exhaustive differentials exact");
}

#[test]
fn throughput_unbounded_proven_and_mutations() {
    if !solver_gate("throughput_unbounded_proven_and_mutations") {
        return;
    }
    let ts = alternating_ts();
    for bound in [
        ThroughputBound::at_least_leaf(&ts, "svc", "grant", Some("pending"), 1, 2).unwrap(),
        ThroughputBound::at_most_leaf(&ts, "cap", "grant", Some("pending"), 1, 2).unwrap(),
    ] {
        let report = prove_throughput(&ts, &bound).unwrap();
        assert!(report.proven(), "{}", report.summary());
        assert_eq!(report.vacuous, Some(false), "{}", report.summary());
        assert!(
            report.notes.iter().any(|n| n.contains("non-vacuous")),
            "{:?}",
            report.notes
        );
    }

    // Window-4 rate (exactly 2 per 4) bounded-clean.
    for bound in [
        ThroughputBound::at_least_leaf(&ts, "svc4", "grant", Some("pending"), 2, 4).unwrap(),
        ThroughputBound::at_most_leaf(&ts, "cap4", "grant", None, 2, 4).unwrap(),
    ] {
        let report = check_throughput_bmc(&ts, &bound, 8).unwrap();
        assert!(
            matches!(report.verdict, ThroughputBmcVerdict::NoViolationWithinBound),
            "{}",
            report.summary()
        );
        assert_eq!(report.vacuous, Some(false));
    }

    // Mutation: period-4 grant breaks at-least 1-in-3;
    // the replayed window is named and concrete.
    let ts = period4_ts();
    let bound =
        ThroughputBound::at_least_leaf(&ts, "svc", "grant", Some("pending"), 1, 3).unwrap();
    let report = prove_throughput(&ts, &bound).unwrap();
    match &report.verdict {
        ThroughputVerdict::Counterexample(cex) => {
            assert_eq!(cex.window.start, 0);
            assert_eq!(cex.window.end, 2);
            assert_eq!(cex.window.count, 0);
            assert!(
                cex.inputs[cex.window.start..=cex.window.end]
                    .iter()
                    .all(|i| i["pending"] == 1),
                "demand held throughout the violating window"
            );
        }
        other => panic!("period4 mutation must counterexample, got {other:?}"),
    }

    // Mutation: stuck grant breaks at-most 1-in-2.
    let ts = stuck_ts();
    let bound = ThroughputBound::at_most_leaf(&ts, "cap", "grant", None, 1, 2).unwrap();
    let report = prove_throughput(&ts, &bound).unwrap();
    match &report.verdict {
        ThroughputVerdict::Counterexample(cex) => {
            assert_eq!((cex.window.start, cex.window.end, cex.window.count), (0, 1, 2));
        }
        other => panic!("stuck mutation must counterexample, got {other:?}"),
    }

    // Vacuity: demand never holds, so the at-least
    // proof certifies no service and must not report
    // Proven.
    let ts = alternating_ts();
    let bound = ThroughputBound::at_least(
        "svc",
        Expr::bool_var("grant_q"),
        Some(Expr::Bool(false)),
        1,
        2,
    );
    let report = prove_throughput(&ts, &bound).unwrap();
    assert!(
        matches!(report.verdict, ThroughputVerdict::Vacuous),
        "{}",
        report.summary()
    );
    assert_eq!(report.vacuous, Some(true));
    assert!(!report.proven());
    println!("throughput: unbounded proven + mutations + vacuity exact");
}

#[test]
fn throughput_bmc_exhaustive_and_assumptions() {
    if !solver_gate("throughput_bmc_exhaustive_and_assumptions") {
        return;
    }
    // Free grant/demand inputs: BMC verdict vs
    // exhaustive legal-trace enumeration at depth 4.
    let mut ts = shell(
        "free-grant",
        vec![var("tick_q", Sort::Bool)],
        vec![var("grant", Sort::Bool), var("pending", Sort::Bool)],
        vec![("tick_q".into(), Expr::Bool(false))],
        vec![("tick_q".into(), Expr::bool_var("tick_q").not())],
        BTreeMap::new(),
    );
    let bound = ThroughputBound::at_least(
        "svc",
        Expr::bool_var("grant"),
        Some(Expr::bool_var("pending")),
        2,
        3,
    );
    let exhaustive_violation = (0..(1u32 << 8)).any(|bits| {
        let rows: Vec<BTreeMap<String, u128>> = (0..4)
            .map(|t| {
                BTreeMap::from([
                    ("grant".into(), ((bits >> (t * 2)) & 1) as u128),
                    ("pending".into(), ((bits >> (t * 2 + 1)) & 1) as u128),
                ])
            })
            .collect();
        hand_violation(&rows, 2, 3, true, true).is_some()
    });
    assert!(exhaustive_violation);
    let report = check_throughput_bmc(&ts, &bound, 4).unwrap();
    match &report.verdict {
        ThroughputBmcVerdict::Counterexample(cex) => {
            assert!(cex.window.count < 2);
            assert_eq!(cex.window.end - cex.window.start, 2);
        }
        other => panic!("free grant must counterexample, got {other:?}"),
    }

    // Constrain grant == pending: every demand cycle
    // grants, so at-least 2-in-3 is bounded-clean and
    // non-vacuous; exhaustive enumeration agrees.
    ts.constraints = vec![Expr::eq(
        Expr::bool_var("grant"),
        Expr::bool_var("pending"),
    )];
    let report = check_throughput_bmc(&ts, &bound, 4).unwrap();
    assert!(
        matches!(report.verdict, ThroughputBmcVerdict::NoViolationWithinBound),
        "{}",
        report.summary()
    );
    assert_eq!(report.vacuous, Some(false));

    // Vacuous within bound: demand input constrained
    // low.
    ts.constraints = vec![Expr::bool_var("pending").not()];
    let report = check_throughput_bmc(&ts, &bound, 4).unwrap();
    assert!(
        matches!(report.verdict, ThroughputBmcVerdict::VacuousWithinBound),
        "{}",
        report.summary()
    );

    // Assumptions: pending implies grant (same cycle)
    // discharges at-least 1-in-1 unbounded and
    // bounded, named in the report; dropping the
    // assumption is the mutation that breaks it.
    let ts = shell(
        "assumed-grant",
        vec![var("tick_q", Sort::Bool)],
        vec![var("grant", Sort::Bool), var("pending", Sort::Bool)],
        vec![("tick_q".into(), Expr::Bool(false))],
        vec![("tick_q".into(), Expr::bool_var("tick_q").not())],
        BTreeMap::from([
            ("grant".into(), Expr::bool_var("grant")),
            ("pending".into(), Expr::bool_var("pending")),
        ]),
    );
    let bound = ThroughputBound::at_least(
        "svc",
        Expr::bool_var("grant"),
        Some(Expr::bool_var("pending")),
        1,
        1,
    );
    let props = ratchet::sva! {
        census(grant, pending);
        env: assume property (@(posedge clk) pending |-> grant);
        cov: cover property (@(posedge clk) grant);
    };
    let options = ThroughputOptions {
        assumptions: props,
        ..Default::default()
    };
    let report = prove_throughput_with(&ts, &bound, &options).unwrap();
    assert!(report.proven(), "{}", report.summary());
    assert_eq!(report.assumptions, vec!["env".to_string()]);
    assert_eq!(report.ignored_covers, vec!["cov".to_string()]);
    let report = check_throughput_bmc_with(&ts, &bound, 3, &options).unwrap();
    assert!(
        matches!(report.verdict, ThroughputBmcVerdict::NoViolationWithinBound),
        "{}",
        report.summary()
    );
    let report = prove_throughput(&ts, &bound).unwrap();
    assert!(
        matches!(report.verdict, ThroughputVerdict::Counterexample(_)),
        "dropping the assumption must break the bound: {}",
        report.summary()
    );

    // Signoff adapters: proven folds Proven, vacuous
    // folds Unknown (never Proven), bounded folds
    // Bounded.
    let ts = alternating_ts();
    let bound =
        ThroughputBound::at_least_leaf(&ts, "svc", "grant", Some("pending"), 1, 2).unwrap();
    let proven = prove_throughput(&ts, &bound).unwrap();
    let bounded = check_throughput_bmc(&ts, &bound, 4).unwrap();
    let vacuous_bound = ThroughputBound::at_least(
        "svc",
        Expr::bool_var("grant_q"),
        Some(Expr::Bool(false)),
        1,
        2,
    );
    let vacuous = prove_throughput(&ts, &vacuous_bound).unwrap();
    let mut bundle = SignoffBundle::new("throughput-signoff");
    bundle.add_throughput("svc", &proven);
    bundle.add_throughput_bmc("svc-bmc", &bounded);
    assert_eq!(bundle.obligations[0].status, SignoffObligationStatus::Proven);
    assert_eq!(bundle.obligations[1].status, SignoffObligationStatus::Bounded);
    assert_eq!(bundle.status(), SignoffStatus::Conditional);
    let mut bundle = SignoffBundle::new("throughput-vacuous");
    bundle.add_throughput("svc", &vacuous);
    assert_eq!(bundle.obligations[0].status, SignoffObligationStatus::Unknown);
    assert_eq!(bundle.status(), SignoffStatus::Blocked);
    println!("throughput: BMC exhaustive + assumptions + signoff exact");
}

#[test]
fn throughput_refusals_named() {
    let ts = alternating_ts();
    let cases: Vec<(ThroughputBound, &str)> = vec![
        (ThroughputBound::at_least("x", Expr::bool_var("grant_q"), None, 0, 4), "trivially true"),
        (ThroughputBound::at_least("x", Expr::bool_var("grant_q"), None, 5, 4), "exceeds window"),
        (ThroughputBound::at_most("x", Expr::bool_var("grant_q"), None, 4, 4), "trivially true"),
        (ThroughputBound::at_least("x", Expr::bool_var("grant_q"), None, 1, 0), "outside 1..=128"),
        (ThroughputBound::at_least("x", Expr::bool_var("grant_q"), None, 1, 129), "outside 1..=128"),
        (ThroughputBound::at_least(" ", Expr::bool_var("grant_q"), None, 1, 2), "name is empty"),
        (ThroughputBound::at_least("x", Expr::int(1), None, 1, 2), "not Bool-sorted"),
        (ThroughputBound::at_least("x", Expr::bool_var("nope"), None, 1, 2), "not state/input/step"),
        (
            ThroughputBound::at_least(
                "x",
                Expr::bool_var("grant_q"),
                Some(Expr::bool_var("grant_q").not()),
                1,
                2,
            ),
            // demand = !grant is legal shape; placeholder
            // replaced below.
            "legal",
        ),
    ];
    for (bound, want) in &cases[..cases.len() - 1] {
        let err = bound.validate(&ts).unwrap_err();
        assert!(err.contains(want), "{err} should contain {want}");
    }
    assert!(cases.last().unwrap().0.validate(&ts).is_ok());

    // Leaf resolution refusals: unknown, non-Bool
    // state, ambiguous leaf+output.
    assert!(throughput_leaf(&ts, "nope").unwrap_err().contains("not a leaf"));
    let ts2 = period4_ts();
    assert!(
        throughput_leaf(&ts2, "phase")
            .unwrap_err()
            .contains("not Bool-sorted")
    );
    let mut ts3 = alternating_ts();
    ts3.outputs = vec![("grant".into(), Expr::bool_var("grant_q"))];
    assert!(
        throughput_leaf(&ts3, "grant")
            .unwrap_err()
            .contains("ambiguous")
    );

    // Pack refusals mirror the bound refusals.
    assert!(throughput_at_least("tp", "grant", Some("pending"), 0, 4)
        .unwrap_err()
        .contains("trivially true"));
    assert!(throughput_at_most("tp", "grant", None, 4, 4)
        .unwrap_err()
        .contains("trivially true"));
    assert!(throughput_at_least("tp", "grant", Some("grant"), 1, 2)
        .unwrap_err()
        .contains("multiple roles"));
    assert!(throughput_at_least("", "grant", None, 1, 2)
        .unwrap_err()
        .contains("prefix is empty"));

    // BMC depth refusals + assert-as-assumption.
    if solver_gate("throughput_refusals_named") {
        let bound =
            ThroughputBound::at_least_leaf(&ts, "svc", "grant", Some("pending"), 1, 4).unwrap();
        assert!(check_throughput_bmc(&ts, &bound, 3)
            .unwrap_err()
            .contains("fits no whole"));
        assert!(check_throughput_bmc(&ts, &bound, 129)
            .unwrap_err()
            .contains("exceeds cap"));
        let props = ratchet::sva! {
            census(grant, pending);
            a: assert property (@(posedge clk) pending |-> grant);
        };
        let options = ThroughputOptions {
            assumptions: props,
            ..Default::default()
        };
        assert!(prove_throughput_with(&ts, &bound, &options)
            .unwrap_err()
            .contains("environment assumptions only"));
    }
    println!("throughput: refusals named");
}
