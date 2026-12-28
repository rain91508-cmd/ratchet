//! SVA vacuity / antecedent reachability (2026-12-28):
//! automatic antecedent/branch/abort obligation
//! extraction, contextual nested covers, bounded SMT
//! discharge pair-required with replay-verified
//! witnesses, trace vacuity, and named refusals.
//! Differential: exhaustive concrete input enumeration
//! vs SMT verdict on the small fixture; mutations:
//! antecedent tied off, inner antecedent reachable only
//! outside its outer context, disable held asserted,
//! contradictory assumptions.

use ratchet_formal::prop::{ClockEdge, NamedProp, Prop, PropKind};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::solver_gate;
use ratchet_formal::ts::{TransitionSystem, Var};
use ratchet_formal::vacuity::{
    check_vacuity, check_vacuity_block, check_vacuity_with, named_vacuity_obligations,
    trace_vacuity, vacuity_covers, vacuity_obligations, VacuityKind, VacuityStatus,
};
use std::collections::BTreeMap;

fn leaf(name: &str) -> Prop {
    Prop::leaf(name)
}

fn named(name: &str, prop: Prop) -> NamedProp {
    NamedProp::new(PropKind::Assert, Some(name.into()), prop)
}

fn rows(spec: &[&[(&str, u128)]]) -> Vec<BTreeMap<String, u128>> {
    spec.iter()
        .map(|r| r.iter().map(|(k, v)| (k.to_string(), *v)).collect())
        .collect()
}

/// grant_q registers req (req |=> grant); busy is the
/// `en` input; reset is an input. Variants tie req off,
/// hold reset asserted, or forbid req coinciding with
/// grant (inner-antecedent context mutation).
fn fixture(tie_req: bool, hold_reset: bool, req_grant_exclusive: bool) -> TransitionSystem {
    let mut constraints = Vec::new();
    if tie_req {
        constraints.push(Expr::eq(Expr::int_var("req"), Expr::int(0)));
    }
    if hold_reset {
        constraints.push(Expr::eq(Expr::int_var("reset"), Expr::int(1)));
    }
    if req_grant_exclusive {
        constraints.push(
            Expr::and(vec![
                Expr::eq(Expr::int_var("req"), Expr::int(1)),
                Expr::eq(Expr::int_var("grant_q"), Expr::int(1)),
            ])
            .not(),
        );
    }
    let mut leaves = BTreeMap::new();
    for (name, var) in [
        ("req", "req"),
        ("grant", "grant_q"),
        ("reset", "reset"),
        ("busy", "en"),
        ("done", "en"),
    ] {
        leaves.insert(name.to_string(), Expr::eq(Expr::int_var(var), Expr::int(1)));
    }
    TransitionSystem {
        name: "vacuity-fixture".into(),
        state: vec![Var {
            name: "grant_q".into(),
            sort: Sort::Int,
        }],
        inputs: ["req", "reset", "en"]
            .iter()
            .map(|n| Var {
                name: n.to_string(),
                sort: Sort::Int,
            })
            .collect(),
        init: vec![("grant_q".into(), Expr::int(0))],
        step: vec![],
        constraints,
        next_state: vec![("grant_q".into(), Expr::int_var("req"))],
        post_commit: vec![],
        outputs: vec![],
        leaves,
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    }
}

#[test]
fn vacuity_extraction_shapes() {
    // Implication antecedent + nested consequent
    // antecedent, contextual cover.
    let p = Prop::Overlap(
        Box::new(leaf("req")),
        Box::new(Prop::Overlap(
            Box::new(leaf("grant")),
            Box::new(leaf("done")),
        )),
    );
    let obs = vacuity_obligations(&p);
    assert_eq!(obs.len(), 2, "{obs:?}");
    assert_eq!(obs[0].kind, VacuityKind::Antecedent);
    assert_eq!(obs[0].cover, leaf("req"));
    assert_eq!(
        obs[1].cover,
        Prop::FollowedBy(true, Box::new(leaf("req")), Box::new(leaf("grant"))),
        "inner antecedent cover carries outer context"
    );

    // Sequence antecedent: nested cover is followed-by.
    let seq = Prop::Concat(Box::new(leaf("req")), 1, Some(1), Box::new(leaf("busy")));
    let p = Prop::Overlap(
        Box::new(seq.clone()),
        Box::new(Prop::Implies(
            Box::new(leaf("grant")),
            Box::new(leaf("done")),
        )),
    );
    let obs = vacuity_obligations(&p);
    assert_eq!(obs[0].cover, seq);
    assert_eq!(
        obs[1].cover,
        Prop::FollowedBy(true, Box::new(seq), Box::new(leaf("grant")))
    );

    // Followed-by itself: no antecedent obligation.
    let p = Prop::FollowedBy(true, Box::new(leaf("req")), Box::new(leaf("grant")));
    assert!(vacuity_obligations(&p).is_empty());

    // If/case/iff branches, disable/abort, until.
    let props = ratchet::sva! {
        census(req, grant, busy, done, reset);
        a: assert property (@(posedge clk) if (req) grant else done);
        b: assert property (@(posedge clk) disable iff (reset) req |-> grant);
        c: assert property (@(posedge clk) accept_on (reset) (req |-> grant));
        d: assert property (@(posedge clk) busy until done);
        e: assert property (@(posedge clk) req iff grant);
    };
    let kinds: Vec<Vec<VacuityKind>> = props
        .iter()
        .map(|p| {
            named_vacuity_obligations(p)
                .iter()
                .map(|o| o.kind)
                .collect()
        })
        .collect();
    assert_eq!(kinds[0], vec![VacuityKind::Branch, VacuityKind::Branch]);
    assert_eq!(
        kinds[1],
        vec![VacuityKind::Disable, VacuityKind::Antecedent]
    );
    assert_eq!(kinds[2], vec![VacuityKind::Abort, VacuityKind::Antecedent]);
    assert_eq!(
        kinds[3],
        vec![VacuityKind::UntilLeft, VacuityKind::UntilRelease]
    );
    assert_eq!(kinds[4], vec![VacuityKind::Branch, VacuityKind::Branch]);

    // Cover statement owes its own hit; automatic covers
    // are named cover statements.
    let cover = NamedProp::new(
        PropKind::Cover,
        Some("cov".into()),
        Prop::Overlap(Box::new(leaf("req")), Box::new(leaf("grant"))),
    );
    let obs = named_vacuity_obligations(&cover);
    assert_eq!(obs[0].kind, VacuityKind::CoverHit);
    let covers = vacuity_covers(&named(
        "resp",
        Prop::NonOverlap(Box::new(leaf("req")), Box::new(leaf("grant"))),
    ));
    assert_eq!(covers.len(), 1);
    assert_eq!(covers[0].kind, PropKind::Cover);
    assert_eq!(
        covers[0].name.as_deref(),
        Some("resp.vacuity.prop.antecedent")
    );
    println!("vacuity extraction: antecedent/branch/abort/until/cover shapes exact");
}

#[test]
fn vacuity_trace_hits() {
    let p = named(
        "resp",
        Prop::NonOverlap(Box::new(leaf("req")), Box::new(leaf("grant"))),
    );
    let trace = rows(&[
        &[("req", 0), ("grant", 0)],
        &[("req", 1), ("grant", 0)],
        &[("req", 0), ("grant", 1)],
    ]);
    let report = trace_vacuity(&p, &trace);
    assert_eq!(report.legs[0].hits, 1);
    assert!(!report.vacuous_on_trace());
    // Mutation: req never asserted -- vacuous on trace
    // even though the property passes every attempt.
    let idle = rows(&[&[("req", 0), ("grant", 0)], &[("req", 0), ("grant", 1)]]);
    assert_eq!(p.prop.check_trace(&idle), None);
    let report = trace_vacuity(&p, &idle);
    assert_eq!(report.legs[0].hits, 0);
    assert!(report.vacuous_on_trace());
    println!("trace vacuity: hit counted, idle trace flagged");
}

#[test]
fn vacuity_smt_discharge_and_mutations() {
    if !solver_gate("vacuity_smt_discharge") {
        return;
    }
    let resp = named(
        "resp",
        Prop::NonOverlap(Box::new(leaf("req")), Box::new(leaf("grant"))),
    );
    let ts = fixture(false, false, false);
    let report = check_vacuity(&ts, &resp, 6).unwrap();
    println!("{}", report.render());
    assert!(report.non_vacuous(), "{}", report.summary());
    assert_eq!(report.legs[0].status, VacuityStatus::Reachable);
    // Witness replay-verified against evaluator + TS.
    let t = report.legs[0].witness_attempt.expect("verified witness");
    let witness = report.legs[0].witness_rows.as_ref().unwrap();
    assert_eq!(report.legs[0].obligation.cover.eval(witness, t), Some(true));

    // Differential: exhaustive concrete enumeration of
    // req/reset/en inputs over depth 4 agrees with the
    // SMT verdict (reachable here, unreachable tied).
    for tie in [false, true] {
        let ts = fixture(tie, false, false);
        let mut any_hit = false;
        for bits in 0..(1u32 << 12) {
            let mut state = ts.initial_state();
            let mut trace = Vec::new();
            let mut legal = true;
            for cycle in 0..4 {
                let inputs: BTreeMap<String, u128> = ["req", "reset", "en"]
                    .iter()
                    .enumerate()
                    .map(|(i, n)| (n.to_string(), ((bits >> (cycle * 3 + i)) & 1) as u128))
                    .collect();
                let (env, next, _, ok, _) = ts.eval_tick(&state, &inputs);
                legal &= ok;
                trace.push(
                    ts.leaves
                        .iter()
                        .map(|(n, e)| (n.clone(), e.eval(&env)))
                        .collect::<BTreeMap<_, _>>(),
                );
                state = next;
            }
            if legal && trace_vacuity(&resp, &trace).legs[0].hits > 0 {
                any_hit = true;
            }
        }
        let report = check_vacuity(&ts, &resp, 4).unwrap();
        assert_eq!(
            any_hit,
            report.legs[0].status == VacuityStatus::Reachable,
            "tie={tie}: exhaustive concrete vs SMT"
        );
        assert_eq!(report.vacuous(), tie, "tie={tie}");
    }

    // Context mutation: grant reachable flat, but never
    // coincident with req, so the inner antecedent of
    // req |-> (grant |-> done) is unreachable in context.
    let nested = named(
        "nested",
        Prop::Overlap(
            Box::new(leaf("req")),
            Box::new(Prop::Overlap(
                Box::new(leaf("grant")),
                Box::new(leaf("done")),
            )),
        ),
    );
    let ts = fixture(false, false, true);
    let report = check_vacuity(&ts, &nested, 6).unwrap();
    println!("{}", report.render());
    assert_eq!(report.legs[0].status, VacuityStatus::Reachable);
    assert_eq!(
        report.legs[1].status,
        VacuityStatus::UnreachableWithinBound,
        "inner antecedent only outside context must not mask vacuity"
    );
    assert!(report.vacuous());

    // Disable held asserted: body never decides
    // unaborted. Free reset: reachable.
    let dis = ratchet::sva! {
        census(req, grant, reset);
        d: assert property (@(posedge clk) disable iff (reset) req |-> grant);
    };
    let report = check_vacuity(&fixture(false, true, false), &dis[0], 6).unwrap();
    println!("{}", report.render());
    assert!(report.vacuous());
    assert_eq!(report.legs[0].status, VacuityStatus::UnreachableWithinBound);
    let report = check_vacuity(&fixture(false, false, false), &dis[0], 6).unwrap();
    assert!(report.non_vacuous(), "{}", report.summary());

    // Assumptions: !req makes the antecedent unreachable
    // modulo a satisfiable assumption set; contradictory
    // assumptions are named separately.
    let cfg = ratchet_formal::solver::SolverConfig::from_env().unwrap();
    let report = check_vacuity_with(
        &fixture(false, false, false),
        &resp,
        6,
        &[Prop::Not(Box::new(leaf("req")))],
        &cfg,
    )
    .unwrap();
    assert_eq!(report.assumption_status, Some(VacuityStatus::Reachable));
    assert_eq!(report.legs[0].status, VacuityStatus::UnreachableWithinBound);
    let report = check_vacuity_with(
        &fixture(false, false, false),
        &resp,
        6,
        &[leaf("req"), Prop::Not(Box::new(leaf("req")))],
        &cfg,
    )
    .unwrap();
    assert_eq!(
        report.assumption_status,
        Some(VacuityStatus::UnreachableWithinBound)
    );
    assert!(report.vacuous());

    // Whole block: assume/restrict of the block are the
    // assumptions for every statement.
    let props = ratchet::sva! {
        census(req, grant, reset);
        no_reset: assume property (@(posedge clk) !reset);
        resp: assert property (@(posedge clk) req |=> grant);
        cov: cover property (@(posedge clk) req);
    };
    let reports = check_vacuity_block(&fixture(false, false, false), &props, 6).unwrap();
    assert_eq!(reports.len(), 3);
    assert!(reports[1].non_vacuous(), "{}", reports[1].summary());
    assert_eq!(reports[1].assumptions, vec!["no_reset".to_string()]);
    assert!(reports[2].non_vacuous(), "{}", reports[2].summary());
    println!("vacuity SMT: reachable/tied/context/disable/assumptions exact");
}

#[test]
fn vacuity_named_refusals() {
    if !solver_gate("vacuity_named_refusals") {
        return;
    }
    let ts = fixture(false, false, false);
    // Liveness antecedent refuses by name in its leg;
    // the sibling implication still discharges.
    let p = named(
        "live",
        Prop::And(vec![
            Prop::Overlap(
                Box::new(Prop::GotoUnbounded(Box::new(leaf("grant")), 2)),
                Box::new(leaf("done")),
            ),
            Prop::Overlap(Box::new(leaf("req")), Box::new(leaf("grant"))),
        ]),
    );
    let report = check_vacuity(&ts, &p, 6).unwrap();
    println!("{}", report.render());
    match &report.legs[0].status {
        VacuityStatus::Refused(e) => {
            assert!(e.contains("liveness"), "{e}")
        }
        other => panic!("expected refused leg, got {other:?}"),
    }
    assert_eq!(report.legs[1].status, VacuityStatus::Reachable);
    assert!(!report.non_vacuous() && !report.vacuous());

    // Cover window beyond depth refuses by name, never
    // reported unreachable.
    let p = named(
        "deep",
        Prop::Overlap(
            Box::new(Prop::DelayRange(1, 4, Box::new(leaf("req")))),
            Box::new(leaf("grant")),
        ),
    );
    let report = check_vacuity(&ts, &p, 3).unwrap();
    match &report.legs[0].status {
        VacuityStatus::Refused(e) => assert!(e.contains("depth"), "{e}"),
        other => panic!("expected refused leg, got {other:?}"),
    }

    // Multi-clock antecedent: packaging kept, SMT leg
    // refuses by name.
    let p = named(
        "mc",
        Prop::clocked(
            ClockEdge::Negedge,
            "clk2",
            Prop::Overlap(Box::new(leaf("req")), Box::new(leaf("grant"))),
        ),
    );
    let report = check_vacuity(&ts, &p, 6).unwrap();
    match &report.legs[0].status {
        VacuityStatus::Refused(e) => {
            assert!(e.contains("multi-clock"), "{e}")
        }
        other => panic!("expected refused leg, got {other:?}"),
    }

    // Depth 0 refuses outright.
    assert!(check_vacuity(&ts, &p, 0).is_err());
    println!("vacuity refusals: liveness/depth/multi-clock named per leg");
}

#[test]
fn vacuity_history_antecedents() {
    if !solver_gate("vacuity_history_antecedents") {
        return;
    }
    // $rose/$past antecedents are undecided at attempt 0;
    // the search starts at the first decidable attempt
    // instead of refusing the leg.
    let props = ratchet::sva! {
        census(req, grant);
        edge: assert property (@(posedge clk) $rose(req) |-> grant);
        prev: assert property (@(posedge clk) $past(req) |-> grant);
    };
    for p in &props {
        let report = check_vacuity(&fixture(false, false, false), p, 6).unwrap();
        println!("{}", report.render());
        assert!(report.non_vacuous(), "{}", report.summary());
        assert!(report.legs[0].witness_attempt.unwrap() >= 1);
    }
}
