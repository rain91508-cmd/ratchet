//! Unbounded temporal closure + CRG (constrained-random
//! generation) multi-cycle stimulus (2026-12-29):
//! invariant+window proof (named candidates and
//! Houdini-synthesized) closes temporal bins no bounded
//! verdict could, unsafe mutant stays reachable, and
//! cover-directed campaigns plan bounded-unroll stimulus
//! toward temporal bins/crosses instead of sampling
//! plain cycles. Differential controls: concrete
//! reachable oracle, witness rows sampled into a fresh
//! group, plan replay sampled hit, hard-constraint
//! refusal. Tool/solver absence is skip-with-lines.

use ratchet_formal::closure::{
    check_coverage_closure_with, ClosureKind, ClosureOptions, ClosureStatus,
};
use ratchet_formal::coverage::{
    Bin, Covergroup, Coverpoint, SequenceBin, TemporalCoverpoint, TemporalCross,
};
use ratchet_formal::crg::Campaign;
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::solver_gate;
use ratchet_formal::ts::{TransitionSystem, Var};
use std::collections::BTreeMap;

fn var(name: &str, sort: Sort) -> Var {
    Var {
        name: name.into(),
        sort,
    }
}

/// Phase/count machine: safe form samples count 0,1,2
/// only and never steps 2=>3; unsafe form increments on
/// every en tick and does.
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
        name: "phase-counter".into(),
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

fn jump_group() -> Covergroup {
    let mut g = Covergroup::new("cg");
    g.add_point(
        Coverpoint::new("count_cp", "count")
            .bin(Bin::range("lo", 0, 1))
            .bin(Bin::value("hi", 2)),
    )
    .unwrap();
    g.add_temporal_point(
        TemporalCoverpoint::new("walk_tp")
            .bin(SequenceBin::transition("step01", "count", &[0, 1]))
            .illegal_bin(SequenceBin::transition("jump23", "count", &[2, 3])),
    )
    .unwrap();
    g.add_temporal_cross(TemporalCross::new("jump_x_count", "walk_tp", "count_cp"))
        .unwrap();
    g
}

fn leg<'a>(
    report: &'a ratchet_formal::closure::ClosureReport,
    label: &str,
    kind: ClosureKind,
) -> &'a ratchet_formal::closure::ClosureLeg {
    report
        .legs
        .iter()
        .find(|l| l.label == label && l.kind == kind)
        .unwrap_or_else(|| panic!("no leg {label} {kind:?}: {}", report.summary()))
}

#[test]
fn temporal_illegal_bin_proven_unreachable_unbounded() {
    if !solver_gate("temporal_illegal_bin_proven_unreachable_unbounded") {
        return;
    }
    // Oracle: no en sequence samples count 3 or a 2=>3
    // transition in the safe form.
    let ts = phase_counter_ts(false);
    for bits in 0..(1usize << 10) {
        let mut state = ts.initial_state();
        let mut prev = None;
        for t in 0..10 {
            let inputs = BTreeMap::from([("en".to_string(), ((bits >> t) & 1) as u128)]);
            let (env, next, _o, legal, _v) = ts.eval_tick(&state, &inputs);
            assert!(legal);
            assert!(env["count"] <= 2);
            assert!(!(prev == Some(2) && env["count"] == 3));
            prev = Some(env["count"]);
            state = next;
        }
    }
    let g = jump_group();
    let report =
        check_coverage_closure_with(&ts, &g, &ClosureOptions::default()).unwrap();
    let jump = leg(&report, "walk_tp.jump23", ClosureKind::IllegalTemporalBin);
    assert_eq!(
        jump.status,
        ClosureStatus::ProvenUnreachable,
        "{}",
        report.summary()
    );
    let route = &jump.proof.as_ref().unwrap().route;
    assert!(
        route.starts_with("temporal-"),
        "unbounded temporal route, got {route}"
    );
    let step = leg(&report, "walk_tp.step01", ClosureKind::TemporalBin);
    assert_eq!(step.status, ClosureStatus::Reachable, "{}", report.summary());
    // Witness rows actually close the reachable bin.
    let witness = step.witness.as_ref().expect("replay-verified witness");
    let mut g2 = jump_group();
    g2.sample_trace(&witness.rows).unwrap();
    assert_eq!(
        g2.report().temporal_point_details[0]
            .bins
            .iter()
            .find(|b| b.name == "step01")
            .unwrap()
            .count,
        1
    );
}

#[test]
fn temporal_unsafe_mutant_reachable_not_proven() {
    if !solver_gate("temporal_unsafe_mutant_reachable_not_proven") {
        return;
    }
    let ts = phase_counter_ts(true);
    let g = jump_group();
    let report =
        check_coverage_closure_with(&ts, &g, &ClosureOptions::default()).unwrap();
    let jump = leg(&report, "walk_tp.jump23", ClosureKind::IllegalTemporalBin);
    assert_eq!(jump.status, ClosureStatus::Reachable, "{}", report.summary());
    assert!(jump.proof.is_none());
    assert!(!report.closed());
}

#[test]
fn temporal_user_invariant_window_route() {
    if !solver_gate("temporal_user_invariant_window_route") {
        return;
    }
    // Synthesis off: a user invariant count<=2 is not
    // inductive alone, but count<=2 /\ (phase \/ count<=1)
    // is, and discharges the window proof.
    let ts = phase_counter_ts(false);
    let g = jump_group();
    let options = ClosureOptions {
        invariant: Some(Expr::and(vec![
            Expr::ule(Expr::int_var("count"), Expr::int(2)),
            Expr::or(vec![
                Expr::bool_var("phase"),
                Expr::ule(Expr::int_var("count"), Expr::int(1)),
            ]),
        ])),
        synthesize_temporal_invariant: false,
        ..ClosureOptions::default()
    };
    let report = check_coverage_closure_with(&ts, &g, &options).unwrap();
    let jump = leg(&report, "walk_tp.jump23", ClosureKind::IllegalTemporalBin);
    assert_eq!(
        jump.status,
        ClosureStatus::ProvenUnreachable,
        "{}",
        report.summary()
    );
    assert_eq!(jump.proof.as_ref().unwrap().route, "temporal-invariant");
}

/// Handshake: grant is busy state, busy' = req. A
/// req ##[2:3] grant hit needs req again one cycle
/// after the attempt start -- multi-cycle planning,
/// not a one-cycle target.
fn handshake_ts() -> TransitionSystem {
    let mut leaves = BTreeMap::new();
    leaves.insert("req".to_string(), Expr::bool_var("req"));
    leaves.insert("grant".to_string(), Expr::bool_var("busy"));
    leaves.insert("busy".to_string(), Expr::bool_var("busy"));
    TransitionSystem {
        name: "handshake".into(),
        state: vec![var("busy", Sort::Bool)],
        inputs: vec![var("req", Sort::Bool)],
        init: vec![("busy".into(), Expr::Bool(false))],
        step: Vec::new(),
        constraints: Vec::new(),
        next_state: vec![("busy".into(), Expr::bool_var("req"))],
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

fn handshake_group() -> Covergroup {
    let mut g = Covergroup::new("hs_cg");
    g.add_point(
        Coverpoint::new("busy_cp", "busy")
            .bin(Bin::value("idle", 0))
            .bin(Bin::value("busy", 1)),
    )
    .unwrap();
    g.add_temporal_point(
        TemporalCoverpoint::new("hs_tp")
            .bin(SequenceBin::latency("grant_2_3", "req", "grant", 2, 3)),
    )
    .unwrap();
    g.add_temporal_cross(TemporalCross::new("grant_x_busy", "hs_tp", "busy_cp"))
        .unwrap();
    g
}

#[test]
fn crg_plans_multicycle_temporal_stimulus() {
    if !solver_gate("crg_plans_multicycle_temporal_stimulus") {
        return;
    }
    let mut campaign = Campaign::new(handshake_ts(), 7, Vec::new(), &BTreeMap::new()).unwrap();
    let mut g = handshake_group();
    // Close the value bins first by sampling, leaving
    // only temporal targets for cover-directed planning.
    for busy in [0u128, 1] {
        g.sample(&BTreeMap::from([
            ("req".to_string(), 0),
            ("grant".to_string(), busy),
            ("busy".to_string(), busy),
        ]))
        .unwrap();
    }
    g.begin_run();
    assert!(g.uncovered_targets(&campaign.ts).unwrap().is_empty());
    let targets = g.uncovered_temporal_targets();
    assert_eq!(targets.len(), 3, "bin + two cross combos");
    // Direct plan: replay-verified, does not advance.
    let plan = campaign
        .plan_temporal_target(&g, &targets[0], 8)
        .unwrap()
        .expect("plannable within horizon");
    assert_eq!(plan.label, "hs_tp.grant_2_3");
    assert!(campaign.history.is_empty(), "planning does not advance");
    // Execute the plan and sample: the bin hits.
    for inputs in &plan.inputs {
        let rec = campaign.step_planned(inputs).unwrap();
        g.sample(&rec.leaves).unwrap();
    }
    assert_eq!(
        g.report().temporal_point_details[0].bins[0].count,
        1,
        "planned stimulus hits the temporal bin"
    );
    // Cover-directed campaign plans the remaining cross
    // combos (attempt-start idle, then busy) by itself.
    let report = campaign.run_cover_directed(&mut g, 32).unwrap();
    assert_eq!(report.temporal_points, vec![("hs_tp".to_string(), 1, 1)]);
    assert_eq!(
        report.temporal_crosses,
        vec![("grant_x_busy".to_string(), 2, 2)],
        "both cross combos closed by planned stimulus"
    );
}

#[test]
fn crg_temporal_plan_unreachable_and_refusals() {
    if !solver_gate("crg_temporal_plan_unreachable_and_refusals") {
        return;
    }
    let mut campaign = Campaign::new(handshake_ts(), 7, Vec::new(), &BTreeMap::new()).unwrap();
    campaign
        .randomizer
        .add_hard("no_req", Expr::bool_var("req").not());
    let g = handshake_group();
    let targets = g.uncovered_temporal_targets();
    // req is hard-constrained off: no plan within the
    // horizon, and that is None, not an error.
    assert!(campaign
        .plan_temporal_target(&g, &targets[0], 8)
        .unwrap()
        .is_none());
    // Horizon refusals by name.
    for horizon in [0usize, 129] {
        let err = campaign
            .plan_temporal_target(&g, &targets[0], horizon)
            .unwrap_err();
        assert!(format!("{err}").contains("horizon"), "{err}");
    }
    // Planned step violating the hard constraint refuses.
    let err = campaign
        .step_planned(&BTreeMap::from([("req".to_string(), 1)]))
        .unwrap_err();
    assert!(format!("{err}").contains("no_req"), "{err}");
}
