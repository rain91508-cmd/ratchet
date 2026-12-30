//! Unbounded mutation / fault (2026-12-30): all-lengths
//! classification by IC3 over a history-monitor
//! augmentation. Differential: unbounded verdicts must
//! refine the bounded ones (bounded kill => unbounded
//! kill; unbounded equivalence => bounded equivalence;
//! unbounded masked => bounded masked at every depth
//! checked). Mutations of the campaigns themselves:
//! dropping the detector turns detected faults silent; a
//! weak property set survives mutants the strong set
//! kills; liveness and expect criteria refuse by name.

use ratchet_formal::fault::{
    check_fault_campaign_unbounded_with, check_fault_campaign_with, generate_faults_unbounded,
    FaultKind, FaultOptions, FaultSiteKind, FaultStatus, UnboundedFaultBaseline,
    UnboundedFaultStatus,
};
use ratchet_formal::ic3::Ic3Options;
use ratchet_formal::mutation::{
    check_mutation_score_unbounded_with, check_mutation_score_with, MutationKind, MutationOptions,
    MutationSiteKind, MutationStatus, UnboundedMutationBaseline, UnboundedMutationStatus,
};
use ratchet_formal::prop::NamedProp;
use ratchet_formal::signoff::{SignoffBundle, SignoffStatus};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::solver::SolverConfig;
use ratchet_formal::solver_gate;
use ratchet_formal::ts::{Assign, TransitionSystem, Var};
use std::collections::BTreeMap;

fn bool_var(n: &str) -> Expr {
    Expr::bool_var(n)
}

/// count (BV3) increments while en, saturating at 3;
/// grant_q registers req; dead_q is written constant zero
/// and never read; `dead` step logic is unobserved.
/// Detection `count > 3` never fires unfaulted at any
/// length (saturation), so the unbounded baseline proves.
fn fixture() -> TransitionSystem {
    let mut leaves = BTreeMap::new();
    leaves.insert("req".to_string(), bool_var("req"));
    leaves.insert("grant".to_string(), bool_var("grant_q"));
    leaves.insert("en".to_string(), bool_var("en"));
    leaves.insert("count".to_string(), Expr::bv_var("count", 3));
    TransitionSystem {
        name: "unbounded-fixture".into(),
        state: vec![
            Var {
                name: "count".into(),
                sort: Sort::Bv(3),
            },
            Var {
                name: "grant_q".into(),
                sort: Sort::Bool,
            },
            Var {
                name: "dead_q".into(),
                sort: Sort::Bv(2),
            },
        ],
        inputs: ["req", "en"]
            .iter()
            .map(|n| Var {
                name: n.to_string(),
                sort: Sort::Bool,
            })
            .collect(),
        init: vec![
            ("count".into(), Expr::bv(0, 3)),
            ("grant_q".into(), Expr::Bool(false)),
            ("dead_q".into(), Expr::bv(0, 2)),
        ],
        step: vec![
            Assign {
                target: "inc".into(),
                sort: Sort::Bv(3),
                expr: Expr::ite(
                    Expr::and(vec![
                        bool_var("en"),
                        Expr::ult(Expr::bv_var("count", 3), Expr::bv(3, 3)),
                    ]),
                    Expr::bv(1, 3),
                    Expr::bv(0, 3),
                ),
            },
            Assign {
                target: "dead".into(),
                sort: Sort::Bv(3),
                expr: Expr::add(Expr::bv_var("count", 3), Expr::bv(0, 3)),
            },
        ],
        constraints: vec![],
        next_state: vec![
            (
                "count".into(),
                Expr::add(Expr::bv_var("count", 3), Expr::bv_var("inc", 3)),
            ),
            ("grant_q".into(), bool_var("req")),
            ("dead_q".into(), Expr::bv(0, 2)),
        ],
        post_commit: vec![],
        outputs: vec![
            ("count_out".into(), Expr::bv_var("count", 3)),
            ("grant_out".into(), bool_var("grant_q")),
        ],
        leaves,
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    }
}

fn strong_props() -> Vec<NamedProp> {
    ratchet::sva! {
        census(req, grant, en, count);
        resp: assert property (@(posedge clk) req |=> grant);
        bound: assert property (@(posedge clk) count <= 3);
    }
}

fn weak_props() -> Vec<NamedProp> {
    ratchet::sva! {
        census(req, grant, en, count);
        resp: assert property (@(posedge clk) req |=> grant);
    }
}

fn detection() -> Vec<NamedProp> {
    ratchet::sva! {
        census(req, grant, en, count);
        over: assert property (@(posedge clk) count > 3);
    }
}

fn ic3() -> Ic3Options {
    Ic3Options {
        solver: SolverConfig::default_pair(),
        ..Default::default()
    }
}

#[test]
fn unbounded_mutation_classes_and_bounded_refinement() {
    if !solver_gate("unbounded_mutation_classes") {
        return;
    }
    let ts = fixture();
    // Stuck-at-zero on step/next/output sites: grant_q
    // next stuck kills resp; dead step stuck is
    // equivalent; count_out stuck survives (observable,
    // no property); count next stuck survives the weak
    // set and is killed by neither bound (count stays 0
    // <= 3) -- divergence only.
    let options = MutationOptions {
        kinds: vec![MutationKind::StuckAtZero],
        sites: vec![
            MutationSiteKind::Step,
            MutationSiteKind::NextState,
            MutationSiteKind::Output,
        ],
        ..Default::default()
    };
    let report =
        check_mutation_score_unbounded_with(&ts, &strong_props(), &options, &ic3()).unwrap();
    assert_eq!(report.baseline, UnboundedMutationBaseline::CleanProven);
    assert_eq!(report.unknown(), 0, "{}", report.render());
    assert_eq!(report.refused(), 0, "{}", report.render());
    let by_site = |site: &str| {
        report
            .legs
            .iter()
            .find(|l| l.site_name == site)
            .unwrap_or_else(|| panic!("no mutant for {site}: {}", report.render()))
    };
    match &by_site("grant_q").status {
        UnboundedMutationStatus::Killed { by, attempt } => {
            assert_eq!(by.as_deref(), Some("resp"));
            assert!(attempt.is_some());
        }
        s => panic!("grant_q mutant: {s:?}"),
    }
    assert_eq!(
        by_site("dead").status,
        UnboundedMutationStatus::Equivalent,
        "{}",
        report.render()
    );
    assert_eq!(
        by_site("count_out").status,
        UnboundedMutationStatus::Survived,
        "{}",
        report.render()
    );
    assert!(report.killed() >= 1 && report.equivalent() >= 1 && report.survived() >= 1);
    assert!(report.score().is_some());

    // Differential vs the bounded score at depth 6:
    // bounded kill => unbounded kill; unbounded
    // equivalence => bounded equivalence-within-bound;
    // unbounded survived => bounded survived or
    // equivalent-within-bound (divergence may be late).
    let bounded = check_mutation_score_with(
        &ts,
        &strong_props(),
        6,
        &options,
        &SolverConfig::default_pair(),
    )
    .unwrap();
    for leg in &report.legs {
        let b = bounded.legs.iter().find(|l| l.id == leg.id).unwrap();
        match (&leg.status, &b.status) {
            (UnboundedMutationStatus::Killed { .. }, _) => {}
            (_, MutationStatus::Killed { .. }) => {
                panic!("bounded kill but unbounded {:?}: {}", leg.status, leg.id)
            }
            (UnboundedMutationStatus::Equivalent, MutationStatus::EquivalentWithinBound) => {}
            (UnboundedMutationStatus::Equivalent, other) => {
                panic!("unbounded equivalent but bounded {other:?}: {}", leg.id)
            }
            (
                UnboundedMutationStatus::Survived,
                MutationStatus::Survived | MutationStatus::EquivalentWithinBound,
            ) => {}
            (u, b) => panic!(
                "refinement violated: unbounded {u:?} bounded {b:?} {}",
                leg.id
            ),
        }
    }

    // Weak property set: bound-only mutants survive that
    // the strong set kills (inc stuck-at-one drives count
    // past 3 eventually -- a kill only the unbounded /
    // deep route sees promptly).
    let inc_options = MutationOptions {
        kinds: vec![MutationKind::StuckAtOne],
        sites: vec![MutationSiteKind::Step],
        ..Default::default()
    };
    let strong =
        check_mutation_score_unbounded_with(&ts, &strong_props(), &inc_options, &ic3()).unwrap();
    let weak =
        check_mutation_score_unbounded_with(&ts, &weak_props(), &inc_options, &ic3()).unwrap();
    let inc = |r: &ratchet_formal::mutation::UnboundedMutationReport| {
        r.legs
            .iter()
            .find(|l| l.site_name == "inc")
            .unwrap()
            .status
            .clone()
    };
    assert!(
        matches!(inc(&strong), UnboundedMutationStatus::Killed { .. }),
        "{}",
        strong.render()
    );
    assert_eq!(
        inc(&weak),
        UnboundedMutationStatus::Survived,
        "{}",
        weak.render()
    );

    // Signoff: equivalent excluded, survived failed,
    // killed bounded -- rollup blocked by the survivor.
    let mut bundle = SignoffBundle::new("unbounded-mutation");
    bundle.add_mutation_unbounded(&report);
    assert_eq!(bundle.status(), SignoffStatus::Blocked);
    assert!(
        bundle
            .ledger
            .iter()
            .any(|e| e.detail.contains("equivalent over all lengths")),
        "{:?}",
        bundle.ledger
    );
}

#[test]
fn unbounded_fault_classes_and_bounded_refinement() {
    if !solver_gate("unbounded_fault_classes") {
        return;
    }
    let ts = fixture();
    // Any-cycle transient state flips: dead_q masked,
    // grant_q silent (resp violated, detection silent),
    // count bits detected (count > 3 fires; correctness
    // bound <= 3 is the correctness block here, so use
    // resp-only correctness for the detected class).
    let options = FaultOptions {
        kinds: vec![FaultKind::TransientStateFlip],
        sites: vec![FaultSiteKind::State],
        ..Default::default()
    };
    let faults = generate_faults_unbounded(&ts, &options);
    assert!(faults.iter().all(|f| f.id.ends_with("@any")), "{faults:?}");
    assert!(faults.iter().all(|f| f.cycle.is_none()));

    let report =
        check_fault_campaign_unbounded_with(&ts, &weak_props(), &detection(), &options, &ic3())
            .unwrap();
    assert_eq!(report.baseline, UnboundedFaultBaseline::CleanProven);
    assert_eq!(report.unknown(), 0, "{}", report.render());
    assert_eq!(report.refused(), 0, "{}", report.render());
    let leg = |site: &str, bit: u32| {
        report
            .legs
            .iter()
            .find(|l| l.site_name == site && l.bit == bit)
            .unwrap_or_else(|| panic!("no fault {site}[{bit}]: {}", report.render()))
    };
    assert_eq!(leg("dead_q", 0).status, UnboundedFaultStatus::Masked);
    assert_eq!(leg("dead_q", 1).status, UnboundedFaultStatus::Masked);
    match &leg("grant_q", 0).status {
        UnboundedFaultStatus::SilentCorruption { by, .. } => {
            assert_eq!(by.as_deref(), Some("resp"));
        }
        s => panic!("grant_q fault: {s:?}"),
    }
    assert!(
        matches!(
            leg("count", 2).status,
            UnboundedFaultStatus::Detected { .. }
        ),
        "{}",
        report.render()
    );
    assert!(report.coverage().is_some());

    // Differential vs bounded campaign (fixed cycles
    // 0..2, depth 4): unbounded masked => bounded masked;
    // bounded silent => unbounded silent-or-detected is
    // NOT required (detection-after-violation differs by
    // design), but grant_q is silent on both.
    let bounded = check_fault_campaign_with(
        &ts,
        &weak_props(),
        &detection(),
        4,
        &FaultOptions {
            injection_cycles: vec![0, 1],
            ..options.clone()
        },
        &SolverConfig::default_pair(),
    )
    .unwrap();
    for b in &bounded.legs {
        if b.site_name == "dead_q" {
            assert_eq!(b.status, FaultStatus::Masked, "{}", b.id);
        }
        if b.site_name == "grant_q" && b.cycle == Some(1) {
            // Flip at cycle 1 breaks resp attempt 0 with no
            // detection: silent on both routes. (At cycle 0
            // no attempt covers the flipped grant read.)
            assert!(
                matches!(b.status, FaultStatus::SilentCorruption { .. }),
                "{}: {:?}",
                b.id,
                b.status
            );
        }
    }

    // Dropping the detector: count[2] detected becomes
    // tolerated (correctness resp still holds, divergence
    // observable, no detection) -- never silent, and the
    // grant_q silent class is unchanged.
    let no_det =
        check_fault_campaign_unbounded_with(&ts, &weak_props(), &[], &options, &ic3()).unwrap();
    let count2 = no_det
        .legs
        .iter()
        .find(|l| l.site_name == "count" && l.bit == 2)
        .unwrap();
    assert_eq!(
        count2.status,
        UnboundedFaultStatus::Tolerated,
        "{}",
        no_det.render()
    );

    // Signoff: silent blocks; masked/detected proven.
    let mut bundle = SignoffBundle::new("unbounded-fault");
    bundle.add_fault_unbounded(&report);
    assert_eq!(bundle.status(), SignoffStatus::Blocked);
}

#[test]
fn unbounded_refusals_named() {
    if !solver_gate("unbounded_refusals") {
        return;
    }
    let ts = fixture();
    // Liveness criterion refuses by name.
    let liveness: Vec<NamedProp> = ratchet::sva! {
        census(req, grant, en, count);
        live: assert property (@(posedge clk) req |-> s_eventually grant);
    };
    let err =
        check_mutation_score_unbounded_with(&ts, &liveness, &MutationOptions::default(), &ic3())
            .unwrap_err();
    assert!(err.contains("liveness"), "{err}");
    // Expect criterion refuses by name.
    let expect: Vec<NamedProp> = ratchet::sva! {
        census(req, grant, en, count);
        e: expect (@(posedge clk) grant == 0);
    };
    let err = check_fault_campaign_unbounded_with(
        &ts,
        &expect,
        &detection(),
        &FaultOptions::default(),
        &ic3(),
    )
    .unwrap_err();
    assert!(err.contains("expect"), "{err}");
    // Baseline violation refuses by name: bound count<=2
    // is violated unfaulted (count saturates at 3).
    let bad_baseline: Vec<NamedProp> = ratchet::sva! {
        census(req, grant, en, count);
        bound: assert property (@(posedge clk) count <= 2);
    };
    let err = check_mutation_score_unbounded_with(
        &ts,
        &bad_baseline,
        &MutationOptions::default(),
        &ic3(),
    )
    .unwrap_err();
    assert!(err.contains("baseline"), "{err}");
    // Baseline detection firing refuses by name.
    let det_always: Vec<NamedProp> = ratchet::sva! {
        census(req, grant, en, count);
        over: assert property (@(posedge clk) count >= 0);
    };
    let err = check_fault_campaign_unbounded_with(
        &ts,
        &weak_props(),
        &det_always,
        &FaultOptions::default(),
        &ic3(),
    )
    .unwrap_err();
    assert!(err.contains("detection already fires"), "{err}");
}
