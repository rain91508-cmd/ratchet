//! Signoff bundle gates: rollup differential over every
//! status combination, adapter mapping from existing
//! report types, ledger merge/conflict, JSON/render
//! artifact shape, and named refusals. Mutation controls:
//! flipping one obligation to Unknown/Failed, dropping a
//! reason, or conflicting a merge must move the verdict.

use ratchet_formal::closure::{ClosureKind, ClosureLeg, ClosureReport, ClosureStatus};
use ratchet_formal::coverage::CoverReport;
use ratchet_formal::fault::{
    FaultBaseline, FaultExclusion, FaultKind, FaultLeg, FaultReport, FaultSiteKind, FaultStatus,
};
use ratchet_formal::mutation::{
    MutationBaseline, MutationKind, MutationLeg, MutationReport, MutationSiteKind, MutationStatus,
};
use ratchet_formal::prop::{Prop, PropKind};
use ratchet_formal::signoff::{
    merge_signoff_bundles, SignoffBundle, SignoffLedgerEntry, SignoffLedgerKind,
    SignoffLedgerStatus, SignoffObligation, SignoffObligationStatus, SignoffStatus,
};
use ratchet_formal::vacuity::{
    VacuityKind, VacuityLeg, VacuityObligation, VacuityReport, VacuityStatus,
};

use SignoffObligationStatus::*;

fn obligation(name: &str, status: SignoffObligationStatus) -> SignoffObligation {
    SignoffObligation::new(name, "test", status, "detail")
}

#[test]
fn rollup_differential_every_status_combination() {
    let statuses = [Proven, Bounded, Assumed, Failed, Unknown, Refused];
    // Independent rollup predicate, restated from the
    // contract: blocked iff any blocking status (or empty),
    // else conditional iff any bounded/assumed, else clean.
    for a in statuses {
        for b in statuses {
            for c in statuses {
                let mut bundle = SignoffBundle::new("diff");
                bundle.add_obligation(obligation("a", a));
                bundle.add_obligation(obligation("b", b));
                bundle.add_obligation(obligation("c", c));
                let trio = [a, b, c];
                let expected = if trio.iter().any(|s| s.blocking()) {
                    SignoffStatus::Blocked
                } else if trio.iter().any(|s| matches!(s, Bounded | Assumed)) {
                    SignoffStatus::Conditional
                } else {
                    SignoffStatus::Clean
                };
                assert_eq!(bundle.status(), expected, "{trio:?}");
                assert_eq!(bundle.signoff_ready(), expected != SignoffStatus::Blocked);
                let census = bundle.census();
                assert_eq!(census.obligations, 3);
                assert_eq!(
                    census.proven
                        + census.bounded
                        + census.assumed
                        + census.failed.len()
                        + census.unknown.len()
                        + census.refused.len(),
                    3
                );
            }
        }
    }
    // Empty bundle signs off nothing.
    let empty = SignoffBundle::new("empty");
    assert_eq!(empty.status(), SignoffStatus::Blocked);
    assert!(empty.validate().is_err());
    // Ledger conditions: assumption/axiom/exclusion make a
    // proven bundle conditional, never clean; a discharged
    // entry does not; a refused entry blocks.
    let mut bundle = SignoffBundle::new("ledger");
    bundle.add_obligation(obligation("p", Proven));
    assert_eq!(bundle.status(), SignoffStatus::Clean);
    bundle.add_assumption("en-fair", "owner", "environment fairness");
    assert_eq!(bundle.status(), SignoffStatus::Conditional);
    let mut discharged = SignoffBundle::new("discharged");
    discharged.add_obligation(obligation("p", Proven));
    discharged.add_ledger(SignoffLedgerEntry {
        name: "inv".into(),
        kind: SignoffLedgerKind::Assumption,
        owner: "owner".into(),
        status: SignoffLedgerStatus::Discharged,
        detail: "proven separately".into(),
        obligations: vec!["p".into()],
    });
    assert_eq!(discharged.status(), SignoffStatus::Clean);
    discharged.add_ledger(SignoffLedgerEntry {
        name: "bad".into(),
        kind: SignoffLedgerKind::Assumption,
        owner: "owner".into(),
        status: SignoffLedgerStatus::Refused,
        detail: "refused by name".into(),
        obligations: vec![],
    });
    assert_eq!(discharged.status(), SignoffStatus::Blocked);
    // Mutation control: one Unknown flips clean to blocked
    // and is named in the census.
    let mut mutant = SignoffBundle::new("mutant");
    mutant.add_obligation(obligation("p", Proven));
    mutant.add_obligation(obligation("q", Unknown));
    assert_eq!(mutant.status(), SignoffStatus::Blocked);
    assert_eq!(mutant.census().unknown, vec!["q".to_string()]);
}

#[test]
fn adapters_map_reports_and_ledger_assumptions() {
    let mut bundle = SignoffBundle::new("adapters");
    // Closure: hit + proven-unreachable proven, reachable
    // failed, within-bound unknown, ignore exclusion.
    bundle.add_closure(&ClosureReport {
        group: "cg".into(),
        instance: None,
        depth: 8,
        assumptions: vec![],
        legs: vec![
            closure_leg("cg/x/lo", ClosureStatus::Hit),
            closure_leg("cg/x/hi", ClosureStatus::ProvenUnreachable),
            closure_leg("cg/y/mid", ClosureStatus::Reachable),
            closure_leg("cg/y/top", ClosureStatus::UnreachableWithinBound),
        ],
        excluded_ignore: 2,
        samples: 10,
        illegal_hits: 0,
        enabled: true,
        solver_description: "z3+cvc5".into(),
    });
    // Vacuity: reachable proven, unreachable failed,
    // assumptions ledgered once with both references.
    bundle.add_vacuity(&VacuityReport {
        name: "resp".into(),
        kind: PropKind::Assert,
        depth: 8,
        assumptions: vec!["!rst".into()],
        assumption_status: None,
        legs: vec![
            vacuity_leg("prop.antecedent", VacuityStatus::Reachable),
            vacuity_leg("prop.branch", VacuityStatus::UnreachableWithinBound),
        ],
    });
    // Mutation: killed bounded, survived failed,
    // equivalent excluded, truncation + cover exclusions.
    bundle.add_mutation(&MutationReport {
        name: "mut".into(),
        depth: 4,
        baseline: MutationBaseline::CleanWithinBound,
        baseline_results: vec![],
        assumptions: vec![],
        ignored_covers: vec!["cov1".into()],
        criteria: vec!["resp".into()],
        generated: 100,
        truncated: true,
        legs: vec![
            mutation_leg(
                "m1",
                MutationStatus::Killed {
                    by: None,
                    attempt: None,
                },
            ),
            mutation_leg("m2", MutationStatus::Survived),
            mutation_leg("m3", MutationStatus::EquivalentWithinBound),
        ],
    });
    // Fault: detected bounded, silent failed, excluded
    // signal ledgered with reason.
    bundle.add_fault(&FaultReport {
        name: "flt".into(),
        depth: 4,
        baseline: FaultBaseline::CleanWithinBound,
        baseline_results: vec![],
        assumptions: vec![],
        ignored_covers: vec![],
        correctness: vec!["resp".into()],
        detection: vec!["det".into()],
        excluded: vec![FaultExclusion {
            site: FaultSiteKind::State,
            site_name: "count".into(),
            reason: "Int state has no bit census".into(),
        }],
        generated: 2,
        truncated: false,
        legs: vec![
            fault_leg(
                "f1",
                FaultStatus::Detected {
                    by: None,
                    attempt: None,
                },
            ),
            fault_leg(
                "f2",
                FaultStatus::SilentCorruption {
                    by: None,
                    attempt: None,
                },
            ),
        ],
    });
    // Coverage: full proven; disabled unknown.
    bundle.add_coverage(&CoverReport {
        name: "full".into(),
        enabled: true,
        samples: 5,
        hit: 3,
        total: 3,
        weighted_pct: 100.0,
        ..Default::default()
    });
    bundle.add_coverage(&CoverReport {
        name: "off".into(),
        enabled: false,
        hit: 0,
        total: 3,
        ..Default::default()
    });

    let census = bundle.census();
    assert_eq!(bundle.status(), SignoffStatus::Blocked);
    assert_eq!(census.proven, 4, "{}", bundle.summary());
    assert_eq!(census.bounded, 2);
    assert_eq!(
        census.failed,
        vec![
            "cg:cg/y/mid".to_string(),
            "resp:prop.branch".to_string(),
            "mut:m2".to_string(),
            "flt:f2".to_string(),
        ]
    );
    assert_eq!(
        census.unknown,
        vec!["cg:cg/y/top".to_string(), "off".to_string()]
    );
    // Exclusions: ignore bins, equivalent mutant, mutant
    // cap, ignored cover, fault-excluded signal.
    assert_eq!(census.exclusions.len(), 5, "{:?}", census.exclusions);
    // One assumption ledger line, both vacuity obligations
    // referencing it.
    let assumptions: Vec<_> = bundle
        .ledger
        .iter()
        .filter(|e| e.kind == SignoffLedgerKind::Assumption)
        .collect();
    assert_eq!(assumptions.len(), 1);
    assert_eq!(assumptions[0].obligations.len(), 2);
    assert!(bundle.validate().is_ok(), "{:?}", bundle.validate());
}

fn closure_leg(id: &str, status: ClosureStatus) -> ClosureLeg {
    ClosureLeg {
        id: id.into(),
        path: vec![],
        label: id.into(),
        kind: ClosureKind::Bin,
        count: 0,
        expr: None,
        status,
        bounded_results: vec![],
        witness: None,
        proof: None,
        notes: vec![],
    }
}

fn vacuity_leg(path: &str, status: VacuityStatus) -> VacuityLeg {
    VacuityLeg {
        obligation: VacuityObligation {
            path: path.into(),
            kind: VacuityKind::Antecedent,
            description: "antecedent must fire".into(),
            cover: Prop::leaf("req"),
        },
        status,
        results: vec![],
        witness_attempt: None,
        witness_rows: None,
    }
}

fn mutation_leg(id: &str, status: MutationStatus) -> MutationLeg {
    MutationLeg {
        id: id.into(),
        kind: MutationKind::StuckAtZero,
        site: MutationSiteKind::NextState,
        site_name: "count".into(),
        description: "count stuck at zero".into(),
        order: 1,
        constituents: vec![id.into()],
        status,
        results: vec![],
        equivalence_results: vec![],
    }
}

fn fault_leg(id: &str, status: FaultStatus) -> FaultLeg {
    FaultLeg {
        id: id.into(),
        kind: FaultKind::TransientStateFlip,
        site: FaultSiteKind::State,
        site_name: "grant".into(),
        bit: 0,
        bit_sites: vec![ratchet_formal::fault::FaultBit {
            site: FaultSiteKind::State,
            site_name: "grant".into(),
            bit: 0,
        }],
        cycle: Some(1),
        description: "grant bit flip".into(),
        status,
        silent_results: vec![],
        correctness_results: vec![],
        detection_results: vec![],
        equivalence_results: vec![],
    }
}

#[test]
fn merge_consolidates_and_conflicts_refuse() {
    let mut a = SignoffBundle::new("run-a");
    a.add_obligation(obligation("p", Proven));
    a.add_assumption("fair", "env", "fairness");
    a.add_note("note-a");
    let mut b = SignoffBundle::new("run-b");
    b.add_obligation(obligation("p", Proven));
    b.add_obligation(obligation("q", Bounded));
    b.add_note("note-a");
    let merged = merge_signoff_bundles("all", &[a.clone(), b]).unwrap();
    assert_eq!(merged.obligations.len(), 2);
    assert_eq!(merged.notes.len(), 1);
    assert_eq!(merged.status(), SignoffStatus::Conditional);
    // Mutation control: same obligation, different verdict
    // refuses by name instead of picking one.
    let mut c = SignoffBundle::new("run-c");
    c.add_obligation(obligation("p", Unknown));
    let err = merge_signoff_bundles("all", &[a, c]).unwrap_err();
    assert!(err.contains("conflicting obligation `p`"), "{err}");
    assert!(merge_signoff_bundles("all", &[]).is_err());
}

#[test]
fn render_and_json_artifacts_carry_census() {
    let mut bundle = SignoffBundle::new("rel\"ease\\1");
    bundle.add_obligation(SignoffObligation::new(
        "safety",
        "ic3",
        Proven,
        "proven | pipe\nnewline",
    ));
    bundle.add_axiom("ext-model", "vendor", "ensures assumed");
    bundle.add_exclusion("legacy", "owner", "no original-form SV yet");
    let render = bundle.render();
    assert!(render.contains("Status: **conditional**"), "{render}");
    assert!(render.contains("ext-model"), "{render}");
    assert!(render.contains("legacy"), "{render}");
    assert!(render.contains("proven \\| pipe newline"), "{render}");
    let json = bundle.to_json();
    assert!(json.contains("\"schema\":\"ratchet.signoff/1\""), "{json}");
    assert!(json.contains("\"status\":\"conditional\""), "{json}");
    assert!(json.contains("\"axioms\":1"), "{json}");
    assert!(json.contains("rel\\\"ease\\\\1"), "{json}");
    // Unknown census is named in both artifacts.
    bundle.add_obligation(obligation("mystery", Unknown));
    assert!(bundle.render().contains("- unknown: mystery"));
    assert!(bundle.to_json().contains("\"unknown\":[\"mystery\"]"));
    assert_eq!(bundle.status(), SignoffStatus::Blocked);
}

#[test]
#[should_panic(expected = "duplicate obligation")]
fn duplicate_obligation_refuses_by_name() {
    let mut bundle = SignoffBundle::new("dup");
    bundle.add_obligation(obligation("p", Proven));
    bundle.add_obligation(obligation("p", Proven));
}

#[test]
#[should_panic(expected = "with no reason")]
fn reasonless_exclusion_refuses_by_name() {
    let mut bundle = SignoffBundle::new("excl");
    bundle.add_obligation(obligation("p", Proven));
    bundle.add_exclusion("legacy", "owner", "  ");
}

#[test]
#[should_panic(expected = "with no owner")]
fn ownerless_assumption_refuses_by_name() {
    let mut bundle = SignoffBundle::new("own");
    bundle.add_obligation(obligation("p", Proven));
    bundle.add_assumption("fair", "", "fairness");
}

#[test]
fn dangling_ledger_reference_fails_validation() {
    let mut bundle = SignoffBundle::new("dangle");
    bundle.add_obligation(obligation("p", Proven));
    bundle.add_ledger(SignoffLedgerEntry {
        name: "fair".into(),
        kind: SignoffLedgerKind::Fairness,
        owner: "env".into(),
        status: SignoffLedgerStatus::Assumed,
        detail: "grant eventually".into(),
        obligations: vec!["ghost".into()],
    });
    let errors = bundle.validate().unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.contains("unknown obligation `ghost`")),
        "{errors:?}"
    );
    assert_eq!(bundle.status(), SignoffStatus::Blocked);
}
