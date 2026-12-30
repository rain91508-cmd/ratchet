//! Requirement traceability differential: status
//! derivation checked against a hand oracle over every
//! combination of evidence verdicts, decomposition rollup
//! against the stated combination rules, orphan/dangling
//! census exact, JSON roundtrip + mutation refusals, and
//! impact wiring (requirement-text edit stales exactly
//! the linked obligations).

use ratchet_formal::impact::{ImpactInput, RegressionManifest};
use ratchet_formal::impact_auto::extract_signoff_impact;
use ratchet_formal::requirements::{
    trace_requirements, EvidenceLink, Requirement, RequirementKind, RequirementSet,
    RequirementStatus,
};
use ratchet_formal::signoff::{
    SignoffBundle, SignoffLedgerEntry, SignoffLedgerKind, SignoffLedgerStatus, SignoffObligation,
    SignoffObligationStatus, SignoffStatus,
};

fn bundle_with(obligations: &[(&str, SignoffObligationStatus)]) -> SignoffBundle {
    let mut bundle = SignoffBundle::new("release");
    for (name, status) in obligations {
        bundle.add_obligation(SignoffObligation::new(name, "ic3", *status, "detail"));
    }
    bundle
}

fn req(id: &str, evidence: &[EvidenceLink]) -> Requirement {
    Requirement::new(id, &format!("title {id}"), &format!("text {id}"), "spec §1")
        .evidence(evidence)
}

/// Hand oracle for own-evidence status, written from the
/// module contract independently of the implementation:
/// waiver > no-evidence > failed > unknown/refused >
/// conditional caps (bounded/assumed, supports-only,
/// ledger conditions) > verified.
fn oracle(
    waived: bool,
    evidence: &[(bool, SignoffObligationStatus)], // (verifying role, status)
    conditions: bool,
) -> RequirementStatus {
    use SignoffObligationStatus as S;
    if waived {
        return RequirementStatus::Waived;
    }
    if evidence.is_empty() {
        return RequirementStatus::Unverified;
    }
    if evidence.iter().any(|(_, s)| *s == S::Failed) {
        return RequirementStatus::Failed;
    }
    if evidence
        .iter()
        .any(|(_, s)| matches!(s, S::Unknown | S::Refused))
    {
        return RequirementStatus::Unknown;
    }
    let capped = evidence.iter().any(|(_, s)| *s != S::Proven)
        || !evidence.iter().any(|(verifying, _)| *verifying)
        || conditions;
    if capped {
        RequirementStatus::Conditional
    } else {
        RequirementStatus::Verified
    }
}

#[test]
fn own_status_matches_oracle_exhaustively() {
    use SignoffObligationStatus as S;
    let statuses = [
        S::Proven,
        S::Bounded,
        S::Assumed,
        S::Failed,
        S::Unknown,
        S::Refused,
    ];
    // 0, 1 and 2 evidence links, each verifying or
    // supporting, with and without a ledger condition,
    // with and without a waiver.
    let mut cases: Vec<Vec<(bool, S)>> = vec![Vec::new()];
    for verifying in [true, false] {
        for status in statuses {
            cases.push(vec![(verifying, status)]);
            for verifying2 in [true, false] {
                for status2 in statuses {
                    cases.push(vec![(verifying, status), (verifying2, status2)]);
                }
            }
        }
    }
    let mut checked = 0;
    for evidence in &cases {
        for conditions in [false, true] {
            for waived in [false, true] {
                let obligations: Vec<(String, S)> = evidence
                    .iter()
                    .enumerate()
                    .map(|(i, (_, s))| (format!("ob{i}"), *s))
                    .collect();
                let mut bundle = SignoffBundle::new("b");
                for (name, status) in &obligations {
                    bundle.add_obligation(SignoffObligation::new(name, "ic3", *status, "d"));
                }
                if conditions && !obligations.is_empty() {
                    bundle.add_ledger(SignoffLedgerEntry {
                        name: "fairness-en".to_string(),
                        kind: SignoffLedgerKind::Fairness,
                        owner: "ob0".to_string(),
                        status: SignoffLedgerStatus::Assumed,
                        detail: "grant eventually enabled".to_string(),
                        obligations: vec!["ob0".to_string()],
                    });
                }
                let links: Vec<EvidenceLink> = evidence
                    .iter()
                    .enumerate()
                    .map(|(i, (verifying, _))| {
                        if *verifying {
                            EvidenceLink::verifies(&format!("ob{i}"))
                        } else {
                            EvidenceLink::supports(&format!("ob{i}"))
                        }
                    })
                    .collect();
                let mut requirement = req("R1", &links);
                if waived {
                    requirement = requirement.waived("owner", "deferred to next release");
                }
                let mut set = RequirementSet::new("s");
                set.add(requirement);
                let trace = trace_requirements(&set, &bundle).expect("trace");
                let expected = oracle(waived, evidence, conditions && !evidence.is_empty());
                assert_eq!(
                    trace.row("R1").unwrap().status,
                    expected,
                    "evidence {evidence:?} conditions {conditions} waived {waived}"
                );
                checked += 1;
            }
        }
    }
    assert_eq!(checked, cases.len() * 4);
    assert!(checked > 600, "exhaustive grid too small: {checked}");
}

#[test]
fn decomposition_rollup_and_census() {
    use SignoffObligationStatus as S;
    let bundle = bundle_with(&[
        ("count-safety", S::Proven),
        ("grant-liveness", S::Bounded),
        ("fifo-order", S::Failed),
        ("orphan-proof", S::Proven),
    ]);
    let mut set = RequirementSet::new("counter");
    // Parent with verified + conditional children -> Conditional.
    set.add(req("REQ-1", &[]));
    set.add(req("REQ-1.1", &[EvidenceLink::verifies("count-safety")]).parent("REQ-1"));
    set.add(
        req("REQ-1.2", &[EvidenceLink::covers("grant-liveness")])
            .parent("REQ-1")
            .kind(RequirementKind::Performance),
    );
    // Parent with verified + unverified children -> Partial.
    set.add(req("REQ-2", &[]));
    set.add(req("REQ-2.1", &[EvidenceLink::verifies("count-safety")]).parent("REQ-2"));
    set.add(req("REQ-2.2", &[]).parent("REQ-2"));
    // Failed evidence dominates its parent.
    set.add(req("REQ-3", &[]));
    set.add(req("REQ-3.1", &[EvidenceLink::verifies("fifo-order")]).parent("REQ-3"));
    set.add(req("REQ-3.2", &[EvidenceLink::verifies("count-safety")]).parent("REQ-3"));
    // Waived parent waives the subtree; waived leaf.
    set.add(req("REQ-4", &[]).waived("arch", "legacy mode dropped"));
    set.add(req("REQ-4.1", &[]).parent("REQ-4"));
    set.add(req("REQ-5", &[]).waived("arch", "no customer"));
    // Parent with own failed evidence + verified child -> Failed.
    set.add(req("REQ-6", &[EvidenceLink::verifies("fifo-order")]));
    set.add(req("REQ-6.1", &[EvidenceLink::verifies("count-safety")]).parent("REQ-6"));
    // Nothing evidenced anywhere below -> Unverified.
    set.add(req("REQ-7", &[]));
    set.add(req("REQ-7.1", &[]).parent("REQ-7"));

    let trace = trace_requirements(&set, &bundle).expect("trace");
    let status = |id: &str| trace.row(id).unwrap().status;
    assert_eq!(status("REQ-1"), RequirementStatus::Conditional);
    assert_eq!(status("REQ-1.1"), RequirementStatus::Verified);
    assert_eq!(status("REQ-1.2"), RequirementStatus::Conditional);
    assert_eq!(status("REQ-2"), RequirementStatus::Partial);
    assert_eq!(status("REQ-2.2"), RequirementStatus::Unverified);
    assert_eq!(status("REQ-3"), RequirementStatus::Failed);
    assert_eq!(status("REQ-4"), RequirementStatus::Waived);
    assert_eq!(status("REQ-4.1"), RequirementStatus::Unverified);
    assert_eq!(status("REQ-5"), RequirementStatus::Waived);
    assert_eq!(status("REQ-6"), RequirementStatus::Failed);
    assert_eq!(status("REQ-7"), RequirementStatus::Unverified);
    // Decomposition order + depth.
    let order: Vec<&str> = trace.rows.iter().map(|r| r.id.as_str()).collect();
    assert_eq!(
        order,
        vec![
            "REQ-1", "REQ-1.1", "REQ-1.2", "REQ-2", "REQ-2.1", "REQ-2.2", "REQ-3", "REQ-3.1",
            "REQ-3.2", "REQ-4", "REQ-4.1", "REQ-5", "REQ-6", "REQ-6.1", "REQ-7", "REQ-7.1"
        ]
    );
    assert_eq!(trace.row("REQ-1.1").unwrap().depth, 1);
    assert_eq!(
        trace.row("REQ-1").unwrap().children,
        vec!["REQ-1.1", "REQ-1.2"]
    );
    // Orphan census exact; linked obligations are not orphans.
    assert_eq!(trace.orphan_obligations, vec!["orphan-proof"]);
    let census = trace.census();
    assert_eq!(census.requirements, 16);
    assert_eq!(census.failed, vec!["REQ-3", "REQ-3.1", "REQ-6"]);
    assert_eq!(census.partial, vec!["REQ-2"]);
    assert!(!trace.signoff_ready());
    assert!(!trace.fully_verified());
    // Render + JSON carry the matrix and the gaps.
    let render = trace.render();
    assert!(render.contains("REQ-1.1"), "{render}");
    assert!(
        render.contains("orphan obligations: orphan-proof"),
        "{render}"
    );
    let json = trace.to_json();
    assert!(json.contains("ratchet.requirement-trace/1"), "{json}");
    assert!(json.contains("\"signoff_ready\":false"), "{json}");
}

#[test]
fn clean_trace_and_signoff_fold() {
    use SignoffObligationStatus as S;
    let bundle = bundle_with(&[("count-safety", S::Proven), ("grant", S::Bounded)]);
    let mut set = RequirementSet::new("counter");
    set.add(req("REQ-1", &[EvidenceLink::verifies("count-safety")]));
    set.add(req("REQ-2", &[EvidenceLink::covers("grant")]));
    set.add(req("REQ-3", &[]).waived("arch", "deferred"));
    let trace = trace_requirements(&set, &bundle).expect("trace");
    assert!(trace.signoff_ready(), "{}", trace.summary());
    assert!(
        !trace.fully_verified(),
        "conditional+waived is not fully verified"
    );

    // Folding into a bundle: conditional -> Bounded,
    // waived -> Assumed + exclusion; bundle Conditional.
    let mut folded = bundle_with(&[("count-safety", S::Proven), ("grant", S::Bounded)]);
    trace.add_to_bundle(&mut folded);
    assert_eq!(folded.status(), SignoffStatus::Conditional);
    assert!(folded.signoff_ready());

    // A gap folded in blocks signoff by name.
    let mut gapped_set = RequirementSet::new("counter");
    gapped_set.add(req("REQ-9", &[]));
    let gapped = trace_requirements(&gapped_set, &bundle).expect("trace");
    assert!(!gapped.signoff_ready());
    let mut folded2 = bundle_with(&[("count-safety", S::Proven)]);
    gapped.add_to_bundle(&mut folded2);
    assert_eq!(folded2.status(), SignoffStatus::Blocked);
    assert_eq!(folded2.census().unknown, vec!["requirement:REQ-9"]);
}

#[test]
fn refusals_named() {
    use SignoffObligationStatus as S;
    let bundle = bundle_with(&[("count-safety", S::Proven)]);

    // Dangling evidence link.
    let mut set = RequirementSet::new("s");
    set.add(req("R1", &[EvidenceLink::verifies("ghost-proof")]));
    let errors = trace_requirements(&set, &bundle).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.contains("ghost-proof") && e.contains("dangling")),
        "{errors:?}"
    );

    // Unknown parent, parent cycle, duplicate link,
    // reasonless waiver: all named by validate.
    let mut set = RequirementSet::new("s");
    set.add(req("R1", &[]).parent("R-missing"));
    set.add(req("R2", &[]).parent("R3"));
    set.add(req("R3", &[]).parent("R2"));
    set.add(req(
        "R4",
        &[
            EvidenceLink::verifies("count-safety"),
            EvidenceLink::verifies("count-safety"),
        ],
    ));
    set.add(req("R5", &[]).waived("", ""));
    let errors = set.validate().unwrap_err();
    for needle in ["R-missing", "cycle", "twice", "waived without"] {
        assert!(
            errors.iter().any(|e| e.contains(needle)),
            "missing refusal {needle}: {errors:?}"
        );
    }

    // Duplicate id refuses at insertion.
    let mut set = RequirementSet::new("s");
    set.add(req("R1", &[]));
    let dup = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        set.add(req("R1", &[]));
    }));
    assert!(dup.is_err(), "duplicate requirement id must refuse");
}

#[test]
fn json_roundtrip_and_mutations() {
    let mut set = RequirementSet::new("counter \"quoted\" \\ set");
    set.add(
        Requirement::new(
            "REQ-1",
            "Count saturates",
            "count shall not exceed LIMIT\n(second line)",
            "spec §3.2",
        )
        .kind(RequirementKind::Safety)
        .evidence(&[
            EvidenceLink::verifies("count-safety"),
            EvidenceLink::supports("mutation-score"),
        ]),
    );
    set.add(
        req("REQ-1.1", &[])
            .parent("REQ-1")
            .waived("arch", "deferred"),
    );
    let json = set.to_json();
    let reloaded = RequirementSet::from_json(&json).expect("roundtrip");
    assert_eq!(reloaded.name, set.name);
    assert_eq!(reloaded.requirements, set.requirements);
    // Digest stable across the roundtrip, moves on text edit.
    assert_eq!(
        reloaded.requirements[0].digest(),
        set.requirements[0].digest()
    );
    let mut edited = set.requirements[0].clone();
    edited.text = "count shall not exceed LIMIT+1".to_string();
    assert_ne!(edited.digest(), set.requirements[0].digest());
    // Re-linking evidence does not move the digest.
    let mut relinked = set.requirements[0].clone();
    relinked.evidence.clear();
    assert_eq!(relinked.digest(), set.requirements[0].digest());

    for (mutated, needle) in [
        (
            json.replace("ratchet.requirements/1", "ratchet.requirements/2"),
            "schema",
        ),
        (json.replace("\"safety\"", "\"security\""), "kind"),
        (json.replace("\"verifies\"", "\"proves\""), "role"),
        (
            "{\"schema\":\"ratchet.requirements/1\"}".to_string(),
            "name",
        ),
        ("not json".to_string(), "JSON"),
        (format!("{json} trailing"), "trailing"),
    ] {
        let err = RequirementSet::from_json(&mutated).unwrap_err();
        assert!(err.contains(needle), "mutation {needle}: {err}");
    }
}

#[test]
fn impact_wiring_stales_exactly_linked() {
    use SignoffObligationStatus as S;
    let mut bundle = bundle_with(&[("count-safety", S::Proven), ("fifo-order", S::Proven)]);
    bundle.add_ledger(SignoffLedgerEntry {
        name: "reset-protocol".to_string(),
        kind: SignoffLedgerKind::Assumption,
        owner: "count-safety".to_string(),
        status: SignoffLedgerStatus::Assumed,
        detail: "reset held one cycle".to_string(),
        obligations: vec!["count-safety".to_string()],
    });
    let mut set = RequirementSet::new("counter");
    set.add(req("REQ-1", &[EvidenceLink::verifies("count-safety")]));
    set.add(req("REQ-2", &[EvidenceLink::verifies("fifo-order")]));

    // Compose with signoff extraction: requirement inputs
    // wire into the already-extracted obligations.
    let mut extracted = extract_signoff_impact(&bundle).expect("signoff extraction");
    set.wire_impact(&mut extracted).expect("wire");
    let mut manifest: RegressionManifest = extracted.into_manifest("nightly").expect("manifest");
    manifest.record_verdict("count-safety", "proven").unwrap();
    manifest.record_verdict("fifo-order", "proven").unwrap();

    // Edit REQ-1's text only: exactly count-safety stales.
    let mut edited = RequirementSet::new("counter");
    edited.add(
        Requirement::new("REQ-1", "title REQ-1", "text REQ-1 amended", "spec §1")
            .evidence(&[EvidenceLink::verifies("count-safety")]),
    );
    edited.add(req("REQ-2", &[EvidenceLink::verifies("fifo-order")]));
    let mut current = edited.impact_inputs();
    // Carry the non-requirement inputs forward unchanged.
    for input in manifest.inputs.clone() {
        if !input.name.starts_with("requirement:") {
            current.push(ImpactInput::new(&input.name, &input.digest));
        }
    }
    let selection = manifest.select(&current).expect("select");
    assert_eq!(selection.affected_names(), vec!["count-safety"]);
    assert_eq!(selection.carry_forward, vec!["fifo-order"]);

    // Standalone extraction agrees on wiring; dangling
    // link refuses by name.
    let standalone = set.extract_impact(&bundle).expect("standalone");
    let count = standalone
        .obligations
        .iter()
        .find(|o| o.name == "count-safety")
        .unwrap();
    assert_eq!(count.inputs, vec!["requirement:REQ-1"]);
    let mut dangling = RequirementSet::new("s");
    dangling.add(req("R1", &[EvidenceLink::verifies("ghost")]));
    let err = dangling.extract_impact(&bundle).unwrap_err();
    assert!(err.contains("ghost") && err.contains("dangling"), "{err}");
    // Wiring into an extraction without the obligation
    // refuses by name too.
    let mut empty = extract_signoff_impact(&bundle_with(&[])).unwrap_or_default();
    let err = set.wire_impact(&mut empty).unwrap_err();
    assert!(err.contains("count-safety"), "{err}");
}
