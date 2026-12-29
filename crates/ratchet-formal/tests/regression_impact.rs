//! Regression impact selection: exact partition of
//! obligations into affected (stale verdict, re-run) and
//! carry-forward under input changes.

use ratchet_formal::impact::{ImpactInput, ImpactObligation, RegressionManifest};
use ratchet_formal::signoff::{SignoffBundle, SignoffStatus};
use std::collections::BTreeSet;

fn manifest() -> RegressionManifest {
    let mut m = RegressionManifest::new("nightly");
    for (name, bytes) in [
        ("counter.rs", &b"counter v1"[..]),
        ("fifo.rs", &b"fifo v1"[..]),
        ("spec.md", &b"spec v1"[..]),
        ("solver.cfg", &b"z3+cvc5 60s"[..]),
    ] {
        m.add_input(ImpactInput::of_bytes(name, bytes));
    }
    m.add_obligation(ImpactObligation::new(
        "counter-safety",
        "ic3",
        &["counter.rs", "solver.cfg"],
    ));
    m.add_obligation(ImpactObligation::new(
        "fifo-safety",
        "ic3",
        &["fifo.rs", "solver.cfg"],
    ));
    m.add_obligation(
        ImpactObligation::new("top-compose", "compose", &["spec.md"])
            .depends_on(&["counter-safety", "fifo-safety"]),
    );
    m.add_obligation(ImpactObligation::new("spec-lint", "lint", &["spec.md"]));
    for name in ["counter-safety", "fifo-safety", "top-compose", "spec-lint"] {
        m.record_verdict(name, "proven").unwrap();
    }
    m
}

fn current(m: &RegressionManifest) -> Vec<ImpactInput> {
    m.inputs.clone()
}

#[test]
fn exact_partition_under_change() {
    let m = manifest();
    // No change: everything carries forward.
    let sel = m.select(&current(&m)).unwrap();
    assert!(sel.all_carry_forward(), "{}", sel.render());
    assert_eq!(sel.carry_forward.len(), 4);
    assert!(sel.stale_verdicts.is_empty());

    // counter.rs changes: counter-safety + its dependent
    // top-compose rerun; fifo/spec carry. Reasons name the
    // input and the dependency.
    let mut cur = current(&m);
    cur[0] = ImpactInput::of_bytes("counter.rs", b"counter v2");
    let sel = m.select(&cur).unwrap();
    assert_eq!(sel.changed_inputs, vec!["counter.rs"]);
    assert_eq!(sel.affected_names(), vec!["counter-safety", "top-compose"]);
    assert_eq!(sel.carry_forward, vec!["fifo-safety", "spec-lint"]);
    assert_eq!(sel.stale_verdicts, vec!["counter-safety", "top-compose"]);
    let top = &sel.affected[1];
    assert!(
        top.reasons.iter().any(|r| r.contains("counter.rs")),
        "{top:?}"
    );
    assert!(
        top.reasons
            .iter()
            .any(|r| r.contains("depends on affected obligation `counter-safety`")),
        "{top:?}"
    );

    // Solver config is an input like any other: changing it
    // stales every verdict discharged under it (transitively
    // top-compose), but not spec-lint.
    let mut cur = current(&m);
    cur[3] = ImpactInput::of_bytes("solver.cfg", b"z3+cvc5 120s");
    let sel = m.select(&cur).unwrap();
    assert_eq!(
        sel.affected_names(),
        vec!["counter-safety", "fifo-safety", "top-compose"]
    );
    assert_eq!(sel.carry_forward, vec!["spec-lint"]);
}

#[test]
fn exhaustive_change_subsets_match_closure_oracle() {
    // Every subset of inputs changed: affected set must be
    // exactly the obligations whose transitive closure
    // intersects the subset. Oracle computed independently
    // from the declared graph.
    let m = manifest();
    let closures: Vec<(&str, BTreeSet<&str>)> = vec![
        ("counter-safety", ["counter.rs", "solver.cfg"].into()),
        ("fifo-safety", ["fifo.rs", "solver.cfg"].into()),
        (
            "top-compose",
            ["counter.rs", "fifo.rs", "spec.md", "solver.cfg"].into(),
        ),
        ("spec-lint", ["spec.md"].into()),
    ];
    // input_closure agrees with the oracle closures.
    for (name, closure) in &closures {
        let got: BTreeSet<String> = m.input_closure(name).unwrap();
        let want: BTreeSet<String> = closure.iter().map(|s| s.to_string()).collect();
        assert_eq!(got, want, "{name}");
    }
    let names = ["counter.rs", "fifo.rs", "spec.md", "solver.cfg"];
    for mask in 0..16u32 {
        let changed: BTreeSet<&str> = names
            .iter()
            .enumerate()
            .filter(|(i, _)| mask & (1 << i) != 0)
            .map(|(_, n)| *n)
            .collect();
        let cur: Vec<ImpactInput> = m
            .inputs
            .iter()
            .map(|i| {
                if changed.contains(i.name.as_str()) {
                    ImpactInput::of_bytes(&i.name, b"changed")
                } else {
                    i.clone()
                }
            })
            .collect();
        let sel = m.select(&cur).unwrap();
        let want_affected: BTreeSet<&str> = closures
            .iter()
            .filter(|(_, c)| !c.is_disjoint(&changed))
            .map(|(n, _)| *n)
            .collect();
        let got_affected: BTreeSet<&str> = sel.affected_names().into_iter().collect();
        assert_eq!(got_affected, want_affected, "mask {mask:04b}");
        let want_carry: BTreeSet<&str> = closures
            .iter()
            .map(|(n, _)| *n)
            .filter(|n| !want_affected.contains(n))
            .collect();
        let got_carry: BTreeSet<&str> = sel.carry_forward.iter().map(|s| s.as_str()).collect();
        assert_eq!(got_carry, want_carry, "mask {mask:04b}");
        // Every affected obligation had a verdict, so all
        // are stale; none of the carry set is.
        assert_eq!(sel.stale_verdicts.len(), want_affected.len());
    }
}

#[test]
fn removed_added_and_unrecorded() {
    let m = manifest();
    // Removed input stales its dependents; added input is
    // reported and selects nothing.
    let mut cur: Vec<ImpactInput> = current(&m)
        .into_iter()
        .filter(|i| i.name != "fifo.rs")
        .collect();
    cur.push(ImpactInput::of_bytes("new.rs", b"new"));
    let sel = m.select(&cur).unwrap();
    assert_eq!(sel.removed_inputs, vec!["fifo.rs"]);
    assert_eq!(sel.added_inputs, vec!["new.rs"]);
    assert_eq!(sel.affected_names(), vec!["fifo-safety", "top-compose"]);
    assert!(
        sel.affected[0]
            .reasons
            .iter()
            .any(|r| r.contains("input `fifo.rs` removed")),
        "{:?}",
        sel.affected[0]
    );

    // No recorded verdict: affected even with zero change,
    // and not counted stale (there is no verdict to stale).
    let mut m2 = manifest();
    m2.verdicts.retain(|v| v.obligation != "spec-lint");
    let sel = m2.select(&current(&m2)).unwrap();
    assert_eq!(sel.affected_names(), vec!["spec-lint"]);
    assert!(sel.stale_verdicts.is_empty());
    assert!(sel.affected[0]
        .reasons
        .iter()
        .any(|r| r.contains("no recorded verdict")));

    // Mutation control: a verdict recorded under a forged /
    // drifted fingerprint is stale even when inputs are
    // byte-identical — selection does not trust the status
    // string.
    let mut m3 = manifest();
    m3.verdicts[0].fingerprint = "0".repeat(64);
    let sel = m3.select(&current(&m3)).unwrap();
    // The dependent built on the forged verdict stales too.
    assert_eq!(sel.affected_names(), vec!["counter-safety", "top-compose"]);
    assert_eq!(sel.stale_verdicts, vec!["counter-safety", "top-compose"]);
    assert!(sel.affected[0]
        .reasons
        .iter()
        .any(|r| r.contains("fingerprint stale")));
}

#[test]
fn json_roundtrip_and_advance() {
    let mut m = manifest();
    let json = m.to_json();
    assert!(json.contains("ratchet.regression-impact/1"), "{json}");
    let back = RegressionManifest::from_json(&json).unwrap();
    assert_eq!(back.name, m.name);
    assert_eq!(back.inputs, m.inputs);
    assert_eq!(back.obligations, m.obligations);
    assert_eq!(back.verdicts, m.verdicts);
    // Round-tripped manifest selects identically.
    let mut cur = current(&m);
    cur[1] = ImpactInput::of_bytes("fifo.rs", b"fifo v2");
    assert_eq!(back.select(&cur).unwrap(), m.select(&cur).unwrap());

    // Escaping: quotes/backslash/newline in names survive.
    let mut odd = RegressionManifest::new("odd \"name\" \\ \n");
    odd.add_input(ImpactInput::of_bytes("a\"b.rs", b"x"));
    odd.add_obligation(ImpactObligation::new("ob\t1", "ic3", &["a\"b.rs"]));
    odd.record_verdict("ob\t1", "proven").unwrap();
    let back = RegressionManifest::from_json(&odd.to_json()).unwrap();
    assert_eq!(back.name, odd.name);
    assert_eq!(back.obligations, odd.obligations);

    // Advance after re-discharge: new digests become the
    // baseline and selection is clean again.
    let mut cur = current(&m);
    cur[0] = ImpactInput::of_bytes("counter.rs", b"counter v2");
    let sel = m.select(&cur).unwrap();
    assert_eq!(sel.affected_names(), vec!["counter-safety", "top-compose"]);
    m.advance(&cur).unwrap();
    for name in ["counter-safety", "top-compose"] {
        m.record_verdict(name, "proven").unwrap();
    }
    assert!(m.select(&cur).unwrap().all_carry_forward());

    // Advance refuses to drop a still-referenced input.
    let cur: Vec<ImpactInput> = current(&m)
        .into_iter()
        .filter(|i| i.name != "spec.md")
        .collect();
    let err = m.advance(&cur).unwrap_err();
    assert!(err.contains("spec.md"), "{err}");
}

#[test]
fn refusals_are_named() {
    // Unknown input dependency.
    let mut m = RegressionManifest::new("bad");
    m.add_input(ImpactInput::of_bytes("a.rs", b"a"));
    m.add_obligation(ImpactObligation::new("o", "ic3", &["missing.rs"]));
    assert!(m.validate().unwrap_err().contains("missing.rs"));
    assert!(m.select(&current(&m)).unwrap_err().contains("missing.rs"));

    // Unknown obligation dependency and cycle.
    let mut m = RegressionManifest::new("bad2");
    m.add_input(ImpactInput::of_bytes("a.rs", b"a"));
    m.add_obligation(ImpactObligation::new("o", "ic3", &["a.rs"]).depends_on(&["ghost"]));
    assert!(m.validate().unwrap_err().contains("ghost"));
    let mut m = RegressionManifest::new("bad3");
    m.add_input(ImpactInput::of_bytes("a.rs", b"a"));
    m.add_obligation(ImpactObligation::new("x", "ic3", &["a.rs"]).depends_on(&["y"]));
    m.add_obligation(ImpactObligation::new("y", "ic3", &["a.rs"]).depends_on(&["x"]));
    assert!(m.validate().unwrap_err().contains("cycle"));

    // Duplicate current input.
    let m = manifest();
    let mut cur = current(&m);
    cur.push(cur[0].clone());
    assert!(m.select(&cur).unwrap_err().contains("duplicate current"));

    // JSON: wrong schema, unknown field, trailing junk.
    assert!(RegressionManifest::from_json(
        "{\"schema\":\"ratchet.other/1\",\"name\":\"x\",\"inputs\":[],\"obligations\":[],\"verdicts\":[]}"
    )
    .unwrap_err()
    .contains("unsupported schema"));
    let json = manifest().to_json().replace("\"name\"", "\"namex\"");
    assert!(RegressionManifest::from_json(&json).is_err());
    let json = format!("{} junk", manifest().to_json());
    assert!(RegressionManifest::from_json(&json)
        .unwrap_err()
        .contains("trailing"));
}

#[test]
fn signoff_blocks_on_stale() {
    let m = manifest();
    let mut cur = current(&m);
    cur[0] = ImpactInput::of_bytes("counter.rs", b"counter v2");
    let sel = m.select(&cur).unwrap();
    let mut bundle = SignoffBundle::new("release");
    bundle.add_impact_selection(&sel);
    assert_eq!(bundle.status(), SignoffStatus::Blocked);
    assert!(!bundle.signoff_ready());
    let census = bundle.census();
    assert_eq!(census.unknown.len(), 2);
    assert!(bundle.render().contains("counter-safety"));
    // Carry-forward is noted, not silently dropped.
    assert!(bundle
        .notes
        .iter()
        .any(|n| n.contains("carry forward") && n.contains("fifo-safety")));

    // Clean selection adds no blocking obligation.
    let sel = m.select(&current(&m)).unwrap();
    let mut bundle = SignoffBundle::new("release");
    bundle.add_impact_selection(&sel);
    assert!(bundle.census().unknown.is_empty());
}
