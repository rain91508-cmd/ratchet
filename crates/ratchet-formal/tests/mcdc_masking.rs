//! Masking MC/DC independence coverage over maximal
//! boolean decision trees. Differential: exhaustive
//! pattern enumeration against an independent oracle
//! (outcome + boolean-difference decisiveness computed in
//! the test). Mutations: a coupled condition pair that
//! unique-cause cannot show, a differing-condition /
//! differing-outcome pair that is not decisive in either
//! evaluation (the naive rule would falsely hit), a pair
//! split across merged runs, malformed / mismatched
//! decision structures refusing on merge, and a decision
//! in an untaken `ite` arm recording nothing.

use ratchet_formal::code_coverage::{merge_code_coverage_reports, CodeCoverage, CodeCoverageKind};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::ts::{TransitionSystem, Var};
use std::collections::{BTreeMap, BTreeSet};

fn ts_with_output(name: &str, inputs: &[&str], output: Expr) -> TransitionSystem {
    TransitionSystem {
        name: name.into(),
        state: vec![],
        inputs: inputs
            .iter()
            .map(|n| Var {
                name: (*n).into(),
                sort: Sort::Bool,
            })
            .collect(),
        init: vec![],
        step: vec![],
        constraints: vec![],
        next_state: vec![],
        post_commit: vec![],
        outputs: vec![("out".into(), output)],
        leaves: BTreeMap::new(),
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    }
}

fn row(pairs: &[(&str, u128)]) -> BTreeMap<String, u128> {
    pairs.iter().map(|(n, v)| (n.to_string(), *v)).collect()
}

/// (x && b) || (y && e); sampled coupled with y = !x, so
/// x and y can never differ alone.
fn coupled() -> TransitionSystem {
    ts_with_output(
        "masking-coupled",
        &["x", "b", "y", "e"],
        Expr::or(vec![
            Expr::and(vec![Expr::bool_var("x"), Expr::bool_var("b")]),
            Expr::and(vec![Expr::bool_var("y"), Expr::bool_var("e")]),
        ]),
    )
}

fn coupled_outcome(p: &[bool]) -> bool {
    (p[0] && p[1]) || (p[2] && p[3])
}

/// Independent masking-pair oracle over a pattern set.
fn oracle_counts(
    patterns: &BTreeSet<Vec<bool>>,
    outcome: fn(&[bool]) -> bool,
) -> Vec<u64> {
    let width = patterns.first().map_or(0, |p| p.len());
    let decisive = |p: &[bool], i: usize| {
        let mut flipped = p.to_vec();
        flipped[i] = !flipped[i];
        outcome(p) != outcome(&flipped)
    };
    let mut counts = vec![0u64; width];
    let list: Vec<&Vec<bool>> = patterns.iter().collect();
    for (a, p) in list.iter().enumerate() {
        for q in &list[a + 1..] {
            for i in 0..width {
                if p[i] != q[i]
                    && outcome(p) != outcome(q)
                    && decisive(p, i)
                    && decisive(q, i)
                {
                    counts[i] += 1;
                }
            }
        }
    }
    counts
}

#[test]
fn coupled_conditions_show_masking_independence() {
    let mut cc = CodeCoverage::new(coupled()).unwrap();
    let rows: Vec<BTreeMap<String, u128>> = (0..8u128)
        .map(|v| {
            let x = v & 1;
            row(&[
                ("x", x),
                ("b", (v >> 1) & 1),
                ("y", 1 - x),
                ("e", (v >> 2) & 1),
            ])
        })
        .collect();
    cc.sample_trace(&rows).unwrap();
    let report = cc.report();
    assert_eq!(report.category(CodeCoverageKind::McDcMasking), (4, 4));

    // Oracle over the coupled pattern set, and the
    // atomic-level unique-cause counts for contrast: x
    // and y never differ alone, so unique-cause over the
    // same conditions is 0 for both while masking hits.
    let patterns: BTreeSet<Vec<bool>> = (0..8u128)
        .map(|v| {
            let x = (v & 1) != 0;
            vec![x, ((v >> 1) & 1) != 0, !x, ((v >> 2) & 1) != 0]
        })
        .collect();
    let expected = oracle_counts(&patterns, coupled_outcome);
    for i in 0..4 {
        let id = format!("mcdc-masking:output:out:root:cond{i}");
        assert_eq!(report.point(&id).unwrap().count, expected[i], "{id}");
        assert!(expected[i] > 0, "{id} should show masking independence");
        let unique = patterns
            .iter()
            .filter(|p| {
                let mut q = (*p).clone();
                q[i] = !q[i];
                p[i] && patterns.contains(&q) && coupled_outcome(p) != coupled_outcome(&q)
            })
            .count();
        if i == 0 || i == 2 {
            assert_eq!(unique, 0, "coupled cond{i} has no unique-cause pair");
        }
    }

    // The cond0 witness pair differs in the coupled cond2
    // as well -- exactly what masking permits.
    let witnesses = cc.mcdc_masking_witnesses();
    assert_eq!(witnesses.len(), 4);
    let w0 = witnesses
        .iter()
        .find(|w| w.point_id == "mcdc-masking:output:out:root:cond0")
        .unwrap();
    assert!(w0.pattern_with_true[0] && !w0.pattern_with_false[0]);
    assert_ne!(w0.pattern_with_true[2], w0.pattern_with_false[2]);
    assert_ne!(
        coupled_outcome(&w0.pattern_with_true),
        coupled_outcome(&w0.pattern_with_false)
    );
    assert_eq!(report.mcdc_masking_witnesses(), witnesses);

    let json = report.to_json();
    assert!(json.contains("\"mcdc-masking\""), "{json}");
    assert!(json.contains("or(and(c0,c1),and(c2,c3))"), "{json}");
    assert!(report
        .to_ucis_xml()
        .contains("mcdc-masking:output:out:root:cond0"));
    assert!(report.render().contains("mcdc-masking: 4/4"));
}

#[test]
fn exhaustive_oracle_two_decision_shapes() {
    // (a && b) || (c && d) and (a && !b) -> (c || d),
    // every input pattern sampled; pair counts from the
    // independent oracle.
    let shapes: Vec<(Expr, fn(&[bool]) -> bool)> = vec![
        (
            Expr::or(vec![
                Expr::and(vec![Expr::bool_var("a"), Expr::bool_var("b")]),
                Expr::and(vec![Expr::bool_var("c"), Expr::bool_var("d")]),
            ]),
            |p| (p[0] && p[1]) || (p[2] && p[3]),
        ),
        (
            Expr::implies(
                Expr::and(vec![Expr::bool_var("a"), Expr::bool_var("b").not()]),
                Expr::or(vec![Expr::bool_var("c"), Expr::bool_var("d")]),
            ),
            |p| !(p[0] && !p[1]) || p[2] || p[3],
        ),
    ];
    for (output, outcome) in shapes {
        let mut cc = CodeCoverage::new(ts_with_output(
            "masking-oracle",
            &["a", "b", "c", "d"],
            output,
        ))
        .unwrap();
        let rows: Vec<BTreeMap<String, u128>> = (0..16u128)
            .map(|v| {
                row(&[
                    ("a", v & 1),
                    ("b", (v >> 1) & 1),
                    ("c", (v >> 2) & 1),
                    ("d", (v >> 3) & 1),
                ])
            })
            .collect();
        cc.sample_trace(&rows).unwrap();
        let report = cc.report();
        let patterns: BTreeSet<Vec<bool>> = (0..16u128)
            .map(|v| {
                vec![
                    (v & 1) != 0,
                    ((v >> 1) & 1) != 0,
                    ((v >> 2) & 1) != 0,
                    ((v >> 3) & 1) != 0,
                ]
            })
            .collect();
        let expected = oracle_counts(&patterns, outcome);
        for i in 0..4 {
            let id = format!("mcdc-masking:output:out:root:cond{i}");
            assert_eq!(report.point(&id).unwrap().count, expected[i], "{id}");
            assert!(expected[i] > 0, "{id}");
        }
        assert_eq!(report.category(CodeCoverageKind::McDcMasking), (4, 4));
        // Every witness is a genuine masking pair under
        // the oracle, oriented true/false.
        let witnesses = report.mcdc_masking_witnesses();
        assert_eq!(witnesses.len(), 4);
        for w in &witnesses {
            let i = w.condition;
            assert!(w.pattern_with_true[i] && !w.pattern_with_false[i]);
            assert_ne!(
                outcome(&w.pattern_with_true),
                outcome(&w.pattern_with_false)
            );
            for p in [&w.pattern_with_true, &w.pattern_with_false] {
                let mut flipped = p.clone();
                flipped[i] = !flipped[i];
                assert_ne!(outcome(p), outcome(&flipped), "decisive in {p:?}");
            }
        }
    }
}

#[test]
fn non_decisive_difference_does_not_hit() {
    // (a && b) || c with (1,0,1) -> true and (0,0,0) ->
    // false: a and the outcome both differ, but a is
    // masked in both evaluations (c decides the first,
    // b blocks the second), so no masking pair for a.
    // The naive differ-and-flip rule would falsely hit.
    let output = Expr::or(vec![
        Expr::and(vec![Expr::bool_var("a"), Expr::bool_var("b")]),
        Expr::bool_var("c"),
    ]);
    let mut cc =
        CodeCoverage::new(ts_with_output("masking-naive", &["a", "b", "c"], output)).unwrap();
    cc.sample_trace(&[
        row(&[("a", 1), ("b", 0), ("c", 1)]),
        row(&[("a", 0), ("b", 0), ("c", 0)]),
    ])
    .unwrap();
    let report = cc.report();
    assert_eq!(
        report
            .point("mcdc-masking:output:out:root:cond0")
            .unwrap()
            .count,
        0
    );
    // c is decisive in both and does hit.
    assert_eq!(report.category(CodeCoverageKind::McDcMasking), (1, 3));
    let witnesses = cc.mcdc_masking_witnesses();
    assert_eq!(witnesses.len(), 1);
    assert_eq!(witnesses[0].condition, 2);

    // Flat and: (1,1) vs (0,0) shows no independence
    // under masking either -- neither condition is
    // decisive in the (0,0) evaluation.
    let mut cc = CodeCoverage::new(ts_with_output(
        "masking-and2",
        &["a", "b"],
        Expr::and(vec![Expr::bool_var("a"), Expr::bool_var("b")]),
    ))
    .unwrap();
    cc.sample_trace(&[row(&[("a", 1), ("b", 1)]), row(&[("a", 0), ("b", 0)])])
        .unwrap();
    assert_eq!(
        cc.report().category(CodeCoverageKind::McDcMasking),
        (0, 2)
    );
}

#[test]
fn split_pair_merges_and_structure_refusals() {
    // The coupled masking pair for x, split across runs.
    let mut one = CodeCoverage::new(coupled()).unwrap();
    one.sample_trace(&[row(&[("x", 1), ("b", 1), ("y", 0), ("e", 0)])])
        .unwrap();
    let mut two = CodeCoverage::new(coupled()).unwrap();
    two.sample_trace(&[row(&[("x", 0), ("b", 1), ("y", 1), ("e", 0)])])
        .unwrap();
    assert_eq!(
        one.report().category(CodeCoverageKind::McDcMasking),
        (0, 4)
    );
    let merged = merge_code_coverage_reports(&[one.report(), two.report()]).unwrap();
    assert_eq!(
        merged
            .point("mcdc-masking:output:out:root:cond0")
            .unwrap()
            .count,
        1
    );
    assert!(merged
        .mcdc_masking_witnesses()
        .iter()
        .any(|w| w.condition == 0));

    // Merged counts equal one collector sampling both.
    let mut both = CodeCoverage::new(coupled()).unwrap();
    both.sample_trace(&[
        row(&[("x", 1), ("b", 1), ("y", 0), ("e", 0)]),
        row(&[("x", 0), ("b", 1), ("y", 1), ("e", 0)]),
    ])
    .unwrap();
    for i in 0..4 {
        let id = format!("mcdc-masking:output:out:root:cond{i}");
        assert_eq!(
            merged.point(&id).unwrap().count,
            both.report().point(&id).unwrap().count,
            "{id}"
        );
    }

    // Structure mismatch between runs refuses by name.
    let mut tampered = two.report();
    tampered
        .mcdc_masking_patterns
        .get_mut("mcdc-masking:output:out:root")
        .unwrap()
        .structure = "or(and(c0,c1),and(c2,not(c3)))".into();
    let err = merge_code_coverage_reports(&[one.report(), tampered]).unwrap_err();
    assert!(format!("{err:?}").contains("structure mismatch"), "{err:?}");

    // Malformed structure refuses by name.
    let mut malformed = one.report();
    malformed
        .mcdc_masking_patterns
        .get_mut("mcdc-masking:output:out:root")
        .unwrap()
        .structure = "or(and(c0,c1)".into();
    let err = merge_code_coverage_reports(&[malformed]).unwrap_err();
    assert!(format!("{err:?}").contains("malformed structure"), "{err:?}");

    // Pattern width disagreeing with the structure
    // refuses by name.
    let mut narrow = one.report();
    narrow
        .mcdc_masking_patterns
        .get_mut("mcdc-masking:output:out:root")
        .unwrap()
        .patterns
        .push(vec![true]);
    let err = merge_code_coverage_reports(&[narrow]).unwrap_err();
    assert!(
        format!("{err:?}").contains("disagrees with its pattern width"),
        "{err:?}"
    );
}

#[test]
fn untaken_arm_disabled_and_nested_decision() {
    // Decision in the untaken ite arm records nothing.
    let gated = Expr::ite(
        Expr::bool_var("g"),
        Expr::or(vec![
            Expr::and(vec![Expr::bool_var("a"), Expr::bool_var("b")]),
            Expr::bool_var("c"),
        ]),
        Expr::Bool(false),
    );
    let mut cc =
        CodeCoverage::new(ts_with_output("masking-gated", &["g", "a", "b", "c"], gated)).unwrap();
    cc.sample_trace(&[
        row(&[("g", 0), ("a", 1), ("b", 1), ("c", 1)]),
        row(&[("g", 0), ("a", 0), ("b", 1), ("c", 0)]),
    ])
    .unwrap();
    let report = cc.report();
    assert_eq!(report.category(CodeCoverageKind::McDcMasking), (0, 3));
    assert!(report.mcdc_masking_patterns.is_empty());

    // Disabled collection records no pattern.
    let mut cc = CodeCoverage::new(coupled()).unwrap().with_enabled(false);
    cc.sample_trace(&[row(&[("x", 1), ("b", 1), ("y", 0), ("e", 0)])])
        .unwrap();
    cc.set_enabled(true);
    cc.sample_trace(&[row(&[("x", 0), ("b", 1), ("y", 1), ("e", 0)])])
        .unwrap();
    assert_eq!(
        cc.report()
            .point("mcdc-masking:output:out:root:cond0")
            .unwrap()
            .count,
        0
    );
    cc.sample_trace(&[row(&[("x", 1), ("b", 1), ("y", 0), ("e", 0)])])
        .unwrap();
    assert_eq!(
        cc.report()
            .point("mcdc-masking:output:out:root:cond0")
            .unwrap()
            .count,
        1
    );

    // A decision inside an atomic condition (ite arm) is
    // its own maximal tree: root and has conditions
    // [ite, d], the arm or has conditions [a, b].
    let nested = Expr::and(vec![
        Expr::ite(
            Expr::bool_var("g"),
            Expr::or(vec![Expr::bool_var("a"), Expr::bool_var("b")]),
            Expr::bool_var("c"),
        ),
        Expr::bool_var("d"),
    ]);
    let mut cc = CodeCoverage::new(ts_with_output(
        "masking-nested",
        &["g", "a", "b", "c", "d"],
        nested,
    ))
    .unwrap();
    cc.sample_trace(&[
        row(&[("g", 1), ("a", 1), ("b", 0), ("c", 0), ("d", 1)]),
        row(&[("g", 1), ("a", 0), ("b", 0), ("c", 0), ("d", 1)]),
    ])
    .unwrap();
    let report = cc.report();
    assert_eq!(report.category(CodeCoverageKind::McDcMasking).1, 4);
    assert!(
        report
            .point("mcdc-masking:output:out:root.0.1:cond0")
            .unwrap()
            .hit(),
        "inner or cond0 independence"
    );
}
