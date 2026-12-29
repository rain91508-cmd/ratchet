//! Unique-cause MC/DC independence coverage.
//! Differential: exhaustive pattern enumeration against an
//! independent oracle computing independence pairs from the
//! sampled pattern set. Mutations: condition outcomes both
//! seen without independence (the case condition coverage
//! cannot distinguish), a coupled condition that never
//! shows independence, a pair split across merged runs
//! counting exactly, and a decision in an untaken `ite`
//! arm recording nothing.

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

fn and2() -> TransitionSystem {
    ts_with_output(
        "mcdc-and2",
        &["a", "b"],
        Expr::and(vec![Expr::bool_var("a"), Expr::bool_var("b")]),
    )
}

#[test]
fn condition_outcomes_without_independence_do_not_hit_mcdc() {
    // Patterns (1,1) and (0,0): every operand outcome is
    // seen, but no operand independently flips the outcome.
    let mut cc = CodeCoverage::new(and2()).unwrap();
    cc.sample_trace(&[row(&[("a", 1), ("b", 1)]), row(&[("a", 0), ("b", 0)])])
        .unwrap();
    let report = cc.report();
    assert_eq!(report.category(CodeCoverageKind::Condition), (4, 4));
    assert_eq!(report.category(CodeCoverageKind::McDc), (0, 2));
    assert!(cc.mcdc_witnesses().is_empty());

    // Adding (0,1) shows op0 independence ((1,1) vs (0,1))
    // but not op1: (0,1) vs (0,0) keeps the outcome false.
    cc.sample_trace(&[row(&[("a", 0), ("b", 1)])]).unwrap();
    let report = cc.report();
    assert_eq!(report.category(CodeCoverageKind::McDc), (1, 2));
    let w = cc.mcdc_witnesses();
    assert_eq!(w.len(), 1);
    assert_eq!(w[0].point_id, "mcdc:output:out:root:op0");
    assert_eq!(w[0].operand, 0);
    assert_eq!(w[0].pattern_with_true, vec![true, true]);
    assert_eq!(w[0].pattern_with_false, vec![false, true]);

    // Adding (1,0) completes op1; repeats add no pair.
    cc.sample_trace(&[
        row(&[("a", 1), ("b", 0)]),
        row(&[("a", 1), ("b", 1)]),
        row(&[("a", 0), ("b", 1)]),
    ])
    .unwrap();
    let report = cc.report();
    assert_eq!(report.category(CodeCoverageKind::McDc), (2, 2));
    // op0 pairs: (1,1)-(0,1) only. op1 pairs: (1,1)-(1,0)
    // only; (0,1)-(0,0) does not flip the outcome.
    assert_eq!(report.point("mcdc:output:out:root:op0").unwrap().count, 1);
    assert_eq!(report.point("mcdc:output:out:root:op1").unwrap().count, 1);
    assert!(report.to_json().contains("\"mcdc\""));
    assert!(report.to_ucis_xml().contains("mcdc:output:out:root:op0"));
    assert!(report.render().contains("mcdc: 2/2"));
}

#[test]
fn exhaustive_oracle_and_or_implies_nested() {
    // Decision (a || b) && (c -> d): outer and at root,
    // or at root.0, implies at root.1. Every one of the 16
    // input patterns sampled; expected pair counts from an
    // independent oracle over each decision's pattern set.
    let output = Expr::and(vec![
        Expr::or(vec![Expr::bool_var("a"), Expr::bool_var("b")]),
        Expr::implies(Expr::bool_var("c"), Expr::bool_var("d")),
    ]);
    let mut cc =
        CodeCoverage::new(ts_with_output("mcdc-nested", &["a", "b", "c", "d"], output)).unwrap();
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

    // Oracle: pattern sets per decision, pair counts by
    // brute force over pattern pairs.
    let decisions: Vec<(&str, Vec<Vec<bool>>, fn(&[bool]) -> bool)> = vec![
        (
            "root",
            (0..16u128)
                .map(|v| {
                    vec![
                        (v & 1) != 0 || ((v >> 1) & 1) != 0,
                        ((v >> 2) & 1) == 0 || ((v >> 3) & 1) != 0,
                    ]
                })
                .collect(),
            |p| p.iter().all(|&x| x),
        ),
        (
            "root.0",
            (0..16u128)
                .map(|v| vec![(v & 1) != 0, ((v >> 1) & 1) != 0])
                .collect(),
            |p| p.iter().any(|&x| x),
        ),
        (
            "root.1",
            (0..16u128)
                .map(|v| vec![((v >> 2) & 1) != 0, ((v >> 3) & 1) != 0])
                .collect(),
            |p| !p[0] || p[1],
        ),
    ];
    for (path, patterns, outcome) in decisions {
        let set: BTreeSet<Vec<bool>> = patterns.into_iter().collect();
        for i in 0..2 {
            let mut pairs = 0u64;
            for p in &set {
                let mut q = p.clone();
                q[i] = !q[i];
                // Count each unordered pair once: only from
                // the pattern with operand i true.
                if p[i] && set.contains(&q) && outcome(p) != outcome(&q) {
                    pairs += 1;
                }
            }
            let id = format!("mcdc:output:out:{path}:op{i}");
            assert_eq!(
                report.point(&id).unwrap().count,
                pairs,
                "oracle mismatch at {id}"
            );
            assert!(pairs > 0, "{id} should show independence");
        }
    }
    assert_eq!(report.category(CodeCoverageKind::McDc), (6, 6));
    assert_eq!(cc.mcdc_witnesses().len(), 6);
}

#[test]
fn coupled_condition_and_untaken_arm_never_hit() {
    // a && !a: patterns are only (1,0) and (0,1); neither
    // operand can differ alone, so MC/DC stays uncovered
    // while condition outcomes close.
    let coupled = Expr::and(vec![Expr::bool_var("a"), Expr::bool_var("a").not()]);
    let mut cc = CodeCoverage::new(ts_with_output("mcdc-coupled", &["a"], coupled)).unwrap();
    cc.sample_trace(&[row(&[("a", 1)]), row(&[("a", 0)])])
        .unwrap();
    let report = cc.report();
    assert_eq!(report.category(CodeCoverageKind::Condition), (4, 4));
    assert_eq!(report.category(CodeCoverageKind::McDc), (0, 2));

    // Decision in the untaken ite arm records nothing.
    let gated = Expr::ite(
        Expr::bool_var("g"),
        Expr::and(vec![Expr::bool_var("a"), Expr::bool_var("b")]),
        Expr::Bool(false),
    );
    let mut cc = CodeCoverage::new(ts_with_output("mcdc-gated", &["g", "a", "b"], gated)).unwrap();
    cc.sample_trace(&[
        row(&[("g", 0), ("a", 1), ("b", 1)]),
        row(&[("g", 0), ("a", 0), ("b", 1)]),
    ])
    .unwrap();
    let report = cc.report();
    assert_eq!(report.category(CodeCoverageKind::McDc), (0, 2));
    assert_eq!(report.category(CodeCoverageKind::Condition), (0, 4));
}

#[test]
fn split_pair_across_merged_runs_counts_exactly() {
    let mut one = CodeCoverage::new(and2()).unwrap();
    one.sample_trace(&[row(&[("a", 1), ("b", 1)])]).unwrap();
    let mut two = CodeCoverage::new(and2()).unwrap();
    two.sample_trace(&[row(&[("a", 0), ("b", 1)])]).unwrap();
    let merged = merge_code_coverage_reports(&[one.report(), two.report()]).unwrap();
    // Pattern sets union on merge, so the split pair counts
    // exactly as in one collector.
    assert_eq!(merged.category(CodeCoverageKind::McDc), (1, 2));
    assert_eq!(merged.mcdc_witnesses().len(), 1);

    // The same two patterns in one collector do hit.
    let mut both = CodeCoverage::new(and2()).unwrap();
    both.sample_trace(&[row(&[("a", 1), ("b", 1)]), row(&[("a", 0), ("b", 1)])])
        .unwrap();
    assert_eq!(both.report().category(CodeCoverageKind::McDc), (1, 2));

    // Disabled collection records no pattern: enabling
    // afterwards needs both patterns sampled while enabled.
    let mut cc = CodeCoverage::new(and2()).unwrap().with_enabled(false);
    cc.sample_trace(&[row(&[("a", 1), ("b", 1)])]).unwrap();
    cc.set_enabled(true);
    cc.sample_trace(&[row(&[("a", 0), ("b", 1)])]).unwrap();
    assert_eq!(cc.report().category(CodeCoverageKind::McDc), (0, 2));
    cc.sample_trace(&[row(&[("a", 1), ("b", 1)])]).unwrap();
    assert_eq!(cc.report().category(CodeCoverageKind::McDc), (1, 2));
}
