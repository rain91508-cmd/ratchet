//! Path coverage: per-site syntactic control-flow paths
//! through branching design expressions.
//! Differential: exhaustive input enumeration against a
//! hand oracle for path signatures and counts; a sample
//! set that closes branch coverage while leaving path
//! combinations unhit (the case branch coverage cannot
//! distinguish); an `ite` condition that is itself an
//! `ite`, whose contradictory paths census but never hit.
//! Mutations: per-site and total caps exclude by name
//! (never a partial census), raising the cap censuses,
//! disabling the category or collection counts nothing,
//! merge sums exactly, JSON/UCIS carry the points.

use ratchet_formal::code_coverage::{
    merge_code_coverage_reports, CodeCoverage, CodeCoverageKind, CodeCoverageOptions,
};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::ts::{SourceMap, SourceSpan, TransitionSystem, Var};
use std::collections::{BTreeMap, BTreeSet};

fn ts(outputs: Vec<(&str, Expr)>) -> TransitionSystem {
    TransitionSystem {
        name: "path-coverage-fixture".into(),
        state: vec![],
        inputs: ["en", "sel", "a", "b"]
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
        outputs: outputs
            .into_iter()
            .map(|(n, e)| (n.to_string(), e))
            .collect(),
        leaves: BTreeMap::new(),
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    }
}

/// out: nested if/else (4 paths). pair: two independent
/// `ite`s in one expression (4 combination paths).
/// plain: straight-line, no path points.
fn fixture() -> TransitionSystem {
    ts(vec![
        (
            "out",
            Expr::ite(
                Expr::bool_var("en"),
                Expr::ite(Expr::bool_var("sel"), Expr::bv(1, 3), Expr::bv(2, 3)),
                Expr::ite(Expr::bool_var("a"), Expr::bv(3, 3), Expr::bv(4, 3)),
            ),
        ),
        (
            "pair",
            Expr::Concat(
                Box::new(Expr::ite(
                    Expr::bool_var("a"),
                    Expr::bv(1, 1),
                    Expr::bv(0, 1),
                )),
                Box::new(Expr::ite(
                    Expr::bool_var("b"),
                    Expr::bv(1, 1),
                    Expr::bv(0, 1),
                )),
            ),
        ),
        ("plain", Expr::bool_var("en")),
    ])
}

fn row(en: u128, sel: u128, a: u128, b: u128) -> BTreeMap<String, u128> {
    BTreeMap::from([
        ("en".to_string(), en),
        ("sel".to_string(), sel),
        ("a".to_string(), a),
        ("b".to_string(), b),
    ])
}

fn arm(taken: bool) -> &'static str {
    if taken {
        "then"
    } else {
        "else"
    }
}

#[test]
fn census_and_exhaustive_differential() {
    let mut cc = CodeCoverage::new(fixture()).unwrap();
    let report = cc.report();
    // out 4 paths + pair 4 combination paths; plain none.
    assert_eq!(report.category(CodeCoverageKind::Path), (0, 8));
    assert_eq!(report.path_points("output:out").len(), 4);
    assert_eq!(report.path_points("output:pair").len(), 4);
    assert!(report.path_points("output:plain").is_empty());
    let ids: BTreeSet<&str> = report
        .points
        .iter()
        .filter(|p| p.kind == CodeCoverageKind::Path)
        .map(|p| p.id.as_str())
        .collect();
    assert!(ids.contains("path:output:out:root=then,root.1=else"));
    assert!(ids.contains("path:output:out:root=else,root.2=then"));
    assert!(ids.contains("path:output:pair:root.0=then,root.1=else"));

    // Exhaustive: all 16 input combinations, hand oracle
    // for the signature each row takes at each site.
    let rows: Vec<_> = (0..16u128)
        .map(|i| row(i & 1, (i >> 1) & 1, (i >> 2) & 1, (i >> 3) & 1))
        .collect();
    let mut expected: BTreeMap<String, u64> = BTreeMap::new();
    for r in &rows {
        let (en, sel, a, b) = (r["en"] != 0, r["sel"] != 0, r["a"] != 0, r["b"] != 0);
        let out_sig = if en {
            format!("root=then,root.1={}", arm(sel))
        } else {
            format!("root=else,root.2={}", arm(a))
        };
        *expected
            .entry(format!("path:output:out:{out_sig}"))
            .or_default() += 1;
        *expected
            .entry(format!(
                "path:output:pair:root.0={},root.1={}",
                arm(a),
                arm(b)
            ))
            .or_default() += 1;
    }
    cc.sample_trace(&rows).unwrap();
    let report = cc.report();
    assert_eq!(report.category(CodeCoverageKind::Path), (8, 8));
    for point in report
        .points
        .iter()
        .filter(|p| p.kind == CodeCoverageKind::Path)
    {
        assert_eq!(point.count, expected[&point.id], "count for {}", point.id);
    }
    assert!(report.uncovered_paths().is_empty());
    assert!(report.render().contains("path: 8/8"));
}

#[test]
fn branch_closed_but_path_open() {
    // Every branch arm is taken, but pair only ever sees
    // (a,b) = (1,1) and (0,0): the cross combinations are
    // path-uncovered while branch coverage is closed.
    let mut cc = CodeCoverage::new(fixture()).unwrap();
    cc.sample_trace(&[
        row(1, 1, 1, 1),
        row(1, 0, 0, 0),
        row(0, 0, 1, 1),
        row(0, 0, 0, 0),
    ])
    .unwrap();
    let report = cc.report();
    let (branch_hit, branch_total) = report.category(CodeCoverageKind::Branch);
    assert_eq!(branch_hit, branch_total, "branch closed");
    assert_eq!(report.category(CodeCoverageKind::Path), (6, 8));
    let uncovered: Vec<&str> = report
        .uncovered_paths()
        .iter()
        .map(|p| p.id.as_str())
        .collect();
    assert_eq!(
        uncovered,
        vec![
            "path:output:pair:root.0=then,root.1=else",
            "path:output:pair:root.0=else,root.1=then",
        ]
    );
}

#[test]
fn contradictory_paths_census_but_never_hit() {
    // The outer condition re-derives `a` through an
    // `ite`: root and root.0 always agree, so the two
    // contradictory
    // syntactic paths census and stay uncovered under
    // exhaustive sampling -- uncovered is unobserved,
    // never proven unreachable.
    let design = ts(vec![(
        "z",
        Expr::ite(
            Expr::ite(Expr::bool_var("a"), Expr::Bool(true), Expr::Bool(false)),
            Expr::bv(1, 3),
            Expr::bv(2, 3),
        ),
    )]);
    let mut cc = CodeCoverage::new(design).unwrap();
    assert_eq!(cc.report().category(CodeCoverageKind::Path), (0, 4));
    let rows: Vec<_> = (0..16u128)
        .map(|i| row(i & 1, (i >> 1) & 1, (i >> 2) & 1, (i >> 3) & 1))
        .collect();
    cc.sample_trace(&rows).unwrap();
    let report = cc.report();
    assert_eq!(report.category(CodeCoverageKind::Path), (2, 4));
    assert!(report
        .point("path:output:z:root=then,root.0=then")
        .unwrap()
        .hit());
    assert!(report
        .point("path:output:z:root=else,root.0=else")
        .unwrap()
        .hit());
    assert!(!report
        .point("path:output:z:root=then,root.0=else")
        .unwrap()
        .hit());
    assert!(!report
        .point("path:output:z:root=else,root.0=then")
        .unwrap()
        .hit());
}

/// Concat chain of `n` independent `ite`s: 2^n paths.
fn wide(n: usize) -> Expr {
    let mut expr = Expr::ite(Expr::bool_var("a"), Expr::bv(1, 1), Expr::bv(0, 1));
    for _ in 1..n {
        expr = Expr::Concat(
            Box::new(expr),
            Box::new(Expr::ite(
                Expr::bool_var("b"),
                Expr::bv(1, 1),
                Expr::bv(0, 1),
            )),
        );
    }
    expr
}

#[test]
fn caps_exclude_by_name_and_raise_censuses() {
    // 9 independent ites = 512 paths > default per-site
    // cap 256: excluded by name, no partial census, the
    // other site still censuses.
    let design = ts(vec![
        ("wide", wide(9)),
        (
            "small",
            Expr::ite(Expr::bool_var("en"), Expr::bv(1, 3), Expr::bv(2, 3)),
        ),
    ]);
    let mut cc = CodeCoverage::new(design.clone()).unwrap();
    let report = cc.report();
    assert_eq!(report.category(CodeCoverageKind::Path), (0, 2));
    assert!(report.path_points("output:wide").is_empty());
    assert!(
        report
            .excluded
            .iter()
            .any(|e| e.contains("path output:wide") && e.contains("path_max_per_site 256")),
        "{:?}",
        report.excluded
    );
    // Sampling the excluded site counts no path and does
    // not panic on the missing points.
    cc.sample_trace(&[row(1, 0, 1, 1)]).unwrap();
    assert_eq!(cc.report().category(CodeCoverageKind::Path), (1, 2));

    // Raising the cap censuses all 512.
    let cc = CodeCoverage::with_options(
        design,
        CodeCoverageOptions {
            path_max_per_site: 512,
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(cc.report().category(CodeCoverageKind::Path), (0, 514));
    assert_eq!(cc.report().path_points("output:wide").len(), 512);

    // Total cap: fixture out (4) fills it, pair (4) is
    // excluded by name in execution order.
    let cc = CodeCoverage::with_options(
        fixture(),
        CodeCoverageOptions {
            path_max_total: 4,
            ..Default::default()
        },
    )
    .unwrap();
    let report = cc.report();
    assert_eq!(report.category(CodeCoverageKind::Path), (0, 4));
    assert!(report.path_points("output:pair").is_empty());
    assert!(
        report
            .excluded
            .iter()
            .any(|e| e.contains("path output:pair") && e.contains("path_max_total 4")),
        "{:?}",
        report.excluded
    );

    // Category off: no points, no path exclusions.
    let cc = CodeCoverage::with_options(
        fixture(),
        CodeCoverageOptions {
            path_coverage: false,
            ..Default::default()
        },
    )
    .unwrap();
    let report = cc.report();
    assert_eq!(report.category(CodeCoverageKind::Path), (0, 0));
    assert!(!report.excluded.iter().any(|e| e.starts_with("path ")));

    // Invalid caps refuse by name.
    for options in [
        CodeCoverageOptions {
            path_max_per_site: 0,
            ..Default::default()
        },
        CodeCoverageOptions {
            path_max_per_site: 1_048_577,
            ..Default::default()
        },
        CodeCoverageOptions {
            path_max_total: 0,
            ..Default::default()
        },
        CodeCoverageOptions {
            path_max_total: 4_194_305,
            ..Default::default()
        },
    ] {
        let err = CodeCoverage::with_options(fixture(), options)
            .err()
            .unwrap();
        assert!(format!("{err}").contains("path_max"), "{err}");
    }
}

#[test]
fn merge_json_ucis_span_and_disable() {
    let mut a = CodeCoverage::new(fixture()).unwrap();
    a.sample_trace(&[row(1, 1, 1, 0), row(0, 0, 0, 1)]).unwrap();
    let mut b = CodeCoverage::new(fixture()).unwrap();
    b.sample_trace(&[row(1, 1, 1, 0)]).unwrap();
    let merged = merge_code_coverage_reports(&[a.report(), b.report()]).unwrap();
    let mut both = CodeCoverage::new(fixture()).unwrap();
    both.sample_trace(&[row(1, 1, 1, 0), row(0, 0, 0, 1)])
        .unwrap();
    both.sample_trace(&[row(1, 1, 1, 0)]).unwrap();
    assert_eq!(merged.points, both.report().points);
    assert_eq!(
        merged
            .point("path:output:out:root=then,root.1=then")
            .unwrap()
            .count,
        2
    );

    let json = merged.to_json();
    assert!(json.contains("\"path\":{\"hit\":"));
    assert!(json.contains("path:output:pair:root.0=then,root.1=else"));
    let xml = merged.to_ucis_xml();
    assert!(xml.contains("statementType=\"path\""), "{xml}");
    assert!(xml.contains("path:output:out:root=then,root.1=then"));
    ratchet_formal::validate_ucis_xml(&xml).unwrap();

    // Disabled collection counts no path.
    let mut dcc = CodeCoverage::new(fixture()).unwrap().with_enabled(false);
    dcc.sample_trace(&[row(1, 1, 1, 1)]).unwrap();
    assert_eq!(dcc.report().category(CodeCoverageKind::Path), (0, 8));

    // Path points carry the site source span.
    let span = SourceSpan {
        source: 0,
        start_line: 7,
        start_col: 5,
        end_line: 9,
        end_col: 6,
    };
    let map = SourceMap {
        source_names: vec!["fixture.rs".into()],
        step_spans: vec![],
        next_state_spans: vec![],
        output_spans: vec![Some(span), None, None],
    };
    let cc =
        CodeCoverage::with_source_map(fixture(), CodeCoverageOptions::default(), &map).unwrap();
    let report = cc.report();
    assert!(report
        .path_points("output:out")
        .iter()
        .all(|p| p.span == Some(span)));
    assert!(report
        .path_points("output:pair")
        .iter()
        .all(|p| p.span.is_none()));
}
