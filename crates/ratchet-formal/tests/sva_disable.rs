//! `disable iff` true async abort (2026-12-27): the
//! condition at any cycle from attempt start through the
//! deciding cycle aborts the attempt -- neither pass/fail
//! nor cover hit; after the decision it does not
//! retroactively abort. Differential gates: evaluator vs
//! SMT bad/hit formulas over every 5-cycle trace, monitor
//! bad/hit split, native SVA actual `disable iff`
//! (Verilator differential lives in native_sva.rs).
//! Mutation controls are the old semantics: attempt-cycle
//! implication fails the mid-attempt abort case, cover
//! `(c or p)` fails the aborted-cover case, and
//! window-abort fails the after-early-decision cases.
//! Implication bodies are gated too (2026-12-27 fix):
//! `a |-> ##1 b` spells the consequent as a concatenation
//! over the empty-`And` true sequence, whose SMT decided
//! pair once read decided-false, and a goto/non-consecutive
//! antecedent once kept the evaluator undecided until its
//! bound expired even when every match-end offset was
//! already resolved -- both made SMT bad/hit disagree with
//! the evaluator under disable.

use ratchet_formal::prop::{NamedProp, Prop, PropKind};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::sv::{emit_monitor, emit_native_sva, BoundClass, BoundLeaf, Timing};
use ratchet_formal::ts::TransitionSystem;
use std::collections::BTreeMap;

fn leaf(name: &str) -> Prop {
    Prop::leaf(name)
}

fn rows(spec: &[(u128, u128, u128)]) -> Vec<BTreeMap<String, u128>> {
    // (a, b, c) per cycle; c is the disable condition.
    spec.iter()
        .map(|(a, b, c)| {
            BTreeMap::from([
                ("a".to_string(), *a),
                ("b".to_string(), *b),
                ("c".to_string(), *c),
            ])
        })
        .collect()
}

fn disable(p: Prop) -> Prop {
    Prop::DisableIf(Box::new(leaf("c")), Box::new(p))
}

#[test]
fn disable_iff_evaluator_async_abort() {
    let delay2 = disable(Prop::Delay(2, Box::new(leaf("b"))));
    // Mid-attempt abort saves a failing attempt (old
    // attempt-cycle implication returned Some(false)).
    assert_eq!(
        delay2.eval(&rows(&[(0, 0, 0), (0, 0, 1), (0, 0, 0)]), 0),
        None,
        "c mid-attempt aborts"
    );
    // Abort at the deciding cycle itself wins.
    assert_eq!(
        delay2.eval(&rows(&[(0, 0, 0), (0, 0, 0), (0, 1, 1)]), 0),
        None,
        "c at deciding cycle aborts, no pass/cover hit"
    );
    // No abort: verdict stands.
    assert_eq!(
        delay2.eval(&rows(&[(0, 0, 0), (0, 0, 0), (0, 1, 0)]), 0),
        Some(true)
    );
    assert_eq!(
        delay2.eval(&rows(&[(0, 0, 0), (0, 0, 0), (0, 0, 0)]), 0),
        Some(false)
    );
    // Disable after an early pass does not retroactively
    // abort (window-abort mutation returns None here).
    let range = disable(Prop::DelayRange(1, 3, Box::new(leaf("b"))));
    assert_eq!(
        range.eval(
            &rows(&[(0, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, 0)]),
            0
        ),
        Some(true),
        "b at cycle 1 decided before c at cycle 2"
    );
    // Disable after an early failure does not save it.
    let early_fail = disable(Prop::And(vec![
        leaf("a"),
        Prop::Delay(2, Box::new(leaf("b"))),
    ]));
    assert_eq!(
        early_fail.eval(&rows(&[(0, 0, 0), (0, 0, 1), (0, 1, 0)]), 0),
        Some(false),
        "a false at cycle 0 decided before c at cycle 1"
    );
    // Liveness body: abort while pending, grant before
    // reset passes, reset on the grant cycle aborts.
    let live = disable(Prop::StrongEventually(Box::new(leaf("b"))));
    assert_eq!(
        live.eval(&rows(&[(0, 0, 0), (0, 0, 1), (0, 1, 0)]), 0),
        None
    );
    assert_eq!(
        live.eval(&rows(&[(0, 0, 0), (0, 1, 0), (0, 0, 1)]), 0),
        Some(true)
    );
    assert_eq!(
        live.eval(&rows(&[(0, 0, 0), (0, 1, 1)]), 0),
        None
    );
    // Implication body, sva! consequent shape:
    // `a |-> ##1 b` is Overlap(a, Concat(true, 1, 1, b)).
    let impl_concat = disable(Prop::Overlap(
        Box::new(leaf("a")),
        Box::new(Prop::Concat(
            Box::new(Prop::And(vec![])),
            1,
            Some(1),
            Box::new(leaf("b")),
        )),
    ));
    assert_eq!(
        impl_concat.eval(&rows(&[(1, 0, 0), (0, 1, 0), (0, 0, 1)]), 0),
        Some(true),
        "decided at cycle 1; c at cycle 2 does not abort"
    );
    assert_eq!(
        impl_concat.eval(&rows(&[(1, 0, 0), (0, 1, 1)]), 0),
        None,
        "c on the deciding cycle aborts"
    );
    assert_eq!(
        impl_concat.eval(&rows(&[(1, 0, 0), (0, 0, 0)]), 0),
        Some(false)
    );
    assert_eq!(
        impl_concat.eval(&rows(&[(0, 0, 0), (0, 0, 1)]), 0),
        Some(true),
        "vacuous at cycle 0; later c does not abort"
    );
    // Goto antecedent: every offset resolves before the
    // bound expires. a absent through cycle 2 makes the
    // count unreachable within bound 3, so the implication
    // decides true at cycle 2 -- c at 3 is too late, c at
    // 2 aborts. A matched antecedent with the consequent
    // true decides at the match end, cycle 1.
    let impl_goto = disable(Prop::Overlap(
        Box::new(Prop::Goto(Box::new(leaf("a")), 2, 3)),
        Box::new(leaf("b")),
    ));
    assert_eq!(
        impl_goto.eval(
            &rows(&[(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 1)]),
            0
        ),
        Some(true),
        "count unreachable by cycle 2; c at 3 does not abort"
    );
    assert_eq!(
        impl_goto.eval(&rows(&[(0, 0, 0), (0, 0, 0), (0, 0, 1)]), 0),
        None,
        "c on the early-decision cycle aborts"
    );
    assert_eq!(
        impl_goto.eval(&rows(&[(1, 0, 0), (1, 1, 0), (0, 0, 1)]), 0),
        Some(true),
        "matched and consequent true at cycle 1"
    );
    // Nested combinator: aborted is undecided under Not.
    let nested = Prop::Not(Box::new(delay2.clone()));
    assert_eq!(
        nested.eval(&rows(&[(0, 0, 0), (0, 0, 1), (0, 0, 0)]), 0),
        None
    );
    // Temporal disable condition refuses by name and
    // evaluates undecided, never silently.
    let bad_cond = Prop::DisableIf(
        Box::new(Prop::Delay(1, Box::new(leaf("c")))),
        Box::new(leaf("b")),
    );
    let e = bad_cond.breadth_error().unwrap();
    assert!(e.contains("disable iff condition is not a boolean"), "{e}");
    assert_eq!(bad_cond.eval(&rows(&[(0, 1, 0), (0, 1, 1)]), 0), None);
    // sva! surface parses to the same AST.
    let props = ratchet::sva! {
        census(reset, req, grant);
        resp: assert property (@(posedge clk) disable iff (reset) req |-> ##[1:4] grant);
        cov: cover property (@(posedge clk) disable iff (reset) ##2 grant);
    };
    assert_eq!(props.len(), 2);
    assert!(props[0].prop.contains_disable());
    assert!(props[1].prop.contains_disable());
    println!("disable iff evaluator async abort exact");
}

#[test]
fn disable_iff_smt_bad_hit_differential() {
    let ts = TransitionSystem {
        name: "disable_diff".into(),
        leaves: BTreeMap::from([
            ("a".to_string(), Expr::bool_var("a")),
            ("b".to_string(), Expr::bool_var("b")),
            ("c".to_string(), Expr::bool_var("c")),
        ]),
        ..Default::default()
    };
    let props: Vec<(&str, Prop)> = vec![
        ("delay2", disable(Prop::Delay(2, Box::new(leaf("b"))))),
        (
            "range",
            disable(Prop::DelayRange(1, 3, Box::new(leaf("b")))),
        ),
        (
            "early_fail",
            disable(Prop::And(vec![
                leaf("a"),
                Prop::Delay(2, Box::new(leaf("b"))),
            ])),
        ),
        (
            "not_disable",
            Prop::Not(Box::new(disable(Prop::Delay(2, Box::new(leaf("b")))))),
        ),
        (
            "and_disable",
            Prop::And(vec![
                disable(Prop::Delay(2, Box::new(leaf("b")))),
                Prop::Delay(1, Box::new(leaf("a"))),
            ]),
        ),
        (
            "overlap_disable",
            Prop::Overlap(
                Box::new(leaf("a")),
                Box::new(disable(Prop::Delay(2, Box::new(leaf("b"))))),
            ),
        ),
        ("goto", disable(Prop::Goto(Box::new(leaf("b")), 2, 3))),
        (
            "noncons",
            disable(Prop::NonConsecutive(Box::new(leaf("b")), 2, 3)),
        ),
        (
            "until",
            disable(Prop::Until(Box::new(leaf("a")), Box::new(leaf("b")), 3)),
        ),
        (
            "intersect",
            disable(Prop::Intersect(
                Box::new(Prop::Goto(Box::new(leaf("b")), 1, 3)),
                Box::new(Prop::Delay(2, Box::new(leaf("a")))),
            )),
        ),
        (
            "throughout",
            disable(Prop::Throughout(
                Box::new(leaf("a")),
                Box::new(Prop::Goto(Box::new(leaf("b")), 1, 3)),
            )),
        ),
        (
            "first_match",
            disable(Prop::FirstMatch(Box::new(Prop::DelayRange(
                1,
                3,
                Box::new(leaf("b")),
            )))),
        ),
        (
            "impl_concat_cons",
            disable(Prop::Overlap(
                Box::new(leaf("a")),
                Box::new(Prop::Concat(
                    Box::new(Prop::And(vec![])),
                    1,
                    Some(1),
                    Box::new(leaf("b")),
                )),
            )),
        ),
        (
            "impl_concat_range_cons",
            disable(Prop::Overlap(
                Box::new(leaf("a")),
                Box::new(Prop::Concat(
                    Box::new(Prop::And(vec![])),
                    1,
                    Some(2),
                    Box::new(leaf("b")),
                )),
            )),
        ),
        (
            "impl_goto_ant",
            disable(Prop::Overlap(
                Box::new(Prop::Goto(Box::new(leaf("a")), 2, 3)),
                Box::new(leaf("b")),
            )),
        ),
        (
            "impl_noncons_ant",
            disable(Prop::Overlap(
                Box::new(Prop::NonConsecutive(Box::new(leaf("a")), 2, 3)),
                Box::new(leaf("b")),
            )),
        ),
        (
            "followedby_goto",
            disable(Prop::FollowedBy(
                true,
                Box::new(Prop::Goto(Box::new(leaf("a")), 2, 3)),
                Box::new(leaf("b")),
            )),
        ),
        (
            "within",
            disable(Prop::Within(
                Box::new(Prop::Delay(1, Box::new(leaf("b")))),
                Box::new(Prop::DelayRange(0, 3, Box::new(leaf("a")))),
            )),
        ),
    ];
    // Every 5-cycle trace over (a, b, c): SMT bad is
    // exactly evaluator-false, SMT hit exactly
    // evaluator-true; aborted attempts are neither.
    let cycles = 5usize;
    for (name, prop) in &props {
        let bad = prop.compile_at(&ts, 0, cycles).unwrap().not();
        let hit = prop.compile_hit_at(&ts, 0, cycles).unwrap();
        let mut aborted = 0usize;
        for bits in 0..(1u32 << (3 * cycles)) {
            let mut trace = Vec::new();
            let mut env: BTreeMap<String, u128> = BTreeMap::new();
            for t in 0..cycles {
                let mut row = BTreeMap::new();
                for (i, leaf_name) in ["a", "b", "c"].iter().enumerate() {
                    let v = ((bits >> (3 * t + i)) & 1) as u128;
                    row.insert(leaf_name.to_string(), v);
                    env.insert(format!("{leaf_name}@{t}"), v);
                }
                trace.push(row);
            }
            let verdict = prop.eval(&trace, 0);
            if verdict.is_none() {
                aborted += 1;
            }
            assert_eq!(
                bad.eval(&env) != 0,
                verdict == Some(false),
                "{name} bad mismatch bits={bits:#x} verdict={verdict:?}"
            );
            assert_eq!(
                hit.eval(&env) != 0,
                verdict == Some(true),
                "{name} hit mismatch bits={bits:#x} verdict={verdict:?}"
            );
        }
        assert!(aborted > 0, "{name}: no aborted traces exercised");
        println!("disable SMT differential {name}: aborted {aborted} traces");
    }
    // Liveness body refuses SMT by name; native/evaluator
    // remain the routes.
    let live = disable(Prop::StrongEventually(Box::new(leaf("b"))));
    let e = live.compile_at(&ts, 0, 4).unwrap_err();
    assert!(e.contains("liveness"), "{e}");
}

fn binding(leaf_name: &str) -> BoundLeaf {
    BoundLeaf {
        leaf: leaf_name.to_string(),
        class: BoundClass::CalleeCalled,
        sort: Sort::Bv(1),
        width: 1,
        timing: Timing::Comb,
        expr: leaf_name.to_string(),
        init: 0,
        uninit: false,
    }
}

#[test]
fn disable_iff_monitor_and_native_forms() {
    let binds = vec![binding("a"), binding("b"), binding("c")];
    let named = |kind: PropKind, name: &str, prop: Prop| NamedProp {
        kind,
        name: Some(name.to_string()),
        prop,
        form: ratchet_formal::prop::StmtForm::Property,
        action: None,
    };
    // Monitor: bad/hit split on the decided pair, not
    // hit = holds (aborted would hit under holds form).
    let cover = named(
        PropKind::Cover,
        "cov_disable",
        disable(Prop::Delay(2, Box::new(leaf("b")))),
    );
    let mon = emit_monitor("mon_disable", &cover, &binds).unwrap();
    assert!(mon.sv.contains("assign bad = attempt_valid &&"), "{}", mon.sv);
    assert!(mon.sv.contains("assign hit = attempt_valid &&"), "{}", mon.sv);
    assert!(
        !mon.sv.contains("assign hit = attempt_valid && holds;"),
        "{}",
        mon.sv
    );
    assert_eq!(mon.window, 2);
    // Native: actual disable iff merged with rst guard;
    // cover hit does not fire on the abort condition.
    let chk = emit_native_sva("chk_disable", &cover, &binds).unwrap();
    assert!(
        chk.sv.contains("cover property (@(posedge clk) disable iff (rst || ("),
        "{}",
        chk.sv
    );
    assert!(chk.sv.contains("leaf_c"), "{}", chk.sv);
    assert!(chk.property.contains("##2"), "{}", chk.property);
    // Liveness body spells native disable iff too.
    let live = named(
        PropKind::Assert,
        "live_disable",
        disable(Prop::StrongEventually(Box::new(leaf("b")))),
    );
    let chk = emit_native_sva("chk_live", &live, &binds).unwrap();
    assert!(chk.sv.contains("disable iff (rst || ("), "{}", chk.sv);
    assert!(chk.property.contains("s_eventually"), "{}", chk.property);
    assert!(chk.liveness);
    // Nested disable: monitor supports, native refuses
    // by name.
    let nested = named(
        PropKind::Assert,
        "nested_disable",
        Prop::And(vec![
            disable(Prop::Delay(2, Box::new(leaf("b")))),
            leaf("a"),
        ]),
    );
    assert!(emit_monitor("mon_nested", &nested, &binds).is_ok());
    let e = emit_native_sva("chk_nested", &nested, &binds)
        .err()
        .unwrap();
    assert!(e.contains("nested disable iff"), "{e}");
    // Deciding-cycle expansion body under disable:
    // monitor exact, native refuses by name.
    let goto_body = named(
        PropKind::Assert,
        "goto_disable",
        disable(Prop::Goto(Box::new(leaf("b")), 2, 3)),
    );
    assert!(emit_monitor("mon_goto", &goto_body, &binds).is_ok());
    let e = emit_native_sva("chk_goto", &goto_body, &binds)
        .err()
        .unwrap();
    assert!(e.contains("deciding-cycle expansion"), "{e}");
    // Temporal condition refuses on every route by name.
    let bad_cond = named(
        PropKind::Assert,
        "bad_cond",
        Prop::DisableIf(
            Box::new(Prop::Delay(1, Box::new(leaf("c")))),
            Box::new(leaf("b")),
        ),
    );
    let e = emit_monitor("mon_bad", &bad_cond, &binds).err().unwrap();
    assert!(e.contains("disable iff condition"), "{e}");
    let e = emit_native_sva("chk_bad", &bad_cond, &binds)
        .err()
        .unwrap();
    assert!(e.contains("disable iff condition"), "{e}");
    println!("disable iff monitor/native forms as expected");
}
