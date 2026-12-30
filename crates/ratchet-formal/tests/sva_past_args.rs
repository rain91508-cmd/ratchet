//! SVA $past arguments + $sampled (2026-12-27):
//! `$past(expr[, n[, enable[, @(posedge clk)]]])`,
//! `$sampled(expr)`, sampled-value clock argument
//! (IEEE 1800 16.9.3).
//!
//! Depth n is fixed history (nested Past /
//! PropExpr::Past), n=0 is $sampled. The enable
//! (gating) expression counts only ticks where it was
//! true, strictly before the evaluation cycle. SMT
//! compilation over a finite unroll is exact (search
//! over pre-attempt unroll cycles; insufficient
//! enabled ticks or an undecided enable in the scan
//! is undecided, matching the evaluator); monitor
//! RTL is exact enabled-sample shift-register state
//! (2026-12-29), Verilator-differential-verified
//! against the evaluator below.
//! Verilator 5.055
//! rejects the enable argument (checked: "Unsupported:
//! $past expr2 argument"), so native enable text is
//! for external formal tools; depth/$sampled/clock
//! forms are Verilator-differential-verified.
//! $sampled is the identity in the cycle model
//! (census leaves are sampled at the tick).
//!
//! Differential: evaluator directed + mutations
//! (enable ignored, current-tick enable counted,
//! depth off-by-one, $sampled=$past), SMT exhaustive
//! concrete differential over every a/en trace
//! (boolean/arithmetic/negated/implication/sequence
//! forms) + pair-required solver legs, monitor
//! Verilator exact cycles for the enable forms,
//! native Verilator exact cycles for depth/$sampled.

use ratchet_formal::prop::{NamedProp, Prop, PropExpr, PropKind};
use ratchet_formal::smt::{check_both, Expr, Query, Sort};
use ratchet_formal::sv::{
    emit_monitor, emit_native_sva, run_tool, tool_gate, BoundClass, BoundLeaf,
    Timing,
};
use ratchet_formal::ts::TransitionSystem;
use ratchet_formal::solver_gate;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::time::Duration;

fn leaf(name: &str) -> Prop {
    Prop::leaf(name)
}

/// en:    1  0  1  0  1  0  0  1  0  1
/// a:     1  0  0  1  0  1  0  0  1  0
/// count: 10 20 30 40 50 60 70 80 90 100
fn trace() -> Vec<BTreeMap<String, u128>> {
    let en = [1, 0, 1, 0, 1, 0, 0, 1, 0, 1];
    let a = [1, 0, 0, 1, 0, 1, 0, 0, 1, 0];
    (0..10)
        .map(|t| {
            BTreeMap::from([
                ("en".to_string(), en[t]),
                ("a".to_string(), a[t]),
                ("count".to_string(), (t as u128 + 1) * 10),
            ])
        })
        .collect()
}

fn at(p: &Prop, rows: &[BTreeMap<String, u128>]) -> Vec<Option<bool>> {
    (0..rows.len()).map(|t| p.eval(rows, t)).collect()
}

#[test]
fn past_args_evaluator_exact() {
    let rows = trace();
    // Fixed depth 2: undecided before cycle 2.
    assert_eq!(
        at(&Prop::past_n(leaf("a"), 2), &rows),
        vec![
            None,
            None,
            Some(true),
            Some(false),
            Some(false),
            Some(true),
            Some(false),
            Some(true),
            Some(false),
            Some(false),
        ]
    );
    // Depth 0 = $sampled = identity, decided cycle 0.
    assert_eq!(at(&Prop::past_n(leaf("a"), 0), &rows), at(&leaf("a"), &rows));
    assert_eq!(at(&Prop::sampled(leaf("a")), &rows), at(&leaf("a"), &rows));
    // Mutation: $sampled as $past differs at cycle 1.
    assert_eq!(Prop::sampled(leaf("a")).eval(&rows, 1), Some(false));
    assert_eq!(Prop::past_n(leaf("a"), 1).eval(&rows, 1), Some(true));

    // Enable: n-th enabled tick strictly before t.
    // Enabled ticks: 0(a=1), 2(a=0), 4(a=0), 7(a=0), 9.
    assert_eq!(
        at(&Prop::past_enabled(leaf("a"), 1, leaf("en")), &rows),
        vec![
            None,
            Some(true),
            Some(true), // current en tick not counted
            Some(false),
            Some(false),
            Some(false),
            Some(false),
            Some(false),
            Some(false),
            Some(false),
        ]
    );
    assert_eq!(
        at(&Prop::past_enabled(leaf("a"), 2, leaf("en")), &rows),
        vec![
            None,
            None,
            None,
            Some(true), // enabled ticks 2, 0 -> a@0
            Some(true),
            Some(false), // enabled ticks 4, 2 -> a@2
            Some(false),
            Some(false),
            Some(false), // enabled ticks 7, 4 -> a@4
            Some(false),
        ]
    );
    // Mutation controls: enable ignored ($past(a,1) at
    // t=2 is a@1=false, enabled form true; $past(a,2)
    // at t=5 is a@3=true, enabled form false).
    assert_eq!(Prop::past_n(leaf("a"), 1).eval(&rows, 2), Some(false));
    assert_eq!(Prop::past_n(leaf("a"), 2).eval(&rows, 5), Some(true));

    // Arithmetic enabled past: at t=3 the enabled
    // ticks are 2 (count 30) and 0 (count 10).
    let arith = |lhs: PropExpr, v: i128| Prop::ArithCmp {
        lhs,
        op: "==",
        rhs: PropExpr::Const(v),
    };
    let en2 = PropExpr::PastEnabled(
        Box::new(PropExpr::Leaf("count".into())),
        2,
        Box::new(leaf("en")),
    );
    assert_eq!(arith(en2.clone(), 10).eval(&rows, 3), Some(true));
    assert_eq!(arith(en2, 30).eval(&rows, 3), Some(false));
    // Fixed-depth arithmetic past at t=3 is count@1=20.
    let fixed = PropExpr::Past(Box::new(PropExpr::Leaf("count".into())), 2);
    assert_eq!(arith(fixed, 20).eval(&rows, 3), Some(true));
    println!("past args evaluator exact");
}

#[test]
fn past_args_surface_and_refusals() {
    let props = ratchet::sva! {
        census(a, en, count);
        d2: assert property (@(posedge clk) $past(a, 2));
        d0: assert property (@(posedge clk) $past(a, 0));
        en1: assert property (@(posedge clk) $past(a, , en));
        enc: assert property (@(posedge clk) $past(a, 1, en, @(posedge clk)));
        smp: assert property (@(posedge clk) $sampled(a));
        arith: assert property (@(posedge clk) $past(count, 2) == 30);
        arith_en: assert property (@(posedge clk) $past(count, 1, en) == 10);
        arith_smp: assert property (@(posedge clk) $sampled(count) == 30);
        rose_clk: assert property (@(posedge clk) $rose(a, @(posedge clk)));
        arith_clk: assert property (@(posedge clk) $past(count, 1, en, @(posedge clk)) == 10);
        dconst: assert property (@(posedge clk) $past(a, 1 + 1));
        onehot_clk: assert property (@(posedge clk) $onehot(count, @(posedge clk)));
    };
    assert_eq!(props.len(), 12);
    assert_eq!(props[0].prop, Prop::past_n(leaf("a"), 2));
    assert_eq!(props[1].prop, leaf("a"));
    assert_eq!(props[2].prop, Prop::past_enabled(leaf("a"), 1, leaf("en")));
    assert_eq!(props[3].prop, Prop::past_enabled(leaf("a"), 1, leaf("en")));
    assert_eq!(props[4].prop, leaf("a"));
    assert_eq!(
        props[5].prop,
        Prop::ArithCmp {
            lhs: PropExpr::Past(Box::new(PropExpr::Leaf("count".into())), 2),
            op: "==",
            rhs: PropExpr::Const(30),
        }
    );
    assert_eq!(
        props[6].prop,
        Prop::ArithCmp {
            lhs: PropExpr::PastEnabled(
                Box::new(PropExpr::Leaf("count".into())),
                1,
                Box::new(leaf("en")),
            ),
            op: "==",
            rhs: PropExpr::Const(10),
        }
    );
    assert_eq!(
        props[7].prop,
        Prop::ArithCmp {
            lhs: PropExpr::Leaf("count".into()),
            op: "==",
            rhs: PropExpr::Const(30),
        }
    );
    assert_eq!(props[8].prop, Prop::rose("a"));
    assert_eq!(props[9].prop, props[6].prop);
    assert_eq!(props[10].prop, Prop::past_n(leaf("a"), 2));
    assert_eq!(props[11].prop, Prop::onehot("count"));

    for (text, needle) in [
        (
            "census(a); assert property (@(posedge clk) $past(a, -1));",
            "depth outside 0..=128",
        ),
        (
            "census(a); assert property (@(posedge clk) $past(a, 129));",
            "depth outside 0..=128",
        ),
        (
            "census(a); assert property (@(posedge clk) $past(a, a));",
            "not a constant expression",
        ),
        (
            "census(a, en); assert property (@(posedge clk) $past(a, 1, en, @(negedge clk)));",
            "clock argument is not @(posedge clk)",
        ),
        (
            "census(a, en); assert property (@(posedge clk) $past(a, 1, en, @(posedge clk), a));",
            "too many arguments",
        ),
        (
            "census(a); assert property (@(posedge clk) $sampled(a, @(posedge clk)));",
            "$sampled(expr, ..) extra argument",
        ),
        (
            "census(a); assert property (@(posedge clk) $rose(a, @(negedge clk)));",
            "clock argument is not @(posedge clk)",
        ),
        (
            "census(a); assert property (@(posedge clk) $onehot(a, @(negedge clk)));",
            "clock argument is not @(posedge clk)",
        ),
        (
            "census(a); assert property (@(posedge clk) $countones(a, @(posedge clk)) == 1);",
            "extra argument",
        ),
        (
            "census(a); assert property (@(posedge clk) $past());",
            "with no argument",
        ),
    ] {
        let err = ratchet_derive::expand_sva(text.parse().unwrap())
            .expect_err(text);
        assert!(err.to_string().contains(needle), "{text}: {err}");
    }
    println!("past args surface exact; refusals named");
}

fn past_ts() -> TransitionSystem {
    let mut leaves = BTreeMap::new();
    leaves.insert("a".to_string(), Expr::bool_var("a"));
    leaves.insert("en".to_string(), Expr::bool_var("en"));
    leaves.insert("count".to_string(), Expr::bv_var("count", 8));
    TransitionSystem {
        name: "past_args".into(),
        leaves,
        ..Default::default()
    }
}

#[test]
fn past_args_smt_differential() {
    if !solver_gate("past_args_smt_differential") {
        return;
    }
    let ts = past_ts();
    // (prop, attempt t, assignments, expected)
    let cases: Vec<(Prop, usize, Vec<(&str, Expr)>, bool)> = vec![
        // $past(a, 2) at t=3 reads a@1.
        (
            Prop::past_n(leaf("a"), 2),
            3,
            vec![("a@1", Expr::Bool(true))],
            true,
        ),
        (
            Prop::past_n(leaf("a"), 2),
            3,
            vec![("a@1", Expr::Bool(false)), ("a@2", Expr::Bool(true))],
            false,
        ),
        // $sampled(a) at t=3 reads a@3.
        (Prop::sampled(leaf("a")), 3, vec![("a@3", Expr::Bool(true))], true),
        (
            Prop::sampled(leaf("a")),
            3,
            vec![("a@3", Expr::Bool(false)), ("a@2", Expr::Bool(true))],
            false,
        ),
        // $past(count, 2) == 30 at t=4 reads count@2.
        (
            Prop::ArithCmp {
                lhs: PropExpr::Past(
                    Box::new(PropExpr::Leaf("count".into())),
                    2,
                ),
                op: "==",
                rhs: PropExpr::Const(30),
            },
            4,
            vec![("count@2", Expr::bv(30, 8)), ("count@4", Expr::bv(50, 8))],
            true,
        ),
    ];
    for (prop, t, assigns, expected) in &cases {
        let compiled = prop.compile_at(&ts, *t, 8).unwrap();
        let mut q = Query::new();
        for (name, val) in assigns {
            let sort = val.sort();
            q.assert(Expr::eq(Expr::var(*name, sort), val.clone()));
        }
        q.assert(if *expected {
            compiled.not()
        } else {
            compiled
        });
        let (z, c) = check_both(&q);
        assert!(
            z.is_unsat() && c.is_unsat(),
            "{prop:?} t={t} expected {expected}: z3 unsat={} cvc5 unsat={}",
            z.is_unsat(),
            c.is_unsat()
        );
    }
    println!("past args SMT differential pair-required UNSAT x{}", cases.len());

    // Enable form, pair-required: at t=4 with enabled
    // ticks 3 (a=0) and 1 (a=1) before it, the 1st
    // enabled tick reads a@3 and the 2nd reads a@1;
    // the current tick's enable never counts.
    let en_cases: Vec<(Prop, Vec<(&str, Expr)>, bool)> = vec![
        (
            Prop::past_enabled(leaf("a"), 1, leaf("en")),
            vec![
                ("en@1", Expr::Bool(true)),
                ("en@2", Expr::Bool(false)),
                ("en@3", Expr::Bool(true)),
                ("en@4", Expr::Bool(true)),
                ("a@3", Expr::Bool(false)),
                ("a@4", Expr::Bool(true)),
            ],
            false,
        ),
        (
            Prop::past_enabled(leaf("a"), 2, leaf("en")),
            vec![
                ("en@1", Expr::Bool(true)),
                ("en@2", Expr::Bool(false)),
                ("en@3", Expr::Bool(true)),
                ("a@1", Expr::Bool(true)),
                ("a@3", Expr::Bool(false)),
            ],
            true,
        ),
        // Arithmetic: selected count is count@1.
        (
            Prop::ArithCmp {
                lhs: PropExpr::PastEnabled(
                    Box::new(PropExpr::Leaf("count".into())),
                    2,
                    Box::new(leaf("en")),
                ),
                op: "==",
                rhs: PropExpr::Const(20),
            },
            vec![
                ("en@1", Expr::Bool(true)),
                ("en@2", Expr::Bool(false)),
                ("en@3", Expr::Bool(true)),
                ("count@1", Expr::bv(20, 8)),
                ("count@3", Expr::bv(40, 8)),
            ],
            true,
        ),
    ];
    for (prop, assigns, expected) in &en_cases {
        let hit = prop.compile_hit_at(&ts, 4, 8).unwrap();
        let at = prop.compile_at(&ts, 4, 8).unwrap();
        for (compiled, want) in [(hit, *expected), (at, *expected)] {
            let mut q = Query::new();
            for (name, val) in assigns {
                let sort = val.sort();
                q.assert(Expr::eq(
                    Expr::var(*name, sort),
                    val.clone(),
                ));
            }
            q.assert(if want {
                compiled.not()
            } else {
                compiled
            });
            let (z, c) = check_both(&q);
            assert!(
                z.is_unsat() && c.is_unsat(),
                "{prop:?} expected {expected}: z3 unsat={} cvc5 unsat={}",
                z.is_unsat(),
                c.is_unsat()
            );
        }
    }
    // Insufficient enabled history is undecided, never
    // a fail: hit is false, compile_at (not-false) is
    // true, under every assignment with en tied low.
    let prop = Prop::past_enabled(leaf("a"), 1, leaf("en"));
    for (compiled, want) in [
        (prop.compile_hit_at(&ts, 4, 8).unwrap(), false),
        (prop.compile_at(&ts, 4, 8).unwrap(), true),
        (
            Prop::Not(Box::new(prop.clone()))
                .compile_at(&ts, 4, 8)
                .unwrap(),
            true,
        ),
    ] {
        let mut q = Query::new();
        for k in 0..4 {
            q.assert(
                Expr::var(format!("en@{k}"), Sort::Bool).not(),
            );
        }
        q.assert(if want {
            compiled.not()
        } else {
            compiled
        });
        let (z, c) = check_both(&q);
        assert!(z.is_unsat() && c.is_unsat(), "undecided leg");
    }
    // History search width cap refuses by name.
    let e = prop.compile_at(&ts, 129, 200).unwrap_err();
    assert!(e.contains("cap 128"), "{e}");
    println!("past enable SMT pair-required exact");
}

/// Exhaustive SMT-vs-evaluator differential: every
/// a/en trace of 6 cycles (count fixed per cycle),
/// every attempt cycle, boolean/arithmetic/negated/
/// implication/conjunction/sequence/triggered forms.
/// compile_hit_at is decided-true, compile_at is
/// not-decided-false; the evaluator verdict must
/// agree three-valued exactly.
#[test]
fn past_enable_smt_exhaustive_differential() {
    let ts = past_ts();
    let arith = |n: u32, op: &'static str, v: i128| Prop::ArithCmp {
        lhs: PropExpr::PastEnabled(
            Box::new(PropExpr::Leaf("count".into())),
            n,
            Box::new(leaf("en")),
        ),
        op,
        rhs: PropExpr::Const(v),
    };
    let props: Vec<Prop> = vec![
        Prop::past_enabled(leaf("a"), 1, leaf("en")),
        Prop::past_enabled(leaf("a"), 2, leaf("en")),
        Prop::past_enabled(leaf("a"), 3, leaf("en")),
        Prop::Not(Box::new(Prop::past_enabled(
            leaf("a"),
            1,
            leaf("en"),
        ))),
        Prop::Overlap(
            Box::new(Prop::past_enabled(leaf("a"), 1, leaf("en"))),
            Box::new(leaf("a")),
        ),
        Prop::And(vec![
            Prop::past_enabled(leaf("a"), 1, leaf("en")),
            leaf("en"),
        ]),
        Prop::Or(vec![
            Prop::past_enabled(leaf("a"), 2, leaf("en")),
            leaf("a"),
        ]),
        arith(1, "==", 10),
        arith(2, "<", 30),
        Prop::Not(Box::new(arith(1, "==", 10))),
        Prop::triggered(Prop::past_enabled(
            leaf("a"),
            1,
            leaf("en"),
        )),
        // Enable itself undecided early ($past(en)):
        // scan hitting the undecided tick is undecided.
        Prop::past_enabled(
            leaf("a"),
            1,
            Prop::past_n(leaf("en"), 1),
        ),
        // Nested enabled past in the operand.
        Prop::past_enabled(
            Prop::past_enabled(leaf("a"), 1, leaf("en")),
            1,
            leaf("en"),
        ),
    ];
    let depth = 6usize;
    let compiled: Vec<Vec<(Expr, Expr)>> = props
        .iter()
        .map(|prop| {
            (0..depth)
                .map(|t| {
                    (
                        prop.compile_hit_at(&ts, t, depth).unwrap(),
                        prop.compile_at(&ts, t, depth).unwrap(),
                    )
                })
                .collect()
        })
        .collect();
    let mut checked = 0usize;
    for bits in 0..(1u32 << (2 * depth)) {
        let rows: Vec<BTreeMap<String, u128>> = (0..depth)
            .map(|t| {
                BTreeMap::from([
                    ("a".to_string(), ((bits >> t) & 1) as u128),
                    (
                        "en".to_string(),
                        ((bits >> (depth + t)) & 1) as u128,
                    ),
                    ("count".to_string(), (t as u128 + 1) * 10),
                ])
            })
            .collect();
        let env: BTreeMap<String, u128> = (0..depth)
            .flat_map(|t| {
                [
                    (format!("a@{t}"), rows[t]["a"]),
                    (format!("en@{t}"), rows[t]["en"]),
                    (format!("count@{t}"), rows[t]["count"]),
                ]
            })
            .collect();
        for (prop, per_t) in props.iter().zip(compiled.iter()) {
            for t in 0..depth {
                let verdict = prop.eval(&rows, t);
                let (hit, at) = &per_t[t];
                assert_eq!(
                    hit.eval(&env) != 0,
                    verdict == Some(true),
                    "{prop:?} t={t} bits={bits:b} hit vs {verdict:?}"
                );
                assert_eq!(
                    at.eval(&env) != 0,
                    verdict != Some(false),
                    "{prop:?} t={t} bits={bits:b} at vs {verdict:?}"
                );
                checked += 1;
            }
        }
    }
    // Sequence operand: goto over the enabled-past
    // boolean, attempts whose window fits the trace.
    let seq = Prop::Goto(
        Box::new(Prop::past_enabled(leaf("a"), 1, leaf("en"))),
        1,
        3,
    );
    for bits in 0..(1u32 << (2 * depth)) {
        let rows: Vec<BTreeMap<String, u128>> = (0..depth)
            .map(|t| {
                BTreeMap::from([
                    ("a".to_string(), ((bits >> t) & 1) as u128),
                    (
                        "en".to_string(),
                        ((bits >> (depth + t)) & 1) as u128,
                    ),
                    ("count".to_string(), (t as u128 + 1) * 10),
                ])
            })
            .collect();
        let env: BTreeMap<String, u128> = (0..depth)
            .flat_map(|t| {
                [
                    (format!("a@{t}"), rows[t]["a"]),
                    (format!("en@{t}"), rows[t]["en"]),
                    (format!("count@{t}"), rows[t]["count"]),
                ]
            })
            .collect();
        for t in 0..=2 {
            let verdict = seq.eval(&rows, t);
            let hit = seq.compile_hit_at(&ts, t, depth).unwrap();
            let at = seq.compile_at(&ts, t, depth).unwrap();
            assert_eq!(
                hit.eval(&env) != 0,
                verdict == Some(true),
                "goto t={t} bits={bits:b} hit vs {verdict:?}"
            );
            assert_eq!(
                at.eval(&env) != 0,
                verdict != Some(false),
                "goto t={t} bits={bits:b} at vs {verdict:?}"
            );
            checked += 1;
        }
    }
    println!("past enable SMT exhaustive differential x{checked}");
}

fn binding(leaf: &str, width: u32) -> BoundLeaf {
    BoundLeaf {
        leaf: leaf.to_string(),
        class: BoundClass::CalleeCalled,
        sort: Sort::Bv(width),
        width,
        timing: Timing::Comb,
        expr: leaf.to_string(),
        init: 0,
        uninit: false,
    }
}

fn named(name: &str, prop: Prop) -> NamedProp {
    NamedProp {
        kind: PropKind::Assert,
        name: Some(name.to_string()),
        prop,
        form: ratchet_formal::prop::StmtForm::Property,
        action: None,
    }
}

#[test]
fn past_args_monitor_native_text_and_enable_state() {
    let binds = vec![binding("a", 1), binding("en", 1), binding("count", 8)];
    // Depth spells $past(x, 2) natively, past depth 2.
    let out = emit_native_sva(
        "chk",
        &named("p_d2", Prop::past_n(leaf("a"), 2)),
        &binds,
    )
    .unwrap();
    assert!(out.property.contains("$past("), "{}", out.property);
    assert!(out.property.contains(", 2)"), "{}", out.property);
    assert_eq!(out.past, 2);
    let mon = emit_monitor(
        "mon",
        &named("p_d2", Prop::past_n(leaf("a"), 2)),
        &binds,
    )
    .unwrap();
    assert_eq!(mon.past, 2);
    // Enable spells natively (external-tool text;
    // Verilator rejects the enable argument, checked);
    // the monitor lowers it to enabled-sample
    // shift-register state (no enable input port of
    // its own: a/en stay census leaf inputs).
    let en_prop = Prop::past_enabled(leaf("a"), 1, leaf("en"));
    let out = emit_native_sva("chk", &named("p_en", en_prop.clone()), &binds)
        .unwrap();
    assert!(out.property.contains("$past("), "{}", out.property);
    assert!(out.property.contains(", 1,"), "{}", out.property);
    assert!(out.property.contains("leaf_en"), "{}", out.property);
    let mon = emit_monitor("mon", &named("p_en", en_prop), &binds).unwrap();
    assert!(mon.sv.contains("pe0_s1"), "{}", mon.sv);
    assert!(mon.sv.contains("pe0_ok"), "{}", mon.sv);
    assert!(!mon.sv.contains("in___pe"), "{}", mon.sv);
    // Arithmetic enable likewise.
    let arith_en = Prop::ArithCmp {
        lhs: PropExpr::PastEnabled(
            Box::new(PropExpr::Leaf("count".into())),
            1,
            Box::new(leaf("en")),
        ),
        op: "==",
        rhs: PropExpr::Const(10),
    };
    let out = emit_native_sva("chk", &named("p_aen", arith_en.clone()), &binds)
        .unwrap();
    assert!(out.property.contains("$past(leaf_count, 1,"), "{}", out.property);
    let mon = emit_monitor("mon", &named("p_aen", arith_en), &binds).unwrap();
    assert!(mon.sv.contains("pe0_s1"), "{}", mon.sv);
    assert!(mon.sv.contains("logic [7:0] pe0_s1"), "{}", mon.sv);
    println!("past args monitor/native text as expected");
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "ratchet-sva-past-args-{tag}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Monitor RTL vs evaluator and native SVA under
/// Verilator, exact cycles, for depth/$sampled forms
/// (enable is Verilator-unsupported, checked).
#[test]
fn past_args_monitor_native_differential() {
    // (en, a, count) rows, zero-padded after.
    let rows: Vec<[u128; 3]> = vec![
        [1, 1, 10],
        [0, 0, 20],
        [1, 0, 30],
        [0, 1, 40],
        [1, 0, 50],
        [0, 1, 60],
        [0, 0, 70],
        [1, 0, 80],
        [0, 1, 90],
        [1, 0, 100],
        [0, 1, 0],
        [0, 0, 0],
    ];
    let cases: Vec<(&str, Prop)> = vec![
        ("past2", Prop::past_n(leaf("a"), 2)),
        ("past0", Prop::past_n(leaf("a"), 0)),
        ("sampled_a", Prop::sampled(leaf("a"))),
        (
            "past_count2",
            Prop::ArithCmp {
                lhs: PropExpr::Past(
                    Box::new(PropExpr::Leaf("count".into())),
                    2,
                ),
                op: "==",
                rhs: PropExpr::Const(30),
            },
        ),
        (
            "sampled_count",
            Prop::ArithCmp {
                lhs: PropExpr::Leaf("count".into()),
                op: "==",
                rhs: PropExpr::Const(30),
            },
        ),
    ];
    let binds = vec![binding("a", 1), binding("en", 1), binding("count", 8)];
    let cycles = rows.len() + 4;
    let mut design = String::new();
    let mut tb = String::new();
    tb.push_str("`timescale 1ns/1ps\nmodule tb;\n    logic clk = 0;\n    logic rst = 1;\n");
    let mut pasts = Vec::new();
    for (i, (name, prop)) in cases.iter().enumerate() {
        let named = named(name, prop.clone());
        let mon = emit_monitor(&format!("mon{i}"), &named, &binds).unwrap();
        let nat = emit_native_sva(&format!("chk{i}"), &named, &binds).unwrap();
        assert_eq!(mon.past, nat.past, "case {name} past depth");
        assert_eq!(mon.window, 0, "case {name} window");
        pasts.push(mon.past as usize);
        design.push_str(&mon.sv);
        design.push_str(&nat.sv);
        tb.push_str(&format!(
            "    logic en{i} = 0, a{i} = 0;\n    logic [7:0] count{i} = 0;\n    logic bad{i}, hit{i}, valid{i};\n"
        ));
        let mut leaves = BTreeSet::new();
        prop.leaves(&mut leaves);
        let conns: Vec<String> = leaves
            .iter()
            .map(|l| format!(".in_{l}({l}{i})"))
            .collect();
        let conns = conns.join(", ");
        tb.push_str(&format!(
            "    mon{i} u_mon{i} (.clk(clk), .rst(rst), {conns}, .bad(bad{i}), .hit(hit{i}), .attempt_valid(valid{i}));\n"
        ));
        tb.push_str(&format!(
            "    chk{i} u_chk{i} (.clk(clk), .rst(rst), {conns});\n"
        ));
    }
    tb.push_str("    initial begin\n        #2 clk = 1; #5 clk = 0; rst = 0;\n");
    for cyc in 0..cycles {
        let row = rows.get(cyc).copied().unwrap_or([0, 0, 0]);
        for i in 0..cases.len() {
            tb.push_str(&format!(
                "        en{i} = {}; a{i} = {}; count{i} = {};\n",
                row[0], row[1], row[2]
            ));
        }
        for i in 0..cases.len() {
            tb.push_str(&format!(
                "        #0 $display(\"MON {i} {cyc} bad=%0d hit=%0d valid=%0d\", bad{i}, hit{i}, valid{i});\n"
            ));
        }
        tb.push_str("        #4; #1 clk = 1; #5 clk = 0;\n");
    }
    tb.push_str("        $finish;\n    end\nendmodule\n");
    let Some(verilator) = tool_gate(
        "past_args_monitor_native_differential",
        "RATCHET_FORMAL_VERILATOR",
        "verilator",
    ) else {
        return;
    };
    let dir = temp_dir("diff");
    std::fs::write(dir.join("design.sv"), &design).unwrap();
    std::fs::write(dir.join("tb.sv"), &tb).unwrap();
    let build = run_tool(
        &verilator,
        &[
            "--binary", "--assert", "--coverage", "-Wno-fatal",
            "-DRATCHET_NATIVE_SVA_REPORT", "-j", "2",
            "--top-module", "tb", "-Mdir", "obj", "design.sv", "tb.sv",
        ],
        &dir,
        Duration::from_secs(300),
    );
    assert!(
        build.success,
        "verilator build failed:\n{}\n{}",
        build.stdout, build.stderr
    );
    let run = run_tool(&dir.join("obj/Vtb"), &[], &dir, Duration::from_secs(60));
    assert!(run.success, "verilator run failed:\n{}\n{}", run.stdout, run.stderr);
    let stdout = run.stdout;

    let mut mon_bad: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); cases.len()];
    let mut sva_fail: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); cases.len()];
    let name_to_case: BTreeMap<&str, usize> = cases
        .iter()
        .enumerate()
        .map(|(i, c)| (c.0, i))
        .collect();
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("MON ") {
            let parts: Vec<&str> = rest.split_whitespace().collect();
            let i: usize = parts[0].parse().unwrap();
            let cyc: usize = parts[1].parse().unwrap();
            let get = |k: &str| {
                parts
                    .iter()
                    .find_map(|p| p.strip_prefix(k))
                    .map(|v| v == "1")
                    .unwrap_or(false)
            };
            if get("valid=") && get("bad=") {
                mon_bad[i].insert(cyc);
            }
        } else if let Some(rest) = line.strip_prefix("RATCHET_SVA_FAIL ") {
            let mut it = rest.split_whitespace();
            let label = it.next().unwrap();
            let cyc: usize = it
                .next()
                .unwrap()
                .strip_prefix("cyc=")
                .unwrap()
                .parse()
                .unwrap();
            sva_fail[name_to_case[label]].insert(cyc);
        }
    }
    let padded: Vec<BTreeMap<String, u128>> = (0..cycles + 8)
        .map(|cyc| {
            let row = rows.get(cyc).copied().unwrap_or([0, 0, 0]);
            BTreeMap::from([
                ("en".to_string(), row[0]),
                ("a".to_string(), row[1]),
                ("count".to_string(), row[2]),
            ])
        })
        .collect();
    for (i, (name, prop)) in cases.iter().enumerate() {
        let expected: BTreeSet<usize> = (pasts[i]..cycles)
            .filter(|&t| prop.eval(&padded, t) == Some(false))
            .collect();
        assert_eq!(
            mon_bad[i], expected,
            "case {name}: monitor bad {:?} vs evaluator {:?}",
            mon_bad[i], expected
        );
        assert_eq!(
            sva_fail[i], expected,
            "case {name}: native fail {:?} vs expected bad {:?}",
            sva_fail[i], expected
        );
        println!(
            "past args differential {name}: past={} monitor bad {:?} == evaluator, native fail {:?}",
            pasts[i], mon_bad[i], sva_fail[i]
        );
    }
}

/// Monitor RTL enabled-past vs evaluator under
/// Verilator, exact bad/hit cycles: boolean n=1/n=2,
/// negation, implication, arithmetic, delay and goto
/// sequence operands, nested enabled-past, $past
/// inside operand and inside enable (undecided scan
/// clears the register). Native SVA cannot oracle
/// the enable (Verilator rejects it, checked), so the
/// concrete evaluator is the oracle: decided true =>
/// hit only, decided false => bad only, undecided =>
/// neither, at every deciding cycle at/after
/// window+past.
#[test]
fn past_enable_monitor_differential() {
    let rows: Vec<[u128; 3]> = vec![
        [1, 1, 10], [0, 0, 20], [1, 0, 30], [0, 1, 40],
        [1, 0, 50], [0, 1, 60], [0, 0, 70], [1, 0, 80],
        [0, 1, 90], [1, 0, 100], [0, 1, 0], [1, 1, 0],
        [0, 0, 0], [1, 0, 0],
    ];
    let pe = |n: u32| Prop::past_enabled(leaf("a"), n, leaf("en"));
    let cases: Vec<(&str, Prop)> = vec![
        ("pe1", pe(1)),
        ("pe2", pe(2)),
        ("pe_not", Prop::Not(Box::new(pe(1)))),
        (
            "pe_impl",
            Prop::Implies(Box::new(leaf("en")), Box::new(pe(1))),
        ),
        (
            "pe_arith",
            Prop::ArithCmp {
                lhs: PropExpr::PastEnabled(
                    Box::new(PropExpr::Leaf("count".into())),
                    1,
                    Box::new(leaf("en")),
                ),
                op: "==",
                rhs: PropExpr::Const(30),
            },
        ),
        ("pe_delay", Prop::Delay(2, Box::new(pe(1)))),
        ("pe_goto", Prop::Goto(Box::new(pe(1)), 2, 4)),
        (
            "pe_nested",
            Prop::past_enabled(pe(1), 1, leaf("en")),
        ),
        (
            "pe_operand_past",
            Prop::past_enabled(Prop::past_n(leaf("a"), 1), 1, leaf("en")),
        ),
        (
            "pe_enable_past",
            Prop::past_enabled(leaf("a"), 1, Prop::past_n(leaf("en"), 1)),
        ),
        (
            "pe_triggered",
            Prop::Triggered(Box::new(Prop::Concat(
                Box::new(pe(1)),
                1,
                Some(1),
                Box::new(leaf("a")),
            ))),
        ),
    ];
    let binds = vec![binding("a", 1), binding("en", 1), binding("count", 8)];
    let cycles = rows.len() + 6;
    let mut design = String::new();
    let mut tb = String::new();
    tb.push_str("`timescale 1ns/1ps\nmodule tb;\n    logic clk = 0;\n    logic rst = 1;\n    logic en = 0, a = 0;\n    logic [7:0] count = 0;\n");
    let mut meta = Vec::new();
    for (i, (name, prop)) in cases.iter().enumerate() {
        let mon = emit_monitor(&format!("pemon{i}"), &named(name, prop.clone()), &binds)
            .unwrap_or_else(|e| panic!("case {name}: {e}"));
        meta.push((mon.window as usize, mon.past as usize));
        design.push_str(&mon.sv);
        tb.push_str(&format!("    logic bad{i}, hit{i}, valid{i};\n"));
        let mut leaves = BTreeSet::new();
        prop.leaves(&mut leaves);
        let conns: Vec<String> =
            leaves.iter().map(|l| format!(".in_{l}({l})")).collect();
        tb.push_str(&format!(
            "    pemon{i} u{i} (.clk(clk), .rst(rst), {}, .bad(bad{i}), .hit(hit{i}), .attempt_valid(valid{i}));\n",
            conns.join(", ")
        ));
    }
    tb.push_str("    initial begin\n        #2 clk = 1; #5 clk = 0; rst = 0;\n");
    for cyc in 0..cycles {
        let row = rows.get(cyc).copied().unwrap_or([0, 0, 0]);
        tb.push_str(&format!(
            "        en = {}; a = {}; count = {};\n",
            row[0], row[1], row[2]
        ));
        for i in 0..cases.len() {
            tb.push_str(&format!(
                "        #0 $display(\"PEMON {i} {cyc} bad=%0d hit=%0d valid=%0d\", bad{i}, hit{i}, valid{i});\n"
            ));
        }
        tb.push_str("        #4; #1 clk = 1; #5 clk = 0;\n");
    }
    tb.push_str("        $finish;\n    end\nendmodule\n");
    let Some(verilator) = tool_gate(
        "past_enable_monitor_differential",
        "RATCHET_FORMAL_VERILATOR",
        "verilator",
    ) else {
        return;
    };
    let dir = temp_dir("pe-diff");
    std::fs::write(dir.join("design.sv"), &design).unwrap();
    std::fs::write(dir.join("tb.sv"), &tb).unwrap();
    let build = run_tool(
        &verilator,
        &[
            "--binary", "-Wno-fatal", "-j", "2",
            "--top-module", "tb", "-Mdir", "obj", "design.sv", "tb.sv",
        ],
        &dir,
        Duration::from_secs(300),
    );
    assert!(build.success, "verilator build failed:\n{}\n{}", build.stdout, build.stderr);
    let run = run_tool(&dir.join("obj/Vtb"), &[], &dir, Duration::from_secs(60));
    assert!(run.success, "verilator run failed:\n{}\n{}", run.stdout, run.stderr);
    let padded: Vec<BTreeMap<String, u128>> = (0..cycles + 8)
        .map(|cyc| {
            let row = rows.get(cyc).copied().unwrap_or([0, 0, 0]);
            BTreeMap::from([
                ("en".to_string(), row[0]),
                ("a".to_string(), row[1]),
                ("count".to_string(), row[2]),
            ])
        })
        .collect();
    let mut checked = 0usize;
    let mut bad_cycles: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); cases.len()];
    for line in run.stdout.lines() {
        let Some(rest) = line.strip_prefix("PEMON ") else { continue };
        let parts: Vec<&str> = rest.split_whitespace().collect();
        let i: usize = parts[0].parse().unwrap();
        let cyc: usize = parts[1].parse().unwrap();
        let get = |k: &str| {
            parts.iter().find_map(|p| p.strip_prefix(k)).map(|v| v == "1").unwrap_or(false)
        };
        let (window, past) = meta[i];
        if cyc < window + past {
            continue;
        }
        let attempt = cyc - window;
        let verdict = cases[i].1.eval(&padded, attempt);
        assert!(get("valid="), "case {} cyc {cyc} attempt_valid low", cases[i].0);
        assert_eq!(
            (get("bad="), get("hit=")),
            match verdict {
                Some(true) => (false, true),
                Some(false) => (true, false),
                None => (false, false),
            },
            "case {} attempt {attempt} deciding cyc {cyc} evaluator {verdict:?}",
            cases[i].0
        );
        if get("bad=") {
            bad_cycles[i].insert(attempt);
        }
        checked += 1;
    }
    assert!(checked > 100, "checked {checked}");
    // Mutation control: pe1 bad attempts are exactly the
    // evaluator's false attempts; enable-ignored $past(a,1)
    // and current-tick-counted forms differ on this trace.
    let pe1_false: BTreeSet<usize> = (0..cycles)
        .filter(|&t| cases[0].1.eval(&padded, t) == Some(false))
        .collect();
    assert_eq!(bad_cycles[0], pe1_false);
    let ignored_false: BTreeSet<usize> = (0..cycles)
        .filter(|&t| Prop::past_n(leaf("a"), 1).eval(&padded, t) == Some(false))
        .collect();
    assert_ne!(bad_cycles[0], ignored_false);
    println!("past enable monitor differential exact x{checked}");
}
