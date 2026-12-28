//! SVA tail (2026-12-26): `$isunknown(leaf)` and
//! sequence `.triggered` (IEEE 1800 16.13.6).
//!
//! `$isunknown` boundary, named: the prop model is
//! 2-state (Bool/BV/Int leaves, no X/Z, no per-cycle
//! validity leaf), so evaluator and SMT compilation are
//! constant-false; monitor RTL and native SVA spell
//! `$isunknown(leaf)` natively, live only in a 4-state
//! tool. Verilator 5.055 folds X/Z to 2-state (checked:
//! `4'bx01z` reads back `0010`, `$isunknown` stays 0),
//! so the Verilator differential pins the 2-state
//! verdicts exactly and cannot witness X.
//!
//! `.triggered`: true in the cycle a match of the
//! bounded sequence ends, matches attempted every
//! cycle. Attempts before cycle `window(seq)` are
//! undecided (pre-trace starts); SMT compilation
//! refuses them by name; monitor/native disable them
//! via past depth `window(seq) + inner history`.
//! Native spelling expands to the boolean `$past`
//! formula over match starts: named/inline `.triggered`
//! is rejected by Verilator 5.055 (checked). Liveness /
//! unbounded `.triggered` operands refuse by name;
//! `.matched` is multi-clock authoring, native-only
//! (2026-12-27, sva_multiclock_checker).
//! Differential: evaluator vs SMT (pair-required),
//! monitor RTL vs native SVA under Verilator at exact
//! cycles. Mutation controls: attempt-cycle sequence
//! verdict vs match-end verdict, goto vs
//! non-consecutive end sets, `$isunknown` vs
//! nonzero-ness.

use ratchet_formal::prop::{parse_prop, NamedProp, Prop, PropKind, SysFn};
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

/// a: 0 1 0 1 0 0 1 1 0 0
/// b: 0 0 1 0 1 0 0 1 0 0
/// count: 0 2 3 0 5 0 1 0 0 4
fn trace() -> Vec<BTreeMap<String, u128>> {
    let a = [0, 1, 0, 1, 0, 0, 1, 1, 0, 0];
    let b = [0, 0, 1, 0, 1, 0, 0, 1, 0, 0];
    let count = [0, 2, 3, 0, 5, 0, 1, 0, 0, 4];
    (0..10)
        .map(|t| {
            BTreeMap::from([
                ("a".to_string(), a[t]),
                ("b".to_string(), b[t]),
                ("count".to_string(), count[t]),
            ])
        })
        .collect()
}

#[test]
fn tail_evaluator_exact_semantics() {
    let rows = trace();
    let at = |p: &Prop| -> Vec<Option<bool>> {
        (0..rows.len()).map(|t| p.eval(&rows, t)).collect()
    };
    // $isunknown: constant-false on known (2-state)
    // values, decided at cycle 0, any leaf value.
    assert_eq!(
        at(&Prop::isunknown("count")),
        vec![Some(false); 10]
    );
    assert_eq!(
        at(&Prop::Not(Box::new(Prop::isunknown("count")))),
        vec![Some(true); 10]
    );
    // Mutation control: nonzero-ness mutant fires where
    // $isunknown does not (count=2 at cycle 1).
    assert_eq!(leaf("count").eval(&rows, 1), Some(true));
    assert_eq!(Prop::isunknown("count").eval(&rows, 1), Some(false));

    // triggered(goto a[->2 within 4]): match ends at 3 (starts
    // 0,1), 6 (starts 2,3), 7 (starts 4,5,6). Attempts
    // 0..2 undecided (pre-trace starts, window 4); the
    // match ending at 3 decides cycle 3 true anyway.
    // Cycle 8/9 decided false even though a goto from
    // cycle 8 could still end after the trace: no match
    // ends exactly there (monitor decides at t).
    let trig_goto = Prop::triggered(Prop::Goto(Box::new(leaf("a")), 2, 4));
    assert_eq!(
        at(&trig_goto),
        vec![
            None,
            None,
            None,
            Some(true),
            Some(false),
            Some(false),
            Some(true),
            Some(true),
            Some(false),
            Some(false),
        ]
    );
    // Mutation control: attempt-cycle verdict of the
    // sequence itself differs (goto holds at attempt 0
    // and 4; .triggered is undecided/false there).
    let goto = Prop::Goto(Box::new(leaf("a")), 2, 4);
    assert_eq!(goto.eval(&rows, 0), Some(true));
    assert_eq!(goto.eval(&rows, 4), Some(true));
    assert_eq!(trig_goto.eval(&rows, 4), Some(false));

    // Non-consecutive end set is wider: a[=2 within 4] from
    // start 0 ends at 4 (after the 2nd a at 3, never on
    // its cycle; IEEE), so .triggered fires at 4 where
    // the goto form does not, and not at 3. Mutation
    // control for first-end-only semantics.
    let trig_noncons =
        Prop::triggered(Prop::NonConsecutive(Box::new(leaf("a")), 2, 4));
    assert_eq!(trig_noncons.eval(&rows, 3), None, "no end at 3; pre-trace starts undecided");
    assert_eq!(trig_noncons.eval(&rows, 4), Some(true));
    assert_eq!(trig_goto.eval(&rows, 4), Some(false));

    // Sequence a ##1 b: ends at 2 (a1,b2), 4 (a3,b4),
    // 7 (a6,b7).
    let trig_seq = Prop::triggered(Prop::And(vec![
        leaf("a"),
        Prop::Delay(1, Box::new(leaf("b"))),
    ]));
    assert_eq!(
        at(&trig_seq)[1..8],
        [
            Some(false),
            Some(true),
            Some(false),
            Some(true),
            Some(false),
            Some(false),
            Some(true)
        ]
    );
    assert_eq!(trig_seq.eval(&rows, 0), None);

    // History inside the sequence: $rose(a) ##1 b ends
    // at 2 (rose1,b2), 4 (rose3,b4), 7 (rose6,b7).
    let trig_rose = Prop::triggered(Prop::And(vec![
        Prop::rose("a"),
        Prop::Delay(1, Box::new(leaf("b"))),
    ]));
    assert_eq!(trig_rose.eval(&rows, 2), Some(true));
    assert_eq!(trig_rose.eval(&rows, 3), Some(false));
    assert_eq!(trig_rose.eval(&rows, 4), Some(true));
    assert_eq!(trig_rose.eval(&rows, 7), Some(true));

    // Boolean sequence: triggered(a) is a itself,
    // decided from cycle 0 (window 0).
    assert_eq!(at(&Prop::triggered(leaf("a"))), at(&leaf("a")));
    // .triggered as a sequence operand (boolean):
    // triggered(a) ##1 b ends where b follows a.
    let nested = Prop::And(vec![
        Prop::triggered(leaf("a")),
        Prop::Delay(1, Box::new(leaf("b"))),
    ]);
    assert_eq!(nested.eval(&rows, 1), Some(true));
    assert_eq!(nested.match_ends(&rows, 1).0, BTreeSet::from([2]));
    println!("tail evaluator exact; mutants distinguished");
}

#[test]
fn tail_surfaces_and_refusals() {
    // Combinator surface.
    let e: syn::Expr = syn::parse_str("isunknown(count)").unwrap();
    assert_eq!(
        parse_prop(&e).unwrap(),
        Prop::isunknown("count")
    );
    let e: syn::Expr = syn::parse_str("triggered(goto(a, 2, 4))").unwrap();
    assert_eq!(
        parse_prop(&e).unwrap(),
        Prop::triggered(Prop::Goto(Box::new(leaf("a")), 2, 4))
    );
    // Method spelling on the combinator surface.
    let e: syn::Expr = syn::parse_str("goto(a, 2, 4).triggered").unwrap();
    assert_eq!(
        parse_prop(&e).unwrap(),
        Prop::triggered(Prop::Goto(Box::new(leaf("a")), 2, 4))
    );
    // .matched parses to the native-only form.
    let e: syn::Expr = syn::parse_str("goto(a, 2, 4).matched").unwrap();
    let matched = parse_prop(&e).unwrap();
    assert_eq!(
        matched,
        Prop::matched(Prop::Goto(Box::new(leaf("a")), 2, 4))
    );
    assert!(matched.native_only_error().unwrap().contains(".matched"));
    // Refusals by name: boolean-operator combinator
    // $isunknown, liveness
    // .triggered operand.
    for (text, needle) in [
        ("isunknown(a && b)", "not an expression operand"),
        ("triggered(s_eventually(a))", ".triggered operand"),
        ("triggered(always(a))", ".triggered operand"),
    ] {
        let e: syn::Expr = syn::parse_str(text).unwrap();
        let err = parse_prop(&e).expect_err(text);
        assert!(err.contains(needle), "{text}: {err}");
    }

    // sva! surface: $isunknown(leaf), named-sequence /
    // parenthesized / repetition / first_match
    // .triggered.
    let props = ratchet::sva! {
        census(a, b, count);
        sequence handshake; a ##2 b; endsequence
        h: cover property (@(posedge clk) handshake.triggered);
        g: assert property (@(posedge clk) a[->2 within 4].triggered |-> b);
        p: assert property (@(posedge clk) (a ##1 b).triggered);
        u: assert property (@(posedge clk) !$isunknown(count));
        f: cover property (@(posedge clk) first_match(##[0:4] a).triggered);
    };
    assert_eq!(props.len(), 5);
    assert_eq!(
        props[0].prop,
        Prop::triggered(Prop::Concat(
            Box::new(leaf("a")),
            2,
            Some(2),
            Box::new(leaf("b")),
        ))
    );
    assert!(matches!(
        &props[1].prop,
        Prop::Overlap(t, _) if **t == Prop::triggered(Prop::Goto(Box::new(leaf("a")), 2, 4))
    ));
    assert_eq!(
        props[2].prop,
        Prop::triggered(Prop::Concat(
            Box::new(leaf("a")),
            1,
            Some(1),
            Box::new(leaf("b")),
        ))
    );
    assert_eq!(
        props[3].prop,
        Prop::Not(Box::new(Prop::isunknown("count")))
    );
    assert!(matches!(
        &props[4].prop,
        Prop::Triggered(inner) if matches!(**inner, Prop::FirstMatch(_))
    ));

    // sva! .matched parses native-only.
    for text in [
        "census(a, b); sequence s; a ##1 b; endsequence \
         assert property (@(posedge clk) s.matched);",
        "census(a, b); assert property (@(posedge clk) (a ##1 b).matched);",
    ] {
        assert!(ratchet_derive::expand_sva(text.parse().unwrap()).is_ok(), "{text}");
    }
    // sva! refusals by name.
    for (text, needle) in [
        (
            "census(a, b); assert property (@(posedge clk) $isunknown(a ##1 b));",
            "$isunknown",
        ),
        (
            "census(count); assert property (@(posedge clk) $isunknown(nope));",
            "unknown leaf",
        ),
    ] {
        let err = ratchet_derive::expand_sva(text.parse().unwrap())
            .expect_err(text);
        assert!(err.to_string().contains(needle), "{text}: {err}");
    }
    println!("tail surfaces parse; refusals named");
}

fn tail_ts() -> TransitionSystem {
    let mut leaves = BTreeMap::new();
    leaves.insert("a".to_string(), Expr::bool_var("a"));
    leaves.insert("b".to_string(), Expr::bool_var("b"));
    leaves.insert("count".to_string(), Expr::bv_var("count", 4));
    leaves.insert("occ".to_string(), Expr::int_var("occ"));
    TransitionSystem {
        name: "tail".into(),
        leaves,
        ..Default::default()
    }
}

#[test]
fn tail_smt_differential_and_refusals() {
    if !solver_gate("tail_smt_differential_and_refusals") {
        return;
    }
    let ts = tail_ts();
    // (prop, attempt t, assignments, expected)
    let cases: Vec<(Prop, usize, Vec<(&str, Expr)>, bool)> = vec![
        // $isunknown constant-false, BV and Int leaves.
        (
            Prop::isunknown("count"),
            1,
            vec![("count@1", Expr::bv(5, 4))],
            false,
        ),
        (
            Prop::isunknown("occ"),
            1,
            vec![("occ@1", Expr::int(3))],
            false,
        ),
        (
            Prop::Not(Box::new(Prop::isunknown("count"))),
            0,
            vec![],
            true,
        ),
        // triggered(goto a[->2 within 4]) at t=4: a at 2 and 4
        // ends a match at 4 (starts 0 and 2).
        (
            Prop::triggered(Prop::Goto(Box::new(leaf("a")), 2, 4)),
            4,
            vec![
                ("a@0", Expr::Bool(false)),
                ("a@1", Expr::Bool(false)),
                ("a@2", Expr::Bool(true)),
                ("a@3", Expr::Bool(false)),
                ("a@4", Expr::Bool(true)),
            ],
            true,
        ),
        // Only one a: no match ends at 4.
        (
            Prop::triggered(Prop::Goto(Box::new(leaf("a")), 2, 4)),
            4,
            vec![
                ("a@0", Expr::Bool(false)),
                ("a@1", Expr::Bool(false)),
                ("a@2", Expr::Bool(true)),
                ("a@3", Expr::Bool(false)),
                ("a@4", Expr::Bool(false)),
            ],
            false,
        ),
        // a at 1,3: match ends at 3, not at 4 (exact
        // end cycle, not attempt-cycle verdict).
        (
            Prop::triggered(Prop::Goto(Box::new(leaf("a")), 2, 4)),
            4,
            vec![
                ("a@0", Expr::Bool(false)),
                ("a@1", Expr::Bool(true)),
                ("a@2", Expr::Bool(false)),
                ("a@3", Expr::Bool(true)),
                ("a@4", Expr::Bool(false)),
            ],
            false,
        ),
        // triggered(a ##2 b) at t=3: a@1, b@3.
        (
            Prop::triggered(Prop::And(vec![
                leaf("a"),
                Prop::Delay(2, Box::new(leaf("b"))),
            ])),
            3,
            vec![
                ("a@1", Expr::Bool(true)),
                ("a@2", Expr::Bool(false)),
                ("a@3", Expr::Bool(false)),
                ("b@3", Expr::Bool(true)),
            ],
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
    // Attempt before the sequence window refuses by
    // name (pre-trace match starts); liveness operand
    // refuses by name on every route.
    let e = Prop::triggered(Prop::Goto(Box::new(leaf("a")), 2, 4))
        .compile_at(&ts, 3, 8)
        .unwrap_err();
    assert!(e.contains("pre-trace match starts"), "{e}");
    let live = Prop::triggered(Prop::StrongEventually(Box::new(leaf("a"))));
    let e = live.compile_at(&ts, 4, 8).unwrap_err();
    assert!(e.contains(".triggered operand"), "{e}");
    assert_eq!(live.eval(&trace(), 4), None);
    println!(
        "tail SMT differential pair-required UNSAT x{}",
        cases.len()
    );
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

#[test]
fn tail_monitor_and_native_text() {
    let binds = vec![binding("a", 1), binding("b", 1), binding("count", 4)];
    let named = |name: &str, prop: Prop| NamedProp {
        kind: PropKind::Assert,
        name: Some(name.to_string()),
        prop,
        form: ratchet_formal::prop::StmtForm::Property,
        action: None,
    };
    // $isunknown spells natively on both routes, no
    // history.
    let out = emit_native_sva(
        "chk",
        &named(
            "p_unk",
            Prop::Not(Box::new(Prop::isunknown("count"))),
        ),
        &binds,
    )
    .unwrap();
    assert!(
        out.property.contains("$isunknown(leaf_count)"),
        "{}",
        out.property
    );
    assert_eq!(out.past, 0);
    assert_eq!(out.window, 0);
    let mon = emit_monitor(
        "mon",
        &named("p_unk", Prop::isunknown("count")),
        &binds,
    )
    .unwrap();
    assert!(mon.sv.contains("$isunknown(leaf_count)"), "{}", mon.sv);
    assert_eq!(mon.past, 0);

    // .triggered expands to the $past match-start
    // formula; past = window(seq) (+ inner history).
    let trig_goto = Prop::triggered(Prop::Goto(Box::new(leaf("a")), 2, 4));
    let out = emit_native_sva("chk", &named("p_trig", trig_goto.clone()), &binds)
        .unwrap();
    assert!(out.property.contains("$past"), "{}", out.property);
    assert!(!out.property.contains("triggered"), "{}", out.property);
    assert_eq!(out.past, 4);
    assert_eq!(out.window, 0);
    let mon = emit_monitor("mon", &named("p_trig", trig_goto), &binds).unwrap();
    assert_eq!(mon.past, 4);
    assert_eq!(mon.window, 0);
    assert!(mon.sv.contains("hist_a_4"), "{}", mon.sv);

    let trig_rose = Prop::triggered(Prop::And(vec![
        Prop::rose("a"),
        Prop::Delay(1, Box::new(leaf("b"))),
    ]));
    let out = emit_native_sva("chk", &named("p_trig2", trig_rose.clone()), &binds)
        .unwrap();
    assert_eq!(out.past, 2, "window 1 + $rose history 1");
    let mon = emit_monitor("mon", &named("p_trig2", trig_rose), &binds).unwrap();
    assert_eq!(mon.past, 2);

    // Liveness operand refuses by name on both routes.
    let live = named(
        "p_live",
        Prop::triggered(Prop::StrongEventually(Box::new(leaf("a")))),
    );
    let e = emit_monitor("mon", &live, &binds).err().unwrap();
    assert!(e.contains(".triggered operand"), "{e}");
    let e = emit_native_sva("chk", &live, &binds).err().unwrap();
    assert!(e.contains(".triggered operand"), "{e}");
    println!("tail monitor/native text as expected");
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "ratchet-sva-tail-{tag}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Monitor RTL vs evaluator and native SVA under
/// Verilator, exact cycles. .triggered decides at the
/// attempt cycle (window 0) once past depth is
/// reached; $isunknown is the 2-state verdict (false).
#[test]
fn tail_monitor_native_differential() {
    // (name, prop, rows of (a, b, count))
    let rows: Vec<[u128; 3]> = vec![
        [0, 0, 0],
        [1, 0, 2],
        [0, 1, 3],
        [1, 0, 0],
        [0, 1, 5],
        [0, 0, 0],
        [1, 0, 1],
        [1, 1, 0],
        [0, 0, 0],
        [0, 0, 4],
        [1, 0, 0],
        [0, 1, 0],
        [0, 0, 0],
        [0, 0, 0],
    ];
    let cases: Vec<(&str, Prop)> = vec![
        (
            "trig_goto",
            Prop::triggered(Prop::Goto(Box::new(leaf("a")), 2, 4)),
        ),
        (
            "trig_noncons",
            Prop::triggered(Prop::NonConsecutive(Box::new(leaf("a")), 2, 4)),
        ),
        (
            "trig_seq",
            Prop::triggered(Prop::And(vec![
                leaf("a"),
                Prop::Delay(1, Box::new(leaf("b"))),
            ])),
        ),
        (
            "trig_rose",
            Prop::triggered(Prop::And(vec![
                Prop::rose("a"),
                Prop::Delay(1, Box::new(leaf("b"))),
            ])),
        ),
        (
            "trig_firstmatch",
            Prop::triggered(Prop::FirstMatch(Box::new(Prop::DelayRange(
                0,
                4,
                Box::new(leaf("a")),
            )))),
        ),
        ("isunknown_assert", Prop::isunknown("count")),
        (
            "not_isunknown",
            Prop::Not(Box::new(Prop::isunknown("count"))),
        ),
    ];
    let binds = vec![binding("a", 1), binding("b", 1), binding("count", 4)];
    let cycles = rows.len() + 4;
    let mut design = String::new();
    let mut tb = String::new();
    tb.push_str("`timescale 1ns/1ps\nmodule tb;\n    logic clk = 0;\n    logic rst = 1;\n");
    let mut pasts = Vec::new();
    for (i, (name, prop)) in cases.iter().enumerate() {
        let named = NamedProp {
            kind: PropKind::Assert,
            name: Some(name.to_string()),
            prop: prop.clone(),
            form: ratchet_formal::prop::StmtForm::Property,
            action: None,
        };
        let mon = emit_monitor(&format!("mon{i}"), &named, &binds).unwrap();
        let nat = emit_native_sva(&format!("chk{i}"), &named, &binds).unwrap();
        assert_eq!(mon.past, nat.past, "case {name} past depth");
        assert_eq!(mon.window, 0, "case {name} window");
        pasts.push(mon.past as usize);
        design.push_str(&mon.sv);
        design.push_str(&nat.sv);
        tb.push_str(&format!(
            "    logic a{i} = 0, b{i} = 0;\n    logic [3:0] count{i} = 0;\n    logic bad{i}, hit{i}, valid{i};\n"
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
                "        a{i} = {}; b{i} = {}; count{i} = {};\n",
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
        "tail_monitor_native_differential",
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
    // Evaluator expectation on the zero-padded trace:
    // attempts at t >= past decide at t (window 0).
    let padded: Vec<BTreeMap<String, u128>> = (0..cycles + 8)
        .map(|cyc| {
            let row = rows.get(cyc).copied().unwrap_or([0, 0, 0]);
            BTreeMap::from([
                ("a".to_string(), row[0]),
                ("b".to_string(), row[1]),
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
            "tail differential {name}: past={} monitor bad {:?} == evaluator, native fail {:?}",
            pasts[i], mon_bad[i], sva_fail[i]
        );
    }
}
