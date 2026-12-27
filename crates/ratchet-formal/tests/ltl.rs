//! Full LTL (2026-12-25): s_eventually / always (G) /
//! s_until / weak until — evaluator three-valued finite
//! semantics, combinator + sva! surface, native SVA
//! emission with Verilator differential, monitor/SMT
//! named refusals, ranking-function discharge with
//! mutation controls. Tool/solver absence is
//! skip-with-lines (failure under the REQUIRE gates).

use ratchet_formal::ltl::{
    prove_eventually_ranked, prove_strong_until_ranked, prove_weak_until,
};
use ratchet_formal::prop::{parse_prop, NamedProp, Prop, PropKind};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::sv::{
    emit_monitor, emit_native_sva, run_tool, tool_gate, BoundClass, BoundLeaf,
    Timing,
};
use ratchet_formal::ts::{TransitionSystem, Var};
use ratchet_formal::solver_gate;
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::time::Duration;

fn leaf(name: &str) -> Prop {
    Prop::leaf(name)
}

fn rows(spec: &[&[(&str, u128)]]) -> Vec<BTreeMap<String, u128>> {
    spec.iter()
        .map(|r| r.iter().map(|(k, v)| (k.to_string(), *v)).collect())
        .collect()
}

#[test]
fn ltl_evaluator_finite_semantics() {
    // req |-> s_eventually grant: discharged at cycle 2.
    let p = Prop::Overlap(
        Box::new(leaf("req")),
        Box::new(Prop::StrongEventually(Box::new(leaf("grant")))),
    );
    let trace = rows(&[
        &[("req", 1), ("grant", 0)],
        &[("req", 0), ("grant", 0)],
        &[("req", 0), ("grant", 1)],
        &[("req", 0), ("grant", 0)],
    ]);
    assert_eq!(p.eval(&trace, 0), Some(true));
    assert_eq!(p.check_trace(&trace), None);
    // Pending at trace end: undecided, never a pass.
    let pending = rows(&[&[("req", 1), ("grant", 0)], &[("req", 0), ("grant", 0)]]);
    assert_eq!(p.eval(&pending, 0), None);
    assert!(p.undecided_attempts(&pending) >= 1);
    assert_eq!(p.check_trace(&pending), None, "pending is not a violation");

    // Fairness G F grant: never passes finitely; fails
    // only via decided-false inner (here: none).
    let fair = Prop::StrongAlways(Box::new(Prop::StrongEventually(Box::new(
        leaf("grant"),
    ))));
    assert_eq!(fair.eval(&trace, 0), None);
    // G safety body: decided false fails at that attempt.
    let g = Prop::StrongAlways(Box::new(Prop::cmp("count", "<=", 2)));
    let bad = rows(&[&[("count", 1)], &[("count", 3)]]);
    assert_eq!(g.eval(&bad, 0), Some(false));
    let ok = rows(&[&[("count", 1)], &[("count", 2)]]);
    assert_eq!(g.eval(&ok, 0), None, "G unconfirmed finitely");

    // busy s_until done.
    let u = Prop::StrongUntil(Box::new(leaf("busy")), Box::new(leaf("done")));
    let t = rows(&[
        &[("busy", 1), ("done", 0)],
        &[("busy", 1), ("done", 0)],
        &[("busy", 0), ("done", 1)],
    ]);
    assert_eq!(u.eval(&t, 0), Some(true));
    // busy drops before done: decided false.
    let t = rows(&[&[("busy", 1), ("done", 0)], &[("busy", 0), ("done", 0)]]);
    assert_eq!(u.eval(&t, 0), Some(false));
    // busy holds to trace end, done never: strong open.
    let t = rows(&[&[("busy", 1), ("done", 0)], &[("busy", 1), ("done", 0)]]);
    assert_eq!(u.eval(&t, 0), None);
    // Weak until same trace: also unconfirmed finitely,
    // but decided false on the drop trace.
    let w = Prop::WeakUntil(Box::new(leaf("busy")), Box::new(leaf("done")));
    assert_eq!(w.eval(&t, 0), None);
    let drop = rows(&[&[("busy", 1), ("done", 0)], &[("busy", 0), ("done", 0)]]);
    assert_eq!(w.eval(&drop, 0), Some(false));

    assert!(p.is_liveness() && fair.is_liveness() && u.is_liveness());
    assert_eq!(p.window(), None);
    println!("LTL evaluator: discharged/pending/decided-false exact");
}

#[test]
fn ltl_surface_and_refusals() {
    // Combinator surface via attribute-token parser.
    let e: syn::Expr = syn::parse_str("overlap(req, s_eventually(grant))").unwrap();
    assert_eq!(
        parse_prop(&e).unwrap(),
        Prop::Overlap(
            Box::new(leaf("req")),
            Box::new(Prop::StrongEventually(Box::new(leaf("grant"))))
        )
    );
    let e: syn::Expr = syn::parse_str("s_always(s_eventually(grant))").unwrap();
    assert_eq!(
        parse_prop(&e).unwrap(),
        Prop::StrongAlways(Box::new(Prop::StrongEventually(Box::new(leaf(
            "grant"
        )))))
    );
    let e: syn::Expr = syn::parse_str("s_until(busy, done)").unwrap();
    assert!(matches!(parse_prop(&e).unwrap(), Prop::StrongUntil(..)));
    let e: syn::Expr = syn::parse_str("weak_until(busy, done)").unwrap();
    assert!(matches!(parse_prop(&e).unwrap(), Prop::WeakUntil(..)));

    // sva! DSL: SVA spellings.
    let props = ratchet::sva! {
        census(req, grant, busy, done);
        assert property (@(posedge clk) req |-> s_eventually grant);
        assert property (@(posedge clk) always s_eventually grant);
        assert property (@(posedge clk) busy s_until done);
        assert property (@(posedge clk) busy until done);
        assume property (@(posedge clk) always s_eventually grant);
    };
    assert_eq!(props.len(), 5);
    assert_eq!(
        props[0].prop,
        Prop::Overlap(
            Box::new(leaf("req")),
            Box::new(Prop::StrongEventually(Box::new(leaf("grant"))))
        )
    );
    assert_eq!(
        props[1].prop,
        Prop::StrongAlways(Box::new(Prop::StrongEventually(Box::new(leaf(
            "grant"
        )))))
    );
    assert!(matches!(props[2].prop, Prop::StrongUntil(..)));
    assert!(matches!(props[3].prop, Prop::WeakUntil(..)));
    assert_eq!(props[4].kind, PropKind::Assume);

    // SVA s_always (bounded-range only) stays refused.
    let err = ratchet_derive::expand_sva(
        "census(grant); assert property (@(posedge clk) s_always grant);"
            .parse()
            .unwrap(),
    )
    .expect_err("s_always must refuse");
    assert!(err.to_string().contains("s_always"), "{err}");

    // Monitor + SMT compilation refuse liveness by name.
    let binds = vec![binding("req"), binding("grant")];
    let named = NamedProp {
        kind: PropKind::Assert,
        name: Some("resp".into()),
        prop: props[0].prop.clone(),
        form: ratchet_formal::prop::StmtForm::Property,
        action: None,
    };
    let e = emit_monitor("mon", &named, &binds).err().unwrap();
    assert!(e.contains("liveness"), "{e}");
    let ts = counter_ts(false);
    let mut ts = ts;
    ts.leaves.insert(
        "grant".into(),
        Expr::eq(Expr::int_var("count"), Expr::int(0)),
    );
    let e = Prop::StrongEventually(Box::new(leaf("grant")))
        .compile_at(&ts, 0, 4)
        .err()
        .unwrap();
    assert!(e.contains("liveness"), "{e}");
    println!("LTL surface parses; monitor/SMT refusals named");
}

fn binding(leaf: &str) -> BoundLeaf {
    BoundLeaf {
        leaf: leaf.to_string(),
        class: BoundClass::CalleeCalled,
        sort: Sort::Bv(1),
        width: 1,
        timing: Timing::Comb,
        expr: leaf.to_string(),
        init: 0,
        uninit: false,
    }
}

/// Counter TS: count (Int) decrements to 0; goal is
/// count == 0. With `gated`, decrement only when the
/// `fair` input is asserted (fairness fixture).
fn counter_ts(gated: bool) -> TransitionSystem {
    let count = Expr::int_var("count");
    let dec = Expr::ite(
        Expr::ugt(count.clone(), Expr::int(0)),
        Expr::sub(count.clone(), Expr::int(1)),
        Expr::int(0),
    );
    let next = if gated {
        Expr::ite(
            Expr::eq(Expr::int_var("fair"), Expr::int(1)),
            dec,
            count.clone(),
        )
    } else {
        dec
    };
    TransitionSystem {
        name: "counter".into(),
        state: vec![Var {
            name: "count".into(),
            sort: Sort::Int,
        }],
        inputs: if gated {
            vec![Var {
                name: "fair".into(),
                sort: Sort::Int,
            }]
        } else {
            vec![]
        },
        init: vec![("count".into(), Expr::int(3))],
        step: vec![],
        constraints: vec![],
        next_state: vec![("count".into(), next)],
        post_commit: vec![],
        outputs: vec![],
        leaves: BTreeMap::new(),
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    }
}

#[test]
fn ltl_ranking_discharge_and_mutations() {
    if !solver_gate("ltl_ranking_discharge") {
        return;
    }
    let inv = Expr::and(vec![
        Expr::uge(Expr::int_var("count"), Expr::int(0)),
        Expr::ule(Expr::int_var("count"), Expr::int(10)),
    ]);
    let goal = Expr::eq(Expr::int_var("count"), Expr::int(0));
    let rank = Expr::int_var("count");
    let ts = counter_ts(false);
    let proof = prove_eventually_ranked(&ts, &inv, &goal, &rank, &Expr::Bool(true), None);
    println!("eventually: {}", proof.summary());
    assert!(proof.proven(), "{}", proof.summary());
    assert!(proof.assumptions.is_empty());

    // Strong until: count>0 holds until count==0.
    let hold = Expr::ugt(Expr::int_var("count"), Expr::int(0));
    let proof = prove_strong_until_ranked(
        &ts,
        &inv,
        &hold,
        &goal,
        &rank,
        &Expr::Bool(true),
        None,
    );
    println!("s_until: {}", proof.summary());
    assert!(proof.proven(), "{}", proof.summary());

    // Weak until safety leg.
    let proof = prove_weak_until(&ts, &inv, &hold, &goal);
    assert!(proof.proven(), "{}", proof.summary());

    // Mutation: rank that does not decrease (constant)
    // must not prove; rank-decreases leg SAT.
    let proof = prove_eventually_ranked(
        &ts,
        &inv,
        &goal,
        &Expr::int(7),
        &Expr::Bool(true),
        None,
    );
    println!("mutation const rank: {}", proof.summary());
    assert!(!proof.proven());
    assert!(
        proof
            .obligations
            .iter()
            .any(|o| o.name == "rank-decreases" && (o.result.0.is_sat() || o.result.1.is_sat())),
        "const-rank mutation must be SAT on rank-decreases"
    );

    // Fairness: gated counter proves only modulo the
    // named fairness assumption.
    let ts = counter_ts(true);
    let fair = Expr::eq(Expr::int_var("fair"), Expr::int(1));
    let proof = prove_eventually_ranked(
        &ts,
        &inv,
        &goal,
        &rank,
        &fair,
        Some("fair: decrement enabled every tick"),
    );
    println!("fairness: {}", proof.summary());
    assert!(proof.proven(), "{}", proof.summary());
    assert_eq!(proof.assumptions.len(), 1);
    // Without fairness the same system must not prove.
    let proof = prove_eventually_ranked(&ts, &inv, &goal, &rank, &Expr::Bool(true), None);
    println!("no fairness: {}", proof.summary());
    assert!(!proof.proven(), "gated counter without fairness must not prove");
}

#[test]
fn ltl_native_sva_text_and_verilator() {
    let binds = vec![
        binding("req"),
        binding("grant"),
        binding("busy"),
        binding("done"),
    ];
    let cases: Vec<(NamedProp, &str)> = vec![
        (
            NamedProp {
                kind: PropKind::Assert,
                name: Some("resp".into()),
                prop: Prop::Overlap(
                    Box::new(leaf("req")),
                    Box::new(Prop::StrongEventually(Box::new(leaf("grant")))),
                ),
                form: ratchet_formal::prop::StmtForm::Property,
                action: None,
            },
            "s_eventually",
        ),
        (
            NamedProp {
                kind: PropKind::Assert,
                name: Some("fair".into()),
                prop: Prop::StrongAlways(Box::new(Prop::StrongEventually(
                    Box::new(leaf("grant")),
                ))),
                form: ratchet_formal::prop::StmtForm::Property,
                action: None,
            },
            "always (s_eventually",
        ),
        (
            NamedProp {
                kind: PropKind::Assert,
                name: Some("until_p".into()),
                prop: Prop::StrongUntil(Box::new(leaf("busy")), Box::new(leaf("done"))),
                form: ratchet_formal::prop::StmtForm::Property,
                action: None,
            },
            "s_until",
        ),
        (
            NamedProp {
                kind: PropKind::Assert,
                name: Some("wuntil_p".into()),
                prop: Prop::WeakUntil(Box::new(leaf("busy")), Box::new(leaf("done"))),
                form: ratchet_formal::prop::StmtForm::Property,
                action: None,
            },
            "until",
        ),
    ];
    let mut design = String::new();
    for (i, (named, needle)) in cases.iter().enumerate() {
        let out = emit_native_sva(&format!("chk{i}"), named, &binds).unwrap();
        assert!(out.property.contains(needle), "{} lacks {needle}", out.property);
        assert!(out.liveness, "liveness flag");
        assert_eq!(out.window, u32::MAX, "unbounded window sentinel");
        design.push_str(&out.sv);
    }
    // Directed trace: req/busy at 0, grant/done at 2,
    // idle to 4. Satisfied attempts pass at cycle 2;
    // fairness + until attempts still pending fail at
    // $finish (Verilator strong-attempt semantics,
    // checked 2026-12-25). Evaluator agrees: resp
    // attempt 0 Some(true), fair attempt 0 None.
    let tb = "`timescale 1ns/1ps\nmodule tb;\n    logic clk = 0; logic rst = 1;\n    logic req = 0, grant = 0, busy = 0, done = 0;\n    chk0 u0 (.clk(clk), .rst(rst), .in_req(req), .in_grant(grant));\n    chk1 u1 (.clk(clk), .rst(rst), .in_grant(grant));\n    chk2 u2 (.clk(clk), .rst(rst), .in_busy(busy), .in_done(done));\n    chk3 u3 (.clk(clk), .rst(rst), .in_busy(busy), .in_done(done));\n    initial begin\n        #2 clk = 1; #5 clk = 0; rst = 0;\n        req = 1; busy = 1; #4; #1 clk = 1; #5 clk = 0;\n        req = 0; busy = 1; #4; #1 clk = 1; #5 clk = 0;\n        busy = 0; grant = 1; done = 1; #4; #1 clk = 1; #5 clk = 0;\n        grant = 0; done = 0; #4; #1 clk = 1; #5 clk = 0;\n        #4; #1 clk = 1; #5 clk = 0;\n        $finish;\n    end\nendmodule\n";
    let dir: PathBuf =
        std::env::temp_dir().join(format!("ratchet-ltl-sva-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("design.sv"), &design).unwrap();
    std::fs::write(dir.join("tb.sv"), tb).unwrap();
    let Some(verilator) = tool_gate("ltl_native_sva", "RATCHET_FORMAL_VERILATOR", "verilator")
    else {
        return;
    };
    let build = run_tool(
        &verilator,
        &[
            "--binary",
            "--assert",
            "-Wno-fatal",
            "-DRATCHET_NATIVE_SVA_REPORT",
            "-j",
            "2",
            "--top-module",
            "tb",
            "-Mdir",
            "obj",
            "design.sv",
            "tb.sv",
        ],
        &dir,
        Duration::from_secs(300),
    );
    assert!(build.success, "verilator build:\n{}\n{}", build.stdout, build.stderr);
    let run = run_tool(&dir.join("obj/Vtb"), &[], &dir, Duration::from_secs(60));
    assert!(run.success, "verilator run:\n{}\n{}", run.stdout, run.stderr);
    println!("{}", run.stdout);
    assert!(
        run.stdout.contains("RATCHET_SVA_PASS resp cyc=2"),
        "resp discharged at cycle 2: {}",
        run.stdout
    );
    assert!(
        run.stdout.contains("RATCHET_SVA_FAIL fair"),
        "pending fairness attempt fails at $finish: {}",
        run.stdout
    );
    assert!(
        !run.stdout.contains("RATCHET_SVA_FAIL resp"),
        "resp must not fail: {}",
        run.stdout
    );
}
