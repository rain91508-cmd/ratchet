//! Unbounded goto (2026-12-26): `p[->n]` / `p[->n:$]`
//! liveness repetition. Evaluator three-valued finite
//! semantics (true at the n-th occurrence, undecided
//! before, never false finitely), combinator + sva!
//! surface, monitor/SMT named refusals, native SVA
//! spelling with Verilator differential, ranking
//! discharge (`prove_goto_ranked`) with mutation
//! controls. Tool/solver absence is skip-with-lines
//! (failure under the REQUIRE gates).

use ratchet_formal::ltl::prove_goto_ranked;
use ratchet_formal::prop::{parse_prop, NamedProp, Prop, PropKind};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::sv::{
    emit_monitor, emit_native_sva, run_tool, tool_gate, BoundClass, BoundLeaf,
    Timing,
};
use ratchet_formal::ts::{TransitionSystem, Var};
use ratchet_formal::solver_gate;
use std::collections::{BTreeMap, BTreeSet};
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
fn named(name: &str, kind: PropKind, prop: Prop) -> NamedProp {
    NamedProp {
        kind,
        name: Some(name.to_string()),
        prop,
        form: ratchet_formal::prop::StmtForm::Property,
        action: None,
    }
}

#[test]
fn unbounded_goto_evaluator() {
    // a at cycles 1, 3, 6.
    let trace = rows(&[
        &[("a", 0), ("req", 1)],
        &[("a", 1), ("req", 0)],
        &[("a", 0), ("req", 0)],
        &[("a", 1), ("req", 0)],
        &[("a", 0), ("req", 1)],
        &[("a", 0), ("req", 0)],
        &[("a", 1), ("req", 0)],
        &[("a", 0), ("req", 0)],
    ]);
    let g2 = Prop::GotoUnbounded(Box::new(leaf("a")), 2);
    assert!(g2.is_liveness());
    assert_eq!(g2.window(), None);
    // Match ends at the 2nd occurrence, whenever it comes.
    assert_eq!(g2.eval(&trace, 0), Some(true));
    assert_eq!(g2.match_ends(&trace, 0), (BTreeSet::from([3]), false));
    assert_eq!(g2.match_ends(&trace, 2).0, BTreeSet::from([6]));
    // Only one occurrence left: undecided, never false.
    assert_eq!(g2.eval(&trace, 4), None);
    assert_eq!(g2.eval(&trace[..2], 0), None);
    let never = rows(&[&[("a", 0)], &[("a", 0)], &[("a", 0)]]);
    assert_eq!(g2.eval(&never, 0), None);
    assert_eq!(g2.check_trace(&never), None, "pending is not a violation");
    assert_eq!(g2.undecided_attempts(&never), 3);
    // Count distinguishes: 3rd occurrence ends at 6,
    // 4th never arrives in-trace (undecided).
    let g3 = Prop::GotoUnbounded(Box::new(leaf("a")), 3);
    assert_eq!(g3.match_ends(&trace, 0).0, BTreeSet::from([6]));
    assert_eq!(
        Prop::GotoUnbounded(Box::new(leaf("a")), 4).eval(&trace, 0),
        None
    );
    // Mutation control: the bounded form decides false
    // where the unbounded form is still pending/true.
    assert_eq!(
        Prop::Goto(Box::new(leaf("a")), 2, 2).eval(&trace, 0),
        Some(false),
        "cycle-bounded [->2 within 2] false; unbounded [->2] true at 3"
    );
    // Response form: req |-> a[->2] discharged for the
    // req at 0, pending for the req at 4.
    let resp = Prop::Overlap(Box::new(leaf("req")), Box::new(g2.clone()));
    assert_eq!(resp.eval(&trace, 0), Some(true));
    assert_eq!(resp.eval(&trace, 4), None);
    println!("unbounded goto evaluator: ends exact, pending undecided");
}

#[test]
fn unbounded_goto_surface_and_refusals() {
    // Combinator surface.
    let e: syn::Expr = syn::parse_str("goto_unbounded(a, 2)").unwrap();
    assert_eq!(
        parse_prop(&e).unwrap(),
        Prop::GotoUnbounded(Box::new(leaf("a")), 2)
    );
    // sva! spellings: [->n] and [->n:$] identical AST.
    let props = ratchet::sva! {
        census(a, req);
        g: assert property (@(posedge clk) a[->2]);
        h: assert property (@(posedge clk) a[->2:$]);
        r: assert property (@(posedge clk) req |-> a[->2]);
        c: cover property (@(posedge clk) a[->3]);
    };
    assert_eq!(props.len(), 4);
    assert_eq!(props[0].prop, Prop::GotoUnbounded(Box::new(leaf("a")), 2));
    assert_eq!(props[0].prop, props[1].prop);
    assert!(matches!(props[2].prop, Prop::Overlap(..)));
    assert_eq!(props[3].kind, PropKind::Cover);

    // Combinator refusals by name.
    for (text, needle) in [
        ("goto_unbounded(a, 0)", "count 0"),
        ("goto_unbounded(a, 65)", "cap 64"),
        ("goto_unbounded(s_eventually(a), 2)", "not a bounded sequence"),
        ("intersect(goto_unbounded(a, 2), b)", "not a bounded sequence"),
        ("throughout(b, goto_unbounded(a, 2))", "not a bounded sequence"),
        ("within(goto_unbounded(a, 2), delay(2, b))", "not a bounded sequence"),
        ("first_match(goto_unbounded(a, 2))", "not a bounded sequence"),
        ("triggered(goto_unbounded(a, 2))", "not a bounded nonempty sequence"),
    ] {
        let e: syn::Expr = syn::parse_str(text).unwrap();
        let err = parse_prop(&e).expect_err(text);
        assert!(err.contains(needle), "{text}: {err}");
    }
    // sva! refusals by name: bad counts (unbounded
    // non-consecutive [=n]/[=n:$] supported since the
    // 2026-12-27 repetition completion).
    for (text, needle) in [
        ("census(a); assert property (@(posedge clk) a[=0]);", "count"),
        ("census(a); assert property (@(posedge clk) a[=65:$]);", "count"),
        ("census(a); assert property (@(posedge clk) a[->0]);", "count"),
        ("census(a); assert property (@(posedge clk) a[->65]);", "cap 64"),
    ] {
        let err = ratchet_derive::expand_sva(text.parse().unwrap())
            .expect_err(text);
        assert!(err.to_string().contains(needle), "{text}: {err}");
    }

    // Bounded-end operators over unbounded goto refuse
    // at breadth validation / emission (sva! builds the
    // AST; the refusal names the bounded-sequence rule).
    let inter = ratchet::sva! {
        census(a, b);
        i: assert property (@(posedge clk) a[->2] intersect ##[1:3] b);
    };
    let e = inter[0].prop.breadth_error().unwrap();
    assert!(e.contains("bounded sequence"), "{e}");
    let e = emit_native_sva(
        "chk",
        &named("i", PropKind::Assert, inter[0].prop.clone()),
        &[binding("a"), binding("b")],
    )
    .err()
    .unwrap();
    assert!(e.contains("bounded sequence"), "{e}");

    // Monitor RTL and SMT compilation refuse by name.
    let binds = vec![binding("a"), binding("req")];
    let g2 = Prop::GotoUnbounded(Box::new(leaf("a")), 2);
    let e = emit_monitor("mon", &named("g", PropKind::Assert, g2.clone()), &binds)
        .err()
        .unwrap();
    assert!(e.contains("unbounded goto"), "{e}");
    let ts = cyclic_counter_ts();
    let mut ts = ts;
    ts.leaves.insert(
        "a".into(),
        Expr::eq(Expr::int_var("count"), Expr::int(0)),
    );
    let e = g2.compile_at(&ts, 0, 8).err().unwrap();
    assert!(e.contains("unbounded goto"), "{e}");
    assert!(e.contains("prove_goto_ranked"), "{e}");

    // Native SVA spells [->n] natively, liveness window.
    let out = emit_native_sva("chk", &named("g", PropKind::Assert, g2), &binds)
        .unwrap();
    assert!(out.property.contains("[->2]"), "{}", out.property);
    assert!(out.liveness);
    assert_eq!(out.window, u32::MAX);
    // Temporal operand has no native goto form: refused.
    let temporal = Prop::GotoUnbounded(
        Box::new(Prop::Delay(1, Box::new(leaf("a")))),
        2,
    );
    let e = emit_native_sva("chk", &named("g", PropKind::Assert, temporal), &binds)
        .err()
        .unwrap();
    assert!(e.contains("boolean"), "{e}");
    println!("unbounded goto surface: parses, refusals named, native [->n]");
}

/// Cyclic counter: count 3 -> 2 -> 1 -> 0 -> 3 ...
/// Occurrence is count == 0, rank is count (resets
/// upward on the occurrence tick, per-occurrence
/// countdown).
fn cyclic_counter_ts() -> TransitionSystem {
    let count = Expr::int_var("count");
    let next = Expr::ite(
        Expr::ugt(count.clone(), Expr::int(0)),
        Expr::sub(count.clone(), Expr::int(1)),
        Expr::int(3),
    );
    TransitionSystem {
        name: "cyclic_counter".into(),
        state: vec![Var {
            name: "count".into(),
            sort: Sort::Int,
        }],
        inputs: vec![],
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
fn unbounded_goto_ranking_and_mutations() {
    if !solver_gate("unbounded_goto_ranking") {
        return;
    }
    let inv = Expr::and(vec![
        Expr::uge(Expr::int_var("count"), Expr::int(0)),
        Expr::ule(Expr::int_var("count"), Expr::int(3)),
    ]);
    let occurrence = Expr::eq(Expr::int_var("count"), Expr::int(0));
    let rank = Expr::int_var("count");
    let ts = cyclic_counter_ts();
    // count == 0 [->2]: two occurrences eventually,
    // rank resets 0 -> 3 on occurrence ticks.
    let proof = prove_goto_ranked(
        &ts,
        &inv,
        &occurrence,
        2,
        &rank,
        &Expr::Bool(true),
        None,
    );
    println!("goto[->2]: {}", proof.summary());
    assert!(proof.proven(), "{}", proof.summary());
    assert!(proof.assumptions.is_empty());
    // Any count discharges by the same induction.
    let proof = prove_goto_ranked(
        &ts,
        &inv,
        &occurrence,
        5,
        &rank,
        &Expr::Bool(true),
        None,
    );
    assert!(proof.proven(), "{}", proof.summary());
    // Count 0 refuses by name in the verdict.
    let proof = prove_goto_ranked(
        &ts,
        &inv,
        &occurrence,
        0,
        &rank,
        &Expr::Bool(true),
        None,
    );
    println!("goto[->0]: {}", proof.summary());
    assert!(!proof.proven());
    assert!(
        proof.obligations.iter().any(|o| {
            o.name == "goto-count-positive"
                && o.result.0.is_sat()
                && o.result.1.is_sat()
        }),
        "count-0 leg must be SAT on both engines"
    );
    // Mutation: constant rank does not decrease.
    let proof = prove_goto_ranked(
        &ts,
        &inv,
        &occurrence,
        2,
        &Expr::int(7),
        &Expr::Bool(true),
        None,
    );
    println!("mutation const rank: {}", proof.summary());
    assert!(!proof.proven());
    assert!(
        proof.obligations.iter().any(|o| {
            o.name == "rank-decreases"
                && (o.result.0.is_sat() || o.result.1.is_sat())
        }),
        "const-rank mutation must be SAT on rank-decreases"
    );
    // Mutation: stuck counter never reaches occurrence
    // from count == 3; ranking must not prove.
    let mut stuck = cyclic_counter_ts();
    stuck.next_state = vec![("count".into(), Expr::int_var("count"))];
    let proof = prove_goto_ranked(
        &stuck,
        &inv,
        &occurrence,
        1,
        &rank,
        &Expr::Bool(true),
        None,
    );
    println!("mutation stuck: {}", proof.summary());
    assert!(!proof.proven(), "stuck counter must not prove");
}

#[test]
fn unbounded_goto_native_differential() {
    // a at cycles 1, 3, 6; req at 0; b never.
    // cover a[->2]: attempts 0,1 end at 3; attempts
    // 2,3 end at 6. assert req |-> a[->2] passes at 3.
    // assert b[->1]: every attempt pending and does
    // NOT fail at $finish -- an SVA sequence property
    // is weak (checked Verilator 5.055), matching the
    // evaluator's undecided/never-false. Evaluator
    // agrees: cover match ends {3} from 0, {6} from 2;
    // response Some(true) at 0; b[->1] None everywhere.
    let binds = vec![binding("a"), binding("req"), binding("b")];
    let cases = vec![
        named(
            "cov",
            PropKind::Cover,
            Prop::GotoUnbounded(Box::new(leaf("a")), 2),
        ),
        named(
            "resp",
            PropKind::Assert,
            Prop::Overlap(
                Box::new(leaf("req")),
                Box::new(Prop::GotoUnbounded(Box::new(leaf("a")), 2)),
            ),
        ),
        named(
            "pend",
            PropKind::Assert,
            Prop::GotoUnbounded(Box::new(leaf("b")), 1),
        ),
    ];
    let mut design = String::new();
    for (i, case) in cases.iter().enumerate() {
        let out = emit_native_sva(&format!("chk{i}"), case, &binds).unwrap();
        assert!(out.property.contains("[->"), "{}", out.property);
        assert!(out.liveness && out.window == u32::MAX);
        design.push_str(&out.sv);
    }
    // (a, req) per cycle; b stays 0.
    let trace: [(u128, u128); 8] = [
        (0, 1),
        (1, 0),
        (0, 0),
        (1, 0),
        (0, 0),
        (0, 0),
        (1, 0),
        (0, 0),
    ];
    let mut tb = String::new();
    tb.push_str(
        "`timescale 1ns/1ps\nmodule tb;\n    logic clk = 0; logic rst = 1;\n    logic a = 0, req = 0, b = 0;\n",
    );
    tb.push_str("    chk0 u0 (.clk(clk), .rst(rst), .in_a(a));\n");
    tb.push_str("    chk1 u1 (.clk(clk), .rst(rst), .in_a(a), .in_req(req));\n");
    tb.push_str("    chk2 u2 (.clk(clk), .rst(rst), .in_b(b));\n");
    tb.push_str("    initial begin\n        #2 clk = 1; #5 clk = 0; rst = 0;\n");
    for (av, rv) in trace {
        tb.push_str(&format!(
            "        a = {av}; req = {rv}; #4; #1 clk = 1; #5 clk = 0;\n"
        ));
    }
    tb.push_str("        $finish;\n    end\nendmodule\n");
    let Some(verilator) = tool_gate(
        "unbounded_goto_native_differential",
        "RATCHET_FORMAL_VERILATOR",
        "verilator",
    ) else {
        return;
    };
    let dir: PathBuf = std::env::temp_dir()
        .join(format!("ratchet-unbounded-goto-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("design.sv"), &design).unwrap();
    std::fs::write(dir.join("tb.sv"), &tb).unwrap();
    let build = run_tool(
        &verilator,
        &[
            "--binary",
            "--assert",
            "--coverage",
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
    assert!(
        build.success,
        "verilator build failed:\n{}\n{}",
        build.stdout, build.stderr
    );
    let run = run_tool(&dir.join("obj/Vtb"), &[], &dir, Duration::from_secs(60));
    assert!(run.success, "verilator run failed:\n{}\n{}", run.stdout, run.stderr);
    println!("{}", run.stdout);
    let hits: BTreeSet<usize> = run
        .stdout
        .lines()
        .filter_map(|l| l.strip_prefix("RATCHET_SVA_HIT cov cyc="))
        .map(|c| c.trim().parse().unwrap())
        .collect();
    assert_eq!(hits, BTreeSet::from([3, 6]), "cover hits: {}", run.stdout);
    assert!(
        run.stdout.contains("RATCHET_SVA_PASS resp cyc=3"),
        "resp discharged at 2nd a (cycle 3): {}",
        run.stdout
    );
    assert!(
        !run.stdout.contains("RATCHET_SVA_FAIL resp"),
        "resp must not fail: {}",
        run.stdout
    );
    assert!(
        !run.stdout.contains("RATCHET_SVA_FAIL pend"),
        "pending b[->1] is a weak sequence: no $finish failure: {}",
        run.stdout
    );
    println!("unbounded goto native differential: hits {{3,6}}, resp pass 3, pend weak-pending");
}
