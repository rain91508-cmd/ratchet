//! Multi-clock / checker authoring (2026-12-27):
//! `@(posedge clk2)` statement and nested clocks,
//! clocking blocks on other clocks, `.matched`, and
//! `checker name; ... endchecker` packaging are
//! authoring / native-SVA only -- the model has a
//! single tick, so evaluator/SMT/monitor refuse by
//! name and native emission spells the forms (extra
//! clock ports, `checker` declaration) for an
//! external formal/simulation tool. Differential:
//! surface AST = combinator AST, native text exact
//! spellings, route refusals named; mutation: clock
//! edge/signal changes move the native text, the
//! single-tick spelling stays identity.

use ratchet_formal::prop::{ClockEdge, NamedProp, Prop, PropKind};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::sv::{
    append_native_sva, emit_monitor, emit_native_checker, emit_native_sva,
    run_tool, tool_gate, BoundClass, BoundLeaf, NativeSvaConfig, Timing,
};
use std::path::PathBuf;
use std::time::Duration;
use ratchet_formal::ts::{TransitionSystem, Var};
use std::collections::BTreeMap;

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

fn bindings() -> Vec<BoundLeaf> {
    vec![binding("req"), binding("grant"), binding("reset")]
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

fn leaf(name: &str) -> Prop {
    Prop::leaf(name)
}

fn ts() -> TransitionSystem {
    let mut leaves = BTreeMap::new();
    for n in ["req", "grant", "reset"] {
        leaves.insert(n.to_string(), Expr::bool_var(n));
    }
    TransitionSystem {
        name: "mc".into(),
        state: vec![],
        inputs: vec![
            Var { name: "req".into(), sort: Sort::Bool },
            Var { name: "grant".into(), sort: Sort::Bool },
            Var { name: "reset".into(), sort: Sort::Bool },
        ],
        init: vec![],
        step: vec![],
        constraints: vec![],
        next_state: vec![],
        post_commit: vec![],
        outputs: vec![],
        leaves,
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    }
}

#[test]
fn surface_ast_is_combinator_ast() {
    let props = ratchet::sva! {
        census(req, grant, reset);
        p_stmt: assert property (@(posedge clk2) req |-> grant);
        p_nested: assert property (@(posedge clk) req |-> @(negedge clk2) grant);
        p_seq: assert property (@(posedge clk) req ##1 @(posedge clk2) grant);
        sequence hs; req ##1 grant; endsequence
        p_matched: assert property (@(posedge clk2) hs.matched |-> grant);
        clocking cb @(posedge clk2); endclocking
        p_cb: assert property (@cb req |-> @(posedge clk) grant);
        checker chk(input logic clk2, req, grant);
            p_in: assert property (@(posedge clk2) req |-> grant);
            p_in2: cover property (@(posedge clk) grant);
        endchecker : chk
    };
    assert_eq!(props.len(), 7);
    let overlap = Prop::Overlap(Box::new(leaf("req")), Box::new(leaf("grant")));
    assert_eq!(
        props[0].prop,
        Prop::clocked(ClockEdge::Posedge, "clk2", overlap.clone())
    );
    assert_eq!(
        props[1].prop,
        Prop::Overlap(
            Box::new(leaf("req")),
            Box::new(Prop::clocked(ClockEdge::Negedge, "clk2", leaf("grant")))
        )
    );
    assert_eq!(
        props[2].prop,
        Prop::Concat(
            Box::new(leaf("req")),
            1,
            Some(1),
            Box::new(Prop::clocked(ClockEdge::Posedge, "clk2", leaf("grant")))
        )
    );
    assert_eq!(
        props[3].prop,
        Prop::clocked(
            ClockEdge::Posedge,
            "clk2",
            Prop::Overlap(
                Box::new(Prop::matched(Prop::Concat(
                    Box::new(leaf("req")),
                    1,
                    Some(1),
                    Box::new(leaf("grant"))
                ))),
                Box::new(leaf("grant"))
            )
        )
    );
    // @cb resolves to its clocking event; nested
    // @(posedge clk) is the identity (no Clocked node).
    assert_eq!(
        props[4].prop,
        Prop::clocked(ClockEdge::Posedge, "clk2", overlap.clone())
    );
    assert_eq!(
        props[5].prop,
        Prop::in_checker(
            "chk",
            Prop::clocked(ClockEdge::Posedge, "clk2", overlap)
        )
    );
    assert_eq!(
        props[6].prop,
        Prop::in_checker("chk", leaf("grant"))
    );
    assert_eq!(props[6].kind, PropKind::Cover);

    // Single-tick spellings stay identity everywhere.
    let single = ratchet::sva! {
        census(req, grant);
        assert property (@(posedge clk) req |-> @(posedge clk) grant);
    };
    assert_eq!(
        single[0].prop,
        Prop::Overlap(Box::new(leaf("req")), Box::new(leaf("grant")))
    );
    assert!(single[0].prop.native_only_error().is_none());
}

#[test]
fn routes_refuse_by_name() {
    let ts = ts();
    let rows = vec![BTreeMap::from([
        ("req".to_string(), 1u128),
        ("grant".to_string(), 1u128),
        ("reset".to_string(), 0u128),
    ])];
    let cases: Vec<(&str, Prop, &str)> = vec![
        (
            "stmt_clock",
            Prop::clocked(ClockEdge::Posedge, "clk2", leaf("req")),
            "multi-clock clocking event @(posedge clk2) is native-SVA-only",
        ),
        (
            "nested_clock",
            Prop::Overlap(
                Box::new(leaf("req")),
                Box::new(Prop::clocked(ClockEdge::Negedge, "clk2", leaf("grant"))),
            ),
            "multi-clock clocking event @(negedge clk2) is native-SVA-only",
        ),
        (
            "matched",
            Prop::matched(leaf("req")),
            ".matched sequence method is native-SVA-only",
        ),
        (
            "checker",
            Prop::in_checker("chk", leaf("req")),
            "checker `chk` packaging is native-SVA-only",
        ),
    ];
    for (name, prop, needle) in &cases {
        // Evaluator: undecided, never a pass; checked
        // route refuses by name.
        assert_eq!(prop.eval(&rows, 0), None, "{name} eval");
        let e = prop.eval_checked(&rows, 0).unwrap_err();
        assert!(e.contains(needle), "{name} eval_checked: {e}");
        let e = prop.check_trace_checked(&rows).unwrap_err();
        assert!(e.contains(needle), "{name} check_trace_checked: {e}");
        // SMT: both compile forms refuse by name.
        let e = prop.compile_at(&ts, 0, 4).unwrap_err();
        assert!(e.contains(needle), "{name} compile_at: {e}");
        let e = prop.compile_hit_at(&ts, 0, 4).unwrap_err();
        assert!(e.contains(needle), "{name} compile_hit_at: {e}");
        // Monitor refuses by name.
        let e = emit_monitor("mon", &named(name, prop.clone()), &bindings())
            .map(|_| ())
            .unwrap_err();
        assert!(e.contains(needle), "{name} monitor: {e}");
        // No single-tick window.
        assert!(prop.window().is_none() || name == &"checker", "{name} window");
    }
    // Mutation control: the same body on the single
    // tick evaluates/compiles/monitors fine.
    let single = Prop::clocked(ClockEdge::Posedge, "clk", leaf("req"));
    assert_eq!(single.eval_checked(&rows, 0).unwrap(), Some(true));
    single.compile_at(&ts, 0, 4).unwrap();
    emit_monitor("mon", &named("single", single), &bindings()).unwrap();
}

#[test]
fn native_emission_spells_clocks_and_checker() {
    let binds = bindings();
    // Statement clock: extra port + spelled event.
    let p = named(
        "p_mc",
        Prop::clocked(
            ClockEdge::Posedge,
            "clk2",
            Prop::Overlap(Box::new(leaf("req")), Box::new(leaf("grant"))),
        ),
    );
    let out = emit_native_sva("dut_sva_p_mc", &p, &binds).unwrap();
    assert!(out.sv.contains("module dut_sva_p_mc ("), "{}", out.sv);
    assert!(out.sv.contains("input logic clk2"), "{}", out.sv);
    assert!(
        out.sv.contains("p_mc: assert property (@(posedge clk2)"),
        "{}",
        out.sv
    );
    assert_eq!(out.clocks, vec!["clk2".to_string()]);
    assert!(out.checker.is_none());
    assert_eq!(out.window, u32::MAX);

    // Nested clock + .matched spell natively.
    let p = named(
        "p_nested",
        Prop::Overlap(
            Box::new(Prop::matched(Prop::Concat(
                Box::new(leaf("req")),
                1,
                Some(1),
                Box::new(leaf("grant")),
            ))),
            Box::new(Prop::clocked(ClockEdge::Negedge, "clk2", leaf("grant"))),
        ),
    );
    let out = emit_native_sva("dut_sva_p_nested", &p, &binds).unwrap();
    assert!(out.property.contains(".matched"), "{}", out.property);
    assert!(out.property.contains("@(negedge clk2)"), "{}", out.property);
    assert_eq!(out.clocks, vec!["clk2".to_string()]);

    // Mutation: edge/signal changes move the text.
    let p2 = named(
        "p_mc",
        Prop::clocked(ClockEdge::Negedge, "clk3", leaf("req")),
    );
    let out2 = emit_native_sva("dut_sva_p_mc", &p2, &binds).unwrap();
    assert!(out2.sv.contains("input logic clk3"), "{}", out2.sv);
    assert!(out2.sv.contains("@(negedge clk3)"), "{}", out2.sv);
    assert!(!out2.sv.contains("clk2"), "{}", out2.sv);

    // Checker group: one declaration, both statements,
    // union ports.
    let props = ratchet::sva! {
        census(req, grant, reset);
        checker chk(input logic clk2, req, grant);
            p_a: assert property (@(posedge clk2) req |-> grant);
            p_b: cover property (@(posedge clk) grant);
        endchecker
    };
    let group: Vec<(NamedProp, Vec<BoundLeaf>)> =
        props.into_iter().map(|n| (n, binds.clone())).collect();
    let out = emit_native_checker("chk", &group).unwrap();
    assert!(out.sv.contains("checker chk ("), "{}", out.sv);
    assert!(out.sv.contains("input logic clk2"), "{}", out.sv);
    assert!(out.sv.contains("p_a: assert property (@(posedge clk2)"), "{}", out.sv);
    assert!(out.sv.contains("p_b: cover property (@(posedge clk)"), "{}", out.sv);
    assert!(out.sv.contains("endchecker"), "{}", out.sv);
    assert_eq!(out.checker.as_deref(), Some("chk"));
    assert_eq!(out.module, "chk");
    assert_eq!(out.clocks, vec!["clk2".to_string()]);

    // A statement outside the checker refuses by name.
    let stray = vec![(named("stray", leaf("req")), binds.clone())];
    let e = emit_native_checker("chk", &stray).map(|_| ()).unwrap_err();
    assert!(e.contains("not packaged in checker `chk`"), "{e}");

    // append_native_sva: grouped checker + bind with
    // clock connection; DUT text byte-identical prefix.
    let dut = "module dut (input logic clk, input logic rst, input logic clk2, input logic req, input logic grant, input logic reset);\nendmodule\n";
    let mut all = group.clone();
    all.push((
        named(
            "p_mc",
            Prop::clocked(ClockEdge::Posedge, "clk2", leaf("req")),
        ),
        binds.clone(),
    ));
    let text = append_native_sva(dut, "dut", &all, &NativeSvaConfig::enabled())
        .unwrap();
    assert!(text.starts_with(dut), "{text}");
    assert_eq!(text.matches("checker chk (").count(), 1, "{text}");
    assert!(
        text.contains("bind dut chk u_ratchet_checker_chk (.clk(clk), .rst(rst), .clk2(clk2)"),
        "{text}"
    );
    assert!(
        text.contains("bind dut dut_sva_p_mc u_ratchet_sva_p_mc (.clk(clk), .rst(rst), .clk2(clk2)"),
        "{text}"
    );
}

/// Verilator differential for the checker spelling:
/// the emitted `checker` declaration with a clk2
/// statement clock elaborates and fires FAIL/PASS
/// report lines on clk2 attempts. Nested clocking
/// events and `.matched` are Verilator-5.055
/// unsupported (checked: "clocking event inside
/// sequence expression" / sequence scope error) --
/// external formal-tool text, named boundary.
#[test]
fn checker_native_verilator_differential() {
    let Some(verilator) = tool_gate(
        "sva_multiclock_checker",
        "RATCHET_FORMAL_VERILATOR",
        "verilator",
    ) else {
        return;
    };
    let binds = bindings();
    let props = ratchet::sva! {
        census(req, grant, reset);
        checker chk(input logic clk2, req, grant);
            p_a: assert property (@(posedge clk2) req |-> grant);
        endchecker
    };
    let group: Vec<(NamedProp, Vec<BoundLeaf>)> =
        props.into_iter().map(|n| (n, binds.clone())).collect();
    let out = emit_native_checker("chk", &group).unwrap();
    let dir: PathBuf = std::env::temp_dir().join(format!(
        "ratchet-mc-checker-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("checker.sv"), &out.sv).unwrap();
    // clk period 10, clk2 period 14 (offset phase);
    // req without grant first (FAIL), then with grant
    // (PASS). rst released before the first clk2 edge.
    std::fs::write(
        dir.join("tb.sv"),
        "`timescale 1ns/1ps\n\
         module tb;\n\
             logic clk = 0, rst = 1, clk2 = 0, req = 0, grant = 0, reset = 0;\n\
             chk u(.clk(clk), .rst(rst), .clk2(clk2), .in_req(req), .in_grant(grant));\n\
             always #5 clk = ~clk;\n\
             always #7 clk2 = ~clk2;\n\
             initial begin\n\
                 #3 rst = 0; req = 1; grant = 0;\n\
                 #30 grant = 1;\n\
                 #40 $finish;\n\
             end\n\
         endmodule\n",
    )
    .unwrap();
    let build = run_tool(
        &verilator,
        &[
            "--binary",
            "--assert",
            "--timing",
            "-Wno-fatal",
            "-DRATCHET_NATIVE_SVA_REPORT",
            "-j",
            "2",
            "--top-module",
            "tb",
            "-Mdir",
            "obj",
            "checker.sv",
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
    assert!(
        run.success,
        "verilator run failed:\n{}\n{}",
        run.stdout, run.stderr
    );
    assert!(
        run.stdout.contains("RATCHET_SVA_FAIL p_a"),
        "expected clk2 FAIL line:\n{}",
        run.stdout
    );
    assert!(
        run.stdout.contains("RATCHET_SVA_PASS p_a"),
        "expected clk2 PASS line:\n{}",
        run.stdout
    );
}
