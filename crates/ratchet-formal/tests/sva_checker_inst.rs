//! Checker instantiation (IEEE 1800 17, 2026-12-27):
//! `chk u1 (.a(req), .b(grant)), u2 (reset, req);`
//! expands the checker body by formal substitution in
//! the declaration scope, identical to the inline
//! spelling on every route (evaluator/SMT/monitor/
//! native), statement names prefixed `instance.`.
//! A checker never instantiated in the block keeps
//! the declaration packaging (`Prop::InChecker`,
//! native checker + bind); an instantiated checker's
//! packaging is suppressed, since the instance is
//! what executes and emitting both would double every
//! statement natively. Nested instantiation (a checker
//! instantiating an earlier checker) expands the same
//! way; recursive instantiation refuses by name
//! (refusal table in sva_refusals.rs). Differential:
//! instance AST = inline AST, evaluator verdicts and
//! SMT bad/hit over every trace, monitor/native
//! emission, Verilator FAIL/PASS; mutation: swapped
//! actuals flip the verdict, declaration-only stays
//! native-only packaging.

use ratchet_formal::prop::{ClockEdge, NamedProp, Prop, PropKind};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::sv::{
    append_native_sva, emit_monitor, emit_native_sva, run_tool, tool_gate,
    BoundClass, BoundLeaf, NativeSvaConfig, Timing,
};
use ratchet_formal::ts::{TransitionSystem, Var};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::time::Duration;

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
    ["req", "grant", "reset", "busy"]
        .iter()
        .map(|n| binding(n))
        .collect()
}

fn ts() -> TransitionSystem {
    let mut leaves = BTreeMap::new();
    let mut inputs = Vec::new();
    for n in ["req", "grant", "reset", "busy"] {
        leaves.insert(n.to_string(), Expr::bool_var(n));
        inputs.push(Var {
            name: n.to_string(),
            sort: Sort::Bool,
        });
    }
    TransitionSystem {
        name: "chk_inst".into(),
        state: vec![],
        inputs,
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

fn rows(spec: &[(u128, u128, u128, u128)]) -> Vec<BTreeMap<String, u128>> {
    // (req, grant, reset, busy) per cycle.
    spec.iter()
        .map(|(req, grant, reset, busy)| {
            BTreeMap::from([
                ("req".to_string(), *req),
                ("grant".to_string(), *grant),
                ("reset".to_string(), *reset),
                ("busy".to_string(), *busy),
            ])
        })
        .collect()
}

#[test]
fn instance_expands_identical_to_inline() {
    let props = ratchet::sva! {
        census(req, grant, reset, busy);
        checker hs(input logic a, b = grant, input c);
            p_resp: assert property (@(posedge clk) disable iff (c) a |-> ##1 b);
            cover property (@(posedge clk) a && b);
        endchecker : hs
        hs u1 (.a(req), .c(reset));
        hs u2 (busy, req, reset), u3 (.c(reset), .b(), .a(busy));
    };
    // Declaration packaging suppressed: 3 instances x
    // 2 statements, no InChecker node anywhere.
    assert_eq!(props.len(), 6);
    assert!(props
        .iter()
        .all(|p| p.prop.native_only_error().is_none()));
    let names: Vec<&str> = props
        .iter()
        .map(|p| p.name.as_deref().unwrap())
        .collect();
    assert_eq!(
        names,
        ["u1.p_resp", "u1.1", "u2.p_resp", "u2.1", "u3.p_resp", "u3.1"]
    );
    assert_eq!(props[0].kind, PropKind::Assert);
    assert_eq!(props[1].kind, PropKind::Cover);
    // Instance AST = inline AST (default actual b=grant
    // for u1, explicit b=req for u2, named-empty
    // default for u3).
    let inline = ratchet::sva! {
        census(req, grant, reset, busy);
        assert property (@(posedge clk) disable iff (reset) req |-> ##1 grant);
        cover property (@(posedge clk) req && grant);
        assert property (@(posedge clk) disable iff (reset) busy |-> ##1 req);
        cover property (@(posedge clk) busy && req);
        assert property (@(posedge clk) disable iff (reset) busy |-> ##1 grant);
        cover property (@(posedge clk) busy && grant);
    };
    for (got, want) in props.iter().zip(inline.iter()) {
        assert_eq!(got.prop, want.prop);
        assert_eq!(got.kind, want.kind);
        assert_eq!(got.form, want.form);
    }
    // Evaluator verdicts + mutation: swapped actuals
    // flip the verdict on the same trace.
    let trace = rows(&[(1, 1, 0, 0), (0, 1, 0, 0)]);
    assert_eq!(props[0].prop.eval(&trace, 0), Some(true));
    let swapped = ratchet::sva! {
        census(req, grant, reset, busy);
        checker hs(input logic a, b = grant, input c);
            assert property (@(posedge clk) disable iff (c) a |-> ##1 b);
        endchecker
        hs u_swap (grant, req, reset);
    };
    assert_eq!(swapped.len(), 1);
    assert_eq!(swapped[0].name.as_deref(), Some("u_swap"));
    assert_eq!(swapped[0].prop.eval(&trace, 0), Some(false));
    // SMT bad/hit = evaluator over every 4-cycle trace
    // for the u1 assert (disable body included).
    let ts = ts();
    let cycles = 4usize;
    let bad = props[0]
        .prop
        .compile_at(&ts, 0, cycles)
        .unwrap()
        .not();
    let hit = props[0].prop.compile_hit_at(&ts, 0, cycles).unwrap();
    let mut aborted = 0usize;
    for bits in 0..(1u32 << (4 * cycles)) {
        let mut trace = Vec::new();
        let mut env: BTreeMap<String, u128> = BTreeMap::new();
        for t in 0..cycles {
            let mut row = BTreeMap::new();
            for (i, n) in ["req", "grant", "reset", "busy"].iter().enumerate() {
                let v = ((bits >> (4 * t + i)) & 1) as u128;
                row.insert(n.to_string(), v);
                env.insert(format!("{n}@{t}"), v);
            }
            trace.push(row);
        }
        let verdict = props[0].prop.eval(&trace, 0);
        if verdict.is_none() {
            aborted += 1;
        }
        assert_eq!(bad.eval(&env) != 0, verdict == Some(false), "bits={bits:#x}");
        assert_eq!(hit.eval(&env) != 0, verdict == Some(true), "bits={bits:#x}");
    }
    assert!(aborted > 0, "disable-aborted traces exercised");
    // Monitor + native routes accept the single-clock
    // instance (no native-only packaging left).
    emit_monitor("mon", &props[0], &bindings()).unwrap();
    let out = emit_native_sva("dut_sva_u1", &props[1], &bindings()).unwrap();
    assert!(out.checker.is_none());
    assert!(out.sv.contains("module dut_sva_u1 ("), "{}", out.sv);
}

#[test]
fn declaration_only_and_nested_and_multiclock() {
    // Never instantiated: declaration packaging stays
    // (native-only InChecker), exactly as before.
    let decl_only = ratchet::sva! {
        census(req, grant, reset);
        checker chk(input logic a, b);
            assert property (@(posedge clk) a |-> b);
        endchecker
    };
    assert_eq!(decl_only.len(), 1);
    assert!(matches!(
        decl_only[0].prop,
        Prop::InChecker(ref n, _) if n == "chk"
    ));
    // Nested instantiation: outer instantiates inner;
    // instantiating outer expands both levels, names
    // prefixed per level, inner declaration packaging
    // suppressed too.
    let nested = ratchet::sva! {
        census(req, grant, reset, busy);
        checker inner(input logic a, b);
            p_in: assert property (@(posedge clk) a |-> ##1 b);
        endchecker
        checker outer(input logic x, y);
            inner u_in (x, y);
            cover property (@(posedge clk) x);
        endchecker
        outer u_out (req, grant);
    };
    assert_eq!(nested.len(), 2);
    assert_eq!(nested[0].name.as_deref(), Some("u_out.u_in.p_in"));
    assert_eq!(nested[1].name.as_deref(), Some("u_out.1"));
    let inline = ratchet::sva! {
        census(req, grant, reset, busy);
        assert property (@(posedge clk) req |-> ##1 grant);
        cover property (@(posedge clk) req);
    };
    assert_eq!(nested[0].prop, inline[0].prop);
    assert_eq!(nested[1].prop, inline[1].prop);
    // Multi-clock instance: clock formal actual
    // substitutes the clock signal; the instance stays
    // native-only (Clocked), evaluator undecided,
    // SMT/monitor refuse by name, native spells clk2.
    let mc = ratchet::sva! {
        census(req, grant, reset);
        checker mchk(input logic fclk, a, b);
            assert property (@(posedge fclk) a |-> b);
        endchecker
        mchk u_mc (clk2, req, grant);
    };
    assert_eq!(mc.len(), 1);
    assert_eq!(
        mc[0].prop,
        Prop::clocked(
            ClockEdge::Posedge,
            "clk2",
            Prop::Overlap(
                Box::new(Prop::leaf("req")),
                Box::new(Prop::leaf("grant"))
            )
        )
    );
    let trace = rows(&[(1, 1, 0, 0)]);
    assert_eq!(mc[0].prop.eval(&trace, 0), None);
    let e = mc[0].prop.compile_at(&ts(), 0, 4).unwrap_err();
    assert!(e.contains("multi-clock"), "{e}");
    let e = emit_monitor("mon", &mc[0], &bindings())
        .map(|_| ())
        .unwrap_err();
    assert!(e.contains("multi-clock"), "{e}");
    let out = emit_native_sva("dut_sva_u_mc", &mc[0], &bindings()).unwrap();
    assert!(out.sv.contains("input logic clk2"), "{}", out.sv);
    assert!(
        out.sv.contains("assert property (@(posedge clk2)"),
        "{}",
        out.sv
    );
    // append_native_sva on instances: ordinary checker
    // modules + binds, no `checker` declaration, DUT
    // text byte-identical prefix.
    let dut = "module dut (input logic clk, input logic rst, input logic req, input logic grant, input logic reset, input logic busy);\nendmodule\n";
    let props = ratchet::sva! {
        census(req, grant, reset, busy);
        checker hs(input logic a, b);
            p_resp: assert property (@(posedge clk) a |-> ##1 b);
        endchecker
        hs u1 (req, grant);
        hs u2 (busy, req);
    };
    let all: Vec<(NamedProp, Vec<BoundLeaf>)> =
        props.into_iter().map(|n| (n, bindings())).collect();
    let text =
        append_native_sva(dut, "dut", &all, &NativeSvaConfig::enabled()).unwrap();
    assert!(text.starts_with(dut), "{text}");
    assert!(!text.contains("checker hs ("), "{text}");
    assert!(text.contains("u_ratchet_sva_u1_p_resp"), "{text}");
    assert!(text.contains("u_ratchet_sva_u2_p_resp"), "{text}");
}

/// Verilator differential: the native emission of a
/// single-clock checker instance fires FAIL then PASS
/// on the deciding cycle, same as the inline spelling.
#[test]
fn instance_native_verilator_differential() {
    let Some(verilator) = tool_gate(
        "sva_checker_inst",
        "RATCHET_FORMAL_VERILATOR",
        "verilator",
    ) else {
        return;
    };
    let props = ratchet::sva! {
        census(req, grant, reset);
        checker hs(input logic a, b);
            p_resp: assert property (@(posedge clk) a |-> ##1 b);
        endchecker
        hs u1 (req, grant);
    };
    assert_eq!(props.len(), 1);
    let out = emit_native_sva("dut_sva_u1", &props[0], &bindings()).unwrap();
    let dir: PathBuf =
        std::env::temp_dir().join(format!("ratchet-chk-inst-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("checker.sv"), &out.sv).unwrap();
    std::fs::write(
        dir.join("tb.sv"),
        "`timescale 1ns/1ps\n\
         module tb;\n\
             logic clk = 0, rst = 1, req = 0, grant = 0, reset = 0, busy = 0;\n\
             dut_sva_u1 u(.clk(clk), .rst(rst), .in_req(req), .in_grant(grant));\n\
             always #5 clk = ~clk;\n\
             initial begin\n\
                 #3 rst = 0; req = 1; grant = 0;\n\
                 #25 req = 0; grant = 1;\n\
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
        run.stdout.contains("RATCHET_SVA_FAIL u1_p_resp"),
        "expected instance FAIL line:\n{}",
        run.stdout
    );
    assert!(
        run.stdout.contains("RATCHET_SVA_PASS u1_p_resp"),
        "expected instance PASS line:\n{}",
        run.stdout
    );
}
