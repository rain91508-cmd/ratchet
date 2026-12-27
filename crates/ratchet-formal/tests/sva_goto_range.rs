//! IEEE occurrence-range repetition (2026-12-27
//! divergence fix): `a[->lo:hi]` / `a[=lo:hi]` are
//! count ranges (match ends at the lo..=hi-th
//! occurrence), NOT cycle bounds. The cycle-bounded
//! form spells `a[->n within bound]` /
//! `a[=n within bound]`. Ranges are liveness:
//! three-valued evaluator, monitor/SMT named refusals,
//! native SVA spelling with Verilator differential.

use ratchet_formal::prop::{parse_prop, NamedProp, Prop, PropKind};
use ratchet_formal::smt::Sort;
use ratchet_formal::sv::{
    emit_monitor, emit_native_sva, run_tool, tool_gate, BoundClass, BoundLeaf,
    Timing,
};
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
fn goto_range_evaluator() {
    // a at cycles 5, 7, 9, 11, 13 (late occurrences).
    let mut spec: Vec<&[(&str, u128)]> = vec![&[("a", 0)]; 14];
    for c in [5usize, 7, 9, 11, 13] {
        spec[c] = &[("a", 1)];
    }
    let trace = rows(&spec);
    let range = Prop::GotoRange(Box::new(leaf("a")), 2, 4);
    assert!(range.is_liveness());
    assert_eq!(range.window(), None);
    // Ends at 2nd..4th occurrence: 7, 9, 11 -- past any
    // 4-cycle bound. This is the divergence mutation:
    // the old cycle-bound reading decides false here.
    assert_eq!(range.match_ends(&trace, 0).0, BTreeSet::from([7, 9, 11]));
    assert_eq!(range.eval(&trace, 0), Some(true));
    assert_eq!(
        Prop::Goto(Box::new(leaf("a")), 2, 4).eval(&trace, 0),
        Some(false),
        "cycle-bounded [->2 within 4] false where IEEE [->2:4] ends at 7"
    );
    // Non-consecutive range: ends after the 2nd a,
    // count through the end within 2..=4 (never on the
    // 2nd occurrence cycle itself; IEEE).
    let ncr = Prop::NonConsecutiveRange(Box::new(leaf("a")), 2, 4);
    assert_eq!(
        ncr.match_ends(&trace, 0).0,
        BTreeSet::from([8, 9, 10, 11, 12])
    );
    assert_eq!(
        Prop::NonConsecutive(Box::new(leaf("a")), 2, 4).eval(&trace, 0),
        Some(false)
    );
    // Pending: fewer than lo occurrences is undecided,
    // never false finitely.
    assert_eq!(range.eval(&trace[..6], 0), None);
    assert_eq!(ncr.eval(&trace[..6], 0), None);
    println!("goto range evaluator: ends {{7,9,11}}, cycle-bound mutation false");
}

#[test]
fn goto_range_surface_and_refusals() {
    // Combinators.
    for (text, want) in [
        ("goto_range(a, 2, 4)", Prop::GotoRange(Box::new(leaf("a")), 2, 4)),
        (
            "nonconsecutive_range(a, 2, 4)",
            Prop::NonConsecutiveRange(Box::new(leaf("a")), 2, 4),
        ),
        ("goto_within(a, 2, 4)", Prop::Goto(Box::new(leaf("a")), 2, 4)),
        (
            "nonconsecutive_within(a, 2, 4)",
            Prop::NonConsecutive(Box::new(leaf("a")), 2, 4),
        ),
    ] {
        let e: syn::Expr = syn::parse_str(text).unwrap();
        assert_eq!(parse_prop(&e).unwrap(), want, "{text}");
    }
    // sva! spellings: colon = IEEE range, within = cycle bound.
    let props = ratchet::sva! {
        census(a, b);
        g: assert property (@(posedge clk) a[->2:4]);
        n: assert property (@(posedge clk) a[=2:4]);
        gw: assert property (@(posedge clk) a[->2 within 4]);
        nw: assert property (@(posedge clk) a[=2 within 4]);
        r: assert property (@(posedge clk) b |-> a[->2:4]);
    };
    assert_eq!(props[0].prop, Prop::GotoRange(Box::new(leaf("a")), 2, 4));
    assert_eq!(
        props[1].prop,
        Prop::NonConsecutiveRange(Box::new(leaf("a")), 2, 4)
    );
    assert_eq!(props[2].prop, Prop::Goto(Box::new(leaf("a")), 2, 4));
    assert_eq!(
        props[3].prop,
        Prop::NonConsecutive(Box::new(leaf("a")), 2, 4)
    );
    // Named refusals: empty range, lo 0, hi over cap,
    // bounded-end operators over a range operand.
    for (text, needle) in [
        ("census(a); assert property (@(posedge clk) a[->4:2]);", "occurrence-range"),
        ("census(a); assert property (@(posedge clk) a[->0:2]);", "occurrence-range"),
        ("census(a); assert property (@(posedge clk) a[=2:65]);", "occurrence-range"),
        ("census(a); assert property (@(posedge clk) a[->2 within 65]);", "within bound"),
    ] {
        let err = ratchet_derive::expand_sva(text.parse().unwrap())
            .expect_err("must refuse by name");
        assert!(err.to_string().contains(needle), "{text}: {err}");
    }
    for (text, needle) in [
        ("goto_range(a, 4, 2)", "empty occurrence range"),
        ("goto_range(a, 0, 2)", "count 0"),
        ("nonconsecutive_range(a, 2, 65)", "cap 64"),
        ("intersect(goto_range(a, 2, 4), b)", "intersect"),
        ("throughout(b, goto_range(a, 2, 4))", "throughout"),
        ("triggered(goto_range(a, 2, 4))", ".triggered"),
        ("first_match(goto_range(a, 2, 4))", "first_match"),
    ] {
        let e: syn::Expr = syn::parse_str(text).unwrap();
        let err = parse_prop(&e).expect_err(text);
        assert!(err.contains(needle), "{text}: {err}");
    }
    println!("goto range surface: colon=range, within=cycle-bound, refusals named");
}

#[test]
fn goto_range_monitor_smt_refuse_native_spells() {
    let binds = vec![binding("a"), binding("req")];
    let case = named(
        "g",
        PropKind::Cover,
        Prop::GotoRange(Box::new(leaf("a")), 2, 4),
    );
    // Monitor RTL refuses by name (liveness).
    let err = match emit_monitor("mon", &case, &binds) {
        Ok(_) => panic!("monitor must refuse"),
        Err(e) => e,
    };
    assert!(err.contains("occurrence-range"), "{err}");
    // Native SVA spells the IEEE range natively.
    let out = emit_native_sva("chk", &case, &binds).unwrap();
    assert!(out.property.contains("[->2:4]"), "{}", out.property);
    assert!(out.liveness && out.window == u32::MAX);
    let case = named(
        "n",
        PropKind::Cover,
        Prop::NonConsecutiveRange(Box::new(leaf("a")), 2, 4),
    );
    let out = emit_native_sva("chk", &case, &binds).unwrap();
    assert!(out.property.contains("[=2:4]"), "{}", out.property);
    println!("goto range: monitor refuses named, native [->2:4]/[=2:4]");
}

#[test]
fn goto_range_native_differential() {
    // a at cycles 5, 7, 9; req at 0.
    // cover a[->2:4]: attempts 0..5 end at 7 (2nd), 9
    // (3rd from early attempts / 2nd from 6,7); attempt
    // 8,9 end at 9. Evaluator from 0: ends {7,9}.
    // assert req |-> a[->2:4] passes at 7.
    // Mutation: cycle-bounded [->2 within 4] from req
    // at 0 would fail (2nd a at 7 > 4) -- native range
    // must not fail.
    let binds = vec![binding("a"), binding("req")];
    let cases = vec![
        named(
            "cov",
            PropKind::Cover,
            Prop::GotoRange(Box::new(leaf("a")), 2, 4),
        ),
        named(
            "resp",
            PropKind::Assert,
            Prop::Overlap(
                Box::new(leaf("req")),
                Box::new(Prop::GotoRange(Box::new(leaf("a")), 2, 4)),
            ),
        ),
    ];
    let mut design = String::new();
    for (i, case) in cases.iter().enumerate() {
        let out = emit_native_sva(&format!("chk{i}"), case, &binds).unwrap();
        assert!(out.property.contains("[->2:4]"), "{}", out.property);
        design.push_str(&out.sv);
    }
    let mut tb = String::new();
    tb.push_str(
        "`timescale 1ns/1ps\nmodule tb;\n    logic clk = 0; logic rst = 1;\n    logic a = 0, req = 0;\n",
    );
    tb.push_str("    chk0 u0 (.clk(clk), .rst(rst), .in_a(a));\n");
    tb.push_str("    chk1 u1 (.clk(clk), .rst(rst), .in_a(a), .in_req(req));\n");
    tb.push_str("    initial begin\n        #2 clk = 1; #5 clk = 0; rst = 0;\n");
    for cyc in 0..12usize {
        let av = usize::from([5, 7, 9].contains(&cyc));
        let rv = usize::from(cyc == 0);
        tb.push_str(&format!(
            "        a = {av}; req = {rv}; #4; #1 clk = 1; #5 clk = 0;\n"
        ));
    }
    tb.push_str("        $finish;\n    end\nendmodule\n");
    let Some(verilator) = tool_gate(
        "goto_range_native_differential",
        "RATCHET_FORMAL_VERILATOR",
        "verilator",
    ) else {
        return;
    };
    let dir: PathBuf =
        std::env::temp_dir().join(format!("ratchet-goto-range-{}", std::process::id()));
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
    assert_eq!(hits, BTreeSet::from([7, 9]), "cover hits: {}", run.stdout);
    assert!(
        run.stdout.contains("RATCHET_SVA_PASS resp cyc=7"),
        "resp discharged at 2nd a (cycle 7): {}",
        run.stdout
    );
    assert!(
        !run.stdout.contains("RATCHET_SVA_FAIL resp"),
        "resp must not fail (cycle-bound reading would): {}",
        run.stdout
    );
    println!("goto range native differential: hits {{7,9}}, resp pass 7");
}
