//! SVA breadth (2026-12-25): bounded goto/non-consecutive
//! repetition, intersect, throughout, within, first_match.
//! Evaluator match-end semantics, combinator + sva! surface,
//! monitor RTL differential vs evaluator and native SVA
//! under Verilator, mutation controls, named refusals.
//! Tool absence is skip-with-lines (failure under
//! RATCHET_FORMAL_REQUIRE_TOOLS=1).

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

#[test]
fn breadth_evaluator_match_ends() {
    // a at cycles 1 and 3: goto[->2 within 4] ends exactly at 3.
    let trace = rows(&[
        &[("a", 0), ("b", 1), ("c", 1)],
        &[("a", 1), ("b", 1), ("c", 1)],
        &[("a", 0), ("b", 1), ("c", 0)],
        &[("a", 1), ("b", 0), ("c", 0)],
        &[("a", 0), ("b", 0), ("c", 0)],
        &[("a", 0), ("b", 0), ("c", 0)],
    ]);
    let goto = Prop::Goto(Box::new(leaf("a")), 2, 4);
    assert_eq!(goto.eval(&trace, 0), Some(true));
    assert_eq!(goto.match_ends(&trace, 0).0, BTreeSet::from([3]));
    // Non-consecutive ends after the 2nd a (never on its
    // cycle; IEEE, Verilator-checked 2026-12-27), before
    // a 3rd, within the bound.
    let noncons = Prop::NonConsecutive(Box::new(leaf("a")), 2, 4);
    assert_eq!(noncons.match_ends(&trace, 0).0, BTreeSet::from([4]));
    // Bound too small / count unmet: decided false.
    assert_eq!(
        Prop::Goto(Box::new(leaf("a")), 2, 2).eval(&trace, 0),
        Some(false)
    );
    assert_eq!(
        Prop::Goto(Box::new(leaf("a")), 3, 4).eval(&trace, 0),
        Some(false)
    );
    // Trace shorter than bound with count unmet: undecided.
    assert_eq!(goto.eval(&trace[..2], 0), None);

    // Intersect: goto ends 3; ##[1:3] b with b at 1..2 ends
    // 1 or 2 -> no common end. ##3 c? c false at 3. Use
    // delay_range b ending 3 via b at 3 in a second trace.
    let inter = Prop::Intersect(
        Box::new(goto.clone()),
        Box::new(Prop::DelayRange(1, 3, Box::new(leaf("b")))),
    );
    assert_eq!(inter.eval(&trace, 0), Some(false));
    let trace2 = rows(&[
        &[("a", 0), ("b", 0)],
        &[("a", 1), ("b", 0)],
        &[("a", 0), ("b", 0)],
        &[("a", 1), ("b", 1)],
        &[("a", 0), ("b", 0)],
    ]);
    assert_eq!(inter.eval(&trace2, 0), Some(true));
    assert_eq!(inter.match_ends(&trace2, 0).0, BTreeSet::from([3]));

    // Throughout: b holds 0..2, goto match ends 3 where b
    // dropped -> false; c throughout ##[0:2] a (a at 1, c
    // holds 0..1) -> true via end 1.
    let thr = Prop::Throughout(Box::new(leaf("b")), Box::new(goto.clone()));
    assert_eq!(thr.eval(&trace, 0), Some(false));
    let thr2 = Prop::Throughout(
        Box::new(leaf("c")),
        Box::new(Prop::DelayRange(0, 2, Box::new(leaf("a")))),
    );
    assert_eq!(thr2.eval(&trace, 0), Some(true));

    // Within: a[->1 within 2] inside ##[2:4] b? Outer ends where b
    // true at 2 (b=1) -> inner a at 1 within [0,2]: true.
    let within = Prop::Within(
        Box::new(Prop::Goto(Box::new(leaf("a")), 1, 2)),
        Box::new(Prop::DelayRange(2, 4, Box::new(leaf("b")))),
    );
    assert_eq!(within.eval(&trace, 0), Some(true));
    // Inner needs 2 a's, outer ends at 2: false.
    let within_bad = Prop::Within(
        Box::new(Prop::Goto(Box::new(leaf("a")), 2, 4)),
        Box::new(Prop::Delay(2, Box::new(leaf("b")))),
    );
    assert_eq!(within_bad.eval(&trace, 0), Some(false));

    // FirstMatch keeps only the earliest end: intersect
    // with ##1.. distinguishes it from the full goto set.
    let fm = Prop::FirstMatch(Box::new(Prop::DelayRange(
        0,
        4,
        Box::new(leaf("a")),
    )));
    assert_eq!(fm.match_ends(&trace, 0).0, BTreeSet::from([1]));
    let fm_inter = Prop::Intersect(
        Box::new(fm),
        Box::new(Prop::Delay(3, Box::new(leaf("a")))),
    );
    assert_eq!(fm_inter.eval(&trace, 0), Some(false));
    // Mutation control: without first_match the same
    // intersect holds (a at 3 is a later match end).
    let no_fm = Prop::Intersect(
        Box::new(Prop::DelayRange(0, 4, Box::new(leaf("a")))),
        Box::new(Prop::Delay(3, Box::new(leaf("a")))),
    );
    assert_eq!(no_fm.eval(&trace, 0), Some(true));
    println!("breadth evaluator: match ends exact, first_match mutation caught");
}

#[test]
fn breadth_surface_and_refusals() {
    // Combinators.
    for (text, want) in [
        ("goto(a, 2, 4)", "Goto"),
        ("nonconsecutive(a, 2, 4)", "NonConsecutive"),
        ("intersect(goto(a, 1, 2), delay_range(1, 3, b))", "Intersect"),
        ("throughout(b, goto(a, 2, 4))", "Throughout"),
        ("within(goto(a, 1, 2), delay(2, b))", "Within"),
        ("first_match(delay_range(0, 4, a))", "FirstMatch"),
    ] {
        let e: syn::Expr = syn::parse_str(text).unwrap();
        let p = parse_prop(&e).unwrap();
        assert!(format!("{p:?}").starts_with(want), "{text} -> {p:?}");
    }
    // Combinator refusals by name.
    for (text, needle) in [
        ("goto(a, 0, 4)", "count 0"),
        ("goto(a, 2, 65)", "cap 64"),
        ("goto(a, 6, 4)", "cannot occur"),
        ("intersect(s_eventually(a), b)", "not a bounded sequence"),
        ("throughout(delay(1, b), goto(a, 1, 2))", "boolean"),
        ("first_match(s_eventually(a))", "not a bounded sequence"),
    ] {
        let e: syn::Expr = syn::parse_str(text).unwrap();
        let err = parse_prop(&e).expect_err(text);
        assert!(err.contains(needle), "{text}: {err}");
    }

    // sva! SVA spellings.
    let props = ratchet::sva! {
        census(a, b, c);
        g: assert property (@(posedge clk) a[->2 within 4]);
        n: assert property (@(posedge clk) a[=2 within 4]);
        i: assert property (@(posedge clk) a[->2 within 4] intersect ##[1:3] b);
        t: assert property (@(posedge clk) b throughout a[->2 within 4]);
        w: assert property (@(posedge clk) a[->1 within 2] within ##[2:4] b);
        f: cover property (@(posedge clk) first_match(##[0:4] a));
    };
    assert_eq!(props.len(), 6);
    assert_eq!(props[0].prop, Prop::Goto(Box::new(leaf("a")), 2, 4));
    assert_eq!(
        props[1].prop,
        Prop::NonConsecutive(Box::new(leaf("a")), 2, 4)
    );
    assert!(matches!(props[2].prop, Prop::Intersect(..)));
    assert!(matches!(props[3].prop, Prop::Throughout(..)));
    assert!(matches!(props[4].prop, Prop::Within(..)));
    assert!(matches!(props[5].prop, Prop::FirstMatch(..)));

    // Unbounded non-consecutive parses as liveness
    // (2026-12-27 repetition completion; see
    // sva_repetition.rs for the differential gate).
    let props2 = ratchet::sva! {
        census(a);
        n1: cover property (@(posedge clk) a[=2]);
        n2: cover property (@(posedge clk) a[=2:$]);
    };
    assert_eq!(
        props2[0].prop,
        Prop::NonConsecutiveUnbounded(Box::new(leaf("a")), 2, Some(2))
    );
    assert_eq!(
        props2[1].prop,
        Prop::NonConsecutiveUnbounded(Box::new(leaf("a")), 2, None)
    );
    assert!(props2[0].prop.is_liveness() && props2[1].prop.is_liveness());

    // Native emission expands bounded breadth to the
    // deciding-cycle $past formula (variable-length
    // intersect is Verilator-unsupported, checked).
    let binds = vec![binding("a"), binding("b"), binding("c")];
    for (prop, needle) in [
        (props[0].prop.clone(), "##4"),
        (props[1].prop.clone(), "##4"),
        (props[2].prop.clone(), "$past"),
        (props[3].prop.clone(), "$past"),
        (props[4].prop.clone(), "$past"),
        (props[5].prop.clone(), "$past"),
    ] {
        let named = NamedProp {
            kind: PropKind::Assert,
            name: Some("chk".into()),
            prop,
            form: ratchet_formal::prop::StmtForm::Property,
            action: None,
        };
        let out = emit_native_sva("chk", &named, &binds).unwrap();
        assert!(out.property.contains(needle), "{} vs {needle}", out.property);
        let mon = emit_monitor("mon", &named, &binds).unwrap();
        assert!(mon.sv.contains("module mon"), "{}", mon.sv);
    }
    println!("breadth surface: combinators + sva! + native expansion, refusals named");
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "ratchet-sva-breadth-{tag}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Monitor RTL vs evaluator on directed traces (bad at
/// deciding cycle = attempt + window), native SVA under
/// Verilator checked at the exact deciding cycle.
#[test]
fn breadth_monitor_native_differential() {
    // (name, prop, rows of (a,b,c)); attempts every cycle.
    let cases: Vec<(&str, Prop, Vec<[u128; 3]>)> = vec![
        (
            "goto_ok",
            Prop::Goto(Box::new(leaf("a")), 2, 4),
            vec![[0,0,0],[1,0,0],[0,0,0],[1,0,0],[0,0,0],[1,0,0],[0,0,0],[1,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]],
        ),
        (
            "goto_fail",
            Prop::Goto(Box::new(leaf("a")), 2, 3),
            vec![[1,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]],
        ),
        (
            "noncons_ok",
            Prop::NonConsecutive(Box::new(leaf("a")), 2, 4),
            vec![[1,0,0],[1,0,0],[1,0,0],[0,0,0],[1,0,0],[1,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]],
        ),
        (
            "intersect_mix",
            Prop::Intersect(
                Box::new(Prop::Goto(Box::new(leaf("a")), 2, 4)),
                Box::new(Prop::DelayRange(1, 3, Box::new(leaf("b")))),
            ),
            vec![[0,0,0],[1,0,0],[0,0,0],[1,1,0],[0,0,0],[1,0,0],[0,0,0],[1,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]],
        ),
        (
            "throughout_mix",
            Prop::Throughout(
                Box::new(leaf("b")),
                Box::new(Prop::Goto(Box::new(leaf("a")), 2, 4)),
            ),
            vec![[0,1,0],[1,1,0],[0,1,0],[1,0,0],[0,1,0],[1,1,0],[0,1,0],[1,1,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]],
        ),
        (
            "within_mix",
            Prop::Within(
                Box::new(Prop::Goto(Box::new(leaf("a")), 1, 2)),
                Box::new(Prop::DelayRange(2, 4, Box::new(leaf("b")))),
            ),
            vec![[0,0,0],[1,0,0],[0,1,0],[0,0,0],[0,0,0],[1,0,0],[0,0,0],[0,1,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]],
        ),
        (
            "first_match_mix",
            Prop::Intersect(
                Box::new(Prop::FirstMatch(Box::new(Prop::DelayRange(
                    0,
                    4,
                    Box::new(leaf("a")),
                )))),
                Box::new(Prop::Delay(3, Box::new(leaf("a")))),
            ),
            vec![[0,0,0],[1,0,0],[0,0,0],[1,0,0],[0,0,0],[0,0,0],[1,0,0],[0,0,0],[0,0,0],[1,0,0],[0,0,0],[0,0,0]],
        ),
    ];
    let binds = vec![binding("a"), binding("b"), binding("c")];
    let cycles = cases.iter().map(|c| c.2.len()).max().unwrap() + 6;
    let mut design = String::new();
    let mut tb = String::new();
    tb.push_str("`timescale 1ns/1ps\nmodule tb;\n    logic clk = 0;\n    logic rst = 1;\n");
    for (i, (name, prop, _)) in cases.iter().enumerate() {
        let named = NamedProp {
            kind: PropKind::Assert,
            name: Some(name.to_string()),
            prop: prop.clone(),
            form: ratchet_formal::prop::StmtForm::Property,
            action: None,
        };
        design.push_str(&emit_monitor(&format!("mon{i}"), &named, &binds).unwrap().sv);
        design.push_str(&emit_native_sva(&format!("chk{i}"), &named, &binds).unwrap().sv);
        tb.push_str(&format!(
            "    logic a{i} = 0, b{i} = 0, c{i} = 0;\n    logic bad{i}, hit{i}, valid{i};\n"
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
        for (i, (_, _, case_rows)) in cases.iter().enumerate() {
            let row = case_rows.get(cyc).copied().unwrap_or([0, 0, 0]);
            tb.push_str(&format!(
                "        a{i} = {}; b{i} = {}; c{i} = {};\n",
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
        "breadth_monitor_native_differential",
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
    for (i, (name, prop, case_rows)) in cases.iter().enumerate() {
        // Evaluator expectation: attempt t decided false ->
        // monitor bad at t + window. Trace padded with zero
        // rows to the simulated cycle count.
        let window = prop.window().unwrap() as usize;
        let mut padded: Vec<BTreeMap<String, u128>> = (0..cycles)
            .map(|cyc| {
                let row = case_rows.get(cyc).copied().unwrap_or([0, 0, 0]);
                BTreeMap::from([
                    ("a".to_string(), row[0]),
                    ("b".to_string(), row[1]),
                    ("c".to_string(), row[2]),
                ])
            })
            .collect();
        padded.extend((0..window + 2).map(|_| {
            BTreeMap::from([
                ("a".to_string(), 0),
                ("b".to_string(), 0),
                ("c".to_string(), 0),
            ])
        }));
        let expected: BTreeSet<usize> = (0..cycles)
            .filter(|&t| t + window < cycles && prop.eval(&padded, t) == Some(false))
            .map(|t| t + window)
            .collect();
        assert_eq!(
            mon_bad[i], expected,
            "case {name}: monitor bad {:?} vs evaluator {:?}",
            mon_bad[i], expected
        );
        // Native SVA expansion decides at attempt+window:
        // fail cycles equal monitor bad cycles exactly.
        assert_eq!(
            sva_fail[i], expected,
            "case {name}: native fail {:?} vs expected bad {:?}",
            sva_fail[i],
            expected
        );
        println!(
            "breadth differential {name}: monitor bad {:?} == evaluator, native fail {:?}",
            mon_bad[i], sva_fail[i]
        );
    }
}
