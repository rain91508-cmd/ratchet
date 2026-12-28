//! SVA system-function arguments (2026-12-27):
//! `$onehot/$onehot0/$countones/$isunknown` and
//! `$rose/$fell/$stable/$changed` over arbitrary
//! expression operands (not only census leaves), the
//! optional clock argument of the bit/sampled
//! functions, and constant-expression `$past` depth.
//!
//! The operand is self-determined: bound routes
//! (SMT/monitor/native, `eval_with_widths`) evaluate
//! it at its own width, so `$countones(count + count)`
//! on a 4-bit count wraps (15 -> 14, popcount 3, not
//! the mathematical 30/popcount 4). The unbound
//! evaluator is exact for width-independent operands
//! (`grant & mask`) and undecided for width-sensitive
//! ones, never a mathematical-width guess.
//!
//! Differential: evaluator directed + mutations
//! (operand ignored / mathematical width), SMT
//! pair-required, monitor vs native SVA under
//! Verilator exact cycles.

use ratchet_formal::prop::{
    parse_prop, LeafWidths, NamedProp, Prop, PropExpr, PropKind, SysFn,
};
use ratchet_formal::smt::{check_both, Expr, Query, Sort};
use ratchet_formal::sv::{
    emit_monitor, emit_native_sva, run_tool, tool_gate, BoundClass,
    BoundLeaf, Timing,
};
use ratchet_formal::ts::TransitionSystem;
use ratchet_formal::solver_gate;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::time::Duration;

fn leaf_e(name: &str) -> PropExpr {
    PropExpr::Leaf(name.into())
}
fn bin(op: &'static str, a: PropExpr, b: PropExpr) -> PropExpr {
    PropExpr::Bin(op, Box::new(a), Box::new(b))
}
fn widths() -> LeafWidths {
    BTreeMap::from([
        ("req".to_string(), (false, 1)),
        ("grant".to_string(), (false, 4)),
        ("mask".to_string(), (false, 4)),
        ("count".to_string(), (false, 4)),
    ])
}
/// grant: 3 1 6 0 4 15 ; mask: 1 3 2 15 4 15
/// count: 15 0 7 8 15 1 ; req: 0 1 1 0 1 0
fn trace() -> Vec<BTreeMap<String, u128>> {
    let grant = [3, 1, 6, 0, 4, 15];
    let mask = [1, 3, 2, 15, 4, 15];
    let count = [15, 0, 7, 8, 15, 1];
    let req = [0, 1, 1, 0, 1, 0];
    (0..6)
        .map(|t| {
            BTreeMap::from([
                ("grant".to_string(), grant[t]),
                ("mask".to_string(), mask[t]),
                ("count".to_string(), count[t]),
                ("req".to_string(), req[t]),
            ])
        })
        .collect()
}
fn at(p: &Prop, rows: &[BTreeMap<String, u128>]) -> Vec<Option<bool>> {
    (0..rows.len()).map(|t| p.eval(rows, t)).collect()
}
fn at_bound(
    p: &Prop,
    rows: &[BTreeMap<String, u128>],
) -> Vec<Option<bool>> {
    (0..rows.len())
        .map(|t| p.eval_with_widths(rows, t, &widths()))
        .collect()
}

#[test]
fn sysfn_args_evaluator_exact_and_mutations() {
    let rows = trace();
    // $onehot(grant & mask): masked grants 1,1,2,0,4,15.
    let onehot_masked = Prop::sysfn_expr(
        SysFn::OneHot,
        bin("&", leaf_e("grant"), leaf_e("mask")),
    );
    assert_eq!(
        at(&onehot_masked, &rows),
        vec![
            Some(true),
            Some(true),
            Some(true),
            Some(false),
            Some(true),
            Some(false)
        ]
    );
    // Mutation: operand ignored ($onehot(grant)) differs
    // at cycles 0 and 2.
    assert_eq!(Prop::onehot("grant").eval(&rows, 0), Some(false));
    assert_eq!(onehot_masked.eval(&rows, 0), Some(true));

    // $countones(count + count) == 3: bound width wraps
    // (15+15=14 popcount 3; 7+7=14; 8+8=0; 1+1=2).
    let countones_wrap = Prop::ArithCmp {
        lhs: PropExpr::CountOnes(Box::new(bin(
            "+",
            leaf_e("count"),
            leaf_e("count"),
        ))),
        op: "==",
        rhs: PropExpr::Const(3),
    };
    assert_eq!(
        at_bound(&countones_wrap, &rows),
        vec![
            Some(true),
            Some(false),
            Some(true),
            Some(false),
            Some(true),
            Some(false)
        ]
    );
    // Unbound: width-sensitive operand undecided, never
    // the mathematical-width popcount (30 -> 4).
    assert_eq!(countones_wrap.eval(&rows, 0), None);
    // Mutation: mathematical width would give popcount
    // 4 at cycle 0; the bound verdict is 3.
    let countones_eq4 = Prop::ArithCmp {
        lhs: PropExpr::CountOnes(Box::new(bin(
            "+",
            leaf_e("count"),
            leaf_e("count"),
        ))),
        op: "==",
        rhs: PropExpr::Const(4),
    };
    assert_eq!(
        countones_eq4.eval_with_widths(&rows, 0, &widths()),
        Some(false)
    );

    // $stable(count + 1): operands 0,1,8,9,0,2 -- never
    // stable; bound exact, unbound undecided.
    let stable_inc = Prop::sysfn_expr(
        SysFn::Stable,
        bin("+", leaf_e("count"), PropExpr::Const(1)),
    );
    assert_eq!(
        at_bound(&stable_inc, &rows),
        vec![None, Some(false), Some(false), Some(false), Some(false), Some(false)]
    );
    assert_eq!(stable_inc.eval(&rows, 1), None);
    // $changed(count & 1): LSBs 1,0,1,0,1,1.
    let changed_lsb = Prop::sysfn_expr(
        SysFn::Changed,
        bin("&", leaf_e("count"), PropExpr::Const(1)),
    );
    assert_eq!(
        at(&changed_lsb, &rows),
        vec![None, Some(true), Some(true), Some(true), Some(true), Some(false)]
    );
    // $isunknown(expr): constant-false 2-state.
    let unknown = Prop::sysfn_expr(
        SysFn::IsUnknown,
        bin("&", leaf_e("grant"), leaf_e("mask")),
    );
    assert_eq!(at(&unknown, &rows), vec![Some(false); 6]);
    // $countones($past(grant)) == 1: history operand.
    let past_countones = Prop::ArithCmp {
        lhs: PropExpr::CountOnes(Box::new(PropExpr::Past(
            Box::new(leaf_e("grant")),
            1,
        ))),
        op: "==",
        rhs: PropExpr::Const(1),
    };
    assert_eq!(
        at(&past_countones, &rows),
        vec![None, Some(false), Some(true), Some(false), Some(false), Some(true)]
    );
    println!("sysfn args evaluator exact; width mutations distinguished");
}

#[test]
fn sysfn_args_surfaces_and_refusals() {
    // sva! surface: expression operands, clock args,
    // constant-expression $past depth with parameter.
    let props = ratchet::sva! {
        census(req, grant, mask, count);
        parameter int LAT = 1 + 1;
        oh: assert property (@(posedge clk) $onehot(grant & mask));
        ohc: assert property (@(posedge clk) $onehot0(grant & mask, @(posedge clk)));
        co: assert property (@(posedge clk) $countones(count + count) == 3);
        st: assert property (@(posedge clk) $stable(count + 1));
        unk: assert property (@(posedge clk) !$isunknown(grant & mask, @(posedge clk)));
        pastd: assert property (@(posedge clk) $past(req, LAT));
        pastc: assert property (@(posedge clk) $past(count, 1 + 1) == 3);
    };
    assert_eq!(props.len(), 7);
    assert_eq!(
        props[0].prop,
        Prop::sysfn_expr(
            SysFn::OneHot,
            bin("&", leaf_e("grant"), leaf_e("mask"))
        )
    );
    assert_eq!(
        props[1].prop,
        Prop::sysfn_expr(
            SysFn::OneHot0,
            bin("&", leaf_e("grant"), leaf_e("mask"))
        )
    );
    assert!(matches!(
        &props[2].prop,
        Prop::ArithCmp { lhs: PropExpr::CountOnes(_), op: "==", .. }
    ));
    assert_eq!(
        props[3].prop,
        Prop::sysfn_expr(
            SysFn::Stable,
            bin("+", leaf_e("count"), PropExpr::Const(1))
        )
    );
    assert_eq!(props[5].prop, Prop::past_n(Prop::leaf("req"), 2));
    // Combinator surface: identical AST.
    let e: syn::Expr = syn::parse_str("onehot(grant & mask)").unwrap();
    assert_eq!(parse_prop(&e).unwrap(), props[0].prop);
    let e: syn::Expr = syn::parse_str("countones(count + 1) == 2").unwrap();
    assert!(parse_prop(&e).is_ok());

    // Refusals by name.
    for (text, needle) in [
        (
            "census(a, b); assert property (@(posedge clk) $onehot(a ##1 b));",
            "temporal sequence",
        ),
        (
            "census(a); assert property (@(posedge clk) $onehot(a & nope));",
            "unknown leaf",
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
            "census(a); assert property (@(posedge clk) $onehot());",
            "with no argument",
        ),
        (
            "census(a); assert property (@(posedge clk) $past(a, a));",
            "not a constant expression",
        ),
        (
            "census(a); assert property (@(posedge clk) $past(a, 200));",
            "depth outside 0..=128",
        ),
    ] {
        let err = ratchet_derive::expand_sva(text.parse().unwrap())
            .expect_err(text);
        assert!(err.to_string().contains(needle), "{text}: {err}");
    }
    println!("sysfn args surfaces parse; refusals named");
}

fn sysfn_ts() -> TransitionSystem {
    let mut leaves = BTreeMap::new();
    leaves.insert("req".to_string(), Expr::bool_var("req"));
    leaves.insert("grant".to_string(), Expr::bv_var("grant", 4));
    leaves.insert("mask".to_string(), Expr::bv_var("mask", 4));
    leaves.insert("count".to_string(), Expr::bv_var("count", 4));
    leaves.insert("occ".to_string(), Expr::int_var("occ"));
    TransitionSystem {
        name: "sysfn_args".into(),
        leaves,
        ..Default::default()
    }
}

#[test]
fn sysfn_args_smt_differential_and_refusals() {
    if !solver_gate("sysfn_args_smt_differential_and_refusals") {
        return;
    }
    let ts = sysfn_ts();
    let cases: Vec<(Prop, Vec<(&str, Expr)>, bool)> = vec![
        // $onehot(grant & mask): 3 & 1 = 1 true; 3 & 3 = 3 false.
        (
            Prop::sysfn_expr(
                SysFn::OneHot,
                bin("&", leaf_e("grant"), leaf_e("mask")),
            ),
            vec![
                ("grant@1", Expr::bv(3, 4)),
                ("mask@1", Expr::bv(1, 4)),
            ],
            true,
        ),
        (
            Prop::sysfn_expr(
                SysFn::OneHot,
                bin("&", leaf_e("grant"), leaf_e("mask")),
            ),
            vec![
                ("grant@1", Expr::bv(3, 4)),
                ("mask@1", Expr::bv(3, 4)),
            ],
            false,
        ),
        // $countones(count + count) == 3 at count=15
        // (wrapped 14); mathematical width gives 4.
        (
            Prop::ArithCmp {
                lhs: PropExpr::CountOnes(Box::new(bin(
                    "+",
                    leaf_e("count"),
                    leaf_e("count"),
                ))),
                op: "==",
                rhs: PropExpr::Const(3),
            },
            vec![("count@1", Expr::bv(15, 4))],
            true,
        ),
        // $stable(count + 1): 15 -> 0 operands 0 -> 1.
        (
            Prop::sysfn_expr(
                SysFn::Stable,
                bin("+", leaf_e("count"), PropExpr::Const(1)),
            ),
            vec![
                ("count@0", Expr::bv(15, 4)),
                ("count@1", Expr::bv(0, 4)),
            ],
            false,
        ),
        (
            Prop::sysfn_expr(
                SysFn::Stable,
                bin("+", leaf_e("count"), PropExpr::Const(1)),
            ),
            vec![
                ("count@0", Expr::bv(15, 4)),
                ("count@1", Expr::bv(15, 4)),
            ],
            true,
        ),
        // $changed(count & 2): bit1 0 -> 1 (operand
        // 0 -> 2; $rose would test only the LSB).
        (
            Prop::sysfn_expr(
                SysFn::Changed,
                bin("&", leaf_e("count"), PropExpr::Const(2)),
            ),
            vec![
                ("count@0", Expr::bv(1, 4)),
                ("count@1", Expr::bv(3, 4)),
            ],
            true,
        ),
        // $isunknown(expr): constant-false.
        (
            Prop::sysfn_expr(
                SysFn::IsUnknown,
                bin("&", leaf_e("grant"), leaf_e("mask")),
            ),
            vec![("grant@1", Expr::bv(15, 4))],
            false,
        ),
    ];
    for (prop, assigns, expected) in &cases {
        let compiled = prop.compile_at(&ts, 1, 2).unwrap();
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
            "{prop:?} expected {expected}: z3 unsat={} cvc5 unsat={}",
            z.is_unsat(),
            c.is_unsat()
        );
    }
    // Int-sorted operand refuses by name (no width).
    let e = Prop::sysfn_expr(
        SysFn::OneHot,
        bin("+", leaf_e("occ"), PropExpr::Const(1)),
    )
    .compile_at(&ts, 1, 2)
    .unwrap_err();
    assert!(e.contains("Int-sorted"), "{e}");
    println!(
        "sysfn args SMT differential pair-required UNSAT x{}",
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
fn sysfn_args_monitor_native_text() {
    let binds = vec![
        binding("req", 1),
        binding("grant", 4),
        binding("mask", 4),
        binding("count", 4),
    ];
    let prop = Prop::And(vec![
        Prop::sysfn_expr(
            SysFn::OneHot,
            bin("&", leaf_e("grant"), leaf_e("mask")),
        ),
        Prop::ArithCmp {
            lhs: PropExpr::CountOnes(Box::new(bin(
                "+",
                leaf_e("count"),
                leaf_e("count"),
            ))),
            op: "==",
            rhs: PropExpr::Const(3),
        },
        Prop::sysfn_expr(
            SysFn::Stable,
            bin("+", leaf_e("count"), PropExpr::Const(1)),
        ),
    ]);
    let out = emit_native_sva("chk", &named("p_args", prop.clone()), &binds)
        .unwrap();
    for spelling in ["$onehot(", "$countones(", "$stable("] {
        assert!(
            out.property.contains(spelling),
            "{spelling} in {}",
            out.property
        );
    }
    assert_eq!(out.past, 1);
    let mon = emit_monitor("mon", &named("p_args", prop), &binds).unwrap();
    assert_eq!(mon.past, 1);
    assert!(mon.sv.contains("$onehot("), "{}", mon.sv);
    assert!(mon.sv.contains("$countones("), "{}", mon.sv);
    println!("sysfn args monitor/native text as expected");
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "ratchet-sva-sysfn-args-{tag}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Monitor RTL vs bound evaluator and native SVA under
/// Verilator, exact cycles, expression operands.
#[test]
fn sysfn_args_monitor_native_differential() {
    // (req, grant, mask, count) rows, zero-padded after.
    let rows: Vec<[u128; 4]> = vec![
        [0, 3, 1, 15],
        [1, 1, 3, 0],
        [1, 6, 2, 7],
        [0, 0, 15, 8],
        [1, 4, 4, 15],
        [0, 15, 15, 1],
        [1, 2, 2, 15],
        [0, 0, 0, 0],
    ];
    let cases: Vec<(&str, Prop)> = vec![
        (
            "onehot_masked",
            Prop::sysfn_expr(
                SysFn::OneHot,
                bin("&", leaf_e("grant"), leaf_e("mask")),
            ),
        ),
        (
            "countones_wrap",
            Prop::ArithCmp {
                lhs: PropExpr::CountOnes(Box::new(bin(
                    "+",
                    leaf_e("count"),
                    leaf_e("count"),
                ))),
                op: "==",
                rhs: PropExpr::Const(3),
            },
        ),
        (
            "stable_inc",
            Prop::sysfn_expr(
                SysFn::Stable,
                bin("+", leaf_e("count"), PropExpr::Const(1)),
            ),
        ),
        (
            "changed_lsb",
            Prop::sysfn_expr(
                SysFn::Changed,
                bin("&", leaf_e("count"), PropExpr::Const(1)),
            ),
        ),
        (
            "past_countones",
            Prop::ArithCmp {
                lhs: PropExpr::CountOnes(Box::new(PropExpr::Past(
                    Box::new(leaf_e("grant")),
                    1,
                ))),
                op: "==",
                rhs: PropExpr::Const(1),
            },
        ),
    ];
    let binds = vec![
        binding("req", 1),
        binding("grant", 4),
        binding("mask", 4),
        binding("count", 4),
    ];
    let cycles = rows.len() + 4;
    let mut design = String::new();
    let mut tb = String::new();
    tb.push_str(
        "`timescale 1ns/1ps\nmodule tb;\n    logic clk = 0;\n    logic rst = 1;\n",
    );
    let mut pasts = Vec::new();
    for (i, (name, prop)) in cases.iter().enumerate() {
        let named = named(name, prop.clone());
        let mon =
            emit_monitor(&format!("mon{i}"), &named, &binds).unwrap();
        let nat =
            emit_native_sva(&format!("chk{i}"), &named, &binds).unwrap();
        assert_eq!(mon.past, nat.past, "case {name} past depth");
        assert_eq!(mon.window, 0, "case {name} window");
        pasts.push(mon.past as usize);
        design.push_str(&mon.sv);
        design.push_str(&nat.sv);
        tb.push_str(&format!(
            "    logic req{i} = 0;\n    logic [3:0] grant{i} = 0, mask{i} = 0, count{i} = 0;\n    logic bad{i}, hit{i}, valid{i};\n"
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
        let row = rows.get(cyc).copied().unwrap_or([0, 0, 0, 0]);
        for i in 0..cases.len() {
            tb.push_str(&format!(
                "        req{i} = {}; grant{i} = {}; mask{i} = {}; count{i} = {};\n",
                row[0], row[1], row[2], row[3]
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
        "sysfn_args_monitor_native_differential",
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
    let run =
        run_tool(&dir.join("obj/Vtb"), &[], &dir, Duration::from_secs(60));
    assert!(
        run.success,
        "verilator run failed:\n{}\n{}",
        run.stdout, run.stderr
    );
    let stdout = run.stdout;
    let mut mon_bad: Vec<BTreeSet<usize>> =
        vec![BTreeSet::new(); cases.len()];
    let mut sva_fail: Vec<BTreeSet<usize>> =
        vec![BTreeSet::new(); cases.len()];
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
            let row = rows.get(cyc).copied().unwrap_or([0, 0, 0, 0]);
            BTreeMap::from([
                ("req".to_string(), row[0]),
                ("grant".to_string(), row[1]),
                ("mask".to_string(), row[2]),
                ("count".to_string(), row[3]),
            ])
        })
        .collect();
    for (i, (name, prop)) in cases.iter().enumerate() {
        let expected: BTreeSet<usize> = (pasts[i]..cycles)
            .filter(|&t| {
                prop.eval_with_widths(&padded, t, &widths())
                    == Some(false)
            })
            .collect();
        assert_eq!(
            mon_bad[i], expected,
            "case {name}: monitor bad {:?} vs bound evaluator {:?}",
            mon_bad[i], expected
        );
        assert_eq!(
            sva_fail[i], expected,
            "case {name}: native fail {:?} vs expected bad {:?}",
            sva_fail[i], expected
        );
        println!(
            "sysfn args differential {name}: past={} monitor bad {:?} == bound evaluator, native fail {:?}",
            pasts[i], mon_bad[i], sva_fail[i]
        );
    }
}
