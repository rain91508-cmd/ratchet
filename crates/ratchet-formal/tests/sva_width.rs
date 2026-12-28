//! Width-true SVA expression semantics (2026-12-27
//! re-audit item 6): IEEE 1800 sizing at a binding --
//! comparison context width, unsized-constant 32-bit
//! signed, signedness only when every operand is
//! signed, shift/self-determined positions, truncating
//! arithmetic. Differential gates: bound evaluator vs
//! SMT bad/hit over every leaf value, monitor RTL vs
//! native SVA under Verilator at exact cycles, and
//! mutation controls (unbound mathematical evaluation
//! and the explicit-`!= 0` widening each decide
//! differently on the overflow rows).

use ratchet_formal::prop::{parse_prop_str, LeafWidths, Prop};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::spec::SpecRegistry;
use ratchet_formal::sv::{
    emit_monitor, emit_native_sva, run_tool, sanitize, tool_gate, BoundClass,
    BoundLeaf, Timing,
};
use ratchet_formal::ts::TransitionSystem;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::time::Duration;

fn widths() -> LeafWidths {
    BTreeMap::from([
        ("a".to_string(), (false, 1)),
        ("b".to_string(), (false, 1)),
        ("count".to_string(), (false, 4)),
        ("i".to_string(), (false, 2)),
        ("mask".to_string(), (false, 4)),
    ])
}

fn row(a: u128, count: u128, i: u128) -> BTreeMap<String, u128> {
    BTreeMap::from([
        ("a".to_string(), a),
        ("b".to_string(), 0),
        ("count".to_string(), count),
        ("i".to_string(), i),
        ("mask".to_string(), 0b0110),
    ])
}

fn parse(text: &str) -> Prop {
    parse_prop_str(text, &SpecRegistry::default())
        .unwrap_or_else(|e| panic!("{text}: {e}"))
}

fn bound(text: &str, a: u128, count: u128, i: u128) -> Option<bool> {
    parse(text).eval_with_widths(&[row(a, count, i)], 0, &widths())
}

#[test]
fn width_evaluator_bound_directed_and_mutations() {
    let cases: &[(&str, u128, u128, u128, bool)] = &[
        // Truncation at the comparison context width.
        ("count + count == 4'd14", 0, 15, 0, true),
        ("count + count == 4'd14", 0, 7, 0, true),
        ("count + count == 4'd14", 0, 8, 0, false),
        ("count * count == 4'd1", 0, 15, 0, true),
        ("-count == 4'd1", 0, 15, 0, true),
        ("-count == -1", 0, 15, 0, false),
        ("-count == -15", 0, 15, 0, true),
        ("(count << 1) == 4'd0", 0, 8, 0, true),
        ("(count << 1) == 4'd0", 0, 4, 0, false),
        // Unsized constant is 32-bit: no leaf-width wrap,
        // no constant truncation to the leaf width.
        ("count + 1 == 0", 0, 15, 0, false),
        ("count == 20", 0, 4, 0, false),
        ("count + count == 30", 0, 15, 0, true),
        // Signedness: one unsigned operand makes the
        // expression unsigned (zero-extension).
        ("count == 4'sb1111", 0, 15, 0, true),
        ("count > -1", 0, 15, 0, false),
        ("(count / 4'sd2) == 4'd7", 0, 15, 0, true),
        // Both signed: sign-extension to the context.
        ("4'sb1000 + 4'sb1000 == 8'sb11110000", 0, 0, 0, true),
        ("(4'sb1000 >>> 1) == 4'sb1100", 0, 0, 0, true),
        // Bare ~ / reduction / concat exact bound.
        ("~count == 4'hf", 0, 0, 0, true),
        ("~count == 4'hf", 0, 1, 0, false),
        ("~count == 0", 0, 15, 0, false),
        ("&count", 0, 15, 0, true),
        ("&count", 0, 14, 0, false),
        ("~&count", 0, 15, 0, false),
        ("{count, mask} == 8'b11110110", 0, 15, 0, true),
        ("{count, mask} == 8'b11110110", 0, 14, 0, false),
        // Bare arithmetic is self-determined (wraps at
        // 4 bits); explicit != 0 widens to 32 bits.
        ("count + count", 0, 8, 0, false),
        ("count + count", 0, 7, 0, true),
        ("(count + count) != 0", 0, 8, 0, true),
        // Shift amount is self-determined: i+i wraps at
        // 2 bits (3+3=2), so 1<<2, not 1<<6.
        ("(count << (i + i)) == 4'd4", 0, 1, 3, true),
        // Ternary branches take the comparison context.
        ("(a ? count + count : mask) == 4'd14", 1, 15, 0, true),
        ("(a ? count + count : mask) == 4'd14", 0, 15, 0, false),
        // Select base is self-determined.
        ("(~count)[3:0] == 4'hf", 0, 0, 0, true),
        ("(~count)[3:0] == 4'hf", 0, 15, 0, false),
    ];
    for (text, a, count, i, want) in cases {
        assert_eq!(
            bound(text, *a, *count, *i),
            Some(*want),
            "{text} a={a} count={count} i={i}"
        );
    }
    // Mutation controls: unbound mathematical evaluation
    // decides the overflow rows differently (or stays
    // undecided where the bound form is exact).
    let rows = vec![row(0, 15, 0)];
    assert_eq!(
        parse("count + count == 4'd14").eval(&rows, 0),
        Some(false),
        "mathematical mutation must differ"
    );
    assert_eq!(parse("~count == 4'hf").eval(&rows, 0), None);
    assert_eq!(parse("&count").eval(&rows, 0), None);
    assert_eq!(parse("count == 4'sb1111").eval(&rows, 0), None);
    assert_eq!(
        parse("{count, mask} == 8'b11110110").eval(&rows, 0),
        None
    );
    let rows8 = vec![row(0, 8, 0)];
    assert_eq!(
        parse("count + count").eval(&rows8, 0),
        Some(true),
        "mathematical bare-expression mutation must differ"
    );
    // Leaf comparison against an out-of-range / negative
    // constant takes the unsized-constant width bound.
    assert_eq!(
        Prop::cmp("count", "==", 20)
            .eval_with_widths(&[row(0, 4, 0)], 0, &widths()),
        Some(false)
    );
    assert_eq!(
        Prop::cmp("count", ">", -1)
            .eval_with_widths(&[row(0, 15, 0)], 0, &widths()),
        Some(false)
    );
    assert_eq!(
        Prop::cmp("count", ">", -1).eval(&[row(0, 15, 0)], 0),
        Some(true),
        "unbound leaf mutation must differ"
    );
    // Int-sorted leaf (absent from the binding) keeps
    // mathematical arithmetic: named boundary.
    assert_eq!(
        parse("count + count == 4'd14")
            .eval_with_widths(&rows, 0, &LeafWidths::new()),
        Some(false)
    );
    // Binding is idempotent.
    let p = parse("count + count == 4'd14");
    assert_eq!(
        p.bind_leaf_widths(&widths()),
        p.bind_leaf_widths(&widths()).bind_leaf_widths(&widths())
    );
    // Case scrutinee/items size to the widest side.
    let props = ratchet::sva! {
        census(a, b, count, i, mask);
        wc: assert property (@(posedge clk)
            case (count + count)
                4'd14: a;
                default: !a;
            endcase);
    };
    assert_eq!(
        props[0].prop.eval_with_widths(&[row(1, 15, 0)], 0, &widths()),
        Some(true)
    );
    assert_eq!(
        props[0].prop.eval_with_widths(&[row(1, 8, 0)], 0, &widths()),
        Some(false)
    );
    println!("width evaluator bound exact, mutations distinguished");
}

#[test]
fn width_smt_bad_hit_differential() {
    let ts = TransitionSystem {
        name: "width_diff".into(),
        leaves: BTreeMap::from([
            ("a".to_string(), Expr::bool_var("a")),
            ("b".to_string(), Expr::bool_var("b")),
            ("count".to_string(), Expr::bv_var("count", 4)),
            ("i".to_string(), Expr::bv_var("i", 2)),
            ("mask".to_string(), Expr::bv_var("mask", 4)),
        ]),
        ..Default::default()
    };
    let texts = [
        "count + count == 4'd14",
        "count * count == 4'd1",
        "-count == 4'd1",
        "-count == -15",
        "(count << 1) == 4'd0",
        "count + 1 == 0",
        "count == 20",
        "count == 4'sb1111",
        "count > -1",
        "(count / 4'sd2) == 4'd7",
        "~count == 4'hf",
        "~count == 0",
        "&count",
        "~&count",
        "{count, mask} == 8'b11110110",
        "count + count",
        "(count + count) != 0",
        "(count << (i + i)) == 4'd4",
        "(a ? count + count : mask) == 4'd14",
        "(~count)[3:0] == 4'hf",
        "(count & mask) == 4'b0010",
        "(count | 4'h8) != 0",
        "count inside {1, [3:5], 9}",
        "count ==? 4'b10??",
    ];
    for text in texts {
        let prop = parse(text);
        let bad = prop.compile_at(&ts, 0, 1).unwrap().not();
        let hit = prop.compile_hit_at(&ts, 0, 1).unwrap();
        for a in 0..2u128 {
            for count in 0..16u128 {
                for i in 0..4u128 {
                    let rows = vec![row(a, count, i)];
                    let env: BTreeMap<String, u128> = rows[0]
                        .iter()
                        .map(|(k, v)| (format!("{k}@0"), *v))
                        .collect();
                    let verdict =
                        prop.eval_with_widths(&rows, 0, &widths());
                    assert_eq!(
                        bad.eval(&env) != 0,
                        verdict == Some(false),
                        "{text} bad a={a} count={count} i={i} verdict={verdict:?}"
                    );
                    assert_eq!(
                        hit.eval(&env) != 0,
                        verdict == Some(true),
                        "{text} hit a={a} count={count} i={i} verdict={verdict:?}"
                    );
                }
            }
        }
    }
    println!("width SMT bad/hit differential exact");
}

fn binding(leaf: &str, width: u32, sort: Sort) -> BoundLeaf {
    BoundLeaf {
        leaf: leaf.to_string(),
        class: BoundClass::CalleeCalled,
        sort,
        width,
        timing: Timing::Comb,
        expr: leaf.to_string(),
        init: 0,
        uninit: false,
    }
}

#[test]
fn width_monitor_native_verilator_differential() {
    let props = ratchet::sva! {
        census(a, b, count, i, mask);
        w_add: assert property (@(posedge clk) count + count == 4'd14 |-> count == 4'd7 || count == 4'd15);
        w_wrap: cover property (@(posedge clk) count + count == 4'd14);
        w_bare: cover property (@(posedge clk) count + count);
        w_not: cover property (@(posedge clk) ~count == 4'hf);
        w_red: assert property (@(posedge clk) &count |-> count == 4'hf);
        w_signed: cover property (@(posedge clk) count == 4'sb1111);
        w_shift: cover property (@(posedge clk) (count << 1) == 4'd0);
        w_concat: cover property (@(posedge clk) {count, mask} == 8'b11110110);
        w_unsized: assert property (@(posedge clk) count + 1 != 0);
    };
    let counts: Vec<u128> = vec![15, 7, 8, 0, 1, 15, 0, 0, 0, 0];
    let binds = vec![
        binding("a", 1, Sort::Bool),
        binding("b", 1, Sort::Bool),
        binding("count", 4, Sort::Bv(4)),
        binding("i", 2, Sort::Bv(2)),
        binding("mask", 4, Sort::Bv(4)),
    ];
    // Native text carries the sizing cast, not the old
    // 128-bit mathematical resize.
    let chk = emit_native_sva("chk_width", &props[1], &binds).unwrap();
    assert!(
        chk.sv.contains("4'(leaf_count)") && !chk.sv.contains("128'"),
        "native width text: {}",
        chk.sv
    );
    let cycles = counts.len() + 4;
    let mut design = String::new();
    let mut tb = String::new();
    tb.push_str("`timescale 1ns/1ps\nmodule tb;\n    logic clk = 0;\n    logic rst = 1;\n");
    for (idx, named) in props.iter().enumerate() {
        let mon = emit_monitor(&format!("mon{idx}"), named, &binds).unwrap();
        let chk = emit_native_sva(&format!("chk{idx}"), named, &binds).unwrap();
        design.push_str(&mon.sv);
        design.push_str(&chk.sv);
        tb.push_str(&format!(
            "    logic a{idx} = 0, b{idx} = 0;\n    logic [3:0] count{idx} = 0;\n    logic [1:0] i{idx} = 0;\n    logic [3:0] mask{idx} = 4'b0110;\n    logic bad{idx}, hit{idx}, valid{idx};\n"
        ));
        let mut leaves = BTreeSet::new();
        named.prop.leaves(&mut leaves);
        let conns: Vec<String> = leaves
            .iter()
            .map(|l| format!(".in_{l}({l}{idx})"))
            .collect();
        let conns = conns.join(", ");
        tb.push_str(&format!(
            "    mon{idx} u_mon{idx} (.clk(clk), .rst(rst), {conns}, .bad(bad{idx}), .hit(hit{idx}), .attempt_valid(valid{idx}));\n"
        ));
        tb.push_str(&format!(
            "    chk{idx} u_chk{idx} (.clk(clk), .rst(rst), {conns});\n"
        ));
    }
    tb.push_str("    initial begin\n        #2 clk = 1; #5 clk = 0; rst = 0;\n");
    for cyc in 0..cycles {
        let count = counts.get(cyc).copied().unwrap_or(0);
        for idx in 0..props.len() {
            tb.push_str(&format!("        count{idx} = {count};\n"));
        }
        for idx in 0..props.len() {
            tb.push_str(&format!(
                "        #0 $display(\"MON {idx} {cyc} bad=%0d hit=%0d valid=%0d\", bad{idx}, hit{idx}, valid{idx});\n"
            ));
        }
        tb.push_str("        #4; #1 clk = 1; #5 clk = 0;\n");
    }
    tb.push_str("        $finish;\n    end\nendmodule\n");
    let dir: PathBuf =
        std::env::temp_dir().join(format!("ratchet-sva-width-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("design.sv"), &design).unwrap();
    std::fs::write(dir.join("tb.sv"), &tb).unwrap();
    let Some(verilator) =
        tool_gate("sva_width_differential", "RATCHET_FORMAL_VERILATOR", "verilator")
    else {
        return;
    };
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
    assert!(
        run.success,
        "verilator run failed:\n{}\n{}",
        run.stdout, run.stderr
    );
    let mut mon_rows: BTreeMap<(usize, usize), (bool, bool, bool)> =
        Default::default();
    let mut sva_fail: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); props.len()];
    let mut sva_hit: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); props.len()];
    let label_to_case: BTreeMap<String, usize> = props
        .iter()
        .enumerate()
        .map(|(idx, p)| (sanitize(p.name.as_deref().unwrap()), idx))
        .collect();
    for line in run.stdout.lines() {
        if let Some(rest) = line.strip_prefix("MON ") {
            let parts: Vec<&str> = rest.split_whitespace().collect();
            let idx: usize = parts[0].parse().unwrap();
            let cyc: usize = parts[1].parse().unwrap();
            let get = |k: &str| {
                parts
                    .iter()
                    .find_map(|p| p.strip_prefix(k))
                    .map(|v| v == "1")
                    .unwrap_or(false)
            };
            mon_rows.insert((idx, cyc), (get("bad="), get("hit="), get("valid=")));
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
            sva_fail[label_to_case[label]].insert(cyc);
        } else if let Some(rest) = line.strip_prefix("RATCHET_SVA_HIT ") {
            let mut it = rest.split_whitespace();
            let label = it.next().unwrap();
            let cyc: usize = it
                .next()
                .unwrap()
                .strip_prefix("cyc=")
                .unwrap()
                .parse()
                .unwrap();
            sva_hit[label_to_case[label]].insert(cyc);
        }
    }
    for (idx, named) in props.iter().enumerate() {
        let mon_bad: BTreeSet<usize> = (0..cycles)
            .filter(|&c| {
                let (bad, _, valid) = mon_rows[&(idx, c)];
                valid && bad
            })
            .collect();
        let mon_hit: BTreeSet<usize> = (0..cycles)
            .filter(|&c| {
                let (_, hit, valid) = mon_rows[&(idx, c)];
                valid && hit
            })
            .collect();
        if named.kind != ratchet_formal::prop::PropKind::Cover {
            assert_eq!(
                mon_bad, sva_fail[idx],
                "{} monitor bad vs native FAIL",
                named.name.as_deref().unwrap()
            );
            assert!(mon_bad.is_empty(), "{} must never fail", named.name.as_deref().unwrap());
        } else {
            assert_eq!(
                mon_hit, sva_hit[idx],
                "{} monitor hit vs native HIT",
                named.name.as_deref().unwrap()
            );
            // Bound-evaluator verdicts at the same cycles.
            let want: BTreeSet<usize> = (0..cycles)
                .filter(|&c| {
                    let count = counts.get(c).copied().unwrap_or(0);
                    named.prop.eval_with_widths(&[row(0, count, 0)], 0, &widths())
                        == Some(true)
                })
                .collect();
            assert_eq!(
                mon_hit, want,
                "{} monitor hit vs bound evaluator",
                named.name.as_deref().unwrap()
            );
        }
    }
    println!("width monitor/native Verilator differential exact");
}
