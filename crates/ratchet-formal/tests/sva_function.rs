//! Pure helper function calls in sva! (2026-12-27
//! re-audit: function calls were the remaining
//! expression refusal). IEEE 1800 13.4 declarations
//! restricted to the pure fragment: input formals,
//! local declarations/assignments, one return
//! expression; expansion is token substitution, so
//! evaluator/SMT/monitor/native see the inline
//! expression. Typed formals/locals/return truncate
//! in their assignment context. Differential gates:
//! AST identity vs the inline spelling, evaluator
//! directed + mutation controls (return truncation,
//! signed return, boundary), SMT bad/hit vs evaluator
//! over every leaf value, monitor vs native SVA under
//! Verilator at exact cycles, named refusals for the
//! impure forms.

use ratchet_formal::prop::LeafWidths;
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::sv::{
    emit_monitor, emit_native_sva, run_tool, sanitize, tool_gate,
    BoundClass, BoundLeaf, Timing,
};
use ratchet_formal::ts::TransitionSystem;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::time::Duration;

fn widths() -> LeafWidths {
    BTreeMap::from([
        ("req".to_string(), (false, 1)),
        ("grant".to_string(), (false, 1)),
        ("count".to_string(), (false, 4)),
        ("cap".to_string(), (false, 4)),
    ])
}

fn row(req: u128, grant: u128, count: u128, cap: u128) -> BTreeMap<String, u128> {
    BTreeMap::from([
        ("req".to_string(), req),
        ("grant".to_string(), grant),
        ("count".to_string(), count),
        ("cap".to_string(), cap),
    ])
}

macro_rules! fn_props {
    () => {
        ratchet::sva! {
            census(req, grant, count, cap);
            function automatic int room(input int count, input int cap);
                return cap - count;
            endfunction
            function bit full(input int count, input int cap);
                int t;
                t = count;
                return t >= cap;
            endfunction : full
            function logic [3:0] low(input logic [7:0] x);
                return x;
            endfunction
            function int neg(input int x);
                return -x;
            endfunction
            function bit both(input bit a, input bit b);
                return a && b;
            endfunction
            function int twice(input int x);
                return x + x;
            endfunction
            function int dec;
                input int x;
                dec = x - 1;
            endfunction
            function int bump(input int x);
                int t = x;
                t += 2;
                return t;
            endfunction
            room_pos: cover property (@(posedge clk) room(count, cap) > 0);
            full_imp: assert property (@(posedge clk)
                full(count, cap) |-> count >= cap);
            low_trunc: cover property (@(posedge clk)
                low(8'h1f) == 4'hf);
            neg_signed: cover property (@(posedge clk) neg(count) < 0);
            both_cov: cover property (@(posedge clk) both(req, grant));
            nested: cover property (@(posedge clk)
                room(twice(count), cap) >= 0);
            dec_cov: cover property (@(posedge clk) dec(count) == 2);
            bump_cov: cover property (@(posedge clk) bump(count) == 5);
        }
    };
}

#[test]
fn function_surface_ast_and_evaluator() {
    let props = fn_props!();
    assert_eq!(props.len(), 8);
    // AST identity vs the inline spelling (typed
    // formal/return wraps spelled as casts).
    let inline = ratchet_formal::prop::parse_prop_str(
        "(((cap as i32) - (count as i32)) as i32) > 0",
        &ratchet_formal::spec::SpecRegistry::default(),
    )
    .unwrap();
    assert_eq!(props[0].prop, inline, "function AST != inline AST");
    let eval = |idx: usize, r: BTreeMap<String, u128>| {
        props[idx].prop.eval_with_widths(&[r], 0, &widths())
    };
    // room boundary: cap == count is not positive.
    assert_eq!(eval(0, row(0, 0, 3, 4)), Some(true));
    assert_eq!(eval(0, row(0, 0, 4, 4)), Some(false));
    assert_eq!(eval(0, row(0, 0, 5, 4)), Some(false));
    // full at the boundary, local-variable form.
    assert_eq!(eval(1, row(0, 0, 4, 4)), Some(true));
    assert_eq!(eval(1, row(0, 0, 3, 4)), Some(true));
    // Return truncation mutation: without the [3:0]
    // return wrap, low(8'h1f) would be 31, not 15.
    assert_eq!(eval(2, row(0, 0, 0, 0)), Some(true));
    // Signed return mutation: an unsigned return
    // would make neg(count) huge, never < 0.
    assert_eq!(eval(3, row(0, 0, 1, 0)), Some(true));
    assert_eq!(eval(3, row(0, 0, 0, 0)), Some(false));
    assert_eq!(eval(4, row(1, 1, 0, 0)), Some(true));
    assert_eq!(eval(4, row(1, 0, 0, 0)), Some(false));
    // Nested call: room(2*count, cap) >= 0 iff cap >= 2*count.
    assert_eq!(eval(5, row(0, 0, 2, 4)), Some(true));
    assert_eq!(eval(5, row(0, 0, 3, 4)), Some(false));
    // Non-ANSI header + assign-to-name return.
    assert_eq!(eval(6, row(0, 0, 3, 0)), Some(true));
    assert_eq!(eval(6, row(0, 0, 4, 0)), Some(false));
    // Local init + compound assignment.
    assert_eq!(eval(7, row(0, 0, 3, 0)), Some(true));
    assert_eq!(eval(7, row(0, 0, 4, 0)), Some(false));
    println!("function surface AST + evaluator exact, mutations distinguished");
}

#[test]
fn function_smt_bad_hit_differential() {
    let props = fn_props!();
    let ts = TransitionSystem {
        name: "fn_diff".into(),
        leaves: BTreeMap::from([
            ("req".to_string(), Expr::bool_var("req")),
            ("grant".to_string(), Expr::bool_var("grant")),
            ("count".to_string(), Expr::bv_var("count", 4)),
            ("cap".to_string(), Expr::bv_var("cap", 4)),
        ]),
        ..Default::default()
    };
    for named in &props {
        let bad = named.prop.compile_at(&ts, 0, 1).unwrap().not();
        let hit = named.prop.compile_hit_at(&ts, 0, 1).unwrap();
        for req in 0..2u128 {
            for grant in 0..2u128 {
                for count in 0..16u128 {
                    for cap in 0..16u128 {
                        let rows = vec![row(req, grant, count, cap)];
                        let env: BTreeMap<String, u128> = rows[0]
                            .iter()
                            .map(|(k, v)| (format!("{k}@0"), *v))
                            .collect();
                        let verdict = named
                            .prop
                            .eval_with_widths(&rows, 0, &widths());
                        assert_eq!(
                            bad.eval(&env) != 0,
                            verdict == Some(false),
                            "{} bad req={req} grant={grant} count={count} cap={cap}",
                            named.name.as_deref().unwrap_or("?")
                        );
                        assert_eq!(
                            hit.eval(&env) != 0,
                            verdict == Some(true),
                            "{} hit req={req} grant={grant} count={count} cap={cap}",
                            named.name.as_deref().unwrap_or("?")
                        );
                    }
                }
            }
        }
    }
    println!("function SMT bad/hit differential exact");
}

fn expand(src: &str) -> Result<String, String> {
    let ts: proc_macro2::TokenStream = src.parse().expect("tokenizes");
    ratchet_derive::expand_sva(ts)
        .map(|out| out.to_string())
        .map_err(|e| e.to_string())
}

#[test]
fn function_impure_forms_refuse_by_name() {
    const C: &str = "census(req, grant, count, cap); ";
    let cases: &[(&str, &str)] = &[
        (
            "function int f(input int x); return f(x); endfunction \
             assert property (@(posedge clk) f(count) > 0);",
            "recursive function",
        ),
        (
            "function int f(input int x); return x + count; endfunction \
             assert property (@(posedge clk) f(count) > 0);",
            "global leaf read",
        ),
        (
            "function int f(output int x); return 1; endfunction",
            "output formal",
        ),
        (
            "function static int f(input int x); return x; endfunction",
            "static function",
        ),
        (
            "function void f(input int x); return; endfunction",
            "void function return",
        ),
        (
            "function int f(input int x = 1); return x; endfunction",
            "default value for formal",
        ),
        (
            "function int f(input int x); if (x > 0) return x; return 0; endfunction",
            "statement `if ..`",
        ),
        (
            "function int f(input int x); return #1 x; endfunction",
            "timing/temporal",
        ),
        (
            "function int f(input int x); return g(x); endfunction \
             assert property (@(posedge clk) f(count) > 0);",
            "undeclared function call",
        ),
        (
            "function int f(input int x); return y; endfunction",
            "undeclared identifier",
        ),
        (
            "function int f(input int x); int t = x; endfunction",
            "no return value",
        ),
        (
            "function int f(input int x); return x; return x; endfunction",
            "statements after return",
        ),
        (
            "task t(input int x); endtask",
            "task declaration",
        ),
        (
            "assert property (@(posedge clk) function int f(input int x); return x; endfunction);",
            "function declaration inside a property",
        ),
        (
            "function int f(input int x); return x; endfunction : g",
            "does not match function",
        ),
        (
            "function logic signed [5:0] f(input int x); return x; endfunction",
            "signed function return width 6",
        ),
        (
            "function int f(input int x); static int t; return x; endfunction",
            "static local",
        ),
        (
            "function int f(input int x); return x ##1 x; endfunction",
            "timing/temporal",
        ),
        (
            "function int f(input int x); $display(x); return x; endfunction",
            "statement starting",
        ),
    ];
    for (src, needle) in cases {
        let err = expand(&format!("{C}{src}"))
            .expect_err(&format!("must refuse: {src}"));
        assert!(
            err.contains(needle),
            "{src}\n  error: {err}\n  needle: {needle}"
        );
        assert!(
            err.contains("outside the supported fragment")
                || err.contains("named refusal"),
            "{src}: refusal must be named, got: {err}"
        );
    }
    println!("function impure forms refuse by name: {} cases", cases.len());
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
fn function_monitor_native_verilator_differential() {
    let props = fn_props!();
    // (req, grant, count, cap) per cycle.
    let stim: Vec<(u128, u128, u128, u128)> = vec![
        (1, 1, 3, 4),
        (1, 0, 4, 4),
        (0, 1, 5, 4),
        (1, 1, 0, 0),
        (0, 0, 2, 4),
        (1, 1, 3, 8),
        (0, 0, 0, 0),
        (0, 0, 0, 0),
    ];
    let binds = vec![
        binding("req", 1, Sort::Bool),
        binding("grant", 1, Sort::Bool),
        binding("count", 4, Sort::Bv(4)),
        binding("cap", 4, Sort::Bv(4)),
    ];
    let cycles = stim.len() + 4;
    let mut design = String::new();
    let mut tb = String::new();
    tb.push_str("`timescale 1ns/1ps\nmodule tb;\n    logic clk = 0;\n    logic rst = 1;\n");
    for (idx, named) in props.iter().enumerate() {
        let mon = emit_monitor(&format!("mon{idx}"), named, &binds).unwrap();
        let chk = emit_native_sva(&format!("chk{idx}"), named, &binds).unwrap();
        design.push_str(&mon.sv);
        design.push_str(&chk.sv);
        tb.push_str(&format!(
            "    logic req{idx} = 0, grant{idx} = 0;\n    logic [3:0] count{idx} = 0, cap{idx} = 0;\n    logic bad{idx}, hit{idx}, valid{idx};\n"
        ));
        let mut leaves = BTreeSet::new();
        named.prop.leaves(&mut leaves);
        let conns: Vec<String> = leaves
            .iter()
            .map(|l| format!(".in_{l}({l}{idx})"))
            .collect();
        let conns = if conns.is_empty() {
            String::new()
        } else {
            format!(", {}", conns.join(", "))
        };
        tb.push_str(&format!(
            "    mon{idx} u_mon{idx} (.clk(clk), .rst(rst){conns}, .bad(bad{idx}), .hit(hit{idx}), .attempt_valid(valid{idx}));\n"
        ));
        tb.push_str(&format!(
            "    chk{idx} u_chk{idx} (.clk(clk), .rst(rst){conns});\n"
        ));
    }
    tb.push_str("    initial begin\n        #2 clk = 1; #5 clk = 0; rst = 0;\n");
    for cyc in 0..cycles {
        let (req, grant, count, cap) =
            stim.get(cyc).copied().unwrap_or((0, 0, 0, 0));
        for idx in 0..props.len() {
            tb.push_str(&format!(
                "        req{idx} = {req}; grant{idx} = {grant}; count{idx} = {count}; cap{idx} = {cap};\n"
            ));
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
        std::env::temp_dir().join(format!("ratchet-sva-function-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("design.sv"), &design).unwrap();
    std::fs::write(dir.join("tb.sv"), &tb).unwrap();
    let Some(verilator) =
        tool_gate("sva_function_differential", "RATCHET_FORMAL_VERILATOR", "verilator")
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
    // Monitor bad/hit equals native SVA fail/hit at the
    // deciding cycle, and the evaluator agrees on the
    // stimulus rows (window-0 properties).
    for (idx, named) in props.iter().enumerate() {
        for cyc in 0..stim.len() {
            let (bad, hit, _valid) = mon_rows[&(idx, cyc)];
            if named.kind != ratchet_formal::prop::PropKind::Cover {
                assert_eq!(
                    bad,
                    sva_fail[idx].contains(&cyc),
                    "{} monitor bad vs native fail cycle {cyc}",
                    named.name.as_deref().unwrap_or("?")
                );
            }
            if named.kind == ratchet_formal::prop::PropKind::Cover {
            assert_eq!(
                hit,
                sva_hit[idx].contains(&cyc),
                "{} monitor hit vs native hit cycle {cyc}",
                named.name.as_deref().unwrap_or("?")
            );
            }
            let (req, grant, count, cap) = stim[cyc];
            let verdict = named.prop.eval_with_widths(
                &[row(req, grant, count, cap)],
                0,
                &widths(),
            );
            assert_eq!(
                hit,
                verdict == Some(true),
                "{} monitor hit vs evaluator cycle {cyc}",
                named.name.as_deref().unwrap_or("?")
            );
            if named.kind != ratchet_formal::prop::PropKind::Cover {
                assert_eq!(
                    bad,
                    verdict == Some(false),
                    "{} monitor bad vs evaluator cycle {cyc}",
                    named.name.as_deref().unwrap_or("?")
                );
            }
        }
    }
    println!("function monitor/native/evaluator differential exact");
}
