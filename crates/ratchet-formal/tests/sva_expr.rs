//! SV expression breadth (2026-12-27 syntax audit):
//! bitwise `& | ^ ~`, reduction `&x |x ^x ~&x ~|x ~^x`,
//! shifts `<< >> >>>`, ternary `c ? a : b`, bit/part/
//! indexed-part selects, sized/unsized based literals,
//! at SV precedence. Differential gates: sva! surface
//! AST exact, evaluator directed + mutation controls,
//! SMT bad/hit vs evaluator over every leaf value,
//! monitor RTL vs native SVA under Verilator at exact
//! cycles. Concat/replication, `inside`, case/wildcard
//! equality (2026-12-27) ride the same gates. Width
//! boundary pinned: bare `~x` / `&x` and a
//! signed sized literal against a leaf are evaluator-
//! undecided (trace rows carry no leaf width) and exact
//! on the bound SMT/monitor/native routes.

use ratchet_formal::prop::{parse_prop_str, Prop, PropExpr};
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

fn leaf(name: &str) -> PropExpr {
    PropExpr::Leaf(name.into())
}

fn row(a: u128, b: u128, count: u128, i: u128) -> BTreeMap<String, u128> {
    BTreeMap::from([
        ("a".to_string(), a),
        ("b".to_string(), b),
        ("count".to_string(), count),
        ("i".to_string(), i),
        ("mask".to_string(), 0b0110),
    ])
}

fn parse(text: &str) -> Prop {
    parse_prop_str(text, &SpecRegistry::default())
        .unwrap_or_else(|e| panic!("{text}: {e}"))
}

#[test]
fn expr_surface_ast_and_precedence() {
    let props = ratchet::sva! {
        census(a, b, count, i, mask);
        p_and: assert property (@(posedge clk) (count & mask) == 4'b0010);
        p_or: assert property (@(posedge clk) (count | 4'h8) != 0);
        p_xor: assert property (@(posedge clk) (count ^ mask) == 0);
        p_not: assert property (@(posedge clk) (~count & 4'hf) == 4'hf);
        p_red: assert property (@(posedge clk) ^count);
        p_shift: assert property (@(posedge clk) (count << 1) == 8);
        p_tern: assert property (@(posedge clk) (a ? count : mask) == 3);
        p_part: assert property (@(posedge clk) count[3:2] == 2'b10);
        p_bit: assert property (@(posedge clk) count[i] == 1);
        p_idx: assert property (@(posedge clk) count[i +: 2] == 2'b11);
        p_sized: assert property (@(posedge clk) count == 4'sd3);
        p_prec: assert property (@(posedge clk) count & 2 == 2);
        p_concat: assert property (@(posedge clk) {count[3:2], mask[1:0]} == 4'b1010);
        p_repl: assert property (@(posedge clk) {2{a}} == 2'b11);
        p_inside: assert property (@(posedge clk) count inside {1, [3:5], 4'b10xx});
        p_case: assert property (@(posedge clk) count === 4'd3);
        p_wild: assert property (@(posedge clk) count ==? 4'b10??);
    };
    let got: Vec<Prop> = props.into_iter().map(|p| p.prop).collect();
    let cmp = |lhs: PropExpr, op: &'static str, rhs: PropExpr| Prop::ArithCmp {
        lhs,
        op,
        rhs,
    };
    let want = vec![
        cmp(
            PropExpr::Bin("&", Box::new(leaf("count")), Box::new(leaf("mask"))),
            "==",
            PropExpr::SizedConst(2, 4, false),
        ),
        cmp(
            PropExpr::Bin(
                "|",
                Box::new(leaf("count")),
                Box::new(PropExpr::SizedConst(8, 4, false)),
            ),
            "!=",
            PropExpr::Const(0),
        ),
        cmp(
            PropExpr::Bin("^", Box::new(leaf("count")), Box::new(leaf("mask"))),
            "==",
            PropExpr::Const(0),
        ),
        cmp(
            PropExpr::Bin(
                "&",
                Box::new(PropExpr::BitNot(Box::new(leaf("count")))),
                Box::new(PropExpr::SizedConst(15, 4, false)),
            ),
            "==",
            PropExpr::SizedConst(15, 4, false),
        ),
        cmp(
            PropExpr::Reduce("^", Box::new(leaf("count"))),
            "!=",
            PropExpr::SizedConst(0, 1, false),
        ),
        cmp(
            PropExpr::Bin(
                "<<",
                Box::new(leaf("count")),
                Box::new(PropExpr::Const(1)),
            ),
            "==",
            PropExpr::Const(8),
        ),
        cmp(
            PropExpr::Ternary(
                Box::new(Prop::leaf("a")),
                Box::new(leaf("count")),
                Box::new(leaf("mask")),
            ),
            "==",
            PropExpr::Const(3),
        ),
        cmp(
            PropExpr::Select(
                Box::new(leaf("count")),
                Box::new(PropExpr::Const(2)),
                2,
            ),
            "==",
            PropExpr::SizedConst(2, 2, false),
        ),
        cmp(
            PropExpr::Select(Box::new(leaf("count")), Box::new(leaf("i")), 1),
            "==",
            PropExpr::Const(1),
        ),
        cmp(
            PropExpr::Select(Box::new(leaf("count")), Box::new(leaf("i")), 2),
            "==",
            PropExpr::SizedConst(3, 2, false),
        ),
        cmp(
            leaf("count"),
            "==",
            PropExpr::SizedConst(3, 4, true),
        ),
        // SV precedence: equality binds tighter than &,
        // so this is count & (2 == 2), not (count & 2) == 2.
        cmp(
            PropExpr::Bin(
                "&",
                Box::new(leaf("count")),
                Box::new(PropExpr::Ternary(
                    Box::new(cmp(
                        PropExpr::Const(2),
                        "==",
                        PropExpr::Const(2),
                    )),
                    Box::new(PropExpr::Const(1)),
                    Box::new(PropExpr::Const(0)),
                )),
            ),
            "!=",
            PropExpr::SizedConst(0, 1, false),
        ),
        cmp(
            PropExpr::Concat(vec![
                PropExpr::Select(
                    Box::new(leaf("count")),
                    Box::new(PropExpr::Const(2)),
                    2,
                ),
                PropExpr::Select(
                    Box::new(leaf("mask")),
                    Box::new(PropExpr::Const(0)),
                    2,
                ),
            ]),
            "==",
            PropExpr::SizedConst(10, 4, false),
        ),
        cmp(
            PropExpr::Concat(vec![leaf("a"), leaf("a")]),
            "==",
            PropExpr::SizedConst(3, 2, false),
        ),
        Prop::Or(vec![
            cmp(leaf("count"), "==", PropExpr::Const(1)),
            Prop::And(vec![
                cmp(leaf("count"), ">=", PropExpr::Const(3)),
                cmp(leaf("count"), "<=", PropExpr::Const(5)),
            ]),
            // Pattern 4'b10xx: value 8, mask 1100, known
            // MSB pins bits above the width to zero.
            cmp(
                PropExpr::Bin(
                    "&",
                    Box::new(leaf("count")),
                    Box::new(PropExpr::SizedConst(
                        (0b1100u128 | (u128::MAX << 4)) as i128,
                        128,
                        false,
                    )),
                ),
                "==",
                PropExpr::SizedConst(8, 4, false),
            ),
        ]),
        cmp(leaf("count"), "==", PropExpr::SizedConst(3, 4, false)),
        cmp(
            PropExpr::Bin(
                "&",
                Box::new(leaf("count")),
                Box::new(PropExpr::SizedConst(
                    (0b1100u128 | (u128::MAX << 4)) as i128,
                    128,
                    false,
                )),
            ),
            "==",
            PropExpr::SizedConst(8, 4, false),
        ),
    ];
    assert_eq!(got, want);
    // Precedence mutation: parenthesized form differs on
    // count=2 (SV: 2 & 1 = 0 false; paren: (2&2)==2 true).
    let rows = vec![row(0, 0, 2, 0)];
    assert_eq!(got[11].eval(&rows, 0), Some(false));
    assert_eq!(parse("(count & 2) == 2").eval(&rows, 0), Some(true));
    println!("expr surface AST exact, SV precedence pinned");
}

#[test]
fn expr_evaluator_directed_and_mutations() {
    let cases: &[(&str, u128, u128, u128, Option<bool>)] = &[
        // (text, a, count, i, verdict)
        ("(count & 4'b0110) == 4'b0010", 0, 0b1010, 0, Some(true)),
        ("(count & 4'b0110) == 4'b0010", 0, 0b0110, 0, Some(false)),
        ("(count | 8'h80) == 8'h85", 0, 5, 0, Some(true)),
        ("(count ^ mask) == 0", 0, 0b0110, 0, Some(true)),
        ("(~count & 4'hf) == 4'hf", 0, 0, 0, Some(true)),
        ("(~count & 4'hf) == 4'hf", 0, 1, 0, Some(false)),
        // Bare ~ / & reduction: evaluator-undecided.
        ("~count == 4'hf", 0, 0, 0, None),
        ("&count", 0, 15, 0, None),
        ("|count", 0, 0, 0, Some(false)),
        ("^count", 0, 0b1011, 0, Some(true)),
        ("~^count", 0, 0b1011, 0, Some(false)),
        ("~|count", 0, 0, 0, Some(true)),
        ("(count << 2) == 12", 0, 3, 0, Some(true)),
        ("(count >> 1) == 3", 0, 7, 0, Some(true)),
        ("(count << i) == 8", 0, 2, 2, Some(true)),
        // Arithmetic shift of a signed sized literal;
        // logical shift mutation differs.
        ("(4'sb1000 >>> 1) == 4'sb1100", 0, 0, 0, Some(true)),
        ("(4'sb1000 >> 1) == 4'sb1100", 0, 0, 0, Some(false)),
        ("(a ? count : mask) == 3", 1, 3, 0, Some(true)),
        ("(a ? count : mask) == 3", 0, 3, 0, Some(false)),
        ("(a ? count : mask) == 6", 0, 3, 0, Some(true)),
        ("count[3:2] == 2'b10", 0, 0b1010, 0, Some(true)),
        ("count[3:3] == 1", 0, 0b1010, 0, Some(true)),
        ("(count)[1] == 1", 0, 0b1010, 0, Some(true)),
        ("count[i] == 1", 0, 0b1010, 1, Some(true)),
        ("count[i] == 1", 0, 0b1010, 0, Some(false)),
        ("count[i +: 2] == 2'b11", 0, 0b0110, 1, Some(true)),
        ("count[i -: 2] == 2'b11", 0, 0b0110, 2, Some(true)),
        ("count == 'b1010", 0, 10, 0, Some(true)),
        ("count == 4'd10", 0, 10, 0, Some(true)),
        ("count == 4'o12", 0, 10, 0, Some(true)),
        // Signed sized against a leaf: undecided.
        ("count == 4'sb1111", 0, 15, 0, None),
        // Guarded division inside a bitwise predicate.
        ("i != 0 && (count / i & 1) == 1", 0, 6, 2, Some(true)),
        ("a & b", 1, 0, 0, Some(false)),
        ("a | b", 1, 0, 0, Some(true)),
        // Concat/replication: static-width operands are
        // evaluator-exact (mask row is 0110).
        ("{count[3:2], mask[1:0]} == 4'b1010", 0, 0b1010, 0, Some(true)),
        ("{count[3:2], mask[1:0]} == 4'b1010", 0, 0b0110, 0, Some(false)),
        ("{2{count[1:0]}} == 4'b1010", 0, 0b10, 0, Some(true)),
        ("{2{count[1:0]}} == 4'b1010", 0, 0b01, 0, Some(false)),
        ("{count[1:0], 2'b01} == 4'b1001", 0, 2, 0, Some(true)),
        // Bare-leaf concat operand: evaluator-undecided.
        ("{a, b} == 2'b10", 1, 0, 0, None),
        // inside: values, ranges, patterns.
        ("count inside {1, [3:5], 9}", 0, 4, 0, Some(true)),
        ("count inside {1, [3:5], 9}", 0, 2, 0, Some(false)),
        ("count inside {1, [3:5], 9}", 0, 9, 0, Some(true)),
        ("count inside {4'b10xx}", 0, 0b1011, 0, Some(true)),
        ("count inside {4'b10xx}", 0, 0b0111, 0, Some(false)),
        // Known pattern MSB pins high bits to zero;
        // a mask-only mutation would pass 26.
        ("count inside {4'b10xx}", 0, 26, 0, Some(false)),
        // Wildcard MSB leaves high bits free.
        ("count inside {4'bx0xx}", 0, 26, 0, Some(true)),
        ("count inside {4'bx0xx}", 0, 14, 0, Some(false)),
        ("count ==? 4'b10??", 0, 11, 0, Some(true)),
        ("count ==? 4'b10??", 0, 7, 0, Some(false)),
        ("count !=? 4'b10??", 0, 7, 0, Some(true)),
        ("4'b10?? ==? count", 0, 9, 0, Some(true)),
        ("count === 4'd3", 0, 3, 0, Some(true)),
        ("count === 4'd3", 0, 4, 0, Some(false)),
        ("count !== 3", 0, 4, 0, Some(true)),
        ("count inside {[2:3]} && a", 1, 3, 0, Some(true)),
    ];
    for (text, a, count, i, want) in cases {
        let rows = vec![row(*a, 0, *count, *i)];
        assert_eq!(parse(text).eval(&rows, 0), *want, "{text}");
    }
    // Unguarded division refuses by name in the SV parser.
    let err = parse_prop_str("(count / i & 1) == 1", &SpecRegistry::default())
        .unwrap_err();
    assert!(err.contains("unguarded dynamic division"), "{err}");
    // Malformed forms refuse by name.
    for (text, needle) in [
        ("count[1:3] == 1", "hi < lo"),
        ("count[i +: 0] == 1", "indexed part select width"),
        ("(a ? count) == 1", "ternary ?: without ':'"),
        ("count == 4'bx101", "wildcard pattern literal outside"),
        ("count == 0'b1", "width 0"),
        ("{1, count} == 1", "unsized constant operand"),
        ("{} == 1", "empty concatenation"),
        ("{>>{count}} == 1", "streaming concatenation"),
        ("count inside {}", "empty set"),
        ("count inside {1,}", "trailing comma"),
        ("count ==? 1", "requires a pattern literal"),
        ("{65{a}} == 1", "replication count"),
        ("inside {1, 2}", "without a left operand"),
    ] {
        let err = parse_prop_str(text, &SpecRegistry::default()).unwrap_err();
        assert!(err.contains(needle), "{text}: {err}");
    }
    println!("expr evaluator directed exact, refusals named");
}

#[test]
fn expr_smt_bad_hit_differential() {
    let ts = TransitionSystem {
        name: "expr_diff".into(),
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
        "(count & mask) == 4'b0010",
        "(count | 4'h8) != 0",
        "(count ^ mask) == 0",
        "(~count & 4'hf) == 4'hf",
        "^count",
        "|count",
        "~^count",
        "(count << 1) == 8",
        "(count >> i) == 1",
        "(a ? count : mask) == 3",
        "count[3:2] == 2'b10",
        "count[i] == 1",
        "count[i +: 2] == 2'b11",
        "count[i -: 2] == 2'b11",
        "a & b",
        "a | b",
        "count & 2 == 2",
        "(4'sb1000 >>> 1) == 4'sb1100",
        "{count[3:2], mask[1:0]} == 4'b1010",
        "{2{count[1:0]}} == 4'b1010",
        "count inside {1, [3:5], 9}",
        "count inside {4'b10xx}",
        "count ==? 4'b10??",
        "count === 4'd3",
    ];
    for text in texts {
        let prop = parse(text);
        let bad = prop.compile_at(&ts, 0, 1).unwrap().not();
        let hit = prop.compile_hit_at(&ts, 0, 1).unwrap();
        for a in 0..2u128 {
            for b in 0..2u128 {
                for count in 0..16u128 {
                    for i in 0..4u128 {
                        let rows = vec![row(a, b, count, i)];
                        let env: BTreeMap<String, u128> = rows[0]
                            .iter()
                            .map(|(k, v)| (format!("{k}@0"), *v))
                            .collect();
                        let verdict = prop.eval(&rows, 0);
                        assert_eq!(
                            bad.eval(&env) != 0,
                            verdict == Some(false),
                            "{text} bad a={a} b={b} count={count} i={i} verdict={verdict:?}"
                        );
                        assert_eq!(
                            hit.eval(&env) != 0,
                            verdict == Some(true),
                            "{text} hit a={a} b={b} count={count} i={i} verdict={verdict:?}"
                        );
                    }
                }
            }
        }
    }
    // Width-boundary forms: evaluator undecided, SMT exact
    // at the bound width (count is 4 bits here).
    for (text, expect) in [
        ("~count == 4'hf", |count: u128| count == 0),
        ("&count", |count: u128| count == 15),
        ("~&count", |count: u128| count != 15),
        ("count == 4'sb1111", |count: u128| count == 15),
    ] as [(&str, fn(u128) -> bool); 4] {
        let prop = parse(text);
        let hit = prop.compile_hit_at(&ts, 0, 1).unwrap();
        for count in 0..16u128 {
            let rows = vec![row(0, 0, count, 0)];
            assert_eq!(prop.eval(&rows, 0), None, "{text} evaluator");
            let env: BTreeMap<String, u128> = rows[0]
                .iter()
                .map(|(k, v)| (format!("{k}@0"), *v))
                .collect();
            assert_eq!(
                hit.eval(&env) != 0,
                expect(count),
                "{text} SMT count={count}"
            );
        }
    }
    // ~a on a bool leaf: evaluator undecided, SMT exact.
    let prop = parse("~a");
    assert_eq!(prop.eval(&vec![row(0, 0, 0, 0)], 0), None);
    let hit = prop.compile_hit_at(&ts, 0, 1).unwrap();
    for a in 0..2u128 {
        let env = BTreeMap::from([("a@0".to_string(), a)]);
        assert_eq!(hit.eval(&env) != 0, a == 0, "~a SMT a={a}");
    }
    // Leaf concat: evaluator undecided (no leaf width
    // in trace rows), SMT exact at bound widths
    // (count 4 bits, mask 0110).
    let prop = parse("{count, mask} == 8'b10100110");
    for count in 0..16u128 {
        let rows = vec![row(0, 0, count, 0)];
        assert_eq!(prop.eval(&rows, 0), None, "leaf concat evaluator");
        let env: BTreeMap<String, u128> = rows[0]
            .iter()
            .map(|(k, v)| (format!("{k}@0"), *v))
            .collect();
        let hit = prop.compile_hit_at(&ts, 0, 1).unwrap();
        assert_eq!(
            hit.eval(&env) != 0,
            count == 0b1010,
            "leaf concat SMT count={count}"
        );
    }
    println!("expr SMT bad/hit differential exact");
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
fn expr_monitor_native_verilator_differential() {
    let props = ratchet::sva! {
        census(a, b, count, i, mask);
        e_bitwise: assert property (@(posedge clk) (count & 4'b0110) == 4'b0010);
        e_ternary: cover property (@(posedge clk) (a ? count[3:2] : count[i +: 2]) == 2'b10);
        e_shift: assert property (@(posedge clk) ((count << 1) & 8'h10) != 0 |-> ^count);
        e_bitnot: cover property (@(posedge clk) (~count & 4'hf) == 4'hf);
        e_reduce: assert property (@(posedge clk) &count |-> count == 4'hf);
        e_sized: assert property (@(posedge clk) count == (a ? 4'sd3 : 4'sd5));
        e_concat: cover property (@(posedge clk) {count[3:2], mask[1:0]} == 4'b1010);
        e_inside: cover property (@(posedge clk) count inside {0, [3:5], 8, 10, 15});
        e_wild: cover property (@(posedge clk) count ==? 4'b10??);
        e_repl: assert property (@(posedge clk) {2{a}} == {a, a});
    };
    // Rows of (a, b, count, i); mask is tied to 0110.
    let rows: Vec<[u128; 4]> = vec![
        [0, 0, 0b1010, 0],
        [1, 0, 0b0110, 1],
        [0, 0, 0b1000, 2],
        [1, 0, 3, 3],
        [0, 0, 5, 0],
        [0, 0, 0, 1],
        [1, 0, 15, 2],
        [0, 0, 2, 3],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
    ];
    let binds = vec![
        binding("a", 1, Sort::Bool),
        binding("b", 1, Sort::Bool),
        binding("count", 4, Sort::Bv(4)),
        binding("i", 2, Sort::Bv(2)),
        binding("mask", 4, Sort::Bv(4)),
    ];
    let cycles = rows.len() + 4;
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
        let row = rows.get(cyc).copied().unwrap_or([0, 0, 0, 0]);
        for idx in 0..props.len() {
            tb.push_str(&format!(
                "        a{idx} = {}; b{idx} = {}; count{idx} = {}; i{idx} = {};\n",
                row[0], row[1], row[2], row[3]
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
    let dir: PathBuf = std::env::temp_dir()
        .join(format!("ratchet-sva-expr-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("design.sv"), &design).unwrap();
    std::fs::write(dir.join("tb.sv"), &tb).unwrap();
    let Some(verilator) = tool_gate(
        "sva_expr_differential",
        "RATCHET_FORMAL_VERILATOR",
        "verilator",
    ) else {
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
            mon_rows.insert(
                (idx, cyc),
                (get("bad="), get("hit="), get("valid=")),
            );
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
        }
        // Cover hits report on the native route; assert
        // pass actions do not.
        if named.kind == ratchet_formal::prop::PropKind::Cover {
            assert_eq!(
                mon_hit, sva_hit[idx],
                "{} monitor hit vs native HIT",
                named.name.as_deref().unwrap()
            );
        }
    }
    println!("expr monitor/native Verilator differential exact");
}
