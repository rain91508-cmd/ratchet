//! Streaming concatenation `{>>[slice]{..}}` /
//! `{<<[slice]{..}}` (IEEE 1800 11.4.14): pack operand
//! bits MSB-first, `<<` reverses slice-block order
//! (blocks sliced from the right, leftmost may be
//! short, no padding; default slice 1 bit; `>>` ignores
//! the slice). Slice size is a constant expression or a
//! simple type name. Differential gates: sva! surface
//! AST exact, evaluator directed + mutation controls,
//! SMT bad/hit vs bound evaluator over every leaf
//! value, monitor RTL vs native SVA under Verilator at
//! exact cycles.

use ratchet_formal::prop::{parse_prop_str, LeafWidths, Prop, PropExpr};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::spec::SpecRegistry;
use ratchet_formal::sv::{
    emit_monitor, emit_native_sva, run_tool, sanitize, tool_gate,
    BoundClass, BoundLeaf, Timing,
};
use ratchet_formal::ts::TransitionSystem;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::time::Duration;

fn leaf(name: &str) -> PropExpr {
    PropExpr::Leaf(name.into())
}

fn row(count: u128, mask: u128) -> BTreeMap<String, u128> {
    BTreeMap::from([
        ("count".to_string(), count),
        ("mask".to_string(), mask),
    ])
}

fn widths() -> LeafWidths {
    BTreeMap::from([
        ("count".to_string(), (false, 4)),
        ("mask".to_string(), (false, 4)),
    ])
}

fn parse(text: &str) -> Prop {
    parse_prop_str(text, &SpecRegistry::default())
        .unwrap_or_else(|e| panic!("{text}: {e}"))
}

#[test]
fn streaming_surface_ast() {
    let props = ratchet::sva! {
        census(count, mask);
        parameter W = 2;
        p_fwd: assert property (@(posedge clk) {>>{count, mask}} == {count, mask});
        p_rev: assert property (@(posedge clk) {<<{count}} == 4'b0101);
        p_slice: cover property (@(posedge clk) {<<4{count, mask}} == 8'hab);
        p_byte: cover property (@(posedge clk) {<<byte{count, mask}} == 8'hab);
        p_param: cover property (@(posedge clk) {<<W{count, mask}} == 8'hab);
        p_const: cover property (@(posedge clk) {<<(1+1){count, mask}} == 8'hab);
    };
    let got: Vec<Prop> = props.into_iter().map(|p| p.prop).collect();
    let cmp = |lhs: PropExpr, rhs: PropExpr| Prop::ArithCmp {
        lhs,
        op: "==",
        rhs,
    };
    let stream = |reverse: bool, slice: u32, ops: Vec<PropExpr>| {
        PropExpr::StreamConcat(reverse, slice, ops)
    };
    let want = vec![
        cmp(
            stream(false, 1, vec![leaf("count"), leaf("mask")]),
            PropExpr::Concat(vec![leaf("count"), leaf("mask")]),
        ),
        cmp(
            stream(true, 1, vec![leaf("count")]),
            PropExpr::SizedConst(0b0101, 4, false),
        ),
        cmp(
            stream(true, 4, vec![leaf("count"), leaf("mask")]),
            PropExpr::SizedConst(0xab, 8, false),
        ),
        cmp(
            stream(true, 8, vec![leaf("count"), leaf("mask")]),
            PropExpr::SizedConst(0xab, 8, false),
        ),
        cmp(
            stream(true, 2, vec![leaf("count"), leaf("mask")]),
            PropExpr::SizedConst(0xab, 8, false),
        ),
        cmp(
            stream(true, 2, vec![leaf("count"), leaf("mask")]),
            PropExpr::SizedConst(0xab, 8, false),
        ),
    ];
    assert_eq!(got, want);
    println!("streaming surface AST exact (slice/type/param/const-expr)");
}

#[test]
fn streaming_evaluator_directed_and_mutations() {
    // Static-width operands: evaluator exact unbound.
    // IEEE 1800 examples pinned: {<<4{6'b110101}} is
    // 6'b010111 (short leftmost block, no padding),
    // {>>4{..}} is identity, nested
    // {<<2{{<<{4'b1101}}}} is 4'b1110.
    let cases: &[(&str, Option<bool>)] = &[
        ("{<<4{8'hab}} == 8'hba", Some(true)),
        ("{<<4{8'hab}} == 8'hab", Some(false)),
        ("{>>4{8'hab}} == 8'hab", Some(true)),
        ("{>>byte{8'hab}} == 8'hab", Some(true)),
        ("{<<{4'b1101}} == 4'b1011", Some(true)),
        ("{<<{4'b1101}} == 4'b1101", Some(false)),
        ("{<<4{6'b110101}} == 6'b010111", Some(true)),
        ("{>>4{6'b110101}} == 6'b110101", Some(true)),
        ("{<<byte{16'h1234}} == 16'h3412", Some(true)),
        ("{<<16{32'h12345678}} == 32'h56781234", Some(true)),
        ("{<<2{{<<{4'b1101}}}} == 4'b1110", Some(true)),
        ("{<<(2+2){8'hab}} == 8'hba", Some(true)),
        ("{<<8{8'hab}} == 8'hab", Some(true)),
        ("{<<{8'h80}} == 8'h01", Some(true)),
        // Slice larger than the stream: one block.
        ("{<<16{8'hab}} == 8'hab", Some(true)),
        // Replication operand inside the stream.
        ("{<<4{{2{4'ha}}}} == 8'haa", Some(true)),
        ("{<<4{4'ha, 4'hb}} == 8'hba", Some(true)),
        // Bare-leaf operand: evaluator undecided unbound
        // (no leaf width in trace rows), exact bound.
        ("{<<{count}} == 4'b0101", None),
    ];
    for (text, want) in cases {
        let rows = vec![row(0b1010, 0b0110)];
        assert_eq!(parse(text).eval(&rows, 0), *want, "{text}");
    }
    // Bound evaluator: bit-reverse of count=1010 is 0101;
    // the identity mutation (>> reading) differs.
    let rows = vec![row(0b1010, 0b0110)];
    assert_eq!(
        parse("{<<{count}} == 4'b0101")
            .eval_with_widths(&rows, 0, &widths()),
        Some(true)
    );
    assert_eq!(
        parse("{>>{count}} == 4'b0101")
            .eval_with_widths(&rows, 0, &widths()),
        Some(false)
    );
    // {count,mask}=1010_0110, slice 2 from the right:
    // blocks 10 10 01 10 reversed -> 10 01 10 10.
    assert_eq!(
        parse("{<<2{count, mask}} == 8'b10011010")
            .eval_with_widths(&rows, 0, &widths()),
        Some(true)
    );
    // Malformed forms refuse by name.
    for (text, needle) in [
        ("{<<0{count}} == 1", "slice size 0"),
        ("{<<-1{count}} == 1", "slice size -1"),
        ("{<<129{count}} == 1", "slice size 129"),
        ("{<<count{count}} == 1", "not a constant expression"),
        ("{<<real{count}} == 1", "non-integer type"),
        ("{<<{}} == 1", "empty operand list"),
        ("{<<{1}} == 1", "unsized constant operand"),
        ("{<<8 count} == 1", "operand list"),
        (
            "{<<{count with [0:1]}} == 1",
            "with [..]` array-range",
        ),
        ("{<<byte} == 1", "operand list"),
    ] {
        let err =
            parse_prop_str(text, &SpecRegistry::default()).unwrap_err();
        assert!(err.contains(needle), "{text}: {err}");
    }
    println!("streaming evaluator directed exact, refusals named");
}

#[test]
fn streaming_smt_bad_hit_differential() {
    let ts = TransitionSystem {
        name: "stream_diff".into(),
        leaves: BTreeMap::from([
            ("count".to_string(), Expr::bv_var("count", 4)),
            ("mask".to_string(), Expr::bv_var("mask", 4)),
        ]),
        ..Default::default()
    };
    let texts = [
        "{>>{count, mask}} == 8'b10100110",
        "{<<{count}} == 4'b0101",
        "{<<2{count, mask}} == 8'b10011010",
        "{<<4{count, mask}} == 8'b01101010",
        "{<<byte{count, mask}} == 8'b10100110",
        "{<<3{count, mask}} == 8'b10011010",
        "{<<{count, mask}} == 8'b01100101",
        "{>>byte{count}} == 4'b1010",
    ];
    for text in texts {
        let prop = parse(text);
        let bad = prop.compile_at(&ts, 0, 1).unwrap().not();
        let hit = prop.compile_hit_at(&ts, 0, 1).unwrap();
        for count in 0..16u128 {
            for mask in 0..16u128 {
                let rows = vec![row(count, mask)];
                let env: BTreeMap<String, u128> = rows[0]
                    .iter()
                    .map(|(k, v)| (format!("{k}@0"), *v))
                    .collect();
                let verdict =
                    prop.eval_with_widths(&rows, 0, &widths());
                assert_eq!(
                    bad.eval(&env) != 0,
                    verdict == Some(false),
                    "{text} bad count={count} mask={mask}"
                );
                assert_eq!(
                    hit.eval(&env) != 0,
                    verdict == Some(true),
                    "{text} hit count={count} mask={mask}"
                );
            }
        }
    }
    println!("streaming SMT bad/hit differential exact");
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
fn streaming_monitor_native_verilator_differential() {
    let props = ratchet::sva! {
        census(count, mask);
        s_fwd: assert property (@(posedge clk) {>>{count, mask}} == {count, mask});
        s_bitrev: cover property (@(posedge clk) {<<{count}} == 4'b0101);
        s_nibble: cover property (@(posedge clk) {<<4{count, mask}} == {mask, count});
        s_slice2: assert property (@(posedge clk) {<<2{count, mask}} == {<<2{mask, count}} || count != mask);
        s_byte: assert property (@(posedge clk) {<<byte{count, mask}} == {count, mask});
        s_slice3: cover property (@(posedge clk) {<<3{count, mask}} == 8'b10011010);
    };
    // Rows of (count, mask).
    let rows: Vec<[u128; 2]> = vec![
        [0b1010, 0b0110],
        [0b0001, 0b1000],
        [0b1111, 0b0000],
        [0b0110, 0b1010],
        [0, 0],
        [0b1010, 0b0110],
        [0, 0],
        [0, 0],
    ];
    let binds = vec![
        binding("count", 4, Sort::Bv(4)),
        binding("mask", 4, Sort::Bv(4)),
    ];
    let cycles = rows.len() + 4;
    let mut design = String::new();
    let mut tb = String::new();
    tb.push_str(
        "`timescale 1ns/1ps\nmodule tb;\n    logic clk = 0;\n    logic rst = 1;\n",
    );
    for (idx, named) in props.iter().enumerate() {
        let mon =
            emit_monitor(&format!("mon{idx}"), named, &binds).unwrap();
        let chk =
            emit_native_sva(&format!("chk{idx}"), named, &binds)
                .unwrap();
        // Native emission spells the streaming form.
        assert!(
            chk.sv.contains("<<") || chk.sv.contains(">>"),
            "native streaming spelling missing:\n{}",
            chk.sv
        );
        design.push_str(&mon.sv);
        design.push_str(&chk.sv);
        tb.push_str(&format!(
            "    logic [3:0] count{idx} = 0; logic [3:0] mask{idx} = 0;\n    logic bad{idx}, hit{idx}, valid{idx};\n"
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
        let row = rows.get(cyc).copied().unwrap_or([0, 0]);
        for idx in 0..props.len() {
            tb.push_str(&format!(
                "        count{idx} = {}; mask{idx} = {};\n",
                row[0], row[1]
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
        .join(format!("ratchet-sva-streaming-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("design.sv"), &design).unwrap();
    std::fs::write(dir.join("tb.sv"), &tb).unwrap();
    let Some(verilator) = tool_gate(
        "sva_streaming_differential",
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
    let run =
        run_tool(&dir.join("obj/Vtb"), &[], &dir, Duration::from_secs(60));
    assert!(
        run.success,
        "verilator run failed:\n{}\n{}",
        run.stdout, run.stderr
    );
    let mut mon_rows: BTreeMap<(usize, usize), (bool, bool, bool)> =
        Default::default();
    let mut sva_fail: Vec<BTreeSet<usize>> =
        vec![BTreeSet::new(); props.len()];
    let mut sva_hit: Vec<BTreeSet<usize>> =
        vec![BTreeSet::new(); props.len()];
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
        if named.kind == ratchet_formal::prop::PropKind::Cover {
            assert_eq!(
                mon_hit, sva_hit[idx],
                "{} monitor hit vs native HIT",
                named.name.as_deref().unwrap()
            );
        }
        // Bound evaluator agrees at every sampled cycle.
        for cyc in 0..rows.len() {
            let verdict = named.prop.eval_with_widths(
                &[row(rows[cyc][0], rows[cyc][1])],
                0,
                &widths(),
            );
            if named.kind == ratchet_formal::prop::PropKind::Cover {
                assert_eq!(
                    mon_hit.contains(&cyc),
                    verdict == Some(true),
                    "case {idx} cycle {cyc} cover hit vs evaluator"
                );
            } else {
                assert_eq!(
                    mon_bad.contains(&cyc),
                    verdict == Some(false),
                    "case {idx} cycle {cyc} assert bad vs evaluator"
                );
            }
        }
    }
    println!("streaming monitor/native/evaluator differential exact");
}
