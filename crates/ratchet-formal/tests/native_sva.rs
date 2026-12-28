//! Native SVA emission (C3 addendum 2026-12-24):
//! concurrent assert/assume/cover property checkers
//! appended to generated SV via `bind`, opt-in.
//! Differential gate: monitor RTL vs native SVA under
//! Verilator (Icarus/Yosys do not parse concurrent SVA;
//! checked) on directed traces, planted violations at
//! the exact deciding cycle. Tool absence is
//! skip-with-lines (failure under
//! RATCHET_FORMAL_REQUIRE_TOOLS=1).

use ratchet_formal::corpus::*;
use ratchet_formal::prop::{NamedProp, Prop, PropExpr, PropKind, SysFn};
use ratchet_formal::smt::Sort;
use ratchet_formal::sv::{
    append_native_sva, bind_prop, emit_config_for, emit_monitor, emit_native_sva,
    parse_verilator_version, run_tool, sanitize, tool_gate, BoundClass, BoundLeaf,
    NativeSvaConfig, Timing, MIN_VERILATOR_VERSION,
};
use ratchet_sv::{emit, PortKind, SourceFile};
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::time::Duration;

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

fn bindings() -> Vec<BoundLeaf> {
    vec![
        binding("a", 1),
        binding("b", 1),
        binding("c", 1),
        binding("count", 4),
    ]
}

fn named(kind: PropKind, name: &str, prop: Prop) -> NamedProp {
    NamedProp {
        kind,
        name: Some(name.to_string()),
        prop,
        form: ratchet_formal::prop::StmtForm::Property,
        action: None,
    }
}

fn leaf(name: &str) -> Prop {
    Prop::leaf(name)
}

#[test]
fn verilator_version_gate_parsing() {
    assert_eq!(
        parse_verilator_version("Verilator 5.020 2024-01-01 rev (Debian 5.020-1)"),
        Some((5, 20))
    );
    assert_eq!(
        parse_verilator_version("Verilator 5.055 2025-11-02 rev v5.055"),
        Some((5, 55))
    );
    assert_eq!(parse_verilator_version("Verilator 6.0"), Some((6, 0)));
    assert_eq!(parse_verilator_version("not verilator"), None);
    assert!((5, 20) < MIN_VERILATOR_VERSION);
    assert!((5, 55) >= MIN_VERILATOR_VERSION);
}

#[test]
fn native_sva_emission_text_and_refusals() {
    let binds = bindings();
    // Overlap / delay-range / $past spellings.
    let p = named(
        PropKind::Assert,
        "p_overlap",
        Prop::Overlap(
            Box::new(leaf("a")),
            Box::new(Prop::DelayRange(1, 3, Box::new(leaf("b")))),
        ),
    );
    let out = emit_native_sva("chk", &p, &binds).unwrap();
    assert!(out.sv.contains("assert property (@(posedge clk)"), "{}", out.sv);
    assert!(out.property.contains("|->"), "{}", out.property);
    assert!(out.property.contains("##[1:3]"), "{}", out.property);
    assert_eq!(out.window, 3);

    let p = named(
        PropKind::Cover,
        "p_cover",
        Prop::And(vec![leaf("a"), Prop::Next(Box::new(leaf("b")))]),
    );
    let out = emit_native_sva("chk", &p, &binds).unwrap();
    assert!(out.sv.contains("cover property"), "{}", out.sv);

    let p = named(
        PropKind::Assume,
        "p_assume",
        Prop::Not(Box::new(Prop::And(vec![leaf("a"), leaf("b")]))),
    );
    let out = emit_native_sva("chk", &p, &binds).unwrap();
    assert!(out.sv.contains("assume property"), "{}", out.sv);

    // $past boolean + history guard in disable iff.
    let p = named(
        PropKind::Assert,
        "p_past",
        Prop::Overlap(
            Box::new(leaf("b")),
            Box::new(Prop::Past(Box::new(leaf("a")))),
        ),
    );
    let out = emit_native_sva("chk", &p, &binds).unwrap();
    assert!(out.property.contains("$past("), "{}", out.property);
    assert!(out.sv.contains("cycle_count < 32'd1"), "{}", out.sv);
    assert_eq!(out.past, 1);

    // DisableIf spells the actual SVA disable iff,
    // merged with the rst guard: async abort at any
    // attempt cycle through the deciding cycle.
    let p = named(
        PropKind::Assert,
        "p_disable",
        Prop::DisableIf(
            Box::new(leaf("c")),
            Box::new(Prop::Delay(2, Box::new(leaf("b")))),
        ),
    );
    let out = emit_native_sva("chk", &p, &binds).unwrap();
    assert!(out.property.contains("##2"), "{}", out.property);
    assert!(
        out.sv.contains("disable iff (rst || (") && out.sv.contains("leaf_c"),
        "{}",
        out.sv
    );

    // Refusals by name.
    let nested = named(
        PropKind::Assert,
        "p_nested",
        Prop::Next(Box::new(Prop::Always(Box::new(leaf("a"))))),
    );
    let e = emit_native_sva("chk", &nested, &binds).err().unwrap();
    assert!(e.contains("nested always"), "{e}");

    let temporal_past = named(
        PropKind::Assert,
        "p_temporal_past",
        Prop::Past(Box::new(Prop::Next(Box::new(leaf("a"))))),
    );
    let e = emit_native_sva("chk", &temporal_past, &binds).err().unwrap();
    assert!(e.contains("temporal $past"), "{e}");

    let division = named(
        PropKind::Assert,
        "p_div",
        Prop::ArithCmp {
            lhs: PropExpr::Bin(
                "/",
                Box::new(PropExpr::Leaf("count".into())),
                Box::new(PropExpr::Leaf("count".into())),
            ),
            op: "<=",
            rhs: PropExpr::Const(1),
        },
    );
    let e = emit_native_sva("chk", &division, &binds).err().unwrap();
    assert!(e.contains("arithmetic `/`"), "{e}");

    let unbound = named(PropKind::Assert, "p_unbound", leaf("a"));
    let e = emit_native_sva("chk", &unbound, &[]).err().unwrap();
    assert!(e.contains("no binding"), "{e}");

    // Opt-in: disabled append is byte-identical; enabled
    // append keeps the DUT text as a byte-identical prefix.
    let dut = "module dut (input logic clk, input logic rst, input logic a, input logic b);\nendmodule\n";
    let props = vec![(
        named(
            PropKind::Assert,
            "p_overlap",
            Prop::Overlap(
                Box::new(leaf("a")),
                Box::new(Prop::Next(Box::new(leaf("b")))),
            ),
        ),
        binds.clone(),
    )];
    let off = append_native_sva(dut, "dut", &props, &NativeSvaConfig::default()).unwrap();
    assert_eq!(off, dut, "disabled native SVA must not change SV text");
    let on = append_native_sva(dut, "dut", &props, &NativeSvaConfig::enabled()).unwrap();
    assert!(on.starts_with(dut), "DUT text must be a byte-identical prefix");
    assert!(on.contains("bind dut dut_sva_p_overlap"), "{on}");
    assert!(on.contains("assert property"), "{on}");

    // Duplicate checker names refuse by name.
    let dup = vec![props[0].clone(), props[0].clone()];
    let e = append_native_sva(dut, "dut", &dup, &NativeSvaConfig::enabled()).unwrap_err();
    assert!(e.contains("duplicate checker"), "{e}");
    println!("native SVA text, opt-in prefix, and refusals as expected");
}

struct Case {
    named: NamedProp,
    /// Rows of (a, b, c, count) per cycle.
    rows: Vec<[u128; 4]>,
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("ratchet-native-sva-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn verilator_run(dir: &PathBuf, files: &[&str]) -> Option<String> {
    let verilator = tool_gate(
        "native_sva_differential",
        "RATCHET_FORMAL_VERILATOR",
        "verilator",
    )?;
    let mut args: Vec<&str> = vec![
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
    ];
    args.extend(files.iter().copied());
    let build = run_tool(&verilator, &args, dir, Duration::from_secs(300));
    assert!(
        build.success,
        "verilator build failed:\n{}\n{}",
        build.stdout, build.stderr
    );
    let exe = dir.join("obj/Vtb");
    let run = run_tool(&exe, &[], dir, Duration::from_secs(60));
    assert!(run.success, "verilator run failed:\n{}\n{}", run.stdout, run.stderr);
    Some(run.stdout)
}

/// Monitor RTL vs native SVA on directed traces: monitor
/// bad/hit at deciding cycle c must equal the SVA
/// FAIL/HIT action lines at cyc=c, per case.
#[test]
fn native_sva_monitor_differential() {
    let cases: Vec<Case> = vec![
        Case {
            // Planted overlap violation at attempt 0
            // (deciding cycle 1), then a passing attempt.
            named: named(
                PropKind::Assert,
                "overlap_fail",
                Prop::Overlap(
                    Box::new(leaf("a")),
                    Box::new(Prop::Next(Box::new(leaf("b")))),
                ),
            ),
            rows: vec![
                [1, 0, 0, 0],
                [0, 0, 0, 0],
                [1, 0, 0, 0],
                [0, 1, 0, 0],
                [0, 1, 0, 0],
                [0, 0, 0, 0],
            ],
        },
        Case {
            named: named(
                PropKind::Assert,
                "delay_range",
                Prop::Overlap(
                    Box::new(leaf("a")),
                    Box::new(Prop::DelayRange(1, 3, Box::new(leaf("b")))),
                ),
            ),
            rows: vec![
                [1, 0, 0, 0],
                [0, 0, 0, 0],
                [0, 0, 0, 0],
                [0, 1, 0, 0],
                [1, 0, 0, 0],
                [0, 0, 0, 0],
                [0, 0, 0, 0],
                [0, 0, 0, 0],
                [0, 0, 0, 0],
                [0, 0, 0, 0],
            ],
        },
        Case {
            named: named(
                PropKind::Cover,
                "cover_hit",
                Prop::And(vec![leaf("a"), Prop::Next(Box::new(leaf("b")))]),
            ),
            rows: vec![
                [1, 0, 0, 0],
                [0, 1, 0, 0],
                [1, 0, 0, 0],
                [0, 0, 0, 0],
                [0, 0, 0, 0],
            ],
        },
        Case {
            named: named(
                PropKind::Assume,
                "assume_violation",
                Prop::Not(Box::new(Prop::And(vec![leaf("a"), leaf("b")]))),
            ),
            rows: vec![
                [1, 0, 0, 0],
                [0, 1, 0, 0],
                [1, 1, 0, 0],
                [0, 0, 0, 0],
            ],
        },
        Case {
            // $past: b needs a in the previous cycle.
            named: named(
                PropKind::Assert,
                "past_check",
                Prop::Overlap(
                    Box::new(leaf("b")),
                    Box::new(Prop::Or(vec![
                        Prop::Past(Box::new(leaf("a"))),
                        Prop::cmp("count", ">", 0),
                    ])),
                ),
            ),
            rows: vec![
                [1, 0, 0, 0],
                [0, 1, 0, 0],
                [0, 0, 0, 0],
                [0, 1, 0, 0],
                [0, 0, 0, 0],
            ],
        },
        Case {
            // DisableIf async abort: c rising mid-attempt
            // (cycle 1) aborts attempt 0, whose b at
            // cycle 2 is low -- no failure there (old
            // attempt-cycle implication failed at 2).
            named: named(
                PropKind::Assert,
                "disable_mid_attempt",
                Prop::DisableIf(
                    Box::new(leaf("c")),
                    Box::new(Prop::Delay(2, Box::new(leaf("b")))),
                ),
            ),
            rows: vec![
                [0, 0, 0, 0],
                [0, 0, 1, 0],
                [0, 0, 0, 0],
                [0, 1, 0, 0],
                [0, 1, 0, 0],
                [0, 0, 0, 0],
            ],
        },
        Case {
            // Cover disable: attempt 0 would hit at
            // cycle 2 but c at cycle 1 aborts it (no
            // hit; old cover `(c or p)` hit on c).
            // Attempts 2 and 3 hit at cycles 4 and 5.
            named: named(
                PropKind::Cover,
                "cover_disable",
                Prop::DisableIf(
                    Box::new(leaf("c")),
                    Box::new(Prop::Delay(2, Box::new(leaf("b")))),
                ),
            ),
            rows: vec![
                [0, 0, 0, 0],
                [0, 0, 1, 0],
                [0, 1, 0, 0],
                [0, 0, 0, 0],
                [0, 1, 0, 0],
                [0, 1, 0, 0],
            ],
        },
        Case {
            // Property implies: a=1,b=0 at attempt 0
            // fails same cycle; a=0 passes vacuously.
            named: named(
                PropKind::Assert,
                "implies_check",
                Prop::implies(leaf("a"), leaf("b")),
            ),
            rows: vec![
                [1, 0, 0, 0],
                [0, 0, 0, 0],
                [1, 1, 0, 0],
                [0, 1, 0, 0],
            ],
        },
        Case {
            // Property iff (boolean sides; Verilator
            // rejects ## delays inside iff operands,
            // checked 2026-12-27 -- temporal iff native
            // text is for external formal tools).
            named: named(
                PropKind::Assert,
                "iff_check",
                Prop::iff(leaf("a"), leaf("b")),
            ),
            rows: vec![
                [1, 0, 0, 0],
                [0, 1, 0, 0],
                [1, 1, 0, 0],
                [0, 0, 0, 0],
            ],
        },
        Case {
            named: named(
                PropKind::Assert,
                "until_check",
                Prop::Until(Box::new(leaf("a")), Box::new(leaf("b")), 2),
            ),
            rows: vec![
                [1, 0, 0, 0],
                [1, 0, 0, 0],
                [0, 1, 0, 0],
                [0, 0, 0, 0],
                [0, 0, 0, 0],
                [0, 0, 0, 0],
                [0, 0, 0, 0],
            ],
        },
        Case {
            // Planted arithmetic invariant: count+1 <= 4
            // first violates at attempt 1 (count=4).
            named: named(
                PropKind::Assert,
                "arith_planted",
                Prop::Always(Box::new(Prop::ArithCmp {
                    lhs: PropExpr::Bin(
                        "+",
                        Box::new(PropExpr::Leaf("count".into())),
                        Box::new(PropExpr::Const(1)),
                    ),
                    op: "<=",
                    rhs: PropExpr::Const(4),
                })),
            ),
            rows: vec![
                [0, 0, 0, 2],
                [0, 0, 0, 4],
                [0, 0, 0, 1],
                [0, 0, 0, 0],
            ],
        },
        Case {
            named: named(
                PropKind::Assert,
                "eventually_check",
                Prop::Overlap(
                    Box::new(leaf("a")),
                    Box::new(Prop::Eventually(2, Box::new(leaf("b")))),
                ),
            ),
            rows: vec![
                [1, 0, 0, 0],
                [0, 0, 0, 0],
                [0, 1, 0, 0],
                [1, 0, 0, 0],
                [0, 0, 0, 0],
                [0, 0, 0, 0],
                [0, 0, 0, 0],
            ],
        },
        Case {
            named: named(
                PropKind::Assert,
                "nonoverlap_check",
                Prop::NonOverlap(Box::new(leaf("a")), Box::new(leaf("b"))),
            ),
            rows: vec![
                [1, 0, 0, 0],
                [0, 0, 0, 0],
                [1, 0, 0, 0],
                [0, 1, 0, 0],
                [0, 0, 0, 0],
            ],
        },
        Case {
            // $stable(count) full value: 2->3 fails at
            // attempt 1 (nonzero-ness stable is not enough).
            named: named(
                PropKind::Assert,
                "stable_count",
                Prop::SysFn(SysFn::Stable, Box::new(PropExpr::Leaf("count".into()))),
            ),
            rows: vec![
                [0, 0, 0, 2],
                [0, 0, 0, 3],
                [0, 0, 0, 3],
                [0, 0, 0, 3],
                [0, 0, 0, 3],
            ],
        },
        Case {
            // $rose(a) gated by b: b at cycle 2 without
            // a rising fails; b at cycle 4 with rise passes.
            named: named(
                PropKind::Assert,
                "rose_gated",
                Prop::Overlap(
                    Box::new(leaf("b")),
                    Box::new(Prop::SysFn(SysFn::Rose, Box::new(PropExpr::Leaf("a".into())))),
                ),
            ),
            rows: vec![
                [0, 0, 0, 0],
                [1, 0, 0, 0],
                [1, 1, 0, 0],
                [0, 0, 0, 0],
                [1, 1, 0, 0],
                [1, 0, 0, 0],
            ],
        },
        Case {
            // $onehot(count) + $countones(count) <= 1:
            // count=3 and count=0 fail onehot, count=3
            // also fails countones.
            named: named(
                PropKind::Assert,
                "onehot_count",
                Prop::And(vec![
                    Prop::SysFn(SysFn::OneHot, Box::new(PropExpr::Leaf("count".into()))),
                    Prop::ArithCmp {
                        lhs: PropExpr::CountOnes(Box::new(PropExpr::Leaf("count".into()))),
                        op: "<=",
                        rhs: PropExpr::Const(1),
                    },
                ]),
            ),
            rows: vec![
                [0, 0, 0, 1],
                [0, 0, 0, 2],
                [0, 0, 0, 3],
                [0, 0, 0, 0],
                [0, 0, 0, 4],
                [0, 0, 0, 4],
            ],
        },
        Case {
            // $changed(count) cover: hits when count moves.
            named: named(
                PropKind::Cover,
                "changed_count",
                Prop::SysFn(SysFn::Changed, Box::new(PropExpr::Leaf("count".into()))),
            ),
            rows: vec![
                [0, 0, 0, 1],
                [0, 0, 0, 1],
                [0, 0, 0, 2],
                [0, 0, 0, 2],
                [0, 0, 0, 5],
            ],
        },
        Case {
            // Followed-by over a multi-end sequence:
            // (a ##[1:2] b) #-# c, existential match end
            // (c at the first end only passes attempt 0;
            // no-match attempts fail, never vacuous).
            named: named(
                PropKind::Assert,
                "followed_by_seq",
                Prop::followed_by(
                    Prop::Concat(Box::new(leaf("a")), 1, Some(2), Box::new(leaf("b"))),
                    leaf("c"),
                ),
            ),
            rows: vec![
                [1, 0, 0, 0],
                [0, 1, 1, 0],
                [0, 1, 0, 0],
                [0, 0, 0, 0],
                [1, 0, 0, 0],
                [0, 0, 1, 0],
                [0, 0, 0, 0],
            ],
        },
        Case {
            // Non-overlapping followed-by, boolean
            // sequence: a #=# b.
            named: named(
                PropKind::Assert,
                "followed_by_next_bool",
                Prop::followed_by_next(leaf("a"), leaf("b")),
            ),
            rows: vec![
                [1, 0, 0, 0],
                [0, 1, 0, 0],
                [1, 1, 0, 0],
                [0, 0, 0, 0],
                [0, 0, 0, 0],
            ],
        },
        Case {
            // Followed-by cover: a #-# b hits only on a
            // match with b at the match end.
            named: named(
                PropKind::Cover,
                "followed_by_cover",
                Prop::followed_by(leaf("a"), leaf("b")),
            ),
            rows: vec![
                [1, 1, 0, 0],
                [1, 0, 0, 0],
                [0, 1, 0, 0],
                [1, 1, 0, 0],
                [0, 0, 0, 0],
            ],
        },
    ];
    let binds = bindings();
    let cycles = cases.iter().map(|c| c.rows.len()).max().unwrap() + 4;
    let mut design = String::new();
    let mut tb = String::new();
    tb.push_str("`timescale 1ns/1ps\nmodule tb;\n    logic clk = 0;\n    logic rst = 1;\n");
    for (i, case) in cases.iter().enumerate() {
        let mon = emit_monitor(&format!("mon{i}"), &case.named, &binds).unwrap();
        let chk = emit_native_sva(&format!("chk{i}"), &case.named, &binds).unwrap();
        design.push_str(&mon.sv);
        design.push_str(&chk.sv);
        tb.push_str(&format!(
            "    logic a{i} = 0, b{i} = 0, c{i} = 0;\n    logic [3:0] count{i} = 0;\n    logic bad{i}, hit{i}, valid{i};\n"
        ));
        let mut leaves = std::collections::BTreeSet::new();
        case.named.prop.leaves(&mut leaves);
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
        for (i, case) in cases.iter().enumerate() {
            let row = case.rows.get(cyc).copied().unwrap_or([0, 0, 0, 0]);
            tb.push_str(&format!(
                "        a{i} = {}; b{i} = {}; c{i} = {}; count{i} = {};\n",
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
    let dir = temp_dir("diff");
    std::fs::write(dir.join("design.sv"), &design).unwrap();
    std::fs::write(dir.join("tb.sv"), &tb).unwrap();
    let Some(stdout) = verilator_run(&dir, &["design.sv", "tb.sv"]) else {
        return;
    };
    // Monitor rows: (case, cycle) -> (bad, hit, valid).
    let mut mon_rows: std::collections::BTreeMap<(usize, usize), (bool, bool, bool)> =
        Default::default();
    let mut sva_fail: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); cases.len()];
    let mut sva_hit: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); cases.len()];
    let label_to_case: std::collections::BTreeMap<String, usize> = cases
        .iter()
        .enumerate()
        .map(|(i, c)| (sanitize(c.named.name.as_deref().unwrap()), i))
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
            mon_rows.insert((i, cyc), (get("bad="), get("hit="), get("valid=")));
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
    for (i, case) in cases.iter().enumerate() {
        let mon_bad: BTreeSet<usize> = (0..cycles)
            .filter(|&c| {
                let (bad, _, valid) = mon_rows[&(i, c)];
                valid && bad
            })
            .collect();
        let mon_hit: BTreeSet<usize> = (0..cycles)
            .filter(|&c| {
                let (_, hit, valid) = mon_rows[&(i, c)];
                valid && hit
            })
            .collect();
        match case.named.kind {
            PropKind::Cover => assert_eq!(
                sva_hit[i], mon_hit,
                "case {} cover hit cycles: SVA {:?} vs monitor {:?}",
                case.named.name.as_deref().unwrap(),
                sva_hit[i],
                mon_hit
            ),
            _ => assert_eq!(
                sva_fail[i], mon_bad,
                "case {} fail cycles: SVA {:?} vs monitor {:?}",
                case.named.name.as_deref().unwrap(),
                sva_fail[i],
                mon_bad
            ),
        }
        println!(
            "native SVA differential {}: monitor bad {:?} hit {:?} == SVA",
            case.named.name.as_deref().unwrap(),
            mon_bad,
            mon_hit
        );
    }
    // Planted exact cycles: overlap attempt 0 decides at
    // cycle 1; arithmetic attempt 1 decides at cycle 1.
    assert!(sva_fail[0].contains(&1), "overlap planted fail cycle: {:?}", sva_fail[0]);
    assert!(sva_fail[8].contains(&1), "arith planted fail cycle: {:?}", sva_fail[8]);
}

/// Generated-SV integration: BypassQueueCL emission with
/// expose_versions, native SVA appended via bind (opt-in),
/// planted count<=1 fails at attempt/deciding cycle 3
/// under Verilator; enq-next-valid holds; cover hits.
#[test]
fn native_sva_generated_sv_bind_integration() {
    let entry = STDLIB_CORPUS
        .iter()
        .find(|e| e.name == "BypassQueueCL")
        .unwrap();
    let enc = encode_corpus_entry(entry).unwrap();
    let sources: Vec<SourceFile> = stdlib_sources(entry.file)
        .into_iter()
        .enumerate()
        .map(|(i, text)| SourceFile::new(&format!("src{i}.rs"), text))
        .collect();
    let dut = emit(
        &sources,
        &emit_config_for(&corpus_config("BypassQueueCL")).expose_versions(),
    )
    .unwrap();
    let props_named = vec![
        named(
            PropKind::Assert,
            "planted_count_le_1",
            Prop::Always(Box::new(Prop::cmp("count", "<=", 1))),
        ),
        named(
            PropKind::Assert,
            "enq_next_valid",
            Prop::NonOverlap(
                Box::new(leaf("enq_called")),
                Box::new(leaf("push_req.valid")),
            ),
        ),
        named(
            PropKind::Cover,
            "deq_count_ge_2",
            Prop::Overlap(
                Box::new(leaf("deq_called")),
                Box::new(Prop::cmp("count", ">=", 2)),
            ),
        ),
    ];
    let props: Vec<(NamedProp, Vec<BoundLeaf>)> = props_named
        .into_iter()
        .map(|n| {
            let binds = bind_prop(&enc, &dut.signals, &dut.ports, &n.prop).unwrap();
            (n, binds)
        })
        .collect();
    let off = append_native_sva(&dut.sv, &dut.module_name, &props, &NativeSvaConfig::default())
        .unwrap();
    assert_eq!(off, dut.sv, "disabled: generated SV byte-identical");
    let on = append_native_sva(
        &dut.sv,
        &dut.module_name,
        &props,
        &NativeSvaConfig::enabled(),
    )
    .unwrap();
    assert!(on.starts_with(&dut.sv), "enabled: DUT SV byte-identical prefix");
    assert!(on.contains("bind BypassQueueCL"), "{on}");

    // Testbench: declare every DUT port + observation
    // port, drive fill x4 then deq, idle.
    let mut tb = String::new();
    tb.push_str("`timescale 1ns/1ps\nmodule tb;\n    logic clk = 0;\n    logic rst = 1;\n");
    let mut conns: Vec<String> = vec![".clk(clk)".into(), ".rst(rst)".into()];
    for g in &dut.ports {
        match g.kind {
            PortKind::Callee => {
                tb.push_str(&format!("    logic {}_valid = 0;\n", g.prefix));
                tb.push_str(&format!("    logic {}_ready;\n", g.prefix));
                conns.push(format!(".{}_valid({}_valid)", g.prefix, g.prefix));
                conns.push(format!(".{}_ready({}_ready)", g.prefix, g.prefix));
                if g.arg_width > 0 {
                    tb.push_str(&format!(
                        "    logic [{}:0] {}_arg = 0;\n",
                        g.arg_width - 1,
                        g.prefix
                    ));
                    conns.push(format!(".{}_arg({}_arg)", g.prefix, g.prefix));
                }
                if g.ret_width > 0 {
                    tb.push_str(&format!(
                        "    logic [{}:0] {}_ret;\n",
                        g.ret_width - 1,
                        g.prefix
                    ));
                    conns.push(format!(".{}_ret({}_ret)", g.prefix, g.prefix));
                }
            }
            PortKind::Caller => {
                tb.push_str(&format!("    logic {}_ready = 0;\n", g.prefix));
                conns.push(format!(".{}_ready({}_ready)", g.prefix, g.prefix));
                if !g.rdy_only {
                    tb.push_str(&format!("    logic {}_valid;\n", g.prefix));
                    conns.push(format!(".{}_valid({}_valid)", g.prefix, g.prefix));
                    if g.arg_width > 0 {
                        tb.push_str(&format!(
                            "    logic [{}:0] {}_arg;\n",
                            g.arg_width - 1,
                            g.prefix
                        ));
                        conns.push(format!(".{}_arg({}_arg)", g.prefix, g.prefix));
                    }
                    if g.ret_width > 0 {
                        tb.push_str(&format!(
                            "    logic [{}:0] {}_ret = 0;\n",
                            g.ret_width - 1,
                            g.prefix
                        ));
                        conns.push(format!(".{}_ret({}_ret)", g.prefix, g.prefix));
                    }
                }
            }
        }
    }
    for sig in &dut.signals {
        for slot in [&sig.q, &sig.v, &sig.c, &sig.d] {
            if let Some(ps) = slot {
                if let Some(obs) = &ps.obs {
                    if ps.width <= 1 {
                        tb.push_str(&format!("    logic {obs};\n"));
                    } else {
                        tb.push_str(&format!("    logic [{}:0] {obs};\n", ps.width - 1));
                    }
                    conns.push(format!(".{obs}({obs})"));
                }
            }
        }
    }
    tb.push_str(&format!(
        "    {} dut ({});\n",
        dut.module_name,
        conns.join(", ")
    ));
    tb.push_str("    initial begin\n        #2 clk = 1; #5 clk = 0; rst = 0;\n");
    // Fill 4, deq once, idle: count attempts 0,1,2,3...
    // planted count<=1 first violates at attempt 3.
    let stim: Vec<(u128, u128, u128)> = vec![
        (1, 10, 0),
        (1, 11, 0),
        (1, 12, 0),
        (1, 13, 0),
        (0, 0, 1),
        (0, 0, 0),
        (0, 0, 0),
        (0, 0, 0),
    ];
    for (enq, arg, deq) in &stim {
        tb.push_str(&format!(
            "        enq_valid = {enq}; enq_arg = {arg}; deq_valid = {deq}; peek_valid = 0;\n        #4; #1 clk = 1; #5 clk = 0;\n"
        ));
    }
    tb.push_str("        $finish;\n    end\nendmodule\n");
    let dir = temp_dir("bind");
    std::fs::write(dir.join("design.sv"), &on).unwrap();
    std::fs::write(dir.join("tb.sv"), &tb).unwrap();
    let Some(stdout) = verilator_run(&dir, &["design.sv", "tb.sv"]) else {
        return;
    };
    let fails: Vec<&str> = stdout
        .lines()
        .filter(|l| l.starts_with("RATCHET_SVA_FAIL"))
        .collect();
    let hits: Vec<&str> = stdout
        .lines()
        .filter(|l| l.starts_with("RATCHET_SVA_HIT"))
        .collect();
    println!("bind integration fails {fails:?} hits {hits:?}");
    assert!(
        fails.contains(&"RATCHET_SVA_FAIL planted_count_le_1 cyc=3"),
        "planted exact deciding cycle 3: {fails:?}"
    );
    assert!(
        !fails.iter().any(|l| l.contains("enq_next_valid")),
        "enq_next_valid must hold: {fails:?}"
    );
    assert!(
        hits.iter().any(|l| l.contains("deq_count_ge_2")),
        "cover must hit: {hits:?}"
    );
}
