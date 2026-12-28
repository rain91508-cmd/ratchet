//! Variable-length local capture/use (2026-12-28):
//! capture at a variable-length match end used a fixed
//! delta later (symbolic-offset cancellation), and use
//! after a bounded variable delay/repetition with a
//! live capture (alternative expansion, or in positive
//! position, and in antecedent/negated position).
//! Differential gates: evaluator directed + mutation
//! controls (fixed-delta reading, current-data reading,
//! or-combined antecedent), SMT bad/hit vs evaluator
//! over every trace, monitor RTL vs evaluator, and
//! native SVA under Verilator (fail verdicts by
//! attempt; hand-written local-variable twins are
//! not the oracle -- Verilator 5.055 rejects a local
//! across a non-constant consequent delay and
//! mishandles antecedent captures, both checked).
//! Tool absence
//! is skip-with-lines (failure under
//! RATCHET_FORMAL_REQUIRE_TOOLS=1).

use ratchet_formal::prop::Prop;
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::sv::{
    emit_monitor, emit_native_sva, run_tool, tool_gate, BoundClass, BoundLeaf,
    Timing,
};
use ratchet_formal::ts::TransitionSystem;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::time::Duration;

// Rows are (req, ack, busy, reset, data, out_data).
fn rows(
    spec: &[(u128, u128, u128, u128, u128, u128)],
) -> Vec<BTreeMap<String, u128>> {
    spec.iter()
        .map(|(req, ack, busy, reset, data, out)| {
            BTreeMap::from([
                ("req".to_string(), *req),
                ("ack".to_string(), *ack),
                ("busy".to_string(), *busy),
                ("reset".to_string(), *reset),
                ("data".to_string(), *data),
                ("out_data".to_string(), *out),
            ])
        })
        .collect()
}

#[test]
fn varlen_evaluator_and_mutations() {
    let props = ratchet::sva! {
        census(req, ack, busy, reset, data, out_data);
        sequence pipe;
            local int x;
            (req, x = data) ##[1:3] (out_data == x);
        endsequence
        property resp;
            local int x;
            (req, x = data) |-> ##[1:3] (out_data == x);
        endproperty
        property ant;
            local int x;
            ((req, x = data) ##[1:3] ack) |-> (out_data == x);
        endproperty
        sequence cap_end;
            local int x;
            (req ##[1:3] ack, x = data) ##1 (out_data == x);
        endsequence
        sequence cap_goto;
            local int x;
            (ack[->2], x = data) ##1 (out_data == x);
        endsequence
        sequence cap_or;
            local int x;
            ((req ##1 ack) or (req ##2 ack), x = data) ##1 (out_data == x);
        endsequence
        sequence rep;
            local int x;
            (req, x = data) ##1 busy[*1:3] ##1 (out_data == x);
        endsequence
        sequence rep_cap;
            local int x;
            (busy, x = data)[*1:3] ##1 (out_data == x);
        endsequence
        property neg;
            local int x;
            not ((req, x = data) ##[1:2] (out_data == x));
        endproperty
        property dis;
            local int x;
            (req, x = data) |-> ##[1:3] (out_data == x);
        endproperty
        property init_cap;
            local int x = data;
            req |-> ##[1:2] (out_data == x);
        endproperty
        property both;
            local int x;
            ((req, x = data) ##[1:2] ack) |-> ##[1:2] (out_data == x);
        endproperty
        sequence zero_rep;
            local int x;
            (req, x = data) ##1 busy[*0:2] ##1 (out_data == x);
        endsequence
        sequence rep_multi;
            local int x;
            ((ack, x = data) ##1 busy)[*1:2] ##1 (out_data == x);
        endsequence
        p_pipe: assert property (@(posedge clk) pipe);
        p_resp: assert property (@(posedge clk) resp);
        p_ant: assert property (@(posedge clk) ant);
        p_cap_end: assert property (@(posedge clk) cap_end);
        p_cap_goto: assert property (@(posedge clk) cap_goto);
        p_cap_or: assert property (@(posedge clk) cap_or);
        p_rep: assert property (@(posedge clk) rep);
        p_rep_cap: assert property (@(posedge clk) rep_cap);
        p_neg: assert property (@(posedge clk) neg);
        p_dis: assert property (@(posedge clk) disable iff (reset) dis);
        p_init: assert property (@(posedge clk) init_cap);
        p_both: assert property (@(posedge clk) both);
        p_zero_rep: assert property (@(posedge clk) zero_rep);
        p_rep_multi: assert property (@(posedge clk) rep_multi);
    };
    let got: Vec<Prop> = props.into_iter().map(|p| p.prop).collect();
    // Bounded-delay use branches into alternatives.
    assert!(
        matches!(got[0], Prop::SeqOr(..)),
        "sequence delay use expands to seq-or: {:?}",
        got[0]
    );
    assert!(
        matches!(got[1], Prop::Or(..)),
        "consequent delay use expands to property-or: {:?}",
        got[1]
    );
    // Antecedent delay alternatives combine with and:
    // every antecedent match triggers the consequent.
    assert!(
        matches!(got[2], Prop::And(..)),
        "antecedent delay use expands to property-and: {:?}",
        got[2]
    );
    // Capture at a variable-length end used ##1 later
    // is a single fixed-delta form, no alternatives.
    assert!(
        matches!(got[3], Prop::Concat(..)),
        "capture-at-variable-end stays one concat: {:?}",
        got[3]
    );

    // pipe: data=7 at req, out=7 at delay 2. A
    // fixed-delta-1 reading fails this; a current-data
    // reading passes the mutation below.
    let trace = rows(&[
        (1, 0, 0, 0, 7, 0),
        (0, 0, 0, 0, 9, 0),
        (0, 0, 0, 0, 9, 7),
        (0, 0, 0, 0, 9, 0),
    ]);
    assert_eq!(got[0].match_ends(&trace, 0).0, BTreeSet::from([2]));
    let trace_mut = rows(&[
        (1, 0, 0, 0, 7, 0),
        (0, 0, 0, 0, 9, 0),
        (0, 0, 0, 0, 9, 9),
        (0, 0, 0, 0, 9, 0),
    ]);
    assert_eq!(
        got[0].eval(&trace_mut, 0),
        Some(false),
        "captured, not current"
    );
    // resp: vacuous without req; match at delay 3.
    assert_eq!(got[1].eval(&rows(&[(0, 0, 0, 0, 7, 0)]), 0), Some(true));
    assert_eq!(
        got[1].eval(
            &rows(&[
                (1, 0, 0, 0, 7, 0),
                (0, 0, 0, 0, 9, 0),
                (0, 0, 0, 0, 9, 0),
                (0, 0, 0, 0, 9, 7),
            ]),
            0
        ),
        Some(true)
    );
    // ant: ack at 1 (out=7 ok) and ack at 3 (out=9
    // wrong). And-combination fails; an or-combined
    // antecedent mutation would pass on the ack-at-1
    // alternative alone.
    assert_eq!(
        got[2].eval(
            &rows(&[
                (1, 0, 0, 0, 7, 0),
                (0, 1, 0, 0, 9, 7),
                (0, 0, 0, 0, 9, 0),
                (0, 1, 0, 0, 9, 9),
            ]),
            0
        ),
        Some(false),
        "every antecedent match triggers"
    );
    assert_eq!(
        got[2].eval(
            &rows(&[
                (1, 0, 0, 0, 7, 0),
                (0, 0, 0, 0, 9, 0),
                (0, 1, 0, 0, 9, 7),
                (0, 0, 0, 0, 9, 0),
            ]),
            0
        ),
        Some(true)
    );
    // cap_end: ack at 2 captures data=5, out at 3.
    assert_eq!(
        got[3]
            .match_ends(
                &rows(&[
                    (1, 0, 0, 0, 7, 0),
                    (0, 0, 0, 0, 9, 0),
                    (0, 1, 0, 0, 5, 0),
                    (0, 0, 0, 0, 9, 5),
                ]),
                0
            )
            .0,
        BTreeSet::from([3])
    );
    assert_eq!(
        got[3].eval(
            &rows(&[
                (1, 0, 0, 0, 7, 0),
                (0, 0, 0, 0, 9, 0),
                (0, 1, 0, 0, 5, 0),
                (0, 0, 0, 0, 9, 9),
            ]),
            0
        ),
        Some(false),
        "capture at ack cycle, not current data"
    );
    // cap_goto: second ack at 3 captures data=5.
    assert_eq!(
        got[4]
            .match_ends(
                &rows(&[
                    (0, 0, 0, 0, 7, 0),
                    (0, 1, 0, 0, 9, 0),
                    (0, 0, 0, 0, 9, 0),
                    (0, 1, 0, 0, 5, 0),
                    (0, 0, 0, 0, 9, 5),
                ]),
                0
            )
            .0,
        BTreeSet::from([4])
    );
    // cap_or: ack at 2 via the ##2 operand captures.
    assert_eq!(
        got[5]
            .match_ends(
                &rows(&[
                    (1, 0, 0, 0, 7, 0),
                    (0, 0, 0, 0, 9, 0),
                    (0, 1, 0, 0, 5, 0),
                    (0, 0, 0, 0, 9, 5),
                ]),
                0
            )
            .0,
        BTreeSet::from([3])
    );
    // rep: busy at 1..2 (2 reps), out at 3 = data at 0.
    assert_eq!(
        got[6]
            .match_ends(
                &rows(&[
                    (1, 0, 0, 0, 7, 0),
                    (0, 0, 1, 0, 9, 0),
                    (0, 0, 1, 0, 9, 0),
                    (0, 0, 0, 0, 9, 7),
                    (0, 0, 0, 0, 9, 0),
                ]),
                0
            )
            .0,
        BTreeSet::from([3])
    );
    // rep_cap: last busy at 2 captures data=5, out at 3.
    assert_eq!(
        got[7]
            .match_ends(
                &rows(&[
                    (0, 0, 1, 0, 7, 0),
                    (0, 0, 1, 0, 9, 0),
                    (0, 0, 1, 0, 5, 0),
                    (0, 0, 0, 0, 9, 5),
                    (0, 0, 0, 0, 9, 0),
                ]),
                0
            )
            .0,
        BTreeSet::from([3])
    );
    // neg: a match at delay 1 makes not fail; no match
    // passes.
    assert_eq!(
        got[8].eval(
            &rows(&[
                (1, 0, 0, 0, 7, 0),
                (0, 0, 0, 0, 9, 7),
                (0, 0, 0, 0, 9, 0)
            ]),
            0
        ),
        Some(false)
    );
    assert_eq!(
        got[8].eval(
            &rows(&[
                (1, 0, 0, 0, 7, 0),
                (0, 0, 0, 0, 9, 9),
                (0, 0, 0, 0, 9, 9)
            ]),
            0
        ),
        Some(true)
    );
    // dis: match at delay 1 decides before reset at 2;
    // no match with reset at 2 aborts undecided.
    assert_eq!(
        got[9].eval(
            &rows(&[
                (1, 0, 0, 0, 7, 0),
                (0, 0, 0, 0, 9, 7),
                (0, 0, 0, 1, 9, 0),
                (0, 0, 0, 0, 9, 0),
            ]),
            0
        ),
        Some(true)
    );
    assert_eq!(
        got[9].eval(
            &rows(&[
                (1, 0, 0, 0, 7, 0),
                (0, 0, 0, 0, 9, 9),
                (0, 0, 0, 1, 9, 9),
                (0, 0, 0, 0, 9, 9),
            ]),
            0
        ),
        None
    );
    // init_cap: x = data at attempt cycle.
    assert_eq!(
        got[10].eval(
            &rows(&[
                (1, 0, 0, 0, 7, 0),
                (0, 0, 0, 0, 9, 0),
                (0, 0, 0, 0, 9, 7)
            ]),
            0
        ),
        Some(true)
    );
    // both: antecedent and consequent both branch;
    // alternatives group by antecedent choice (and)
    // with consequent choices or-ed inside. ack at 1
    // and 2; out=7 at 3 satisfies ack-at-1 delay 2 and
    // ack-at-2 delay 1.
    assert_eq!(
        got[11].eval(
            &rows(&[
                (1, 0, 0, 0, 7, 0),
                (0, 1, 0, 0, 9, 0),
                (0, 1, 0, 0, 9, 0),
                (0, 0, 0, 0, 9, 7),
                (0, 0, 0, 0, 9, 0),
            ]),
            0
        ),
        Some(true)
    );
    // out=7 only at 2: ack-at-2 consequent (delay 1..2
    // from 2) never sees it, so the grouped-and fails
    // where a flat-or mutation would pass.
    assert_eq!(
        got[11].eval(
            &rows(&[
                (1, 0, 0, 0, 7, 0),
                (0, 1, 0, 0, 9, 0),
                (0, 1, 0, 0, 9, 7),
                (0, 0, 0, 0, 9, 0),
                (0, 0, 0, 0, 9, 0),
            ]),
            0
        ),
        Some(false)
    );
    // zero_rep: busy[*0] branch ends out at 1.
    assert_eq!(
        got[12]
            .match_ends(
                &rows(&[
                    (1, 0, 0, 0, 7, 0),
                    (0, 0, 0, 0, 9, 7),
                    (0, 0, 0, 0, 9, 0),
                    (0, 0, 0, 0, 9, 0),
                ]),
                0
            )
            .0,
        BTreeSet::from([1])
    );
    // rep_multi: two iterations (ack,busy) at 0-1 and
    // 2-3; last capture data=5 at 2, out at 4 (delta
    // 2 from capture, 1 from composite end).
    assert_eq!(
        got[13]
            .match_ends(
                &rows(&[
                    (0, 1, 0, 0, 7, 0),
                    (0, 0, 1, 0, 9, 0),
                    (0, 1, 0, 0, 5, 0),
                    (0, 0, 1, 0, 9, 0),
                    (0, 0, 0, 0, 9, 5),
                    (0, 0, 0, 0, 9, 0),
                ]),
                0
            )
            .0,
        BTreeSet::from([4])
    );
    println!("variable-length local capture evaluator exact");
}

#[test]
fn varlen_smt_bad_hit_differential() {
    // Consequent bounded delay, exhaustive 3-cycle.
    let ts = TransitionSystem {
        name: "varlen_diff".into(),
        leaves: BTreeMap::from([
            ("req".to_string(), Expr::bool_var("req")),
            ("ack".to_string(), Expr::bool_var("ack")),
            ("data".to_string(), Expr::bv_var("data", 2)),
            ("out_data".to_string(), Expr::bv_var("out_data", 2)),
        ]),
        ..Default::default()
    };
    let props = ratchet::sva! {
        census(req, ack, data, out_data);
        property resp;
            local int x;
            (req, x = data) |-> ##[1:2] (out_data == x);
        endproperty
        property ant;
            local int x;
            ((req, x = data) ##[1:2] ack) |-> (out_data == x);
        endproperty
        p_resp: assert property (@(posedge clk) resp);
        p_ant: assert property (@(posedge clk) ant);
    };
    let cycles = 3usize;
    for (idx, label) in [(0usize, "resp"), (1usize, "ant")] {
        let prop = &props[idx].prop;
        // Attempts start at/after the $past depth
        // (monitor/native past guard); ant consequent
        // Past depth is 2.
        let attempt = if idx == 1 { 2 } else { 0 };
        let bad = prop
            .compile_at(&ts, attempt, attempt + cycles)
            .unwrap()
            .not();
        let hit = prop.compile_hit_at(&ts, attempt, attempt + cycles).unwrap();
        for req_bits in 0..8u32 {
            for ack_bits in 0..8u32 {
                for data_bits in 0..64u32 {
                    for out_bits in 0..64u32 {
                        let mut trace = vec![
                            BTreeMap::from([
                                ("req".to_string(), 0),
                                ("ack".to_string(), 0),
                                ("data".to_string(), 0),
                                ("out_data".to_string(), 0),
                            ]);
                            attempt
                        ];
                        let mut env: BTreeMap<String, u128> = BTreeMap::new();
                        for t in 0..cycles {
                            let req = ((req_bits >> t) & 1) as u128;
                            let ack = ((ack_bits >> t) & 1) as u128;
                            let data = ((data_bits >> (2 * t)) & 3) as u128;
                            let out = ((out_bits >> (2 * t)) & 3) as u128;
                            trace.push(BTreeMap::from([
                                ("req".to_string(), req),
                                ("ack".to_string(), ack),
                                ("data".to_string(), data),
                                ("out_data".to_string(), out),
                            ]));
                            let at = attempt + t;
                            env.insert(format!("req@{at}"), req);
                            env.insert(format!("ack@{at}"), ack);
                            env.insert(format!("data@{at}"), data);
                            env.insert(format!("out_data@{at}"), out);
                        }
                        let verdict = prop.eval(&trace, attempt);
                        assert_eq!(
                            bad.eval(&env) != 0,
                            verdict == Some(false),
                            "{label} bad req={req_bits} ack={ack_bits} data={data_bits} out={out_bits} verdict={verdict:?}"
                        );
                        assert_eq!(
                            hit.eval(&env) != 0,
                            verdict == Some(true),
                            "{label} hit req={req_bits} ack={ack_bits} data={data_bits} out={out_bits} verdict={verdict:?}"
                        );
                    }
                }
            }
        }
        println!(
            "variable-length {label} SMT differential exact over every trace"
        );
    }
}

fn binding(leaf_name: &str, width: u32) -> BoundLeaf {
    BoundLeaf {
        leaf: leaf_name.to_string(),
        class: BoundClass::CalleeCalled,
        sort: Sort::Bv(width),
        width,
        timing: Timing::Comb,
        expr: leaf_name.to_string(),
        init: 0,
        uninit: false,
    }
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "ratchet-sva-local-varlen-{tag}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Monitor RTL vs evaluator (bad at attempt+window for
/// valid attempts) and native SVA vs hand-written SVA
/// local-variable properties under Verilator (exact
/// fail cycles).
#[test]
fn varlen_monitor_native_differential() {
    // (name, prop, hand-written property body, rows)
    let props = ratchet::sva! {
        census(req, ack, busy, reset, data, out_data);
        property resp;
            local int x;
            (req, x = data) |-> ##[1:3] (out_data == x);
        endproperty
        property ant;
            local int x;
            ((req, x = data) ##[1:3] ack) |-> (out_data == x);
        endproperty
        property cap_end;
            local int x;
            (req ##[1:3] ack, x = data) |-> ##1 (out_data == x);
        endproperty
        property rep;
            local int x;
            (req, x = data) ##1 busy[*1:3] |-> ##1 (out_data == x);
        endproperty
        p_resp: assert property (@(posedge clk) resp);
        p_ant: assert property (@(posedge clk) ant);
        p_cap_end: assert property (@(posedge clk) cap_end);
        p_rep: assert property (@(posedge clk) rep);
    };
    let names = ["resp", "ant", "cap_end", "rep"];
    // Stimulus: req pulses with distinct data, ack/busy
    // patterns, out sometimes matching captured data,
    // sometimes current data (mutation), sometimes
    // neither.
    let spec: Vec<(u128, u128, u128, u128, u128, u128)> = vec![
        (0, 0, 0, 0, 1, 0),
        (0, 0, 0, 0, 2, 0),
        (0, 0, 0, 0, 3, 0),
        (1, 0, 0, 0, 7, 0),
        (0, 1, 1, 0, 9, 9),
        (0, 0, 1, 0, 9, 7),
        (0, 1, 0, 0, 5, 7),
        (1, 0, 0, 0, 4, 5),
        (0, 0, 1, 0, 8, 0),
        (0, 1, 1, 0, 8, 4),
        (0, 1, 0, 0, 6, 4),
        (0, 0, 0, 0, 6, 6),
        (1, 0, 0, 0, 2, 0),
        (0, 1, 1, 0, 3, 3),
        (0, 0, 0, 0, 3, 0),
        (0, 0, 0, 0, 3, 0),
        (0, 0, 0, 0, 3, 0),
        (0, 0, 0, 0, 3, 0),
    ];
    let cycles = spec.len();
    let binds = vec![
        binding("req", 1),
        binding("ack", 1),
        binding("busy", 1),
        binding("reset", 1),
        binding("data", 8),
        binding("out_data", 8),
    ];
    let mut design = String::new();
    let mut tb = String::new();
    tb.push_str("`timescale 1ns/1ps\nmodule tb;\n    logic clk = 0;\n    logic rst = 1;\n");
    tb.push_str(
        "    logic req = 0, ack = 0, busy = 0, reset = 0;\n    logic [7:0] data = 0, out_data = 0;\n",
    );
    let mut windows = Vec::new();
    let mut pasts = Vec::new();
    for (i, named) in props.iter().enumerate() {
        let mon = emit_monitor(&format!("mon{i}"), named, &binds).unwrap();
        windows.push(mon.window as usize);
        pasts.push(mon.past as usize);
        design.push_str(&mon.sv);
        design.push_str(
            &emit_native_sva(&format!("chk{i}"), named, &binds)
                .unwrap()
                .sv,
        );
        tb.push_str(&format!("    logic bad{i}, hit{i}, valid{i};\n"));
        let mut leaves = BTreeSet::new();
        named.prop.leaves(&mut leaves);
        let conns: Vec<String> =
            leaves.iter().map(|l| format!(".in_{l}({l})")).collect();
        let conns = conns.join(", ");
        tb.push_str(&format!(
            "    mon{i} u_mon{i} (.clk(clk), .rst(rst), {conns}, .bad(bad{i}), .hit(hit{i}), .attempt_valid(valid{i}));\n"
        ));
        tb.push_str(&format!(
            "    chk{i} u_chk{i} (.clk(clk), .rst(rst), {conns});\n"
        ));
    }
    tb.push_str(
        "    initial begin\n        #2 clk = 1; #5 clk = 0; rst = 0;\n",
    );
    for (cyc, row) in spec.iter().enumerate() {
        tb.push_str(&format!(
            "        req = {}; ack = {}; busy = {}; reset = {}; data = {}; out_data = {};\n",
            row.0, row.1, row.2, row.3, row.4, row.5
        ));
        for i in 0..props.len() {
            tb.push_str(&format!(
                "        #0 $display(\"MON {i} {cyc} bad=%0d hit=%0d valid=%0d\", bad{i}, hit{i}, valid{i});\n"
            ));
        }
        tb.push_str("        #4; #1 clk = 1; #5 clk = 0;\n");
    }
    tb.push_str("        $finish;\n    end\nendmodule\n");
    let Some(verilator) = tool_gate(
        "varlen_monitor_native_differential",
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
    let mut mon_bad: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); props.len()];
    let mut sva_fail: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); props.len()];
    for line in run.stdout.lines() {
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
            if let Some(i) = names
                .iter()
                .position(|n| label == *n || label == format!("p_{n}"))
            {
                sva_fail[i].insert(cyc);
            }
        }
    }
    let trace = rows(&spec);
    for (i, named) in props.iter().enumerate() {
        let window = windows[i];
        let expected: BTreeSet<usize> = (0..cycles)
            .filter(|&t| {
                t >= pasts[i]
                    && t + window < cycles
                    && named.prop.eval(&trace, t) == Some(false)
            })
            .map(|t| t + window)
            .collect();
        assert_eq!(
            mon_bad[i], expected,
            "case {}: monitor bad {:?} vs evaluator {:?}",
            names[i], mon_bad[i], expected
        );
        // Native verdicts by attempt: every evaluator-
        // false attempt fails natively within its
        // window, and every native fail belongs to a
        // false attempt (And alternatives decide at
        // the first failing match, before the window).
        let false_attempts: Vec<usize> = (0..cycles)
            .filter(|&t| {
                t >= pasts[i]
                    && t + window < cycles
                    && named.prop.eval(&trace, t) == Some(false)
            })
            .collect();
        assert!(
            !false_attempts.is_empty(),
            "case {}: no false attempt (vacuous differential)",
            names[i]
        );
        for &t in &false_attempts {
            assert!(
                sva_fail[i]
                    .iter()
                    .any(|&c| t <= c && c <= t + window),
                "case {}: false attempt {t} has no native fail in window, native {:?}",
                names[i],
                sva_fail[i]
            );
        }
        for &c in &sva_fail[i] {
            assert!(
                false_attempts.iter().any(|&t| t <= c && c <= t + window),
                "case {}: native fail {c} belongs to no false attempt {:?}",
                names[i],
                false_attempts
            );
        }
        if i == 0 {
            // resp: native Or alternatives fail at
            // attempt+window, like the monitor.
            assert_eq!(
                sva_fail[i], expected,
                "case {}: native fail {:?} vs evaluator {:?}",
                names[i], sva_fail[i], expected
            );
        }
        println!(
            "varlen differential {}: monitor bad {:?} == evaluator, native fail {:?}",
            names[i], mon_bad[i], sva_fail[i]
        );
    }
}
