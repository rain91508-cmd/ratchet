//! Temporal covergroups (2026-12-29): sequence /
//! transition / latency bins attempted every cycle,
//! temporal crosses against the attempt-start value
//! classification, illegal/ignore sequence bins, report /
//! JSON / UCIS / merge, and bounded closure discharge.
//!
//! Differential controls: exhaustive trace enumeration
//! against an independent attempt-count oracle (every
//! req/grant/state sequence), streaming sample-by-sample
//! vs sample_trace vs begin_run segmentation, disabled
//! collection spanning no gap, illegal precedence over a
//! regular hit deciding the same cycle, merge of split
//! runs vs one run, and closure reachable witness rows
//! sampled into a fresh group actually closing the bin.
//! Mutation controls: a latency bin shifted by one cycle
//! and a transition bin with a wrong value must not hit
//! on the trace that hits the original.

use ratchet_formal::closure::{
    check_coverage_closure_with, ClosureKind, ClosureOptions, ClosureStatus,
};
use ratchet_formal::coverage::{
    merge_coverage_json, Bin, Covergroup, Coverpoint, SequenceBin, TemporalCoverpoint,
    TemporalCross,
};
use ratchet_formal::prop::Prop;
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::solver_gate;
use ratchet_formal::ts::{TransitionSystem, Var};
use std::collections::BTreeMap;

fn row(req: u128, grant: u128, state: u128) -> BTreeMap<String, u128> {
    BTreeMap::from([
        ("req".to_string(), req),
        ("grant".to_string(), grant),
        ("state".to_string(), state),
    ])
}

fn group() -> Covergroup {
    let mut g = Covergroup::new("cg");
    g.add_point(
        Coverpoint::new("state_cp", "state")
            .bin(Bin::value("idle", 0))
            .bin(Bin::value("busy", 1))
            .bin(Bin::value("done", 2)),
    )
    .unwrap();
    g.add_temporal_point(
        TemporalCoverpoint::new("handshake_tp")
            .bin(SequenceBin::latency("grant_1", "req", "grant", 1, 1))
            .bin(SequenceBin::latency("grant_2_3", "req", "grant", 2, 3))
            .bin(SequenceBin::transition("state_walk", "state", &[0, 1, 2]))
            .ignore_bin(SequenceBin::latency("grant_0", "req", "grant", 0, 0))
            .illegal_bin(SequenceBin::transition("state_skip", "state", &[0, 2])),
    )
    .unwrap();
    g.add_temporal_cross(
        TemporalCross::new("grant_x_state", "handshake_tp", "state_cp")
            .ignore_combo(&["state_walk", "done"])
            .illegal_combo(&["grant_2_3", "done"]),
    )
    .unwrap();
    g
}

fn seq_count(g: &Covergroup, bin: &str) -> u64 {
    g.report().temporal_point_details[0]
        .bins
        .iter()
        .find(|b| b.name == bin)
        .unwrap()
        .count
}

#[test]
fn temporal_bins_hit_counts_and_cross() {
    // req@0 grant@1 (grant_1), req@3 grant@5 (grant_2_3),
    // state 0,1,2 at cycles 0..2 (state_walk attempt@0).
    let rows = vec![
        row(1, 0, 0),
        row(0, 1, 1),
        row(0, 0, 2),
        row(1, 0, 1),
        row(0, 0, 1),
        row(0, 1, 1),
    ];
    let mut g = group();
    g.sample_trace(&rows).unwrap();
    assert_eq!(seq_count(&g, "grant_1"), 1);
    assert_eq!(seq_count(&g, "grant_2_3"), 1);
    assert_eq!(seq_count(&g, "state_walk"), 1);
    let report = g.report();
    assert_eq!(report.temporal_points, vec![("handshake_tp".into(), 3, 3)]);
    let _ = report;
}

#[test]
fn temporal_cross_illegal_combo_errors() {
    // grant_2_3 attempt starts while state=done: illegal
    // temporal-cross combination, named, regular hit
    // dropped.
    let rows = vec![row(1, 0, 2), row(0, 0, 2), row(0, 1, 2)];
    let mut g = group();
    let err = g.sample_trace(&rows).unwrap_err();
    assert!(
        format!("{err:?}").contains("illegal temporal cross"),
        "{err:?}"
    );
    assert_eq!(
        seq_count(&g, "grant_2_3"),
        0,
        "illegal precedence drops hit"
    );
    assert_eq!(g.report().illegal_hits, 1);
}

#[test]
fn temporal_cross_counts_attempt_start_context() {
    // grant_1 attempt@0 (state idle), state_walk attempt@0
    // (state idle; combo state_walk/idle counts, the
    // ignore combo is state_walk/done which cannot be an
    // attempt-start context for a 0=>1=>2 walk).
    let rows = vec![row(1, 0, 0), row(0, 1, 1), row(0, 0, 2), row(0, 0, 0)];
    let mut g = group();
    g.sample_trace(&rows).unwrap();
    let report = g.report();
    let cross = &report.temporal_cross_details[0];
    let combo = |a: &str, b: &str| {
        cross
            .combos
            .iter()
            .find(|c| c.bins == vec![a.to_string(), b.to_string()])
            .map(|c| c.count)
    };
    assert_eq!(combo("grant_1", "idle"), Some(1));
    assert_eq!(combo("state_walk", "idle"), Some(1));
    assert_eq!(combo("grant_1", "busy"), Some(0));
    assert_eq!(combo("state_walk", "done"), None, "ignore combo excluded");
    assert_eq!(combo("grant_2_3", "done"), None, "illegal combo excluded");
    // Totals: state_cp 3/3 + temporal 2/3 (grant_2_3
    // unhit) + cross 2 hit.
    assert_eq!(report.temporal_crosses[0].1, 2);
    assert!(report
        .render()
        .contains("temporal coverpoint handshake_tp: 2/3"));
}

#[test]
fn exhaustive_oracle_attempt_counts() {
    // Every req/grant sequence of 6 cycles (state pinned
    // idle so no transition/illegal bins fire): grant_1
    // count = attempts t<5 with req[t] && grant[t+1];
    // grant_2_3 = attempts t with req[t] && (grant[t+2] ||
    // grant[t+3]) within the trace. Independent oracle.
    for bits in 0..(1u32 << 12) {
        let req: Vec<u128> = (0..6).map(|t| ((bits >> t) & 1) as u128).collect();
        let grant: Vec<u128> = (0..6).map(|t| ((bits >> (6 + t)) & 1) as u128).collect();
        let rows: Vec<_> = (0..6).map(|t| row(req[t], grant[t], 0)).collect();
        let mut g = group();
        g.sample_trace(&rows).unwrap();
        let want1 = (0..5).filter(|&t| req[t] == 1 && grant[t + 1] == 1).count() as u64;
        let want23 = (0..6)
            .filter(|&t| {
                req[t] == 1
                    && ((t + 2 < 6 && grant[t + 2] == 1) || (t + 3 < 6 && grant[t + 3] == 1))
            })
            .count() as u64;
        assert_eq!(seq_count(&g, "grant_1"), want1, "bits {bits:b}");
        assert_eq!(seq_count(&g, "grant_2_3"), want23, "bits {bits:b}");
    }
}

#[test]
fn streaming_begin_run_and_disabled_gap() {
    let rows = vec![row(1, 0, 0), row(0, 1, 0)];
    // Streaming one by one == sample_trace.
    let mut a = group();
    for r in &rows {
        a.sample(r).unwrap();
    }
    let mut b = group();
    b.sample_trace(&rows).unwrap();
    assert_eq!(seq_count(&a, "grant_1"), seq_count(&b, "grant_1"));
    assert_eq!(seq_count(&a, "grant_1"), 1);
    // begin_run between traces: no attempt spans.
    let mut c = group();
    c.sample(&rows[0]).unwrap();
    c.begin_run();
    c.sample(&rows[1]).unwrap();
    assert_eq!(seq_count(&c, "grant_1"), 0, "sequence must not span runs");
    // Disabled gap: rows while off never retro-count and
    // no sequence spans the gap.
    let mut d = group();
    d.sample(&rows[0]).unwrap();
    d.set_enabled(false);
    d.sample(&rows[1]).unwrap();
    d.set_enabled(true);
    d.sample(&rows[1]).unwrap();
    assert_eq!(
        seq_count(&d, "grant_1"),
        0,
        "sequence must not span disabled gap"
    );
    assert_eq!(d.report().samples, 2);
}

#[test]
fn illegal_sequence_precedence_and_mutation_controls() {
    // state 0=>2 is the illegal transition; it decides
    // the same cycle a grant_1 would hit: illegal wins,
    // regular hit dropped.
    let mut g = group();
    g.sample(&row(1, 0, 0)).unwrap();
    let err = g.sample(&row(0, 1, 2)).unwrap_err();
    assert!(
        format!("{err:?}").contains("illegal sequence bin"),
        "{err:?}"
    );
    assert_eq!(seq_count(&g, "grant_1"), 0);
    assert_eq!(g.report().illegal_hits, 1);

    // Mutation controls: shifted latency / wrong
    // transition value do not hit on the hitting trace.
    let mut m = Covergroup::new("mut");
    m.add_temporal_point(
        TemporalCoverpoint::new("tp")
            .bin(SequenceBin::latency("grant_2", "req", "grant", 2, 2))
            .bin(SequenceBin::transition("walk_wrong", "state", &[0, 2, 1])),
    )
    .unwrap();
    m.sample_trace(&[row(1, 0, 0), row(0, 1, 1), row(0, 0, 2)])
        .unwrap();
    let detail = &m.report().temporal_point_details[0];
    assert_eq!(detail.bins[0].count, 0, "shifted latency must not hit");
    assert_eq!(detail.bins[1].count, 0, "wrong transition must not hit");
}

#[test]
fn refusals_named() {
    // Liveness / property form / empty match / duplicate
    // / missing leaf refuse by name.
    let mut g = Covergroup::new("g");
    let err = g
        .add_temporal_point(TemporalCoverpoint::new("tp").bin(SequenceBin::new(
            "live",
            "req ##[*] grant",
            Prop::Concat(
                Box::new(Prop::leaf("req")),
                0,
                None,
                Box::new(Prop::leaf("grant")),
            ),
        )))
        .unwrap_err();
    assert!(format!("{err:?}").contains("liveness"), "{err:?}");
    let err = g
        .add_temporal_point(TemporalCoverpoint::new("tp").bin(SequenceBin::new(
            "impl",
            "req |-> grant",
            Prop::Overlap(Box::new(Prop::leaf("req")), Box::new(Prop::leaf("grant"))),
        )))
        .unwrap_err();
    assert!(format!("{err:?}").contains("property form"), "{err:?}");
    let mut g2 = group();
    let err = g2.sample(&BTreeMap::from([("state".to_string(), 0u128)]));
    assert!(format!("{:?}", err.unwrap_err()).contains("missing from sample row"),);
    // sva! cover-sequence surface feeds a sequence bin.
    let props = ratchet::sva! {
        census(req, grant);
        cs: cover sequence (@(posedge clk) req ##[1:2] grant);
    };
    let mut g3 = Covergroup::new("g3");
    g3.add_temporal_point(TemporalCoverpoint::new("tp").bin(SequenceBin::new(
        "cs",
        "req ##[1:2] grant",
        props[0].prop.clone(),
    )))
    .unwrap();
    g3.sample_trace(&[row(1, 0, 0), row(0, 0, 0), row(0, 1, 0)])
        .unwrap();
    assert_eq!(g3.report().temporal_point_details[0].bins[0].count, 1);
}

#[test]
fn json_ucis_merge_split_runs() {
    let rows_a = vec![row(1, 0, 0), row(0, 1, 1), row(0, 0, 2)];
    let rows_b = vec![row(1, 0, 0), row(0, 0, 1), row(0, 1, 2)];
    let mut ga = group();
    ga.sample_trace(&rows_a).unwrap();
    let mut gb = group();
    gb.sample_trace(&rows_b).unwrap();
    let json_a = ga.export_json();
    assert!(json_a.contains("\"temporal_coverpoints\""), "{json_a}");
    assert!(json_a.contains("req ##[1:1] grant"), "{json_a}");
    let merged = merge_coverage_json(&[&json_a, &gb.export_json()]).unwrap();
    // One run over both traces (begin_run between) has
    // the same temporal counts as the merge.
    let mut gall = group();
    gall.sample_trace(&rows_a).unwrap();
    gall.begin_run();
    gall.sample_trace(&rows_b).unwrap();
    assert_eq!(merged, gall.export_json());
    let ucis = ga.export_ucis_xml();
    assert!(ucis.contains("ratchet_temporal"), "{ucis}");
    assert!(ucis.contains("req ##[1:1] grant"), "{ucis}");
    // Definition mismatch (different description) refuses.
    let mut other = Covergroup::new("cg");
    other
        .add_point(
            Coverpoint::new("state_cp", "state")
                .bin(Bin::value("idle", 0))
                .bin(Bin::value("busy", 1))
                .bin(Bin::value("done", 2)),
        )
        .unwrap();
    other
        .add_temporal_point(
            TemporalCoverpoint::new("handshake_tp")
                .bin(SequenceBin::latency("grant_1", "req", "grant", 1, 2))
                .bin(SequenceBin::latency("grant_2_3", "req", "grant", 2, 3))
                .bin(SequenceBin::transition("state_walk", "state", &[0, 1, 2]))
                .ignore_bin(SequenceBin::latency("grant_0", "req", "grant", 0, 0))
                .illegal_bin(SequenceBin::transition("state_skip", "state", &[0, 2])),
        )
        .unwrap();
    other
        .add_temporal_cross(
            TemporalCross::new("grant_x_state", "handshake_tp", "state_cp")
                .ignore_combo(&["state_walk", "done"])
                .illegal_combo(&["grant_2_3", "done"]),
        )
        .unwrap();
    let err = merge_coverage_json(&[&json_a, &other.export_json()]).unwrap_err();
    assert!(format!("{err:?}").contains("definition differs"), "{err:?}");
}

fn var(name: &str, sort: Sort) -> Var {
    Var {
        name: name.into(),
        sort,
    }
}

/// req is an input; grant registers req (grant next cycle
/// after req), state counts grants capped at 2.
fn handshake_ts() -> TransitionSystem {
    let mut leaves = BTreeMap::new();
    leaves.insert("req".to_string(), Expr::bool_var("req"));
    leaves.insert("grant".to_string(), Expr::bool_var("grant_q"));
    leaves.insert("state".to_string(), Expr::int_var("state_q"));
    TransitionSystem {
        name: "handshake".into(),
        state: vec![var("grant_q", Sort::Bool), var("state_q", Sort::Int)],
        inputs: vec![var("req", Sort::Bool)],
        init: vec![
            ("grant_q".into(), Expr::Bool(false)),
            ("state_q".into(), Expr::int(0)),
        ],
        step: Vec::new(),
        constraints: Vec::new(),
        next_state: vec![
            ("grant_q".into(), Expr::bool_var("req")),
            (
                "state_q".into(),
                Expr::ite(
                    Expr::bool_var("grant_q"),
                    Expr::ite(
                        Expr::uge(Expr::int_var("state_q"), Expr::int(2)),
                        Expr::int(2),
                        Expr::add(Expr::int_var("state_q"), Expr::int(1)),
                    ),
                    Expr::int_var("state_q"),
                ),
            ),
        ],
        post_commit: Vec::new(),
        outputs: Vec::new(),
        leaves,
        obligations: Vec::new(),
        auto_invariant: None,
        schedule: Vec::new(),
        assumptions: Vec::new(),
        shapes: Vec::new(),
    }
}

#[test]
fn closure_temporal_discharge() {
    if !solver_gate("closure_temporal_bounded_discharge") {
        return;
    }
    let ts = handshake_ts();
    let g = group();
    let report = check_coverage_closure_with(
        &ts,
        &g,
        &ClosureOptions {
            depth: 8,
            ..ClosureOptions::default()
        },
    )
    .unwrap();
    println!("{}", report.summary());
    let leg = |label: &str| {
        report
            .legs
            .iter()
            .find(|l| l.label == label)
            .unwrap_or_else(|| panic!("no leg {label}: {}", report.summary()))
    };
    // grant exactly 1 cycle after req by construction.
    let l = leg("handshake_tp.grant_1");
    assert_eq!(l.kind, ClosureKind::TemporalBin);
    assert_eq!(l.status, ClosureStatus::Reachable, "{}", report.summary());
    let witness = l.witness.as_ref().expect("replay-verified witness");
    let mut fresh = group();
    fresh.sample_trace(&witness.rows).unwrap();
    assert!(seq_count(&fresh, "grant_1") > 0, "witness closes grant_1");
    // grant 2-3 cycles after a req that then drops: req
    // held also satisfies it (grant_q follows req), so
    // reachable too; the illegal state_skip (0=>2 in one
    // cycle) is proven unreachable unboundedly by the
    // invariant+window route (state steps by at most 1).
    assert_eq!(
        leg("handshake_tp.state_skip").status,
        ClosureStatus::ProvenUnreachable,
        "{}",
        report.summary()
    );
    assert_eq!(
        leg("handshake_tp.state_skip").kind,
        ClosureKind::IllegalTemporalBin
    );
    assert!(!report.closed(), "reachable legs still to sample");
}
