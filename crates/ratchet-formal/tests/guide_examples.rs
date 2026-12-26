//! Compile-verified examples for docs/FORMAL_GUIDE.md.
//! Every Rust snippet in the guide appears here (or is a
//! corpus contract cited by file) so guide drift fails CI.

use ratchet_formal::coverage::{Bin, Covergroup, Coverpoint, Cross};
use ratchet_formal::crg::{RandVar, Randomizer};
use ratchet_formal::{solver_gate, SolverConfig};
use std::collections::BTreeMap;

#[test]
fn guide_sva_and_ltl_examples() {
    let props = ratchet::sva! {
        census(count, pop_accepted, reset, req, grant, busy, done);
        p1: assert property (@(posedge clk) pop_accepted |-> count > 0);
        p2: assert property (@(posedge clk) reset |=> count == 0);
        resp: assert property (@(posedge clk) req |-> s_eventually grant);
        fair: assume property (@(posedge clk) always s_eventually grant);
        hold: assert property (@(posedge clk) busy s_until done);
        weak: assert property (@(posedge clk) busy until done);
        g2: assert property (@(posedge clk) grant[->2:4]);
        th: assert property (@(posedge clk) busy throughout grant[->2:4]);
    };
    assert_eq!(props.len(), 8);
    assert!(props[2].prop.is_liveness());
}

#[test]
fn guide_sysfn_examples() {
    let sys = ratchet::sva! {
        census(req, grant, count, busy);
        edge: assert property (@(posedge clk) $rose(req) |-> ##[1:4] busy);
        quiet: assert property (@(posedge clk) $fell(req) |=> $stable(count));
        arb: assert property (@(posedge clk) $onehot0(grant) && $countones(grant) <= 1);
    };
    assert_eq!(sys.len(), 3);
}

#[test]
fn guide_crg_and_coverage_examples() {
    if !solver_gate("guide_crg_and_coverage_examples") {
        return;
    }
    let mut r = Randomizer::new(99);
    r.add_var(RandVar::bv_range("x", 8, 0, 7).randc());
    let v = r.randomize().expect("randc");
    assert!(v["x"] <= 7);

    let mut g = Covergroup::new("bypass_cg");
    g.add_point(
        Coverpoint::new("count_cp", "count")
            .bins_split("cnt", 0, 4, 5)
            .illegal_bin(Bin::range("overflow", 5, 255)),
    )
    .expect("count_cp");
    g.add_point(
        Coverpoint::new("enq_cp", "enq_called")
            .bin(Bin::value("idle", 0))
            .bin(Bin::value("enq", 1)),
    )
    .expect("enq_cp");
    g.add_cross(Cross::new("enq_x_count", &["enq_cp", "count_cp"]))
        .expect("cross");
    let mut row = BTreeMap::new();
    row.insert("count".to_string(), 2u128);
    row.insert("enq_called".to_string(), 1u128);
    g.sample(&row).expect("sample");
}

#[test]
fn guide_solver_config_example() {
    let map: BTreeMap<String, String> = [
        ("RATCHET_FORMAL_SOLVERS", "bitwuzla,z3"),
        ("RATCHET_FORMAL_SOLVER_TIMEOUT_SECS", "60"),
    ]
    .iter()
    .map(|(k, v)| (k.to_string(), v.to_string()))
    .collect();
    let cfg = SolverConfig::from_env_map(&|k| map.get(k).cloned()).expect("config");
    assert_eq!(cfg.engine_names(), "bitwuzla, z3");
}
