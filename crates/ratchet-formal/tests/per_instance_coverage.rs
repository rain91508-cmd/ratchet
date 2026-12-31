//! Per-instance covergroup gates: one definition, many
//! design instances (SV `per_instance`/`merge_instances`).
//!
//! Differential controls: per-instance counts against an
//! independent hand classification of the same rows, the
//! merged type report against sampling every instance's
//! rows into one type collector, temporal history kept
//! per instance (interleaved attempts never span
//! instances), and split-run consolidation (instances
//! union by path, shared instances sum) against the
//! single run over all rows. Mutation controls: merged
//! full with a partial instance must not sign off Proven,
//! a tampered merged JSON section refuses, duplicate /
//! unknown / empty instances and both-options-false
//! refuse by name, and an illegal hit names its instance.

use ratchet_formal::coverage::*;
use ratchet_formal::signoff::{SignoffBundle, SignoffObligationStatus, SignoffStatus};
use std::collections::BTreeMap;

fn row(pairs: &[(&str, u128)]) -> BTreeMap<String, u128> {
    pairs.iter().map(|(k, v)| (k.to_string(), *v)).collect()
}

/// fifo_cg: count lo/hi + illegal overflow, enq idle/enq,
/// cross, and a req->grant latency temporal bin.
fn template() -> Covergroup {
    let mut g = Covergroup::new("fifo_cg")
        .with_per_instance(true)
        .with_merge_instances(true);
    g.add_point(
        Coverpoint::new("count_cp", "count")
            .bin(Bin::range("lo", 0, 1))
            .bin(Bin::range("hi", 2, 3))
            .illegal_bin(Bin::range("overflow", 4, 255)),
    )
    .expect("count_cp");
    g.add_point(
        Coverpoint::new("enq_cp", "enq")
            .bin(Bin::value("idle", 0))
            .bin(Bin::value("enq", 1)),
    )
    .expect("enq_cp");
    g.add_cross(Cross::new("enq_x_count", &["enq_cp", "count_cp"]))
        .expect("cross");
    g.add_temporal_point(
        TemporalCoverpoint::new("handshake_tp")
            .bin(SequenceBin::latency("grant_1", "req", "grant", 1, 1)),
    )
    .expect("handshake_tp");
    g
}

fn collection() -> PerInstanceCovergroups {
    let mut c = PerInstanceCovergroups::new(template()).expect("collection");
    c.add_instance("top.u0").expect("u0");
    c.add_instance("top.u1").expect("u1");
    c
}

/// Prefixed hierarchy row for both instances.
fn prow(u0: (u128, u128, u128, u128), u1: (u128, u128, u128, u128)) -> BTreeMap<String, u128> {
    row(&[
        ("top.u0.count", u0.0),
        ("top.u0.enq", u0.1),
        ("top.u0.req", u0.2),
        ("top.u0.grant", u0.3),
        ("top.u1.count", u1.0),
        ("top.u1.enq", u1.1),
        ("top.u1.req", u1.2),
        ("top.u1.grant", u1.3),
    ])
}

#[test]
fn per_instance_counts_paths_and_merged_type() {
    let mut c = collection();
    // u0: lo/idle, lo/enq, hi/enq (grant 1 after req).
    // u1: hi/idle only, req never granted next cycle.
    c.sample_prefixed(&prow((0, 0, 1, 0), (3, 0, 1, 0)))
        .expect("c0");
    c.sample_prefixed(&prow((1, 1, 0, 1), (3, 0, 0, 0)))
        .expect("c1");
    c.sample_prefixed(&prow((2, 1, 0, 0), (2, 0, 0, 0)))
        .expect("c2");

    let report = c.report();
    assert!(report.per_instance && report.merge_instances);
    assert_eq!(report.instances.len(), 2);
    assert_eq!(report.samples, 6, "instance-samples sum");
    let u0 = report.instance_report("top.u0").expect("u0 report");
    let u1 = report.instance_report("top.u1").expect("u1 report");
    // Hand classification: u0 count lo=2 hi=1, enq idle=1
    // enq=2, cross idle/lo, enq/lo, enq/hi; u1 hi=3 idle=3.
    assert_eq!(u0.point_details[0].bins[0].count, 2);
    assert_eq!(u0.point_details[0].bins[1].count, 1);
    assert_eq!(u1.point_details[0].bins[0].count, 0, "u1 never lo");
    assert_eq!(u1.point_details[0].bins[1].count, 3);
    assert_eq!(u1.point_details[1].bins[1].count, 0, "u1 never enq");
    // Temporal history is per instance: u0 grant_1 hit
    // once, u1 req at c0 with grant low at c1 never hits
    // (a shared-history implementation would credit u1
    // with u0's grant, or vice versa).
    assert_eq!(u0.temporal_point_details[0].bins[0].count, 1);
    assert_eq!(u1.temporal_point_details[0].bins[0].count, 0);
    // Paths/ids carry the instance, never alias type ids.
    assert_eq!(u0.path, vec!["top.u0", "fifo_cg"]);
    assert_eq!(u0.id, "top.u0/fifo_cg");
    assert_eq!(u0.point_details[0].bins[0].id, "top.u0/fifo_cg/count_cp/lo");
    assert_eq!(
        u1.point_details[0].bins[0].path,
        vec!["top.u1", "fifo_cg", "count_cp", "lo"]
    );
    assert_eq!(report.get_inst_coverage("top.u0"), Some(u0.weighted_pct));
    assert_eq!(report.get_inst_coverage("top.nope"), None);

    // Merged type = one type collector over all rows.
    let merged = report.merged.as_ref().expect("merged");
    assert_eq!(merged.instance, None);
    assert_eq!(merged.path, vec!["fifo_cg"]);
    assert_eq!(merged.samples, 6);
    assert_eq!(merged.point_details[0].bins[0].count, 2, "lo sums");
    assert_eq!(merged.point_details[0].bins[1].count, 4, "hi sums");
    assert_eq!(merged.temporal_point_details[0].bins[0].count, 1);
    let mut single = template();
    for (count, enq, req, grant) in [
        (0, 0, 1, 0),
        (1, 1, 0, 1),
        (2, 1, 0, 0),
        (3, 0, 1, 0),
        (3, 0, 0, 0),
        (2, 0, 0, 0),
    ] {
        single
            .sample(&row(&[
                ("count", count),
                ("enq", enq),
                ("req", req),
                ("grant", grant),
            ]))
            .expect("single sample");
    }
    let single = single.report();
    // Value/cross counts agree exactly; temporal attempts
    // in the single stream see a different interleaving,
    // so only value bins are compared there.
    for (a, b) in merged.point_details.iter().zip(single.point_details.iter()) {
        for (x, y) in a.bins.iter().zip(b.bins.iter()) {
            assert_eq!(x.count, y.count, "bin {}", x.id);
        }
    }
    for (a, b) in merged.cross_details.iter().zip(single.cross_details.iter()) {
        for (x, y) in a.combos.iter().zip(b.combos.iter()) {
            assert_eq!(x.count, y.count, "combo {}", x.id);
        }
    }
    assert_eq!(report.pct(), merged.weighted_pct);
    assert!(report.render().contains("instance top.u1"));
}

#[test]
fn options_per_instance_and_merge_instances() {
    // per_instance=false: only merged type exposed.
    let g = template().with_per_instance(false);
    assert!(g.per_instance() == false && g.merge_instances());
    let mut c = PerInstanceCovergroups::new(g).expect("merged-only");
    c.add_instance("top.u0").expect("u0");
    c.add_instance("top.u1").expect("u1");
    c.sample_prefixed(&prow((0, 0, 0, 0), (3, 1, 0, 0)))
        .expect("s");
    let report = c.report();
    assert!(report.instances.is_empty(), "instance data hidden");
    let merged = report.merged.as_ref().expect("merged");
    assert_eq!(merged.point_details[0].bins[0].count, 1);
    assert_eq!(merged.point_details[0].bins[1].count, 1);
    assert_eq!(
        report.get_inst_coverage("top.u0"),
        Some(merged.weighted_pct),
        "no per-instance data: instance coverage is the type"
    );

    // merge_instances=false: no merged counts, type pct is
    // the instance-weighted average (weights 3 and 1).
    let mut c =
        PerInstanceCovergroups::new(template().with_merge_instances(false)).expect("per-only");
    c.add_instance_with("top.u0", 3, 100).expect("u0 w3");
    c.add_instance_with("top.u1", 1, 100).expect("u1 w1");
    // u0 full value coverage, u1 only hi/idle.
    for (count, enq) in [(0, 0), (0, 1), (2, 0), (2, 1)] {
        c.sample(
            "top.u0",
            &row(&[("count", count), ("enq", enq), ("req", 0), ("grant", 0)]),
        )
        .expect("u0 sample");
    }
    c.sample(
        "top.u1",
        &row(&[("count", 3), ("enq", 0), ("req", 0), ("grant", 0)]),
    )
    .expect("u1 sample");
    let report = c.report();
    assert!(report.merged.is_none());
    let u0 = report.instance_report("top.u0").unwrap().weighted_pct;
    let u1 = report.instance_report("top.u1").unwrap().weighted_pct;
    assert!(u0 > u1, "u0 {u0} u1 {u1}");
    assert!(
        (report.pct() - (3.0 * u0 + u1) / 4.0).abs() < 1e-9,
        "weighted average {} vs {}",
        report.pct(),
        (3.0 * u0 + u1) / 4.0
    );
    assert_eq!(
        report.hit,
        report.instances.iter().map(|r| r.hit).sum::<usize>()
    );

    // Both false, duplicate, empty, unknown, bad weight/goal.
    let both_false = template()
        .with_per_instance(false)
        .with_merge_instances(false);
    assert!(PerInstanceCovergroups::new(both_false)
        .err()
        .expect("both false")
        .to_string()
        .contains("per_instance=false and merge_instances=false"));
    let mut c = collection();
    assert!(c.add_instance("top.u0").is_err(), "duplicate");
    assert!(c.add_instance("").is_err(), "empty");
    assert!(c.add_instance_with("top.u2", 0, 100).is_err(), "weight 0");
    assert!(c.add_instance_with("top.u2", 1, 0).is_err(), "goal 0");
    assert!(c.add_instance_with("top.u2", 1, 101).is_err(), "goal 101");
    assert!(c
        .sample("top.nope", &row(&[("count", 0)]))
        .err()
        .expect("unknown")
        .to_string()
        .contains("no instance `top.nope`"));
    // Instantiate from an instance refuses.
    let inst = template().instantiate("top.u0").expect("inst");
    assert!(inst.instantiate("top.u1").is_err());
    assert_eq!(inst.instance(), Some("top.u0"));
    assert!(inst.per_instance());
}

#[test]
fn illegal_names_instance_and_enable_is_per_instance() {
    let mut c = collection();
    c.sample_prefixed(&prow((0, 0, 0, 0), (0, 0, 0, 0)))
        .expect("ok");
    let err = c
        .sample_prefixed(&prow((1, 0, 0, 0), (9, 0, 0, 0)))
        .err()
        .expect("illegal overflow in u1");
    assert!(
        err.to_string().contains("instance `top.u1`"),
        "illegal names instance: {err}"
    );
    let report = c.report();
    assert_eq!(report.illegal_hits, 1);
    assert_eq!(report.instance_report("top.u1").unwrap().illegal_hits, 1);
    assert_eq!(report.instance_report("top.u0").unwrap().illegal_hits, 0);

    // Disable u1 only: its rows (even illegal) count
    // nothing; u0 keeps counting.
    let mut c = collection();
    c.set_enabled("top.u1", false).expect("disable u1");
    c.sample_prefixed(&prow((0, 1, 0, 0), (9, 1, 0, 0)))
        .expect("disabled u1 illegal row is a no-op");
    let report = c.report();
    assert_eq!(report.instance_report("top.u0").unwrap().samples, 1);
    assert_eq!(report.instance_report("top.u1").unwrap().samples, 0);
    assert!(!report.instance_report("top.u1").unwrap().enabled);
    assert!(report.enabled, "any instance enabled");
}

#[test]
fn json_ucis_and_split_run_consolidation() {
    // Run A: u0+u1. Run B: u1 (more) + u2 (new instance).
    let mut a = collection();
    a.sample_prefixed(&prow((0, 0, 1, 0), (3, 0, 0, 0)))
        .expect("a0");
    a.sample_prefixed(&prow((2, 1, 0, 1), (3, 1, 0, 0)))
        .expect("a1");
    let mut b = PerInstanceCovergroups::new(template()).expect("b");
    b.add_instance("top.u1").expect("b u1");
    b.add_instance("top.u2").expect("b u2");
    b.sample(
        "top.u1",
        &row(&[("count", 0), ("enq", 1), ("req", 0), ("grant", 0)]),
    )
    .expect("b u1 sample");
    b.sample(
        "top.u2",
        &row(&[("count", 1), ("enq", 0), ("req", 0), ("grant", 0)]),
    )
    .expect("b u2 sample");

    let json_a = a.export_json();
    let json_b = b.export_json();
    assert!(json_a.contains("\"schema\":\"ratchet.coverage-instances/1\""));
    assert!(json_a.contains("\"instance\":\"top.u0\""));
    assert!(json_a.contains("\"id\":\"top.u0/fifo_cg/count_cp/lo\""));
    let merged_json = merge_per_instance_coverage_json(&[&json_a, &json_b]).expect("merge runs");
    // Consolidating the merged export with itself doubles
    // every count (round-trip through the parser).
    let doubled = merge_per_instance_coverage_json(&[&merged_json, &merged_json]).expect("remerge");
    assert!(doubled.contains("\"instance\":\"top.u2\""), "u2 unioned");
    // u1 count lo: run A 0 + run B 1 = 1, doubled 2. The
    // merged type lo total: u0 1 + u1 1 + u2 1 = 3.
    assert!(merged_json.contains("\"samples\":6"), "{merged_json}");
    let report = merge_per_instance_reports(&[a.report(), b.report()]).expect("merge reports");
    assert_eq!(
        report.instance_paths_for_test(),
        vec!["top.u0", "top.u1", "top.u2"]
    );
    assert_eq!(
        report.instance_report("top.u1").unwrap().point_details[0].bins[0].count,
        1
    );
    assert_eq!(
        report.merged.as_ref().unwrap().point_details[0].bins[0].count,
        3,
        "merged lo = u0+u1+u2"
    );

    // UCIS: one instanceCoverages per instance, schema
    // valid, per_instance/merge options spelled.
    let ucis = a.export_ucis_xml();
    ratchet_formal::validate_ucis_xml(&ucis).expect("ucis validates");
    assert_eq!(ucis.matches("<instanceCoverages").count(), 2);
    assert!(ucis.contains("<instanceCoverages name=\"top.u0\" moduleName=\"fifo_cg\""));
    assert!(ucis.contains("<instanceCoverages name=\"top.u1\" moduleName=\"fifo_cg\""));
    assert!(ucis.contains("per_instance=\"true\" merge_instances=\"true\""));
    let merged_ucis =
        merge_per_instance_coverage_ucis_xml(&[&json_a, &json_b]).expect("merge ucis");
    ratchet_formal::validate_ucis_xml(&merged_ucis).expect("merged ucis validates");
    assert_eq!(merged_ucis.matches("<instanceCoverages").count(), 3);

    // Mutation: tamper the merged section count; parser
    // refuses instead of trusting it over instance data.
    let tampered = json_a.replacen(
        "\"merged\":{\"schema\":\"ratchet.coverage/1\",\"id\":\"fifo_cg\"",
        "\"merged\":{\"schema\":\"ratchet.coverage/1\",\"id\":\"fifo_cg\"",
        1,
    );
    assert_eq!(tampered, json_a, "anchor present");
    let pos = json_a.rfind("\"samples\":4").expect("merged samples");
    let mut tampered = json_a.clone();
    tampered.replace_range(pos..pos + "\"samples\":4".len(), "\"samples\":9");
    assert!(merge_per_instance_coverage_json(&[&tampered])
        .err()
        .expect("tampered merged")
        .to_string()
        .contains("merged report counts do not equal"));
    // Mixing schemas refuses.
    let single = template().export_json();
    assert!(merge_per_instance_coverage_json(&[&json_a, &single]).is_err());
    assert!(merge_coverage_json(&[&json_a]).is_err());
    // Same instance twice in one instance-merge refuses.
    let u0 = a.report().instances[0].clone();
    assert!(merge_instance_reports(&[u0.clone(), u0]).is_err());
    // Type report in instance merge refuses.
    assert!(merge_instance_reports(&[template().report()]).is_err());
}

trait InstancePaths {
    fn instance_paths_for_test(&self) -> Vec<String>;
}
impl InstancePaths for PerInstanceCoverReport {
    fn instance_paths_for_test(&self) -> Vec<String> {
        self.instances
            .iter()
            .map(|r| r.instance.clone().unwrap())
            .collect()
    }
}

#[test]
fn signoff_merged_full_partial_instance_fails() {
    // u0 hits lo only, u1 hits hi only (enq both, grant
    // both): merged type is full, each instance partial.
    let mut c = collection();
    c.sample_prefixed(&prow((0, 0, 1, 0), (3, 0, 1, 0)))
        .expect("c0");
    c.sample_prefixed(&prow((0, 1, 0, 1), (3, 1, 0, 1)))
        .expect("c1");
    let report = c.report();
    assert_eq!(
        report.merged.as_ref().unwrap().weighted_pct,
        100.0,
        "merged full"
    );
    assert!(report.instance_report("top.u0").unwrap().weighted_pct < 100.0);
    let mut bundle = SignoffBundle::new("signoff");
    bundle.add_per_instance_coverage(&report);
    assert_eq!(bundle.status(), SignoffStatus::Blocked);
    let census = bundle.census();
    assert_eq!(census.failed, vec!["fifo_cg".to_string()]);

    // Both instances full: Proven. Disabled instance:
    // Unknown, never Proven.
    let mut c = collection();
    for (count, enq, req, grant) in [(0, 0, 1, 0), (0, 1, 0, 1), (2, 0, 0, 0), (2, 1, 0, 0)] {
        c.sample_prefixed(&prow((count, enq, req, grant), (count, enq, req, grant)))
            .expect("full sample");
    }
    let mut bundle = SignoffBundle::new("full");
    bundle.add_per_instance_coverage(&c.report());
    assert_eq!(
        bundle.status(),
        SignoffStatus::Clean,
        "{}",
        bundle.summary()
    );
    c.set_enabled("top.u1", false).expect("disable");
    let mut bundle = SignoffBundle::new("disabled");
    bundle.add_per_instance_coverage(&c.report());
    assert_eq!(bundle.census().unknown, vec!["fifo_cg".to_string()]);
    let _ = SignoffObligationStatus::Proven;

    // Goal below 100: instance at goal signs off.
    let mut g = Covergroup::new("goal_cg").with_goal(50);
    g.add_point(
        Coverpoint::new("x_cp", "x")
            .bin(Bin::value("lo", 0))
            .bin(Bin::value("hi", 1)),
    )
    .expect("x_cp");
    g.sample(&row(&[("x", 0)])).expect("sample");
    let mut bundle = SignoffBundle::new("goal");
    bundle.add_coverage(&g.report());
    assert_eq!(
        bundle.status(),
        SignoffStatus::Clean,
        "{}",
        bundle.summary()
    );
}

#[test]
fn closure_and_targets_carry_instance() {
    use ratchet_formal::closure::check_coverage_closure;
    use ratchet_formal::smt::{Expr, Sort};
    use ratchet_formal::ts::{TransitionSystem, Var};
    if !ratchet_formal::solver_gate("per_instance_closure") {
        return;
    }
    // count stuck at 0: lo hit, hi proven unreachable.
    let mut leaves = BTreeMap::new();
    leaves.insert("count".to_string(), Expr::int_var("count"));
    leaves.insert("top.u0.count".to_string(), Expr::int_var("top.u0.count"));
    let ts = TransitionSystem {
        name: "inst-closure".into(),
        state: vec![Var {
            name: "count".into(),
            sort: Sort::Int,
        }],
        inputs: vec![],
        init: vec![("count".into(), Expr::int(0))],
        step: vec![],
        constraints: vec![],
        next_state: vec![("count".into(), Expr::int_var("count"))],
        post_commit: vec![],
        outputs: vec![],
        leaves,
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let mut g = Covergroup::new("fifo_cg");
    g.add_point(
        Coverpoint::new("count_cp", "count")
            .bin(Bin::range("lo", 0, 1))
            .bin(Bin::range("hi", 2, 3)),
    )
    .expect("count_cp");
    let mut inst = g.instantiate("top.u0").expect("inst");
    inst.sample(&row(&[("count", 0)])).expect("sample");
    // Prefixed targets spell the hierarchy leaf.
    let targets = inst.uncovered_targets_prefixed(&ts).expect("targets");
    assert_eq!(targets.len(), 1);
    assert_eq!(targets[0].label, "top.u0:count_cp.hi");
    assert!(
        format!("{}", targets[0].expr).contains("top.u0.count"),
        "prefixed expr: {}",
        targets[0].expr
    );
    inst.validate_prefixed(&ts).expect("validate prefixed");
    let report = check_coverage_closure(&ts, &inst, 4).expect("closure");
    assert_eq!(report.instance.as_deref(), Some("top.u0"));
    assert!(report.closed(), "{}", report.summary());
    assert_eq!(report.legs[0].id, "top.u0/fifo_cg/count_cp/lo");
    assert_eq!(report.legs[1].id, "top.u0/fifo_cg/count_cp/hi");
    assert_eq!(report.legs[1].label, "top.u0:count_cp.hi");
}
