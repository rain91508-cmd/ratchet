//! Formal fault injection (2026-12-28): transient
//! bit-flip / permanent stuck-at faults over state and
//! input bits, classified masked / tolerated / detected /
//! silent-corruption against correctness + detection
//! criteria. Differential: exhaustive concrete input
//! enumeration over every fault vs the SMT classification.
//! Mutations of the campaign itself: dropping the detector
//! turns detected faults silent; a baseline that violates
//! correctness or fires detection refuses by name.

use ratchet_formal::fault::{
    check_fault_campaign_with, fault_exclusions, generate_faults, FaultKind, FaultOptions,
    FaultSiteKind, FaultStatus,
};
use ratchet_formal::prop::NamedProp;
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::solver::SolverConfig;
use ratchet_formal::solver_gate;
use ratchet_formal::ts::{Assign, TransitionSystem, Var};
use std::collections::{BTreeMap, BTreeSet};

fn bool_var(n: &str) -> Expr {
    Expr::bool_var(n)
}

/// count (BV3) increments while en; grant_q registers req;
/// dead_q is written constant zero and never read (its
/// transient flips are the masked class); shadow is Int
/// state with no bit census (the excluded class).
fn fixture() -> TransitionSystem {
    let mut leaves = BTreeMap::new();
    leaves.insert("req".to_string(), bool_var("req"));
    leaves.insert("grant".to_string(), bool_var("grant_q"));
    leaves.insert("en".to_string(), bool_var("en"));
    leaves.insert("count".to_string(), Expr::bv_var("count", 3));
    TransitionSystem {
        name: "fault-fixture".into(),
        state: vec![
            Var {
                name: "count".into(),
                sort: Sort::Bv(3),
            },
            Var {
                name: "grant_q".into(),
                sort: Sort::Bool,
            },
            Var {
                name: "dead_q".into(),
                sort: Sort::Bv(2),
            },
            Var {
                name: "shadow".into(),
                sort: Sort::Int,
            },
        ],
        inputs: ["req", "en"]
            .iter()
            .map(|n| Var {
                name: n.to_string(),
                sort: Sort::Bool,
            })
            .collect(),
        init: vec![
            ("count".into(), Expr::bv(0, 3)),
            ("grant_q".into(), Expr::Bool(false)),
            ("dead_q".into(), Expr::bv(0, 2)),
            ("shadow".into(), Expr::int(0)),
        ],
        step: vec![Assign {
            target: "inc".into(),
            sort: Sort::Bv(3),
            expr: Expr::ite(bool_var("en"), Expr::bv(1, 3), Expr::bv(0, 3)),
        }],
        constraints: vec![],
        next_state: vec![
            (
                "count".into(),
                Expr::add(Expr::bv_var("count", 3), Expr::bv_var("inc", 3)),
            ),
            ("grant_q".into(), bool_var("req")),
            ("dead_q".into(), Expr::bv(0, 2)),
            ("shadow".into(), Expr::int_var("shadow")),
        ],
        post_commit: vec![],
        outputs: vec![
            ("count_out".into(), Expr::bv_var("count", 3)),
            ("grant_out".into(), bool_var("grant_q")),
        ],
        leaves,
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    }
}

fn correctness() -> Vec<NamedProp> {
    ratchet::sva! {
        census(req, grant, en, count);
        resp: assert property (@(posedge clk) req |=> grant);
        bound: assert property (@(posedge clk) count <= 7);
    }
}

fn detection() -> Vec<NamedProp> {
    ratchet::sva! {
        census(req, grant, en, count);
        over: assert property (@(posedge clk) count > 3);
    }
}

fn campaign_options() -> FaultOptions {
    FaultOptions {
        injection_cycles: vec![0, 1],
        ..Default::default()
    }
}

#[test]
fn fault_generation_shapes() {
    let ts = fixture();
    let faults = generate_faults(&ts, &campaign_options());
    assert!(!faults.is_empty());
    let ids: Vec<&str> = faults.iter().map(|f| f.id.as_str()).collect();
    let unique: BTreeSet<&str> = ids.iter().copied().collect();
    assert_eq!(ids.len(), unique.len(), "duplicate fault ids: {ids:?}");
    let again = generate_faults(&ts, &campaign_options());
    assert_eq!(ids, again.iter().map(|f| f.id.as_str()).collect::<Vec<_>>());
    // Every fault model and site class fires.
    let kinds: BTreeSet<FaultKind> = faults.iter().map(|f| f.kind).collect();
    for kind in FaultKind::all() {
        assert!(
            kinds.contains(&kind),
            "kind {} never generated",
            kind.name()
        );
    }
    // Per-bit census: count has 3 bits, grant_q 1, dead_q 2.
    let count_bits: BTreeSet<u32> = faults
        .iter()
        .filter(|f| f.site_name == "count" && f.kind == FaultKind::TransientStateFlip)
        .map(|f| f.bit)
        .collect();
    assert_eq!(count_bits, [0, 1, 2].into_iter().collect());
    // Transient faults carry their cycle; permanent do not.
    for f in &faults {
        assert_eq!(f.cycle.is_some(), f.kind.is_transient(), "{}", f.id);
        assert_ne!(format!("{:?}", f.ts), format!("{:?}", ts), "{}", f.id);
    }
    // Int state is excluded by name, never a fault site.
    let excluded = fault_exclusions(&ts);
    assert_eq!(excluded.len(), 1, "{excluded:?}");
    assert_eq!(excluded[0].site_name, "shadow");
    assert!(excluded[0].reason.contains("Int"), "{excluded:?}");
    assert!(faults.iter().all(|f| f.site_name != "shadow"));
    // Kind / site filters and the cap.
    let flips = generate_faults(
        &ts,
        &FaultOptions {
            kinds: vec![FaultKind::TransientStateFlip],
            sites: vec![FaultSiteKind::State],
            injection_cycles: vec![2],
            ..Default::default()
        },
    );
    assert!(flips
        .iter()
        .all(|f| f.kind == FaultKind::TransientStateFlip && f.cycle == Some(2)));
    // (3 + 1 + 2) state bits at one cycle.
    assert_eq!(flips.len(), 6);
    let capped = generate_faults(
        &ts,
        &FaultOptions {
            max_faults: Some(3),
            ..campaign_options()
        },
    );
    assert_eq!(capped.len(), 3);
}

/// Concrete classification oracle: enumerate every req/en
/// sequence, simulate golden and faulty, and derive the
/// existential classification the SMT queries encode.
fn concrete_status(
    golden: &TransitionSystem,
    faulty: &TransitionSystem,
    depth: usize,
    with_detection: bool,
) -> &'static str {
    let mut silent = false;
    let mut violated = false;
    let mut detected = false;
    let mut diverged = false;
    for seq in 0..(1u32 << (2 * depth)) {
        let inputs: Vec<BTreeMap<String, u128>> = (0..depth)
            .map(|t| {
                [
                    ("req".to_string(), ((seq >> (2 * t)) & 1) as u128),
                    ("en".to_string(), ((seq >> (2 * t + 1)) & 1) as u128),
                ]
                .into_iter()
                .collect()
            })
            .collect();
        let run = |ts: &TransitionSystem| {
            let mut state = ts.initial_state();
            let mut rows = Vec::new();
            for t in 0..depth {
                let (env, next, outputs, legal, _violated) = ts.eval_tick(&state, &inputs[t]);
                assert!(legal);
                let leaves: BTreeMap<String, u128> = ts
                    .leaves
                    .iter()
                    .map(|(n, e)| (n.clone(), e.eval(&env)))
                    .collect();
                rows.push((state.clone(), leaves, outputs));
                state = next;
            }
            rows.push((state, BTreeMap::new(), BTreeMap::new()));
            rows
        };
        let gold = run(golden);
        let fault = run(faulty);
        // Correctness: req[t] -> grant[t+1]; count <= 7.
        let mut viol = false;
        let mut det = false;
        for t in 0..depth {
            if t + 1 < depth && fault[t].1["req"] != 0 && fault[t + 1].1["grant"] == 0 {
                viol = true;
            }
            if fault[t].1["count"] > 7 {
                viol = true;
            }
            if with_detection && fault[t].1["count"] > 3 {
                det = true;
            }
        }
        if viol && !det {
            silent = true;
        }
        violated |= viol;
        detected |= det;
        for t in 0..=depth {
            for v in &golden.state {
                if gold[t].0[&v.name] != fault[t].0[&v.name] {
                    diverged = true;
                }
            }
            if t < depth {
                if gold[t].1 != fault[t].1 || gold[t].2 != fault[t].2 {
                    diverged = true;
                }
            }
        }
    }
    if silent {
        "silent-corruption"
    } else if violated || detected {
        "detected"
    } else if diverged {
        "tolerated"
    } else {
        "masked"
    }
}

#[test]
fn fault_campaign_matches_concrete_enumeration() {
    if !solver_gate("fault_campaign_matches_concrete_enumeration") {
        return;
    }
    let ts = fixture();
    let depth = 4;
    let cfg = SolverConfig::from_env().unwrap();
    for with_detection in [true, false] {
        let det = if with_detection { detection() } else { vec![] };
        let report =
            check_fault_campaign_with(&ts, &correctness(), &det, depth, &campaign_options(), &cfg)
                .unwrap();
        assert_eq!(report.unknown(), 0, "{}", report.render());
        assert_eq!(report.refused(), 0, "{}", report.render());
        assert_eq!(report.excluded.len(), 1);
        let faults = generate_faults(&ts, &campaign_options());
        assert_eq!(report.legs.len(), faults.len());
        for (leg, fault) in report.legs.iter().zip(faults.iter()) {
            assert_eq!(leg.id, fault.id);
            let expected = concrete_status(&ts, &fault.ts, depth, with_detection);
            assert_eq!(
                leg.status.name(),
                expected,
                "{} (detection={with_detection})",
                leg.id
            );
        }
        // Every classification class is exercised.
        assert!(report.masked() > 0, "{}", report.render());
        assert!(report.tolerated() > 0, "{}", report.render());
        assert!(report.silent() > 0, "{}", report.render());
        if with_detection {
            assert!(report.detected() > 0, "{}", report.render());
            // The count high-bit flip is caught by the
            // bound detector, contained.
            let leg = report
                .legs
                .iter()
                .find(|l| l.id == "state:count[2]:transient-state-flip@0")
                .unwrap();
            assert!(
                matches!(leg.status, FaultStatus::Detected { .. }),
                "{leg:?}"
            );
            // Grant flip breaks resp with no detector
            // firing: silent, witness named.
            let leg = report
                .legs
                .iter()
                .find(|l| l.id == "state:grant_q[0]:transient-state-flip@1")
                .unwrap();
            match &leg.status {
                FaultStatus::SilentCorruption { by, attempt } => {
                    assert_eq!(by.as_deref(), Some("resp"));
                    assert!(attempt.is_some());
                }
                other => panic!("grant flip classified {other:?}"),
            }
            // Dead-register flip is masked.
            let leg = report
                .legs
                .iter()
                .find(|l| l.id == "state:dead_q[0]:transient-state-flip@0")
                .unwrap();
            assert_eq!(leg.status, FaultStatus::Masked);
        } else {
            // Without a detector nothing is detected, and
            // the count high-bit flip is merely tolerated
            // (correctness bound is the BV width).
            assert_eq!(report.detected(), 0, "{}", report.render());
            let leg = report
                .legs
                .iter()
                .find(|l| l.id == "state:count[2]:transient-state-flip@0")
                .unwrap();
            assert_eq!(leg.status, FaultStatus::Tolerated);
        }
        let coverage = report.coverage().unwrap();
        assert!((0.0..=1.0).contains(&coverage));
    }
}

#[test]
fn fault_campaign_refusals() {
    if !solver_gate("fault_campaign_refusals") {
        return;
    }
    let ts = fixture();
    let cfg = SolverConfig::from_env().unwrap();
    // Baseline violates correctness (count reaches 3).
    let tight = ratchet::sva! {
        census(req, grant, en, count);
        bound: assert property (@(posedge clk) count <= 2);
    };
    let err =
        check_fault_campaign_with(&ts, &tight, &[], 4, &campaign_options(), &cfg).unwrap_err();
    assert!(err.contains("baseline"), "{err}");
    // Detection fires unfaulted (count reaches 3 > 2).
    let eager = ratchet::sva! {
        census(req, grant, en, count);
        over: assert property (@(posedge clk) count > 2);
    };
    let err = check_fault_campaign_with(&ts, &correctness(), &eager, 4, &campaign_options(), &cfg)
        .unwrap_err();
    assert!(err.contains("detection already fires"), "{err}");
    // No correctness criterion.
    let err = check_fault_campaign_with(&ts, &[], &detection(), 4, &campaign_options(), &cfg)
        .unwrap_err();
    assert!(err.contains("no correctness criterion"), "{err}");
    // Injection cycle outside the depth; depth 0.
    let err = check_fault_campaign_with(
        &ts,
        &correctness(),
        &[],
        4,
        &FaultOptions {
            injection_cycles: vec![4],
            ..Default::default()
        },
        &cfg,
    )
    .unwrap_err();
    assert!(err.contains("injection cycle 4"), "{err}");
    let err = check_fault_campaign_with(&ts, &correctness(), &[], 0, &campaign_options(), &cfg)
        .unwrap_err();
    assert!(err.contains("depth 0"), "{err}");
    // Liveness correctness refuses by name.
    let live = ratchet::sva! {
        census(req, grant, en, count);
        eventually_grant: assert property (@(posedge clk) s_eventually grant);
    };
    let err = check_fault_campaign_with(&ts, &live, &[], 4, &campaign_options(), &cfg).unwrap_err();
    assert!(err.contains("liveness"), "{err}");
}
