//! Multi-bit fault injection + higher-order mutation
//! (2026-12-30): `FaultOptions::max_bits > 1` generates
//! simultaneous bit-subset faults (within and across
//! signals, one shared injection cycle/selector), and
//! `MutationOptions::order > 1` generates combinations of
//! first-order mutants at distinct sites. Differential:
//! census counts against independent combinatorics,
//! concrete simulation of the fault mask / mutant
//! combination, and campaign verdicts against exhaustive
//! concrete enumeration. Mutation controls: a pair fault
//! must flip both bits (not either single), a higher-order
//! mutant must carry both constituent rewrites, and
//! out-of-range widths/orders refuse by name.

use ratchet_formal::fault::{
    check_fault_campaign_with, generate_faults, generate_faults_unbounded, FaultKind, FaultOptions,
    FaultSiteKind,
};
use ratchet_formal::mutation::{
    check_mutation_score_with, generate_mutants, MutationOptions, MutationStatus,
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
/// dead_q is never read.
fn fault_fixture() -> TransitionSystem {
    let mut leaves = BTreeMap::new();
    leaves.insert("req".to_string(), bool_var("req"));
    leaves.insert("grant".to_string(), bool_var("grant_q"));
    leaves.insert("en".to_string(), bool_var("en"));
    leaves.insert("count".to_string(), Expr::bv_var("count", 3));
    TransitionSystem {
        name: "multi-bit-fixture".into(),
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

fn transient_state(max_bits: usize) -> FaultOptions {
    FaultOptions {
        kinds: vec![FaultKind::TransientStateFlip],
        sites: vec![FaultSiteKind::State],
        injection_cycles: vec![0],
        max_bits,
        ..Default::default()
    }
}

#[test]
fn multi_bit_generation_census_and_mask() {
    let ts = fault_fixture();
    // 6 state bit sites: singles 6, pairs 15, triples 20.
    let singles = generate_faults(&ts, &transient_state(1));
    assert_eq!(singles.len(), 6);
    assert!(singles.iter().all(|f| f.bit_sites.len() == 1));
    let pairs = generate_faults(&ts, &transient_state(2));
    assert_eq!(
        pairs.len(),
        6 + 15,
        "{:?}",
        pairs.iter().map(|f| &f.id).collect::<Vec<_>>()
    );
    // Single-bit census first, ids unchanged by widening.
    assert_eq!(
        pairs[..6].iter().map(|f| &f.id).collect::<Vec<_>>(),
        singles.iter().map(|f| &f.id).collect::<Vec<_>>()
    );
    let ids: BTreeSet<&str> = pairs.iter().map(|f| f.id.as_str()).collect();
    assert_eq!(ids.len(), pairs.len(), "duplicate multi-bit ids");
    assert!(pairs[6..]
        .iter()
        .all(|f| f.bit_sites.len() == 2 && f.id.contains('+')));
    // Across signals as well as within one.
    assert!(ids.contains("state:count[0]+state:grant_q[0]:transient-state-flip@0"));
    assert!(ids.contains("state:count[0]+state:count[2]:transient-state-flip@0"));
    let triples = generate_faults(&ts, &transient_state(3));
    assert_eq!(triples.len(), 6 + 15 + 20);
    // Cap bounds construction.
    let capped = generate_faults(
        &ts,
        &FaultOptions {
            max_faults: Some(8),
            ..transient_state(3)
        },
    );
    assert_eq!(capped.len(), 8);
    assert_eq!(
        capped.iter().map(|f| &f.id).collect::<Vec<_>>(),
        triples[..8].iter().map(|f| &f.id).collect::<Vec<_>>()
    );

    // Concrete mask semantics: flipping count bits 0+2 at
    // cycle 0 (en=0) makes next count 0b101 = 5, neither
    // single flip's 1 or 4.
    let next_count = |id: &str| -> u128 {
        let fault = pairs.iter().find(|f| f.id == id).unwrap();
        let state = fault.ts.initial_state();
        let inputs: BTreeMap<String, u128> =
            [("req".into(), 0), ("en".into(), 0)].into_iter().collect();
        let (_env, next, _out, legal, _viol) = fault.ts.eval_tick(&state, &inputs);
        assert!(legal);
        next["count"]
    };
    assert_eq!(next_count("state:count[0]:transient-state-flip@0"), 1);
    assert_eq!(next_count("state:count[2]:transient-state-flip@0"), 4);
    assert_eq!(
        next_count("state:count[0]+state:count[2]:transient-state-flip@0"),
        5,
        "pair fault must flip both bits"
    );

    // Permanent multi-bit stuck-at-one across signals:
    // count bit 0 and grant_q forced in init.
    let stuck = generate_faults(
        &ts,
        &FaultOptions {
            kinds: vec![FaultKind::PermanentStateStuckAtOne],
            sites: vec![FaultSiteKind::State],
            max_bits: 2,
            ..Default::default()
        },
    );
    let fault = stuck
        .iter()
        .find(|f| f.id == "state:count[0]+state:grant_q[0]:permanent-state-stuck-at-one")
        .unwrap();
    let init = fault.ts.initial_state();
    assert_eq!(init["count"] & 1, 1);
    assert_eq!(init["grant_q"], 1);

    // Unbounded route: one shared any-cycle selector for
    // the whole subset, never one selector per bit.
    let unbounded = generate_faults_unbounded(&ts, &transient_state(2));
    // injection_cycles named, so fixed-cycle ids; clear it
    // for the any-cycle form.
    let mut any_opts = transient_state(2);
    any_opts.injection_cycles = vec![];
    let any = generate_faults_unbounded(&ts, &any_opts);
    assert_eq!(any.len(), unbounded.len());
    let pair = any
        .iter()
        .find(|f| f.id == "state:count[0]+state:count[2]:transient-state-flip@any")
        .unwrap();
    assert_eq!(
        pair.ts
            .inputs
            .iter()
            .filter(|v| v.name.starts_with("__fault_inject"))
            .count(),
        1,
        "multi-bit transient must share one injection selector"
    );
    assert_eq!(
        pair.ts
            .state
            .iter()
            .filter(|v| v.name.starts_with("__fault_fired"))
            .count(),
        1
    );
}

/// Concrete classification oracle over every req/en
/// sequence (resp + bound correctness, count>3 detection).
fn concrete_fault_status(
    golden: &TransitionSystem,
    faulty: &TransitionSystem,
    depth: usize,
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
                let (env, next, outputs, legal, _v) = ts.eval_tick(&state, &inputs[t]);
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
        let mut trace_violated = false;
        let mut trace_detected = false;
        for t in 0..depth {
            let leaves = &fault[t].1;
            if leaves["count"] > 3 {
                trace_detected = true;
            }
            if t + 1 < depth && leaves["req"] == 1 && fault[t + 1].1["grant"] == 0 {
                trace_violated = true;
            }
        }
        violated |= trace_violated;
        detected |= trace_detected;
        if trace_violated && !trace_detected {
            silent = true;
        }
        for t in 0..=depth {
            for (name, v) in &gold[t].0 {
                if fault[t].0.get(name) != Some(v) {
                    diverged = true;
                }
            }
            if t < depth && (gold[t].1 != fault[t].1 || gold[t].2 != fault[t].2) {
                diverged = true;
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
fn multi_bit_campaign_matches_concrete_enumeration() {
    if !solver_gate("multi_bit_campaign_matches_concrete_enumeration") {
        return;
    }
    let ts = fault_fixture();
    let depth = 3;
    let cfg = SolverConfig::from_env().unwrap();
    let options = transient_state(2);
    let report =
        check_fault_campaign_with(&ts, &correctness(), &detection(), depth, &options, &cfg)
            .unwrap();
    assert_eq!(report.generated, 21);
    assert_eq!(report.legs.len(), 21);
    assert_eq!(report.unknown(), 0, "{}", report.render());
    assert_eq!(report.refused(), 0, "{}", report.render());
    let faults = generate_faults(&ts, &options);
    for (leg, fault) in report.legs.iter().zip(faults.iter()) {
        assert_eq!(leg.id, fault.id);
        assert_eq!(leg.bit_sites, fault.bit_sites);
        assert_eq!(
            leg.status.name(),
            concrete_fault_status(&ts, &fault.ts, depth),
            "{}",
            leg.id
        );
    }
    // Pair classes exercised: dead pair masked, a count
    // pair detected by the bound detector.
    let dead = report
        .legs
        .iter()
        .find(|l| l.id == "state:dead_q[0]+state:dead_q[1]:transient-state-flip@0")
        .unwrap();
    assert_eq!(dead.status.name(), "masked");
    assert!(report.detected() > 0, "{}", report.render());
    // Out-of-range width refuses by name.
    let err = check_fault_campaign_with(
        &ts,
        &correctness(),
        &detection(),
        depth,
        &transient_state(5),
        &cfg,
    )
    .unwrap_err();
    assert!(err.contains("max_bits 5"), "{err}");
    let err = check_fault_campaign_with(
        &ts,
        &correctness(),
        &detection(),
        depth,
        &transient_state(0),
        &cfg,
    )
    .unwrap_err();
    assert!(err.contains("max_bits 0"), "{err}");
}

fn int_var(n: &str) -> Expr {
    Expr::int_var(n)
}
fn eq1(n: &str) -> Expr {
    Expr::eq(int_var(n), Expr::int(1))
}

/// grant_q registers req; count increments while en; dead
/// and inv are unobserved internal logic.
fn mutation_fixture() -> TransitionSystem {
    let mut leaves = BTreeMap::new();
    leaves.insert("req".to_string(), eq1("req"));
    leaves.insert("grant".to_string(), eq1("grant_q"));
    leaves.insert("en".to_string(), eq1("en"));
    leaves.insert("count".to_string(), int_var("count"));
    TransitionSystem {
        name: "higher-order-fixture".into(),
        state: vec![
            Var {
                name: "count".into(),
                sort: Sort::Int,
            },
            Var {
                name: "grant_q".into(),
                sort: Sort::Int,
            },
        ],
        inputs: ["req", "en"]
            .iter()
            .map(|n| Var {
                name: n.to_string(),
                sort: Sort::Int,
            })
            .collect(),
        init: vec![
            ("count".into(), Expr::int(0)),
            ("grant_q".into(), Expr::int(0)),
        ],
        step: vec![
            Assign {
                target: "inc".into(),
                sort: Sort::Int,
                expr: Expr::ite(eq1("en"), Expr::int(1), Expr::int(0)),
            },
            Assign {
                target: "dead".into(),
                sort: Sort::Int,
                expr: Expr::add(int_var("count"), Expr::int(0)),
            },
            Assign {
                target: "inv".into(),
                sort: Sort::Bool,
                expr: Expr::not(eq1("en")),
            },
        ],
        constraints: vec![],
        next_state: vec![
            ("count".into(), Expr::add(int_var("count"), int_var("inc"))),
            ("grant_q".into(), int_var("req")),
        ],
        post_commit: vec![],
        outputs: vec![
            ("count_out".into(), int_var("count")),
            ("grant_out".into(), int_var("grant_q")),
        ],
        leaves,
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    }
}

fn strong_props() -> Vec<NamedProp> {
    ratchet::sva! {
        census(req, grant, en, count);
        resp: assert property (@(posedge clk) req |=> grant);
        step: assert property (@(posedge clk) en |-> ##1 count == $past(count) + 1);
        nonneg: assert property (@(posedge clk) count >= 0);
    }
}

#[test]
fn higher_order_generation_census_and_combination() {
    let ts = mutation_fixture();
    let first = generate_mutants(&ts, &MutationOptions::default());
    assert!(first
        .iter()
        .all(|m| m.order == 1 && m.constituents == vec![m.id.clone()]));
    // Independent census: pairs at distinct sites.
    let mut expected_pairs = 0usize;
    for i in 0..first.len() {
        for j in i + 1..first.len() {
            if (first[i].site, &first[i].site_name) != (first[j].site, &first[j].site_name) {
                expected_pairs += 1;
            }
        }
    }
    let pairs = generate_mutants(
        &ts,
        &MutationOptions {
            order: 2,
            ..Default::default()
        },
    );
    assert_eq!(pairs.len(), expected_pairs);
    assert!(pairs
        .iter()
        .all(|m| m.order == 2 && m.constituents.len() == 2));
    let ids: BTreeSet<&str> = pairs.iter().map(|m| m.id.as_str()).collect();
    assert_eq!(ids.len(), pairs.len(), "duplicate higher-order ids");
    // No same-site pair: constituent site prefixes differ.
    let first_by_id: BTreeMap<&str, _> = first.iter().map(|m| (m.id.as_str(), m)).collect();
    for m in &pairs {
        let a = first_by_id[m.constituents[0].as_str()];
        let b = first_by_id[m.constituents[1].as_str()];
        assert_ne!((a.site, &a.site_name), (b.site, &b.site_name), "{}", m.id);
        assert_ne!(format!("{:?}", m.ts), format!("{:?}", ts), "{}", m.id);
    }
    // Combination semantics: a pair carries BOTH site
    // rewrites (each constituent's mutated expression at
    // its site), not just one.
    let pair = &pairs[0];
    for cid in &pair.constituents {
        let constituent = first_by_id[cid.as_str()];
        let site_expr = |sys: &TransitionSystem| -> String {
            match constituent.site {
                ratchet_formal::mutation::MutationSiteKind::Init => format!(
                    "{:?}",
                    sys.init.iter().find(|(n, _)| n == &constituent.site_name)
                ),
                ratchet_formal::mutation::MutationSiteKind::Step => format!(
                    "{:?}",
                    sys.step
                        .iter()
                        .find(|a| a.target == constituent.site_name)
                        .map(|a| &a.expr)
                ),
                ratchet_formal::mutation::MutationSiteKind::NextState => format!(
                    "{:?}",
                    sys.next_state
                        .iter()
                        .find(|(n, _)| n == &constituent.site_name)
                ),
                ratchet_formal::mutation::MutationSiteKind::Output => format!(
                    "{:?}",
                    sys.outputs
                        .iter()
                        .find(|(n, _)| n == &constituent.site_name)
                ),
            }
        };
        assert_eq!(
            site_expr(&pair.ts),
            site_expr(&constituent.ts),
            "constituent {cid} rewrite missing from {}",
            pair.id
        );
        assert_ne!(site_expr(&pair.ts), site_expr(&ts), "{cid}");
    }
    // Cap bounds construction; order 3 also generates.
    let capped = generate_mutants(
        &ts,
        &MutationOptions {
            order: 3,
            max_mutants: Some(7),
            ..Default::default()
        },
    );
    assert_eq!(capped.len(), 7);
    assert!(capped
        .iter()
        .all(|m| m.order == 3 && m.constituents.len() == 3));
}

/// Concrete kill oracle: resp / step / nonneg over every
/// req/en sequence.
fn concrete_killed(ts: &TransitionSystem, depth: usize) -> bool {
    for seq in 0..(1u32 << (2 * depth)) {
        let mut state = ts.initial_state();
        let mut rows: Vec<BTreeMap<String, u128>> = Vec::new();
        for t in 0..depth {
            let inputs: BTreeMap<String, u128> = [
                ("req".to_string(), ((seq >> (2 * t)) & 1) as u128),
                ("en".to_string(), ((seq >> (2 * t + 1)) & 1) as u128),
            ]
            .into_iter()
            .collect();
            let (env, next, _out, legal, _v) = ts.eval_tick(&state, &inputs);
            assert!(legal);
            rows.push(
                ts.leaves
                    .iter()
                    .map(|(n, e)| (n.clone(), e.eval(&env)))
                    .collect(),
            );
            state = next;
        }
        for t in 0..depth {
            if rows[t]["count"] as i128 >= (1i128 << 63) {
                return true; // nonneg violated (wrapped negative)
            }
            if t + 1 < depth {
                if rows[t]["req"] == 1 && rows[t + 1]["grant"] == 0 {
                    return true;
                }
                if rows[t]["en"] == 1 && rows[t + 1]["count"] != rows[t]["count"].wrapping_add(1) {
                    return true;
                }
            }
        }
    }
    false
}

#[test]
fn higher_order_campaign_matches_concrete_enumeration() {
    if !solver_gate("higher_order_campaign_matches_concrete_enumeration") {
        return;
    }
    let ts = mutation_fixture();
    let depth = 3;
    let cfg = SolverConfig::from_env().unwrap();
    let options = MutationOptions {
        order: 2,
        max_mutants: Some(16),
        ..Default::default()
    };
    let report = check_mutation_score_with(&ts, &strong_props(), depth, &options, &cfg).unwrap();
    assert!(report.generated > 16, "{}", report.summary());
    assert!(report.truncated);
    assert_eq!(report.legs.len(), 16);
    assert_eq!(report.unknown(), 0, "{}", report.render());
    assert_eq!(report.refused(), 0, "{}", report.render());
    let mutants = generate_mutants(&ts, &options);
    for (leg, mutant) in report.legs.iter().zip(mutants.iter()) {
        assert_eq!(leg.id, mutant.id);
        assert_eq!(leg.order, 2);
        assert_eq!(leg.constituents, mutant.constituents);
        let killed = concrete_killed(&mutant.ts, depth);
        assert_eq!(
            matches!(leg.status, MutationStatus::Killed { .. }),
            killed,
            "{} status {:?}",
            leg.id,
            leg.status
        );
    }
    // Out-of-range order refuses by name.
    for order in [0usize, 4] {
        let err = check_mutation_score_with(
            &ts,
            &strong_props(),
            depth,
            &MutationOptions {
                order,
                ..Default::default()
            },
            &cfg,
        )
        .unwrap_err();
        assert!(err.contains(&format!("order {order}")), "{err}");
    }
}
