//! Counterexample minimization: delta-debug cycle removal
//! + input simplification preserving violation identity
//! and legality, differential replay, mutation controls
//! (identity switch, illegal shortcut, dropped increment),
//! solver-witness shrink.

use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::ts::{TransitionSystem, Var};
use ratchet_formal::{solver_gate, CexMinimizeOptions};
use std::collections::BTreeMap;

/// Counter with a junk `noise` input the design ignores:
/// count increments while `inc`, obligation at count == 3.
fn noisy_counter_ts() -> TransitionSystem {
    let count = Expr::bv_var("count", 8);
    TransitionSystem {
        name: "counter".into(),
        state: vec![Var { name: "count".into(), sort: Sort::Bv(8) }],
        inputs: vec![
            Var { name: "inc".into(), sort: Sort::Bool },
            Var { name: "noise".into(), sort: Sort::Bv(8) },
        ],
        init: vec![("count".into(), Expr::bv(0, 8))],
        next_state: vec![(
            "count".into(),
            Expr::ite(
                Expr::bool_var("inc"),
                Expr::add(count.clone(), Expr::bv(1, 8)),
                count.clone(),
            ),
        )],
        obligations: vec![(
            "count_limit".into(),
            Expr::eq(count, Expr::bv(3, 8)),
        )],
        ..Default::default()
    }
}

fn bad3() -> Expr {
    Expr::eq(Expr::bv_var("count", 8), Expr::bv(3, 8))
}

/// Padded witness: idle cycles, junk noise, increments at
/// 2, 5, 6, violation at cycle 7, junk after.
fn padded_model() -> (BTreeMap<String, u128>, usize) {
    let depth = 12;
    let mut m = BTreeMap::new();
    for t in 0..depth {
        m.insert(format!("inc@{t}"), u128::from(matches!(t, 2 | 5 | 6 | 9)));
        m.insert(format!("noise@{t}"), 0xA5u128 ^ (t as u128 * 37));
    }
    (m, depth)
}

#[test]
fn minimize_padded_witness_to_1_minimal() {
    let ts = noisy_counter_ts();
    let (model, depth) = padded_model();
    let orig = ts.counterexample_trace(&model, depth, Some(&bad3()));
    assert_eq!(orig.violation_cycle, Some(7));

    let min = ts.minimize_counterexample(&model, depth, Some(&bad3()));
    assert!(min.complete);
    assert_eq!(min.original_depth, 12);
    assert_eq!(min.original_violation_cycle, 7);
    assert_eq!(min.depth, 4, "inc,inc,inc,violation tick");
    assert_eq!(min.trace.violation_cycle, Some(3));
    assert_eq!(min.removed_cycles, 8);
    assert!(min.input_simplifications > 0);
    assert!(!min.initial_state_replaced);
    // Junk simplified away; only the three increments left.
    for t in 0..4 {
        assert_eq!(min.trace.value("counter.inputs.noise", t), Some(0), "noise@{t}");
        assert_eq!(
            min.trace.value("counter.inputs.inc", t),
            Some(u128::from(t < 3)),
            "inc@{t}"
        );
    }
    assert_eq!(min.trace.violated[3], vec!["count_limit".to_string()]);
    assert!(min.trace.legal.iter().all(|&l| l));
    // Differential: minimized model replays exactly.
    assert!(ts
        .counterexample_replay_mismatches(&min.model, &min.trace)
        .is_empty());

    // 1-minimality, brute force: removing any single cycle
    // or zeroing any remaining increment kills the
    // violation (mutation controls).
    for drop in 0..min.depth {
        let mut m = BTreeMap::new();
        let mut w = 0;
        for t in 0..min.depth {
            if t == drop {
                continue;
            }
            m.insert(format!("inc@{w}"), min.model[&format!("inc@{t}")]);
            m.insert(format!("noise@{w}"), 0);
            w += 1;
        }
        let tr = ts.counterexample_trace(&m, w, Some(&bad3()));
        assert_eq!(tr.violation_cycle, None, "dropping cycle {drop} must kill it");
    }
    for t in 0..3 {
        let mut m = min.model.clone();
        m.insert(format!("inc@{t}"), 0);
        let tr = ts.counterexample_trace(&m, min.depth, Some(&bad3()));
        assert_eq!(tr.violation_cycle, None, "zeroing inc@{t} must kill it");
    }

    // Idempotent: minimizing the minimized witness is a
    // no-op in shape.
    let again = ts.minimize_counterexample(&min.model, min.depth, Some(&bad3()));
    assert_eq!(again.depth, min.depth);
    assert_eq!(again.trace.violation_cycle, Some(3));
    assert_eq!(again.accepted_reductions, 0);
}

#[test]
fn minimize_preserves_obligation_identity() {
    // s counts p, t counts q. A fires at s==1, B at t==2.
    // Original fires B; a shrink that kept only p would
    // fire A instead and must be rejected.
    let s = Expr::bv_var("s", 8);
    let t = Expr::bv_var("t", 8);
    let inc = |v: Expr, en: &str| {
        Expr::ite(Expr::bool_var(en), Expr::add(v.clone(), Expr::bv(1, 8)), v)
    };
    let ts = TransitionSystem {
        name: "dual".into(),
        state: vec![
            Var { name: "s".into(), sort: Sort::Bv(8) },
            Var { name: "t".into(), sort: Sort::Bv(8) },
        ],
        inputs: vec![
            Var { name: "p".into(), sort: Sort::Bool },
            Var { name: "q".into(), sort: Sort::Bool },
        ],
        init: vec![("s".into(), Expr::bv(0, 8)), ("t".into(), Expr::bv(0, 8))],
        next_state: vec![("s".into(), inc(s.clone(), "p")), ("t".into(), inc(t.clone(), "q"))],
        obligations: vec![
            ("a_limit".into(), Expr::eq(s, Expr::bv(1, 8))),
            ("b_limit".into(), Expr::eq(t, Expr::bv(2, 8))),
        ],
        ..Default::default()
    };
    // q, q, p, p: B fires at cycle 2 (t==2, s==0).
    let mut model = BTreeMap::new();
    for (cyc, (p, q)) in [(0, 1), (0, 1), (1, 0), (1, 0)].iter().enumerate() {
        model.insert(format!("p@{cyc}"), *p as u128);
        model.insert(format!("q@{cyc}"), *q as u128);
    }
    let min = ts.minimize_counterexample(&model, 4, None);
    assert_eq!(min.trace.violation_cycle, Some(2));
    assert_eq!(min.trace.violated[2], vec!["b_limit".to_string()]);
    assert_eq!(min.depth, 3);
    // The p-only shortcut really would fire A (mutation
    // control proving the identity check is load-bearing).
    let mut shortcut = BTreeMap::new();
    shortcut.insert("p@0".to_string(), 1u128);
    shortcut.insert("q@0".to_string(), 0u128);
    let tr = ts.counterexample_trace(&shortcut, 2, None);
    assert_eq!(tr.violated[1], vec!["a_limit".to_string()]);
}

#[test]
fn minimize_preserves_legality() {
    // inc is illegal at count==1; bypass is the legal way
    // through. Removing the bypass cycle still reaches
    // count==3 but through an illegal tick: rejected.
    let count = Expr::bv_var("count", 8);
    let step = Expr::or(vec![Expr::bool_var("inc"), Expr::bool_var("bypass")]);
    let ts = TransitionSystem {
        name: "legal".into(),
        state: vec![Var { name: "count".into(), sort: Sort::Bv(8) }],
        inputs: vec![
            Var { name: "inc".into(), sort: Sort::Bool },
            Var { name: "bypass".into(), sort: Sort::Bool },
        ],
        init: vec![("count".into(), Expr::bv(0, 8))],
        constraints: vec![Expr::not(Expr::and(vec![
            Expr::bool_var("inc"),
            Expr::eq(count.clone(), Expr::bv(1, 8)),
        ]))],
        next_state: vec![(
            "count".into(),
            Expr::ite(step, Expr::add(count.clone(), Expr::bv(1, 8)), count.clone()),
        )],
        obligations: vec![("count_limit".into(), Expr::eq(count, Expr::bv(3, 8)))],
        ..Default::default()
    };
    // inc (0->1), bypass (1->2), inc (2->3), violation@3,
    // with an idle cycle up front to remove.
    let mut model = BTreeMap::new();
    for (cyc, (inc, by)) in [(0, 0), (1, 0), (0, 1), (1, 0), (0, 0)].iter().enumerate() {
        model.insert(format!("inc@{cyc}"), *inc as u128);
        model.insert(format!("bypass@{cyc}"), *by as u128);
    }
    let min = ts.minimize_counterexample(&model, 5, Some(&bad3()));
    assert_eq!(min.depth, 4);
    assert_eq!(min.trace.violation_cycle, Some(3));
    assert!(min.trace.legal.iter().all(|&l| l), "legal prefix preserved");
    assert_eq!(min.trace.value("legal.inputs.bypass", 1), Some(1));
    // Mutation control: the illegal shortcut does fire bad.
    let mut shortcut = BTreeMap::new();
    for (cyc, inc) in [1u128, 1, 1, 0].iter().enumerate() {
        shortcut.insert(format!("inc@{cyc}"), *inc);
        shortcut.insert(format!("bypass@{cyc}"), 0);
    }
    let tr = ts.counterexample_trace(&shortcut, 4, Some(&bad3()));
    assert_eq!(tr.violation_cycle, Some(3));
    assert!(!tr.legal[1], "shortcut tick is illegal");
}

#[test]
fn minimize_encoded_init_replacement_and_options() {
    // Induction-style witness: arbitrary count@0, flag set
    // by input. Encoded init also violates, so the initial
    // state is replaced wholesale (reachable witness).
    let flag = Expr::bv_var("flag", 1);
    let ts = TransitionSystem {
        name: "flaggy".into(),
        state: vec![
            Var { name: "count".into(), sort: Sort::Bv(8) },
            Var { name: "flag".into(), sort: Sort::Bv(1) },
        ],
        inputs: vec![Var { name: "set".into(), sort: Sort::Bool }],
        init: vec![("count".into(), Expr::bv(0, 8)), ("flag".into(), Expr::bv(0, 1))],
        next_state: vec![
            ("count".into(), Expr::bv_var("count", 8)),
            (
                "flag".into(),
                Expr::ite(Expr::bool_var("set"), Expr::bv(1, 1), flag.clone()),
            ),
        ],
        obligations: vec![("flag_set".into(), Expr::eq(flag, Expr::bv(1, 1)))],
        ..Default::default()
    };
    let mut model = BTreeMap::new();
    model.insert("count@0".to_string(), 99u128);
    model.insert("flag@0".to_string(), 0u128);
    model.insert("set@0".to_string(), 1u128);
    model.insert("set@1".to_string(), 0u128);
    let min = ts.minimize_counterexample(&model, 2, None);
    assert!(min.initial_state_replaced);
    assert_eq!(min.model["count@0"], 0);
    assert_eq!(min.trace.violation_cycle, Some(1));

    // Options off: no cycle removal keeps the padded shape
    // (suffix truncation still applies); no simplification
    // keeps the junk.
    let ts = noisy_counter_ts();
    let (model, depth) = padded_model();
    let no_remove = ts.minimize_counterexample_with_options(
        &model,
        depth,
        Some(&bad3()),
        CexMinimizeOptions { remove_cycles: false, ..Default::default() },
    );
    assert_eq!(no_remove.depth, 8, "truncated at violation+1 only");
    assert_eq!(no_remove.trace.violation_cycle, Some(7));
    let no_simplify = ts.minimize_counterexample_with_options(
        &model,
        depth,
        Some(&bad3()),
        CexMinimizeOptions { simplify_inputs: false, ..Default::default() },
    );
    assert_eq!(no_simplify.depth, 4);
    assert_eq!(no_simplify.input_simplifications, 0);
    assert!(
        (0..4).any(|t| no_simplify.trace.value("counter.inputs.noise", t) != Some(0)),
        "junk retained when simplification is off"
    );
    // Budget exhaustion is reported, not hidden.
    let starved = ts.minimize_counterexample_with_options(
        &model,
        depth,
        Some(&bad3()),
        CexMinimizeOptions { max_trials: 1, ..Default::default() },
    );
    assert!(!starved.complete);
}

#[test]
#[should_panic(expected = "counterexample minimization")]
fn minimize_no_violation_refuses_by_name() {
    let ts = noisy_counter_ts();
    let model = BTreeMap::new();
    let _ = ts.minimize_counterexample(&model, 4, Some(&bad3()));
}

#[test]
fn minimize_solver_witness_and_fst() {
    if !solver_gate("minimize_solver_witness_and_fst") {
        return;
    }
    let ts = noisy_counter_ts();
    let (r1, r2) = ts.bmc(8, &bad3());
    assert!(r1.is_sat() && r2.is_sat(), "BMC SAT: {r1:?} {r2:?}");
    let model = r1.model().expect("SAT model").clone();
    let dir = std::env::temp_dir().join(format!("ratchet-cexmin-{}", std::process::id()));
    let (path, min) = ts
        .write_minimized_counterexample_fst_in_dir(&dir, "counter.inc", &model, 8, Some(&bad3()))
        .expect("write minimized fst");
    assert!(min.complete);
    assert_eq!(min.trace.violation_cycle, Some(3));
    assert_eq!(min.depth, 4);
    assert!(ts
        .counterexample_replay_mismatches(&min.model, &min.trace)
        .is_empty());
    assert_eq!(
        path.file_name().unwrap().to_str().unwrap(),
        "counter_counter_inc_count_limit_cycle3.fst"
    );
    assert!(!std::fs::read(&path).expect("fst").is_empty());
}
