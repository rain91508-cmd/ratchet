//! Büchi product (2026-12-28): tableau automaton for
//! ¬φ ∧ fairness, lasso differential against brute-force
//! ultimately-periodic semantics, acceptance-ranking
//! proof under fairness, lasso counterexample replay,
//! mutation controls. Tool/solver absence is
//! skip-with-lines (failure under the REQUIRE gates).

use ratchet_formal::buchi::{
    buchi_automaton, find_lasso_counterexample, prove_ltl_buchi, LassoVerdict, BUCHI_STATE_VAR,
};
use ratchet_formal::prop::Prop;
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::solver_gate;
use ratchet_formal::ts::{TransitionSystem, Var};
use std::collections::BTreeMap;

fn leaf(name: &str) -> Prop {
    Prop::leaf(name)
}
fn gf(p: Prop) -> Prop {
    Prop::StrongAlways(Box::new(Prop::StrongEventually(Box::new(p))))
}
fn rows(spec: &[&[(&str, u128)]]) -> Vec<BTreeMap<String, u128>> {
    spec.iter()
        .map(|r| r.iter().map(|(k, v)| (k.to_string(), *v)).collect())
        .collect()
}

/// Brute-force LTL semantics on an ultimately periodic
/// trace: truth per position by least/greatest fixpoint.
/// Independent oracle for the tableau differential.
fn brute(p: &Prop, rows: &[BTreeMap<String, u128>], loop_start: usize) -> Vec<bool> {
    let n = rows.len();
    let next = |t: usize| if t + 1 < n { t + 1 } else { loop_start };
    match p {
        Prop::Leaf { .. } => (0..n)
            .map(|t| p.eval(rows, t).expect("leaf decided"))
            .collect(),
        Prop::Not(q) => brute(q, rows, loop_start).into_iter().map(|v| !v).collect(),
        Prop::And(v) => {
            let parts: Vec<Vec<bool>> = v.iter().map(|q| brute(q, rows, loop_start)).collect();
            (0..n).map(|t| parts.iter().all(|x| x[t])).collect()
        }
        Prop::Or(v) => {
            let parts: Vec<Vec<bool>> = v.iter().map(|q| brute(q, rows, loop_start)).collect();
            (0..n).map(|t| parts.iter().any(|x| x[t])).collect()
        }
        Prop::Next(q) => {
            let inner = brute(q, rows, loop_start);
            (0..n).map(|t| inner[next(t)]).collect()
        }
        Prop::StrongEventually(q) => {
            let inner = brute(q, rows, loop_start);
            let mut out = inner.clone();
            loop {
                let mut changed = false;
                for t in 0..n {
                    if !out[t] && out[next(t)] {
                        out[t] = true;
                        changed = true;
                    }
                }
                if !changed {
                    return out;
                }
            }
        }
        Prop::StrongAlways(q) => {
            let inner = brute(q, rows, loop_start);
            let mut out = inner.clone();
            loop {
                let mut changed = false;
                for t in 0..n {
                    if out[t] && !out[next(t)] {
                        out[t] = false;
                        changed = true;
                    }
                }
                if !changed {
                    return out;
                }
            }
        }
        Prop::StrongUntil(a, b) => {
            let fa = brute(a, rows, loop_start);
            let fb = brute(b, rows, loop_start);
            let mut out = fb.clone();
            loop {
                let mut changed = false;
                for t in 0..n {
                    if !out[t] && fa[t] && out[next(t)] {
                        out[t] = true;
                        changed = true;
                    }
                }
                if !changed {
                    return out;
                }
            }
        }
        Prop::WeakUntil(a, b) => {
            let fa = brute(a, rows, loop_start);
            let fb = brute(b, rows, loop_start);
            let mut out: Vec<bool> = (0..n).map(|t| fa[t] || fb[t]).collect();
            loop {
                let mut changed = false;
                for t in 0..n {
                    if out[t] && !fb[t] && !out[next(t)] {
                        out[t] = false;
                        changed = true;
                    }
                }
                if !changed {
                    return out;
                }
            }
        }
        Prop::Overlap(a, b) | Prop::Implies(a, b) => {
            let fa = brute(a, rows, loop_start);
            let fb = brute(b, rows, loop_start);
            (0..n).map(|t| !fa[t] || fb[t]).collect()
        }
        other => panic!("brute oracle: unsupported {other:?}"),
    }
}

#[test]
fn buchi_lasso_differential() {
    let formulas: Vec<(Prop, Vec<(String, Prop)>)> = vec![
        (gf(leaf("a")), vec![]),
        (gf(leaf("a")), vec![("fair b".into(), gf(leaf("b")))]),
        (
            Prop::StrongAlways(Box::new(Prop::Overlap(
                Box::new(leaf("a")),
                Box::new(Prop::StrongEventually(Box::new(leaf("b")))),
            ))),
            vec![],
        ),
        (
            Prop::StrongUntil(Box::new(leaf("a")), Box::new(leaf("b"))),
            vec![],
        ),
        (
            Prop::WeakUntil(Box::new(leaf("a")), Box::new(leaf("b"))),
            vec![("fair a".into(), gf(leaf("a")))],
        ),
        (Prop::And(vec![gf(leaf("a")), gf(leaf("b"))]), vec![]),
        (
            Prop::StrongAlways(Box::new(Prop::Or(vec![
                leaf("a"),
                Prop::StrongEventually(Box::new(leaf("b"))),
            ]))),
            vec![],
        ),
        (
            Prop::Not(Box::new(Prop::StrongUntil(
                Box::new(leaf("a")),
                Box::new(leaf("b")),
            ))),
            vec![],
        ),
    ];
    let mut checked = 0usize;
    let mut accepted = 0usize;
    for (prop, fairness) in &formulas {
        let aut = buchi_automaton(prop, fairness).unwrap();
        println!("{} for {prop:?}", aut.summary());
        // Every 3-cycle lasso over atoms a/b, every loop.
        for bits in 0..64u32 {
            let trace: Vec<BTreeMap<String, u128>> = (0..3)
                .map(|t| {
                    BTreeMap::from([
                        ("a".to_string(), ((bits >> (2 * t)) & 1) as u128),
                        ("b".to_string(), ((bits >> (2 * t + 1)) & 1) as u128),
                    ])
                })
                .collect();
            for loop_start in 0..3 {
                let expected = !brute(prop, &trace, loop_start)[0]
                    && fairness
                        .iter()
                        .all(|(_, f)| brute(f, &trace, loop_start)[0]);
                let got = aut.accepts_lasso_rows(&trace, loop_start).unwrap();
                assert_eq!(
                    got, expected,
                    "prop {prop:?} fairness {fairness:?} trace {trace:?} loop {loop_start}"
                );
                checked += 1;
                accepted += got as usize;
            }
        }
    }
    assert!(
        accepted > 0 && accepted < checked,
        "both verdicts exercised"
    );
    println!("Büchi lasso differential: {checked} lassos, {accepted} accepting");
}

#[test]
fn buchi_refusals_named() {
    let goto = Prop::GotoUnbounded(Box::new(leaf("a")), 2);
    let e = buchi_automaton(&goto, &[]).unwrap_err();
    assert!(e.contains("goto"), "{e}");
    let past = Prop::Past(Box::new(leaf("a")));
    let e = buchi_automaton(&past, &[]).unwrap_err();
    assert!(e.contains("$past"), "{e}");
    let rose = Prop::rose("a");
    let e = buchi_automaton(&rose, &[]).unwrap_err();
    assert!(e.contains("$rose"), "{e}");
    let disable = Prop::DisableIf(Box::new(leaf("a")), Box::new(gf(leaf("b"))));
    let e = buchi_automaton(&disable, &[]).unwrap_err();
    assert!(e.contains("disable iff"), "{e}");
    // Directed accepting/rejecting lassos for fairness.
    let aut = buchi_automaton(&gf(leaf("grant")), &[("fair en".into(), gf(leaf("en")))]).unwrap();
    let starved = rows(&[&[("grant", 0), ("en", 1)]]);
    assert!(aut.accepts_lasso_rows(&starved, 0).unwrap());
    let served = rows(&[&[("grant", 0), ("en", 1)], &[("grant", 1), ("en", 1)]]);
    assert!(!aut.accepts_lasso_rows(&served, 0).unwrap());
    let unfair = rows(&[&[("grant", 0), ("en", 0)]]);
    assert!(
        !aut.accepts_lasso_rows(&unfair, 0).unwrap(),
        "fairness-violating trace is not a counterexample"
    );
    println!("Büchi refusals named; fairness lasso verdicts exact");
}

/// Gated reload counter: count cycles 3..0, decrement
/// (and reload 3 from 0) only on `en` ticks. grant is
/// count == 0. GF grant holds modulo GF en, and only
/// modulo it.
fn gated_counter_ts() -> TransitionSystem {
    let count = Expr::int_var("count");
    let step = Expr::ite(
        Expr::eq(count.clone(), Expr::int(0)),
        Expr::int(3),
        Expr::sub(count.clone(), Expr::int(1)),
    );
    let next = Expr::ite(
        Expr::eq(Expr::int_var("en"), Expr::int(1)),
        step,
        count.clone(),
    );
    let mut leaves = BTreeMap::new();
    leaves.insert("grant".to_string(), Expr::eq(count.clone(), Expr::int(0)));
    leaves.insert(
        "en".to_string(),
        Expr::eq(Expr::int_var("en"), Expr::int(1)),
    );
    TransitionSystem {
        name: "gated-counter".into(),
        state: vec![Var {
            name: "count".into(),
            sort: Sort::Int,
        }],
        inputs: vec![Var {
            name: "en".into(),
            sort: Sort::Int,
        }],
        init: vec![("count".into(), Expr::int(3))],
        step: vec![],
        constraints: vec![],
        next_state: vec![("count".into(), next)],
        post_commit: vec![],
        outputs: vec![],
        leaves,
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    }
}

/// Rank tuple: product potential -- constant before
/// the counterexample automaton commits to
/// `G !grant` (acceptance set 0), then the countdown
/// -- then degeneralization phase.
fn rank_tuple(aut: &ratchet_formal::buchi::BuchiAutomaton, grant_atom: usize) -> Vec<Expr> {
    let committed = format!("(false R !atom{grant_atom})");
    let mut potential = Expr::int(4);
    for (i, state) in aut.states.iter().enumerate() {
        if state.formulas.contains(&committed) {
            potential = Expr::ite(
                Expr::eq(Expr::int_var(BUCHI_STATE_VAR), Expr::int(i as i128)),
                Expr::int_var("count"),
                potential,
            );
        }
    }
    vec![potential]
}

fn product_inv(aut_states: usize) -> Expr {
    Expr::and(vec![
        Expr::uge(Expr::int_var("count"), Expr::int(0)),
        Expr::ule(Expr::int_var("count"), Expr::int(3)),
        Expr::uge(Expr::int_var(BUCHI_STATE_VAR), Expr::int(0)),
        Expr::ult(
            Expr::int_var(BUCHI_STATE_VAR),
            Expr::int(aut_states as i128),
        ),
    ])
}

#[test]
fn buchi_fairness_proof_and_mutations() {
    if !solver_gate("buchi_fairness_proof") {
        return;
    }
    let ts = gated_counter_ts();
    let prop = gf(leaf("grant"));
    let fairness = vec![("fair: GF en".to_string(), gf(leaf("en")))];
    let aut = buchi_automaton(&prop, &fairness).unwrap();
    println!("{}", aut.summary());
    let inv = product_inv(aut.states.len());
    let ranks = rank_tuple(&aut, 0);
    let proof = prove_ltl_buchi(&ts, &prop, &fairness, &inv, &ranks).unwrap();
    println!("GF grant modulo GF en: {}", proof.summary());
    assert!(proof.proven(), "{}", proof.summary());
    assert_eq!(proof.assumptions, vec!["fair: GF en".to_string()]);

    // Mutation: constant rank must not prove; the wrap
    // leg is SAT (wrapping transitions exist).
    let proof = prove_ltl_buchi(&ts, &prop, &fairness, &inv, &[Expr::int(7)]).unwrap();
    println!("mutation const rank: {}", proof.summary());
    assert!(!proof.proven());
    assert!(
        proof.obligations.iter().any(|o| {
            o.name == "buchi-rank-wrap-decreases" && (o.result.0.is_sat() || o.result.1.is_sat())
        }),
        "const-rank mutation must be SAT on the wrap leg"
    );

    // Mutation: dropping fairness must not prove with
    // the same invariant/rank (en can stay off forever
    // with grant absent; the product then wraps on
    // non-decrementing ticks).
    let aut_nofair = buchi_automaton(&prop, &[]).unwrap();
    let inv_nofair = product_inv(aut_nofair.states.len());
    let ranks_nofair = rank_tuple(&aut_nofair, 0);
    let proof = prove_ltl_buchi(&ts, &prop, &[], &inv_nofair, &ranks_nofair).unwrap();
    println!("mutation no fairness: {}", proof.summary());
    assert!(!proof.proven(), "unfair gated counter must not prove");

    // Lasso: without fairness a counterexample loop
    // exists within bound and replays; with fairness
    // none within bound (not a proof, named as such).
    let result = find_lasso_counterexample(&ts, &prop, &[], 6).unwrap();
    println!("lasso no fairness: {}", result.summary());
    match &result.verdict {
        LassoVerdict::Counterexample(cex) => {
            assert!(cex.loop_start < cex.cycles.len());
            // Loop cycles never grant.
            for cycle in &cex.cycles[cex.loop_start..] {
                assert_ne!(cycle.state["count"], 0, "loop grants");
            }
        }
        _ => panic!("expected counterexample lasso: {}", result.summary()),
    }
    let result = find_lasso_counterexample(&ts, &prop, &fairness, 8).unwrap();
    println!("lasso with fairness: {}", result.summary());
    assert!(matches!(result.verdict, LassoVerdict::NoLassoWithinBound));
}

#[test]
fn buchi_response_nested_proof() {
    if !solver_gate("buchi_response_nested") {
        return;
    }
    // Nested liveness ranking cannot shape directly:
    // G(req -> F grant) ∧ G F grant over the gated
    // counter, req = count > 0, modulo GF en.
    let mut ts = gated_counter_ts();
    ts.leaves.insert(
        "req".to_string(),
        Expr::ugt(Expr::int_var("count"), Expr::int(0)),
    );
    let prop = Prop::And(vec![
        Prop::StrongAlways(Box::new(Prop::Overlap(
            Box::new(leaf("req")),
            Box::new(Prop::StrongEventually(Box::new(leaf("grant")))),
        ))),
        gf(leaf("grant")),
    ]);
    let fairness = vec![("fair: GF en".to_string(), gf(leaf("en")))];
    let aut = buchi_automaton(&prop, &fairness).unwrap();
    println!("nested: {}", aut.summary());
    let inv = product_inv(aut.states.len());
    let ranks = rank_tuple(&aut, 1);
    let proof = prove_ltl_buchi(&ts, &prop, &fairness, &inv, &ranks).unwrap();
    println!("nested response+fairness: {}", proof.summary());
    assert!(proof.proven(), "{}", proof.summary());
}
