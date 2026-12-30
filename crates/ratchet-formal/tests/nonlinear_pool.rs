//! Nonlinear rank basis / invariant pool (2026-12-30):
//! opt-in quadratic monomials for rank synthesis and
//! polynomial comparisons for invariant synthesis.
//! Differential: fixtures no linear rank / comparison
//! pool can discharge, exhaustive concrete oracles over
//! the reachable grid, and mutations (cycling reload,
//! token creation) that must not prove. Tool/solver
//! absence is skip-with-lines (failure under the
//! REQUIRE gates).

use ratchet_formal::inv_synth::{
    synthesize_parametric_invariant, InvariantSynthOptions, InvariantSynthVerdict,
};
use ratchet_formal::parametric::ParametricSystem;
use ratchet_formal::rank::{synthesize_eventually_rank, RankOptions, RankVerdict};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::solver_gate;
use ratchet_formal::ts::{TransitionSystem, Var};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

fn var(name: &str, sort: Sort) -> Var {
    Var {
        name: name.into(),
        sort,
    }
}

fn shell(
    name: &str,
    state: Vec<Var>,
    inputs: Vec<Var>,
    init: Vec<(String, Expr)>,
    next_state: Vec<(String, Expr)>,
) -> TransitionSystem {
    TransitionSystem {
        name: name.into(),
        state,
        inputs,
        init,
        step: Vec::new(),
        constraints: Vec::new(),
        next_state,
        post_commit: Vec::new(),
        outputs: Vec::new(),
        leaves: BTreeMap::new(),
        obligations: Vec::new(),
        auto_invariant: None,
        schedule: Vec::new(),
        assumptions: Vec::new(),
        shapes: Vec::new(),
    }
}

/// Nested countdown with unbounded reload: x counts
/// down; at x == 0 with y > 0, y decrements and x
/// reloads to the new y. No linear rank exists (the
/// reload jump grows with y); `y*y + x` decreases.
/// `cycling` reloads x without decrementing y, so the
/// goal is unreachable from y > 0 and no rank exists.
fn reload_ts(cycling: bool) -> TransitionSystem {
    let x = Expr::int_var("x");
    let y = Expr::int_var("y");
    let reload = Expr::and(vec![
        Expr::eq(x.clone(), Expr::int(0)),
        Expr::ugt(y.clone(), Expr::int(0)),
    ]);
    let next_x = Expr::ite(
        Expr::ugt(x.clone(), Expr::int(0)),
        Expr::sub(x.clone(), Expr::int(1)),
        Expr::ite(
            reload.clone(),
            Expr::sub(y.clone(), Expr::int(1)),
            Expr::int(0),
        ),
    );
    let next_y = if cycling {
        y.clone()
    } else {
        Expr::ite(reload, Expr::sub(y.clone(), Expr::int(1)), y.clone())
    };
    shell(
        "unbounded-reload",
        vec![var("x", Sort::Int), var("y", Sort::Int)],
        vec![],
        vec![("x".into(), Expr::int(0)), ("y".into(), Expr::int(3))],
        vec![("x".into(), next_x), ("y".into(), next_y)],
    )
}

fn reload_inv() -> Expr {
    let x = Expr::int_var("x");
    let y = Expr::int_var("y");
    Expr::and(vec![
        Expr::uge(x.clone(), Expr::int(0)),
        Expr::uge(y.clone(), Expr::int(0)),
        Expr::ule(x, y),
    ])
}

fn reload_goal() -> Expr {
    Expr::and(vec![
        Expr::eq(Expr::int_var("x"), Expr::int(0)),
        Expr::eq(Expr::int_var("y"), Expr::int(0)),
    ])
}

#[test]
fn nonlinear_rank_unbounded_reload() {
    if !solver_gate("nonlinear_rank_reload") {
        return;
    }
    let ts = reload_ts(false);
    // Linear template: samples prove no rank inside it.
    let linear = synthesize_eventually_rank(
        &ts,
        &reload_inv(),
        &reload_goal(),
        &Expr::Bool(true),
        None,
        &RankOptions::default(),
    )
    .unwrap();
    println!("linear: {}", linear.summary());
    assert!(!linear.proven());
    assert_eq!(linear.verdict, RankVerdict::NoRankWithinTemplate);

    // Quadratic basis: y*y carries the rank.
    let opts = RankOptions {
        nonlinear_basis: true,
        ..RankOptions::default()
    };
    let synth = synthesize_eventually_rank(
        &ts,
        &reload_inv(),
        &reload_goal(),
        &Expr::Bool(true),
        None,
        &opts,
    )
    .unwrap();
    println!("nonlinear: {}", synth.summary());
    assert!(synth.proven(), "{}", synth.summary());
    assert!(
        synth
            .coefficients
            .iter()
            .any(|(n, c)| n == "y*y" && *c >= 1),
        "coefficients {:?} lack y*y",
        synth.coefficients
    );
    // Exhaustive concrete differential over the grid:
    // bounded below off-goal, strictly decreasing on
    // every tick that does not reach the goal.
    let rank = synth.rank.unwrap();
    for yv in 0..=6i128 {
        for xv in 0..=yv {
            if xv == 0 && yv == 0 {
                continue;
            }
            let env: BTreeMap<String, u128> =
                [("x".to_string(), xv as u128), ("y".to_string(), yv as u128)]
                    .into_iter()
                    .collect();
            let r = rank.eval(&env) as i128;
            assert!(r >= 0, "rank negative at ({xv},{yv})");
            let (nx, ny) = if xv > 0 {
                (xv - 1, yv)
            } else {
                (yv - 1, yv - 1)
            };
            if !(nx == 0 && ny == 0) {
                let env2: BTreeMap<String, u128> =
                    [("x".to_string(), nx as u128), ("y".to_string(), ny as u128)]
                        .into_iter()
                        .collect();
                let r2 = rank.eval(&env2) as i128;
                assert!(r2 < r, "rank {r} -> {r2} at ({xv},{yv}) -> ({nx},{ny})");
            }
        }
    }

    // Mutation: reload without decrementing y cycles
    // forever; no rank of any shape exists.
    let ts = reload_ts(true);
    let synth = synthesize_eventually_rank(
        &ts,
        &reload_inv(),
        &reload_goal(),
        &Expr::Bool(true),
        None,
        &opts,
    )
    .unwrap();
    println!("cycling mutation: {}", synth.summary());
    assert!(!synth.proven(), "cycling reload must not prove");
}

/// Token transfer between two bins, total N: move
/// shifts one token x -> y (x > 0), otherwise y -> x
/// (y > 0). Safety x <= N / y <= N needs the
/// conservation bound x + y <= N, which no comparison
/// candidate spells inductively. `creating` increments
/// x without decrementing y, so bad is reachable.
fn transfer_sys(creating: bool) -> ParametricSystem {
    let x = Expr::int_var("x");
    let y = Expr::int_var("y");
    let n = Expr::int_var("N");
    let mv = Expr::bool_var("move");
    let to_y = Expr::and(vec![mv.clone(), Expr::ugt(x.clone(), Expr::int(0))]);
    let to_x = Expr::and(vec![mv.not(), Expr::ugt(y.clone(), Expr::int(0))]);
    let next_x = Expr::ite(
        to_y.clone(),
        Expr::sub(x.clone(), Expr::int(1)),
        Expr::ite(to_x.clone(), Expr::add(x.clone(), Expr::int(1)), x),
    );
    // Creating: the y -> x transfer increments x
    // without decrementing y, so repeated transfers
    // push x past N once y > 0.
    let next_y = if creating {
        Expr::ite(to_y, Expr::add(y.clone(), Expr::int(1)), y)
    } else {
        Expr::ite(
            to_y,
            Expr::add(y.clone(), Expr::int(1)),
            Expr::ite(to_x, Expr::sub(y.clone(), Expr::int(1)), y),
        )
    };
    let ts = shell(
        "token-transfer",
        vec![var("x", Sort::Int), var("y", Sort::Int)],
        vec![var("move", Sort::Bool)],
        vec![("x".into(), n.clone()), ("y".into(), Expr::int(0))],
        vec![("x".into(), next_x), ("y".into(), next_y)],
    );
    ParametricSystem::new(ts, vec![var("N", Sort::Int)], Expr::uge(n, Expr::int(1))).unwrap()
}

fn transfer_bad() -> Expr {
    let x = Expr::int_var("x");
    let y = Expr::int_var("y");
    let n = Expr::int_var("N");
    Expr::or(vec![
        Expr::ult(x.clone(), Expr::int(0)),
        Expr::ult(y.clone(), Expr::int(0)),
        Expr::ugt(x, n.clone()),
        Expr::ugt(y, n),
    ])
}

#[test]
fn nonlinear_invariant_token_conservation() {
    if !solver_gate("nonlinear_invariant_transfer") {
        return;
    }
    let sys = transfer_sys(false);
    // Comparison pool: x <= N is not inductive without
    // the sum bound, so the pool verdict names itself.
    let linear =
        synthesize_parametric_invariant(&sys, &transfer_bad(), &InvariantSynthOptions::default())
            .unwrap();
    println!("linear pool: {}", linear.summary());
    assert!(!linear.proven());
    assert_eq!(linear.verdict, InvariantSynthVerdict::NoInvariantWithinPool);

    let opts = InvariantSynthOptions {
        nonlinear_predicates: true,
        ..Default::default()
    };
    let synth = synthesize_parametric_invariant(&sys, &transfer_bad(), &opts).unwrap();
    println!("nonlinear pool: {}", synth.summary());
    println!("notes: {:?}", synth.notes);
    assert!(synth.proven(), "{}", synth.summary());
    let sum_bound = Expr::ule(
        Expr::add(Expr::int_var("x"), Expr::int_var("y")),
        Expr::int_var("N"),
    );
    assert!(synth.kept.contains(&sum_bound), "kept set lacks x + y <= N");
    assert!(
        synth
            .notes
            .iter()
            .any(|n| n.contains("polynomial candidate")),
        "notes {:?} lack the nonlinear pool line",
        synth.notes
    );
    // Differential: exhaustive reachable states of every
    // instance N=1..=5 conserve the total, satisfy the
    // synthesized invariant, and never reach bad.
    for n in 1..=5u128 {
        let inst = sys
            .instantiate(&BTreeMap::from([("N".to_string(), n)]))
            .unwrap();
        let inv = synth
            .invariant
            .subst(&BTreeMap::from([("N".to_string(), Expr::int(n as i128))]));
        let init = inst.initial_state();
        let mut seen: BTreeSet<(u128, u128)> = BTreeSet::from([(init["x"], init["y"])]);
        let mut queue = VecDeque::from([init]);
        while let Some(state) = queue.pop_front() {
            assert_eq!(state["x"] + state["y"], n, "N={n} state {state:?}");
            assert_ne!(
                inv.eval(&state),
                0,
                "N={n} state {state:?} breaks invariant"
            );
            for mv in 0..2u128 {
                let inputs = BTreeMap::from([("move".to_string(), mv)]);
                let (_env, next, _out, legal, _v) = inst.eval_tick(&state, &inputs);
                assert!(legal);
                if seen.insert((next["x"], next["y"])) {
                    queue.push_back(next);
                }
            }
        }
        assert_eq!(seen.len(), (n + 1) as usize, "N={n} reachable splits");
    }

    // Mutation: token creation reaches bad; the wider
    // pool must not prove it away.
    let sys = transfer_sys(true);
    let synth = synthesize_parametric_invariant(&sys, &transfer_bad(), &opts).unwrap();
    println!("creating mutation: {}", synth.summary());
    assert!(!synth.proven(), "token creation must not prove");
}

#[test]
fn nonlinear_pool_truncation_and_bv_notes() {
    if !solver_gate("nonlinear_pool_notes") {
        return;
    }
    // A cap the linear pool fits but the polynomial
    // tail does not: truncation is noted, never silent,
    // and the verdict stays honest about the pool.
    let sys = transfer_sys(false);
    let opts = InvariantSynthOptions {
        nonlinear_predicates: true,
        max_predicates: 96,
        ..Default::default()
    };
    let synth = synthesize_parametric_invariant(&sys, &transfer_bad(), &opts).unwrap();
    println!("truncated: {} notes {:?}", synth.summary(), synth.notes);
    assert!(
        synth
            .notes
            .iter()
            .any(|n| n.contains("nonlinear pool truncated")),
        "notes {:?} lack truncation",
        synth.notes
    );

    // BV state contributes no polynomial candidate and
    // no wide-BV nonlinear rank feature; both omissions
    // are noted. (Rank side: BV20 countdown still
    // proves on the linear feature.)
    let count = Expr::bv_var("count", 20);
    let next = Expr::ite(
        Expr::eq(count.clone(), Expr::bv(0, 20)),
        Expr::bv(5, 20),
        Expr::sub(count.clone(), Expr::bv(1, 20)),
    );
    let ts = shell(
        "bv20-countdown",
        vec![var("count", Sort::Bv(20))],
        vec![],
        vec![("count".into(), Expr::bv(5, 20))],
        vec![("count".into(), next)],
    );
    let synth = synthesize_eventually_rank(
        &ts,
        &Expr::ule(Expr::bv_var("count", 20), Expr::bv(5, 20)),
        &Expr::eq(Expr::bv_var("count", 20), Expr::bv(0, 20)),
        &Expr::Bool(true),
        None,
        &RankOptions {
            nonlinear_basis: true,
            ..RankOptions::default()
        },
    )
    .unwrap();
    println!("bv20: {} notes {:?}", synth.summary(), synth.notes);
    assert!(synth.proven(), "{}", synth.summary());
    assert!(
        synth
            .notes
            .iter()
            .any(|n| n.contains("no automatic nonlinear feature")),
        "notes {:?} lack the BV-width omission",
        synth.notes
    );
}
