//! Ranking-function synthesis: CEGIS linear template
//! over state features, discharged pair-required by
//! the existing liveness provers. Differential:
//! exhaustive concrete enumeration of rank decrease /
//! boundedness over every state/input combination of
//! each fixture, independent of the solver search.
//! Mutations: unreachable goal and dropped fairness
//! must not prove; refusals named.

use ratchet_formal::buchi::BUCHI_STATE_VAR;
use ratchet_formal::ltl::prove_goto_ranked;
use ratchet_formal::prop::Prop;
use ratchet_formal::rank::{
    synthesize_buchi_rank, synthesize_eventually_rank, RankOptions, RankVerdict,
};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::solver_gate;
use ratchet_formal::ts::{TransitionSystem, Var};
use std::collections::BTreeMap;

fn make_ts(
    name: &str,
    state: Vec<Var>,
    inputs: Vec<Var>,
    init: Vec<(String, Expr)>,
    next_state: Vec<(String, Expr)>,
    leaves: BTreeMap<String, Expr>,
) -> TransitionSystem {
    TransitionSystem {
        name: name.into(),
        state,
        inputs,
        init,
        step: vec![],
        constraints: vec![],
        next_state,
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

fn ivar(n: &str) -> Var {
    Var {
        name: n.into(),
        sort: Sort::Int,
    }
}

/// Countdown 3..0, reload from 0; goal count == 0.
fn countdown_ts() -> TransitionSystem {
    let count = Expr::int_var("count");
    let next = Expr::ite(
        Expr::eq(count.clone(), Expr::int(0)),
        Expr::int(3),
        Expr::sub(count.clone(), Expr::int(1)),
    );
    make_ts(
        "countdown",
        vec![ivar("count")],
        vec![],
        vec![("count".into(), Expr::int(3))],
        vec![("count".into(), next)],
        BTreeMap::new(),
    )
}

fn count_inv(hi: i128) -> Expr {
    Expr::and(vec![
        Expr::uge(Expr::int_var("count"), Expr::int(0)),
        Expr::ule(Expr::int_var("count"), Expr::int(hi)),
    ])
}

/// Exhaustive concrete differential: for every count
/// in range, synthesized rank is bounded below while
/// goal is absent and strictly decreases on the tick
/// that does not reach goal. Evaluated directly from
/// the returned expression, no solver involved.
fn assert_rank_decreases_concretely(rank: &Expr, next: impl Fn(i128) -> i128, hi: i128) {
    for c in 0..=hi {
        let env: BTreeMap<String, u128> = [("count".to_string(), c as u128)].into_iter().collect();
        let r = rank.eval(&env) as i128;
        if c != 0 {
            assert!(r >= 0, "rank {r} negative at count {c}");
            let n = next(c);
            if n != 0 {
                let env2: BTreeMap<String, u128> =
                    [("count".to_string(), n as u128)].into_iter().collect();
                let r2 = rank.eval(&env2) as i128;
                assert!(r2 < r, "rank {r} -> {r2} at count {c} -> {n}");
            }
        }
    }
}

#[test]
fn rank_synthesis_countdown_and_goto_reuse() {
    if !solver_gate("rank_synthesis_countdown") {
        return;
    }
    let ts = countdown_ts();
    let inv = count_inv(3);
    let goal = Expr::eq(Expr::int_var("count"), Expr::int(0));
    let synth = synthesize_eventually_rank(
        &ts,
        &inv,
        &goal,
        &Expr::Bool(true),
        None,
        &RankOptions::default(),
    )
    .unwrap();
    println!("countdown: {}", synth.summary());
    assert!(synth.proven(), "{}", synth.summary());
    assert_eq!(synth.verdict, RankVerdict::Proven);
    // Positive coefficient on count, minimized.
    assert!(
        synth
            .coefficients
            .iter()
            .any(|(n, c)| n == "count" && *c >= 1),
        "{:?}",
        synth.coefficients
    );
    let rank = synth.rank.clone().unwrap();
    assert_rank_decreases_concretely(&rank, |c| if c == 0 { 3 } else { c - 1 }, 3);
    // The synthesized rank feeds the goto discharge
    // directly (per-occurrence countdown, resets on
    // occurrence ticks).
    let proof = prove_goto_ranked(&ts, &inv, &goal, 2, &rank, &Expr::Bool(true), None);
    assert!(proof.proven(), "{}", proof.summary());
}

#[test]
fn rank_synthesis_up_counter_negative_coefficient() {
    if !solver_gate("rank_synthesis_up_counter") {
        return;
    }
    // Count up 0..3, saturate; goal count == 3. Rank
    // must be a negative-coefficient form (K - count).
    let count = Expr::int_var("count");
    let next = Expr::ite(
        Expr::uge(count.clone(), Expr::int(3)),
        Expr::int(3),
        Expr::add(count.clone(), Expr::int(1)),
    );
    let ts = make_ts(
        "up-counter",
        vec![ivar("count")],
        vec![],
        vec![("count".into(), Expr::int(0))],
        vec![("count".into(), next)],
        BTreeMap::new(),
    );
    let inv = count_inv(3);
    let goal = Expr::eq(Expr::int_var("count"), Expr::int(3));
    let synth = synthesize_eventually_rank(
        &ts,
        &inv,
        &goal,
        &Expr::Bool(true),
        None,
        &RankOptions::default(),
    )
    .unwrap();
    println!("up-counter: {}", synth.summary());
    assert!(synth.proven(), "{}", synth.summary());
    assert!(
        synth
            .coefficients
            .iter()
            .any(|(n, c)| n == "count" && *c <= -1),
        "{:?}",
        synth.coefficients
    );
}

#[test]
fn rank_synthesis_bv_state_exact_feature() {
    if !solver_gate("rank_synthesis_bv") {
        return;
    }
    // BV3 countdown: exact unsigned bit-decomposition
    // feature must carry the rank.
    let count = Expr::bv_var("count", 3);
    let next = Expr::ite(
        Expr::eq(count.clone(), Expr::bv(0, 3)),
        Expr::bv(5, 3),
        Expr::sub(count.clone(), Expr::bv(1, 3)),
    );
    let ts = make_ts(
        "bv-countdown",
        vec![Var {
            name: "count".into(),
            sort: Sort::Bv(3),
        }],
        vec![],
        vec![("count".into(), Expr::bv(5, 3))],
        vec![("count".into(), next)],
        BTreeMap::new(),
    );
    let inv = Expr::ule(Expr::bv_var("count", 3), Expr::bv(5, 3));
    let goal = Expr::eq(Expr::bv_var("count", 3), Expr::bv(0, 3));
    let synth = synthesize_eventually_rank(
        &ts,
        &inv,
        &goal,
        &Expr::Bool(true),
        None,
        &RankOptions::default(),
    )
    .unwrap();
    println!("bv countdown: {}", synth.summary());
    assert!(synth.proven(), "{}", synth.summary());
    let rank = synth.rank.unwrap();
    assert_rank_decreases_concretely(&rank, |c| if c == 0 { 5 } else { c - 1 }, 5);
}

#[test]
fn rank_synthesis_weighted_two_variable() {
    if !solver_gate("rank_synthesis_weighted") {
        return;
    }
    // Nested countdown: x decrements; when x hits 0
    // and y > 0, y decrements and x reloads to 2.
    // Goal x == 0 && y == 0. Rank needs weight(y) >= 3
    // against weight(x) = 1 (lexicographic by weight).
    let x = Expr::int_var("x");
    let y = Expr::int_var("y");
    let reload = Expr::and(vec![
        Expr::eq(x.clone(), Expr::int(0)),
        Expr::ugt(y.clone(), Expr::int(0)),
    ]);
    let next_x = Expr::ite(
        reload.clone(),
        Expr::int(2),
        Expr::ite(
            Expr::ugt(x.clone(), Expr::int(0)),
            Expr::sub(x.clone(), Expr::int(1)),
            x.clone(),
        ),
    );
    let next_y = Expr::ite(reload, Expr::sub(y.clone(), Expr::int(1)), y.clone());
    let ts = make_ts(
        "nested-countdown",
        vec![ivar("x"), ivar("y")],
        vec![],
        vec![("x".into(), Expr::int(2)), ("y".into(), Expr::int(2))],
        vec![("x".into(), next_x), ("y".into(), next_y)],
        BTreeMap::new(),
    );
    let inv = Expr::and(vec![
        Expr::uge(x.clone(), Expr::int(0)),
        Expr::ule(x.clone(), Expr::int(2)),
        Expr::uge(y.clone(), Expr::int(0)),
        Expr::ule(y.clone(), Expr::int(2)),
    ]);
    let goal = Expr::and(vec![
        Expr::eq(x.clone(), Expr::int(0)),
        Expr::eq(y.clone(), Expr::int(0)),
    ]);
    let synth = synthesize_eventually_rank(
        &ts,
        &inv,
        &goal,
        &Expr::Bool(true),
        None,
        &RankOptions::default(),
    )
    .unwrap();
    println!("nested countdown: {}", synth.summary());
    assert!(synth.proven(), "{}", synth.summary());
    let cx = synth
        .coefficients
        .iter()
        .find(|(n, _)| n == "x")
        .map(|(_, c)| *c)
        .unwrap_or(0);
    let cy = synth
        .coefficients
        .iter()
        .find(|(n, _)| n == "y")
        .map(|(_, c)| *c)
        .unwrap_or(0);
    assert!(cx >= 1 && cy >= 2 * cx + 1, "cx={cx} cy={cy}");
    // Exhaustive concrete differential over the grid.
    let rank = synth.rank.unwrap();
    for xv in 0..=2i128 {
        for yv in 0..=2i128 {
            if xv == 0 && yv == 0 {
                continue;
            }
            let env: BTreeMap<String, u128> =
                [("x".to_string(), xv as u128), ("y".to_string(), yv as u128)]
                    .into_iter()
                    .collect();
            let r = rank.eval(&env) as i128;
            assert!(r >= 0, "rank negative at ({xv},{yv})");
            let (nx, ny) = if xv == 0 && yv > 0 {
                (2, yv - 1)
            } else if xv > 0 {
                (xv - 1, yv)
            } else {
                (xv, yv)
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
}

#[test]
fn rank_synthesis_fairness_gated_and_unreachable_mutation() {
    if !solver_gate("rank_synthesis_fairness") {
        return;
    }
    // Decrement only on en ticks; goal count == 0
    // modulo per-tick fairness en.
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
    let ts = make_ts(
        "gated-countdown",
        vec![ivar("count")],
        vec![ivar("en")],
        vec![("count".into(), Expr::int(3))],
        vec![("count".into(), next)],
        BTreeMap::new(),
    );
    let inv = count_inv(3);
    let goal = Expr::eq(Expr::int_var("count"), Expr::int(0));
    let fair = Expr::eq(Expr::int_var("en"), Expr::int(1));
    let synth = synthesize_eventually_rank(
        &ts,
        &inv,
        &goal,
        &fair,
        Some("fair: en every tick"),
        &RankOptions::default(),
    )
    .unwrap();
    println!("gated countdown: {}", synth.summary());
    assert!(synth.proven(), "{}", synth.summary());
    assert_eq!(
        synth.proof.as_ref().unwrap().assumptions,
        vec!["fair: en every tick".to_string()]
    );

    // Mutation: count stuck at 2 forever, goal
    // unreachable. No rank exists at all; synthesis
    // must report NoRankWithinTemplate, never proven.
    let stuck = make_ts(
        "stuck",
        vec![ivar("count")],
        vec![],
        vec![("count".into(), Expr::int(2))],
        vec![("count".into(), Expr::int(2))],
        BTreeMap::new(),
    );
    let synth = synthesize_eventually_rank(
        &stuck,
        &inv,
        &goal,
        &Expr::Bool(true),
        None,
        &RankOptions::default(),
    )
    .unwrap();
    println!("stuck mutation: {}", synth.summary());
    assert!(!synth.proven());
    assert_eq!(synth.verdict, RankVerdict::NoRankWithinTemplate);
}

#[test]
fn rank_synthesis_user_basis_and_refusals() {
    if !solver_gate("rank_synthesis_basis") {
        return;
    }
    let ts = countdown_ts();
    let inv = count_inv(3);
    let goal = Expr::eq(Expr::int_var("count"), Expr::int(0));
    // Nonlinear user basis replaces the state basis.
    let opts = RankOptions {
        include_state_basis: false,
        basis: vec![(
            "count_sq".into(),
            Expr::mul(Expr::int_var("count"), Expr::int_var("count")),
        )],
        ..RankOptions::default()
    };
    let synth =
        synthesize_eventually_rank(&ts, &inv, &goal, &Expr::Bool(true), None, &opts).unwrap();
    println!("count_sq basis: {}", synth.summary());
    assert!(synth.proven(), "{}", synth.summary());
    assert!(
        synth
            .coefficients
            .iter()
            .any(|(n, c)| n == "count_sq" && *c >= 1),
        "{:?}",
        synth.coefficients
    );

    // Refusals by name: basis reading an input,
    // non-Int basis, empty basis, bad bounds.
    let opts = RankOptions {
        basis: vec![("bad".into(), Expr::int_var("en"))],
        ..RankOptions::default()
    };
    let e =
        synthesize_eventually_rank(&ts, &inv, &goal, &Expr::Bool(true), None, &opts).unwrap_err();
    assert!(e.contains("not boundary state"), "{e}");
    let opts = RankOptions {
        basis: vec![("bad".into(), Expr::bool_var("count"))],
        ..RankOptions::default()
    };
    let e =
        synthesize_eventually_rank(&ts, &inv, &goal, &Expr::Bool(true), None, &opts).unwrap_err();
    assert!(e.contains("not Int"), "{e}");
    let opts = RankOptions {
        include_state_basis: false,
        ..RankOptions::default()
    };
    let e =
        synthesize_eventually_rank(&ts, &inv, &goal, &Expr::Bool(true), None, &opts).unwrap_err();
    assert!(e.contains("no basis features"), "{e}");
    let opts = RankOptions {
        coeff_bound: 0,
        ..RankOptions::default()
    };
    let e =
        synthesize_eventually_rank(&ts, &inv, &goal, &Expr::Bool(true), None, &opts).unwrap_err();
    assert!(e.contains("coeff_bound"), "{e}");
}

fn leaf(name: &str) -> Prop {
    Prop::leaf(name)
}

fn gf(p: Prop) -> Prop {
    Prop::StrongAlways(Box::new(Prop::StrongEventually(Box::new(p))))
}

/// Gated reload counter, grant = count == 0 (same
/// fixture shape as the Büchi tests).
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
    make_ts(
        "gated-counter",
        vec![ivar("count")],
        vec![ivar("en")],
        vec![("count".into(), Expr::int(3))],
        vec![("count".into(), next)],
        leaves,
    )
}

#[test]
fn rank_synthesis_buchi_fairness_and_mutation() {
    if !solver_gate("rank_synthesis_buchi") {
        return;
    }
    let ts = gated_counter_ts();
    let prop = gf(leaf("grant"));
    let fairness = vec![("fair: GF en".to_string(), gf(leaf("en")))];
    let aut = ratchet_formal::buchi::buchi_automaton(&prop, &fairness).unwrap();
    let inv = Expr::and(vec![
        Expr::uge(Expr::int_var("count"), Expr::int(0)),
        Expr::ule(Expr::int_var("count"), Expr::int(3)),
        Expr::uge(Expr::int_var(BUCHI_STATE_VAR), Expr::int(0)),
        Expr::ult(
            Expr::int_var(BUCHI_STATE_VAR),
            Expr::int(aut.states.len() as i128),
        ),
    ]);
    let synth =
        synthesize_buchi_rank(&ts, &prop, &fairness, &inv, &RankOptions::default()).unwrap();
    println!("buchi GF grant modulo GF en: {}", synth.summary());
    println!("notes: {:?}", synth.notes);
    assert!(synth.proven(), "{}", synth.summary());
    assert_eq!(
        synth.proof.as_ref().unwrap().assumptions,
        vec!["fair: GF en".to_string()]
    );

    // Mutation: dropping fairness -- en can stay off
    // forever, no product potential exists. Synthesis
    // must not prove (NoRankWithinTemplate or cap
    // Unknown, both named; never Proven).
    let aut_nofair = ratchet_formal::buchi::buchi_automaton(&prop, &[]).unwrap();
    let inv_nofair = Expr::and(vec![
        Expr::uge(Expr::int_var("count"), Expr::int(0)),
        Expr::ule(Expr::int_var("count"), Expr::int(3)),
        Expr::uge(Expr::int_var(BUCHI_STATE_VAR), Expr::int(0)),
        Expr::ult(
            Expr::int_var(BUCHI_STATE_VAR),
            Expr::int(aut_nofair.states.len() as i128),
        ),
    ]);
    let synth =
        synthesize_buchi_rank(&ts, &prop, &[], &inv_nofair, &RankOptions::default()).unwrap();
    println!("buchi no-fairness mutation: {}", synth.summary());
    assert!(!synth.proven(), "unfair gated counter must not prove");
}
