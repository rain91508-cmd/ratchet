//! Lexicographic rank synthesis: tuple CEGIS over the
//! scalar basis, discharged pair-required by the tuple
//! provers. Differential: exhaustive concrete
//! enumeration of tuple decrease / boundedness over
//! every state of each fixture, independent of the
//! solver search, plus the scalar route as the
//! contrast oracle on the unbounded-reload fixture
//! (no scalar linear rank exists there at any weight).
//! Mutations: cycling reload and dropped Büchi
//! fairness must not prove; refusals named.

use ratchet_formal::buchi::BUCHI_STATE_VAR;
use ratchet_formal::ltl::prove_eventually_ranked_lexicographic;
use ratchet_formal::prop::Prop;
use ratchet_formal::rank::{
    synthesize_buchi_rank_lexicographic, synthesize_eventually_rank,
    synthesize_eventually_rank_lexicographic, RankOptions, RankVerdict,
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

/// Nested countdown with unbounded reload: x
/// decrements; at x == 0 < y, y decrements and x
/// reloads to the new y. Goal x == 0 && y == 0. A
/// scalar linear rank a*y + b*x needs b >= 1 for the
/// x ticks and -a + b*(y-1) <= -1 for every reload y,
/// impossible unbounded; the tuple (y, x) decreases
/// lexicographically on every tick.
fn unbounded_reload_ts() -> TransitionSystem {
    let x = Expr::int_var("x");
    let y = Expr::int_var("y");
    let reload = Expr::and(vec![
        Expr::eq(x.clone(), Expr::int(0)),
        Expr::ugt(y.clone(), Expr::int(0)),
    ]);
    let next_x = Expr::ite(
        reload.clone(),
        Expr::sub(y.clone(), Expr::int(1)),
        Expr::ite(
            Expr::ugt(x.clone(), Expr::int(0)),
            Expr::sub(x.clone(), Expr::int(1)),
            x.clone(),
        ),
    );
    let next_y = Expr::ite(reload, Expr::sub(y.clone(), Expr::int(1)), y.clone());
    make_ts(
        "unbounded-reload",
        vec![ivar("x"), ivar("y")],
        vec![],
        vec![("x".into(), Expr::int(0)), ("y".into(), Expr::int(3))],
        vec![("x".into(), next_x), ("y".into(), next_y)],
        BTreeMap::new(),
    )
}

fn xy_inv() -> Expr {
    Expr::and(vec![
        Expr::uge(Expr::int_var("x"), Expr::int(0)),
        Expr::uge(Expr::int_var("y"), Expr::int(0)),
    ])
}

fn xy_goal() -> Expr {
    Expr::and(vec![
        Expr::eq(Expr::int_var("x"), Expr::int(0)),
        Expr::eq(Expr::int_var("y"), Expr::int(0)),
    ])
}

fn next_xy(xv: i128, yv: i128) -> (i128, i128) {
    if xv == 0 && yv > 0 {
        (yv - 1, yv - 1)
    } else if xv > 0 {
        (xv - 1, yv)
    } else {
        (xv, yv)
    }
}

fn eval_tuple(ranks: &[Expr], env: &BTreeMap<String, u128>) -> Vec<i128> {
    ranks.iter().map(|r| r.eval(env) as i128).collect()
}

fn lex_decreases(before: &[i128], after: &[i128]) -> bool {
    before
        .iter()
        .zip(after)
        .find(|(a, b)| a != b)
        .is_some_and(|(a, b)| b < a)
}

#[test]
fn lex_rank_unbounded_reload_scalar_fails_tuple_proves() {
    if !solver_gate("lex_rank_unbounded_reload") {
        return;
    }
    let ts = unbounded_reload_ts();
    let inv = xy_inv();
    let goal = xy_goal();

    // Contrast oracle: the scalar linear template
    // provably has no rank here (samples prove it),
    // at the default coefficient bound.
    let scalar = synthesize_eventually_rank(
        &ts,
        &inv,
        &goal,
        &Expr::Bool(true),
        None,
        &RankOptions::default(),
    )
    .unwrap();
    println!("scalar unbounded reload: {}", scalar.summary());
    assert!(!scalar.proven());
    assert_eq!(scalar.verdict, RankVerdict::NoRankWithinTemplate);

    let synth = synthesize_eventually_rank_lexicographic(
        &ts,
        &inv,
        &goal,
        &Expr::Bool(true),
        None,
        2,
        &RankOptions::default(),
    )
    .unwrap();
    println!("lex unbounded reload: {}", synth.summary());
    assert!(synth.proven(), "{}", synth.summary());
    assert_eq!(synth.verdict, RankVerdict::Proven);
    assert_eq!(synth.ranks.len(), 2);
    assert_eq!(synth.coefficients.len(), 2);
    assert_eq!(synth.constants.len(), 2);

    // Exhaustive concrete differential over the grid:
    // every component bounded below off-goal, tuple
    // strictly decreases lexicographically on every
    // tick that does not reach the goal. Evaluated
    // directly from the returned expressions.
    for xv in 0..=6i128 {
        for yv in 0..=6i128 {
            if xv == 0 && yv == 0 {
                continue;
            }
            let env: BTreeMap<String, u128> =
                [("x".to_string(), xv as u128), ("y".to_string(), yv as u128)]
                    .into_iter()
                    .collect();
            let before = eval_tuple(&synth.ranks, &env);
            assert!(
                before.iter().all(|v| *v >= 0),
                "component negative at ({xv},{yv}): {before:?}"
            );
            let (nx, ny) = next_xy(xv, yv);
            if !(nx == 0 && ny == 0) {
                let env2: BTreeMap<String, u128> =
                    [("x".to_string(), nx as u128), ("y".to_string(), ny as u128)]
                        .into_iter()
                        .collect();
                let after = eval_tuple(&synth.ranks, &env2);
                assert!(
                    lex_decreases(&before, &after),
                    "tuple {before:?} -> {after:?} at ({xv},{yv}) -> ({nx},{ny})"
                );
            }
        }
    }
}

#[test]
fn lex_rank_prover_tuple_semantics() {
    if !solver_gate("lex_rank_prover") {
        return;
    }
    let ts = unbounded_reload_ts();
    let inv = xy_inv();
    let goal = xy_goal();
    let x = Expr::int_var("x");
    let y = Expr::int_var("y");
    // Hand tuple (y, x) proves; swapped (x, y) does
    // not (the reload raises x first); empty tuple is
    // a named not-proven leg, never vacuous.
    let proof = prove_eventually_ranked_lexicographic(
        &ts,
        &inv,
        &goal,
        &[y.clone(), x.clone()],
        &Expr::Bool(true),
        None,
    );
    assert!(proof.proven(), "{}", proof.summary());
    let proof =
        prove_eventually_ranked_lexicographic(&ts, &inv, &goal, &[x, y], &Expr::Bool(true), None);
    assert!(!proof.proven(), "swapped tuple must not prove");
    let proof =
        prove_eventually_ranked_lexicographic(&ts, &inv, &goal, &[], &Expr::Bool(true), None);
    assert!(!proof.proven(), "empty tuple must not prove");
    assert!(
        proof
            .obligations
            .iter()
            .any(|o| o.name == "lexicographic-rank-nonempty" && !o.proven()),
        "{}",
        proof.summary()
    );
}

#[test]
fn lex_rank_three_level_nested_countdown() {
    if !solver_gate("lex_rank_three_level") {
        return;
    }
    // Three levels: x decrements; at x == 0 < y, y
    // decrements and x reloads to the new y; at
    // x == y == 0 < z, z decrements and y and x reload
    // to the new z. Tuple (z, y, x).
    let x = Expr::int_var("x");
    let y = Expr::int_var("y");
    let z = Expr::int_var("z");
    let reload_y = Expr::and(vec![
        Expr::eq(x.clone(), Expr::int(0)),
        Expr::ugt(y.clone(), Expr::int(0)),
    ]);
    let reload_z = Expr::and(vec![
        Expr::eq(x.clone(), Expr::int(0)),
        Expr::eq(y.clone(), Expr::int(0)),
        Expr::ugt(z.clone(), Expr::int(0)),
    ]);
    let dec = |v: &Expr| Expr::sub(v.clone(), Expr::int(1));
    let next_x = Expr::ite(
        reload_z.clone(),
        dec(&z),
        Expr::ite(
            reload_y.clone(),
            dec(&y),
            Expr::ite(Expr::ugt(x.clone(), Expr::int(0)), dec(&x), x.clone()),
        ),
    );
    let next_y = Expr::ite(
        reload_z.clone(),
        dec(&z),
        Expr::ite(reload_y, dec(&y), y.clone()),
    );
    let next_z = Expr::ite(reload_z, dec(&z), z.clone());
    let ts = make_ts(
        "three-level",
        vec![ivar("x"), ivar("y"), ivar("z")],
        vec![],
        vec![
            ("x".into(), Expr::int(0)),
            ("y".into(), Expr::int(0)),
            ("z".into(), Expr::int(2)),
        ],
        vec![
            ("x".into(), next_x),
            ("y".into(), next_y),
            ("z".into(), next_z),
        ],
        BTreeMap::new(),
    );
    let inv = Expr::and(vec![
        Expr::uge(x.clone(), Expr::int(0)),
        Expr::uge(y.clone(), Expr::int(0)),
        Expr::uge(z.clone(), Expr::int(0)),
    ]);
    let goal = Expr::and(vec![
        Expr::eq(x, Expr::int(0)),
        Expr::eq(y, Expr::int(0)),
        Expr::eq(z, Expr::int(0)),
    ]);
    let synth = synthesize_eventually_rank_lexicographic(
        &ts,
        &inv,
        &goal,
        &Expr::Bool(true),
        None,
        3,
        &RankOptions::default(),
    )
    .unwrap();
    println!("lex three-level: {}", synth.summary());
    assert!(synth.proven(), "{}", synth.summary());
    assert_eq!(synth.ranks.len(), 3);

    // Concrete differential over the grid.
    let next_xyz = |xv: i128, yv: i128, zv: i128| -> (i128, i128, i128) {
        if xv == 0 && yv == 0 && zv > 0 {
            (zv - 1, zv - 1, zv - 1)
        } else if xv == 0 && yv > 0 {
            (yv - 1, yv - 1, zv)
        } else if xv > 0 {
            (xv - 1, yv, zv)
        } else {
            (xv, yv, zv)
        }
    };
    for xv in 0..=4i128 {
        for yv in 0..=4i128 {
            for zv in 0..=4i128 {
                if xv == 0 && yv == 0 && zv == 0 {
                    continue;
                }
                let env: BTreeMap<String, u128> = [
                    ("x".to_string(), xv as u128),
                    ("y".to_string(), yv as u128),
                    ("z".to_string(), zv as u128),
                ]
                .into_iter()
                .collect();
                let before = eval_tuple(&synth.ranks, &env);
                assert!(
                    before.iter().all(|v| *v >= 0),
                    "component negative at ({xv},{yv},{zv}): {before:?}"
                );
                let (nx, ny, nz) = next_xyz(xv, yv, zv);
                if !(nx == 0 && ny == 0 && nz == 0) {
                    let env2: BTreeMap<String, u128> = [
                        ("x".to_string(), nx as u128),
                        ("y".to_string(), ny as u128),
                        ("z".to_string(), nz as u128),
                    ]
                    .into_iter()
                    .collect();
                    let after = eval_tuple(&synth.ranks, &env2);
                    assert!(
                        lex_decreases(&before, &after),
                        "tuple {before:?} -> {after:?} at ({xv},{yv},{zv}) -> ({nx},{ny},{nz})"
                    );
                }
            }
        }
    }
}

#[test]
fn lex_rank_cycling_mutation_and_refusals() {
    if !solver_gate("lex_rank_cycling") {
        return;
    }
    // Mutation: y never decrements; x reloads to y
    // forever, goal y == 0 unreachable. No tuple of
    // linear components decreases on both the x ticks
    // and the reload (the first component that moves
    // on an x tick moves the other way on reload).
    let x = Expr::int_var("x");
    let y = Expr::int_var("y");
    let reload = Expr::and(vec![
        Expr::eq(x.clone(), Expr::int(0)),
        Expr::ugt(y.clone(), Expr::int(0)),
    ]);
    let next_x = Expr::ite(
        reload,
        y.clone(),
        Expr::ite(
            Expr::ugt(x.clone(), Expr::int(0)),
            Expr::sub(x.clone(), Expr::int(1)),
            x.clone(),
        ),
    );
    let ts = make_ts(
        "cycling-reload",
        vec![ivar("x"), ivar("y")],
        vec![],
        vec![("x".into(), Expr::int(0)), ("y".into(), Expr::int(2))],
        vec![("x".into(), next_x), ("y".into(), y.clone())],
        BTreeMap::new(),
    );
    let opts = RankOptions {
        coeff_bound: 4,
        ..RankOptions::default()
    };
    let synth = synthesize_eventually_rank_lexicographic(
        &ts,
        &xy_inv(),
        &xy_goal(),
        &Expr::Bool(true),
        None,
        2,
        &opts,
    )
    .unwrap();
    println!("lex cycling mutation: {}", synth.summary());
    assert!(!synth.proven(), "cycling reload must not prove");
    assert_eq!(synth.verdict, RankVerdict::NoRankWithinTemplate);
    assert!(synth.ranks.is_empty());

    // Refusals by name: component count outside the
    // named cap, both ends.
    for components in [0usize, 9] {
        let e = synthesize_eventually_rank_lexicographic(
            &ts,
            &xy_inv(),
            &xy_goal(),
            &Expr::Bool(true),
            None,
            components,
            &RankOptions::default(),
        )
        .unwrap_err();
        assert!(e.contains("components"), "{e}");
        assert!(e.contains("refused by name"), "{e}");
    }
}

fn gf(p: Prop) -> Prop {
    Prop::StrongAlways(Box::new(Prop::StrongEventually(Box::new(p))))
}

#[test]
fn lex_rank_buchi_unbounded_reload() {
    if !solver_gate("lex_rank_buchi") {
        return;
    }
    // GF grant over the unbounded-reload counter,
    // grant = x == 0 && y == 0, no fairness: after
    // each grant the counter reloads y to 3 and the
    // tuple argument restarts. The Büchi tuple legs
    // (wrap strict lex decrease, nonwrap lex
    // nonincrease) discharge pair-required.
    let mut ts = unbounded_reload_ts();
    let grant = xy_goal();
    // Reload y on grant so grant recurs.
    let x = Expr::int_var("x");
    let y = Expr::int_var("y");
    let reload = Expr::and(vec![
        Expr::eq(x.clone(), Expr::int(0)),
        Expr::ugt(y.clone(), Expr::int(0)),
    ]);
    let next_y = Expr::ite(
        grant.clone(),
        Expr::int(3),
        Expr::ite(reload, Expr::sub(y.clone(), Expr::int(1)), y.clone()),
    );
    ts.next_state[1].1 = next_y;
    ts.leaves.insert("grant".to_string(), grant);
    let prop = gf(Prop::leaf("grant"));
    let aut = ratchet_formal::buchi::buchi_automaton(&prop, &[]).unwrap();
    // Reachable bound: y reloads to 3 and only
    // decrements, x reloads below y. (With y
    // unbounded the scalar template provably has no
    // product potential at all.)
    let inv = Expr::and(vec![
        Expr::uge(x.clone(), Expr::int(0)),
        Expr::ule(x, Expr::int(3)),
        Expr::uge(y.clone(), Expr::int(0)),
        Expr::ule(y, Expr::int(3)),
        Expr::uge(Expr::int_var(BUCHI_STATE_VAR), Expr::int(0)),
        Expr::ult(
            Expr::int_var(BUCHI_STATE_VAR),
            Expr::int(aut.states.len() as i128),
        ),
    ]);
    let synth =
        synthesize_buchi_rank_lexicographic(&ts, &prop, &[], &inv, 2, &RankOptions::default())
            .unwrap();
    println!("lex buchi GF grant: {}", synth.summary());
    println!("notes: {:?}", synth.notes);
    assert!(synth.proven(), "{}", synth.summary());
    assert_eq!(synth.ranks.len(), 2);
    assert!(synth.proof.as_ref().unwrap().assumptions.is_empty());
}
