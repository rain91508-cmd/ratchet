//! Invariant synthesis (2026-12-29): Houdini pool
//! synthesis for parametric (`∀N`) safety and Büchi
//! product liveness -- neither invariant nor rank
//! user-supplied -- differential-checked against
//! exhaustive reachable-state / reachable-product
//! oracles, with unsafe / no-fairness mutations and
//! named refusals. Tool/solver absence is
//! skip-with-lines (failure under the REQUIRE gates).

use ratchet_formal::buchi::{buchi_automaton, BUCHI_STATE_VAR};
use ratchet_formal::inv_synth::{
    synthesize_buchi_invariant, synthesize_parametric_invariant, InvariantSynthOptions,
    InvariantSynthVerdict,
};
use ratchet_formal::parametric::ParametricSystem;
use ratchet_formal::prop::Prop;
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
    leaves: BTreeMap<String, Expr>,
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
        leaves,
        obligations: Vec::new(),
        auto_invariant: None,
        schedule: Vec::new(),
        assumptions: Vec::new(),
        shapes: Vec::new(),
    }
}

/// Capacity counter template (same shape as the
/// parametric suite): count in 0..=N for every N >= 1;
/// unsafe form pushes at count <= N.
fn capacity_counter(unsafe_form: bool) -> ParametricSystem {
    let count = Expr::int_var("count");
    let n = Expr::int_var("N");
    let room = if unsafe_form {
        Expr::ule(count.clone(), n.clone())
    } else {
        Expr::ult(count.clone(), n.clone())
    };
    let next = Expr::ite(
        Expr::and(vec![Expr::bool_var("push"), room]),
        Expr::add(count.clone(), Expr::int(1)),
        Expr::ite(
            Expr::and(vec![
                Expr::bool_var("pop"),
                Expr::ugt(count.clone(), Expr::int(0)),
            ]),
            Expr::sub(count.clone(), Expr::int(1)),
            count,
        ),
    );
    let ts = shell(
        "capacity-counter",
        vec![var("count", Sort::Int)],
        vec![var("push", Sort::Bool), var("pop", Sort::Bool)],
        vec![("count".into(), Expr::int(0))],
        vec![("count".into(), next)],
        BTreeMap::new(),
    );
    ParametricSystem::new(ts, vec![var("N", Sort::Int)], Expr::uge(n, Expr::int(1))).unwrap()
}

fn capacity_bad() -> Expr {
    Expr::or(vec![
        Expr::ult(Expr::int_var("count"), Expr::int(0)),
        Expr::ugt(Expr::int_var("count"), Expr::int_var("N")),
    ])
}

#[test]
fn parametric_invariant_synthesized_for_all_n() {
    if !solver_gate("parametric_invariant_synthesized") {
        return;
    }
    let sys = capacity_counter(false);
    let synth =
        synthesize_parametric_invariant(&sys, &capacity_bad(), &InvariantSynthOptions::default())
            .unwrap();
    println!("{}", synth.summary());
    assert!(synth.proven(), "{}", synth.summary());
    // The relational bound is in the synthesized set.
    let bounds = [
        Expr::ule(Expr::int_var("count"), Expr::int_var("N")),
        Expr::uge(Expr::int_var("N"), Expr::int_var("count")),
        Expr::not(Expr::ugt(Expr::int_var("count"), Expr::int_var("N"))),
    ];
    assert!(
        bounds.iter().any(|b| synth.kept.contains(b)),
        "kept {:?} lacks count <= N",
        synth.kept
    );
    // Differential: exhaustive reachable states of every
    // instance N=1..=6 satisfy the synthesized invariant
    // (parameter substituted) and never bad.
    for n in 1..=6u128 {
        let inst = sys
            .instantiate(&BTreeMap::from([("N".to_string(), n)]))
            .unwrap();
        let inv = synth
            .invariant
            .subst(&BTreeMap::from([("N".to_string(), Expr::int(n as i128))]));
        let init = inst.initial_state();
        let mut seen = BTreeSet::from([init["count"]]);
        let mut queue = VecDeque::from([init]);
        while let Some(state) = queue.pop_front() {
            assert_ne!(
                inv.eval(&state),
                0,
                "N={n} state {state:?} breaks invariant"
            );
            assert!(state["count"] <= n);
            for bits in 0..4u128 {
                let inputs = BTreeMap::from([
                    ("push".to_string(), bits & 1),
                    ("pop".to_string(), (bits >> 1) & 1),
                ]);
                let (_env, next, _out, legal, _v) = inst.eval_tick(&state, &inputs);
                assert!(legal);
                if seen.insert(next["count"]) {
                    queue.push_back(next);
                }
            }
        }
        assert_eq!(seen, (0..=n).collect::<BTreeSet<_>>());
    }
}

#[test]
fn parametric_invariant_mutation_and_seed() {
    if !solver_gate("parametric_invariant_mutation") {
        return;
    }
    // Unsafe counter: no pool invariant discharges, and
    // the verdict names the pool, not the property.
    let sys = capacity_counter(true);
    let synth =
        synthesize_parametric_invariant(&sys, &capacity_bad(), &InvariantSynthOptions::default())
            .unwrap();
    println!("unsafe: {}", synth.summary());
    assert!(!synth.proven());
    assert_eq!(synth.verdict, InvariantSynthVerdict::NoInvariantWithinPool);

    // Seed material is a candidate, never assumed: a
    // false seed conjunct (count <= 0) drops, the true
    // conjunct participates, synthesis still proves.
    let sys = capacity_counter(false);
    let seeded = synthesize_parametric_invariant(
        &sys,
        &capacity_bad(),
        &InvariantSynthOptions {
            seed: Some(Expr::and(vec![
                Expr::ule(Expr::int_var("count"), Expr::int_var("N")),
                Expr::ule(Expr::int_var("count"), Expr::int(0)),
            ])),
            ..Default::default()
        },
    )
    .unwrap();
    println!("seeded: {}", seeded.summary());
    assert!(seeded.proven(), "{}", seeded.summary());
    assert!(
        !seeded
            .kept
            .contains(&Expr::ule(Expr::int_var("count"), Expr::int(0))),
        "false seed conjunct must drop"
    );
}

fn gf(p: Prop) -> Prop {
    Prop::StrongAlways(Box::new(Prop::StrongEventually(Box::new(p))))
}

/// Gated reload counter (Büchi suite shape): count
/// cycles 3..0 on en ticks; grant is count == 0.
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
    let leaves = BTreeMap::from([
        ("grant".to_string(), Expr::eq(count, Expr::int(0))),
        (
            "en".to_string(),
            Expr::eq(Expr::int_var("en"), Expr::int(1)),
        ),
    ]);
    shell(
        "gated-counter",
        vec![var("count", Sort::Int)],
        vec![var("en", Sort::Int)],
        vec![("count".into(), Expr::int(3))],
        vec![("count".into(), next)],
        leaves,
    )
}

#[test]
fn buchi_invariant_and_rank_synthesized() {
    if !solver_gate("buchi_invariant_synthesized") {
        return;
    }
    let ts = gated_counter_ts();
    let prop = gf(Prop::leaf("grant"));
    let fairness = vec![("fair: GF en".to_string(), gf(Prop::leaf("en")))];
    let synth =
        synthesize_buchi_invariant(&ts, &prop, &fairness, &InvariantSynthOptions::default())
            .unwrap();
    println!("{}", synth.summary());
    assert!(synth.proven(), "{}", synth.summary());
    assert!(synth.rank.as_ref().unwrap().proven());

    // Differential: every reachable product state
    // (system count x automaton state, BFS over en and
    // automaton transitions consistent with the atoms)
    // satisfies the synthesized invariant.
    let aut = buchi_automaton(&prop, &fairness).unwrap();
    let grant_atom = aut
        .atoms
        .iter()
        .position(|a| format!("{a:?}").contains("grant"))
        .expect("grant atom");
    let en_atom = 1 - grant_atom;
    let mut seen: BTreeSet<(u128, usize)> = BTreeSet::new();
    let mut queue: VecDeque<(u128, usize)> = VecDeque::new();
    for &s in &aut.initial {
        // Initial product state: count=3 (no grant), en free.
        if !aut.states[s].atom_values[grant_atom] && seen.insert((3, s)) {
            queue.push_back((3, s));
        }
    }
    assert!(!queue.is_empty());
    while let Some((count, s)) = queue.pop_front() {
        let env = BTreeMap::from([
            ("count".to_string(), count),
            (BUCHI_STATE_VAR.to_string(), s as u128),
        ]);
        assert_ne!(
            synth.invariant.eval(&env),
            0,
            "reachable product state count={count} buchi={s} breaks invariant"
        );
        for en in 0..2u128 {
            if aut.states[s].atom_values[en_atom] != (en == 1) {
                continue;
            }
            let next_count = if en == 0 {
                count
            } else if count == 0 {
                3
            } else {
                count - 1
            };
            for &s2 in &aut.transitions[s] {
                if aut.states[s2].atom_values[grant_atom] == (next_count == 0)
                    && seen.insert((next_count, s2))
                {
                    queue.push_back((next_count, s2));
                }
            }
        }
    }
    println!("reachable product states checked: {}", seen.len());

    // Mutation: dropping fairness must not prove.
    let synth =
        synthesize_buchi_invariant(&ts, &prop, &[], &InvariantSynthOptions::default()).unwrap();
    println!("no fairness: {}", synth.summary());
    assert!(!synth.proven(), "unfair gated counter must not prove");
}

#[test]
fn inv_synth_refusals_named() {
    // Predicate reading an input refuses by name.
    let sys = capacity_counter(false);
    let e = synthesize_parametric_invariant(
        &sys,
        &capacity_bad(),
        &InvariantSynthOptions {
            predicates: vec![Expr::bool_var("push")],
            ..Default::default()
        },
    )
    .unwrap_err();
    assert!(e.contains("push") && e.contains("refused by name"), "{e}");
    // Pool cap refuses by name.
    let e = synthesize_parametric_invariant(
        &sys,
        &capacity_bad(),
        &InvariantSynthOptions {
            max_predicates: 2,
            ..Default::default()
        },
    )
    .unwrap_err();
    assert!(e.contains("max_predicates"), "{e}");
    // Seed reading an unknown variable refuses by name.
    let ts = gated_counter_ts();
    let e = synthesize_buchi_invariant(
        &ts,
        &gf(Prop::leaf("grant")),
        &[],
        &InvariantSynthOptions {
            seed: Some(Expr::uge(Expr::int_var("nope"), Expr::int(0))),
            ..Default::default()
        },
    )
    .unwrap_err();
    assert!(e.contains("nope"), "{e}");
}
