//! Parametric (`∀N`) safety (2026-12-28): capacity /
//! threshold templates proved for every parameter in
//! the domain at once, differential-checked against
//! concrete instantiations (exhaustive reachable-state
//! oracle + per-instance induction), with unsafe /
//! weak-invariant / vacuous-domain mutations and named
//! refusals. Tool/solver absence is skip-with-lines
//! (failure under the REQUIRE gates).

use ratchet_formal::parametric::{
    check_parametric_bmc, prove_safety_parametric, prove_safety_parametric_with,
    ParametricBmcVerdict, ParametricOptions, ParametricSystem, ParametricVerdict,
};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::solver::{EngineKind, SolverConfig};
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

/// Capacity counter template: `count` in `0..=N`, push
/// increments below `N`, pop decrements above 0. The
/// unsafe mutation pushes at `count <= N`, reaching
/// `N + 1` for every `N`.
fn capacity_counter(unsafe_form: bool) -> ParametricSystem {
    let count = Expr::int_var("count");
    let n = Expr::int_var("N");
    let push = Expr::bool_var("push");
    let pop = Expr::bool_var("pop");
    let room = if unsafe_form {
        Expr::ule(count.clone(), n.clone())
    } else {
        Expr::ult(count.clone(), n.clone())
    };
    let next = Expr::ite(
        Expr::and(vec![push, room]),
        Expr::add(count.clone(), Expr::int(1)),
        Expr::ite(
            Expr::and(vec![pop, Expr::ugt(count.clone(), Expr::int(0))]),
            Expr::sub(count.clone(), Expr::int(1)),
            count,
        ),
    );
    let ts = shell(
        if unsafe_form {
            "capacity-counter-unsafe"
        } else {
            "capacity-counter"
        },
        vec![var("count", Sort::Int)],
        vec![var("push", Sort::Bool), var("pop", Sort::Bool)],
        vec![("count".into(), Expr::int(0))],
        vec![("count".into(), next)],
    );
    ParametricSystem::new(
        ts,
        vec![var("N", Sort::Int)],
        Expr::uge(n, Expr::int(1)),
    )
    .unwrap()
}

fn capacity_invariant() -> Expr {
    Expr::and(vec![
        Expr::uge(Expr::int_var("count"), Expr::int(0)),
        Expr::ule(Expr::int_var("count"), Expr::int_var("N")),
    ])
}

fn capacity_bad() -> Expr {
    Expr::or(vec![
        Expr::ult(Expr::int_var("count"), Expr::int(0)),
        Expr::ugt(Expr::int_var("count"), Expr::int_var("N")),
    ])
}

/// Exhaustive reachable counts of an instantiated
/// counter under every push/pop combination.
fn reachable_counts(ts: &TransitionSystem) -> BTreeSet<u128> {
    let init = ts.initial_state();
    let mut seen = BTreeSet::from([init["count"]]);
    let mut queue = VecDeque::from([init]);
    while let Some(state) = queue.pop_front() {
        for bits in 0..4u128 {
            let inputs = BTreeMap::from([
                ("push".to_string(), bits & 1),
                ("pop".to_string(), (bits >> 1) & 1),
            ]);
            let (_env, next, _out, legal, _violated) = ts.eval_tick(&state, &inputs);
            assert!(legal);
            if seen.insert(next["count"]) {
                queue.push_back(next);
            }
        }
    }
    seen
}

#[test]
fn parametric_capacity_proven_for_all_n() {
    if !solver_gate("parametric_capacity_proven_for_all_n") {
        return;
    }
    let sys = capacity_counter(false);
    let report = prove_safety_parametric(&sys, &capacity_invariant(), &capacity_bad()).unwrap();
    println!("{}", report.summary());
    assert!(report.proven(), "{}", report.summary());
    assert_eq!(
        report
            .obligations
            .iter()
            .map(|o| o.name)
            .collect::<Vec<_>>(),
        vec!["domain", "base", "safety", "step"]
    );
    // Domain leg SAT (non-vacuous), proof legs pair-UNSAT.
    assert!(report.obligations[0].results.iter().all(|r| r.is_sat()));
    for obligation in &report.obligations[1..] {
        assert!(
            obligation.results.iter().all(|r| r.is_unsat()),
            "{} not pair-UNSAT: {:?}",
            obligation.name,
            obligation.results
        );
    }

    // Differential: every concrete instance N=1..=8
    // reaches exactly 0..=N, satisfies the instantiated
    // invariant, and discharges per-instance induction.
    for n in 1..=8u128 {
        let inst = sys
            .instantiate(&BTreeMap::from([("N".to_string(), n)]))
            .unwrap();
        assert_eq!(inst.name, format!("capacity-counter[N={n}]"));
        assert_eq!(
            reachable_counts(&inst),
            (0..=n).collect::<BTreeSet<_>>(),
            "N={n} reachable counts"
        );
        let inv = Expr::and(vec![
            Expr::uge(Expr::int_var("count"), Expr::int(0)),
            Expr::ule(Expr::int_var("count"), Expr::int(n as i128)),
        ]);
        let bad = Expr::or(vec![
            Expr::ult(Expr::int_var("count"), Expr::int(0)),
            Expr::ugt(Expr::int_var("count"), Expr::int(n as i128)),
        ]);
        let proof = inst.prove_safety(&inv, &bad);
        assert!(proof.proven(), "N={n} instance: {}", proof.summary());
    }

    // Bounded companion: no bad tick within 6, any N.
    let bmc = check_parametric_bmc(&sys, 6, &capacity_bad()).unwrap();
    println!("{}", bmc.summary());
    assert!(
        matches!(bmc.verdict, ParametricBmcVerdict::NoBadWithinBound),
        "{}",
        bmc.summary()
    );
}

#[test]
fn parametric_mutations_witness_and_counterexample() {
    if !solver_gate("parametric_mutations_witness_and_counterexample") {
        return;
    }
    // Unsafe push guard: induction fails, witness
    // replays at its named N; BMC finds a reachable
    // counterexample and replays it.
    let sys = capacity_counter(true);
    let report = prove_safety_parametric(&sys, &capacity_invariant(), &capacity_bad()).unwrap();
    println!("{}", report.summary());
    match &report.verdict {
        ParametricVerdict::NotProven(w) => {
            assert!(w.parameters["N"] >= 1, "{}", w.summary());
        }
        other => panic!("unsafe template must not prove: {other:?}"),
    }
    let bmc = check_parametric_bmc(&sys, 8, &capacity_bad()).unwrap();
    println!("{}", bmc.summary());
    match &bmc.verdict {
        ParametricBmcVerdict::Counterexample(cex) => {
            let n = cex.parameters["N"];
            assert!(n >= 1);
            // Replay independently: instantiated trace is
            // legal, init-exact, and bad first at bad_cycle.
            let inst = sys.instantiate(&cex.parameters).unwrap();
            assert_eq!(cex.states[0], inst.initial_state());
            for (t, inputs) in cex.inputs.iter().enumerate() {
                let (_env, next, _out, legal, _violated) =
                    inst.eval_tick(&cex.states[t], inputs);
                assert!(legal, "tick {t} illegal");
                assert_eq!(next, cex.states[t + 1], "tick {t} next state");
                let bad = cex.states[t]["count"] > n;
                if t < cex.bad_cycle {
                    assert!(!bad, "tick {t} bad before first bad cycle");
                }
                if t == cex.bad_cycle {
                    assert!(bad, "tick {t} must be the first bad tick");
                }
            }
        }
        other => panic!("unsafe template must yield a counterexample: {other:?}"),
    }

    // Weak invariant (count <= N+1) on the safe template:
    // safety leg fails on an unreachable state. The
    // verdict is an induction witness, not a reachable
    // counterexample -- BMC still finds no bad tick.
    let safe = capacity_counter(false);
    let weak = Expr::and(vec![
        Expr::uge(Expr::int_var("count"), Expr::int(0)),
        Expr::ule(
            Expr::int_var("count"),
            Expr::add(Expr::int_var("N"), Expr::int(1)),
        ),
    ]);
    let report = prove_safety_parametric(&safe, &weak, &capacity_bad()).unwrap();
    println!("{}", report.summary());
    match &report.verdict {
        ParametricVerdict::NotProven(w) => assert_eq!(w.leg, "safety"),
        other => panic!("weak invariant must fail safety leg: {other:?}"),
    }
    let bmc = check_parametric_bmc(&safe, 8, &capacity_bad()).unwrap();
    assert!(matches!(
        bmc.verdict,
        ParametricBmcVerdict::NoBadWithinBound
    ));

    // Vacuous domain: N >= 1 and N < 1 proves nothing.
    let mut vacuous = capacity_counter(false);
    vacuous.domain = Expr::and(vec![
        Expr::uge(Expr::int_var("N"), Expr::int(1)),
        Expr::ult(Expr::int_var("N"), Expr::int(1)),
    ]);
    let report =
        prove_safety_parametric(&vacuous, &capacity_invariant(), &capacity_bad()).unwrap();
    println!("{}", report.summary());
    assert!(matches!(report.verdict, ParametricVerdict::VacuousDomain));
    assert!(!report.proven());
    let bmc = check_parametric_bmc(&vacuous, 4, &capacity_bad()).unwrap();
    assert!(matches!(bmc.verdict, ParametricBmcVerdict::VacuousDomain));
}

#[test]
fn parametric_two_params_and_bv_threshold() {
    if !solver_gate("parametric_two_params_and_bv_threshold") {
        return;
    }
    // Two parameters with a relational domain: counter
    // capped at N, bad above M, 1 <= N <= M.
    let mut sys = capacity_counter(false);
    sys.params.push(var("M", Sort::Int));
    sys.domain = Expr::and(vec![
        Expr::uge(Expr::int_var("N"), Expr::int(1)),
        Expr::ule(Expr::int_var("N"), Expr::int_var("M")),
    ]);
    let bad = Expr::ugt(Expr::int_var("count"), Expr::int_var("M"));
    let report = prove_safety_parametric(&sys, &capacity_invariant(), &bad).unwrap();
    println!("{}", report.summary());
    assert!(report.proven(), "{}", report.summary());
    let inst = sys
        .instantiate(&BTreeMap::from([
            ("N".to_string(), 3),
            ("M".to_string(), 5),
        ]))
        .unwrap();
    assert_eq!(reachable_counts(&inst), (0..=3).collect::<BTreeSet<_>>());
    // Outside the relational domain refuses by name.
    let err = sys
        .instantiate(&BTreeMap::from([
            ("N".to_string(), 5),
            ("M".to_string(), 3),
        ]))
        .unwrap_err();
    assert!(err.contains("outside the domain"), "{err}");

    // BV threshold parameter: 8-bit count increments
    // below `limit`, invariant count <= limit, for every
    // limit <= 200. (The width is fixed; the threshold
    // value is the parameter.)
    let count = Expr::bv_var("count", 8);
    let limit = Expr::bv_var("limit", 8);
    let en = Expr::bool_var("en");
    let next = Expr::ite(
        Expr::and(vec![en, Expr::ult(count.clone(), limit.clone())]),
        Expr::add(count.clone(), Expr::bv(1, 8)),
        count,
    );
    let ts = shell(
        "bv-threshold",
        vec![var("count", Sort::Bv(8))],
        vec![var("en", Sort::Bool)],
        vec![("count".into(), Expr::bv(0, 8))],
        vec![("count".into(), next)],
    );
    let sys = ParametricSystem::new(
        ts,
        vec![var("limit", Sort::Bv(8))],
        Expr::ule(limit.clone(), Expr::bv(200, 8)),
    )
    .unwrap();
    let inv = Expr::ule(Expr::bv_var("count", 8), limit.clone());
    let bad = Expr::ugt(Expr::bv_var("count", 8), limit);
    let report = prove_safety_parametric(&sys, &inv, &bad).unwrap();
    println!("{}", report.summary());
    assert!(report.proven(), "{}", report.summary());
    // Differential instance: limit=3 reaches exactly 0..=3.
    let inst = sys
        .instantiate(&BTreeMap::from([("limit".to_string(), 3)]))
        .unwrap();
    let mut state = inst.initial_state();
    let mut reached = BTreeSet::from([state["count"]]);
    for _ in 0..8 {
        let (_env, next, _out, legal, _violated) = inst.eval_tick(
            &state,
            &BTreeMap::from([("en".to_string(), 1)]),
        );
        assert!(legal);
        reached.insert(next["count"]);
        state = next;
    }
    assert_eq!(reached, (0..=3).collect::<BTreeSet<_>>());
    // BV value that does not fit refuses by name.
    let err = sys
        .instantiate(&BTreeMap::from([("limit".to_string(), 256)]))
        .unwrap_err();
    assert!(err.contains("does not fit"), "{err}");
}

#[test]
fn parametric_refusals_and_single_engine() {
    // Refusals need no solver.
    let base = capacity_counter(false);

    // Parameter collides with state.
    let err = ParametricSystem::new(
        base.ts.clone(),
        vec![var("count", Sort::Int)],
        Expr::Bool(true),
    )
    .unwrap_err();
    assert!(err.contains("collides"), "{err}");

    // Domain reads state.
    let err = ParametricSystem::new(
        base.ts.clone(),
        vec![var("N", Sort::Int)],
        Expr::uge(Expr::int_var("count"), Expr::int(0)),
    )
    .unwrap_err();
    assert!(err.contains("domain") && err.contains("not in scope"), "{err}");

    // No parameters / duplicate parameters.
    let err = ParametricSystem::new(base.ts.clone(), vec![], Expr::Bool(true)).unwrap_err();
    assert!(err.contains("no parameters"), "{err}");
    let err = ParametricSystem::new(
        base.ts.clone(),
        vec![var("N", Sort::Int), var("N", Sort::Int)],
        Expr::Bool(true),
    )
    .unwrap_err();
    assert!(err.contains("duplicate parameter"), "{err}");

    // Datatype parameter.
    let err = ParametricSystem::new(
        base.ts.clone(),
        vec![var("N", Sort::Data("List"))],
        Expr::Bool(true),
    )
    .unwrap_err();
    assert!(err.contains("datatype"), "{err}");

    // Invariant reads an input; bad reads an unknown;
    // quantifier invariant.
    let err = prove_safety_parametric_with(
        &base,
        &Expr::bool_var("push"),
        &capacity_bad(),
        &ParametricOptions::default(),
    )
    .unwrap_err();
    assert!(err.contains("invariant"), "{err}");
    let err = prove_safety_parametric_with(
        &base,
        &capacity_invariant(),
        &Expr::bool_var("nope"),
        &ParametricOptions::default(),
    )
    .unwrap_err();
    assert!(err.contains("bad"), "{err}");
    let err = prove_safety_parametric_with(
        &base,
        &Expr::forall(
            vec![("i".to_string(), Sort::Int)],
            Expr::uge(Expr::int_var("i"), Expr::int(0)),
        ),
        &capacity_bad(),
        &ParametricOptions::default(),
    )
    .unwrap_err();
    assert!(err.contains("quantifier"), "{err}");

    // Instantiation shape: missing / extra / outside domain.
    let err = base.instantiate(&BTreeMap::new()).unwrap_err();
    assert!(err.contains("missing parameter"), "{err}");
    let err = base
        .instantiate(&BTreeMap::from([
            ("N".to_string(), 4),
            ("M".to_string(), 4),
        ]))
        .unwrap_err();
    assert!(err.contains("not a parameter"), "{err}");
    let err = base
        .instantiate(&BTreeMap::from([("N".to_string(), 0)]))
        .unwrap_err();
    assert!(err.contains("outside the domain"), "{err}");

    // BMC depth cap.
    let err = ratchet_formal::parametric::check_parametric_bmc_with(
        &base,
        0,
        &capacity_bad(),
        &ParametricOptions::default(),
    )
    .unwrap_err();
    assert!(err.contains("depth"), "{err}");
    let err = ratchet_formal::parametric::check_parametric_bmc_with(
        &base,
        129,
        &capacity_bad(),
        &ParametricOptions::default(),
    )
    .unwrap_err();
    assert!(err.contains("depth"), "{err}");

    // Explicit single-engine policy proves and is named.
    if !solver_gate("parametric_refusals_and_single_engine") {
        return;
    }
    let options = ParametricOptions {
        solver: SolverConfig::single(EngineKind::Z3),
    };
    let report =
        prove_safety_parametric_with(&base, &capacity_invariant(), &capacity_bad(), &options)
            .unwrap();
    println!("{}", report.summary());
    assert!(report.proven(), "{}", report.summary());
    assert!(
        report.solver_description.contains("single"),
        "{}",
        report.solver_description
    );
}
