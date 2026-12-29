//! IC3 relational strengthening: auto-derived
//! relational predicates (pairwise order/offset/sum,
//! constant bounds) over the cone of `bad`, so a
//! relational invariant is discovered without user
//! predicates or seed material. Differential oracle:
//! concrete reachable states satisfy the discovered
//! invariant; mutation controls: unsafe variant
//! returns a replayed counterexample, derivation off
//! does not converge within the same caps, cone-external
//! state derives no predicates.

use ratchet_formal::ic3::{prove_safety_ic3, prove_safety_ic3_with, Ic3Options, Ic3Verdict};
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

fn ts_shell(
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

/// x chases y, y rises to `y_cap`. `x <= y_cap` is true
/// (for y_cap = 2) but not inductive alone; the
/// strengthening is relational: `x <= y /\ y <= 2`.
/// No seed, no user predicate: derivation must supply
/// both relations. Unsafe form y_cap = 3 reaches x = 3.
fn xy_ts(y_cap: i128) -> TransitionSystem {
    let x = Expr::int_var("x");
    let y = Expr::int_var("y");
    let inc = Expr::bool_var("inc");
    ts_shell(
        "xy-relational",
        vec![var("x", Sort::Int), var("y", Sort::Int)],
        vec![var("inc", Sort::Bool)],
        vec![("x".into(), Expr::int(0)), ("y".into(), Expr::int(0))],
        vec![
            (
                "x".into(),
                Expr::ite(
                    Expr::ult(x.clone(), y.clone()),
                    Expr::add(x.clone(), Expr::int(1)),
                    x,
                ),
            ),
            (
                "y".into(),
                Expr::ite(
                    Expr::and(vec![inc, Expr::ult(y.clone(), Expr::int(y_cap))]),
                    Expr::add(y.clone(), Expr::int(1)),
                    y,
                ),
            ),
        ],
    )
}

fn reachable(ts: &TransitionSystem, max_depth: usize) -> Vec<BTreeMap<String, u128>> {
    let key = |state: &BTreeMap<String, u128>| {
        ts.state
            .iter()
            .map(|v| state.get(&v.name).copied().unwrap_or(0))
            .collect::<Vec<_>>()
    };
    let init = ts.initial_state();
    let mut seen = BTreeSet::from([key(&init)]);
    let mut out = vec![init.clone()];
    let mut queue = VecDeque::from([(init, 0usize)]);
    while let Some((state, depth)) = queue.pop_front() {
        if depth >= max_depth {
            continue;
        }
        for bits in 0..(1usize << ts.inputs.len()) {
            let inputs: BTreeMap<String, u128> = ts
                .inputs
                .iter()
                .enumerate()
                .map(|(i, v)| (v.name.clone(), ((bits >> i) & 1) as u128))
                .collect();
            let (_env, next, _o, legal, _v) = ts.eval_tick(&state, &inputs);
            if legal && seen.insert(key(&next)) {
                out.push(next.clone());
                queue.push_back((next, depth + 1));
            }
        }
    }
    out
}

fn assert_invariant_holds_on_reachable(ts: &TransitionSystem, invariant: &Expr, bad: &Expr) {
    let reach = reachable(ts, 16);
    assert!(reach.len() >= 4, "reachable set too small: {reach:?}");
    for state in &reach {
        assert_eq!(bad.eval(state), 0, "reachable bad state {state:?}");
        assert_ne!(
            invariant.eval(state),
            0,
            "reachable state violates discovered invariant {state:?}"
        );
    }
}

#[test]
fn ic3_relational_discovers_xy_without_seed() {
    if !solver_gate("ic3_relational_discovers_xy_without_seed") {
        return;
    }
    let ts = xy_ts(2);
    let bad = Expr::ugt(Expr::int_var("x"), Expr::int(2));
    let direct = ts.prove_safety(&bad.clone().not(), &bad);
    assert!(!direct.proven(), "x<=2 must not be inductive alone");

    let report = prove_safety_ic3(&ts, &bad).unwrap();
    println!("{}", report.summary());
    for note in &report.seed_notes {
        println!("  note: {note}");
    }
    for clause in &report.clauses {
        println!("  clause: {clause}");
    }
    assert!(report.proven(), "{}", report.summary());
    // Derivation supplied the relational vocabulary.
    let derived: Vec<String> = report
        .relational_predicates
        .iter()
        .map(|p| format!("{p}"))
        .collect();
    assert!(
        derived.iter().any(|p| p == "(<= x y)"),
        "x<=y must be derived: {derived:?}"
    );
    assert!(
        derived.iter().any(|p| p == "(<= y 2)"),
        "y<=2 constant bound must be derived: {derived:?}"
    );
    assert!(
        report
            .seed_notes
            .iter()
            .any(|n| n.contains("derived") && n.contains("relational")),
        "{:?}",
        report.seed_notes
    );
    let invariant = report.invariant.clone().expect("invariant");
    assert_invariant_holds_on_reachable(&ts, &invariant, &bad);
    // Strictly stronger than safety: (x=2, y=0) is safe
    // but steps to bad, so the invariant excludes it.
    let excluded = BTreeMap::from([("x".into(), 2u128), ("y".into(), 0u128)]);
    assert_eq!(bad.eval(&excluded), 0);
    assert_eq!(
        invariant.eval(&excluded),
        0,
        "invariant must exclude the non-inductive (2,0) state"
    );

    // Mutation control: derivation off, same caps --
    // equality/atom cubes do not converge (cap Unknown,
    // never a proof).
    let options = Ic3Options {
        relational_predicates: false,
        max_frames: 4,
        max_clauses: 64,
        ..Ic3Options::default()
    };
    let report = prove_safety_ic3_with(&ts, &bad, &options).unwrap();
    println!("derivation off: {}", report.summary());
    assert!(report.relational_predicates.is_empty());
    assert!(!report.proven(), "{}", report.summary());
    match &report.verdict {
        Ic3Verdict::Unknown(why) => {
            assert!(why.contains("cap"), "{why}");
        }
        other => panic!("expected cap Unknown with derivation off, got {other:?}"),
    }
}

#[test]
fn ic3_relational_unsafe_mutation_counterexample() {
    if !solver_gate("ic3_relational_unsafe_mutation_counterexample") {
        return;
    }
    // y rises to 3: x reaches 3. Derived predicates
    // must not manufacture a proof of a false property.
    let ts = xy_ts(3);
    let bad = Expr::ugt(Expr::int_var("x"), Expr::int(2));
    assert!(
        reachable(&ts, 8).iter().any(|s| s["x"] > 2),
        "oracle must reach bad in the unsafe form"
    );
    let report = prove_safety_ic3(&ts, &bad).unwrap();
    println!("{}", report.summary());
    let cex = match &report.verdict {
        Ic3Verdict::Counterexample(cex) => cex,
        other => panic!(
            "expected counterexample, got {other:?}: {}",
            report.summary()
        ),
    };
    // Independent replay.
    let mut state = ts.initial_state();
    assert_eq!(state, cex.states[0]);
    for (i, inputs) in cex.inputs.iter().enumerate() {
        let (_env, next, _o, legal, _v) = ts.eval_tick(&state, inputs);
        assert!(legal, "tick {i} illegal");
        assert_eq!(next, cex.states[i + 1], "tick {i} next state");
        state = next;
    }
    assert_ne!(bad.eval(&state), 0, "last state must be bad");
}

#[test]
fn ic3_relational_lag_and_sum() {
    if !solver_gate("ic3_relational_lag_and_sum") {
        return;
    }
    // Producer/consumer lag: y rises while y <= x, x
    // rises while x < y. Invariant x <= y <= x + 1;
    // bad is the relational x > y itself. The offset
    // predicate y <= x + 1 must be derived (state order
    // is x, y, so this is the reverse-direction lag).
    let x = Expr::int_var("x");
    let y = Expr::int_var("y");
    let go = Expr::bool_var("go");
    let ts = ts_shell(
        "lag",
        vec![var("x", Sort::Int), var("y", Sort::Int)],
        vec![var("go", Sort::Bool)],
        vec![("x".into(), Expr::int(0)), ("y".into(), Expr::int(0))],
        vec![
            (
                "x".into(),
                Expr::ite(
                    Expr::and(vec![go.clone(), Expr::ult(x.clone(), y.clone())]),
                    Expr::add(x.clone(), Expr::int(1)),
                    x.clone(),
                ),
            ),
            (
                "y".into(),
                Expr::ite(
                    Expr::and(vec![go, Expr::ule(y.clone(), x.clone())]),
                    Expr::add(y.clone(), Expr::int(1)),
                    y.clone(),
                ),
            ),
        ],
    );
    let bad = Expr::ugt(x.clone(), y.clone());
    let report = prove_safety_ic3(&ts, &bad).unwrap();
    println!("lag: {}", report.summary());
    for clause in &report.clauses {
        println!("  clause: {clause}");
    }
    assert!(report.proven(), "{}", report.summary());
    let derived: Vec<String> = report
        .relational_predicates
        .iter()
        .map(|p| format!("{p}"))
        .collect();
    assert!(
        derived.iter().any(|p| p == "(<= y (+ x 1))"),
        "reverse lag y<=x+1 must be derived: {derived:?}"
    );
    let invariant = report.invariant.clone().expect("invariant");
    assert_invariant_holds_on_reachable(&ts, &invariant, &bad);
    // The discovered clause is the relational
    // invariant itself: x <= y is inductive here (x
    // rises only while x < y; y rises only while
    // y <= x, i.e. at x == y where x holds).
    assert!(
        report.clauses.iter().any(|c| format!("{c}") == "(<= x y)"),
        "clauses: {:?}",
        report.clauses
    );

    // Sum bound: x increments while x + y < 4, y only
    // rises to 4 and never falls. Bad x > 4 needs
    // x + y <= 4 (with y >= 0) -- a sum relation, not
    // a per-variable bound: (x=4, y=-1) satisfies every
    // per-variable bound the cone mentions and steps
    // to bad.
    let x = Expr::int_var("x");
    let y = Expr::int_var("y");
    let inc = Expr::bool_var("inc");
    let ts = ts_shell(
        "sum-bound",
        vec![var("x", Sort::Int), var("y", Sort::Int)],
        vec![var("inc", Sort::Bool)],
        vec![("x".into(), Expr::int(0)), ("y".into(), Expr::int(0))],
        vec![
            (
                "x".into(),
                Expr::ite(
                    Expr::ult(Expr::add(x.clone(), y.clone()), Expr::int(4)),
                    Expr::add(x.clone(), Expr::int(1)),
                    x.clone(),
                ),
            ),
            (
                "y".into(),
                Expr::ite(
                    Expr::and(vec![inc, Expr::ult(y.clone(), Expr::int(4))]),
                    Expr::add(y.clone(), Expr::int(1)),
                    y.clone(),
                ),
            ),
        ],
    );
    let bad = Expr::ugt(x.clone(), Expr::int(4));
    let report = prove_safety_ic3(&ts, &bad).unwrap();
    println!("sum: {}", report.summary());
    for clause in &report.clauses {
        println!("  clause: {clause}");
    }
    assert!(report.proven(), "{}", report.summary());
    let derived: Vec<String> = report
        .relational_predicates
        .iter()
        .map(|p| format!("{p}"))
        .collect();
    assert!(
        derived.iter().any(|p| p == "(<= (+ x y) 4)"),
        "sum bound x+y<=4 must be derived: {derived:?}"
    );
    let invariant = report.invariant.clone().expect("invariant");
    assert_invariant_holds_on_reachable(&ts, &invariant, &bad);
    let excluded = BTreeMap::from([("x".into(), 4u128), ("y".into(), (-1i128) as u128)]);
    assert_eq!(bad.eval(&excluded), 0);
    assert_eq!(
        invariant.eval(&excluded),
        0,
        "invariant must exclude (4,-1), which steps to bad"
    );
}

#[test]
fn ic3_relational_bv_and_cone_exclusion() {
    if !solver_gate("ic3_relational_bv_and_cone_exclusion") {
        return;
    }
    // BV8 form of xy, plus cone-external noise state z
    // (unbounded Int counter) that derivation must not
    // touch: no derived predicate mentions z.
    let x = Expr::bv_var("x", 8);
    let y = Expr::bv_var("y", 8);
    let z = Expr::int_var("z");
    let inc = Expr::bool_var("inc");
    let ts = ts_shell(
        "xy-bv-noise",
        vec![
            var("x", Sort::Bv(8)),
            var("y", Sort::Bv(8)),
            var("z", Sort::Int),
        ],
        vec![var("inc", Sort::Bool)],
        vec![
            ("x".into(), Expr::bv(0, 8)),
            ("y".into(), Expr::bv(0, 8)),
            ("z".into(), Expr::int(0)),
        ],
        vec![
            (
                "x".into(),
                Expr::ite(
                    Expr::ult(x.clone(), y.clone()),
                    Expr::add(x.clone(), Expr::bv(1, 8)),
                    x.clone(),
                ),
            ),
            (
                "y".into(),
                Expr::ite(
                    Expr::and(vec![inc, Expr::ult(y.clone(), Expr::bv(2, 8))]),
                    Expr::add(y.clone(), Expr::bv(1, 8)),
                    y.clone(),
                ),
            ),
            ("z".into(), Expr::add(z, Expr::int(1))),
        ],
    );
    let bad = Expr::ugt(x.clone(), Expr::bv(2, 8));
    let report = prove_safety_ic3(&ts, &bad).unwrap();
    println!("bv: {}", report.summary());
    assert!(report.proven(), "{}", report.summary());
    assert!(
        !report.relational_predicates.is_empty(),
        "BV relational predicates must be derived"
    );
    for pred in &report.relational_predicates {
        let mut free = BTreeMap::new();
        pred.free_vars(&mut free);
        assert!(
            !free.contains_key("z"),
            "cone-external z leaked into derived predicate {pred}"
        );
    }
    let invariant = report.invariant.clone().expect("invariant");
    assert_invariant_holds_on_reachable(&ts, &invariant, &bad);
}

#[test]
fn ic3_relational_caps_refusals_dedup() {
    if !solver_gate("ic3_relational_caps_refusals_dedup") {
        return;
    }
    let ts = xy_ts(2);
    let bad = Expr::ugt(Expr::int_var("x"), Expr::int(2));

    // Cap truncation is noted, never silent.
    let options = Ic3Options {
        max_relational_predicates: 2,
        // Bound the search: with only the two order
        // predicates the strengthening cannot close, and
        // this leg checks truncation reporting, not
        // convergence.
        max_frames: 3,
        max_clauses: 32,
        ..Ic3Options::default()
    };
    let report = prove_safety_ic3_with(&ts, &bad, &options).unwrap();
    println!("capped: {}", report.summary());
    assert_eq!(report.relational_predicates.len(), 2);
    assert!(
        report
            .seed_notes
            .iter()
            .any(|n| n.contains("truncated at max_relational_predicates 2")),
        "{:?}",
        report.seed_notes
    );

    // User-supplied x <= y keeps user rank and is not
    // duplicated in the derived list.
    let options = Ic3Options {
        predicates: vec![Expr::ule(Expr::int_var("x"), Expr::int_var("y"))],
        ..Ic3Options::default()
    };
    let report = prove_safety_ic3_with(&ts, &bad, &options).unwrap();
    assert!(report.proven(), "{}", report.summary());
    assert!(
        !report
            .relational_predicates
            .iter()
            .any(|p| format!("{p}") == "(<= x y)"),
        "user predicate duplicated as derived"
    );
    assert_eq!(
        report
            .predicates
            .iter()
            .filter(|p| format!("{p}") == "(<= x y)")
            .count(),
        1,
        "vocabulary must carry x<=y exactly once"
    );

    // Named refusals: cap 0 with derivation on, cap
    // over the hard limit.
    let options = Ic3Options {
        max_relational_predicates: 0,
        ..Ic3Options::default()
    };
    let err = prove_safety_ic3_with(&ts, &bad, &options).unwrap_err();
    assert!(err.contains("max_relational_predicates 0"), "{err}");
    let options = Ic3Options {
        max_relational_predicates: 129,
        ..Ic3Options::default()
    };
    let err = prove_safety_ic3_with(&ts, &bad, &options).unwrap_err();
    assert!(err.contains("over cap 128"), "{err}");
}
