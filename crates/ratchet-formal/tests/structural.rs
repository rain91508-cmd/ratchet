//! Structural (`∀N`) family-length safety
//! (2026-12-30): replicated slots proved for every
//! length at once, differential-checked against
//! concrete instantiations (exhaustive reachable-state
//! oracle + hand simulator), with unsafe /
//! weak-invariant / vacuous-domain mutations, BMC
//! counterexample replay, a bitvector-field family,
//! signoff adapters, and named refusals. Tool/solver
//! absence is skip-with-lines (failure under the
//! REQUIRE gates).

use ratchet_formal::signoff::{SignoffBundle, SignoffObligationStatus};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::solver_gate;
use ratchet_formal::structural::{
    check_structural_bmc, prove_safety_structural, prove_safety_structural_with, FamilyField,
    StructuralBmcVerdict, StructuralOptions, StructuralProperty, StructuralSystem,
    StructuralVerdict,
};
use ratchet_formal::ts::Var;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

fn var(name: &str, sort: Sort) -> Var {
    Var {
        name: name.into(),
        sort,
    }
}

/// `N` slots, each occupied or not with an age that
/// saturates at the scalar parameter `LIMIT`; a shared
/// `clear` empties every slot and a scalar `epoch`
/// counts ticks. The unsafe mutation drops the
/// saturation, so age reaches `LIMIT + 1` at every
/// length.
fn slots(unsafe_form: bool) -> StructuralSystem {
    let occ = Expr::bool_var("occ");
    let age = Expr::int_var("age");
    let limit = Expr::int_var("LIMIT");
    let fill = Expr::bool_var("fill");
    let drain = Expr::bool_var("drain");
    let clear = Expr::bool_var("clear");
    let stays = Expr::and(vec![
        occ.clone(),
        drain.clone().not(),
        fill.clone().not(),
        clear.clone().not(),
    ]);
    let aged = if unsafe_form {
        Expr::add(age.clone(), Expr::int(1))
    } else {
        Expr::ite(
            Expr::ult(age.clone(), limit.clone()),
            Expr::add(age.clone(), Expr::int(1)),
            limit.clone(),
        )
    };
    StructuralSystem::new(StructuralSystem {
        name: if unsafe_form { "slots-unsafe" } else { "slots" }.into(),
        size_param: "N".into(),
        params: vec![var("LIMIT", Sort::Int)],
        domain: Expr::and(vec![
            Expr::uge(Expr::int_var("N"), Expr::int(1)),
            Expr::uge(limit.clone(), Expr::int(0)),
        ]),
        scalar_state: vec![var("epoch", Sort::Int)],
        scalar_init: vec![("epoch".into(), Expr::int(0))],
        scalar_next: vec![(
            "epoch".into(),
            Expr::add(Expr::int_var("epoch"), Expr::int(1)),
        )],
        shared_inputs: vec![var("clear", Sort::Bool)],
        family_inputs: vec![var("fill", Sort::Bool), var("drain", Sort::Bool)],
        fields: vec![
            FamilyField {
                name: "occ".into(),
                sort: Sort::Bool,
                init: Expr::Bool(false),
                next: Expr::and(vec![
                    clear.not(),
                    Expr::or(vec![fill, Expr::and(vec![occ, drain.not()])]),
                ]),
            },
            FamilyField {
                name: "age".into(),
                sort: Sort::Int,
                init: Expr::int(0),
                next: Expr::ite(stays, aged, Expr::int(0)),
            },
        ],
        scalar_constraints: vec![],
        cell_constraints: vec![],
        assumptions: vec![],
    })
    .unwrap()
}

fn slots_property() -> StructuralProperty {
    StructuralProperty {
        scalar_invariant: Expr::uge(Expr::int_var("epoch"), Expr::int(0)),
        cell_invariant: Expr::and(vec![
            Expr::uge(Expr::int_var("age"), Expr::int(0)),
            Expr::ule(Expr::int_var("age"), Expr::int_var("LIMIT")),
            Expr::implies(
                Expr::bool_var("occ").not(),
                Expr::eq(Expr::int_var("age"), Expr::int(0)),
            ),
        ]),
        scalar_bad: Expr::ult(Expr::int_var("epoch"), Expr::int(0)),
        cell_bad: Expr::or(vec![
            Expr::ugt(Expr::int_var("age"), Expr::int_var("LIMIT")),
            Expr::ult(Expr::int_var("age"), Expr::int(0)),
        ]),
    }
}

#[test]
fn structural_slots_proven_all_lengths() {
    if !solver_gate("structural_slots_proven_all_lengths") {
        return;
    }
    let sys = slots(false);
    let prop = slots_property();
    let report = prove_safety_structural(&sys, &prop).unwrap();
    assert!(report.proven(), "{}", report.summary());
    let legs: Vec<&str> = report.obligations.iter().map(|o| o.name).collect();
    assert_eq!(legs, ["domain", "base", "safety", "step"]);
    // Bounded companion: no bad tick within 4 ticks at
    // any length.
    let bmc = check_structural_bmc(&sys, 4, &prop).unwrap();
    assert!(
        matches!(bmc.verdict, StructuralBmcVerdict::NoBadWithinBound),
        "{}",
        bmc.summary()
    );
    // Signoff adapters: proven obligation, bounded BMC.
    let mut bundle = SignoffBundle::new("structural");
    bundle.add_structural("slots", &report);
    bundle.add_structural_bmc("slots-bmc", &bmc);
    assert_eq!(bundle.obligations[0].class, "structural");
    assert_eq!(
        bundle.obligations[0].status,
        SignoffObligationStatus::Proven
    );
    assert_eq!(
        bundle.obligations[1].status,
        SignoffObligationStatus::Bounded
    );
    assert_eq!(bundle.census().proven, 1);
    assert_eq!(bundle.census().bounded, 1);
}

#[test]
fn structural_mutations_not_proven() {
    if !solver_gate("structural_mutations_not_proven") {
        return;
    }
    let prop = slots_property();
    // Unsafe: unsaturated age breaks the step leg at a
    // named length and witness cell, replayed.
    let report = prove_safety_structural(&slots(true), &prop).unwrap();
    match &report.verdict {
        StructuralVerdict::NotProven(w) => {
            assert_eq!(w.leg, "step", "{}", w.summary());
            assert!(w.size >= 1, "{}", w.summary());
            let index = w.index.expect("cell witness");
            assert!(0 <= index && index < w.size, "{}", w.summary());
            // The witness cell ages past LIMIT.
            let limit = w.parameters["LIMIT"] as i128;
            assert_eq!(w.cell_state["age"] as i128, limit);
            assert_eq!(w.cell_next["age"] as i128, limit + 1);
        }
        other => panic!("unsafe slots: {other:?}"),
    }
    // BMC finds the reachable violation and replays it.
    let bmc = check_structural_bmc(&slots(true), 4, &prop).unwrap();
    match &bmc.verdict {
        StructuralBmcVerdict::Counterexample(cex) => {
            assert!(cex.size >= 1, "{}", cex.summary());
            assert!(cex.index.is_some(), "{}", cex.summary());
            assert!(cex.bad_cycle < 4, "{}", cex.summary());
            let limit = cex.parameters["LIMIT"] as i128;
            assert!(
                cex.cell_states[cex.bad_cycle]["age"] as i128 > limit,
                "{}",
                cex.summary()
            );
        }
        other => panic!("unsafe slots BMC: {other:?}"),
    }
    // Weak invariant: the safe design with a trivial
    // cell invariant fails the safety leg (a cell state
    // no instantiation reaches), never Proven.
    let weak = StructuralProperty {
        cell_invariant: Expr::Bool(true),
        ..slots_property()
    };
    let report = prove_safety_structural(&slots(false), &weak).unwrap();
    match &report.verdict {
        StructuralVerdict::NotProven(w) => assert_eq!(w.leg, "safety"),
        other => panic!("weak invariant: {other:?}"),
    }
    // Vacuous domain: nothing proved, named as such.
    let mut vacuous = slots(false);
    vacuous.domain = Expr::and(vec![
        Expr::uge(Expr::int_var("N"), Expr::int(1)),
        Expr::ule(Expr::int_var("N"), Expr::int(0)),
    ]);
    let report = prove_safety_structural(&vacuous, &prop).unwrap();
    assert!(
        matches!(report.verdict, StructuralVerdict::VacuousDomain),
        "{}",
        report.summary()
    );
    let bmc = check_structural_bmc(&vacuous, 2, &prop).unwrap();
    assert!(matches!(bmc.verdict, StructuralBmcVerdict::VacuousDomain));
}

/// Small saturating-counter family for the exhaustive
/// oracle: no scalar state, age cap is a constant.
fn lanes() -> StructuralSystem {
    let occ = Expr::bool_var("occ");
    let cnt = Expr::int_var("cnt");
    let fill = Expr::bool_var("fill");
    let drain = Expr::bool_var("drain");
    StructuralSystem::new(StructuralSystem {
        name: "lanes".into(),
        size_param: "N".into(),
        params: vec![],
        domain: Expr::uge(Expr::int_var("N"), Expr::int(1)),
        scalar_state: vec![],
        scalar_init: vec![],
        scalar_next: vec![],
        shared_inputs: vec![],
        family_inputs: vec![var("fill", Sort::Bool), var("drain", Sort::Bool)],
        fields: vec![
            FamilyField {
                name: "occ".into(),
                sort: Sort::Bool,
                init: Expr::Bool(false),
                next: Expr::or(vec![
                    fill.clone(),
                    Expr::and(vec![occ.clone(), drain.clone().not()]),
                ]),
            },
            FamilyField {
                name: "cnt".into(),
                sort: Sort::Int,
                init: Expr::int(0),
                next: Expr::ite(
                    Expr::and(vec![occ, drain.not(), fill.not()]),
                    Expr::ite(
                        Expr::ult(cnt.clone(), Expr::int(2)),
                        Expr::add(cnt, Expr::int(1)),
                        Expr::int(2),
                    ),
                    Expr::int(0),
                ),
            },
        ],
        scalar_constraints: vec![],
        cell_constraints: vec![],
        assumptions: vec![],
    })
    .unwrap()
}

fn lanes_property() -> StructuralProperty {
    StructuralProperty::cell_only(
        Expr::and(vec![
            Expr::uge(Expr::int_var("cnt"), Expr::int(0)),
            Expr::ule(Expr::int_var("cnt"), Expr::int(2)),
            Expr::implies(
                Expr::bool_var("occ").not(),
                Expr::eq(Expr::int_var("cnt"), Expr::int(0)),
            ),
        ]),
        Expr::ugt(Expr::int_var("cnt"), Expr::int(2)),
    )
}

/// Hand simulator for `lanes`, independent of the
/// expansion: state is one `(occ, cnt)` per cell.
fn hand_step(state: &[(bool, i64)], inputs: &[(bool, bool)]) -> Vec<(bool, i64)> {
    state
        .iter()
        .zip(inputs)
        .map(|(&(occ, cnt), &(fill, drain))| {
            let next_occ = fill || (occ && !drain);
            let next_cnt = if occ && !drain && !fill {
                (cnt + 1).min(2)
            } else {
                0
            };
            (next_occ, next_cnt)
        })
        .collect()
}

#[test]
fn structural_instantiate_differential() {
    if !solver_gate("structural_instantiate_differential") {
        return;
    }
    let sys = lanes();
    let prop = lanes_property();
    // The structural theorem itself.
    let report = prove_safety_structural(&sys, &prop).unwrap();
    assert!(report.proven(), "{}", report.summary());

    for n in 1..=4u128 {
        let values = BTreeMap::from([("N".to_string(), n)]);
        let ts = sys.instantiate(&values).unwrap();
        assert_eq!(ts.name, format!("lanes[N={n}]"));
        assert_eq!(ts.state.len(), 2 * n as usize);
        assert_eq!(ts.inputs.len(), 2 * n as usize);
        let (invariant, bad) = sys.instantiated_property(&values, &prop).unwrap();

        // Exhaustive reachable states of the expansion
        // vs the hand simulator, over every input
        // combination; invariant holds and bad never
        // fires on any reachable state.
        let init = ts.initial_state();
        let mut seen_ts: BTreeSet<Vec<(u128, u128)>> = BTreeSet::new();
        let mut queue: VecDeque<BTreeMap<String, u128>> = VecDeque::new();
        let key = |s: &BTreeMap<String, u128>| -> Vec<(u128, u128)> {
            (0..n)
                .map(|i| (s[&format!("occ[{i}]")], s[&format!("cnt[{i}]")]))
                .collect()
        };
        seen_ts.insert(key(&init));
        queue.push_back(init);
        let mut seen_hand: BTreeSet<Vec<(bool, i64)>> =
            BTreeSet::from([vec![(false, 0); n as usize]]);
        let mut hand_queue: VecDeque<Vec<(bool, i64)>> =
            VecDeque::from([vec![(false, 0); n as usize]]);
        while let Some(state) = queue.pop_front() {
            assert_ne!(invariant.eval(&state), 0, "invariant at {state:?}");
            assert_eq!(bad.eval(&state), 0, "bad at {state:?}");
            for bits in 0..(1u128 << (2 * n)) {
                let mut inputs = BTreeMap::new();
                for i in 0..n {
                    inputs.insert(format!("fill[{i}]"), (bits >> (2 * i)) & 1);
                    inputs.insert(format!("drain[{i}]"), (bits >> (2 * i + 1)) & 1);
                }
                let (_env, next, _out, legal, _violated) = ts.eval_tick(&state, &inputs);
                assert!(legal);
                if seen_ts.insert(key(&next)) {
                    queue.push_back(next);
                }
            }
        }
        while let Some(state) = hand_queue.pop_front() {
            for bits in 0..(1u128 << (2 * n)) {
                let inputs: Vec<(bool, bool)> = (0..n)
                    .map(|i| ((bits >> (2 * i)) & 1 == 1, (bits >> (2 * i + 1)) & 1 == 1))
                    .collect();
                let next = hand_step(&state, &inputs);
                if seen_hand.insert(next.clone()) {
                    hand_queue.push_back(next);
                }
            }
        }
        let hand_as_ts: BTreeSet<Vec<(u128, u128)>> = seen_hand
            .iter()
            .map(|s| {
                s.iter()
                    .map(|&(occ, cnt)| (occ as u128, cnt as u128))
                    .collect()
            })
            .collect();
        assert_eq!(seen_ts, hand_as_ts, "reachable sets at N={n}");
        // Every cell independently reaches cnt = 2, so
        // the oracle is not vacuous.
        assert!(seen_ts.iter().any(|s| s.iter().all(|&(_, cnt)| cnt == 2)));
    }
}

#[test]
fn structural_bv_field_family() {
    if !solver_gate("structural_bv_field_family") {
        return;
    }
    // Per-cell 4-bit counter saturating at 10 under a
    // per-cell enable: quantified array + BV + Int
    // index discharge.
    let cnt = Expr::bv_var("cnt", 4);
    let en = Expr::bool_var("en");
    let sys = StructuralSystem::new(StructuralSystem {
        name: "bv-lanes".into(),
        size_param: "N".into(),
        params: vec![],
        domain: Expr::uge(Expr::int_var("N"), Expr::int(1)),
        scalar_state: vec![],
        scalar_init: vec![],
        scalar_next: vec![],
        shared_inputs: vec![],
        family_inputs: vec![var("en", Sort::Bool)],
        fields: vec![FamilyField {
            name: "cnt".into(),
            sort: Sort::Bv(4),
            init: Expr::bv(0, 4),
            next: Expr::ite(
                Expr::and(vec![en, Expr::ult(cnt.clone(), Expr::bv(10, 4))]),
                Expr::add(cnt, Expr::bv(1, 4)),
                Expr::bv_var("cnt", 4),
            ),
        }],
        scalar_constraints: vec![],
        cell_constraints: vec![],
        assumptions: vec![],
    })
    .unwrap();
    let prop = StructuralProperty::cell_only(
        Expr::ule(Expr::bv_var("cnt", 4), Expr::bv(10, 4)),
        Expr::ugt(Expr::bv_var("cnt", 4), Expr::bv(10, 4)),
    );
    let report = prove_safety_structural(&sys, &prop).unwrap();
    assert!(report.proven(), "{}", report.summary());
    // Single-engine policy is honoured by name in the
    // report (one leg still discharges each query).
    let mut options = StructuralOptions::default();
    options.solver =
        ratchet_formal::solver::SolverConfig::single(ratchet_formal::solver::EngineKind::Z3);
    let report = prove_safety_structural_with(&sys, &prop, &options).unwrap();
    assert!(report.proven(), "{}", report.summary());
}

#[test]
fn structural_refusals_named() {
    // Neighbour read: a variable outside the cell scope.
    let mut sys = lanes();
    sys.fields[0].next = Expr::bool_var("occ_prev");
    let err = sys.validate().unwrap_err();
    assert!(
        err.contains("occ_prev") && err.contains("not in scope"),
        "{err}"
    );
    // Aggregate: scalar next reading a family field.
    let mut sys = slots(false);
    sys.scalar_next = vec![("epoch".into(), Expr::int_var("age"))];
    let err = sys.validate().unwrap_err();
    assert!(err.contains("age") && err.contains("not in scope"), "{err}");
    // Collision: family input named as a field.
    let mut sys = lanes();
    sys.family_inputs.push(var("occ", Sort::Bool));
    let err = sys.validate().unwrap_err();
    assert!(err.contains("collides"), "{err}");
    // No fields.
    let mut sys = lanes();
    sys.fields.clear();
    let err = sys.validate().unwrap_err();
    assert!(err.contains("no family fields"), "{err}");
    // Quantifier in a template.
    let prop = StructuralProperty::cell_only(
        Expr::forall(
            vec![("j".into(), Sort::Int)],
            Expr::uge(Expr::int_var("j"), Expr::int(0)),
        ),
        Expr::Bool(false),
    );
    let err = prove_safety_structural(&lanes(), &prop).unwrap_err();
    assert!(err.contains("quantifier"), "{err}");
    // Instantiation: missing size, outside domain,
    // over the expansion cap, unknown value.
    let sys = slots(false);
    let err = sys
        .instantiate(&BTreeMap::from([("LIMIT".to_string(), 2)]))
        .unwrap_err();
    assert!(err.contains("missing size parameter"), "{err}");
    let err = sys
        .instantiate(&BTreeMap::from([
            ("N".to_string(), 0),
            ("LIMIT".to_string(), 2),
        ]))
        .unwrap_err();
    assert!(err.contains("outside the domain"), "{err}");
    let err = sys
        .instantiate(&BTreeMap::from([
            ("N".to_string(), 2048),
            ("LIMIT".to_string(), 2),
        ]))
        .unwrap_err();
    assert!(err.contains("expansion cap"), "{err}");
    let err = sys
        .instantiate(&BTreeMap::from([
            ("N".to_string(), 2),
            ("LIMIT".to_string(), 2),
            ("M".to_string(), 2),
        ]))
        .unwrap_err();
    assert!(err.contains("not the size parameter"), "{err}");
    // BMC depth outside the named range.
    let err = check_structural_bmc(&lanes(), 0, &lanes_property()).unwrap_err();
    assert!(err.contains("outside 1..=128"), "{err}");
}

#[test]
fn structural_index_dependent_family() {
    if !solver_gate("structural_index_dependent_family") {
        return;
    }
    // Templates read the cell index: tag init = i,
    // held forever; invariant 0 <= tag < N. This is
    // the quantified-array encoding (no ground
    // shortcut); proof legs discharge pair-required.
    let sys = StructuralSystem::new(StructuralSystem {
        name: "tagged".into(),
        size_param: "N".into(),
        params: vec![],
        domain: Expr::uge(Expr::int_var("N"), Expr::int(1)),
        scalar_state: vec![],
        scalar_init: vec![],
        scalar_next: vec![],
        shared_inputs: vec![],
        family_inputs: vec![],
        fields: vec![FamilyField {
            name: "tag".into(),
            sort: Sort::Int,
            init: Expr::int_var("i"),
            next: Expr::int_var("tag"),
        }],
        scalar_constraints: vec![],
        cell_constraints: vec![],
        assumptions: vec![],
    })
    .unwrap();
    let prop = StructuralProperty::cell_only(
        Expr::and(vec![
            Expr::uge(Expr::int_var("tag"), Expr::int(0)),
            Expr::ult(Expr::int_var("tag"), Expr::int_var("N")),
        ]),
        Expr::uge(Expr::int_var("tag"), Expr::int_var("N")),
    );
    let report = prove_safety_structural(&sys, &prop).unwrap();
    assert!(report.proven(), "{}", report.summary());
    let bmc = check_structural_bmc(&sys, 3, &prop).unwrap();
    assert!(
        matches!(bmc.verdict, StructuralBmcVerdict::NoBadWithinBound),
        "{}",
        bmc.summary()
    );
    // Instantiate differential: tags are 0..N-1.
    let ts = sys
        .instantiate(&BTreeMap::from([("N".to_string(), 4)]))
        .unwrap();
    let init = ts.initial_state();
    for i in 0..4 {
        assert_eq!(init[&format!("tag[{i}]")], i);
    }
}
