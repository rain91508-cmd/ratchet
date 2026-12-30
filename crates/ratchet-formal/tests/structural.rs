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
        second_size_param: None,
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
        second_size_param: None,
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
        second_size_param: None,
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
        second_size_param: None,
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

// ---- neighbour reads, aggregates, second dimension ----

use ratchet_formal::structural::{
    structural_all, structural_any, structural_count, structural_left, structural_next,
    structural_prev, structural_right, structural_sum,
};

/// Pipeline: cell 0 takes the shared input (capped by
/// the scalar constraint), every other cell takes its
/// clamped `@prev` neighbour. The unsafe mutation
/// increments the neighbour read instead, so a cell
/// whose neighbour sits at `LIMIT` steps past it.
fn pipeline(unsafe_form: bool) -> StructuralSystem {
    let limit = Expr::int_var("LIMIT");
    let next = if unsafe_form {
        Expr::add(structural_prev("val", Sort::Int), Expr::int(1))
    } else {
        Expr::ite(
            Expr::eq(Expr::int_var("i"), Expr::int(0)),
            Expr::int_var("inp"),
            structural_prev("val", Sort::Int),
        )
    };
    StructuralSystem::new(StructuralSystem {
        name: if unsafe_form {
            "pipeline-unsafe"
        } else {
            "pipeline"
        }
        .into(),
        size_param: "N".into(),
        second_size_param: None,
        params: vec![var("LIMIT", Sort::Int)],
        domain: Expr::and(vec![
            Expr::uge(Expr::int_var("N"), Expr::int(1)),
            Expr::uge(limit.clone(), Expr::int(0)),
        ]),
        scalar_state: vec![],
        scalar_init: vec![],
        scalar_next: vec![],
        shared_inputs: vec![var("inp", Sort::Int)],
        family_inputs: vec![],
        fields: vec![FamilyField {
            name: "val".into(),
            sort: Sort::Int,
            init: Expr::int(0),
            next,
        }],
        scalar_constraints: vec![
            Expr::uge(Expr::int_var("inp"), Expr::int(0)),
            Expr::ule(Expr::int_var("inp"), limit),
        ],
        cell_constraints: vec![],
        assumptions: vec![],
    })
    .unwrap()
}

fn pipeline_property() -> StructuralProperty {
    StructuralProperty::cell_only(
        Expr::and(vec![
            Expr::uge(Expr::int_var("val"), Expr::int(0)),
            Expr::ule(Expr::int_var("val"), Expr::int_var("LIMIT")),
        ]),
        Expr::or(vec![
            Expr::ugt(Expr::int_var("val"), Expr::int_var("LIMIT")),
            Expr::ult(Expr::int_var("val"), Expr::int(0)),
        ]),
    )
}

#[test]
fn structural_neighbour_pipeline_proven_and_mutation() {
    if !solver_gate("structural_neighbour_pipeline_proven_and_mutation") {
        return;
    }
    let prop = pipeline_property();
    let report = prove_safety_structural(&pipeline(false), &prop).unwrap();
    assert!(report.proven(), "{}", report.summary());
    let bmc = check_structural_bmc(&pipeline(false), 4, &prop).unwrap();
    assert!(
        matches!(bmc.verdict, StructuralBmcVerdict::NoBadWithinBound),
        "{}",
        bmc.summary()
    );
    // Mutation: next = val@prev + 1 breaks the step leg;
    // the replayed witness names the neighbour value
    // that sat at LIMIT.
    let report = prove_safety_structural(&pipeline(true), &prop).unwrap();
    match &report.verdict {
        StructuralVerdict::NotProven(w) => {
            assert_eq!(w.leg, "step", "{}", w.summary());
            let limit = w.parameters["LIMIT"] as i128;
            assert_eq!(
                w.neighbour_state["val@prev"] as i128,
                limit,
                "{}",
                w.summary()
            );
            assert_eq!(w.cell_next["val"] as i128, limit + 1, "{}", w.summary());
        }
        other => panic!("unsafe pipeline: {other:?}"),
    }
    // BMC reaches the violation (cell 0 reads itself
    // clamped and increments every tick) and replays it
    // with neighbour values per tick.
    let bmc = check_structural_bmc(&pipeline(true), 4, &prop).unwrap();
    match &bmc.verdict {
        StructuralBmcVerdict::Counterexample(cex) => {
            assert!(cex.bad_cycle < 4, "{}", cex.summary());
            assert!(
                cex.neighbour_states[cex.bad_cycle].contains_key("val@prev"),
                "{}",
                cex.summary()
            );
            let limit = cex.parameters["LIMIT"] as i128;
            assert!(
                cex.cell_states[cex.bad_cycle]["val"] as i128 > limit,
                "{}",
                cex.summary()
            );
        }
        other => panic!("unsafe pipeline BMC: {other:?}"),
    }
}

#[test]
fn structural_neighbour_instantiate_differential() {
    // No solver: expansion differential against a hand
    // shift-register simulator, clamped boundary exact.
    for n in 1..=4u128 {
        let values = BTreeMap::from([("N".to_string(), n), ("LIMIT".to_string(), 10)]);
        let ts = pipeline(false).instantiate(&values).unwrap();
        let mut state = ts.initial_state();
        let mut hand = vec![0i64; n as usize];
        for inp in [3i64, 1, 4, 1, 5, 9] {
            let inputs = BTreeMap::from([("inp".to_string(), inp as u128)]);
            let (_env, next, _out, legal, _violated) = ts.eval_tick(&state, &inputs);
            assert!(legal);
            hand = (0..n as usize)
                .map(|i| if i == 0 { inp } else { hand[i - 1] })
                .collect();
            for i in 0..n as usize {
                assert_eq!(next[&format!("val[{i}]")] as i64, hand[i], "N={n} cell {i}");
            }
            state = next;
        }
        // Mutation form: next = clamped prev + 1, so
        // cell 0 increments itself at the clamped edge.
        let ts = pipeline(true).instantiate(&values).unwrap();
        let mut state = ts.initial_state();
        let mut hand = vec![0i64; n as usize];
        for _ in 0..4 {
            let inputs = BTreeMap::from([("inp".to_string(), 0u128)]);
            let (_env, next, _out, legal, _violated) = ts.eval_tick(&state, &inputs);
            assert!(legal);
            hand = (0..n as usize)
                .map(|i| hand[i.saturating_sub(1)] + 1)
                .collect();
            for i in 0..n as usize {
                assert_eq!(next[&format!("val[{i}]")] as i64, hand[i], "N={n} cell {i}");
            }
            state = next;
        }
    }
}

/// Slots with aggregate invariant / bad: the occupied
/// count never exceeds the family length and the age
/// sum never exceeds `N * LIMIT`.
fn slots_aggregate_property() -> StructuralProperty {
    StructuralProperty {
        scalar_invariant: Expr::and(vec![
            Expr::uge(Expr::int_var("epoch"), Expr::int(0)),
            Expr::ule(structural_count("occ"), Expr::int_var("N")),
            Expr::uge(structural_count("occ"), Expr::int(0)),
            Expr::ule(
                structural_sum("age"),
                Expr::mul(Expr::int_var("N"), Expr::int_var("LIMIT")),
            ),
        ]),
        cell_invariant: slots_property().cell_invariant,
        scalar_bad: Expr::or(vec![
            Expr::ugt(structural_count("occ"), Expr::int_var("N")),
            Expr::ult(structural_count("occ"), Expr::int(0)),
            Expr::ugt(
                structural_sum("age"),
                Expr::mul(Expr::int_var("N"), Expr::int_var("LIMIT")),
            ),
        ]),
        cell_bad: slots_property().cell_bad,
    }
}

#[test]
fn structural_aggregate_count_sum_proven_and_mutation() {
    if !solver_gate("structural_aggregate_count_sum_proven_and_mutation") {
        return;
    }
    let sys = slots(false);
    let prop = slots_aggregate_property();
    let report = prove_safety_structural(&sys, &prop).unwrap();
    assert!(report.proven(), "{}", report.summary());
    let bmc = check_structural_bmc(&sys, 3, &prop).unwrap();
    assert!(
        matches!(bmc.verdict, StructuralBmcVerdict::NoBadWithinBound),
        "{}",
        bmc.summary()
    );
    // Mutation: a count invariant a fill breaks. The
    // abstract witness rides the count abstraction, so
    // the verdict is a concretely confirmed NotProven
    // (aggregate values in the witness) or a named
    // Unknown -- never Proven. (The slots-shaped strict
    // count mutation is abstract-SAT undecided under
    // both engines; this minimal family is the honest
    // mutation oracle.)
    let flags = StructuralSystem::new(StructuralSystem {
        name: "flags".into(),
        size_param: "N".into(),
        second_size_param: None,
        params: vec![],
        domain: Expr::uge(Expr::int_var("N"), Expr::int(1)),
        scalar_state: vec![],
        scalar_init: vec![],
        scalar_next: vec![],
        shared_inputs: vec![],
        family_inputs: vec![var("fill", Sort::Bool)],
        fields: vec![FamilyField {
            name: "occ".into(),
            sort: Sort::Bool,
            init: Expr::Bool(false),
            next: Expr::bool_var("fill"),
        }],
        scalar_constraints: vec![],
        cell_constraints: vec![],
        assumptions: vec![],
    })
    .unwrap();
    let strict = StructuralProperty {
        scalar_invariant: Expr::ule(structural_count("occ"), Expr::int(0)),
        cell_invariant: Expr::Bool(true),
        scalar_bad: Expr::Bool(false),
        cell_bad: Expr::Bool(false),
    };
    let report = prove_safety_structural(&flags, &strict).unwrap();
    match &report.verdict {
        StructuralVerdict::NotProven(w) => {
            assert_eq!(w.leg, "step", "{}", w.summary());
            assert!(w.aggregates_next["__agg_count_occ"] >= 1, "{}", w.summary());
        }
        StructuralVerdict::Unknown(why) => {
            assert!(why.contains("aggregate"), "{why}");
        }
        other => panic!("strict count invariant: {other:?}"),
    }
}

#[test]
fn structural_aggregate_any_all_exact() {
    if !solver_gate("structural_aggregate_any_all_exact") {
        return;
    }
    // any/all encode exactly: in a nonempty family,
    // all_occ and not any_occ is unreachable as a bad
    // tick, whatever the fill inputs do.
    let sys = StructuralSystem::new(StructuralSystem {
        name: "flags".into(),
        size_param: "N".into(),
        second_size_param: None,
        params: vec![],
        domain: Expr::uge(Expr::int_var("N"), Expr::int(1)),
        scalar_state: vec![],
        scalar_init: vec![],
        scalar_next: vec![],
        shared_inputs: vec![],
        family_inputs: vec![var("fill", Sort::Bool)],
        fields: vec![FamilyField {
            name: "occ".into(),
            sort: Sort::Bool,
            init: Expr::Bool(false),
            next: Expr::bool_var("fill"),
        }],
        scalar_constraints: vec![],
        cell_constraints: vec![],
        assumptions: vec![],
    })
    .unwrap();
    let prop = StructuralProperty {
        scalar_invariant: Expr::Bool(true),
        cell_invariant: Expr::Bool(true),
        scalar_bad: Expr::and(vec![structural_all("occ"), structural_any("occ").not()]),
        cell_bad: Expr::Bool(false),
    };
    let report = prove_safety_structural(&sys, &prop).unwrap();
    assert!(report.proven(), "{}", report.summary());
    // The dual claim is genuinely bad: some cell filled
    // and not all filled is a reachable scalar bad, and
    // the exact encoding replays it.
    let dual = StructuralProperty {
        scalar_bad: Expr::and(vec![structural_any("occ"), structural_all("occ").not()]),
        ..prop
    };
    let bmc = check_structural_bmc(&sys, 2, &dual).unwrap();
    match &bmc.verdict {
        StructuralBmcVerdict::Counterexample(cex) => {
            assert!(cex.size >= 2, "{}", cex.summary());
            assert_eq!(cex.aggregates[cex.bad_cycle]["__agg_any_occ"], 1);
            assert_eq!(cex.aggregates[cex.bad_cycle]["__agg_all_occ"], 0);
        }
        other => panic!("any/not-all BMC: {other:?}"),
    }
}

#[test]
fn structural_aggregate_instantiate_differential() {
    // Concrete expansion: count/sum/any/all over the
    // instantiated cells, empty family included, and a
    // scalar next reading the count.
    let sys = StructuralSystem::new(StructuralSystem {
        name: "tally".into(),
        size_param: "N".into(),
        second_size_param: None,
        params: vec![],
        domain: Expr::uge(Expr::int_var("N"), Expr::int(0)),
        scalar_state: vec![var("total", Sort::Int)],
        scalar_init: vec![("total".into(), Expr::int(0))],
        scalar_next: vec![("total".into(), structural_count("occ"))],
        shared_inputs: vec![],
        family_inputs: vec![var("fill", Sort::Bool)],
        fields: vec![
            FamilyField {
                name: "occ".into(),
                sort: Sort::Bool,
                init: Expr::Bool(false),
                next: Expr::bool_var("fill"),
            },
            FamilyField {
                name: "age".into(),
                sort: Sort::Int,
                init: Expr::int(0),
                next: Expr::add(Expr::int_var("age"), Expr::int(1)),
            },
        ],
        scalar_constraints: vec![],
        cell_constraints: vec![],
        assumptions: vec![],
    })
    .unwrap();
    let prop = StructuralProperty {
        scalar_invariant: Expr::and(vec![
            Expr::ule(structural_count("occ"), Expr::int_var("N")),
            Expr::ule(structural_sum("age"), Expr::int(6)),
            Expr::implies(structural_all("occ"), structural_any("occ")),
        ]),
        cell_invariant: Expr::Bool(true),
        scalar_bad: Expr::ugt(structural_sum("age"), Expr::int(6)),
        cell_bad: Expr::Bool(false),
    };
    for n in 0..=3u128 {
        let values = BTreeMap::from([("N".to_string(), n)]);
        let ts = sys.instantiate(&values).unwrap();
        let (invariant, bad) = sys.instantiated_property(&values, &prop).unwrap();
        // Every occ/age combination at small ages: the
        // expanded invariant/bad agree with the hand
        // reduction.
        for occ_bits in 0..(1u128 << n) {
            for age_bits in 0..(1u128 << (2 * n)) {
                let mut state = BTreeMap::from([("total".to_string(), 0u128)]);
                let mut count = 0i64;
                let mut sum = 0i64;
                for i in 0..n {
                    let occ = (occ_bits >> i) & 1;
                    let age = (age_bits >> (2 * i)) & 3;
                    state.insert(format!("occ[{i}]"), occ);
                    state.insert(format!("age[{i}]"), age);
                    count += occ as i64;
                    sum += age as i64;
                }
                let hand_inv = count <= n as i64
                    && sum <= 6
                    && (!(0..n).all(|i| state[&format!("occ[{i}]")] != 0)
                        || (0..n).any(|i| state[&format!("occ[{i}]")] != 0));
                assert_eq!(invariant.eval(&state) != 0, hand_inv, "N={n} {state:?}");
                assert_eq!(bad.eval(&state) != 0, sum > 6, "N={n} {state:?}");
            }
        }
        // Scalar next is the concrete count.
        let init = ts.initial_state();
        let mut inputs = BTreeMap::new();
        for i in 0..n {
            inputs.insert(format!("fill[{i}]"), i % 2);
        }
        let (_env, next, _out, legal, _violated) = ts.eval_tick(&init, &inputs);
        assert!(legal);
        // occ starts empty, so total next is 0; after one
        // tick occ = fill pattern and total follows it.
        assert_eq!(next["total"], 0);
        let (_env, next2, _out, legal, _violated) = ts.eval_tick(&next, &inputs);
        assert!(legal);
        let want: u128 = (0..n).map(|i| i % 2).sum();
        assert_eq!(next2["total"], want, "N={n}");
    }
}

/// Two-dimensional grid: tag init `i + j`, held; the
/// mutation inits `i + j + 1`.
fn grid(unsafe_form: bool) -> StructuralSystem {
    let init = if unsafe_form {
        Expr::add(
            Expr::add(Expr::int_var("i"), Expr::int_var("j")),
            Expr::int(1),
        )
    } else {
        Expr::add(Expr::int_var("i"), Expr::int_var("j"))
    };
    StructuralSystem::new(StructuralSystem {
        name: if unsafe_form { "grid-unsafe" } else { "grid" }.into(),
        size_param: "N".into(),
        second_size_param: Some("M".into()),
        params: vec![],
        domain: Expr::and(vec![
            Expr::uge(Expr::int_var("N"), Expr::int(1)),
            Expr::uge(Expr::int_var("M"), Expr::int(1)),
        ]),
        scalar_state: vec![],
        scalar_init: vec![],
        scalar_next: vec![],
        shared_inputs: vec![],
        family_inputs: vec![],
        fields: vec![FamilyField {
            name: "tag".into(),
            sort: Sort::Int,
            init,
            next: Expr::int_var("tag"),
        }],
        scalar_constraints: vec![],
        cell_constraints: vec![],
        assumptions: vec![],
    })
    .unwrap()
}

fn grid_property() -> StructuralProperty {
    let sum = Expr::add(Expr::int_var("i"), Expr::int_var("j"));
    StructuralProperty::cell_only(
        Expr::eq(Expr::int_var("tag"), sum.clone()),
        Expr::eq(Expr::int_var("tag"), sum).not(),
    )
}

#[test]
fn structural_second_dimension_grid() {
    if !solver_gate("structural_second_dimension_grid") {
        return;
    }
    let prop = grid_property();
    let report = prove_safety_structural(&grid(false), &prop).unwrap();
    assert!(report.proven(), "{}", report.summary());
    assert_eq!(report.second_size_param.as_deref(), Some("M"));
    let bmc = check_structural_bmc(&grid(false), 3, &prop).unwrap();
    assert!(
        matches!(bmc.verdict, StructuralBmcVerdict::NoBadWithinBound),
        "{}",
        bmc.summary()
    );
    // Mutation: base leg fails at a named grid cell.
    let report = prove_safety_structural(&grid(true), &prop).unwrap();
    match &report.verdict {
        StructuralVerdict::NotProven(w) => {
            assert_eq!(w.leg, "base", "{}", w.summary());
            let i = w.index.expect("cell witness");
            let j = w.index2.expect("second index");
            assert_eq!(w.cell_state["tag"] as i128, i + j + 1, "{}", w.summary());
            assert!(w.second_size.is_some_and(|m| m >= 1), "{}", w.summary());
        }
        other => panic!("unsafe grid: {other:?}"),
    }
    // Instantiate differential: 2x3 names and values.
    let values = BTreeMap::from([("N".to_string(), 2), ("M".to_string(), 3)]);
    let ts = grid(false).instantiate(&values).unwrap();
    assert_eq!(ts.name, "grid[N=2, M=3]");
    assert_eq!(ts.state.len(), 6);
    let init = ts.initial_state();
    for i in 0..2u128 {
        for j in 0..3u128 {
            assert_eq!(init[&format!("tag[{i},{j}]")], i + j, "cell ({i},{j})");
        }
    }
    let (invariant, bad) = grid(false).instantiated_property(&values, &prop).unwrap();
    assert_ne!(invariant.eval(&init), 0);
    assert_eq!(bad.eval(&init), 0);
}

#[test]
fn structural_second_dimension_neighbour_coupling() {
    if !solver_gate("structural_second_dimension_neighbour_coupling") {
        return;
    }
    // Grid pipeline: the origin takes the capped shared
    // input, the first column shifts down (@prev), the
    // rest shift right (@left). Every value stays
    // within LIMIT at every grid size.
    let limit = Expr::int_var("LIMIT");
    let sys = StructuralSystem::new(StructuralSystem {
        name: "grid-pipeline".into(),
        size_param: "N".into(),
        second_size_param: Some("M".into()),
        params: vec![var("LIMIT", Sort::Int)],
        domain: Expr::and(vec![
            Expr::uge(Expr::int_var("N"), Expr::int(1)),
            Expr::uge(Expr::int_var("M"), Expr::int(1)),
            Expr::uge(limit.clone(), Expr::int(0)),
        ]),
        scalar_state: vec![],
        scalar_init: vec![],
        scalar_next: vec![],
        shared_inputs: vec![var("inp", Sort::Int)],
        family_inputs: vec![],
        fields: vec![FamilyField {
            name: "val".into(),
            sort: Sort::Int,
            init: Expr::int(0),
            next: Expr::ite(
                Expr::and(vec![
                    Expr::eq(Expr::int_var("i"), Expr::int(0)),
                    Expr::eq(Expr::int_var("j"), Expr::int(0)),
                ]),
                Expr::int_var("inp"),
                Expr::ite(
                    Expr::eq(Expr::int_var("j"), Expr::int(0)),
                    structural_prev("val", Sort::Int),
                    structural_left("val", Sort::Int),
                ),
            ),
        }],
        scalar_constraints: vec![
            Expr::uge(Expr::int_var("inp"), Expr::int(0)),
            Expr::ule(Expr::int_var("inp"), limit),
        ],
        cell_constraints: vec![],
        assumptions: vec![],
    })
    .unwrap();
    let prop = pipeline_property();
    let report = prove_safety_structural(&sys, &prop).unwrap();
    assert!(report.proven(), "{}", report.summary());
    // Instantiate differential vs a hand grid simulator
    // (clamped @prev / @left at the edges).
    let values = BTreeMap::from([
        ("N".to_string(), 3),
        ("M".to_string(), 2),
        ("LIMIT".to_string(), 10),
    ]);
    let ts = sys.instantiate(&values).unwrap();
    let mut state = ts.initial_state();
    let mut hand = vec![vec![0i64; 2]; 3];
    for inp in [2i64, 7, 1, 9] {
        let inputs = BTreeMap::from([("inp".to_string(), inp as u128)]);
        let (_env, next, _out, legal, _violated) = ts.eval_tick(&state, &inputs);
        assert!(legal);
        hand = (0..3usize)
            .map(|i| {
                (0..2usize)
                    .map(|j| {
                        if i == 0 && j == 0 {
                            inp
                        } else if j == 0 {
                            hand[i.saturating_sub(1)][j]
                        } else {
                            hand[i][j - 1]
                        }
                    })
                    .collect::<Vec<_>>()
            })
            .collect();
        for i in 0..3 {
            for j in 0..2 {
                assert_eq!(
                    next[&format!("val[{i},{j}]")] as i64,
                    hand[i][j],
                    "cell ({i},{j})"
                );
            }
        }
        state = next;
    }
    // @next / @right reads substitute clamped too:
    // next = val@right + val@next over a tag grid.
    let mut sys2 = grid(false);
    sys2.fields[0].next = Expr::add(
        structural_right("tag", Sort::Int),
        structural_next("tag", Sort::Int),
    );
    let ts = sys2
        .instantiate(&BTreeMap::from([
            ("N".to_string(), 2),
            ("M".to_string(), 3),
        ]))
        .unwrap();
    let init = ts.initial_state();
    let (_env, next, _out, legal, _violated) = ts.eval_tick(&init, &BTreeMap::new());
    assert!(legal);
    for i in 0..2i64 {
        for j in 0..3i64 {
            let right = i + (j + 1).min(2);
            let down = (i + 1).min(1) + j;
            assert_eq!(
                next[&format!("tag[{i},{j}]")] as i64,
                right + down,
                "cell ({i},{j})"
            );
        }
    }
}

#[test]
fn structural_feature_refusals_named() {
    // Neighbour of an unknown name.
    let mut sys = pipeline(false);
    sys.fields[0].next = structural_prev("ghost", Sort::Int);
    let err = sys.validate().unwrap_err();
    assert!(
        err.contains("ghost@prev") && err.contains("not a family field"),
        "{err}"
    );
    // @left without a second dimension.
    let mut sys = pipeline(false);
    sys.fields[0].next = structural_left("val", Sort::Int);
    let err = sys.validate().unwrap_err();
    assert!(err.contains("val@left") && err.contains("second"), "{err}");
    // Diagonal / wider offset.
    let mut sys = pipeline(false);
    sys.fields[0].next = Expr::int_var("val@diag");
    let err = sys.validate().unwrap_err();
    assert!(
        err.contains("val@diag") && err.contains("offset 1"),
        "{err}"
    );
    // Neighbour read in init.
    let mut sys = pipeline(false);
    sys.fields[0].init = structural_prev("val", Sort::Int);
    let err = sys.validate().unwrap_err();
    assert!(
        err.contains("val@prev") && err.contains("not in scope"),
        "{err}"
    );
    // Neighbour family input in the cell invariant.
    let prop = StructuralProperty::cell_only(Expr::bool_var("fill@prev"), Expr::Bool(false));
    let err = prove_safety_structural(&lanes(), &prop).unwrap_err();
    assert!(
        err.contains("fill@prev") && err.contains("not in scope"),
        "{err}"
    );
    // j without a second dimension.
    let mut sys = lanes();
    sys.fields[1].init = Expr::int_var("j");
    let err = sys.validate().unwrap_err();
    assert!(
        err.contains("second index") && err.contains("no second"),
        "{err}"
    );
    // Aggregate of an unknown field.
    let mut sys = slots(false);
    sys.scalar_next = vec![("epoch".into(), structural_sum("ghost"))];
    let err = sys.validate().unwrap_err();
    assert!(
        err.contains("__agg_sum_ghost") && err.contains("not a family field"),
        "{err}"
    );
    // Aggregate at the wrong field sort, both ways.
    let mut sys = slots(false);
    sys.scalar_next = vec![("epoch".into(), structural_sum("occ"))];
    let err = sys.validate().unwrap_err();
    assert!(
        err.contains("__agg_sum_occ") && err.contains("Bool"),
        "{err}"
    );
    let mut sys = slots(false);
    sys.scalar_next = vec![("epoch".into(), structural_count("age"))];
    let err = sys.validate().unwrap_err();
    assert!(
        err.contains("__agg_count_age") && err.contains("Int"),
        "{err}"
    );
    // Aggregate over a family input.
    let mut sys = slots(false);
    sys.scalar_next = vec![("epoch".into(), structural_count("fill"))];
    let err = sys.validate().unwrap_err();
    assert!(err.contains("family input"), "{err}");
    // Aggregate in scalar init / domain.
    let mut sys = slots(false);
    sys.scalar_init = vec![("epoch".into(), structural_count("occ"))];
    let err = sys.validate().unwrap_err();
    assert!(
        err.contains("__agg_count_occ") && err.contains("not in scope"),
        "{err}"
    );
    let mut sys = slots(false);
    sys.domain = Expr::ule(structural_count("occ"), Expr::int_var("N"));
    let err = sys.validate().unwrap_err();
    assert!(
        err.contains("__agg_count_occ") && err.contains("not in scope"),
        "{err}"
    );
    // Second size name collisions / reserved.
    let mut sys = grid(false);
    sys.second_size_param = Some("N".into());
    let err = sys.validate().unwrap_err();
    assert!(err.contains("collides"), "{err}");
    let mut sys = grid(false);
    sys.second_size_param = Some("j".into());
    let err = sys.validate().unwrap_err();
    assert!(err.contains("reserved"), "{err}");
    let mut sys = grid(false);
    sys.params.push(var("M", Sort::Int));
    let err = sys.validate().unwrap_err();
    assert!(err.contains("collides"), "{err}");
    // Instantiation: missing / extra second size, and
    // the rows*cols expansion cap.
    let err = grid(false)
        .instantiate(&BTreeMap::from([("N".to_string(), 2)]))
        .unwrap_err();
    assert!(err.contains("missing second size parameter"), "{err}");
    let err = grid(false)
        .instantiate(&BTreeMap::from([
            ("N".to_string(), 40),
            ("M".to_string(), 40),
        ]))
        .unwrap_err();
    assert!(
        err.contains("40x40") && err.contains("expansion cap"),
        "{err}"
    );
    let err = lanes()
        .instantiate(&BTreeMap::from([
            ("N".to_string(), 2),
            ("M".to_string(), 2),
        ]))
        .unwrap_err();
    assert!(err.contains("not the size parameter"), "{err}");
}
