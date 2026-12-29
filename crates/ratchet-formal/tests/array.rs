//! Array-theory formal surface: SMT-LIB arrays discharge
//! (QF_ABV/QF_ALIA/ALL) differential-checked against the
//! finite-map evaluator over exhaustive small domains, with
//! read-over-write / extensionality / quantified proofs,
//! wrong-value mutations, and named refusals. Solver
//! absence is skip-with-lines (failure under REQUIRE gates).

use ratchet_formal::array::{
    check_arr_sat, prove_arr, ArrExpr, ArrPred, ArrSort, ArrValue, ArrVerdict, BindSort,
    ScalarExpr, ScalarSort, Value,
};
use ratchet_formal::solver_gate;
use std::collections::BTreeMap;

fn mem() -> ArrSort {
    ArrSort::new(ScalarSort::Bv(8), ScalarSort::Bv(8))
}
fn a() -> ArrExpr {
    ArrExpr::var("a", mem())
}
fn idx(name: &str) -> ScalarExpr {
    ScalarExpr::var(name, ScalarSort::Bv(8))
}
fn sel(arr: ArrExpr, i: ScalarExpr) -> ScalarExpr {
    ScalarExpr::select(arr, i)
}

#[test]
fn evaluator_exhaustive_finite_domain() {
    // Every store sequence over a 4-address domain vs an
    // independent Vec model; select at every address.
    for code in 0..4u32.pow(6) {
        let mut arr = ArrExpr::constant(mem(), ScalarExpr::bv(0, 8));
        let mut model = vec![0u128; 4];
        let mut c = code;
        for step in 0..6 {
            let addr = (c % 4) as u128;
            c /= 4;
            let val = (step as u128) + 1;
            arr = ArrExpr::store(arr, ScalarExpr::bv(addr, 8), ScalarExpr::bv(val, 8));
            model[addr as usize] = val;
        }
        let env = BTreeMap::new();
        for addr in 0..4u128 {
            let got = sel(arr.clone(), ScalarExpr::bv(addr, 8))
                .eval(&env)
                .unwrap();
            assert_eq!(got, Value::Bv(model[addr as usize], 8), "code {code}");
        }
        // Untouched address reads the const default.
        assert_eq!(
            sel(arr.clone(), ScalarExpr::bv(200, 8)).eval(&env).unwrap(),
            Value::Bv(0, 8)
        );
    }
    // Extensional equality: same final contents, different
    // store order at distinct addresses.
    let x = ArrExpr::store(
        ArrExpr::store(a(), ScalarExpr::bv(1, 8), ScalarExpr::bv(10, 8)),
        ScalarExpr::bv(2, 8),
        ScalarExpr::bv(20, 8),
    );
    let y = ArrExpr::store(
        ArrExpr::store(a(), ScalarExpr::bv(2, 8), ScalarExpr::bv(20, 8)),
        ScalarExpr::bv(1, 8),
        ScalarExpr::bv(10, 8),
    );
    let env = BTreeMap::from([(
        "a".to_string(),
        Value::Array(ArrValue::constant(Value::Bv(0, 8))),
    )]);
    assert!(ArrPred::arr_eq(x, y).eval(&env).unwrap());
}

#[test]
fn solver_proofs_pair_required() {
    if !solver_gate("array_solver_proofs") {
        return;
    }
    // Read-over-write, same index.
    let goal = ArrPred::eq(
        sel(
            ArrExpr::store(a(), idx("i"), ScalarExpr::bv(7, 8)),
            idx("i"),
        ),
        ScalarExpr::bv(7, 8),
    );
    let r = prove_arr(&[], &goal).unwrap();
    assert!(r.proven(), "{}", r.summary());
    assert_eq!(r.logic, "QF_ABV");

    // Read-over-write, distinct indices (assumption named).
    let goal = ArrPred::eq(
        sel(
            ArrExpr::store(a(), idx("i"), ScalarExpr::bv(7, 8)),
            idx("j"),
        ),
        sel(a(), idx("j")),
    );
    let r = prove_arr(&[ArrPred::ne(idx("i"), idx("j"))], &goal).unwrap();
    assert!(r.proven(), "{}", r.summary());
    assert_eq!(r.assumptions.len(), 1);

    // Extensionality: stores at distinct indices commute.
    let goal = ArrPred::arr_eq(
        ArrExpr::store(
            ArrExpr::store(a(), idx("i"), ScalarExpr::bv(1, 8)),
            idx("j"),
            ScalarExpr::bv(2, 8),
        ),
        ArrExpr::store(
            ArrExpr::store(a(), idx("j"), ScalarExpr::bv(2, 8)),
            idx("i"),
            ScalarExpr::bv(1, 8),
        ),
    );
    let r = prove_arr(&[ArrPred::ne(idx("i"), idx("j"))], &goal).unwrap();
    assert!(r.proven(), "{}", r.summary());

    // Const array reads its element everywhere.
    let goal = ArrPred::eq(
        sel(ArrExpr::constant(mem(), ScalarExpr::bv(42, 8)), idx("i")),
        ScalarExpr::bv(42, 8),
    );
    assert!(prove_arr(&[], &goal).unwrap().proven());

    // Int-indexed array (QF_ALIA): store then read back,
    // arithmetic on the value.
    let imem = ArrSort::new(ScalarSort::Int, ScalarSort::Int);
    let goal = ArrPred::eq(
        ScalarExpr::select(
            ArrExpr::store(
                ArrExpr::var("m", imem),
                ScalarExpr::var("k", ScalarSort::Int),
                ScalarExpr::add(ScalarExpr::var("v", ScalarSort::Int), ScalarExpr::int(1)),
            ),
            ScalarExpr::var("k", ScalarSort::Int),
        ),
        ScalarExpr::add(ScalarExpr::var("v", ScalarSort::Int), ScalarExpr::int(1)),
    );
    let r = prove_arr(&[], &goal).unwrap();
    assert!(r.proven(), "{}", r.summary());
    assert_eq!(r.logic, "QF_ALIA");

    // Nested (banked) memory: select bank, store, read.
    let banked = ArrSort::nested(ScalarSort::Bv(2), mem());
    let banks = ArrExpr::var("banks", banked.clone());
    let updated = ArrExpr::store(
        banks.clone(),
        ScalarExpr::bv(1, 2),
        ArrExpr::store(
            ArrExpr::select(banks, ScalarExpr::bv(1, 2)),
            idx("i"),
            ScalarExpr::bv(9, 8),
        ),
    );
    let goal = ArrPred::eq(
        sel(ArrExpr::select(updated, ScalarExpr::bv(1, 2)), idx("i")),
        ScalarExpr::bv(9, 8),
    );
    let r = prove_arr(&[], &goal).unwrap();
    assert!(r.proven(), "{}", r.summary());

    // Quantified: a zeroed memory stored at i is zero
    // everywhere else (ALL logic).
    let zeroed = ArrExpr::store(
        ArrExpr::constant(mem(), ScalarExpr::bv(0, 8)),
        idx("i"),
        ScalarExpr::bv(5, 8),
    );
    let goal = ArrPred::forall(
        vec![("j".into(), BindSort::Scalar(ScalarSort::Bv(8)))],
        ArrPred::implies(
            ArrPred::ne(idx("j"), idx("i")),
            ArrPred::eq(sel(zeroed, idx("j")), ScalarExpr::bv(0, 8)),
        ),
    );
    let r = prove_arr(&[], &goal).unwrap();
    assert!(r.proven(), "{}", r.summary());
    assert_eq!(r.logic, "ALL");
}

#[test]
fn mutations_are_sat_not_proven() {
    if !solver_gate("array_mutations") {
        return;
    }
    // Wrong stored value claimed on read-back.
    let goal = ArrPred::eq(
        sel(
            ArrExpr::store(a(), idx("i"), ScalarExpr::bv(7, 8)),
            idx("i"),
        ),
        ScalarExpr::bv(8, 8),
    );
    let r = prove_arr(&[], &goal).unwrap();
    assert!(matches!(r.verdict, ArrVerdict::Sat(_)), "{}", r.summary());

    // Stores at possibly-equal indices do not commute.
    let goal = ArrPred::arr_eq(
        ArrExpr::store(
            ArrExpr::store(a(), idx("i"), ScalarExpr::bv(1, 8)),
            idx("i"),
            ScalarExpr::bv(2, 8),
        ),
        ArrExpr::store(
            ArrExpr::store(a(), idx("i"), ScalarExpr::bv(2, 8)),
            idx("i"),
            ScalarExpr::bv(1, 8),
        ),
    );
    let r = prove_arr(&[], &goal).unwrap();
    assert!(matches!(r.verdict, ArrVerdict::Sat(_)), "{}", r.summary());

    // Satisfiability witness with scalar replay: i != j and
    // a[i] = 3 is satisfiable; replay needs the array value,
    // so it is honestly None.
    let r = check_arr_sat(
        &[],
        &[
            ArrPred::ne(idx("i"), idx("j")),
            ArrPred::eq(sel(a(), idx("i")), ScalarExpr::bv(3, 8)),
        ],
    )
    .unwrap();
    assert!(matches!(r.verdict, ArrVerdict::Sat(_)), "{}", r.summary());
    assert_eq!(r.replay, None);

    // Scalar-only SAT replays concretely.
    let r = check_arr_sat(
        &[],
        &[ArrPred::eq(
            ScalarExpr::add(idx("i"), ScalarExpr::bv(1, 8)),
            ScalarExpr::bv(4, 8),
        )],
    )
    .unwrap();
    assert!(matches!(r.verdict, ArrVerdict::Sat(_)), "{}", r.summary());
    assert_eq!(r.replay, Some(true));
}

#[test]
fn named_refusals() {
    // Index sort mismatch.
    let bad = sel(a(), ScalarExpr::var("k", ScalarSort::Int));
    assert!(bad.sort().unwrap_err().contains("named refusal"));
    // Store value sort mismatch.
    let bad = ArrExpr::store(a(), idx("i"), ScalarExpr::bv(1, 16));
    assert!(bad.sort().unwrap_err().contains("named refusal"));
    // Const element mismatch.
    let bad = ArrExpr::constant(mem(), ScalarExpr::int(1));
    assert!(bad.sort().unwrap_err().contains("named refusal"));
    // Scalar select of nested array / array select of flat.
    let banked = ArrSort::nested(ScalarSort::Bv(2), mem());
    let bad = sel(ArrExpr::var("banks", banked), ScalarExpr::bv(1, 2));
    assert!(bad.sort().unwrap_err().contains("ArrExpr::select"));
    let bad = ArrExpr::select(a(), idx("i"));
    assert!(bad.sort().unwrap_err().contains("ScalarExpr::select"));
    // Same name, two array sorts in one query.
    let goal = ArrPred::arr_eq(
        a(),
        ArrExpr::var("a", ArrSort::new(ScalarSort::Bv(4), ScalarSort::Bv(8))),
    );
    assert!(prove_arr(&[], &goal).unwrap_err().contains("named refusal"));
    // Quantified evaluator refusal (never sampled).
    let q = ArrPred::forall(
        vec![("j".into(), BindSort::Scalar(ScalarSort::Bv(8)))],
        ArrPred::eq(sel(a(), idx("j")), ScalarExpr::bv(0, 8)),
    );
    assert!(q
        .eval(&BTreeMap::new())
        .unwrap_err()
        .contains("solver-only"));
    // Empty binder list.
    assert!(ArrPred::forall(vec![], ArrPred::bool(true))
        .validate()
        .unwrap_err()
        .contains("named refusal"));
}
