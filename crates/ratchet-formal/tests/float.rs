//! Floating-point formal surface: SMT-LIB FP theory
//! discharge (QF_FP/QF_BVFP) differential-checked against
//! host f32/f64 IEEE arithmetic and exhaustive binary16
//! classification, with wrong-rounding / non-commutativity
//! mutations, counterexample replay, capability refusal for
//! an FP-less engine (yices), and named refusals. Solver
//! absence is skip-with-lines (failure under REQUIRE gates).

use ratchet_formal::float::{
    check_fp_sat_with, classify_bits, prove_fp_with, FpClass, FpExpr, FpFormat, FpPred, FpVerdict,
    RoundingMode,
};
use ratchet_formal::smt::Expr;
use ratchet_formal::solver::{AgreementPolicy, EngineConfig, EngineKind, QueryNeeds, SolverConfig};
use ratchet_formal::solver_gate;
use std::collections::BTreeMap;

fn rng(seed: &mut u64) -> u64 {
    // xorshift64*
    let mut x = *seed;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    *seed = x;
    x.wrapping_mul(0x2545_f491_4f6c_dd1d)
}

fn env(pairs: &[(&str, u128)]) -> BTreeMap<String, u128> {
    pairs.iter().map(|(k, v)| (k.to_string(), *v)).collect()
}

#[test]
fn classification_exhaustive_binary16() {
    // Every binary16 pattern against an independent decode.
    for bits in 0..=0xffffu128 {
        let exp = (bits >> 10) & 0x1f;
        let frac = bits & 0x3ff;
        let want = if exp == 0x1f {
            if frac == 0 {
                FpClass::Infinite
            } else {
                FpClass::Nan
            }
        } else if exp == 0 {
            if frac == 0 {
                FpClass::Zero
            } else {
                FpClass::Subnormal
            }
        } else {
            FpClass::Normal
        };
        assert_eq!(classify_bits(FpFormat::F16, bits), want, "bits {bits:#x}");
        // Predicate evaluator agrees (classification is
        // format-generic over bit patterns).
        let e = env(&[("x", bits)]);
        let x = FpExpr::var("x", FpFormat::F16);
        assert_eq!(
            FpPred::is_nan(x.clone()).eval(&e).unwrap(),
            want == FpClass::Nan
        );
        assert_eq!(
            FpPred::is_subnormal(x.clone()).eval(&e).unwrap(),
            want == FpClass::Subnormal
        );
        assert_eq!(
            FpPred::is_negative(x).eval(&e).unwrap(),
            bits & 0x8000 != 0 && want != FpClass::Nan
        );
    }
    // Signed zeros: IEEE-equal, SMT-distinct; NaN the reverse.
    let pz = FpExpr::zero(FpFormat::F32, false);
    let nz = FpExpr::zero(FpFormat::F32, true);
    let nan = FpExpr::nan(FpFormat::F32);
    assert!(FpPred::eq(pz.clone(), nz.clone()).eval(&env(&[])).unwrap());
    assert!(!FpPred::smt_eq(pz, nz).eval(&env(&[])).unwrap());
    assert!(!FpPred::eq(nan.clone(), nan.clone())
        .eval(&env(&[]))
        .unwrap());
    assert!(FpPred::smt_eq(nan.clone(), nan).eval(&env(&[])).unwrap());
}

#[test]
fn concrete_eval_differential_host_ieee() {
    // Random binary32/binary64 patterns: evaluator vs host
    // operations computed independently here. NaN results
    // canonicalize on both sides (SMT-LIB single NaN).
    let mut seed = 0x1234_5678_9abc_def1u64;
    let canon32 = |v: f32| {
        if v.is_nan() {
            0x7fc0_0000u32
        } else {
            v.to_bits()
        }
    };
    for _ in 0..4000 {
        let (xb, yb) = (rng(&mut seed) as u32, rng(&mut seed) as u32);
        let (x, y) = (f32::from_bits(xb), f32::from_bits(yb));
        let e = env(&[("x", xb as u128), ("y", yb as u128)]);
        let (fx, fy) = (
            FpExpr::var("x", FpFormat::F32),
            FpExpr::var("y", FpFormat::F32),
        );
        let rne = RoundingMode::Rne;
        for (expr, want) in [
            (FpExpr::add(rne, fx.clone(), fy.clone()), canon32(x + y)),
            (FpExpr::sub(rne, fx.clone(), fy.clone()), canon32(x - y)),
            (FpExpr::mul(rne, fx.clone(), fy.clone()), canon32(x * y)),
            (FpExpr::div(rne, fx.clone(), fy.clone()), canon32(x / y)),
            (FpExpr::sqrt(rne, fx.clone()), canon32(x.sqrt())),
            (
                FpExpr::fma(rne, fx.clone(), fy.clone(), fx.clone()),
                canon32(x.mul_add(y, x)),
            ),
            (fx.clone().abs(), xb & 0x7fff_ffff),
            (fx.clone().neg(), xb ^ 0x8000_0000),
        ] {
            assert_eq!(
                expr.eval(&e).unwrap(),
                want as u128,
                "x={xb:#x} y={yb:#x} expr={expr:?}"
            );
        }
        // Comparisons and min/max against host semantics
        // (host f32::min/max are IEEE minNum-like: NaN yields
        // the other operand, matching fp.min/fp.max; signed
        // zero order matches too).
        assert_eq!(FpPred::lt(fx.clone(), fy.clone()).eval(&e).unwrap(), x < y);
        assert_eq!(FpPred::eq(fx.clone(), fy.clone()).eval(&e).unwrap(), x == y);
        assert_eq!(
            FpExpr::min(fx.clone(), fy.clone()).eval(&e).unwrap(),
            canon32(x.min(y)) as u128
        );
        assert_eq!(
            FpExpr::max(fx, fy).eval(&e).unwrap(),
            canon32(x.max(y)) as u128
        );
    }
    // Directed round-to-integral + conversions + remainder
    // on directed values (ties, halves, specials).
    let vals: [f64; 10] = [0.5, 1.5, 2.5, -0.5, -1.5, 3.0, -3.0, 1e30, 0.0, -0.0];
    for v in vals {
        let e = env(&[("x", v.to_bits() as u128)]);
        let x = FpExpr::var("x", FpFormat::F64);
        for (rm, want) in [
            (RoundingMode::Rne, v.round_ties_even()),
            (RoundingMode::Rtp, v.ceil()),
            (RoundingMode::Rtn, v.floor()),
            (RoundingMode::Rtz, v.trunc()),
        ] {
            assert_eq!(
                FpExpr::round_to_integral(rm, x.clone()).eval(&e).unwrap(),
                want.to_bits() as u128,
                "v={v} rm={rm:?}"
            );
        }
        // f64 -> f32 -> f64 widening after narrowing.
        let narrowed = FpExpr::convert(FpFormat::F32, RoundingMode::Rne, x.clone());
        assert_eq!(narrowed.eval(&e).unwrap(), (v as f32).to_bits() as u128);
    }
    // IEEE remainder: exact known values incl. ties.
    for (a, b, want) in [
        (5.0f64, 2.0f64, 1.0f64),
        (5.0, 3.0, -1.0),
        (7.0, 2.0, -1.0), // quotient 3.5 -> 4 (even)
        (9.0, 2.0, 1.0),  // quotient 4.5 -> 4 (even)
        (-5.0, 3.0, 1.0),
        (1.0, f64::INFINITY, 1.0),
    ] {
        let e = env(&[("x", a.to_bits() as u128), ("y", b.to_bits() as u128)]);
        let r = FpExpr::rem(
            FpExpr::var("x", FpFormat::F64),
            FpExpr::var("y", FpFormat::F64),
        );
        assert_eq!(r.eval(&e).unwrap(), want.to_bits() as u128, "{a} rem {b}");
    }
}

#[test]
fn solver_proofs_pair_required() {
    if !solver_gate("float_solver_proofs") {
        return;
    }
    let cfg = SolverConfig::default_pair();
    let x = FpExpr::var("x", FpFormat::F32);
    let y = FpExpr::var("y", FpFormat::F32);
    let rne = RoundingMode::Rne;

    // Commutativity of addition (NaN included: fp.eq of two
    // NaNs is false, so the goal is SMT equality -- the
    // distinction is the point).
    let goal = FpPred::smt_eq(
        FpExpr::add(rne, x.clone(), y.clone()),
        FpExpr::add(rne, y.clone(), x.clone()),
    );
    let report = prove_fp_with(&cfg, &[], &goal).unwrap();
    assert!(report.proven(), "{}", report.summary());
    assert_eq!(report.logic, "QF_FP");

    // x + 0 == x for non-NaN x (IEEE equality; -0 + +0 = +0
    // still fp.eq). Without the assumption the goal is
    // false at NaN -- mutation below.
    let not_nan = FpPred::is_nan(x.clone()).not();
    let goal = FpPred::eq(
        FpExpr::add(rne, x.clone(), FpExpr::zero(FpFormat::F32, false)),
        x.clone(),
    );
    let report = prove_fp_with(&cfg, &[not_nan], &goal).unwrap();
    assert!(report.proven(), "{}", report.summary());
    assert_eq!(report.assumptions.len(), 1);

    // x/x == 1 for finite nonzero x (sqrt(x*x) == |x| is
    // false under rounding -- two roundings -- so it is
    // not claimed), sqrt of a nonnegative finite is
    // nonnegative and non-NaN, and classification
    // trichotomy-style facts at a custom format (bfloat16):
    // every value is NaN/inf/zero/subnormal/normal.
    let finite_nonzero = FpPred::and(vec![
        FpPred::is_nan(x.clone()).not(),
        FpPred::is_infinite(x.clone()).not(),
        FpPred::is_zero(x.clone()).not(),
    ]);
    let goal = FpPred::eq(
        FpExpr::div(rne, x.clone(), x.clone()),
        FpExpr::lit_bits(1.0f32.to_bits() as u128, FpFormat::F32),
    );
    let report = prove_fp_with(&cfg, &[finite_nonzero], &goal).unwrap();
    assert!(report.proven(), "{}", report.summary());
    let nonneg_finite = FpPred::and(vec![
        FpPred::ge(x.clone(), FpExpr::zero(FpFormat::F32, false)),
        FpPred::is_infinite(x.clone()).not(),
    ]);
    let goal = FpPred::and(vec![
        FpPred::is_nan(FpExpr::sqrt(rne, x.clone())).not(),
        FpPred::ge(
            FpExpr::sqrt(rne, x.clone()),
            FpExpr::zero(FpFormat::F32, false),
        ),
    ]);
    let report = prove_fp_with(&cfg, &[nonneg_finite], &goal).unwrap();
    assert!(report.proven(), "{}", report.summary());

    let b = FpExpr::var("b", FpFormat::F16);
    let goal = FpPred::or(vec![
        FpPred::is_nan(b.clone()),
        FpPred::is_infinite(b.clone()),
        FpPred::is_zero(b.clone()),
        FpPred::is_subnormal(b.clone()),
        FpPred::is_normal(b),
    ]);
    // Custom formats: cvc5 default mode supports only
    // binary32/binary64 FP (its fp-exp experimental mode
    // is not enabled) and bitwuzla supports
    // binary16/32/64/128, so the counted pair for
    // binary16 is z3+bitwuzla -- any-two-engines, named
    // in the report. bfloat16 is z3-only among the
    // supported engines: pair-required honestly reports
    // Unknown rather than counting a single leg.
    let custom_cfg = SolverConfig {
        engines: vec![
            EngineConfig::new(EngineKind::Z3),
            EngineConfig::new(EngineKind::Bitwuzla),
        ],
        timeout: std::time::Duration::from_secs(120),
        policy: AgreementPolicy::PairRequired,
        proof_cache: None,
        portfolio_workers: 1,
    };
    let report = prove_fp_with(&custom_cfg, &[], &goal).unwrap();
    assert!(report.proven(), "{}", report.summary());
    let bf_goal = FpPred::or(vec![
        FpPred::is_nan(FpExpr::var("b", FpFormat::BF16)),
        FpPred::is_normal(FpExpr::var("b", FpFormat::BF16)),
        FpPred::is_subnormal(FpExpr::var("b", FpFormat::BF16)),
        FpPred::is_zero(FpExpr::var("b", FpFormat::BF16)),
        FpPred::is_infinite(FpExpr::var("b", FpFormat::BF16)),
    ]);
    let report = prove_fp_with(&cfg, &[], &bf_goal).unwrap();
    assert!(
        matches!(report.verdict, FpVerdict::Unknown(_)),
        "bfloat16 must not count on a single leg: {}",
        report.summary()
    );

    // BVFP: reinterpreted bits round-trip through a BV
    // conversion observation -- from_bits then to_sbv under
    // RTZ equals the signed value of a small integer pattern
    // constructed as an FP literal. Concretely: for a BV
    // variable holding the pattern of 3.0f32, the FP value
    // converts back to integer 3.
    let bits = Expr::bv_var("bits", 32);
    let val = FpExpr::from_bits(FpFormat::F32, bits);
    let assume = FpPred::smt_eq(
        val.clone(),
        FpExpr::lit_bits(3.0f32.to_bits() as u128, FpFormat::F32),
    );
    let goal = FpPred::to_sbv_eq(32, RoundingMode::Rtz, val, Expr::bv(3, 32));
    let report = prove_fp_with(&cfg, &[assume], &goal).unwrap();
    assert!(report.proven(), "{}", report.summary());
    assert_eq!(report.logic, "QF_BVFP");

    // Rounding-mode semantics: 1 + 2^-24 (exactly halfway
    // between 1 and its successor) rounds to 1 under RNE
    // (even), to the successor under RNA/RTP, to 1 under
    // RTN/RTZ. All five modes in one proof each.
    let one = FpExpr::lit_bits(1.0f32.to_bits() as u128, FpFormat::F32);
    let half_ulp = FpExpr::lit_bits((2f32).powi(-24).to_bits() as u128, FpFormat::F32);
    let succ = FpExpr::lit_bits((1.0f32 + (2f32).powi(-23)).to_bits() as u128, FpFormat::F32);
    for (rm, want) in [
        (RoundingMode::Rne, one.clone()),
        (RoundingMode::Rna, succ.clone()),
        (RoundingMode::Rtp, succ),
        (RoundingMode::Rtn, one.clone()),
        (RoundingMode::Rtz, one.clone()),
    ] {
        let goal = FpPred::smt_eq(FpExpr::add(rm, one.clone(), half_ulp.clone()), want);
        let report = prove_fp_with(&cfg, &[], &goal).unwrap();
        assert!(report.proven(), "{rm:?}: {}", report.summary());
    }
}

#[test]
fn mutations_counterexample_replay() {
    if !solver_gate("float_mutations") {
        return;
    }
    let cfg = SolverConfig::default_pair();
    let x = FpExpr::var("x", FpFormat::F32);
    let y = FpExpr::var("y", FpFormat::F32);
    let rne = RoundingMode::Rne;

    // Mutation 1: subtraction does not commute. SAT
    // counterexample, replay-verified concretely.
    let goal = FpPred::smt_eq(
        FpExpr::sub(rne, x.clone(), y.clone()),
        FpExpr::sub(rne, y.clone(), x.clone()),
    );
    let report = prove_fp_with(&cfg, &[], &goal).unwrap();
    assert!(
        matches!(report.verdict, FpVerdict::Sat(_)),
        "{}",
        report.summary()
    );
    assert_eq!(report.replay, Some(true), "{}", report.summary());
    if let FpVerdict::Sat(model) = &report.verdict {
        // The model really falsifies the goal concretely.
        assert!(!goal.eval(model).unwrap());
    }

    // Mutation 2: x + 0 == x without the non-NaN assumption
    // fails exactly at NaN (fp.eq). Counterexample replays.
    let goal = FpPred::eq(
        FpExpr::add(rne, x.clone(), FpExpr::zero(FpFormat::F32, false)),
        x.clone(),
    );
    let report = prove_fp_with(&cfg, &[], &goal).unwrap();
    assert!(
        matches!(report.verdict, FpVerdict::Sat(_)),
        "{}",
        report.summary()
    );
    assert_eq!(report.replay, Some(true), "{}", report.summary());

    // Mutation 3: wrong rounding claim -- halfway case
    // claimed to round up under RNE. Ground goal, SAT.
    let one = FpExpr::lit_bits(1.0f32.to_bits() as u128, FpFormat::F32);
    let half_ulp = FpExpr::lit_bits((2f32).powi(-24).to_bits() as u128, FpFormat::F32);
    let succ = FpExpr::lit_bits((1.0f32 + (2f32).powi(-23)).to_bits() as u128, FpFormat::F32);
    let goal = FpPred::smt_eq(FpExpr::add(rne, one, half_ulp), succ);
    let report = prove_fp_with(&cfg, &[], &goal).unwrap();
    assert!(
        matches!(report.verdict, FpVerdict::Sat(_)),
        "{}",
        report.summary()
    );
    assert_eq!(report.replay, Some(true), "{}", report.summary());

    // Satisfiability route: a subnormal strictly between 0
    // and the smallest normal exists; witness classifies
    // subnormal concretely.
    let report = check_fp_sat_with(
        &cfg,
        &[],
        &[
            FpPred::is_subnormal(x.clone()),
            FpPred::is_positive(x.clone()),
        ],
    )
    .unwrap();
    match &report.verdict {
        FpVerdict::Sat(model) => {
            let bits = model["x"];
            assert_eq!(classify_bits(FpFormat::F32, bits), FpClass::Subnormal);
            assert!(bits & 0x8000_0000 == 0);
        }
        other => panic!("expected SAT witness, got {other:?}: {}", report.summary()),
    }
    assert_eq!(report.replay, Some(true), "{}", report.summary());
}

#[test]
fn refusals_named() {
    // Format mismatch at emission/discharge.
    let bad = FpPred::eq(
        FpExpr::var("x", FpFormat::F32),
        FpExpr::var("y", FpFormat::F64),
    );
    let err = bad.to_smt().unwrap_err();
    assert!(err.contains("format mismatch"), "{err}");
    // Bad custom format.
    assert!(FpFormat::new(1, 24).unwrap_err().contains("named refusal"));
    assert!(FpFormat::new(15, 120).unwrap_err().contains("exceeds 128"));
    // from_bits width mismatch.
    let bad = FpExpr::from_bits(FpFormat::F32, Expr::bv_var("b", 16));
    assert!(bad.format().unwrap_err().contains("width 16"));
    // Evaluator fragment: directed rounding arithmetic and
    // nonstandard formats refuse by name, never approximate.
    let e = env(&[
        ("x", 1.0f32.to_bits() as u128),
        ("y", 1.0f32.to_bits() as u128),
    ]);
    let directed = FpExpr::add(
        RoundingMode::Rtp,
        FpExpr::var("x", FpFormat::F32),
        FpExpr::var("y", FpFormat::F32),
    );
    assert!(directed
        .eval(&e)
        .unwrap_err()
        .contains("outside the concrete evaluator fragment"));
    let bf = FpExpr::add(
        RoundingMode::Rne,
        FpExpr::var("x", FpFormat::BF16),
        FpExpr::var("y", FpFormat::BF16),
    );
    assert!(bf.eval(&e).unwrap_err().contains("bfloat16"));
    // Same variable at two formats in one query.
    if solver_gate("float_refusals") {
        let cfg = SolverConfig::default_pair();
        let goal = FpPred::and(vec![
            FpPred::is_nan(FpExpr::var("x", FpFormat::F32)),
            FpPred::is_nan(FpExpr::var("x", FpFormat::F64)),
        ]);
        let err = prove_fp_with(&cfg, &[], &goal).unwrap_err();
        assert!(err.contains("used at both"), "{err}");
    }
}

#[test]
fn capability_fp_engine_gate() {
    if !solver_gate("float_capability") {
        return;
    }
    // z3/cvc5/bitwuzla carry the FP theory; yices does not
    // and must refuse by name at the capability gate.
    let needs = QueryNeeds::from_logic_name("QF_BVFP").unwrap();
    assert!(needs.fp && needs.bv);
    assert_eq!(needs.logic_name(), "QF_BVFP");
    for kind in [EngineKind::Z3, EngineKind::Cvc5, EngineKind::Bitwuzla] {
        let cfg = SolverConfig::single(kind);
        let caps = cfg.probe();
        assert!(
            caps[0].available && caps[0].fp,
            "{} should probe FP-capable: {}",
            kind.name(),
            caps[0].detail
        );
    }
    let cfg = SolverConfig::single(EngineKind::Yices);
    let caps = cfg.probe();
    if caps[0].available {
        assert!(!caps[0].fp, "yices must not claim FP capability");
        let err = cfg.validate(needs).unwrap_err();
        assert!(err.contains("yices"), "{err}");
        assert!(err.contains("QF_BVFP"), "{err}");
    }
}
