//! FP bit-level layer: sNaN/qNaN/payload classification,
//! quieting, canonical NaN, payload propagation policies,
//! and `has_bits` pattern observation -- exhaustive binary16
//! differential against an independent decode, solver proofs
//! pair-required, and the mutation that matters: claiming
//! exact canonical bits for an arithmetic NaN result is NOT
//! provable (SMT NaN is one value), while exact bits for a
//! non-NaN result are.

use ratchet_formal::float::{
    bits_abs, bits_copysign, bits_exponent, bits_fraction, bits_is_canonical_nan, bits_is_nan,
    bits_is_qnan, bits_is_snan, bits_make_nan, bits_neg, bits_payload, bits_quiet_nan, bits_sign,
    classify_nan_bits, is_qnan_bits, is_snan_bits, nan_payload_bits, nan_result_bits, prove_fp,
    quiet_nan_bits, FpExpr, FpFormat, FpNanKind, FpNanPolicy, FpPred, FpVerdict, RoundingMode,
};
use ratchet_formal::smt::Expr;
use ratchet_formal::solver_gate;
use std::collections::BTreeMap;

fn env(pairs: &[(&str, u128)]) -> BTreeMap<String, u128> {
    pairs.iter().map(|(k, v)| (k.to_string(), *v)).collect()
}

#[test]
fn nan_kind_payload_exhaustive_binary16() {
    let f = FpFormat::F16;
    for bits in 0..=0xffffu128 {
        let exp = (bits >> 10) & 0x1f;
        let frac = bits & 0x3ff;
        let is_nan = exp == 0x1f && frac != 0;
        let quiet = frac & 0x200 != 0;
        let want = if !is_nan {
            None
        } else if quiet {
            Some(FpNanKind::Quiet)
        } else {
            Some(FpNanKind::Signaling)
        };
        assert_eq!(classify_nan_bits(f, bits), want, "bits {bits:#x}");
        assert_eq!(is_snan_bits(f, bits), want == Some(FpNanKind::Signaling));
        assert_eq!(is_qnan_bits(f, bits), want == Some(FpNanKind::Quiet));
        assert_eq!(
            nan_payload_bits(f, bits),
            if is_nan { Some(frac & 0x1ff) } else { None },
            "bits {bits:#x}"
        );
        // Quieting: sNaN gains exactly the quiet bit, sign
        // and payload preserved; everything else unchanged.
        let q = quiet_nan_bits(f, bits);
        if want == Some(FpNanKind::Signaling) {
            assert_eq!(q, bits | 0x200, "bits {bits:#x}");
            assert_eq!(classify_nan_bits(f, q), Some(FpNanKind::Quiet));
            assert_eq!(nan_payload_bits(f, q), nan_payload_bits(f, bits));
        } else {
            assert_eq!(q, bits, "bits {bits:#x}");
        }
        // BV predicates agree through the embedded evaluator.
        let e = env(&[("p", bits)]);
        let p = Expr::bv_var("p", 16);
        assert_eq!(
            FpPred::bv(bits_is_nan(f, p.clone()).unwrap())
                .eval(&e)
                .unwrap(),
            is_nan
        );
        assert_eq!(
            FpPred::bv(bits_is_snan(f, p.clone()).unwrap())
                .eval(&e)
                .unwrap(),
            want == Some(FpNanKind::Signaling)
        );
        assert_eq!(
            FpPred::bv(bits_is_qnan(f, p.clone()).unwrap())
                .eval(&e)
                .unwrap(),
            want == Some(FpNanKind::Quiet)
        );
        assert_eq!(
            FpPred::bv(bits_is_canonical_nan(f, p, None).unwrap())
                .eval(&e)
                .unwrap(),
            bits == 0x7e00 || bits == 0xfe00
        );
    }
    assert_eq!(f.canonical_nan_bits(false), 0x7e00);
    assert_eq!(FpFormat::F32.canonical_nan_bits(false), 0x7fc0_0000);
    assert_eq!(
        FpFormat::F64.canonical_nan_bits(true),
        0xfff8_0000_0000_0000
    );
}

#[test]
fn fields_and_pattern_ops_differential() {
    // Random binary32 patterns: field extraction and
    // abs/neg/copysign/quiet/make_nan against direct bit ops
    // computed independently here, via concrete evaluation
    // of the embedded BV expressions.
    let f = FpFormat::F32;
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut rng = move || {
        seed ^= seed >> 12;
        seed ^= seed << 25;
        seed ^= seed >> 27;
        seed.wrapping_mul(0x2545_f491_4f6c_dd1d)
    };
    // eval through FpPred::has_bits against a literal value:
    // pattern expression == expected pattern, as a BV eq.
    let check = |expr: Expr, want: u128, e: &BTreeMap<String, u128>| {
        let w = match expr.sort() {
            ratchet_formal::smt::Sort::Bv(w) => w,
            s => panic!("sort {s:?}"),
        };
        assert!(
            FpPred::bv(Expr::eq(expr, Expr::bv(want, w)))
                .eval(e)
                .unwrap(),
            "want {want:#x}"
        );
    };
    for _ in 0..4000 {
        let (x, y) = (rng() as u32 as u128, rng() as u32 as u128);
        let e = env(&[("p", x), ("q", y)]);
        let (p, q) = (Expr::bv_var("p", 32), Expr::bv_var("q", 32));
        check(bits_sign(f, p.clone()).unwrap(), x >> 31, &e);
        check(bits_exponent(f, p.clone()).unwrap(), (x >> 23) & 0xff, &e);
        check(bits_fraction(f, p.clone()).unwrap(), x & 0x7f_ffff, &e);
        check(bits_payload(f, p.clone()).unwrap(), x & 0x3f_ffff, &e);
        check(bits_abs(f, p.clone()).unwrap(), x & 0x7fff_ffff, &e);
        check(bits_neg(f, p.clone()).unwrap(), x ^ 0x8000_0000, &e);
        check(
            bits_copysign(f, p.clone(), q).unwrap(),
            (x & 0x7fff_ffff) | (y & 0x8000_0000),
            &e,
        );
        check(bits_quiet_nan(f, p).unwrap(), quiet_nan_bits(f, x), &e);
    }
    // make_nan: sign/payload/kind round-trip.
    for (sign, payload, signaling, want) in [
        (0u128, 0u128, false, 0x7fc0_0000u128),
        (1, 0x12345, false, 0xffc0_0000 | 0x12345),
        (0, 1, true, 0x7f80_0001),
        (1, 0x3f_ffff, true, 0xffbf_ffff),
    ] {
        let e = env(&[("s", sign), ("pl", payload)]);
        let expr = bits_make_nan(
            f,
            Expr::bv_var("s", 1),
            Expr::bv_var("pl", f.payload_bits()),
            signaling,
        )
        .unwrap();
        check(expr, want, &e);
        assert_eq!(
            classify_nan_bits(f, want),
            Some(if signaling {
                FpNanKind::Signaling
            } else {
                FpNanKind::Quiet
            })
        );
        assert_eq!(nan_payload_bits(f, want), Some(payload));
    }
}

#[test]
fn nan_policy_differential_binary16() {
    // Every pair of representative patterns (sNaN/qNaN with
    // payloads, infinities, zeros, finite) under each policy
    // vs the policy stated directly here.
    let f = FpFormat::F16;
    let pats: [u128; 8] = [
        0x7d55, // sNaN payload 0x155
        0xfe01, // negative qNaN payload 1
        0x7e00, // canonical qNaN
        0x7c00, // +inf
        0xfc00, // -inf
        0x0000, // +0
        0x3c00, // 1.0
        0x8000, // -0
    ];
    for policy in [
        FpNanPolicy::Canonical,
        FpNanPolicy::PropagateFirst,
        FpNanPolicy::PropagateSecond,
    ] {
        for &a in &pats {
            for &b in &pats {
                let want = match policy {
                    FpNanPolicy::Canonical => 0x7e00,
                    FpNanPolicy::PropagateFirst => {
                        if is_snan_bits(f, a) || is_qnan_bits(f, a) {
                            quiet_nan_bits(f, a)
                        } else if is_snan_bits(f, b) || is_qnan_bits(f, b) {
                            quiet_nan_bits(f, b)
                        } else {
                            0x7e00
                        }
                    }
                    FpNanPolicy::PropagateSecond => {
                        if is_snan_bits(f, b) || is_qnan_bits(f, b) {
                            quiet_nan_bits(f, b)
                        } else if is_snan_bits(f, a) || is_qnan_bits(f, a) {
                            quiet_nan_bits(f, a)
                        } else {
                            0x7e00
                        }
                    }
                };
                let e = env(&[("a", a), ("b", b)]);
                let expr = nan_result_bits(f, policy, Expr::bv_var("a", 16), Expr::bv_var("b", 16))
                    .unwrap();
                assert!(
                    FpPred::bv(Expr::eq(expr, Expr::bv(want, 16)))
                        .eval(&e)
                        .unwrap(),
                    "{policy:?} a={a:#x} b={b:#x} want {want:#x}"
                );
                // Result is always a quiet NaN.
                assert_eq!(classify_nan_bits(f, want), Some(FpNanKind::Quiet));
            }
        }
    }
}

#[test]
fn has_bits_solver_proofs_and_mutation() {
    if !solver_gate("has_bits_solver_proofs_and_mutation") {
        return;
    }
    let f = FpFormat::F32;
    let x = FpExpr::var("x", f);
    let r = Expr::bv_var("r", 32);

    // Exact bits for a non-NaN value: pattern observation
    // plus non-NaN determines the pattern uniquely -- two
    // patterns of one non-NaN value are equal.
    let goal = FpPred::implies(
        FpPred::and(vec![
            FpPred::has_bits(x.clone(), r.clone()),
            FpPred::has_bits(x.clone(), Expr::bv_var("s", 32)),
            FpPred::not(FpPred::is_nan(x.clone())),
        ]),
        FpPred::bv(Expr::eq(r.clone(), Expr::bv_var("s", 32))),
    );
    let report = prove_fp(&[], &goal).unwrap();
    assert!(report.proven(), "{}", report.summary());

    // Set-valued for NaN: canonical and signaling-payload
    // patterns both observe the same NaN value.
    let nan = FpExpr::nan(f);
    for pat in [0x7fc0_0000u128, 0x7f80_0001, 0xffc1_2345] {
        let report = prove_fp(&[], &FpPred::has_bits(nan.clone(), Expr::bv(pat, 32))).unwrap();
        assert!(report.proven(), "pat {pat:#x}: {}", report.summary());
    }

    // Mutation / boundary: exact canonical bits for an
    // arithmetic NaN result (0/0) is NOT provable -- the
    // negation is SAT with a non-canonical NaN pattern,
    // replay-verified. This is why payload contracts are
    // assumptions on the carried pattern, not theorems.
    let zero = FpExpr::zero(f, false);
    let q = FpExpr::div(RoundingMode::Rne, zero.clone(), zero);
    let claim = FpPred::implies(
        FpPred::has_bits(q, r.clone()),
        FpPred::bv(Expr::eq(r.clone(), Expr::bv(0x7fc0_0000, 32))),
    );
    let report = prove_fp(&[], &claim).unwrap();
    assert!(!report.proven(), "{}", report.summary());
    match &report.verdict {
        FpVerdict::Sat(model) => {
            let pat = model["r"];
            assert_ne!(pat, 0x7fc0_0000);
            assert!(is_snan_bits(f, pat) || is_qnan_bits(f, pat), "pat {pat:#x}");
        }
        v => panic!("expected SAT counterexample, got {v:?}"),
    }
    assert_eq!(report.replay, Some(true), "{}", report.summary());

    // Quieting contract, proven over symbolic patterns:
    // quiet(sNaN) is qNaN with sign/payload preserved;
    // quiet is identity on non-sNaN.
    let p = Expr::bv_var("p", 32);
    let quieted = bits_quiet_nan(f, p.clone()).unwrap();
    let goal = FpPred::implies(
        FpPred::bv(bits_is_snan(f, p.clone()).unwrap()),
        FpPred::and(vec![
            FpPred::bv(bits_is_qnan(f, quieted.clone()).unwrap()),
            FpPred::bv(Expr::eq(
                bits_payload(f, quieted.clone()).unwrap(),
                bits_payload(f, p.clone()).unwrap(),
            )),
            FpPred::bv(Expr::eq(
                bits_sign(f, quieted).unwrap(),
                bits_sign(f, p.clone()).unwrap(),
            )),
        ]),
    );
    let report = prove_fp(&[], &goal).unwrap();
    assert!(report.proven(), "{}", report.summary());

    // Propagation policy contract: propagate-first result
    // is always qNaN, and equals quiet(a) when a is NaN.
    let (a, b) = (Expr::bv_var("a", 32), Expr::bv_var("b", 32));
    let res = nan_result_bits(f, FpNanPolicy::PropagateFirst, a.clone(), b).unwrap();
    let goal = FpPred::and(vec![
        FpPred::bv(bits_is_qnan(f, res.clone()).unwrap()),
        FpPred::implies(
            FpPred::bv(bits_is_nan(f, a.clone()).unwrap()),
            FpPred::bv(Expr::eq(res, bits_quiet_nan(f, a).unwrap())),
        ),
    ]);
    let report = prove_fp(&[], &goal).unwrap();
    assert!(report.proven(), "{}", report.summary());
}

#[test]
fn bit_level_refusals_named() {
    let f = FpFormat::F32;
    // Width mismatch refuses by name everywhere.
    assert!(bits_is_snan(f, Expr::bv_var("p", 16))
        .unwrap_err()
        .contains("named refusal"));
    assert!(bits_payload(f, Expr::bv_var("p", 64))
        .unwrap_err()
        .contains("named refusal"));
    assert!(nan_result_bits(
        f,
        FpNanPolicy::Canonical,
        Expr::bv_var("a", 32),
        Expr::bv_var("b", 16)
    )
    .unwrap_err()
    .contains("named refusal"));
    // Payload that does not fit / signaling zero payload.
    assert!(FpExpr::nan_with_payload(f, false, 1 << 22, false)
        .unwrap_err()
        .contains("named refusal"));
    assert!(FpExpr::nan_with_payload(f, false, 0, true)
        .unwrap_err()
        .contains("infinity"));
    // has_bits width mismatch and non-Bool embedding refuse
    // at discharge validation, before any solver leg.
    let bad = FpPred::has_bits(FpExpr::var("x", f), Expr::bv_var("r", 16));
    assert!(bad.to_smt().unwrap_err().contains("named refusal"));
    let bad = FpPred::bv(Expr::bv_var("r", 32));
    assert!(bad.to_smt().unwrap_err().contains("not Bool"));
    // A format with no payload bits: binary format eb=2,
    // sb=2 has one fraction bit, which is the quiet bit.
    let tiny = FpFormat::new(2, 2).unwrap();
    assert_eq!(tiny.payload_bits(), 0);
    assert!(bits_payload(tiny, Expr::bv_var("p", 4))
        .unwrap_err()
        .contains("no payload bits"));
    assert!(
        bits_make_nan(tiny, Expr::bv_var("s", 1), Expr::bv(0, 1), false)
            .unwrap_err()
            .contains("canonical")
    );
    // Canonical NaN literal evaluates to its pattern, and
    // has_bits observes it (and any other NaN pattern).
    let e = env(&[]);
    let c = FpExpr::canonical_nan(f, false);
    assert_eq!(c.eval(&e).unwrap(), 0x7fc0_0000);
    assert!(FpPred::has_bits(c.clone(), Expr::bv(0x7fc0_0000, 32))
        .eval(&e)
        .unwrap());
    assert!(FpPred::has_bits(c, Expr::bv(0x7f80_0001, 32))
        .eval(&e)
        .unwrap());
}
