//! Tests for the combinational div/sqrt helpers
//! `ratchet_stdlib::fp_divsqrt::{f32_div, f64_div, f32_sqrt,
//! f64_sqrt}` (float phase part A).
//!
//! Judges:
//! 1. Directed specials with hand-derived result + `fflags`
//!    (canonical NaN for every NaN result whatever the payload,
//!    sNaN NV, inf/zero sign rules, DZ, sqrt of negative/-0,
//!    subnormal tie/underflow, overflow per mode, exact ties
//!    RNE vs RMM, reserved `rm`).
//! 2. Deterministic random vs host `f32`/`f64` div/sqrt under
//!    RNE (>= 20k cases per op per format; host NaN results
//!    canonicalized before comparison).
//! 3. Deterministic random vs the iterative unit's pure
//!    setup/step recurrence (itself judged against an exact
//!    Python model in `tests/fp_divsqrt.rs`) over all five
//!    rounding modes plus reserved encodings, comparing result
//!    bits and flags (>= 20k cases per op per format). This is
//!    the all-modes/flags equivalence judge, since host float
//!    exposes neither other modes nor flags.

use ratchet::Bits;
use ratchet_stdlib::fp_divsqrt::{
    f32_div, f32_sqrt, f64_div, f64_sqrt, fp_divsqrt_setup, fp_divsqrt_step, FpDivSqrtOp,
    FpDivSqrtReq,
};

const NV: u32 = 16;
const DZ: u32 = 8;
const OF: u32 = 4;
const UF: u32 = 2;
const NX: u32 = 1;
const RNE: u32 = 0;
const RTZ: u32 = 1;
const RDN: u32 = 2;
const RUP: u32 = 3;
const RMM: u32 = 4;

/// Host result bits with any NaN canonicalized. Bit inspection,
/// not `is_nan()`: in release builds LLVM folds
/// `is_nan(sqrt(x)) ? CNAN : sqrt(x).to_bits()` to the bits
/// branch (observed on this toolchain), silently un-canonicalizing
/// NaN payloads.
fn canon32(host: f32) -> u32 {
    let b = host.to_bits();
    if b & 0x7f80_0000 == 0x7f80_0000 && b & 0x007f_ffff != 0 {
        0x7fc0_0000
    } else {
        b
    }
}

fn canon64(host: f64) -> u64 {
    let b = host.to_bits();
    if b & 0x7ff0_0000_0000_0000 == 0x7ff0_0000_0000_0000 && b & 0x000f_ffff_ffff_ffff != 0 {
        0x7ff8_0000_0000_0000
    } else {
        b
    }
}

// ============================ directed f32 ============================

#[test]
fn directed_f32_div() {
    const ONE: u32 = 0x3f80_0000;
    const TWO: u32 = 0x4000_0000;
    const THREE: u32 = 0x4040_0000;
    const SIX: u32 = 0x40c0_0000;
    const INF: u32 = 0x7f80_0000;
    const NINF: u32 = 0xff80_0000;
    const ZERO: u32 = 0x0000_0000;
    const NZERO: u32 = 0x8000_0000;
    const CNAN: u32 = 0x7fc0_0000;
    const QNAN_PAY: u32 = 0x7fc0_0001;
    const NQNAN: u32 = 0xffc1_2345;
    const SNAN: u32 = 0x7f80_0001;
    const NSNAN: u32 = 0xffa0_0000;
    const MINSUB: u32 = 0x0000_0001;
    const MAXFIN: u32 = 0x7f7f_ffff;
    // (a, b, rm, want, flags)
    let cases: &[(u32, u32, u32, u32, u32)] = &[
        // NaN inputs: canonical result, NV only for sNaN.
        (QNAN_PAY, ONE, RNE, CNAN, 0),
        (ONE, QNAN_PAY, RNE, CNAN, 0),
        (NQNAN, ONE, RNE, CNAN, 0),
        (SNAN, ONE, RNE, CNAN, NV),
        (ONE, NSNAN, RNE, CNAN, NV),
        (SNAN, QNAN_PAY, RNE, CNAN, NV),
        // Invalid operations.
        (INF, INF, RNE, CNAN, NV),
        (NINF, INF, RNE, CNAN, NV),
        (ZERO, ZERO, RNE, CNAN, NV),
        (NZERO, NZERO, RNE, CNAN, NV),
        (ZERO, NZERO, RNE, CNAN, NV),
        // Divide by zero: signed inf + DZ (finite nonzero only).
        (ONE, ZERO, RNE, INF, DZ),
        (ONE, NZERO, RNE, NINF, DZ),
        (0xbf80_0000, ZERO, RNE, NINF, DZ), // -1 / +0
        (MINSUB, ZERO, RNE, INF, DZ),
        (INF, ZERO, RNE, INF, 0),
        (NINF, NZERO, RNE, INF, 0),
        // Inf / finite, finite / inf, zero / finite: exact.
        (INF, ONE, RNE, INF, 0),
        (INF, 0xbf80_0000, RNE, NINF, 0),
        (ONE, INF, RNE, ZERO, 0),
        (0xbf80_0000, INF, RNE, NZERO, 0),
        (ZERO, INF, RNE, ZERO, 0),
        (ZERO, NINF, RNE, NZERO, 0),
        (NZERO, INF, RNE, NZERO, 0),
        (ZERO, ONE, RNE, ZERO, 0),
        (NZERO, ONE, RNE, NZERO, 0),
        (ZERO, 0xbf80_0000, RNE, NZERO, 0),
        // Exact finite.
        (SIX, THREE, RNE, TWO, 0),
        (MINSUB, MINSUB, RNE, ONE, 0),
        (ONE, TWO, RNE, 0x3f00_0000, 0),
        // 1/3 in every mode.
        (ONE, THREE, RNE, 0x3eaa_aaab, NX),
        (ONE, THREE, RTZ, 0x3eaa_aaaa, NX),
        (ONE, THREE, RDN, 0x3eaa_aaaa, NX),
        (ONE, THREE, RUP, 0x3eaa_aaab, NX),
        (ONE, THREE, RMM, 0x3eaa_aaab, NX),
        (0xbf80_0000, THREE, RDN, 0xbeaa_aaab, NX),
        (0xbf80_0000, THREE, RUP, 0xbeaa_aaaa, NX),
        // (2^23+1)/2^24 = 1/2 + 2^-24 exactly representable
        // (ulp in [1/2, 1) is 2^-24): exact, no flags. An exact
        // tie in the normal range is impossible for
        // same-precision div; the subnormal tie below is where
        // RNE and RMM part ways.
        (0x4b00_0001, 0x4b80_0000, RNE, 0x3f00_0001, 0),
        (0x4b00_0001, 0x4b80_0000, RMM, 0x3f00_0001, 0),
        // Subnormal result: minsub/2 is an exact tie at zero.
        (MINSUB, TWO, RNE, ZERO, UF | NX),
        (MINSUB, TWO, RTZ, ZERO, UF | NX),
        (MINSUB, TWO, RDN, ZERO, UF | NX),
        (MINSUB, TWO, RUP, MINSUB, UF | NX),
        (MINSUB, TWO, RMM, MINSUB, UF | NX),
        (0x8000_0001, TWO, RDN, 0x8000_0001, UF | NX),
        (0x8000_0001, TWO, RUP, NZERO, UF | NX),
        // Denormal dividend, exact normal result.
        (0x0040_0000, 0x0040_0000, RNE, ONE, 0),
        // Overflow per mode/sign.
        (MAXFIN, MINSUB, RNE, INF, OF | NX),
        (MAXFIN, MINSUB, RMM, INF, OF | NX),
        (MAXFIN, MINSUB, RTZ, MAXFIN, OF | NX),
        (MAXFIN, MINSUB, RDN, MAXFIN, OF | NX),
        (MAXFIN, MINSUB, RUP, INF, OF | NX),
        (0xff7f_ffff, MINSUB, RDN, NINF, OF | NX),
        (0xff7f_ffff, MINSUB, RUP, 0xff7f_ffff, OF | NX),
        // Reserved rounding modes: canonical NaN + NV, as the
        // iterative unit defines them.
        (ONE, THREE, 5, CNAN, NV),
        (ONE, THREE, 6, CNAN, NV),
        (ONE, THREE, 7, CNAN, NV),
    ];
    for &(a, b, rm, want, flags) in cases {
        let (got, got_flags) = f32_div(
            Bits::<32>::from_u64(a as u64),
            Bits::<32>::from_u64(b as u64),
            rm,
        );
        assert_eq!(
            (got.to_u64() as u32, got_flags),
            (want, flags),
            "f32_div a={a:#010x} b={b:#010x} rm={rm}"
        );
    }
}

#[test]
fn directed_f32_sqrt() {
    const ONE: u32 = 0x3f80_0000;
    const TWO: u32 = 0x4000_0000;
    const FOUR: u32 = 0x4080_0000;
    const INF: u32 = 0x7f80_0000;
    const NINF: u32 = 0xff80_0000;
    const ZERO: u32 = 0x0000_0000;
    const NZERO: u32 = 0x8000_0000;
    const CNAN: u32 = 0x7fc0_0000;
    // (a, rm, want, flags)
    let cases: &[(u32, u32, u32, u32)] = &[
        (0x7fc0_0001, RNE, CNAN, 0),  // qNaN payload
        (0xffc1_2345, RNE, CNAN, 0),  // -qNaN
        (0x7f80_0001, RNE, CNAN, NV), // sNaN
        (0xffa0_0000, RNE, CNAN, NV), // -sNaN
        (0xbf80_0000, RNE, CNAN, NV), // sqrt(-1)
        (0x8000_0001, RNE, CNAN, NV), // sqrt(-minsub)
        (NINF, RNE, CNAN, NV),        // sqrt(-inf)
        (INF, RNE, INF, 0),
        (ZERO, RNE, ZERO, 0),
        (NZERO, RNE, NZERO, 0),
        (ONE, RNE, ONE, 0),
        (FOUR, RNE, TWO, 0),
        (TWO, RNE, 0x3fb5_04f3, NX), // sqrt(2)
        (TWO, RTZ, 0x3fb5_04f3, NX),
        (TWO, RUP, 0x3fb5_04f4, NX),
        (0x0000_0001, RNE, 0x1a35_04f3, NX), // sqrt(minsub), normal result
        (0x7f7f_ffff, RNE, 0x5f7f_ffff, NX), // sqrt(maxfin)
        (TWO, 5, CNAN, NV),                  // reserved rm
        (TWO, 7, CNAN, NV),
    ];
    for &(a, rm, want, flags) in cases {
        let (got, got_flags) = f32_sqrt(Bits::<32>::from_u64(a as u64), rm);
        assert_eq!(
            (got.to_u64() as u32, got_flags),
            (want, flags),
            "f32_sqrt a={a:#010x} rm={rm}"
        );
        // Cross-check RNE result bits against host.
        if rm == RNE {
            let want_host = canon32(f32::from_bits(a).sqrt());
            assert_eq!(got.to_u64() as u32, want_host, "host f32_sqrt a={a:#010x}");
        }
    }
}

// ============================ directed f64 ============================

#[test]
fn directed_f64_div() {
    const ONE: u64 = 0x3ff0_0000_0000_0000;
    const TWO: u64 = 0x4000_0000_0000_0000;
    const THREE: u64 = 0x4008_0000_0000_0000;
    const SIX: u64 = 0x4018_0000_0000_0000;
    const INF: u64 = 0x7ff0_0000_0000_0000;
    const NINF: u64 = 0xfff0_0000_0000_0000;
    const ZERO: u64 = 0;
    const NZERO: u64 = 0x8000_0000_0000_0000;
    const CNAN: u64 = 0x7ff8_0000_0000_0000;
    const MINSUB: u64 = 1;
    const MAXFIN: u64 = 0x7fef_ffff_ffff_ffff;
    let cases: &[(u64, u64, u32, u64, u32)] = &[
        (0x7ff8_0000_0000_0001, ONE, RNE, CNAN, 0),
        (0xfff8_1234_5678_9abc, ONE, RNE, CNAN, 0),
        (0x7ff0_0000_0000_0001, ONE, RNE, CNAN, NV),
        (ONE, 0xfff4_0000_0000_0000, RNE, CNAN, NV),
        (INF, INF, RNE, CNAN, NV),
        (ZERO, ZERO, RNE, CNAN, NV),
        (NZERO, ZERO, RNE, CNAN, NV),
        (ONE, ZERO, RNE, INF, DZ),
        (ONE, NZERO, RNE, NINF, DZ),
        (0xbff0_0000_0000_0000, ZERO, RNE, NINF, DZ),
        (INF, ZERO, RNE, INF, 0),
        (INF, ONE, RNE, INF, 0),
        (ONE, INF, RNE, ZERO, 0),
        (0xbff0_0000_0000_0000, INF, RNE, NZERO, 0),
        (ZERO, NINF, RNE, NZERO, 0),
        (NZERO, ONE, RNE, NZERO, 0),
        (SIX, THREE, RNE, TWO, 0),
        (MINSUB, MINSUB, RNE, ONE, 0),
        (ONE, THREE, RNE, 0x3fd5_5555_5555_5555, NX),
        (ONE, THREE, RTZ, 0x3fd5_5555_5555_5555, NX),
        (ONE, THREE, RUP, 0x3fd5_5555_5555_5556, NX),
        (ONE, THREE, RMM, 0x3fd5_5555_5555_5555, NX),
        // (2^52+1)/2^53 = 1/2 + 2^-53 exactly representable.
        (
            0x4330_0000_0000_0001,
            0x4340_0000_0000_0000,
            RNE,
            0x3fe0_0000_0000_0001,
            0,
        ),
        // Subnormal tie at zero.
        (MINSUB, TWO, RNE, ZERO, UF | NX),
        (MINSUB, TWO, RUP, MINSUB, UF | NX),
        (MINSUB, TWO, RMM, MINSUB, UF | NX),
        (
            0x8000_0000_0000_0001,
            TWO,
            RDN,
            0x8000_0000_0000_0001,
            UF | NX,
        ),
        // Overflow per mode/sign.
        (MAXFIN, MINSUB, RNE, INF, OF | NX),
        (MAXFIN, MINSUB, RTZ, MAXFIN, OF | NX),
        (MAXFIN, MINSUB, RDN, MAXFIN, OF | NX),
        (0xffef_ffff_ffff_ffff, MINSUB, RDN, NINF, OF | NX),
        (ONE, THREE, 5, CNAN, NV),
        (ONE, THREE, 7, CNAN, NV),
    ];
    for &(a, b, rm, want, flags) in cases {
        let (got, got_flags) = f64_div(Bits::<64>::from_u64(a), Bits::<64>::from_u64(b), rm);
        assert_eq!(
            (got.to_u64(), got_flags),
            (want, flags),
            "f64_div a={a:#018x} b={b:#018x} rm={rm}"
        );
    }
}

#[test]
fn directed_f64_sqrt() {
    const ONE: u64 = 0x3ff0_0000_0000_0000;
    const TWO: u64 = 0x4000_0000_0000_0000;
    const FOUR: u64 = 0x4010_0000_0000_0000;
    const INF: u64 = 0x7ff0_0000_0000_0000;
    const NINF: u64 = 0xfff0_0000_0000_0000;
    const ZERO: u64 = 0;
    const NZERO: u64 = 0x8000_0000_0000_0000;
    const CNAN: u64 = 0x7ff8_0000_0000_0000;
    let cases: &[(u64, u32, u64, u32)] = &[
        (0x7ff8_0000_0000_0001, RNE, CNAN, 0),
        (0xfff8_1234_5678_9abc, RNE, CNAN, 0),
        (0x7ff0_0000_0000_0001, RNE, CNAN, NV),
        (0xfff4_0000_0000_0000, RNE, CNAN, NV),
        (0xbff0_0000_0000_0000, RNE, CNAN, NV),
        (0x8000_0000_0000_0001, RNE, CNAN, NV),
        (NINF, RNE, CNAN, NV),
        (INF, RNE, INF, 0),
        (ZERO, RNE, ZERO, 0),
        (NZERO, RNE, NZERO, 0),
        (ONE, RNE, ONE, 0),
        (FOUR, RNE, TWO, 0),
        (TWO, RNE, 0x3ff6_a09e_667f_3bcd, NX),
        (TWO, RTZ, 0x3ff6_a09e_667f_3bcc, NX), // RNE rounded up
        (TWO, RUP, 0x3ff6_a09e_667f_3bcd, NX), // exact value in (bcc, bcd), above midpoint
        // sqrt(minsub) = sqrt(2^-1074) = 2^-537, exact.
        (1, RNE, 0x1e60_0000_0000_0000, 0),
        (0x7fef_ffff_ffff_ffff, RNE, 0x5fef_ffff_ffff_ffff, NX),
        (TWO, 6, CNAN, NV),
    ];
    for &(a, rm, want, flags) in cases {
        let (got, got_flags) = f64_sqrt(Bits::<64>::from_u64(a), rm);
        assert_eq!(
            (got.to_u64(), got_flags),
            (want, flags),
            "f64_sqrt a={a:#018x} rm={rm}"
        );
        if rm == RNE {
            let want_host = canon64(f64::from_bits(a).sqrt());
            assert_eq!(got.to_u64(), want_host, "host f64_sqrt a={a:#018x}");
        }
    }
}

// ============================ random machinery ============================

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        // xorshift64*
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// Operand generator biased across raw bits, finite values,
/// boundary exponents (subnormal / emin / emax neighbourhoods),
/// edge fractions, and specials. Raw pattern in the low W bits.
fn operand<const W: usize, const EXP: usize, const MAN: usize>(rng: &mut Rng) -> u64 {
    let sign = rng.below(2) << (W - 1);
    let exp_max = (1u64 << EXP) - 1;
    let bias = (1u64 << (EXP - 1)) - 1;
    let frac_mask = (1u64 << MAN) - 1;
    let (expf, frac) = match rng.below(8) {
        0 => {
            // Fully raw (NaNs/infs at natural density).
            let raw = rng.next();
            return if W == 64 {
                raw
            } else {
                raw & ((1u64 << W) - 1)
            };
        }
        1 => (rng.below(exp_max), rng.next() & frac_mask), // finite, any exp
        2 => {
            // Boundary exponent fields.
            let fields = [
                0,
                1,
                2,
                3,
                bias - 2,
                bias - 1,
                bias,
                bias + 1,
                bias + 2,
                exp_max - 3,
                exp_max - 2,
                exp_max - 1,
            ];
            (
                fields[rng.below(fields.len() as u64) as usize],
                rng.next() & frac_mask,
            )
        }
        3 => {
            // Edge fractions at a boundary exponent.
            let fracs = [
                0,
                1,
                2,
                frac_mask,
                frac_mask - 1,
                1 << (MAN - 1),
                (1 << (MAN - 1)) - 1,
            ];
            (
                [0, 1, bias, exp_max - 1][rng.below(4) as usize],
                fracs[rng.below(fracs.len() as u64) as usize],
            )
        }
        4 => {
            // Specials: zero / inf / qNaN / sNaN with payloads.
            let fracs = [0, 1, 1 << (MAN - 1), (1 << (MAN - 1)) | 1, frac_mask];
            (
                [0, exp_max][rng.below(2) as usize],
                fracs[rng.below(fracs.len() as u64) as usize],
            )
        }
        5 => (bias - 4 + rng.below(9), rng.next() & frac_mask), // near 1.0
        6 => (rng.below(4), rng.next() & frac_mask),            // subnormal/tiny
        _ => (exp_max - 4 + rng.below(4), rng.next() & frac_mask), // huge (finite)
    };
    sign | (expf << MAN) | frac
}

fn run_iterative<const W: usize, const EXP: usize, const MAN: usize>(
    sqrt: bool,
    rm: u32,
    a: u64,
    b: u64,
) -> (u64, u32) {
    let req = FpDivSqrtReq::<W> {
        op: if sqrt {
            FpDivSqrtOp::Sqrt
        } else {
            FpDivSqrtOp::Div
        },
        rm: Bits::<3>::from_u64(rm as u64),
        a: Bits::<W>::from_u64(a),
        b: Bits::<W>::from_u64(b),
    };
    let mut st = fp_divsqrt_setup::<W, EXP, MAN>(req);
    let mut steps = 0u32;
    while st.phase == 1 {
        st = fp_divsqrt_step::<W, EXP, MAN>(st);
        steps += 1;
        assert!(steps <= MAN as u32 + 4, "recurrence overran");
    }
    assert_eq!(st.phase, 2);
    (st.result, st.fflags)
}

const N_RANDOM: usize = 25_000;

// ============================ host RNE random ============================

#[test]
fn host_rne_random_f32() {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let (mut div_cases, mut sqrt_cases) = (0usize, 0usize);
    for _ in 0..N_RANDOM {
        let a = operand::<32, 8, 23>(&mut rng) as u32;
        let b = operand::<32, 8, 23>(&mut rng) as u32;
        let (got, _) = f32_div(
            Bits::<32>::from_u64(a as u64),
            Bits::<32>::from_u64(b as u64),
            RNE,
        );
        let want = canon32(f32::from_bits(a) / f32::from_bits(b));
        assert_eq!(got.to_u64() as u32, want, "f32_div a={a:#010x} b={b:#010x}");
        div_cases += 1;

        let (got, _) = f32_sqrt(Bits::<32>::from_u64(a as u64), RNE);
        let want = canon32(f32::from_bits(a).sqrt());
        assert_eq!(got.to_u64() as u32, want, "f32_sqrt a={a:#010x}");
        sqrt_cases += 1;
    }
    assert!(div_cases >= 20_000 && sqrt_cases >= 20_000);
}

#[test]
fn host_rne_random_f64() {
    let mut rng = Rng(0xbf58_476d_1ce4_e5b9);
    let (mut div_cases, mut sqrt_cases) = (0usize, 0usize);
    for _ in 0..N_RANDOM {
        let a = operand::<64, 11, 52>(&mut rng);
        let b = operand::<64, 11, 52>(&mut rng);
        let (got, _) = f64_div(Bits::<64>::from_u64(a), Bits::<64>::from_u64(b), RNE);
        let want = canon64(f64::from_bits(a) / f64::from_bits(b));
        assert_eq!(got.to_u64(), want, "f64_div a={a:#018x} b={b:#018x}");
        div_cases += 1;

        let (got, _) = f64_sqrt(Bits::<64>::from_u64(a), RNE);
        let want = canon64(f64::from_bits(a).sqrt());
        assert_eq!(got.to_u64(), want, "f64_sqrt a={a:#018x}");
        sqrt_cases += 1;
    }
    assert!(div_cases >= 20_000 && sqrt_cases >= 20_000);
}

// ====================== comb vs iterative, all modes ======================

#[test]
fn comb_vs_iterative_random_f32() {
    let mut rng = Rng(0x94d0_49bb_1331_11eb);
    let (mut div_cases, mut sqrt_cases) = (0usize, 0usize);
    for i in 0..N_RANDOM {
        // Cycle all five modes; sprinkle reserved encodings.
        let rm = if i % 997 == 0 {
            5 + (i / 997) as u32 % 3
        } else {
            (i % 5) as u32
        };
        let a = operand::<32, 8, 23>(&mut rng);
        let b = operand::<32, 8, 23>(&mut rng);
        let (got, got_flags) = f32_div(Bits::<32>::from_u64(a), Bits::<32>::from_u64(b), rm);
        let want = run_iterative::<32, 8, 23>(false, rm, a, b);
        assert_eq!(
            (got.to_u64(), got_flags),
            want,
            "f32_div a={a:#010x} b={b:#010x} rm={rm}"
        );
        div_cases += 1;

        let (got, got_flags) = f32_sqrt(Bits::<32>::from_u64(a), rm);
        let want = run_iterative::<32, 8, 23>(true, rm, a, 0);
        assert_eq!(
            (got.to_u64(), got_flags),
            want,
            "f32_sqrt a={a:#010x} rm={rm}"
        );
        sqrt_cases += 1;
    }
    assert!(div_cases >= 20_000 && sqrt_cases >= 20_000);
}

#[test]
fn comb_vs_iterative_random_f64() {
    let mut rng = Rng(0x2545_f491_4f6c_dd1d);
    let (mut div_cases, mut sqrt_cases) = (0usize, 0usize);
    for i in 0..N_RANDOM {
        let rm = if i % 997 == 0 {
            5 + (i / 997) as u32 % 3
        } else {
            (i % 5) as u32
        };
        let a = operand::<64, 11, 52>(&mut rng);
        let b = operand::<64, 11, 52>(&mut rng);
        let (got, got_flags) = f64_div(Bits::<64>::from_u64(a), Bits::<64>::from_u64(b), rm);
        let want = run_iterative::<64, 11, 52>(false, rm, a, b);
        assert_eq!(
            (got.to_u64(), got_flags),
            want,
            "f64_div a={a:#018x} b={b:#018x} rm={rm}"
        );
        div_cases += 1;

        let (got, got_flags) = f64_sqrt(Bits::<64>::from_u64(a), rm);
        let want = run_iterative::<64, 11, 52>(true, rm, a, 0);
        assert_eq!(
            (got.to_u64(), got_flags),
            want,
            "f64_sqrt a={a:#018x} rm={rm}"
        );
        sqrt_cases += 1;
    }
    assert!(div_cases >= 20_000 && sqrt_cases >= 20_000);
}

/// Specials cross-product, every `rm` encoding 0..=7, comb vs
/// iterative (result + flags).
#[test]
fn comb_vs_iterative_specials_cross() {
    let pool32: [u64; 16] = [
        0x0000_0000,
        0x8000_0000,
        0x3f80_0000,
        0xbf80_0000,
        0x7f80_0000,
        0xff80_0000,
        0x7fc0_0000,
        0x7fc0_0001,
        0xffc1_2345,
        0x7f80_0001,
        0xffa0_0000,
        0x0000_0001,
        0x8000_0001,
        0x007f_ffff,
        0x0080_0000,
        0x7f7f_ffff,
    ];
    for rm in 0..=7u32 {
        for &a in &pool32 {
            let (got, gf) = f32_sqrt(Bits::<32>::from_u64(a), rm);
            assert_eq!(
                (got.to_u64(), gf),
                run_iterative::<32, 8, 23>(true, rm, a, 0),
                "f32_sqrt a={a:#010x} rm={rm}"
            );
            for &b in &pool32 {
                let (got, gf) = f32_div(Bits::<32>::from_u64(a), Bits::<32>::from_u64(b), rm);
                assert_eq!(
                    (got.to_u64(), gf),
                    run_iterative::<32, 8, 23>(false, rm, a, b),
                    "f32_div a={a:#010x} b={b:#010x} rm={rm}"
                );
            }
        }
    }
    let pool64: [u64; 16] = [
        0x0000_0000_0000_0000,
        0x8000_0000_0000_0000,
        0x3ff0_0000_0000_0000,
        0xbff0_0000_0000_0000,
        0x7ff0_0000_0000_0000,
        0xfff0_0000_0000_0000,
        0x7ff8_0000_0000_0000,
        0x7ff8_0000_0000_0001,
        0xfff8_1234_5678_9abc,
        0x7ff0_0000_0000_0001,
        0xfff4_0000_0000_0000,
        0x0000_0000_0000_0001,
        0x8000_0000_0000_0001,
        0x000f_ffff_ffff_ffff,
        0x0010_0000_0000_0000,
        0x7fef_ffff_ffff_ffff,
    ];
    for rm in 0..=7u32 {
        for &a in &pool64 {
            let (got, gf) = f64_sqrt(Bits::<64>::from_u64(a), rm);
            assert_eq!(
                (got.to_u64(), gf),
                run_iterative::<64, 11, 52>(true, rm, a, 0),
                "f64_sqrt a={a:#018x} rm={rm}"
            );
            for &b in &pool64 {
                let (got, gf) = f64_div(Bits::<64>::from_u64(a), Bits::<64>::from_u64(b), rm);
                assert_eq!(
                    (got.to_u64(), gf),
                    run_iterative::<64, 11, 52>(false, rm, a, b),
                    "f64_div a={a:#018x} b={b:#018x} rm={rm}"
                );
            }
        }
    }
}
