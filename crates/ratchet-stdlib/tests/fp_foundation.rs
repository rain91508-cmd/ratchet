//! Tests for `ratchet_stdlib::fp_foundation`.
//!
//! Judge: RISC-V semantics golden — exhaustive H (all 65536
//! patterns) for classify and H->S/D widening, exhaustive-H x
//! special-subset for sgnj/min/max/cmp, directed TestFloat-style
//! vectors (specials, saturation, all rounding modes), and
//! randomized F/D against host f32/f64 (RNE).

use ratchet::Bits;
use ratchet_stdlib::fp_foundation::pure;

const NV: u32 = 16;
const OF: u32 = 4;
const UF: u32 = 2;
const NX: u32 = 1;
const RNE: u32 = 0;
const RTZ: u32 = 1;
const RDN: u32 = 2;
const RUP: u32 = 3;
const RMM: u32 = 4;

fn b16(v: u64) -> Bits<16> {
    Bits::<16>::from_u64(v)
}
fn b32(v: u64) -> Bits<32> {
    Bits::<32>::from_u64(v)
}
fn b64(v: u64) -> Bits<64> {
    Bits::<64>::from_u64(v)
}

/// Deterministic xorshift64* for randomized vectors.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
}

/// Exact H value as f64 (H is exactly representable in f64);
/// NaN payloads collapse, sign of zero preserved.
fn h_to_f64(raw: u64) -> f64 {
    let sign = raw >> 15 & 1 != 0;
    let expf = (raw >> 10) & 0x1f;
    let frac = raw & 0x3ff;
    let mag = if expf == 0x1f {
        if frac == 0 {
            f64::INFINITY
        } else {
            f64::NAN
        }
    } else if expf == 0 {
        (frac as f64) * f64::powi(2.0, -24)
    } else {
        ((0x400 | frac) as f64) * f64::powi(2.0, expf as i32 - 25)
    };
    if sign {
        -mag
    } else {
        mag
    }
}

fn h_class(raw: u64) -> u32 {
    let sign = raw >> 15 & 1 != 0;
    let expf = (raw >> 10) & 0x1f;
    let frac = raw & 0x3ff;
    if expf == 0x1f && frac != 0 {
        if frac >> 9 != 0 {
            1 << 9
        } else {
            1 << 8
        }
    } else if expf == 0x1f {
        if sign { 1 } else { 1 << 7 }
    } else if expf == 0 && frac == 0 {
        if sign { 1 << 3 } else { 1 << 4 }
    } else if expf == 0 {
        if sign { 1 << 2 } else { 1 << 5 }
    } else if sign {
        1 << 1
    } else {
        1 << 6
    }
}

#[test]
fn h_exhaustive_classify_and_widen() {
    for raw in 0..=0xffffu64 {
        assert_eq!(pure::f16_classify(b16(raw)), h_class(raw), "class {raw:#x}");
        // Widening H->S and H->D exact; sNaN -> canonical + NV.
        let expf = (raw >> 10) & 0x1f;
        let frac = raw & 0x3ff;
        let is_snan = expf == 0x1f && frac != 0 && frac >> 9 == 0;
        let is_nan = expf == 0x1f && frac != 0;
        let (s, fs) = pure::fcvt_s_h(b16(raw));
        let (d, fd) = pure::fcvt_d_h(b16(raw));
        assert_eq!(fs, if is_snan { NV } else { 0 }, "fcvt_s_h flags {raw:#x}");
        assert_eq!(fd, fs, "fcvt_d_h flags {raw:#x}");
        if is_nan {
            assert_eq!(s.to_u64(), 0x7fc0_0000, "fcvt_s_h nan {raw:#x}");
            assert_eq!(d.to_u64(), 0x7ff8_0000_0000_0000, "fcvt_d_h nan {raw:#x}");
        } else {
            assert_eq!(
                f32::from_bits(s.to_u64() as u32) as f64,
                h_to_f64(raw),
                "fcvt_s_h {raw:#x}"
            );
            assert_eq!(f64::from_bits(d.to_u64()), h_to_f64(raw), "fcvt_d_h {raw:#x}");
            // Sign preserved (incl. zero).
            assert_eq!(s.to_u64() >> 31, raw >> 15, "fcvt_s_h sign {raw:#x}");
            assert_eq!(d.to_u64() >> 63, raw >> 15, "fcvt_d_h sign {raw:#x}");
        }
    }
}

#[test]
fn h_binary_ops_vs_exact() {
    // Special subset crossed with every H pattern.
    let specials: [u64; 24] = [
        0x0000, 0x8000, 0x0001, 0x8001, 0x03ff, 0x0400, 0x3c00, 0xbc00, 0x4000, 0x7bff, 0xfbff,
        0x7c00, 0xfc00, 0x7e00, 0xfe00, 0x7d00, 0x7c01, 0x3555, 0xb555, 0x0002, 0x7bfe, 0x3c01,
        0xbc01, 0x6400,
    ];
    for a in 0..=0xffffu64 {
        for &b in &specials {
            let (va, vb) = (h_to_f64(a), h_to_f64(b));
            let a_nan = va.is_nan();
            let b_nan = vb.is_nan();
            let a_snan = (a >> 10) & 0x1f == 0x1f && a & 0x3ff != 0 && a & 0x200 == 0;
            let b_snan = (b >> 10) & 0x1f == 0x1f && b & 0x3ff != 0 && b & 0x200 == 0;
            // sgnj family: pure bit ops.
            assert_eq!(
                pure::f16_sgnj(b16(a), b16(b)).to_u64(),
                (a & 0x7fff) | (b & 0x8000),
                "sgnj {a:#x} {b:#x}"
            );
            assert_eq!(
                pure::f16_sgnjn(b16(a), b16(b)).to_u64(),
                (a & 0x7fff) | (!b & 0x8000),
                "sgnjn {a:#x} {b:#x}"
            );
            assert_eq!(
                pure::f16_sgnjx(b16(a), b16(b)).to_u64(),
                a ^ (b & 0x8000),
                "sgnjx {a:#x} {b:#x}"
            );
            // min/max RISC-V NaN rules.
            for (got, is_min) in [
                (pure::f16_min(b16(a), b16(b)), true),
                (pure::f16_max(b16(a), b16(b)), false),
            ] {
                let (r, f) = got;
                assert_eq!(f, if a_snan || b_snan { NV } else { 0 }, "minmax flags");
                let expect = if a_nan && b_nan {
                    0x7e00
                } else if a_nan {
                    b
                } else if b_nan {
                    a
                } else if va == vb {
                    // -0/+0 ordering; equal values otherwise identical bits.
                    if is_min {
                        a | b // -0 wins for min (sign bit set)
                    } else {
                        a & b // +0 wins for max
                    }
                } else if (va < vb) == is_min {
                    a
                } else {
                    b
                };
                assert_eq!(r.to_u64(), expect, "minmax {a:#x} {b:#x} min={is_min}");
            }
            // compares.
            let (eq, feq) = pure::f16_cmp_eq(b16(a), b16(b));
            assert_eq!(eq, va == vb, "eq {a:#x} {b:#x}");
            assert_eq!(feq, if a_snan || b_snan { NV } else { 0 }, "eq flags");
            let (lt, flt) = pure::f16_cmp_lt(b16(a), b16(b));
            assert_eq!(lt, va < vb, "lt {a:#x} {b:#x}");
            assert_eq!(flt, if a_nan || b_nan { NV } else { 0 }, "lt flags");
            let (le, fle) = pure::f16_cmp_le(b16(a), b16(b));
            assert_eq!(le, va <= vb, "le {a:#x} {b:#x}");
            assert_eq!(fle, flt, "le flags");
        }
    }
}

#[test]
fn directed_foundation_f_d() {
    // FCLASS F/D spot values.
    assert_eq!(pure::f32_classify(b32(0xff80_0000)), 1); // -inf
    assert_eq!(pure::f32_classify(b32(0x7f80_0001)), 1 << 8); // sNaN
    assert_eq!(pure::f32_classify(b32(0x7fc0_0000)), 1 << 9); // qNaN
    assert_eq!(pure::f32_classify(b32(0x8000_0000)), 1 << 3); // -0
    assert_eq!(pure::f64_classify(b64(0x0000_0000_0000_0001)), 1 << 5); // +sub
    assert_eq!(pure::f64_classify(b64(0x3ff0_0000_0000_0000)), 1 << 6); // +normal
    // FMIN/FMAX NaN and zero rules (F).
    let qnan = 0x7fc0_0000u64;
    let snan = 0x7f80_0001u64;
    let one = 0x3f80_0000u64;
    assert_eq!(pure::f32_min(b32(qnan), b32(one)), (b32(one), 0));
    assert_eq!(pure::f32_max(b32(one), b32(snan)), (b32(one), NV));
    assert_eq!(pure::f32_min(b32(qnan), b32(snan)), (b32(qnan), NV));
    assert_eq!(pure::f32_min(b32(0x8000_0000), b32(0)), (b32(0x8000_0000), 0));
    assert_eq!(pure::f32_max(b32(0x8000_0000), b32(0)), (b32(0), 0));
    // FEQ quiet vs FLT signaling.
    assert_eq!(pure::f32_cmp_eq(b32(qnan), b32(one)), (false, 0));
    assert_eq!(pure::f32_cmp_eq(b32(snan), b32(one)), (false, NV));
    assert_eq!(pure::f32_cmp_lt(b32(qnan), b32(one)), (false, NV));
    assert_eq!(pure::f32_cmp_le(b32(0x8000_0000), b32(0)), (true, 0));
    assert_eq!(pure::f32_cmp_lt(b32(0x8000_0000), b32(0)), (false, 0));
    // FSGNJ preserves NaN payload.
    assert_eq!(pure::f32_sgnj(b32(0x7f80_0001), b32(0x8000_0000)).to_u64(), 0xff80_0001);
    assert_eq!(pure::f64_sgnjx(b64(0x3ff0_0000_0000_0000), b64(0x8000_0000_0000_0000)).to_u64(),
               0xbff0_0000_0000_0000);
    // FMV.
    assert_eq!(pure::fmv_x_w(b32(0x8000_0000)), 0xffff_ffff_8000_0000);
    assert_eq!(pure::fmv_x_w(b32(0x3f80_0000)), 0x3f80_0000);
    assert_eq!(pure::fmv_w_x(0xdead_beef_3f80_0000).to_u64(), 0x3f80_0000);
    assert_eq!(pure::fmv_x_d(b64(0x8000_0000_0000_0000)), 0x8000_0000_0000_0000);
    assert_eq!(pure::fmv_d_x(0x3ff0_0000_0000_0000).to_u64(), 0x3ff0_0000_0000_0000);
}

#[test]
fn directed_fcvt() {
    // FP -> int saturation (F -> W/WU/L/LU).
    let qnan = b32(0x7fc0_0000);
    assert_eq!(pure::fcvt_w_s(qnan, RNE), (b32(0x7fff_ffff), NV));
    assert_eq!(pure::fcvt_wu_s(qnan, RNE), (b32(0xffff_ffff), NV));
    assert_eq!(pure::fcvt_l_s(qnan, RNE), (b64(0x7fff_ffff_ffff_ffff), NV));
    assert_eq!(pure::fcvt_lu_s(qnan, RNE), (b64(0xffff_ffff_ffff_ffff), NV));
    // +inf / -inf.
    assert_eq!(pure::fcvt_w_s(b32(0x7f80_0000), RNE), (b32(0x7fff_ffff), NV));
    assert_eq!(pure::fcvt_w_s(b32(0xff80_0000), RNE), (b32(0x8000_0000), NV));
    assert_eq!(pure::fcvt_wu_s(b32(0xff80_0000), RNE), (b32(0), NV));
    // Exactly 2^31: out of W range, exact integer -> NV only.
    assert_eq!(pure::fcvt_w_s(b32(0x4f00_0000), RNE), (b32(0x7fff_ffff), NV));
    // -2^31 exact: in range.
    assert_eq!(pure::fcvt_w_s(b32(0xcf00_0000), RNE), (b32(0x8000_0000), 0));
    // Rounding modes on 1.5 / -1.5 / 2.5.
    let v15 = b32(0x3fc0_0000);
    let vn15 = b32(0xbfc0_0000);
    let v25 = b32(0x4020_0000);
    assert_eq!(pure::fcvt_w_s(v15, RNE), (b32(2), NX));
    assert_eq!(pure::fcvt_w_s(v15, RTZ), (b32(1), NX));
    assert_eq!(pure::fcvt_w_s(v15, RDN), (b32(1), NX));
    assert_eq!(pure::fcvt_w_s(v15, RUP), (b32(2), NX));
    assert_eq!(pure::fcvt_w_s(v15, RMM), (b32(2), NX));
    assert_eq!(pure::fcvt_w_s(vn15, RNE), (b32(0xffff_fffe), NX)); // -2
    assert_eq!(pure::fcvt_w_s(vn15, RDN), (b32(0xffff_fffe), NX));
    assert_eq!(pure::fcvt_w_s(vn15, RUP), (b32(0xffff_ffff), NX)); // -1
    assert_eq!(pure::fcvt_w_s(v25, RNE), (b32(2), NX)); // tie to even
    assert_eq!(pure::fcvt_w_s(v25, RMM), (b32(3), NX));
    // Negative small to unsigned: rounds to 0 (NX) vs -1 (NV+NX).
    let vn04 = b32(0xbecc_cccd); // -0.4
    let vn06 = b32(0xbf19_999a); // -0.6
    assert_eq!(pure::fcvt_wu_s(vn04, RNE), (b32(0), NX));
    assert_eq!(pure::fcvt_wu_s(vn06, RNE), (b32(0), NV | NX));
    assert_eq!(pure::fcvt_wu_s(vn06, RTZ), (b32(0), NX));
    // Subnormal -> int: inexact, rounds to 0 / 1 by mode+sign.
    assert_eq!(pure::fcvt_w_s(b32(0x0000_0001), RUP), (b32(1), NX));
    assert_eq!(pure::fcvt_w_s(b32(0x0000_0001), RNE), (b32(0), NX));
    assert_eq!(pure::fcvt_w_s(b32(0x8000_0001), RDN), (b32(0xffff_ffff), NX));
    // int -> FP rounding.
    assert_eq!(pure::fcvt_s_w(b32(0x0100_0001), RNE), (b32(0x4b80_0000), NX)); // 2^24+1 tie
    assert_eq!(pure::fcvt_s_w(b32(0x0100_0001), RMM), (b32(0x4b80_0001), NX));
    assert_eq!(pure::fcvt_s_w(b32(0xffff_ffff), RNE), (b32(0xbf80_0000), 0)); // -1
    assert_eq!(pure::fcvt_d_l(b64(0x8000_0000_0000_0000), RNE),
               (b64(0xc3e0_0000_0000_0000), 0)); // -2^63 exact
    assert_eq!(pure::fcvt_d_lu(b64(0xffff_ffff_ffff_ffff), RNE),
               (b64(0x43f0_0000_0000_0000), NX)); // 2^64-1 -> 2^64
    assert_eq!(pure::fcvt_s_lu(b64(0xffff_ffff_ffff_ffff), RTZ),
               (b32(0x5f7f_ffff), NX));
    // S<->D.
    assert_eq!(pure::fcvt_d_s(b32(0x7f80_0001)), (b64(0x7ff8_0000_0000_0000), NV)); // sNaN
    assert_eq!(pure::fcvt_d_s(b32(0x7fc0_0001)), (b64(0x7ff8_0000_0000_0000), 0)); // qNaN payload dropped
    assert_eq!(pure::fcvt_d_s(b32(0x0000_0001)), (b64(0x36a0_0000_0000_0000), 0)); // min sub F
    assert_eq!(pure::fcvt_s_d(b64(0x7ff0_0000_0000_0000), RNE), (b32(0x7f80_0000), 0)); // inf
    assert_eq!(pure::fcvt_s_d(b64(0x47ef_ffff_ffff_ffff), RNE), (b32(0x7f80_0000), OF | NX));
    // Same value RTZ: unbounded-exponent rounding lands exactly
    // on F max finite, so NX only, no OF.
    assert_eq!(pure::fcvt_s_d(b64(0x47ef_ffff_ffff_ffff), RTZ), (b32(0x7f7f_ffff), NX));
    // Exactly 2^128 RTZ: overflow to max finite, OF+NX.
    assert_eq!(pure::fcvt_s_d(b64(0x47f0_0000_0000_0000), RTZ), (b32(0x7f7f_ffff), OF | NX));
    // D value = half of min F subnormal: tie to zero, UF+NX.
    assert_eq!(pure::fcvt_s_d(b64(0x3690_0000_0000_0000), RNE), (b32(0), UF | NX));
    assert_eq!(pure::fcvt_s_d(b64(0x3690_0000_0000_0000), RMM), (b32(1), UF | NX));
    // D just below min F normal, rounds up to it: NX only (after-rounding tininess).
    // min normal F = 2^-126; value = 2^-126 - 2^-150 (half ulp below at subnormal quantum 2^-149... )
    // Construct: (2^24-1)*2^-150 = largest subnormal + half ulp -> tie, RNE to min normal (even).
    // value = (2^24 - 1) * 2^-150: tie between largest F
    // subnormal and smallest F normal; RNE picks the normal
    // (even), NX only -- tininess after rounding.
    let v = (896u64 << 52) | ((1u64 << 52) - (1u64 << 28));
    assert_eq!(pure::fcvt_s_d(b64(v), RNE), (b32(0x0080_0000), NX));
    assert_eq!(pure::fcvt_s_d(b64(v), RTZ), (b32(0x007f_ffff), UF | NX));
}

#[test]
fn randomized_fcvt_vs_host() {
    let mut rng = Rng(0x1234_5678_9abc_def1);
    for _ in 0..100_000 {
        let raw32 = rng.next() as u32;
        let x = f32::from_bits(raw32);
        // fcvt_w_s / l_s RNE vs host saturating cast (NaN differs).
        let (r, f) = pure::fcvt_w_s(b32(raw32 as u64), RNE);
        if x.is_nan() {
            assert_eq!((r.to_u64(), f), (0x7fff_ffff, NV));
        } else {
            assert_eq!(r.to_u64() as u32, (x.round_ties_even() as i32) as u32,
                       "fcvt_w_s {raw32:#x}");
            let inexact = x != x.trunc();
            let sat = x.round_ties_even() > i32::MAX as f32 || x.round_ties_even() < i32::MIN as f32;
            assert_eq!(f, (if inexact { NX } else { 0 }) | (if sat { NV } else { 0 }),
                       "fcvt_w_s flags {raw32:#x}");
        }
        // int -> FP.
        let iv = rng.next();
        let (r, f) = pure::fcvt_s_l(b64(iv), RNE);
        assert_eq!(r.to_u64() as u32, ((iv as i64) as f32).to_bits(), "fcvt_s_l {iv:#x}");
        assert_eq!(f, if ((iv as i64) as f32) as i128 == iv as i64 as i128 { 0 } else { NX },
                   "fcvt_s_l flags {iv:#x}");
        let (r, _f) = pure::fcvt_d_lu(b64(iv), RNE);
        assert_eq!(r.to_u64(), (iv as f64).to_bits(), "fcvt_d_lu {iv:#x}");
        // S->D->S round trip exact for non-NaN.
        if !x.is_nan() {
            let (d, fd) = pure::fcvt_d_s(b32(raw32 as u64));
            assert_eq!(fd, 0);
            assert_eq!(f64::from_bits(d.to_u64()), x as f64);
            let (s, fs) = pure::fcvt_s_d(d, RNE);
            assert_eq!((s.to_u64(), fs), (raw32 as u64, 0), "round trip {raw32:#x}");
        }
        // D->S vs host.
        let raw64 = rng.next();
        let y = f64::from_bits(raw64);
        let (r, _f) = pure::fcvt_s_d(b64(raw64), RNE);
        if y.is_nan() {
            assert_eq!(r.to_u64(), 0x7fc0_0000);
        } else {
            assert_eq!(r.to_u64() as u32, (y as f32).to_bits(), "fcvt_s_d {raw64:#x}");
        }
        // D -> L.
        let (r, _f) = pure::fcvt_l_d(b64(raw64), RNE);
        if y.is_nan() {
            assert_eq!(r.to_u64(), 0x7fff_ffff_ffff_ffff);
        } else {
            assert_eq!(r.to_u64(), (y.round_ties_even() as i64) as u64, "fcvt_l_d {raw64:#x}");
        }
    }
}
