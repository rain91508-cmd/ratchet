//! Tests for `ratchet_stdlib::dotprod` (integer dot4/dot2
//! packed family, fused E4M3 -> FP32 dot).
//!
//! Equivalence judges: integer forms vs an independent
//! `i64` golden (single-lane-exhaustive byte pairs per
//! signedness, corner cube, accumulator extremes, wrap and
//! saturate); FP form vs an exact-rational golden — E4M3
//! lanes decoded to scaled integers, products and the FP32
//! accumulator summed exactly, rounded once by a test-side
//! funnel written independently of the implementation —
//! exhaustive single-product over all 256x256 code pairs,
//! exhaustive widening, specials/zero-sign/rounding-mode
//! matrices, randomized vectors, lane-permutation
//! invariance, and the fused-vs-FMA-chain discriminator.

use ratchet::Bits;
use ratchet_stdlib::dotprod::pure;
use ratchet_stdlib::fp_addmul;

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 11
    }
    fn u32(&mut self) -> u32 {
        self.next() as u32
    }
}

// ---------------- integer golden ----------------

fn lane_val(raw: u32, signed: bool) -> i64 {
    if signed && raw & 0x80 != 0 {
        raw as i64 - 256
    } else {
        raw as i64
    }
}
fn lane16_val(raw: u32, signed: bool) -> i64 {
    if signed && raw & 0x8000 != 0 {
        raw as i64 - 65536
    } else {
        raw as i64
    }
}

fn golden_dot4(a: u32, b: u32, acc: i32, sa: bool, sb: bool, sat: bool) -> i32 {
    let mut sum = 0i64;
    for i in 0..4 {
        sum += lane_val((a >> (8 * i)) & 0xff, sa) * lane_val((b >> (8 * i)) & 0xff, sb);
    }
    finish(acc, sum, sat)
}
fn golden_dot2(a: u32, b: u32, acc: i32, sa: bool, sb: bool, sat: bool) -> i32 {
    let sum = lane16_val(a & 0xffff, sa) * lane16_val(b & 0xffff, sb)
        + lane16_val(a >> 16, sa) * lane16_val(b >> 16, sb);
    finish(acc, sum, sat)
}
fn finish(acc: i32, sum: i64, sat: bool) -> i32 {
    if sat {
        (acc as i64 + sum).clamp(i32::MIN as i64, i32::MAX as i64) as i32
    } else {
        acc.wrapping_add(sum as i32)
    }
}

const SIGNS: [(bool, bool); 4] = [(true, true), (false, false), (true, false), (false, true)];

#[test]
fn dot4_single_lane_exhaustive() {
    // Every byte pair, every signedness, lane 0 active;
    // ss additionally exhaustive at every lane position
    // (lane-order check). Accumulator nonzero so the wrap
    // add is exercised.
    for (sa, sb) in SIGNS {
        for x in 0..256u32 {
            for y in 0..256u32 {
                let got = pure::dot4_8(
                    Bits::<32>::from_u64(x as u64),
                    Bits::<32>::from_u64(y as u64),
                    12345,
                    sa,
                    sb,
                    false,
                );
                assert_eq!(
                    got,
                    golden_dot4(x, y, 12345, sa, sb, false),
                    "sa={sa} sb={sb} x={x} y={y}"
                );
            }
        }
    }
    for lane in 0..4u32 {
        for x in 0..256u32 {
            for y in 0..256u32 {
                let (a, b) = (x << (8 * lane), y << (8 * lane));
                let got = pure::dot4_ss(
                    Bits::<32>::from_u64(a as u64),
                    Bits::<32>::from_u64(b as u64),
                    -7,
                );
                assert_eq!(
                    got,
                    golden_dot4(a, b, -7, true, true, false),
                    "lane={lane} x={x} y={y}"
                );
            }
        }
    }
}

#[test]
fn dot4_corner_cube_and_acc_extremes() {
    let vals = [0u32, 1, 2, 63, 64, 127, 128, 129, 192, 254, 255];
    let accs = [
        0,
        1,
        -1,
        i32::MAX,
        i32::MIN,
        i32::MAX - 1000,
        i32::MIN + 1000,
    ];
    let mut rng = Lcg(0xD07);
    for (sa, sb) in SIGNS {
        for sat in [false, true] {
            // All lanes equal corner values (max-magnitude sums).
            for &x in &vals {
                for &y in &vals {
                    let a = x | x << 8 | x << 16 | x << 24;
                    let b = y | y << 8 | y << 16 | y << 24;
                    for &acc in &accs {
                        let got = pure::dot4_8(
                            Bits::<32>::from_u64(a as u64),
                            Bits::<32>::from_u64(b as u64),
                            acc,
                            sa,
                            sb,
                            sat,
                        );
                        assert_eq!(
                            got,
                            golden_dot4(a, b, acc, sa, sb, sat),
                            "x={x} y={y} acc={acc} sat={sat}"
                        );
                    }
                }
            }
            // Random full-width, random accumulator.
            for _ in 0..20000 {
                let (a, b, acc) = (rng.u32(), rng.u32(), rng.u32() as i32);
                let got = pure::dot4_8(
                    Bits::<32>::from_u64(a as u64),
                    Bits::<32>::from_u64(b as u64),
                    acc,
                    sa,
                    sb,
                    sat,
                );
                assert_eq!(got, golden_dot4(a, b, acc, sa, sb, sat));
            }
        }
    }
    // Directed wrap vs saturate at the boundary.
    let neg1 = 0xffffffffu32; // four -1 lanes (ss) / 255 (uu)
    assert_eq!(
        pure::dot4_ss(
            Bits::<32>::from_u64(neg1 as u64),
            Bits::<32>::from_u64(neg1 as u64),
            i32::MAX
        ),
        i32::MAX.wrapping_add(4)
    );
    assert_eq!(
        pure::dot4_ss_sat(
            Bits::<32>::from_u64(neg1 as u64),
            Bits::<32>::from_u64(neg1 as u64),
            i32::MAX
        ),
        i32::MAX
    );
    assert_eq!(
        pure::dot4_uu_sat(
            Bits::<32>::from_u64(neg1 as u64),
            Bits::<32>::from_u64(neg1 as u64),
            i32::MIN
        ),
        i32::MIN + 4 * 255 * 255
    );
    // Asymmetric lane-order KAT: lanes (1,2,3,4).(10,20,30,40).
    let a = 1 | 2 << 8 | 3 << 16 | 4 << 24;
    let b = 10 | 20 << 8 | 30 << 16 | 40 << 24;
    assert_eq!(
        pure::dot4_ss(Bits::<32>::from_u64(a), Bits::<32>::from_u64(b), 100),
        100 + 10 + 40 + 90 + 160
    );
    // Exact-sum ranges stated in the module docs.
    assert_eq!(
        pure::dot4_8_exact(
            Bits::<32>::from_u64(0x80808080),
            Bits::<32>::from_u64(0x80808080),
            true,
            true
        ),
        65536
    );
    assert_eq!(
        pure::dot4_8_exact(
            Bits::<32>::from_u64(0xffffffff),
            Bits::<32>::from_u64(0xffffffff),
            false,
            false
        ),
        260100
    );
    assert_eq!(
        pure::dot4_8_exact(
            Bits::<32>::from_u64(0x80808080),
            Bits::<32>::from_u64(0xffffffff),
            true,
            false
        ),
        -130560
    );
}

#[test]
fn dot4_bcast_matches_packed() {
    let mut rng = Lcg(0xBCA57);
    for (sa, sb) in SIGNS {
        for sat in [false, true] {
            for _ in 0..5000 {
                let (a, s, acc) = (rng.u32(), (rng.u32() & 0xff) as u64, rng.u32() as i32);
                let packed = (s | s << 8 | s << 16 | s << 24) as u32;
                assert_eq!(
                    pure::dot4_8_bcast(
                        Bits::<32>::from_u64(a as u64),
                        Bits::<8>::from_u64(s),
                        acc,
                        sa,
                        sb,
                        sat
                    ),
                    golden_dot4(a, packed, acc, sa, sb, sat)
                );
            }
        }
    }
}

#[test]
fn dot2_corners_random_and_truncation_case() {
    // Representative halfwords: sign-extended bytes + extremes.
    let mut reps: Vec<u32> = (0..256u32)
        .map(|x| if x & 0x80 != 0 { x | 0xff00 } else { x })
        .collect();
    reps.extend([
        0x7fff, 0x8000, 0x8001, 0xffff, 0x4000, 0xc000, 0x1234, 0x8765,
    ]);
    let accs = [0, i32::MAX, i32::MIN, -123456];
    for (sa, sb) in SIGNS {
        for &x in &reps {
            for &y in &reps {
                // Lane 0 active; lane 1 spot-checked via random.
                let got = pure::dot2_16(
                    Bits::<32>::from_u64(x as u64),
                    Bits::<32>::from_u64(y as u64),
                    999,
                    sa,
                    sb,
                    false,
                );
                assert_eq!(
                    got,
                    golden_dot2(x, y, 999, sa, sb, false),
                    "x={x:#x} y={y:#x}"
                );
            }
        }
        let mut rng = Lcg(0xD02);
        for sat in [false, true] {
            for _ in 0..20000 {
                let (a, b) = (rng.u32(), rng.u32());
                let acc = accs[(rng.next() % 4) as usize];
                let got = pure::dot2_16(
                    Bits::<32>::from_u64(a as u64),
                    Bits::<32>::from_u64(b as u64),
                    acc,
                    sa,
                    sb,
                    sat,
                );
                assert_eq!(got, golden_dot2(a, b, acc, sa, sb, sat));
            }
        }
    }
    // The PULP truncation case: 2 * (-32768)^2 = 2^31 exact.
    // Wrap: -2^31 (same as truncated upstream). Saturate:
    // exact sum clamps to i32::MAX (upstream truncation
    // would give -2^31) — the stated deviation.
    let m = 0x80008000u64;
    assert_eq!(
        pure::dot2_16_exact(Bits::<32>::from_u64(m), Bits::<32>::from_u64(m), true, true),
        1i64 << 31
    );
    assert_eq!(
        pure::dot2_ss(Bits::<32>::from_u64(m), Bits::<32>::from_u64(m), 0),
        i32::MIN
    );
    assert_eq!(
        pure::dot2_ss_sat(Bits::<32>::from_u64(m), Bits::<32>::from_u64(m), 0),
        i32::MAX
    );
    // Named forms agree with generic.
    let (a, b) = (0x12345678u64, 0x9abcdef0u64);
    assert_eq!(
        pure::dot2_su(Bits::<32>::from_u64(a), Bits::<32>::from_u64(b), 5),
        pure::dot2_16(
            Bits::<32>::from_u64(a),
            Bits::<32>::from_u64(b),
            5,
            true,
            false,
            false
        )
    );
    assert_eq!(
        pure::dot4_us_sat(Bits::<32>::from_u64(a), Bits::<32>::from_u64(b), 5),
        pure::dot4_8(
            Bits::<32>::from_u64(a),
            Bits::<32>::from_u64(b),
            5,
            false,
            true,
            true
        )
    );
}

// ---------------- FP exact-rational golden ----------------

/// E4M3 decode: None for NaN, else (sign, scaled) with
/// value = scaled * 2^-9.
fn e4m3_decode(x: u32) -> Option<(bool, i128)> {
    if x & 0x7f == 0x7f {
        return None;
    }
    let sign = x & 0x80 != 0;
    let expf = (x >> 3) & 0xf;
    let mant = (x & 7) as i128;
    let scaled = if expf == 0 {
        mant
    } else {
        (8 + mant) << (expf - 1)
    };
    Some((sign, scaled))
}

/// Round exact value `sign * mant * 2^(exp-127)` plus a
/// sticky fraction in [0, 2^(exp-127)) to FP32. Independent
/// test-side funnel (guard/rest formulation).
fn golden_round_f32(sign: bool, exp: i32, mant: u128, sticky: bool, rm: u32) -> (u32, u32) {
    let sign_bit = if sign { 0x8000_0000 } else { 0 };
    if mant == 0 && !sticky {
        return (sign_bit, 0);
    }
    // Quantum exponent: ulp = 2^q.
    let rexp = exp.max(-126);
    let q = rexp - 23;
    // Kept = floor(magnitude / 2^q); magnitude scale 2^(exp-127).
    let shift = 127 - (exp - q);
    let (kept, guard, rest) = if shift <= 0 {
        (mant << (-shift) as u32, false, sticky)
    } else if shift >= 129 {
        (0, false, true)
    } else if shift == 128 {
        (
            0,
            mant >> 127 != 0,
            mant & ((1u128 << 127) - 1) != 0 || sticky,
        )
    } else {
        let kept = mant >> shift as u32;
        let guard = (mant >> (shift - 1) as u32) & 1 != 0;
        let rest = (shift >= 2 && mant & ((1u128 << (shift - 1)) - 1) != 0) || sticky;
        (kept, guard, rest)
    };
    let inexact = guard || rest;
    let inc = inexact
        && match rm {
            1 => false,
            2 => sign,
            3 => !sign,
            4 => guard,
            _ => guard && (rest || kept & 1 != 0),
        };
    let mut k = kept + inc as u128;
    let mut e = rexp;
    if k == 1 << 24 {
        k >>= 1;
        e += 1;
    }
    let mut flags = if inexact { 1 } else { 0 };
    if e > 127 {
        flags |= 4 | 1;
        let to_inf = matches!(rm, 0 | 4) || rm > 4 || (rm == 2 && sign) || (rm == 3 && !sign);
        return (
            sign_bit | if to_inf { 0x7f80_0000 } else { 0x7f7f_ffff },
            flags,
        );
    }
    if k >= 1 << 23 {
        (
            sign_bit | ((e + 127) as u32) << 23 | (k as u32 - (1 << 23)),
            flags,
        )
    } else {
        if inexact {
            flags |= 2;
        }
        (sign_bit | k as u32, flags)
    }
}

/// Exact-rational fused-dot golden: sum products and the
/// accumulator as exact scaled integers in a normalized
/// 128-bit window with sticky, round once.
fn golden_e4m3_dot(a: &[u32], b: &[u32], acc: u32, rm: u32) -> (u32, u32) {
    let mut p: i128 = 0; // value = p * 2^-18
    let mut any_nan = false;
    let mut terms: Vec<(bool, bool)> = Vec::new(); // (is_zero, sign)
    for i in 0..a.len() {
        match (e4m3_decode(a[i]), e4m3_decode(b[i])) {
            (Some((sa, va)), Some((sb, vb))) => {
                let prod = va * vb;
                terms.push((prod == 0, sa ^ sb));
                if sa ^ sb {
                    p -= prod;
                } else {
                    p += prod;
                }
            }
            _ => any_nan = true,
        }
    }
    let acc_sign = acc >> 31 != 0;
    let acc_expf = (acc >> 23) & 0xff;
    let acc_frac = acc & 0x7f_ffff;
    if acc_expf == 0xff && acc_frac != 0 {
        let snan = acc_frac & 0x40_0000 == 0;
        return (0x7fc0_0000, if snan { 16 } else { 0 });
    }
    if any_nan {
        return (0x7fc0_0000, 0);
    }
    if acc_expf == 0xff {
        return (acc, 0);
    }
    let (acc_sig, acc_t) = if acc_expf == 0 {
        (acc_frac as i128, -149)
    } else {
        ((acc_frac | 0x80_0000) as i128, acc_expf as i32 - 127 - 23)
    };
    terms.push((acc_sig == 0, acc_sign));
    // Exact total in a common window: align both terms to
    // scale 2^e with e chosen so both fit i128 with sticky.
    // Term magnitudes: |p| < 2^49 (K<=4096), acc_sig < 2^24.
    // Represent each as (sign, exp, mant128 normalized).
    fn norm(sign: bool, mag: u128, scale: i32) -> (bool, i32, u128) {
        if mag == 0 {
            return (sign, 0, 0);
        }
        let bl = 128 - mag.leading_zeros() as i32;
        (sign, scale + bl - 1, mag << (128 - bl) as u32)
    }
    let (ps, pe, pm) = norm(p < 0, p.unsigned_abs(), -18);
    let (as_, ae, am) = norm(acc_sign, acc_sig as u128, acc_t);
    // Add normalized magnitudes with sticky alignment.
    let (sign, exp, mant, sticky) = if pm == 0 && am == 0 {
        let all_neg_zero = terms.iter().all(|&(z, s)| z && s);
        let all_pos_zero = terms.iter().all(|&(z, s)| z && !s);
        let zs = all_neg_zero || (rm == 2 && !all_pos_zero);
        (zs, 0, 0, false)
    } else if pm == 0 {
        (as_, ae, am, false)
    } else if am == 0 {
        (ps, pe, pm, false)
    } else if ps == as_ {
        let (e, big, small, d) = if pe >= ae {
            (pe, pm, am, pe - ae)
        } else {
            (ae, am, pm, ae - pe)
        };
        let (al, st) = align128(small, d);
        let sum = big.wrapping_add(al);
        if sum < big {
            (ps, e + 1, (1u128 << 127) | sum >> 1, st || sum & 1 != 0)
        } else {
            (ps, e, sum, st)
        }
    } else {
        let a_big = pe > ae || (pe == ae && pm >= am);
        let (s, e, big, small, d) = if a_big {
            (ps, pe, pm, am, pe - ae)
        } else {
            (as_, ae, am, pm, ae - pe)
        };
        let (al, st) = align128(small, d);
        if big == al && !st {
            (rm == 2, 0, 0, false) // exact cancellation
        } else {
            let mut diff = big - al - st as u128;
            let mut e2 = e;
            while diff >> 127 == 0 {
                diff <<= 1;
                e2 -= 1;
            }
            (s, e2, diff, st)
        }
    };
    golden_round_f32(sign, exp, mant, sticky, rm)
}

fn align128(mant: u128, d: i32) -> (u128, bool) {
    if d <= 0 {
        (mant, false)
    } else if d >= 128 {
        (0, mant != 0)
    } else {
        (mant >> d as u32, mant & ((1u128 << d as u32) - 1) != 0)
    }
}

fn pack4(lanes: [u32; 4]) -> Bits<32> {
    Bits::<32>::from_u64((lanes[0] | lanes[1] << 8 | lanes[2] << 16 | lanes[3] << 24) as u64)
}

#[test]
fn e4m3_widen_exhaustive() {
    for x in 0..256u32 {
        let got = pure::e4m3_to_f32(Bits::<8>::from_u64(x as u64)).to_u64() as u32;
        let want = match e4m3_decode(x) {
            None => 0x7fc0_0000,
            Some((sign, scaled)) => {
                if scaled == 0 {
                    if sign {
                        0x8000_0000
                    } else {
                        0
                    }
                } else {
                    let bl = 128 - (scaled as u128).leading_zeros() as i32;
                    golden_round_f32(
                        sign,
                        bl - 1 - 9,
                        (scaled as u128) << (128 - bl) as u32,
                        false,
                        0,
                    )
                    .0
                }
            }
        };
        assert_eq!(got, want, "x={x:#04x}");
        assert_eq!(
            pure::e4m3_is_nan(Bits::<8>::from_u64(x as u64)),
            x & 0x7f == 0x7f
        );
    }
    // Policy landmarks: max finite 448, top binade finite,
    // min subnormal 2^-9, no infinity encoding.
    assert_eq!(
        pure::e4m3_to_f32(Bits::<8>::from_u64(0x7e)).to_u64(),
        0x43e0_0000
    ); // 448
    assert_eq!(
        pure::e4m3_to_f32(Bits::<8>::from_u64(0x78)).to_u64(),
        0x4380_0000
    ); // 256
    assert_eq!(
        pure::e4m3_to_f32(Bits::<8>::from_u64(0x01)).to_u64(),
        0x3b00_0000
    ); // 2^-9
    assert_eq!(
        pure::e4m3_to_f32(Bits::<8>::from_u64(0x38)).to_u64(),
        0x3f80_0000
    ); // 1.0
}

#[test]
fn e4m3_single_product_exhaustive() {
    // All 256x256 lane pairs, other lanes zero, acc +0:
    // decode + exact product + widening, incl. NaN policy.
    for x in 0..256u32 {
        for y in 0..256u32 {
            let (got, flags) = pure::e4m3_dot4(
                pack4([x, 0, 0, 0]),
                pack4([y, 0, 0, 0]),
                Bits::<32>::from_u64(0),
                0,
            );
            let (want, wflags) = golden_e4m3_dot(&[x, 0, 0, 0], &[y, 0, 0, 0], 0, 0);
            assert_eq!(
                (got.to_u64() as u32, flags),
                (want, wflags),
                "x={x:#04x} y={y:#04x}"
            );
        }
    }
}

#[test]
fn e4m3_specials_and_zero_signs() {
    let z = Bits::<32>::from_u64(0);
    let nz = Bits::<32>::from_u64(0x8000_0000);
    let one = pack4([0x38, 0, 0, 0]); // 1.0 in lane 0
                                      // NaN lane (quiet: canonical, no NV), even times zero.
    for nan in [0x7f, 0xff] {
        let (r, f) = pure::e4m3_dot4(pack4([nan, 0, 0, 0]), pack4([0, 0, 0, 0]), z, 0);
        assert_eq!((r.to_u64(), f), (0x7fc0_0000, 0));
    }
    // Accumulator NaNs: qNaN no NV, sNaN NV.
    let (r, f) = pure::e4m3_dot4(one, one, Bits::<32>::from_u64(0x7fc0_0001), 0);
    assert_eq!((r.to_u64(), f), (0x7fc0_0000, 0));
    let (r, f) = pure::e4m3_dot4(one, one, Bits::<32>::from_u64(0x7f80_0001), 0);
    assert_eq!((r.to_u64(), f), (0x7fc0_0000, 16));
    // Infinite accumulator wins over finite products.
    let (r, f) = pure::e4m3_dot4(one, one, Bits::<32>::from_u64(0xff80_0000), 0);
    assert_eq!((r.to_u64(), f), (0xff80_0000, 0));
    // Zero signs: all -0 terms -> -0 (every mode); mixed
    // zeros -> +0 except RDN -> -0; all +0 -> +0 even RDN.
    let neg_zero_lane = pack4([0x80, 0x80, 0x80, 0x80]);
    let pos_lane = pack4([0x38, 0x38, 0x38, 0x38]);
    for rm in 0..5u32 {
        let (r, _) = pure::e4m3_dot4(neg_zero_lane, pos_lane, nz, rm);
        assert_eq!(r.to_u64(), 0x8000_0000, "all -0 rm={rm}");
        let (r, _) = pure::e4m3_dot4(neg_zero_lane, pos_lane, z, rm);
        assert_eq!(
            r.to_u64(),
            if rm == 2 { 0x8000_0000 } else { 0 },
            "mixed rm={rm}"
        );
        let (r, _) = pure::e4m3_dot4(pack4([0, 0, 0, 0]), pos_lane, z, rm);
        assert_eq!(r.to_u64(), 0, "all +0 rm={rm}");
    }
    // Exact cancellation: 1*1 + (-1) acc -> +0, RDN -> -0.
    let neg_one_acc = Bits::<32>::from_u64(0xbf80_0000);
    assert_eq!(pure::e4m3_dot4(one, one, neg_one_acc, 0).0.to_u64(), 0);
    assert_eq!(
        pure::e4m3_dot4(one, one, neg_one_acc, 2).0.to_u64(),
        0x8000_0000
    );
    // Overflow is unreachable: |product sum| <= 4*448^2
    // < 2^20, far below half an ulp (2^103) at the top of
    // the FP32 range. Max-finite acc + product rounds back
    // to max-finite with NX only (RUP: next value up is
    // inf, with OF+NX per the funnel).
    let maxf = Bits::<32>::from_u64(0x7f7f_ffff);
    let (r, f) = pure::e4m3_dot4(one, one, maxf, 0);
    assert_eq!((r.to_u64(), f), (0x7f7f_ffff, 1));
    let (r, f) = pure::e4m3_dot4(one, one, maxf, 3); // RUP
    assert_eq!((r.to_u64(), f), (0x7f80_0000, 4 | 1));
}

#[test]
fn e4m3_fused_vs_fma_chain_discriminator() {
    // acc = 2^20 (ulp 2^-3); four products of 2^-4 each
    // (a = b = 2^-2 = 0x28). Fused: 2^20 + 1/4 exact.
    // Chain: each FMA is a half-ulp tie, RNE rounds back.
    let a = pack4([0x28, 0x28, 0x28, 0x28]);
    let acc = Bits::<32>::from_u64(0x4980_0000);
    let (fused, flags) = pure::e4m3_dot4(a, a, acc, 0);
    assert_eq!((fused.to_u64(), flags), (0x4980_0002, 0));
    let mut chain = acc;
    for _ in 0..4 {
        let lane = pure::e4m3_to_f32(Bits::<8>::from_u64(0x28));
        let (r, _) = fp_addmul::f32_fmadd(lane, lane, chain, 0);
        chain = r;
    }
    assert_eq!(chain.to_u64(), 0x4980_0000);
    assert_ne!(fused.to_u64(), chain.to_u64());
}

#[test]
fn e4m3_random_vs_rational_golden() {
    let mut rng = Lcg(0xE4_43);
    for iter in 0..60000 {
        let a: [u32; 4] = [
            rng.u32() & 0xff,
            rng.u32() & 0xff,
            rng.u32() & 0xff,
            rng.u32() & 0xff,
        ];
        let b: [u32; 4] = [
            rng.u32() & 0xff,
            rng.u32() & 0xff,
            rng.u32() & 0xff,
            rng.u32() & 0xff,
        ];
        // Accumulator: cycle through exponent regimes —
        // moderate, huge (sticky dominance), tiny/subnormal,
        // near product magnitude (cancellation), raw random.
        let acc = match iter % 5 {
            0 => (rng.u32() & 0x807f_ffff) | ((100 + rng.u32() % 60) << 23),
            1 => (rng.u32() & 0x807f_ffff) | ((200 + rng.u32() % 54) << 23),
            2 => (rng.u32() & 0x807f_ffff) | ((rng.u32() % 20) << 23),
            3 => (rng.u32() & 0x807f_ffff) | ((110 + rng.u32() % 30) << 23),
            _ => rng.u32(),
        };
        let rm = (rng.u32() % 5) as u32;
        let (got, flags) =
            pure::e4m3_dot4(pack4(a), pack4(b), Bits::<32>::from_u64(acc as u64), rm);
        let (want, wflags) = golden_e4m3_dot(&a, &b, acc, rm);
        assert_eq!(
            (got.to_u64() as u32, flags),
            (want, wflags),
            "a={a:02x?} b={b:02x?} acc={acc:#010x} rm={rm}"
        );
        // Lane permutation invariance (fused contract).
        if iter % 7 == 0 {
            let pa = [a[3], a[1], a[2], a[0]];
            let pb = [b[3], b[1], b[2], b[0]];
            let (r2, f2) =
                pure::e4m3_dot4(pack4(pa), pack4(pb), Bits::<32>::from_u64(acc as u64), rm);
            assert_eq!(
                (r2.to_u64(), f2),
                (got.to_u64(), flags),
                "permutation iter={iter}"
            );
        }
    }
    // dot2 and generic-K forms vs golden.
    for _ in 0..20000 {
        let a2 = [rng.u32() & 0xff, rng.u32() & 0xff];
        let b2 = [rng.u32() & 0xff, rng.u32() & 0xff];
        let acc = (rng.u32() & 0x807f_ffff) | ((90 + rng.u32() % 80) << 23);
        let rm = (rng.u32() % 5) as u32;
        let pa = Bits::<16>::from_u64((a2[0] | a2[1] << 8) as u64);
        let pb = Bits::<16>::from_u64((b2[0] | b2[1] << 8) as u64);
        let (got, flags) = pure::e4m3_dot2(pa, pb, Bits::<32>::from_u64(acc as u64), rm);
        let (want, wflags) = golden_e4m3_dot(&a2, &b2, acc, rm);
        assert_eq!((got.to_u64() as u32, flags), (want, wflags));
    }
    for _ in 0..5000 {
        let a: [u32; 8] = core::array::from_fn(|_| rng.u32() & 0xff);
        let b: [u32; 8] = core::array::from_fn(|_| rng.u32() & 0xff);
        let acc = (rng.u32() & 0x807f_ffff) | ((100 + rng.u32() % 60) << 23);
        let rm = (rng.u32() % 5) as u32;
        let ab: [Bits<8>; 8] = core::array::from_fn(|i| Bits::<8>::from_u64(a[i] as u64));
        let bb: [Bits<8>; 8] = core::array::from_fn(|i| Bits::<8>::from_u64(b[i] as u64));
        let (got, flags) = pure::e4m3_dot::<8>(ab, bb, Bits::<32>::from_u64(acc as u64), rm);
        let (want, wflags) = golden_e4m3_dot(&a, &b, acc, rm);
        assert_eq!((got.to_u64() as u32, flags), (want, wflags));
    }
}
