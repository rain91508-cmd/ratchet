//! Tests for `ratchet_stdlib::lowprec_fp`.
//!
//! Judge: authored exact-rational oracle (no TestFloat format
//! exists for the 8-bit encodings; no TestFloat binary is built
//! in the census tree). The oracle decodes every format to an
//! exact `(sign, sig, t)` value (`sig * 2^t`) and, for 8-bit
//! destinations, selects the result by enumerating the
//! destination grid (finite codes plus the virtual grid point
//! above max-finite) and applying the rounding-mode / overflow
//! policy to exact comparisons -- a different construction from
//! the implementation's shift-and-round funnel. Exhaustive
//! where width allows: all 256 codes, all 65,536 8-bit operand
//! pairs, all 65,536 BF16/FP16 sources into every narrower
//! target under every rounding mode and overflow policy.
//! Widening FMA is judged against host `f32::mul_add` on
//! widened operands (exact by the product-width argument) plus
//! directed specials/flags. Stochastic rounding is judged
//! against the exact discarded-fraction rule, exhaustively over
//! BF16 sources at boundary `rbits`, with exact threshold and
//! probability-count checks.

use ratchet::Bits;
use ratchet_stdlib::lowprec_fp::pure::*;

const NV: u32 = 16;
const OF: u32 = 4;
const UF: u32 = 2;
const NX: u32 = 1;
const RMS: [u32; 5] = [0, 1, 2, 3, 4]; // RNE RTZ RDN RUP RMM

fn b8(v: u64) -> Bits<8> {
    Bits::<8>::from_u64(v)
}
fn b16(v: u64) -> Bits<16> {
    Bits::<16>::from_u64(v)
}
fn b32(v: u64) -> Bits<32> {
    Bits::<32>::from_u64(v)
}
fn b64(v: u64) -> Bits<64> {
    Bits::<64>::from_u64(v)
}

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

// ---------------- exact oracle ----------------

// kind: 0 IEEE (sNaN-signaling), 1 E5M2-OCP, 2 E4M3-OCP, 3 FNUZ
#[derive(Clone, Copy, PartialEq, Debug)]
struct Fmt {
    e: u32,
    m: u32,
    bias: i32,
    kind: u32,
}
const F16: Fmt = Fmt {
    e: 5,
    m: 10,
    bias: 15,
    kind: 0,
};
const BF16: Fmt = Fmt {
    e: 8,
    m: 7,
    bias: 127,
    kind: 0,
};
const F32F: Fmt = Fmt {
    e: 8,
    m: 23,
    bias: 127,
    kind: 0,
};
const F64F: Fmt = Fmt {
    e: 11,
    m: 52,
    bias: 1023,
    kind: 0,
};
const E5M2: Fmt = Fmt {
    e: 5,
    m: 2,
    bias: 15,
    kind: 1,
};
const E4M3: Fmt = Fmt {
    e: 4,
    m: 3,
    bias: 7,
    kind: 2,
};
const E4M3F: Fmt = Fmt {
    e: 4,
    m: 3,
    bias: 8,
    kind: 3,
};
const E5M2F: Fmt = Fmt {
    e: 5,
    m: 2,
    bias: 16,
    kind: 3,
};

#[derive(Clone, Copy, PartialEq, Debug)]
enum Val {
    Nan { snan: bool },
    Inf { sign: bool },
    Fin { sign: bool, sig: u128, t: i32 }, // sig=0 => zero
}

fn decode(fmt: Fmt, raw: u64) -> Val {
    let sign = raw >> (fmt.e + fmt.m) & 1 != 0;
    let expf = raw >> fmt.m & ((1u64 << fmt.e) - 1);
    let frac = raw & ((1u64 << fmt.m) - 1);
    let exp_max = (1u64 << fmt.e) - 1;
    let frac_max = (1u64 << fmt.m) - 1;
    let p = fmt.m as i32 + 1;
    let fin = |expf: u64, frac: u64| -> Val {
        if expf == 0 && frac == 0 {
            Val::Fin { sign, sig: 0, t: 0 }
        } else if expf == 0 {
            Val::Fin {
                sign,
                sig: frac as u128,
                t: (1 - fmt.bias) - (p - 1),
            }
        } else {
            Val::Fin {
                sign,
                sig: (1u128 << fmt.m) | frac as u128,
                t: expf as i32 - fmt.bias - (p - 1),
            }
        }
    };
    match fmt.kind {
        3 => {
            // FNUZ
            if sign && expf == 0 && frac == 0 {
                Val::Nan { snan: false }
            } else {
                fin(expf, frac)
            }
        }
        2 => {
            if expf == exp_max && frac == frac_max {
                Val::Nan { snan: false }
            } else {
                fin(expf, frac)
            }
        }
        1 => {
            if expf == exp_max {
                if frac == 0 {
                    Val::Inf { sign }
                } else {
                    Val::Nan { snan: false }
                }
            } else {
                fin(expf, frac)
            }
        }
        _ => {
            if expf == exp_max {
                if frac == 0 {
                    Val::Inf { sign }
                } else {
                    Val::Nan {
                        snan: frac >> (fmt.m - 1) == 0,
                    }
                }
            } else {
                fin(expf, frac)
            }
        }
    }
}

fn canonical_nan(fmt: Fmt) -> u64 {
    match fmt.kind {
        3 => 1u64 << (fmt.e + fmt.m),
        1 | 2 => (1u64 << (fmt.e + fmt.m)) - 1,
        _ => (((1u64 << fmt.e) - 1) << fmt.m) | (1u64 << (fmt.m - 1)),
    }
}

fn max_finite_code(fmt: Fmt) -> u64 {
    let exp_max = (1u64 << fmt.e) - 1;
    let frac_max = (1u64 << fmt.m) - 1;
    match fmt.kind {
        2 => (exp_max << fmt.m) | (frac_max - 1),
        3 => (exp_max << fmt.m) | frac_max,
        _ => ((exp_max - 1) << fmt.m) | frac_max,
    }
}

fn bitlen(v: u128) -> i32 {
    128 - v.leading_zeros() as i32
}

/// Compare magnitudes sig1*2^t1 vs sig2*2^t2.
fn cmp_mag(s1: u128, t1: i32, s2: u128, t2: i32) -> core::cmp::Ordering {
    if s1 == 0 || s2 == 0 {
        return s1.cmp(&s2);
    }
    let e1 = bitlen(s1) + t1;
    let e2 = bitlen(s2) + t2;
    if e1 != e2 {
        return e1.cmp(&e2);
    }
    // Same binade: align (shift bounded by width difference).
    let d = t1 - t2;
    if d >= 0 {
        (s1 << d).cmp(&s2)
    } else {
        s1.cmp(&(s2 << (-d)))
    }
}

fn val_mag(v: Val) -> (u128, i32) {
    match v {
        Val::Fin { sig, t, .. } => (sig, t),
        _ => (0, 0),
    }
}

/// Grid of finite magnitude codes for an 8-bit dest, ascending,
/// plus the virtual grid point above max-finite (code = None).
struct Grid {
    pts: Vec<(Option<u64>, u128, i32)>, // (code, sig, t)
    min_normal: (u128, i32),
}

fn grid8(fmt: Fmt) -> Grid {
    let mut pts = Vec::new();
    for code in 0..=0x7fu64 {
        if let Val::Fin { sig, t, .. } = decode(fmt, code) {
            pts.push((Some(code), sig, t));
        }
    }
    // Virtual point: max-finite + top-binade ulp.
    let (msig, mt) = val_mag(decode(fmt, max_finite_code(fmt)));
    pts.push((None, msig + 1, mt));
    let min_normal = val_mag(decode(fmt, 1u64 << fmt.m));
    Grid { pts, min_normal }
}

/// Oracle convert to an 8-bit policy format by grid enumeration.
/// `ovf_sat`: SAT overflow policy; else OVF (IEEE rule for
/// E5M2-OCP, NaN for E4M3-OCP; FNUZ always saturates).
fn oracle_to8(grid: &Grid, fmt: Fmt, v: Val, rm: u32, ovf_sat: bool) -> (u64, u32) {
    match v {
        Val::Nan { snan } => return (canonical_nan(fmt), if snan { NV } else { 0 }),
        Val::Inf { sign } => {
            if fmt.kind == 1 && !ovf_sat {
                return (((sign as u64) << 7) | 0x7c, 0);
            }
            if fmt.kind == 2 && !ovf_sat {
                return (canonical_nan(fmt), OF | NX);
            }
            return (((sign as u64) << 7) | max_finite_code(fmt), OF | NX);
        }
        Val::Fin { sign, sig, t } => {
            if sig == 0 {
                let sb = if fmt.kind == 3 { 0 } else { (sign as u64) << 7 };
                return (sb, 0);
            }
            // floor = last grid point <= |x|, ceil = first >= |x|
            let mut floor_i = 0usize;
            for (i, &(_, s, tt)) in grid.pts.iter().enumerate() {
                if cmp_mag(s, tt, sig, t) != core::cmp::Ordering::Greater {
                    floor_i = i;
                } else {
                    break;
                }
            }
            let ceil_i = if cmp_mag(grid.pts[floor_i].1, grid.pts[floor_i].2, sig, t)
                == core::cmp::Ordering::Equal
            {
                floor_i
            } else if floor_i + 1 < grid.pts.len() {
                floor_i + 1
            } else {
                floor_i
            };
            let exact_floor = floor_i == ceil_i;
            let choose_ceil = if exact_floor {
                false
            } else {
                match rm {
                    1 => false, // RTZ
                    2 => sign,  // RDN
                    3 => !sign, // RUP
                    4 | 0 => {
                        // nearest: compare 2|x| vs floor+ceil
                        let (fs, ft) = (grid.pts[floor_i].1, grid.pts[floor_i].2);
                        let (cs, ct) = (grid.pts[ceil_i].1, grid.pts[ceil_i].2);
                        // midpoint magnitude: (floor+ceil)/2; grid
                        // neighbours share t except across binade
                        // boundary where ceil sig is halved -- use
                        // exact sum at min t.
                        let mt = ft.min(ct);
                        let sum = (fs << (ft - mt)) + (cs << (ct - mt));
                        // compare |x| vs sum * 2^(mt-1)
                        match cmp_mag(sig, t, sum, mt - 1) {
                            core::cmp::Ordering::Greater => true,
                            core::cmp::Ordering::Less => false,
                            core::cmp::Ordering::Equal => {
                                if rm == 4 {
                                    true // RMM: ties away
                                } else {
                                    // RNE: even grid index; parity =
                                    // code LSB (virtual: max+1)
                                    let fpar =
                                        grid.pts[floor_i].0.unwrap_or(max_finite_code(fmt) + 1) & 1;
                                    fpar == 1
                                }
                            }
                        }
                    }
                    _ => unreachable!(),
                }
            };
            let ci = if choose_ceil { ceil_i } else { floor_i };
            let (code, cs, ct) = grid.pts[ci];
            let inexact = cmp_mag(cs, ct, sig, t) != core::cmp::Ordering::Equal;
            match code {
                None => {
                    // Overflow grid point.
                    if ovf_sat || fmt.kind == 3 {
                        (((sign as u64) << 7) | max_finite_code(fmt), OF | NX)
                    } else if fmt.kind == 2 {
                        (canonical_nan(fmt), OF | NX)
                    } else {
                        // E5M2 IEEE rule
                        let to_inf = rm == 0 || rm == 4 || (rm == 2 && sign) || (rm == 3 && !sign);
                        if to_inf {
                            (((sign as u64) << 7) | 0x7c, OF | NX)
                        } else {
                            (((sign as u64) << 7) | max_finite_code(fmt), OF | NX)
                        }
                    }
                }
                Some(c) => {
                    let mut flags = if inexact { NX } else { 0 };
                    if inexact
                        && cmp_mag(cs, ct, grid.min_normal.0, grid.min_normal.1)
                            == core::cmp::Ordering::Less
                    {
                        flags |= UF;
                    }
                    let sb = if fmt.kind == 3 && c == 0 {
                        0
                    } else {
                        (sign as u64) << 7
                    };
                    (sb | c, flags)
                }
            }
        }
    }
}

/// Oracle convert to an IEEE format (F16/BF16/F32/F64) by direct
/// exact rounding. `ovf_sat` = saturating variant.
fn oracle_to_ieee(fmt: Fmt, v: Val, rm: u32, ovf_sat: bool) -> (u64, u32) {
    let sign_pos = fmt.e + fmt.m;
    match v {
        Val::Nan { snan } => (canonical_nan(fmt), if snan { NV } else { 0 }),
        Val::Inf { sign } => {
            if ovf_sat {
                (((sign as u64) << sign_pos) | max_finite_code(fmt), OF | NX)
            } else {
                (
                    ((sign as u64) << sign_pos) | (((1u64 << fmt.e) - 1) << fmt.m),
                    0,
                )
            }
        }
        Val::Fin { sign, sig, t } => {
            let sb = (sign as u64) << sign_pos;
            if sig == 0 {
                return (sb, 0);
            }
            let emin = 1 - fmt.bias;
            let emax = fmt.bias;
            let p = fmt.m as i32 + 1;
            let exp = bitlen(sig) - 1 + t;
            let rexp = exp.max(emin);
            let q = rexp - (p - 1);
            // k = floor(|x| / 2^q), remainder fraction vs 1/2
            let (mut k, guard, rest) = if t >= q {
                if exp > emax + 1 {
                    // far overflow
                    (1u128 << (p + 1), false, true)
                } else {
                    (sig << (t - q), false, false)
                }
            } else {
                let s = q - t;
                if s >= 129 {
                    (0, false, true)
                } else if s == 128 {
                    (0, sig >> 127 != 0, sig & ((1u128 << 127) - 1) != 0)
                } else {
                    let kept = sig >> s;
                    let g = s >= 1 && (sig >> (s - 1)) & 1 != 0;
                    let low = if s >= 2 {
                        sig & ((1u128 << (s - 1)) - 1) != 0
                    } else {
                        false
                    };
                    (kept, g, low)
                }
            };
            let inexact = guard || rest;
            let inc = inexact
                && match rm {
                    1 => false,
                    2 => sign,
                    3 => !sign,
                    4 => guard,
                    _ => guard && (rest || k & 1 != 0),
                };
            if inc {
                k += 1;
            }
            let mut rexp2 = rexp;
            if k == 1u128 << p {
                k >>= 1;
                rexp2 += 1;
            }
            if rexp2 > emax || k > (1u128 << p) - 1 {
                if ovf_sat {
                    return (sb | max_finite_code(fmt), OF | NX);
                }
                let to_inf = rm == 0 || rm == 4 || (rm == 2 && sign) || (rm == 3 && !sign);
                if to_inf {
                    return (sb | (((1u64 << fmt.e) - 1) << fmt.m), OF | NX);
                }
                return (sb | max_finite_code(fmt), OF | NX);
            }
            let mut flags = if inexact { NX } else { 0 };
            if k >= 1u128 << (p - 1) {
                let expf = (rexp2 + fmt.bias) as u64;
                let frac = (k - (1u128 << (p - 1))) as u64;
                (sb | (expf << fmt.m) | frac, flags)
            } else {
                if inexact {
                    flags |= UF;
                }
                (sb | k as u64, flags)
            }
        }
    }
}

fn oracle_classify(fmt: Fmt, raw: u64) -> u32 {
    let sign = raw >> (fmt.e + fmt.m) & 1 != 0;
    match decode(fmt, raw) {
        Val::Nan { snan } => {
            if snan {
                1 << 8
            } else {
                1 << 9
            }
        }
        Val::Inf { .. } => {
            if sign {
                1
            } else {
                1 << 7
            }
        }
        Val::Fin { sig, t, .. } => {
            if sig == 0 {
                if sign {
                    1 << 3
                } else {
                    1 << 4
                }
            } else {
                let expf = raw >> fmt.m & ((1u64 << fmt.e) - 1);
                let _ = t;
                if expf == 0 {
                    if sign {
                        1 << 2
                    } else {
                        1 << 5
                    }
                } else if sign {
                    1 << 1
                } else {
                    1 << 6
                }
            }
        }
    }
}

/// Exact value comparison for min/max/cmp oracle.
/// Returns ordering of a vs b (NaN handled by caller), -0 == +0.
fn cmp_val(a: Val, b: Val) -> core::cmp::Ordering {
    use core::cmp::Ordering::*;
    let key = |v: Val| -> (i32, bool, u128, i32) {
        match v {
            Val::Inf { sign } => (if sign { -2 } else { 2 }, sign, 0, 0),
            Val::Fin { sign, sig, t } => {
                if sig == 0 {
                    (0, false, 0, 0)
                } else if sign {
                    (-1, true, sig, t)
                } else {
                    (1, false, sig, t)
                }
            }
            Val::Nan { .. } => (3, false, 0, 0),
        }
    };
    let (ka, sa, siga, ta) = key(a);
    let (kb, sb, sigb, tb) = key(b);
    if ka != kb {
        return ka.cmp(&kb);
    }
    if ka == 1 {
        cmp_mag(siga, ta, sigb, tb)
    } else if ka == -1 {
        cmp_mag(sigb, tb, siga, ta)
    } else {
        let _ = (sa, sb);
        Equal
    }
}

fn is_nan(v: Val) -> bool {
    matches!(v, Val::Nan { .. })
}
fn is_snan(v: Val) -> bool {
    matches!(v, Val::Nan { snan: true })
}

// ---------------- directed policy vectors ----------------

#[test]
fn directed_policy_vectors() {
    // E4M3-OCP top binade is finite, no infinity.
    assert_eq!(e4m3_ocp_to_f32(b8(0x78)), (b32(0x4380_0000), 0)); // 256
    assert_eq!(e4m3_ocp_to_f32(b8(0x7e)), (b32(0x43e0_0000), 0)); // 448
    assert_eq!(e4m3_ocp_to_f32(b8(0x7f)), (b32(0x7fc0_0000), 0)); // NaN
    assert_eq!(e4m3_ocp_to_f32(b8(0xff)), (b32(0x7fc0_0000), 0)); // -NaN -> canonical
    assert_eq!(e4m3_ocp_classify(b8(0x7e)), 1 << 6); // +normal, not inf
    assert_eq!(e4m3_ocp_classify(b8(0x7f)), 1 << 9); // qNaN
                                                     // Overflow thresholds: 464 tie -> 448; 465 -> OVF NaN / SAT 448.
    let f464 = b32(464.0f32.to_bits() as u64);
    let f465 = b32(465.0f32.to_bits() as u64);
    assert_eq!(f32_to_e4m3_ocp_ovf(f464, 0), (b8(0x7e), NX));
    assert_eq!(f32_to_e4m3_ocp_ovf(f465, 0), (b8(0x7f), OF | NX));
    assert_eq!(f32_to_e4m3_ocp_sat(f465, 0), (b8(0x7e), OF | NX));
    assert_eq!(
        f32_to_e4m3_ocp_ovf(b32(479.0f32.to_bits() as u64), 1),
        (b8(0x7e), NX)
    );
    assert_eq!(
        f32_to_e4m3_ocp_ovf(b32(480.0f32.to_bits() as u64), 1),
        (b8(0x7f), OF | NX)
    );
    assert_eq!(
        f32_to_e4m3_ocp_ovf(b32(449.0f32.to_bits() as u64), 3),
        (b8(0x7f), OF | NX)
    );
    assert_eq!(
        f32_to_e4m3_ocp_ovf(b32(0x7f80_0000), 0),
        (b8(0x7f), OF | NX)
    ); // +inf
    assert_eq!(
        f32_to_e4m3_ocp_sat(b32(0xff80_0000), 0),
        (b8(0xfe), OF | NX)
    ); // -inf
       // FNUZ: 0x80 is NaN, 0x7f = 240 finite, no -0.
    assert_eq!(e4m3_fnuz_to_f32(b8(0x80)), (b32(0x7fc0_0000), 0));
    assert_eq!(
        e4m3_fnuz_to_f32(b8(0x7f)),
        (b32(240.0f32.to_bits() as u64), 0)
    );
    assert_eq!(e4m3_fnuz_classify(b8(0x80)), 1 << 9);
    assert_eq!(f32_to_e4m3_fnuz_sat(b32(0x8000_0000), 0), (b8(0x00), 0)); // -0 -> +0
    assert_eq!(
        f32_to_e4m3_fnuz_sat(b32(1000.0f32.to_bits() as u64), 0),
        (b8(0x7f), OF | NX)
    );
    assert_eq!(
        e5m2_fnuz_to_f32(b8(0x7f)),
        (b32(57344.0f32.to_bits() as u64), 0)
    );
    assert_eq!(e5m2_fnuz_classify(b8(0x80)), 1 << 9);
    // E5M2-OCP: inf exists, NaNs all quiet, canonical 0x7f.
    assert_eq!(e5m2_ocp_to_f32(b8(0x7c)), (b32(0x7f80_0000), 0));
    assert_eq!(e5m2_ocp_classify(b8(0x7d)), 1 << 9); // would-be sNaN is quiet
    assert_eq!(e5m2_ocp_cmp_lt(b8(0x7d), b8(0x3c)), (false, 0)); // no NV
    assert_eq!(f32_to_e5m2_ocp(b32(0x7fc0_0000), 0), (b8(0x7f), 0));
    assert_eq!(f32_to_e5m2_ocp(b32(0x7f80_0001), 0), (b8(0x7f), NV)); // sNaN source
                                                                      // BF16 sNaN signals; canonical NaNs.
    assert_eq!(bf16_classify(b16(0x7f81)), 1 << 8);
    assert_eq!(bf16_cmp_lt(b16(0x7f81), b16(0x3f80)), (false, NV));
    assert_eq!(bf16_to_f32(b16(0x7f81)), (b32(0x7fc0_0000), NV));
    assert_eq!(f32_to_bf16(b32(0x7fc0_0000), 0), (b16(0x7fc0), 0));
    // Saturating IEEE narrowing.
    assert_eq!(f32_to_bf16_sat(b32(0x7f80_0000), 0), (b16(0x7f7f), OF | NX));
    assert_eq!(
        f64_to_f16_sat(b64(0x7ff0_0000_0000_0000), 0),
        (b16(0x7bff), OF | NX)
    );
    // OCP <-> FNUZ byte incompatibility: same value, different byte.
    assert_eq!(e4m3_ocp_to_e4m3_fnuz_sat(b8(0x38), 0), (b8(0x40), 0)); // 1.0: 0x38 vs 0x40
    assert_eq!(e4m3_fnuz_to_e4m3_ocp_ovf(b8(0x40), 0), (b8(0x38), 0));
    assert_eq!(e4m3_ocp_to_e4m3_fnuz_sat(b8(0x80), 0), (b8(0x00), 0)); // -0 -> +0
    assert_eq!(e4m3_ocp_to_e4m3_fnuz_sat(b8(0x7f), 0), (b8(0x80), 0)); // NaN -> NaN
}

// ---------------- classify / noncomp ----------------

#[test]
fn classify_exhaustive() {
    for raw in 0..256u64 {
        assert_eq!(
            e5m2_ocp_classify(b8(raw)),
            oracle_classify(E5M2, raw),
            "e5m2 {raw:#x}"
        );
        assert_eq!(
            e4m3_ocp_classify(b8(raw)),
            oracle_classify(E4M3, raw),
            "e4m3 {raw:#x}"
        );
        assert_eq!(
            e4m3_fnuz_classify(b8(raw)),
            oracle_classify(E4M3F, raw),
            "e4m3f {raw:#x}"
        );
        assert_eq!(
            e5m2_fnuz_classify(b8(raw)),
            oracle_classify(E5M2F, raw),
            "e5m2f {raw:#x}"
        );
    }
    for raw in 0..65536u64 {
        assert_eq!(
            f16_classify(b16(raw)),
            oracle_classify(F16, raw),
            "f16 {raw:#x}"
        );
        assert_eq!(
            bf16_classify(b16(raw)),
            oracle_classify(BF16, raw),
            "bf16 {raw:#x}"
        );
    }
}

fn check_noncomp8(
    fmt: Fmt,
    minf: fn(Bits<8>, Bits<8>) -> (Bits<8>, u32),
    maxf: fn(Bits<8>, Bits<8>) -> (Bits<8>, u32),
    eqf: fn(Bits<8>, Bits<8>) -> (bool, u32),
    ltf: fn(Bits<8>, Bits<8>) -> (bool, u32),
    lef: fn(Bits<8>, Bits<8>) -> (bool, u32),
    name: &str,
) {
    use core::cmp::Ordering::*;
    for a in 0..256u64 {
        let va = decode(fmt, a);
        for b in 0..256u64 {
            let vb = decode(fmt, b);
            let ord = cmp_val(va, vb);
            // min/max oracle: NaN dropped; both NaN canonical;
            // -0 < +0 for min/max selection.
            let (exp_min, exp_max) = if is_nan(va) && is_nan(vb) {
                (canonical_nan(fmt), canonical_nan(fmt))
            } else if is_nan(va) {
                (b, b)
            } else if is_nan(vb) {
                (a, a)
            } else {
                let a_zero = matches!(va, Val::Fin { sig: 0, .. });
                let b_zero = matches!(vb, Val::Fin { sig: 0, .. });
                if a_zero && b_zero {
                    // -0 is min, +0 is max (FNUZ: only +0)
                    let neg = if a >> 7 != 0 { a } else { b };
                    let pos = if a >> 7 != 0 { b } else { a };
                    (neg, pos)
                } else if ord == Less || ord == Equal {
                    (a, b)
                } else {
                    (b, a)
                }
            };
            assert_eq!(
                minf(b8(a), b8(b)),
                (b8(exp_min), 0),
                "{name} min {a:#x} {b:#x}"
            );
            assert_eq!(
                maxf(b8(a), b8(b)),
                (b8(exp_max), 0),
                "{name} max {a:#x} {b:#x}"
            );
            let nan = is_nan(va) || is_nan(vb);
            assert_eq!(
                eqf(b8(a), b8(b)),
                (!nan && ord == Equal, 0),
                "{name} eq {a:#x} {b:#x}"
            );
            assert_eq!(
                ltf(b8(a), b8(b)),
                (!nan && ord == Less, 0),
                "{name} lt {a:#x} {b:#x}"
            );
            assert_eq!(
                lef(b8(a), b8(b)),
                (!nan && ord != Greater, 0),
                "{name} le {a:#x} {b:#x}"
            );
        }
    }
}

#[test]
fn noncomp_pairs_8bit_exhaustive() {
    check_noncomp8(
        E5M2,
        e5m2_ocp_min,
        e5m2_ocp_max,
        e5m2_ocp_cmp_eq,
        e5m2_ocp_cmp_lt,
        e5m2_ocp_cmp_le,
        "e5m2_ocp",
    );
    check_noncomp8(
        E4M3,
        e4m3_ocp_min,
        e4m3_ocp_max,
        e4m3_ocp_cmp_eq,
        e4m3_ocp_cmp_lt,
        e4m3_ocp_cmp_le,
        "e4m3_ocp",
    );
    check_noncomp8(
        E4M3F,
        e4m3_fnuz_min,
        e4m3_fnuz_max,
        e4m3_fnuz_cmp_eq,
        e4m3_fnuz_cmp_lt,
        e4m3_fnuz_cmp_le,
        "e4m3_fnuz",
    );
    check_noncomp8(
        E5M2F,
        e5m2_fnuz_min,
        e5m2_fnuz_max,
        e5m2_fnuz_cmp_eq,
        e5m2_fnuz_cmp_lt,
        e5m2_fnuz_cmp_le,
        "e5m2_fnuz",
    );
    // sgnj exhaustive over a (OCP formats) x sign sources
    for a in 0..256u64 {
        for b in [0u64, 0x80, 0x7f, 0xff, 0x38, 0xb8] {
            assert_eq!(
                e4m3_ocp_sgnj(b8(a), b8(b)).to_u64(),
                (a & 0x7f) | (b & 0x80)
            );
            assert_eq!(
                e4m3_ocp_sgnjn(b8(a), b8(b)).to_u64(),
                (a & 0x7f) | (!b & 0x80)
            );
            assert_eq!(e5m2_ocp_sgnjx(b8(a), b8(b)).to_u64(), a ^ (b & 0x80));
        }
    }
}

#[test]
fn noncomp_16bit_specials_and_random() {
    use core::cmp::Ordering::*;
    let specials: Vec<u64> = vec![
        0x0000, 0x8000, 0x0001, 0x8001, 0x03ff, 0x0400, 0x3c00, 0xbc00, 0x7bff, 0xfbff, 0x7c00,
        0xfc00, 0x7e00, 0x7d00, 0xfe00,
    ];
    let check16 = |fmt: Fmt,
                   minf: fn(Bits<16>, Bits<16>) -> (Bits<16>, u32),
                   maxf: fn(Bits<16>, Bits<16>) -> (Bits<16>, u32),
                   eqf: fn(Bits<16>, Bits<16>) -> (bool, u32),
                   ltf: fn(Bits<16>, Bits<16>) -> (bool, u32),
                   lef: fn(Bits<16>, Bits<16>) -> (bool, u32),
                   pairs: &[(u64, u64)],
                   name: &str| {
        for &(a, b) in pairs {
            let va = decode(fmt, a);
            let vb = decode(fmt, b);
            let ord = cmp_val(va, vb);
            let nv_mm = if is_snan(va) || is_snan(vb) { NV } else { 0 };
            let (exp_min, exp_max) = if is_nan(va) && is_nan(vb) {
                (canonical_nan(fmt), canonical_nan(fmt))
            } else if is_nan(va) {
                (b, b)
            } else if is_nan(vb) {
                (a, a)
            } else {
                let az = matches!(va, Val::Fin { sig: 0, .. });
                let bz = matches!(vb, Val::Fin { sig: 0, .. });
                if az && bz {
                    let neg = if a >> 15 != 0 { a } else { b };
                    let pos = if a >> 15 != 0 { b } else { a };
                    (neg, pos)
                } else if ord != Greater {
                    (a, b)
                } else {
                    (b, a)
                }
            };
            assert_eq!(
                minf(b16(a), b16(b)),
                (b16(exp_min), nv_mm),
                "{name} min {a:#x} {b:#x}"
            );
            assert_eq!(
                maxf(b16(a), b16(b)),
                (b16(exp_max), nv_mm),
                "{name} max {a:#x} {b:#x}"
            );
            let nan = is_nan(va) || is_nan(vb);
            let nv_eq = if is_snan(va) || is_snan(vb) { NV } else { 0 };
            let nv_sig = if nan { NV } else { 0 };
            assert_eq!(
                eqf(b16(a), b16(b)),
                (!nan && ord == Equal, nv_eq),
                "{name} eq {a:#x} {b:#x}"
            );
            assert_eq!(
                ltf(b16(a), b16(b)),
                (!nan && ord == Less, nv_sig),
                "{name} lt {a:#x} {b:#x}"
            );
            assert_eq!(
                lef(b16(a), b16(b)),
                (!nan && ord != Greater, nv_sig),
                "{name} le {a:#x} {b:#x}"
            );
        }
    };
    let mut pairs: Vec<(u64, u64)> = Vec::new();
    for &a in &specials {
        for &b in &specials {
            pairs.push((a, b));
        }
    }
    let mut rng = Rng(0x1234_5678_9abc_def1);
    for _ in 0..20000 {
        pairs.push((rng.next() & 0xffff, rng.next() & 0xffff));
    }
    check16(
        F16, f16_min, f16_max, f16_cmp_eq, f16_cmp_lt, f16_cmp_le, &pairs, "f16",
    );
    // BF16 specials have different encodings; reuse pair shapes
    // (decode oracle handles semantics) plus BF16-specific set.
    let bf_specials: Vec<u64> = vec![
        0x0000, 0x8000, 0x0001, 0x007f, 0x0080, 0x3f80, 0xbf80, 0x7f7f, 0xff7f, 0x7f80, 0xff80,
        0x7fc0, 0x7f81, 0xffc0,
    ];
    let mut bpairs: Vec<(u64, u64)> = Vec::new();
    for &a in &bf_specials {
        for &b in &bf_specials {
            bpairs.push((a, b));
        }
    }
    bpairs.extend(pairs.iter().copied());
    check16(
        BF16,
        bf16_min,
        bf16_max,
        bf16_cmp_eq,
        bf16_cmp_lt,
        bf16_cmp_le,
        &bpairs,
        "bf16",
    );
}

// ---------------- widening casts ----------------

#[test]
fn widening_exhaustive() {
    for raw in 0..256u64 {
        for (fmt, name) in [
            (E5M2, "e5m2"),
            (E4M3, "e4m3"),
            (E4M3F, "e4m3f"),
            (E5M2F, "e5m2f"),
        ] {
            let v = decode(fmt, raw);
            let (ef32, ff) = oracle_to_ieee(F32F, v, 0, false);
            let (ef64, _) = oracle_to_ieee(F64F, v, 0, false);
            let (ebf, _) = oracle_to_ieee(BF16, v, 0, false);
            let (ef16, _) = oracle_to_ieee(F16, v, 0, false);
            let got = match name {
                "e5m2" => (
                    e5m2_ocp_to_f32(b8(raw)),
                    e5m2_ocp_to_f64(b8(raw)),
                    e5m2_ocp_to_bf16(b8(raw)),
                    e5m2_ocp_to_f16(b8(raw)),
                ),
                "e4m3" => (
                    e4m3_ocp_to_f32(b8(raw)),
                    e4m3_ocp_to_f64(b8(raw)),
                    e4m3_ocp_to_bf16(b8(raw)),
                    e4m3_ocp_to_f16(b8(raw)),
                ),
                "e4m3f" => (
                    e4m3_fnuz_to_f32(b8(raw)),
                    e4m3_fnuz_to_f64(b8(raw)),
                    e4m3_fnuz_to_bf16(b8(raw)),
                    e4m3_fnuz_to_f16(b8(raw)),
                ),
                _ => (
                    e5m2_fnuz_to_f32(b8(raw)),
                    e5m2_fnuz_to_f64(b8(raw)),
                    e5m2_fnuz_to_bf16(b8(raw)),
                    e5m2_fnuz_to_f16(b8(raw)),
                ),
            };
            assert_eq!(got.0, (b32(ef32), ff), "{name}->f32 {raw:#x}");
            assert_eq!(got.1, (b64(ef64), ff), "{name}->f64 {raw:#x}");
            assert_eq!(got.2, (b16(ebf), ff), "{name}->bf16 {raw:#x}");
            assert_eq!(got.3, (b16(ef16), ff), "{name}->f16 {raw:#x}");
            assert_eq!(ff, 0, "8-bit widening never flags {name} {raw:#x}");
        }
    }
    for raw in 0..65536u64 {
        let vf = decode(F16, raw);
        let (e32, f32f) = oracle_to_ieee(F32F, vf, 0, false);
        let (e64, _) = oracle_to_ieee(F64F, vf, 0, false);
        assert_eq!(f16_to_f32(b16(raw)), (b32(e32), f32f), "f16->f32 {raw:#x}");
        assert_eq!(f16_to_f64(b16(raw)), (b64(e64), f32f), "f16->f64 {raw:#x}");
        let vb = decode(BF16, raw);
        let (e32, bf) = oracle_to_ieee(F32F, vb, 0, false);
        let (e64, _) = oracle_to_ieee(F64F, vb, 0, false);
        assert_eq!(bf16_to_f32(b16(raw)), (b32(e32), bf), "bf16->f32 {raw:#x}");
        assert_eq!(bf16_to_f64(b16(raw)), (b64(e64), bf), "bf16->f64 {raw:#x}");
    }
}

// ---------------- narrowing casts ----------------

#[test]
fn narrowing_16_to_8_exhaustive() {
    let g_e5m2 = grid8(E5M2);
    let g_e4m3 = grid8(E4M3);
    let g_e4m3f = grid8(E4M3F);
    let g_e5m2f = grid8(E5M2F);
    for raw in 0..65536u64 {
        for (src_fmt, is_bf) in [(BF16, true), (F16, false)] {
            let v = decode(src_fmt, raw);
            for rm in RMS {
                let (e, f) = oracle_to8(&g_e5m2, E5M2, v, rm, false);
                let got = if is_bf {
                    bf16_to_e5m2_ocp(b16(raw), rm)
                } else {
                    f16_to_e5m2_ocp(b16(raw), rm)
                };
                assert_eq!(got, (b8(e), f), "->e5m2 {raw:#x} rm{rm} bf{is_bf}");
                let (e, f) = oracle_to8(&g_e5m2, E5M2, v, rm, true);
                let got = if is_bf {
                    bf16_to_e5m2_ocp_sat(b16(raw), rm)
                } else {
                    f16_to_e5m2_ocp_sat(b16(raw), rm)
                };
                assert_eq!(got, (b8(e), f), "->e5m2_sat {raw:#x} rm{rm} bf{is_bf}");
                let (e, f) = oracle_to8(&g_e4m3, E4M3, v, rm, false);
                let got = if is_bf {
                    bf16_to_e4m3_ocp_ovf(b16(raw), rm)
                } else {
                    f16_to_e4m3_ocp_ovf(b16(raw), rm)
                };
                assert_eq!(got, (b8(e), f), "->e4m3_ovf {raw:#x} rm{rm} bf{is_bf}");
                let (e, f) = oracle_to8(&g_e4m3, E4M3, v, rm, true);
                let got = if is_bf {
                    bf16_to_e4m3_ocp_sat(b16(raw), rm)
                } else {
                    f16_to_e4m3_ocp_sat(b16(raw), rm)
                };
                assert_eq!(got, (b8(e), f), "->e4m3_sat {raw:#x} rm{rm} bf{is_bf}");
                let (e, f) = oracle_to8(&g_e4m3f, E4M3F, v, rm, true);
                let got = if is_bf {
                    bf16_to_e4m3_fnuz_sat(b16(raw), rm)
                } else {
                    f16_to_e4m3_fnuz_sat(b16(raw), rm)
                };
                assert_eq!(got, (b8(e), f), "->e4m3f {raw:#x} rm{rm} bf{is_bf}");
                let (e, f) = oracle_to8(&g_e5m2f, E5M2F, v, rm, true);
                let got = if is_bf {
                    bf16_to_e5m2_fnuz_sat(b16(raw), rm)
                } else {
                    f16_to_e5m2_fnuz_sat(b16(raw), rm)
                };
                assert_eq!(got, (b8(e), f), "->e5m2f {raw:#x} rm{rm} bf{is_bf}");
            }
        }
    }
}

#[test]
fn narrowing_ocp_fnuz_exhaustive() {
    let g_e4m3 = grid8(E4M3);
    let g_e4m3f = grid8(E4M3F);
    let g_e5m2 = grid8(E5M2);
    let g_e5m2f = grid8(E5M2F);
    for raw in 0..256u64 {
        for rm in RMS {
            let v = decode(E4M3, raw);
            let (e, f) = oracle_to8(&g_e4m3f, E4M3F, v, rm, true);
            assert_eq!(
                e4m3_ocp_to_e4m3_fnuz_sat(b8(raw), rm),
                (b8(e), f),
                "ocp->fnuz {raw:#x} rm{rm}"
            );
            let v = decode(E4M3F, raw);
            let (e, f) = oracle_to8(&g_e4m3, E4M3, v, rm, false);
            assert_eq!(
                e4m3_fnuz_to_e4m3_ocp_ovf(b8(raw), rm),
                (b8(e), f),
                "fnuz->ocp_ovf {raw:#x} rm{rm}"
            );
            let (e, f) = oracle_to8(&g_e4m3, E4M3, v, rm, true);
            assert_eq!(
                e4m3_fnuz_to_e4m3_ocp_sat(b8(raw), rm),
                (b8(e), f),
                "fnuz->ocp_sat {raw:#x} rm{rm}"
            );
            let v = decode(E5M2, raw);
            let (e, f) = oracle_to8(&g_e5m2f, E5M2F, v, rm, true);
            assert_eq!(
                e5m2_ocp_to_e5m2_fnuz_sat(b8(raw), rm),
                (b8(e), f),
                "e5m2 ocp->fnuz {raw:#x} rm{rm}"
            );
            let v = decode(E5M2F, raw);
            let (e, f) = oracle_to8(&g_e5m2, E5M2, v, rm, false);
            assert_eq!(
                e5m2_fnuz_to_e5m2_ocp(b8(raw), rm),
                (b8(e), f),
                "e5m2 fnuz->ocp {raw:#x} rm{rm}"
            );
            let (e, f) = oracle_to8(&g_e5m2, E5M2, v, rm, true);
            assert_eq!(
                e5m2_fnuz_to_e5m2_ocp_sat(b8(raw), rm),
                (b8(e), f),
                "e5m2 fnuz->ocp_sat {raw:#x} rm{rm}"
            );
        }
    }
}

#[test]
fn narrowing_32_64_random_and_16_16_exhaustive() {
    // BF16 <-> F16 exhaustive, all modes (direct oracle).
    for raw in 0..65536u64 {
        for rm in RMS {
            let (e, f) = oracle_to_ieee(F16, decode(BF16, raw), rm, false);
            assert_eq!(
                bf16_to_f16(b16(raw), rm),
                (b16(e), f),
                "bf16->f16 {raw:#x} rm{rm}"
            );
            let (e, f) = oracle_to_ieee(BF16, decode(F16, raw), rm, false);
            assert_eq!(
                f16_to_bf16(b16(raw), rm),
                (b16(e), f),
                "f16->bf16 {raw:#x} rm{rm}"
            );
        }
    }
    let g_e5m2 = grid8(E5M2);
    let g_e4m3 = grid8(E4M3);
    let g_e4m3f = grid8(E4M3F);
    let g_e5m2f = grid8(E5M2F);
    let mut rng = Rng(0x0bad_5eed_1234_5678);
    for i in 0..60000 {
        let raw32 = (rng.next() & 0xffff_ffff) as u32;
        // Bias exponents toward interesting ranges half the time.
        let raw32 = if i % 2 == 0 {
            (raw32 & 0x807f_ffff) | (((rng.next() % 60) + 90) as u32) << 23
        } else {
            raw32
        };
        let v = decode(F32F, raw32 as u64);
        for rm in RMS {
            let (e, f) = oracle_to_ieee(BF16, v, rm, false);
            assert_eq!(
                f32_to_bf16(b32(raw32 as u64), rm),
                (b16(e), f),
                "f32->bf16 {raw32:#x} rm{rm}"
            );
            let (e, f) = oracle_to_ieee(BF16, v, rm, true);
            assert_eq!(
                f32_to_bf16_sat(b32(raw32 as u64), rm),
                (b16(e), f),
                "f32->bf16_sat {raw32:#x} rm{rm}"
            );
            let (e, f) = oracle_to_ieee(F16, v, rm, false);
            assert_eq!(
                f32_to_f16(b32(raw32 as u64), rm),
                (b16(e), f),
                "f32->f16 {raw32:#x} rm{rm}"
            );
            let (e, f) = oracle_to8(&g_e4m3, E4M3, v, rm, false);
            assert_eq!(
                f32_to_e4m3_ocp_ovf(b32(raw32 as u64), rm),
                (b8(e), f),
                "f32->e4m3_ovf {raw32:#x} rm{rm}"
            );
            let (e, f) = oracle_to8(&g_e4m3, E4M3, v, rm, true);
            assert_eq!(
                f32_to_e4m3_ocp_sat(b32(raw32 as u64), rm),
                (b8(e), f),
                "f32->e4m3_sat {raw32:#x} rm{rm}"
            );
            let (e, f) = oracle_to8(&g_e5m2, E5M2, v, rm, false);
            assert_eq!(
                f32_to_e5m2_ocp(b32(raw32 as u64), rm),
                (b8(e), f),
                "f32->e5m2 {raw32:#x} rm{rm}"
            );
            let (e, f) = oracle_to8(&g_e4m3f, E4M3F, v, rm, true);
            assert_eq!(
                f32_to_e4m3_fnuz_sat(b32(raw32 as u64), rm),
                (b8(e), f),
                "f32->e4m3f {raw32:#x} rm{rm}"
            );
            let (e, f) = oracle_to8(&g_e5m2f, E5M2F, v, rm, true);
            assert_eq!(
                f32_to_e5m2_fnuz_sat(b32(raw32 as u64), rm),
                (b8(e), f),
                "f32->e5m2f {raw32:#x} rm{rm}"
            );
        }
        let raw64 = rng.next();
        let raw64 = if i % 2 == 0 {
            (raw64 & 0x800f_ffff_ffff_ffff) | (((rng.next() % 80) + 980) << 52)
        } else {
            raw64
        };
        let v = decode(F64F, raw64);
        for rm in RMS {
            let (e, f) = oracle_to_ieee(BF16, v, rm, false);
            assert_eq!(
                f64_to_bf16(b64(raw64), rm),
                (b16(e), f),
                "f64->bf16 {raw64:#x} rm{rm}"
            );
            let (e, f) = oracle_to_ieee(F16, v, rm, true);
            assert_eq!(
                f64_to_f16_sat(b64(raw64), rm),
                (b16(e), f),
                "f64->f16_sat {raw64:#x} rm{rm}"
            );
            let (e, f) = oracle_to8(&g_e4m3, E4M3, v, rm, false);
            assert_eq!(
                f64_to_e4m3_ocp_ovf(b64(raw64), rm),
                (b8(e), f),
                "f64->e4m3_ovf {raw64:#x} rm{rm}"
            );
            let (e, f) = oracle_to8(&g_e5m2, E5M2, v, rm, true);
            assert_eq!(
                f64_to_e5m2_ocp_sat(b64(raw64), rm),
                (b8(e), f),
                "f64->e5m2_sat {raw64:#x} rm{rm}"
            );
        }
    }
}

// ---------------- integer casts ----------------

fn oracle_fp_to_int(v: Val, n: u32, signed: bool, rm: u32) -> (u64, u32) {
    let max_pos: u128 = if signed {
        (1u128 << (n - 1)) - 1
    } else {
        (1u128 << n) - 1
    };
    let mask = (1u128 << n) - 1;
    match v {
        Val::Nan { .. } => ((max_pos & mask) as u64, NV),
        Val::Inf { sign } => {
            let r = if !sign {
                max_pos
            } else if signed {
                1u128 << (n - 1)
            } else {
                0
            };
            ((r & mask) as u64, NV)
        }
        Val::Fin { sign, sig, t } => {
            if sig == 0 {
                return (0, 0);
            }
            let (mut mag, inexact, guard, rest) = if t >= 0 {
                if bitlen(sig) + t > 127 {
                    (u128::MAX, false, false, false)
                } else {
                    (sig << t, false, false, false)
                }
            } else {
                let s = -t;
                if s >= 129 {
                    (0, true, false, true)
                } else if s == 128 {
                    (0, true, sig >> 127 != 0, sig & ((1u128 << 127) - 1) != 0)
                } else {
                    let kept = sig >> s;
                    let g = (sig >> (s - 1)) & 1 != 0;
                    let low = if s >= 2 {
                        sig & ((1u128 << (s - 1)) - 1) != 0
                    } else {
                        false
                    };
                    (kept, g || low, g, low)
                }
            };
            let inc = inexact
                && match rm {
                    1 => false,
                    2 => sign,
                    3 => !sign,
                    4 => guard,
                    _ => guard && (rest || mag & 1 != 0),
                };
            if inc {
                mag = mag.saturating_add(1);
            }
            let mut flags = if inexact { NX } else { 0 };
            let limit = if !sign {
                max_pos
            } else if signed {
                1u128 << (n - 1)
            } else {
                0
            };
            if mag > limit {
                flags |= NV;
                let r = if !sign {
                    max_pos
                } else if signed {
                    1u128 << (n - 1)
                } else {
                    0
                };
                return ((r & mask) as u64, flags);
            }
            let pat = if sign && mag != 0 {
                (1u128 << n) - mag
            } else {
                mag
            };
            ((pat & mask) as u64, flags)
        }
    }
}

#[test]
fn int_casts() {
    // FP -> int exhaustive for 8/16-bit sources.
    for raw in 0..256u64 {
        for rm in RMS {
            for (fmt, name) in [(E5M2, 0), (E4M3, 1), (E4M3F, 2), (E5M2F, 3)] {
                let v = decode(fmt, raw);
                for (n, signed) in [(32, true), (32, false), (64, true), (64, false)] {
                    let (e, f) = oracle_fp_to_int(v, n, signed, rm);
                    let got = match (name, n, signed) {
                        (0, 32, true) => {
                            let g = e5m2_ocp_to_i32(b8(raw), rm);
                            (g.0.to_u64(), g.1)
                        }
                        (0, 32, false) => {
                            let g = e5m2_ocp_to_u32(b8(raw), rm);
                            (g.0.to_u64(), g.1)
                        }
                        (0, 64, true) => {
                            let g = e5m2_ocp_to_i64(b8(raw), rm);
                            (g.0.to_u64(), g.1)
                        }
                        (0, 64, false) => {
                            let g = e5m2_ocp_to_u64(b8(raw), rm);
                            (g.0.to_u64(), g.1)
                        }
                        (1, 32, true) => {
                            let g = e4m3_ocp_to_i32(b8(raw), rm);
                            (g.0.to_u64(), g.1)
                        }
                        (1, 32, false) => {
                            let g = e4m3_ocp_to_u32(b8(raw), rm);
                            (g.0.to_u64(), g.1)
                        }
                        (1, 64, true) => {
                            let g = e4m3_ocp_to_i64(b8(raw), rm);
                            (g.0.to_u64(), g.1)
                        }
                        (1, 64, false) => {
                            let g = e4m3_ocp_to_u64(b8(raw), rm);
                            (g.0.to_u64(), g.1)
                        }
                        (2, 32, true) => {
                            let g = e4m3_fnuz_to_i32(b8(raw), rm);
                            (g.0.to_u64(), g.1)
                        }
                        (2, 32, false) => {
                            let g = e4m3_fnuz_to_u32(b8(raw), rm);
                            (g.0.to_u64(), g.1)
                        }
                        (2, 64, true) => {
                            let g = e4m3_fnuz_to_i64(b8(raw), rm);
                            (g.0.to_u64(), g.1)
                        }
                        (2, 64, false) => {
                            let g = e4m3_fnuz_to_u64(b8(raw), rm);
                            (g.0.to_u64(), g.1)
                        }
                        (3, 32, true) => {
                            let g = e5m2_fnuz_to_i32(b8(raw), rm);
                            (g.0.to_u64(), g.1)
                        }
                        (3, 32, false) => {
                            let g = e5m2_fnuz_to_u32(b8(raw), rm);
                            (g.0.to_u64(), g.1)
                        }
                        (3, 64, true) => {
                            let g = e5m2_fnuz_to_i64(b8(raw), rm);
                            (g.0.to_u64(), g.1)
                        }
                        _ => {
                            let g = e5m2_fnuz_to_u64(b8(raw), rm);
                            (g.0.to_u64(), g.1)
                        }
                    };
                    let exp = if n == 32 {
                        (Bits::<32>::from_u64(e).to_u64(), f)
                    } else {
                        (e, f)
                    };
                    assert_eq!(
                        got, exp,
                        "fp8->int fmt{name} {raw:#x} rm{rm} n{n} s{signed}"
                    );
                }
            }
        }
    }
    for raw in 0..65536u64 {
        for (fmt, is_bf) in [(BF16, true), (F16, false)] {
            let v = decode(fmt, raw);
            for rm in RMS {
                let (e, f) = oracle_fp_to_int(v, 32, true, rm);
                let got = if is_bf {
                    bf16_to_i32(b16(raw), rm)
                } else {
                    f16_to_i32(b16(raw), rm)
                };
                assert_eq!(
                    (got.0.to_u64(), got.1),
                    (e, f),
                    "->i32 {raw:#x} rm{rm} bf{is_bf}"
                );
                let (e, f) = oracle_fp_to_int(v, 64, false, rm);
                let got = if is_bf {
                    bf16_to_u64(b16(raw), rm)
                } else {
                    f16_to_u64(b16(raw), rm)
                };
                assert_eq!(
                    (got.0.to_u64(), got.1),
                    (e, f),
                    "->u64 {raw:#x} rm{rm} bf{is_bf}"
                );
            }
            let (e, f) = oracle_fp_to_int(v, 32, false, 0);
            let got = if is_bf {
                bf16_to_u32(b16(raw), 0)
            } else {
                f16_to_u32(b16(raw), 0)
            };
            assert_eq!((got.0.to_u64(), got.1), (e, f), "->u32 {raw:#x} bf{is_bf}");
            let (e, f) = oracle_fp_to_int(v, 64, true, 0);
            let got = if is_bf {
                bf16_to_i64(b16(raw), 0)
            } else {
                f16_to_i64(b16(raw), 0)
            };
            assert_eq!((got.0.to_u64(), got.1), (e, f), "->i64 {raw:#x} bf{is_bf}");
        }
    }
    // int -> FP: boundaries + random, all modes/policies.
    let g_e5m2 = grid8(E5M2);
    let g_e4m3 = grid8(E4M3);
    let g_e4m3f = grid8(E4M3F);
    let mut rng = Rng(0xfeed_face_0000_0001);
    let mut vals64: Vec<u64> = vec![
        0,
        1,
        2,
        3,
        127,
        128,
        240,
        241,
        448,
        449,
        464,
        465,
        480,
        1000,
        57344,
        60000,
        u64::MAX,
        u64::MAX - 1,
        1 << 63,
        (1 << 63) - 1,
        0x8000_0000,
        0x7fff_ffff,
    ];
    for _ in 0..20000 {
        vals64.push(rng.next());
        vals64.push(rng.next() % 200000);
    }
    for &raw in &vals64 {
        for (signed, n) in [(true, 64u32), (false, 64), (true, 32), (false, 32)] {
            let (sign, mag) = if n == 64 {
                if signed {
                    ((raw as i64) < 0, (raw as i64).unsigned_abs() as u128)
                } else {
                    (false, raw as u128)
                }
            } else if signed {
                (
                    ((raw as u32) as i32) < 0,
                    ((raw as u32) as i32).unsigned_abs() as u128,
                )
            } else {
                (false, (raw as u32) as u128)
            };
            let v = Val::Fin {
                sign,
                sig: mag,
                t: 0,
            };
            for rm in RMS {
                let (e, f) = oracle_to_ieee(BF16, v, rm, false);
                let got = match (signed, n) {
                    (true, 64) => i64_to_bf16(b64(raw), rm),
                    (false, 64) => u64_to_bf16(b64(raw), rm),
                    (true, 32) => i32_to_bf16(b32(raw), rm),
                    _ => u32_to_bf16(b32(raw), rm),
                };
                assert_eq!(got, (b16(e), f), "int->bf16 {raw:#x} s{signed} n{n} rm{rm}");
                let (e, f) = oracle_to_ieee(F16, v, rm, false);
                let got = match (signed, n) {
                    (true, 64) => i64_to_f16(b64(raw), rm),
                    (false, 64) => u64_to_f16(b64(raw), rm),
                    (true, 32) => i32_to_f16(b32(raw), rm),
                    _ => u32_to_f16(b32(raw), rm),
                };
                assert_eq!(got, (b16(e), f), "int->f16 {raw:#x} s{signed} n{n} rm{rm}");
                let (e, f) = oracle_to8(&g_e4m3, E4M3, v, rm, false);
                let got = match (signed, n) {
                    (true, 64) => i64_to_e4m3_ocp_ovf(b64(raw), rm),
                    (false, 64) => u64_to_e4m3_ocp_ovf(b64(raw), rm),
                    (true, 32) => i32_to_e4m3_ocp_ovf(b32(raw), rm),
                    _ => u32_to_e4m3_ocp_ovf(b32(raw), rm),
                };
                assert_eq!(
                    got,
                    (b8(e), f),
                    "int->e4m3_ovf {raw:#x} s{signed} n{n} rm{rm}"
                );
                let (e, f) = oracle_to8(&g_e4m3, E4M3, v, rm, true);
                let got = match (signed, n) {
                    (true, 64) => i64_to_e4m3_ocp_sat(b64(raw), rm),
                    (false, 64) => u64_to_e4m3_ocp_sat(b64(raw), rm),
                    (true, 32) => i32_to_e4m3_ocp_sat(b32(raw), rm),
                    _ => u32_to_e4m3_ocp_sat(b32(raw), rm),
                };
                assert_eq!(
                    got,
                    (b8(e), f),
                    "int->e4m3_sat {raw:#x} s{signed} n{n} rm{rm}"
                );
                let (e, f) = oracle_to8(&g_e5m2, E5M2, v, rm, false);
                let got = match (signed, n) {
                    (true, 64) => i64_to_e5m2_ocp(b64(raw), rm),
                    (false, 64) => u64_to_e5m2_ocp(b64(raw), rm),
                    (true, 32) => i32_to_e5m2_ocp(b32(raw), rm),
                    _ => u32_to_e5m2_ocp(b32(raw), rm),
                };
                assert_eq!(got, (b8(e), f), "int->e5m2 {raw:#x} s{signed} n{n} rm{rm}");
                let (e, f) = oracle_to8(&g_e4m3f, E4M3F, v, rm, true);
                let got = match (signed, n) {
                    (true, 64) => i64_to_e4m3_fnuz_sat(b64(raw), rm),
                    (false, 64) => u64_to_e4m3_fnuz_sat(b64(raw), rm),
                    (true, 32) => i32_to_e4m3_fnuz_sat(b32(raw), rm),
                    _ => u32_to_e4m3_fnuz_sat(b32(raw), rm),
                };
                assert_eq!(got, (b8(e), f), "int->e4m3f {raw:#x} s{signed} n{n} rm{rm}");
            }
        }
    }
}

// ---------------- widening FMA ----------------

fn bf16_to_f32_host(raw: u64) -> f32 {
    f32::from_bits((raw as u32) << 16)
}
fn f16_to_f32_host(raw: u64) -> f32 {
    // exact via oracle decode to f64 then cast (exact in f32 range? f16 max 65504 exact in f32; subnormals exact)
    match decode(F16, raw) {
        Val::Nan { .. } => f32::NAN,
        Val::Inf { sign } => {
            if sign {
                f32::NEG_INFINITY
            } else {
                f32::INFINITY
            }
        }
        Val::Fin { sign, sig, t } => {
            let m = (sig as f64) * f64::powi(2.0, t);
            (if sign { -m } else { m }) as f32
        }
    }
}

#[test]
fn widening_fma_vs_host_and_directed() {
    let mut rng = Rng(0xabcdef_01234567);
    for i in 0..120000 {
        let a = rng.next() & 0xffff;
        let b = rng.next() & 0xffff;
        let cbits = (rng.next() & 0xffff_ffff) as u32;
        let cbits = if i % 2 == 0 {
            (cbits & 0x807f_ffff) | (((rng.next() % 80) + 90) as u32) << 23
        } else {
            cbits
        };
        let c = f32::from_bits(cbits);
        // BF16 form, all four sign variants (RNE vs host)
        for (got, host, name) in [
            (
                fmadd_bf16_to_f32(b16(a), b16(b), b32(cbits as u64), 0),
                bf16_to_f32_host(a).mul_add(bf16_to_f32_host(b), c),
                "fmadd_bf16",
            ),
            (
                fmsub_bf16_to_f32(b16(a), b16(b), b32(cbits as u64), 0),
                bf16_to_f32_host(a).mul_add(bf16_to_f32_host(b), -c),
                "fmsub_bf16",
            ),
            (
                fnmadd_bf16_to_f32(b16(a), b16(b), b32(cbits as u64), 0),
                (-bf16_to_f32_host(a)).mul_add(bf16_to_f32_host(b), -c),
                "fnmadd_bf16",
            ),
            (
                fnmsub_bf16_to_f32(b16(a), b16(b), b32(cbits as u64), 0),
                (-bf16_to_f32_host(a)).mul_add(bf16_to_f32_host(b), c),
                "fnmsub_bf16",
            ),
            (
                fmadd_f16_to_f32(b16(a), b16(b), b32(cbits as u64), 0),
                f16_to_f32_host(a).mul_add(f16_to_f32_host(b), c),
                "fmadd_f16",
            ),
        ] {
            if host.is_nan() {
                assert_eq!(
                    got.0,
                    b32(0x7fc0_0000),
                    "{name} nan {a:#x} {b:#x} {cbits:#x}"
                );
            } else {
                assert_eq!(
                    got.0.to_u64(),
                    host.to_bits() as u64,
                    "{name} {a:#x} {b:#x} {cbits:#x}"
                );
            }
        }
    }
    // Directed specials / flags.
    let one_bf = b16(0x3f80);
    let inf_bf = b16(0x7f80);
    let zero_bf = b16(0x0000);
    let qnan32 = b32(0x7fc0_0000);
    // inf * 0 + qNaN: NV, canonical (RISC-V rule)
    assert_eq!(fmadd_bf16_to_f32(inf_bf, zero_bf, qnan32, 0), (qnan32, NV));
    // sNaN multiplicand
    assert_eq!(
        fmadd_bf16_to_f32(b16(0x7f81), one_bf, b32(0), 0),
        (qnan32, NV)
    );
    // exact: 1.5 * 2 + 0.25 = 3.25
    assert_eq!(
        fmadd_bf16_to_f32(b16(0x3fc0), b16(0x4000), b32(0x3e80_0000), 0),
        (b32(3.25f32.to_bits() as u64), 0)
    );
    // cancellation zero sign: 1*1 + (-1) = +0 (RNE), -0 (RDN)
    assert_eq!(
        fmadd_bf16_to_f32(one_bf, one_bf, b32(0xbf80_0000), 0),
        (b32(0), 0)
    );
    assert_eq!(
        fmadd_bf16_to_f32(one_bf, one_bf, b32(0xbf80_0000), 2),
        (b32(0x8000_0000), 0)
    );
    // overflow to inf / max-finite by mode
    let big_bf = b16(0x7f7f); // max bf16
    assert_eq!(
        fmadd_bf16_to_f32(big_bf, b16(0x4000), b32(0), 0),
        (b32(0x7f80_0000), OF | NX)
    );
    assert_eq!(
        fmadd_bf16_to_f32(big_bf, b16(0x4000), b32(0), 1),
        (b32(0x7f7f_ffff), OF | NX)
    );
    // FP16 widening exact product: 65504 * 1 + 0
    assert_eq!(
        fmadd_f16_to_f32(b16(0x7bff), b16(0x3c00), b32(0), 0),
        (b32(65504.0f32.to_bits() as u64), 0)
    );
    // Directed rounding modes on inexact FMA: 1 + 2^-24 (tie)
    // bf16 1 * 1 + f32 2^-24: RNE -> 1 (even), RMM -> 1+ulp, RUP -> 1+ulp, RTZ -> 1
    let tie_c = b32(0x3380_0000); // 2^-24
    assert_eq!(
        fmadd_bf16_to_f32(one_bf, one_bf, tie_c, 0),
        (b32(0x3f80_0000), NX)
    );
    assert_eq!(
        fmadd_bf16_to_f32(one_bf, one_bf, tie_c, 4),
        (b32(0x3f80_0001), NX)
    );
    assert_eq!(
        fmadd_bf16_to_f32(one_bf, one_bf, tie_c, 3),
        (b32(0x3f80_0001), NX)
    );
    assert_eq!(
        fmadd_bf16_to_f32(one_bf, one_bf, tie_c, 1),
        (b32(0x3f80_0000), NX)
    );
}

// ---------------- stochastic rounding ----------------

/// Exact discarded-fraction oracle via f64 (exact for BF16/FP32
/// sources into 8-bit/BF16 grids: all values and fractions are
/// dyadic with <= 32 significant bits in the cases exercised;
/// overflow/saturation handled by grid position).
fn oracle_stochastic(grid: &Grid, fmt: Fmt, v: Val, rbits: u32) -> (u64, u32) {
    match v {
        Val::Nan { snan } => (canonical_nan(fmt), if snan { NV } else { 0 }),
        Val::Inf { sign } => (((sign as u64) << 7) | max_finite_code(fmt), OF | NX),
        Val::Fin { sign, sig, t } => {
            if sig == 0 {
                return (0, 0); // +0 (FNUZ) / sign handled below
            }
            let mut floor_i = 0usize;
            for (i, &(_, s, tt)) in grid.pts.iter().enumerate() {
                if cmp_mag(s, tt, sig, t) != core::cmp::Ordering::Greater {
                    floor_i = i;
                } else {
                    break;
                }
            }
            let exact = cmp_mag(grid.pts[floor_i].1, grid.pts[floor_i].2, sig, t)
                == core::cmp::Ordering::Equal;
            if exact && grid.pts[floor_i].0.is_some() {
                let c = grid.pts[floor_i].0.unwrap();
                let sb = if fmt.kind == 3 && c == 0 {
                    0
                } else {
                    (sign as u64) << 7
                };
                return (sb | c, 0);
            }
            // fraction of ulp above floor (f64 exact here)
            let to_f64 = |s: u128, tt: i32| (s as f64) * f64::powi(2.0, tt);
            let x = to_f64(sig, t);
            let fl = to_f64(grid.pts[floor_i].1, grid.pts[floor_i].2);
            let ceil_i = (floor_i + 1).min(grid.pts.len() - 1);
            let ce = to_f64(grid.pts[ceil_i].1, grid.pts[ceil_i].2);
            let frac = if ce > fl { (x - fl) / (ce - fl) } else { 1.0 };
            let up = (rbits as f64) / 4294967296.0 < frac;
            let ci = if up { ceil_i } else { floor_i };
            match grid.pts[ci].0 {
                None => (((sign as u64) << 7) | max_finite_code(fmt), OF | NX),
                Some(c) => {
                    let mut flags = NX;
                    if cmp_mag(
                        grid.pts[ci].1,
                        grid.pts[ci].2,
                        grid.min_normal.0,
                        grid.min_normal.1,
                    ) == core::cmp::Ordering::Less
                    {
                        flags |= UF;
                    }
                    let sb = if fmt.kind == 3 && c == 0 {
                        0
                    } else {
                        (sign as u64) << 7
                    };
                    (sb | c, flags)
                }
            }
        }
    }
}

#[test]
fn stochastic_exhaustive_bf16_boundary_rbits() {
    let g_e4m3 = grid8(E4M3);
    let g_e5m2 = grid8(E5M2);
    let rbits_set = [
        0u32,
        1,
        0x3fff_ffff,
        0x4000_0000,
        0x7fff_ffff,
        0x8000_0000,
        0xffff_ffff,
    ];
    for raw in 0..65536u64 {
        let v = decode(BF16, raw);
        // -0 source: oracle_stochastic returns +0; implementation
        // keeps -0 for OCP formats. Handle separately.
        if raw == 0x8000 {
            for &rb in &rbits_set {
                assert_eq!(bf16_to_e4m3_ocp_stochastic_sat(b16(raw), rb), (b8(0x80), 0));
                assert_eq!(bf16_to_e5m2_ocp_stochastic_sat(b16(raw), rb), (b8(0x80), 0));
            }
            continue;
        }
        for &rb in &rbits_set {
            let (e, f) = oracle_stochastic(&g_e4m3, E4M3, v, rb);
            assert_eq!(
                bf16_to_e4m3_ocp_stochastic_sat(b16(raw), rb),
                (b8(e), f),
                "bf16->e4m3 stoch {raw:#x} rb{rb:#x}"
            );
            let (e, f) = oracle_stochastic(&g_e5m2, E5M2, v, rb);
            assert_eq!(
                bf16_to_e5m2_ocp_stochastic_sat(b16(raw), rb),
                (b8(e), f),
                "bf16->e5m2 stoch {raw:#x} rb{rb:#x}"
            );
        }
    }
}

#[test]
fn stochastic_thresholds_probability_and_f32() {
    // Exact threshold: value 1.25 in E4M3 grid (1.0, 1.125 ulp
    // 0.125): 1.03125 has frac 1/4. Round up iff rbits < 2^30.
    let x = b32(1.03125f32.to_bits() as u64);
    assert_eq!(
        f32_to_e4m3_ocp_stochastic_sat(x, (1 << 30) - 1),
        (b8(0x39), NX)
    ); // 1.125
    assert_eq!(f32_to_e4m3_ocp_stochastic_sat(x, 1 << 30), (b8(0x38), NX)); // 1.0
                                                                            // Probability count: frac 3/8 (1.046875), sweep rbits=i<<24.
    let y = b32(1.046875f32.to_bits() as u64);
    let mut ups = 0;
    for i in 0..256u32 {
        if f32_to_e4m3_ocp_stochastic_sat(y, i << 24).0 == b8(0x39) {
            ups += 1;
        }
    }
    assert_eq!(ups, 96); // exactly 3/8 of 256
                         // Subnormal target: E4M3 min subnormal 2^-9, value 2^-10
                         // has frac 1/2 between 0 and min subnormal.
    let z = b32(f32::powi(2.0, -10).to_bits() as u64);
    assert_eq!(
        f32_to_e4m3_ocp_stochastic_sat(z, 0x7fff_ffff),
        (b8(0x01), UF | NX)
    );
    assert_eq!(
        f32_to_e4m3_ocp_stochastic_sat(z, 0x8000_0000),
        (b8(0x00), UF | NX)
    );
    // Exact input never rounds, even rbits=0.
    assert_eq!(
        f32_to_e4m3_ocp_stochastic_sat(b32(0x3f80_0000), 0),
        (b8(0x38), 0)
    );
    // Satfinite: inf and huge saturate; NaN canonical.
    assert_eq!(
        f32_to_e4m3_ocp_stochastic_sat(b32(0x7f80_0000), 0),
        (b8(0x7e), OF | NX)
    );
    assert_eq!(
        f32_to_e5m2_ocp_stochastic_sat(b32(0xff80_0000), 0),
        (b8(0xfb), OF | NX)
    );
    assert_eq!(
        f32_to_e4m3_ocp_stochastic_sat(b32(0x7fc0_0000), 0),
        (b8(0x7f), 0)
    );
    assert_eq!(
        f32_to_bf16_stochastic_sat(b32(0x7f80_0000), 0),
        (b16(0x7f7f), OF | NX)
    );
    // BF16 stochastic threshold: 1 + 2^-9 is frac 1/4 of BF16 ulp 2^-7... ulp at 1.0 is 2^-7, 2^-9/2^-7=1/4.
    let w = b32((1.0f32 + f32::powi(2.0, -9)).to_bits() as u64);
    assert_eq!(
        f32_to_bf16_stochastic_sat(w, (1 << 30) - 1),
        (b16(0x3f81), NX)
    );
    assert_eq!(f32_to_bf16_stochastic_sat(w, 1 << 30), (b16(0x3f80), NX));
    // Random FP32 vs oracle (E4M3/E5M2/FNUZ).
    let g_e4m3 = grid8(E4M3);
    let g_e5m2 = grid8(E5M2);
    let g_e4m3f = grid8(E4M3F);
    let mut rng = Rng(0x1357_9bdf_2468_ace0);
    for i in 0..40000 {
        let raw = (rng.next() & 0xffff_ffff) as u32;
        let raw = if i % 2 == 0 {
            (raw & 0x807f_ffff) | (((rng.next() % 50) + 100) as u32) << 23
        } else {
            raw
        };
        if raw == 0x8000_0000 {
            continue; // -0 sign case covered directed
        }
        let rb = rng.next() as u32;
        let v = decode(F32F, raw as u64);
        let (e, f) = oracle_stochastic(&g_e4m3, E4M3, v, rb);
        assert_eq!(
            f32_to_e4m3_ocp_stochastic_sat(b32(raw as u64), rb),
            (b8(e), f),
            "f32 stoch e4m3 {raw:#x} rb{rb:#x}"
        );
        let (e, f) = oracle_stochastic(&g_e5m2, E5M2, v, rb);
        assert_eq!(
            f32_to_e5m2_ocp_stochastic_sat(b32(raw as u64), rb),
            (b8(e), f),
            "f32 stoch e5m2 {raw:#x} rb{rb:#x}"
        );
        let (e, f) = oracle_stochastic(&g_e4m3f, E4M3F, v, rb);
        // FNUZ -0 result is +0; oracle already yields +0 there.
        assert_eq!(
            f32_to_e4m3_fnuz_stochastic_sat(b32(raw as u64), rb),
            (b8(e), f),
            "f32 stoch fnuz {raw:#x} rb{rb:#x}"
        );
    }
    // Statistical unbiasedness with fixed-seed LCG rbits:
    // frac 3/8 value, 200k draws, mean within 5 sigma.
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut ups = 0u64;
    let n = 200_000u64;
    for _ in 0..n {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let rb = (state >> 32) as u32;
        if f32_to_e4m3_ocp_stochastic_sat(y, rb).0 == b8(0x39) {
            ups += 1;
        }
    }
    let expected = n as f64 * 0.375;
    let sigma = (n as f64 * 0.375 * 0.625).sqrt();
    assert!(
        (ups as f64 - expected).abs() < 5.0 * sigma,
        "stochastic mean {ups} vs {expected} (sigma {sigma})"
    );
}
