//! Tests for `ratchet_stdlib::posit` (posit<N, es>
//! decode/encode/add/sub/mul, quire fused dot-product
//! accumulation, `QuireAccCL`).
//!
//! Equivalence judges, two independent ones:
//! 1. Exact-rational oracle in this file: posit values
//!    and exact operation results are represented as
//!    signed 512-bit fixed-point integers (scale 2^260),
//!    and rounding is round-to-nearest-even on the
//!    infinite posit bit pattern generated from the
//!    exact magnitude (the posit-standard / SoftPosit
//!    definition; at regime boundaries this differs
//!    from nearest-value rounding, e.g. posit16
//!    minpos+minpos -> code 2), with saturation to
//!    maxpos and nonzero never rounding to zero. Exhaustive over all posit8 operand pairs
//!    (es=0 and es=1) for add/sub/mul; randomized and
//!    directed at posit16/32 and non-standard es.
//!    Decode/encode round-trip exhaustive at posit8/16.
//! 2. SoftPosit (BSD-3-Clause) golden vectors generated
//!    from the reference C library: directed
//!    cross-product plus deterministic randomized
//!    posit8/16/32 add/sub/mul, and quire dot-product
//!    sequences (quire8 raw accumulator + conversion,
//!    quire16/32 conversion; the SoftPosit build used
//!    for generation left quire16's low limb partially
//!    uninitialized at extremes, so quire16 raw bits are
//!    judged by the exact oracle instead).
//!
//! Quire exactness (including cancellation, NaR
//! stickiness, capacity wrap) and the `QuireAccCL`
//! component are checked against the exact oracle and
//! the pure helpers.

use ratchet::{bind, Bits, Caller, Sim};
use ratchet_stdlib::posit::{pure, QuireAccCL, QuireReq};
use std::cmp::Ordering;

// ---------- exact 512-bit fixed-point oracle ----------
// Value = integer * 2^-260, two's complement [u64; 8]
// little-endian limbs. Covers posit32 products exactly
// (max |value| < 2^242, min quantum 2^-240).

type Big = [u64; 8];
const SCALE: i32 = 260;

fn big_neg(a: Big) -> Big {
    let mut r = [0u64; 8];
    let mut carry = 1u128;
    for i in 0..8 {
        let v = (!a[i]) as u128 + carry;
        r[i] = v as u64;
        carry = v >> 64;
    }
    r
}

fn big_add(a: Big, b: Big) -> Big {
    let mut r = [0u64; 8];
    let mut carry = 0u128;
    for i in 0..8 {
        let v = a[i] as u128 + b[i] as u128 + carry;
        r[i] = v as u64;
        carry = v >> 64;
    }
    r
}

fn big_is_zero(a: &Big) -> bool {
    a.iter().all(|&x| x == 0)
}

fn big_sign(a: &Big) -> i32 {
    if big_is_zero(a) {
        0
    } else if a[7] >> 63 != 0 {
        -1
    } else {
        1
    }
}

fn big_cmp(a: &Big, b: &Big) -> Ordering {
    let (sa, sb) = (big_sign(a), big_sign(b));
    if sa != sb {
        return sa.cmp(&sb);
    }
    if sa == 0 {
        return Ordering::Equal;
    }
    let (ma, mb) = if sa < 0 {
        (big_neg(*a), big_neg(*b))
    } else {
        (*a, *b)
    };
    for i in (0..8).rev() {
        if ma[i] != mb[i] {
            return if sa > 0 {
                ma[i].cmp(&mb[i])
            } else {
                mb[i].cmp(&ma[i])
            };
        }
    }
    Ordering::Equal
}

/// Exact fixed-point value of `(-1)^neg * sig * 2^exp`.
fn big_from(neg: bool, sig: u128, exp: i32) -> Big {
    assert!(sig != 0);
    let shift = exp + SCALE;
    assert!(shift >= 0 && shift < 512);
    let shift = shift as usize;
    let mut r = [0u64; 8];
    let lo = sig as u64;
    let hi = (sig >> 64) as u64;
    let limb = shift / 64;
    let off = shift % 64;
    let put = |r: &mut Big, idx: usize, v: u64| {
        if idx < 8 {
            r[idx] |= v;
        }
    };
    put(&mut r, limb, lo << off);
    if off != 0 {
        put(&mut r, limb + 1, lo >> (64 - off));
    }
    put(&mut r, limb + 1, hi << off);
    if off != 0 {
        put(&mut r, limb + 2, hi >> (64 - off));
    }
    if neg {
        big_neg(r)
    } else {
        r
    }
}

/// Independent posit decode for the oracle (bit-string
/// style, deliberately unlike the implementation):
/// returns None for NaR, else the exact fixed-point value.
fn oracle_value<const N: usize>(code: u64, es: u32) -> Option<Big> {
    let mask = (1u64 << N) - 1;
    let code = code & mask;
    if code == 1u64 << (N - 1) {
        return None;
    }
    if code == 0 {
        return Some([0; 8]);
    }
    let neg = code >> (N - 1) & 1 != 0;
    let mag = if neg {
        code.wrapping_neg() & mask
    } else {
        code
    };
    // Bits below the sign, most significant first.
    let bits: Vec<u32> = (0..N - 1)
        .map(|i| ((mag >> (N - 2 - i)) & 1) as u32)
        .collect();
    let r = bits[0];
    let mut run = 0usize;
    while run < bits.len() && bits[run] == r {
        run += 1;
    }
    let k: i32 = if r == 1 {
        run as i32 - 1
    } else {
        -(run as i32)
    };
    let rest = &bits[usize::min(run + 1, bits.len())..];
    let mut e: i32 = 0;
    for i in 0..es as usize {
        e <<= 1;
        if i < rest.len() {
            e |= rest[i] as i32;
        }
    }
    let frac_bits = rest.len().saturating_sub(es as usize);
    let mut frac: u64 = 0;
    for i in 0..frac_bits {
        frac = (frac << 1) | rest[es as usize + i] as u64;
    }
    let sig = (1u128 << frac_bits) | frac as u128;
    let exp = k * (1i32 << es) + e - frac_bits as i32;
    Some(big_from(neg, sig, exp))
}

/// Round an exact value to a posit<N, es> code by
/// round-to-nearest-even on the infinite posit bit
/// pattern (the posit-standard / SoftPosit definition;
/// not nearest-value rounding at regime boundaries).
/// Pattern bits are generated from the exact fixed-point
/// magnitude: regime from the binade, exponent bits, then
/// fraction bits below the magnitude's msb.
fn oracle_round<const N: usize>(exact: &Big, es: u32) -> u64 {
    if big_is_zero(exact) {
        return 0;
    }
    let neg = big_sign(exact) < 0;
    let mag = if neg { big_neg(*exact) } else { *exact };
    // msb position of the magnitude integer.
    let mut m = 511i32;
    while m > 0 && (mag[(m / 64) as usize] >> ((m % 64) as u32)) & 1 == 0 {
        m -= 1;
    }
    let big_e = m - SCALE;
    let k = big_e.div_euclid(1i32 << es);
    let e = big_e.rem_euclid(1i32 << es);
    let pattern_bit = |p: i32| -> bool {
        if p == 0 {
            return false;
        }
        let regime_len = if k >= 0 { k + 2 } else { -k + 1 };
        if p < 1 + regime_len {
            if k >= 0 {
                p <= k + 1
            } else {
                p == -k + 1
            }
        } else if p < 1 + regime_len + es as i32 {
            let idx = p - 1 - regime_len;
            (e >> (es as i32 - 1 - idx)) & 1 != 0
        } else {
            let fidx = p - 1 - regime_len - es as i32;
            let sbit = m - 1 - fidx;
            sbit >= 0 && (mag[(sbit / 64) as usize] >> ((sbit % 64) as u32)) & 1 != 0
        }
    };
    let n = N as i32;
    let mut code = 0u64;
    for p in 0..n {
        if pattern_bit(p) {
            code |= 1u64 << ((n - 1 - p) as u32);
        }
    }
    let guard = pattern_bit(n);
    let mut sticky = false;
    let mut q = n + 1;
    while q < n + 600 && !sticky {
        if pattern_bit(q) {
            sticky = true;
        }
        q += 1;
    }
    if guard && (sticky || code & 1 != 0) {
        code += 1;
    }
    let mask = (1u64 << N) - 1;
    let maxpos = mask >> 1;
    if code > maxpos {
        code = maxpos;
    }
    if code == 0 {
        code = 1;
    }
    if neg {
        code = code.wrapping_neg() & mask;
    }
    code
}

fn oracle_binop<const N: usize>(a: u64, b: u64, es: u32, op: char) -> u64 {
    let va = oracle_value::<N>(a, es);
    let vb = oracle_value::<N>(b, es);
    let (va, vb) = match (va, vb) {
        (Some(x), Some(y)) => (x, y),
        _ => return 1u64 << (N - 1),
    };
    let exact = match op {
        '+' => big_add(va, vb),
        '-' => big_add(va, big_neg(vb)),
        '*' => {
            // Exact product via decode of operands is not
            // available from fixed-point alone; use the
            // implementation-independent path: extract
            // (neg, sig, exp) by oracle decode below.
            let (na, sa, ea) = oracle_decode::<N>(a, es).unwrap();
            let (nb, sb, eb) = oracle_decode::<N>(b, es).unwrap();
            if sa == 0 || sb == 0 {
                [0; 8]
            } else {
                big_from(na != nb, sa * sb, ea + eb)
            }
        }
        _ => unreachable!(),
    };
    oracle_round::<N>(&exact, es)
}

/// (neg, sig, exp) for finite codes; None for NaR.
/// Zero is (false, 0, 0).
fn oracle_decode<const N: usize>(code: u64, es: u32) -> Option<(bool, u128, i32)> {
    let mask = (1u64 << N) - 1;
    let code = code & mask;
    if code == 1u64 << (N - 1) {
        return None;
    }
    if code == 0 {
        return Some((false, 0, 0));
    }
    let neg = code >> (N - 1) & 1 != 0;
    let mag = if neg {
        code.wrapping_neg() & mask
    } else {
        code
    };
    let bits: Vec<u32> = (0..N - 1)
        .map(|i| ((mag >> (N - 2 - i)) & 1) as u32)
        .collect();
    let r = bits[0];
    let mut run = 0usize;
    while run < bits.len() && bits[run] == r {
        run += 1;
    }
    let k: i32 = if r == 1 {
        run as i32 - 1
    } else {
        -(run as i32)
    };
    let rest = &bits[usize::min(run + 1, bits.len())..];
    let mut e: i32 = 0;
    for i in 0..es as usize {
        e <<= 1;
        if i < rest.len() {
            e |= rest[i] as i32;
        }
    }
    let frac_bits = rest.len().saturating_sub(es as usize);
    let mut frac: u128 = 0;
    for i in 0..frac_bits {
        frac = (frac << 1) | rest[es as usize + i] as u128;
    }
    let sig = (1u128 << frac_bits) | frac;
    Some((neg, sig, k * (1i32 << es) + e - frac_bits as i32))
}

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 11
    }
}

fn check_binop<const N: usize>(a: u64, b: u64, es: u32) {
    let ba = Bits::<N>::from_u64(a);
    let bb = Bits::<N>::from_u64(b);
    assert_eq!(
        pure::posit_add::<N>(ba, bb, es).to_u64(),
        oracle_binop::<N>(a, b, es, '+'),
        "add N={N} es={es} a={a:#x} b={b:#x}"
    );
    assert_eq!(
        pure::posit_sub::<N>(ba, bb, es).to_u64(),
        oracle_binop::<N>(a, b, es, '-'),
        "sub N={N} es={es} a={a:#x} b={b:#x}"
    );
    assert_eq!(
        pure::posit_mul::<N>(ba, bb, es).to_u64(),
        oracle_binop::<N>(a, b, es, '*'),
        "mul N={N} es={es} a={a:#x} b={b:#x}"
    );
}

#[test]
fn posit8_exhaustive_es0_es1() {
    for es in [0u32, 1] {
        for a in 0..256u64 {
            for b in 0..256u64 {
                check_binop::<8>(a, b, es);
            }
        }
    }
}

#[test]
fn decode_encode_round_trip_exhaustive() {
    for code in 0..256u64 {
        for es in [0u32, 1, 2] {
            let d = pure::posit_decode::<8>(Bits::<8>::from_u64(code), es);
            if d.3 {
                assert_eq!(code, 0x80);
            } else if d.4 {
                assert_eq!(code, 0);
            } else {
                assert_eq!(
                    pure::posit_encode::<8>(d.0, d.1, d.2, es).to_u64(),
                    code,
                    "code={code:#x} es={es}"
                );
                // Decode agrees with oracle decode.
                let o = oracle_decode::<8>(code, es).unwrap();
                assert_eq!((d.0, d.1 as u128, d.2), o);
            }
        }
    }
    for code in 0..65536u64 {
        for es in [1u32, 2] {
            let d = pure::posit_decode::<16>(Bits::<16>::from_u64(code), es);
            if !d.3 && !d.4 {
                assert_eq!(
                    pure::posit_encode::<16>(d.0, d.1, d.2, es).to_u64(),
                    code,
                    "code={code:#x} es={es}"
                );
            }
        }
    }
}

#[test]
fn posit16_32_random_and_directed() {
    let mut rng = Lcg(0x90517);
    for _ in 0..30_000 {
        check_binop::<16>(rng.next() & 0xffff, rng.next() & 0xffff, 1);
    }
    for _ in 0..10_000 {
        check_binop::<16>(rng.next() & 0xffff, rng.next() & 0xffff, 0);
        check_binop::<16>(rng.next() & 0xffff, rng.next() & 0xffff, 3);
    }
    for _ in 0..30_000 {
        check_binop::<32>(rng.next() & 0xffff_ffff, rng.next() & 0xffff_ffff, 2);
    }
    for _ in 0..5_000 {
        check_binop::<32>(rng.next() & 0xffff_ffff, rng.next() & 0xffff_ffff, 0);
    }
    // Non-standard es=4 at posit8 (posit32/es4 values
    // exceed the oracle's fixed-point scale; the
    // implementation itself is es-generic).
    for _ in 0..5_000 {
        check_binop::<8>(rng.next() & 0xff, rng.next() & 0xff, 4);
    }
    // Directed extremes cross-product.
    let d32 = [
        0u64,
        1,
        2,
        0x4000_0000,
        0x7fff_ffff,
        0x8000_0000,
        0x8000_0001,
        0xffff_ffff,
        0xc000_0000,
        0x3fff_ffff,
    ];
    for &a in &d32 {
        for &b in &d32 {
            check_binop::<32>(a, b, 2);
        }
    }
}

#[test]
fn posit_contract_corners() {
    // 1.0 codes and arithmetic identities.
    assert_eq!(
        pure::posit8_add(Bits::from_u64(0x40), Bits::from_u64(0x40)).to_u64(),
        0x60
    );
    assert_eq!(
        pure::posit16_add(Bits::from_u64(0x4000), Bits::from_u64(0x4000)).to_u64(),
        0x5000
    );
    assert_eq!(
        pure::posit32_add(Bits::from_u64(0x4000_0000), Bits::from_u64(0x4000_0000)).to_u64(),
        0x4800_0000
    );
    // Saturation, never NaR/inf; underflow to minpos.
    assert_eq!(
        pure::posit8_add(Bits::from_u64(0x7f), Bits::from_u64(0x7f)).to_u64(),
        0x7f
    );
    assert_eq!(
        pure::posit8_mul(Bits::from_u64(0x01), Bits::from_u64(0x01)).to_u64(),
        0x01
    );
    assert_eq!(
        pure::posit8_mul(Bits::from_u64(0xff), Bits::from_u64(0x01)).to_u64(),
        0xff
    );
    // NaR propagates; neg(NaR) = NaR; exact cancellation = 0.
    assert_eq!(
        pure::posit8_add(Bits::from_u64(0x80), Bits::from_u64(0x40)).to_u64(),
        0x80
    );
    assert_eq!(pure::posit_neg::<8>(Bits::from_u64(0x80)).to_u64(), 0x80);
    assert_eq!(
        pure::posit8_add(Bits::from_u64(0x40), Bits::from_u64(0xc0)).to_u64(),
        0
    );
    assert!(pure::posit_is_nar::<8>(Bits::from_u64(0x80)));
    assert!(pure::posit_is_zero::<8>(Bits::from_u64(0)));
    assert_eq!(pure::posit_maxpos::<32>().to_u64(), 0x7fff_ffff);
    assert_eq!(pure::posit_minpos::<32>().to_u64(), 1);
    assert_eq!(pure::quire_point::<8>(0), 12);
    assert_eq!(pure::quire_point::<16>(1), 56);
    assert_eq!(pure::quire_point::<32>(2), 240);
}

#[test]
fn quire_exact_accumulation() {
    // posit8 quire vs exact oracle over random sequences,
    // including raw accumulator bits.
    let mut rng = Lcg(0x9017e);
    for _ in 0..2_000 {
        let mut q = Bits::<32>::ZERO;
        let mut exact = [0u64; 8]; // scale 2^260
        let mut nar = false;
        for _ in 0..16 {
            let a = rng.next() & 0xff;
            let b = rng.next() & 0xff;
            let sub = rng.next() & 1 != 0;
            q = if sub {
                pure::quire8_fdp_sub(q, Bits::from_u64(a), Bits::from_u64(b))
            } else {
                pure::quire8_fdp_add(q, Bits::from_u64(a), Bits::from_u64(b))
            };
            match (oracle_decode::<8>(a, 0), oracle_decode::<8>(b, 0)) {
                (Some((na, sa, ea)), Some((nb, sb, eb))) => {
                    if !nar && sa != 0 && sb != 0 {
                        let p = big_from((na != nb) != sub, sa * sb, ea + eb);
                        exact = big_add(exact, p);
                    }
                }
                _ => nar = true,
            }
        }
        if nar {
            assert!(pure::quire_is_nar::<32>(q));
            assert_eq!(pure::quire8_to_posit8(q).to_u64(), 0x80);
        } else {
            // Raw quire integer = exact * 2^(12-260):
            // compare by shifting exact down.
            let expect_q = {
                // exact is multiple of 2^(260-12) quantum
                let mut limbs = [0u64; 8];
                let shift = SCALE - 12;
                for i in 0..8 {
                    let src = i + (shift as usize) / 64;
                    if src < 8 {
                        limbs[i] = exact[src] >> ((shift as usize) % 64);
                        if (shift as usize) % 64 != 0 && src + 1 < 8 {
                            limbs[i] |= exact[src + 1] << (64 - (shift as usize) % 64);
                        }
                    }
                }
                // Sign-extend from bit 511.
                if exact[7] >> 63 != 0 {
                    for i in 1..8 {
                        limbs[i] = u64::MAX;
                    }
                }
                limbs[0] as u32
            };
            assert_eq!(q.to_u64() as u32, expect_q);
            assert_eq!(
                pure::quire8_to_posit8(q).to_u64(),
                oracle_round::<8>(&exact, 0)
            );
        }
    }
}

#[test]
fn quire32_exact_and_cancellation() {
    // Sum of products that cancel exactly to a small
    // residual: the quire keeps every bit.
    let mut rng = Lcg(0xca9ce1);
    for _ in 0..500 {
        let mut q = Bits::<512>::ZERO;
        let mut exact = [0u64; 8];
        let mut terms = Vec::new();
        for _ in 0..24 {
            // Keep magnitudes moderate so the exact sum
            // stays inside quire capacity.
            let a = (rng.next() & 0xffff_ffff) % 0x6000_0000;
            let b = (rng.next() & 0xffff_ffff) % 0x6000_0000;
            terms.push((a, b));
            q = pure::quire32_fdp_add(q, Bits::from_u64(a), Bits::from_u64(b));
            let (na, sa, ea) = oracle_decode::<32>(a, 2).unwrap();
            let (nb, sb, eb) = oracle_decode::<32>(b, 2).unwrap();
            if sa != 0 && sb != 0 {
                exact = big_add(exact, big_from(na != nb, sa * sb, ea + eb));
            }
        }
        assert_eq!(
            pure::quire32_to_posit32(q).to_u64(),
            oracle_round::<32>(&exact, 2)
        );
        // Subtract every term back: exact zero.
        for (a, b) in terms {
            q = pure::quire32_fdp_sub(q, Bits::from_u64(a), Bits::from_u64(b));
        }
        assert!(q.is_zero());
        assert_eq!(pure::quire32_to_posit32(q).to_u64(), 0);
    }
    // posit_to_quire / quire_to_posit round trip.
    for _ in 0..5_000 {
        let code = rng.next() & 0xffff_ffff;
        let q = pure::posit_to_quire::<32, 512>(Bits::<32>::from_u64(code), 2);
        assert_eq!(pure::quire32_to_posit32(q).to_u64(), code);
    }
    // NaR quire is sticky until cleared (pure form: a
    // fresh zero quire).
    let q = pure::quire32_fdp_add(
        Bits::<512>::ZERO,
        Bits::from_u64(0x8000_0000),
        Bits::from_u64(0x4000_0000),
    );
    assert!(pure::quire_is_nar::<512>(q));
    let q = pure::quire32_fdp_add(q, Bits::from_u64(0x4000_0000), Bits::from_u64(0x4000_0000));
    assert!(pure::quire_is_nar::<512>(q));
    assert_eq!(pure::quire32_to_posit32(q).to_u64(), 0x8000_0000);
}

#[test]
fn quire_capacity_wrap_documented() {
    // quire8: maxpos^2 = 2^12, quire integer step 2^24.
    // 128 accumulations reach 2^31, the NaR pattern bit;
    // the wrap is modulo 2^32 (documented contract).
    let mut q = Bits::<32>::ZERO;
    for _ in 0..127 {
        q = pure::quire8_fdp_add(q, Bits::from_u64(0x7f), Bits::from_u64(0x7f));
    }
    assert_eq!(q.to_u64(), 127u64 << 24);
    assert_eq!(pure::quire8_to_posit8(q).to_u64(), 0x7f);
}

#[test]
fn softposit_golden_vectors() {
    for &(a, b, add, sub, mul) in SP8 {
        assert_eq!(
            pure::posit8_add(Bits::from_u64(a as u64), Bits::from_u64(b as u64)).to_u64(),
            add as u64,
            "p8 add {a:#x} {b:#x}"
        );
        assert_eq!(
            pure::posit8_sub(Bits::from_u64(a as u64), Bits::from_u64(b as u64)).to_u64(),
            sub as u64,
            "p8 sub {a:#x} {b:#x}"
        );
        assert_eq!(
            pure::posit8_mul(Bits::from_u64(a as u64), Bits::from_u64(b as u64)).to_u64(),
            mul as u64,
            "p8 mul {a:#x} {b:#x}"
        );
    }
    for &(a, b, add, sub, mul) in SP16 {
        assert_eq!(
            pure::posit16_add(Bits::from_u64(a as u64), Bits::from_u64(b as u64)).to_u64(),
            add as u64,
            "p16 add {a:#x} {b:#x}"
        );
        assert_eq!(
            pure::posit16_sub(Bits::from_u64(a as u64), Bits::from_u64(b as u64)).to_u64(),
            sub as u64,
            "p16 sub {a:#x} {b:#x}"
        );
        assert_eq!(
            pure::posit16_mul(Bits::from_u64(a as u64), Bits::from_u64(b as u64)).to_u64(),
            mul as u64,
            "p16 mul {a:#x} {b:#x}"
        );
    }
    for &(a, b, add, sub, mul) in SP32 {
        assert_eq!(
            pure::posit32_add(Bits::from_u64(a as u64), Bits::from_u64(b as u64)).to_u64(),
            add as u64,
            "p32 add {a:#x} {b:#x}"
        );
        assert_eq!(
            pure::posit32_sub(Bits::from_u64(a as u64), Bits::from_u64(b as u64)).to_u64(),
            sub as u64,
            "p32 sub {a:#x} {b:#x}"
        );
        assert_eq!(
            pure::posit32_mul(Bits::from_u64(a as u64), Bits::from_u64(b as u64)).to_u64(),
            mul as u64,
            "p32 mul {a:#x} {b:#x}"
        );
    }
    for &(terms, raw, conv) in SPQ8 {
        let mut q = Bits::<32>::ZERO;
        for &(a, b, sub) in terms {
            q = if sub {
                pure::quire8_fdp_sub(q, Bits::from_u64(a as u64), Bits::from_u64(b as u64))
            } else {
                pure::quire8_fdp_add(q, Bits::from_u64(a as u64), Bits::from_u64(b as u64))
            };
        }
        assert_eq!(q.to_u64() as u32, raw, "q8 raw {terms:?}");
        assert_eq!(pure::quire8_to_posit8(q).to_u64(), conv as u64);
    }
    for &(terms, conv) in SPQ16 {
        let mut q = Bits::<128>::ZERO;
        for &(a, b, sub) in terms {
            q = if sub {
                pure::quire16_fdp_sub(q, Bits::from_u64(a as u64), Bits::from_u64(b as u64))
            } else {
                pure::quire16_fdp_add(q, Bits::from_u64(a as u64), Bits::from_u64(b as u64))
            };
        }
        assert_eq!(
            pure::quire16_to_posit16(q).to_u64(),
            conv as u64,
            "q16 {terms:?}"
        );
    }
    for &(terms, conv) in SPQ32 {
        let mut q = Bits::<512>::ZERO;
        for &(a, b, sub) in terms {
            q = if sub {
                pure::quire32_fdp_sub(q, Bits::from_u64(a as u64), Bits::from_u64(b as u64))
            } else {
                pure::quire32_fdp_add(q, Bits::from_u64(a as u64), Bits::from_u64(b as u64))
            };
        }
        assert_eq!(
            pure::quire32_to_posit32(q).to_u64(),
            conv as u64,
            "q32 {terms:?}"
        );
    }
}

// ---------- QuireAccCL component ----------

struct QuireH {
    sim: Sim,
    issue: Caller<QuireReq<16>, ()>,
    quire: Caller<(), Bits<128>>,
    value: Caller<(), Bits<16>>,
    is_nar: Caller<(), bool>,
}

impl QuireH {
    fn new(seed: Option<u64>) -> Self {
        let mut sim = Sim::new();
        if let Some(s) = seed {
            sim.set_sched_seed(s);
        }
        let dut = sim.add(QuireAccCL::<16, 128>::construct(1));
        let mut h = QuireH {
            sim,
            issue: Caller::unbound(),
            quire: Caller::unbound(),
            value: Caller::unbound(),
            is_nar: Caller::unbound(),
        };
        bind(&mut h.issue, &dut, QuireAccCL::issue_ref());
        bind(&mut h.quire, &dut, QuireAccCL::quire_ref());
        bind(&mut h.value, &dut, QuireAccCL::value_ref());
        bind(&mut h.is_nar, &dut, QuireAccCL::is_nar_ref());
        h.sim.declare_external(&h.issue);
        h.sim.declare_external(&h.quire);
        h.sim.declare_external(&h.value);
        h.sim.declare_external(&h.is_nar);
        h.sim.elaborate().expect("elaborate");
        h
    }

    /// One cycle: observe state, then optionally issue.
    fn cycle(&mut self, req: Option<QuireReq<16>>) -> (Bits<128>, Bits<16>, bool) {
        let (quire, value, is_nar, issue) = (
            &mut self.quire,
            &mut self.value,
            &mut self.is_nar,
            &mut self.issue,
        );
        let mut obs = None;
        self.sim.tick_with(|| {
            obs = Some((
                quire.try_call(()).unwrap(),
                value.try_call(()).unwrap(),
                is_nar.try_call(()).unwrap(),
            ));
            if let Some(r) = req {
                assert!(issue.try_call(r).is_some(), "issue always ready");
            }
        });
        obs.unwrap()
    }
}

#[test]
fn quire_acc_cl_matches_pure() {
    for seed in [None, Some(3), Some(42)] {
        let mut h = QuireH::new(seed);
        let mut rng = Lcg(0xacc);
        let mut q = Bits::<128>::ZERO;
        // Back-to-back accumulation, bit-compared to pure.
        for i in 0..64 {
            let a = (rng.next() & 0xffff) % 0x7000;
            let b = (rng.next() & 0xffff) % 0x7000;
            let sub = rng.next() & 1 != 0;
            let (obs_q, obs_v, obs_nar) = h.cycle(Some(QuireReq {
                a: Bits::from_u64(a),
                b: Bits::from_u64(b),
                sub,
                clear: false,
            }));
            assert_eq!(obs_q, q, "cycle {i} seed {seed:?}");
            assert_eq!(obs_v, pure::quire16_to_posit16(q));
            assert_eq!(obs_nar, pure::quire_is_nar::<128>(q));
            q = if sub {
                pure::quire16_fdp_sub(q, Bits::from_u64(a), Bits::from_u64(b))
            } else {
                pure::quire16_fdp_add(q, Bits::from_u64(a), Bits::from_u64(b))
            };
        }
        // Idle cycle holds state.
        let (obs_q, _, _) = h.cycle(None);
        assert_eq!(obs_q, q);
        // NaR issue sticks; clear recovers.
        h.cycle(Some(QuireReq {
            a: Bits::from_u64(0x8000),
            b: Bits::from_u64(0x4000),
            sub: false,
            clear: false,
        }));
        let (_, obs_v, obs_nar) = h.cycle(Some(QuireReq {
            a: Bits::from_u64(0x4000),
            b: Bits::from_u64(0x4000),
            sub: false,
            clear: false,
        }));
        assert!(obs_nar);
        assert_eq!(obs_v.to_u64(), 0x8000);
        h.cycle(Some(QuireReq {
            a: Bits::ZERO,
            b: Bits::ZERO,
            sub: false,
            clear: true,
        }));
        let (obs_q, obs_v, obs_nar) = h.cycle(None);
        assert!(obs_q.is_zero() && !obs_nar);
        assert_eq!(obs_v.to_u64(), 0);
    }
}

// SoftPosit (BSD-3-Clause) golden vectors; see file
// header. Generated from the reference C library with a
// deterministic operand stream.
#[rustfmt::skip]
pub static SP8: &[(u8,u8,u8,u8,u8)] = &[
(0,0,0,0,0),(0,1,1,255,0),(0,2,2,254,0),(0,8,8,248,0),(0,16,16,240,0),(0,32,32,224,0),
(0,56,56,200,0),(0,63,63,193,0),(0,64,64,192,0),(0,65,65,191,0),(0,72,72,184,0),(0,80,80,176,0),
(0,96,96,160,0),(0,112,112,144,0),(0,120,120,136,0),(0,126,126,130,0),(0,127,127,129,0),(0,128,128,128,128),
(0,129,129,127,0),(0,192,192,64,0),(0,255,255,1,0),(0,191,191,65,0),(0,159,159,97,0),(1,0,1,1,0),
(1,1,2,0,1),(1,2,3,255,1),(1,8,9,249,1),(1,16,17,241,1),(1,32,33,225,1),(1,56,57,201,1),
(1,63,64,194,1),(1,64,64,193,1),(1,65,66,192,1),(1,72,72,184,1),(1,80,80,176,2),(1,96,96,160,2),
(1,112,112,144,4),(1,120,120,136,8),(1,126,126,130,32),(1,127,127,129,64),(1,128,128,128,128),(1,129,129,127,192),
(1,192,193,64,255),(1,255,0,2,255),(1,191,192,66,255),(1,159,159,97,254),(2,0,2,2,0),(2,1,3,1,1),
(2,2,4,0,1),(2,8,10,250,1),(2,16,18,242,1),(2,32,34,226,1),(2,56,58,202,2),(2,63,64,195,2),
(2,64,65,194,2),(2,65,66,192,2),(2,72,73,185,2),(2,80,81,177,3),(2,96,96,161,4),(2,112,112,144,8),
(2,120,120,136,16),(2,126,126,130,64),(2,127,127,129,96),(2,128,128,128,128),(2,129,129,127,160),(2,192,194,65,254),
(2,255,1,3,255),(2,191,192,66,254),(2,159,159,97,252),(8,0,8,8,0),(8,1,9,7,1),(8,2,10,6,1),
(8,8,16,0,1),(8,16,24,248,2),(8,32,40,232,4),(8,56,64,208,7),(8,63,68,201,8),(8,64,68,200,8),
(8,65,69,198,8),(8,72,76,188,10),(8,80,84,180,12),(8,96,97,164,16),(8,112,112,145,32),(8,120,120,136,64),
(8,126,126,130,112),(8,127,127,129,120),(8,128,128,128,128),(8,129,129,127,136),(8,192,200,68,248),(8,255,7,9,255),
(8,191,198,69,248),(8,159,160,98,239),(16,0,16,16,0),(16,1,17,15,1),(16,2,18,14,1),(16,8,24,8,2),
(16,16,32,0,4),(16,32,48,240,8),(16,56,68,216,14),(16,63,72,209,16),(16,64,72,208,16),(16,65,73,206,16),
(16,72,80,192,20),(16,80,88,184,24),(16,96,98,168,32),(16,112,112,146,64),(16,120,120,136,96),(16,126,126,130,120),
(16,127,127,129,124),(16,128,128,128,128),(16,129,129,127,132),(16,192,208,72,240),(16,255,15,17,255),(16,191,206,73,240),
(16,159,164,99,222),(32,0,32,32,0),(32,1,33,31,1),(32,2,34,30,1),(32,8,40,24,4),(32,16,48,16,8),
(32,32,64,0,16),(32,56,76,232,28),(32,63,80,225,32),(32,64,80,224,32),(32,65,81,222,33),(32,72,88,208,40),
(32,80,96,192,48),(32,96,100,176,64),(32,112,113,148,96),(32,120,120,137,112),(32,126,126,130,124),(32,127,127,129,126),
(32,128,128,128,128),(32,129,129,127,130),(32,192,224,80,224),(32,255,31,33,255),(32,191,222,81,223),(32,159,172,101,190),
(56,0,56,56,0),(56,1,57,55,1),(56,2,58,54,2),(56,8,64,48,7),(56,16,68,40,14),(56,32,76,24,28),
(56,56,88,0,49),(56,63,92,249,55),(56,64,92,248,56),(56,65,93,246,58),(56,72,97,232,67),(56,80,99,216,74),
(56,96,103,188,88),(56,112,114,151,108),(56,120,120,138,118),(56,126,126,130,126),(56,127,127,129,127),(56,128,128,128,128),
(56,129,129,127,129),(56,192,248,92,200),(56,255,55,57,255),(56,191,246,93,198),(56,159,184,104,164),(63,0,63,63,0),
(63,1,64,62,1),(63,2,64,61,2),(63,8,68,55,8),(63,16,72,47,16),(63,32,80,31,32),(63,56,92,7,55),
(63,63,95,0,62),(63,64,96,255,63),(63,65,96,253,64),(63,72,98,239,71),(63,80,100,223,79),(63,96,104,192,95),
(63,112,114,152,112),(63,120,120,138,120),(63,126,126,130,126),(63,127,127,129,127),(63,128,128,128,128),(63,129,129,127,129),
(63,192,255,96,193),(63,255,62,64,255),(63,191,253,96,192),(63,159,188,105,159),(64,0,64,64,0),(64,1,64,63,1),
(64,2,65,62,2),(64,8,68,56,8),(64,16,72,48,16),(64,32,80,32,32),(64,56,92,8,56),(64,63,96,1,63),
(64,64,96,0,64),(64,65,96,254,65),(64,72,98,240,72),(64,80,100,224,80),(64,96,104,192,96),(64,112,114,152,112),
(64,120,120,138,120),(64,126,126,130,126),(64,127,127,129,127),(64,128,128,128,128),(64,129,129,127,129),(64,192,0,96,192),
(64,255,63,64,255),(64,191,254,96,191),(64,159,188,105,159),(65,0,65,65,0),(65,1,66,64,1),(65,2,66,64,2),
(65,8,69,58,8),(65,16,73,50,16),(65,32,81,34,33),(65,56,93,10,58),(65,63,96,3,64),(65,64,96,2,65),
(65,65,96,0,66),(65,72,98,242,73),(65,80,100,226,82),(65,96,104,194,96),(65,112,114,152,112),(65,120,121,138,120),
(65,126,126,130,126),(65,127,127,129,127),(65,128,128,128,128),(65,129,129,127,129),(65,192,2,96,191),(65,255,64,66,255),
(65,191,0,96,190),(65,159,189,105,158),(72,0,72,72,0),(72,1,72,72,1),(72,2,73,71,2),(72,8,76,68,10),
(72,16,80,64,20),(72,32,88,48,40),(72,56,97,24,67),(72,63,98,17,71),(72,64,98,16,72),(72,65,98,14,73),
(72,72,100,0,82),(72,80,102,240,92),(72,96,106,208,100),(72,112,114,154,114),(72,120,121,138,121),(72,126,126,130,126),
(72,127,127,129,127),(72,128,128,128,128),(72,129,129,127,129),(72,192,16,98,184),(72,255,72,72,255),(72,191,14,98,183),
(72,159,200,107,155),(80,0,80,80,0),(80,1,80,80,2),(80,2,81,79,3),(80,8,84,76,12),(80,16,88,72,24),
(80,32,96,64,48),(80,56,99,40,74),(80,63,100,33,79),(80,64,100,32,80),(80,65,100,30,82),(80,72,102,16,92),
(80,80,104,0,98),(80,96,108,224,104),(80,112,115,156,116),(80,120,121,139,122),(80,126,126,130,126),(80,127,127,129,127),
(80,128,128,128,128),(80,129,129,127,129),(80,192,32,100,176),(80,255,80,80,254),(80,191,30,100,174),(80,159,216,109,150),
(96,0,96,96,0),(96,1,96,96,2),(96,2,96,95,4),(96,8,97,92,16),(96,16,98,88,32),(96,32,100,80,64),
(96,56,103,68,88),(96,63,104,64,95),(96,64,104,64,96),(96,65,104,62,96),(96,72,106,48,100),(96,80,108,32,104),
(96,96,112,0,112),(96,112,116,160,120),(96,120,121,140,124),(96,126,126,130,127),(96,127,127,129,127),(96,128,128,128,128),
(96,129,129,127,129),(96,192,64,104,160),(96,255,96,96,254),(96,191,62,104,160),(96,159,248,112,144),(112,0,112,112,0),
(112,1,112,112,4),(112,2,112,112,8),(112,8,112,111,32),(112,16,112,110,64),(112,32,113,108,96),(112,56,114,105,108),
(112,63,114,104,112),(112,64,114,104,112),(112,65,114,104,112),(112,72,114,102,114),(112,80,115,100,116),(112,96,116,96,120),
(112,112,120,0,124),(112,120,122,144,126),(112,126,126,130,127),(112,127,127,129,127),(112,128,128,128,128),(112,129,129,127,129),
(112,192,104,114,144),(112,255,112,112,252),(112,191,104,114,144),(112,159,92,116,136),(120,0,120,120,0),(120,1,120,120,8),
(120,2,120,120,16),(120,8,120,120,64),(120,16,120,120,96),(120,32,120,119,112),(120,56,120,118,118),(120,63,120,118,120),
(120,64,120,118,120),(120,65,121,118,120),(120,72,121,118,121),(120,80,121,117,122),(120,96,121,116,124),(120,112,122,112,126),
(120,120,124,0,127),(120,126,126,131,127),(120,127,127,129,127),(120,128,128,128,128),(120,129,129,127,129),(120,192,118,120,136),
(120,255,120,120,248),(120,191,118,121,136),(120,159,116,121,132),(126,0,126,126,0),(126,1,126,126,32),(126,2,126,126,64),
(126,8,126,126,112),(126,16,126,126,120),(126,32,126,126,124),(126,56,126,126,126),(126,63,126,126,126),(126,64,126,126,126),
(126,65,126,126,126),(126,72,126,126,126),(126,80,126,126,126),(126,96,126,126,127),(126,112,126,126,127),(126,120,126,125,127),
(126,126,127,0,127),(126,127,127,130,127),(126,128,128,128,128),(126,129,130,127,129),(126,192,126,126,130),(126,255,126,126,224),
(126,191,126,126,130),(126,159,126,126,129),(127,0,127,127,0),(127,1,127,127,64),(127,2,127,127,96),(127,8,127,127,120),
(127,16,127,127,124),(127,32,127,127,126),(127,56,127,127,127),(127,63,127,127,127),(127,64,127,127,127),(127,65,127,127,127),
(127,72,127,127,127),(127,80,127,127,127),(127,96,127,127,127),(127,112,127,127,127),(127,120,127,127,127),(127,126,127,126,127),
(127,127,127,0,127),(127,128,128,128,128),(127,129,0,127,129),(127,192,127,127,129),(127,255,127,127,192),(127,191,127,127,129),
(127,159,127,127,129),(128,0,128,128,128),(128,1,128,128,128),(128,2,128,128,128),(128,8,128,128,128),(128,16,128,128,128),
(128,32,128,128,128),(128,56,128,128,128),(128,63,128,128,128),(128,64,128,128,128),(128,65,128,128,128),(128,72,128,128,128),
(128,80,128,128,128),(128,96,128,128,128),(128,112,128,128,128),(128,120,128,128,128),(128,126,128,128,128),(128,127,128,128,128),
(128,128,128,128,128),(128,129,128,128,128),(128,192,128,128,128),(128,255,128,128,128),(128,191,128,128,128),(128,159,128,128,128),
(129,0,129,129,0),(129,1,129,129,192),(129,2,129,129,160),(129,8,129,129,136),(129,16,129,129,132),(129,32,129,129,130),
(129,56,129,129,129),(129,63,129,129,129),(129,64,129,129,129),(129,65,129,129,129),(129,72,129,129,129),(129,80,129,129,129),
(129,96,129,129,129),(129,112,129,129,129),(129,120,129,129,129),(129,126,130,129,129),(129,127,0,129,129),(129,128,128,128,128),
(129,129,129,0,127),(129,192,129,129,127),(129,255,129,129,64),(129,191,129,129,127),(129,159,129,129,127),(192,0,192,192,0),
(192,1,193,192,255),(192,2,194,191,254),(192,8,200,188,248),(192,16,208,184,240),(192,32,224,176,224),(192,56,248,164,200),
(192,63,255,160,193),(192,64,0,160,192),(192,65,2,160,191),(192,72,16,158,184),(192,80,32,156,176),(192,96,64,152,160),
(192,112,104,142,144),(192,120,118,136,136),(192,126,126,130,130),(192,127,127,129,129),(192,128,128,128,128),(192,129,129,127,127),
(192,192,160,0,64),(192,255,192,193,1),(192,191,160,2,65),(192,159,151,68,97),(255,0,255,255,0),(255,1,0,254,255),
(255,2,1,253,255),(255,8,7,247,255),(255,16,15,239,255),(255,32,31,223,255),(255,56,55,199,255),(255,63,62,192,255),
(255,64,63,192,255),(255,65,64,190,255),(255,72,72,184,255),(255,80,80,176,254),(255,96,96,160,254),(255,112,112,144,252),
(255,120,120,136,248),(255,126,126,130,224),(255,127,127,129,192),(255,128,128,128,128),(255,129,129,127,64),(255,192,192,63,1),
(255,255,254,0,1),(255,191,190,64,1),(255,159,159,97,2),(191,0,191,191,0),(191,1,192,190,255),(191,2,192,190,254),
(191,8,198,187,248),(191,16,206,183,240),(191,32,222,175,223),(191,56,246,163,198),(191,63,253,160,192),(191,64,254,160,191),
(191,65,0,160,190),(191,72,14,158,183),(191,80,30,156,174),(191,96,62,152,160),(191,112,104,142,144),(191,120,118,135,136),
(191,126,126,130,130),(191,127,127,129,129),(191,128,128,128,128),(191,129,129,127,127),(191,192,160,254,65),(191,255,190,192,1),
(191,191,160,0,66),(191,159,151,67,98),(159,0,159,159,0),(159,1,159,159,254),(159,2,159,159,252),(159,8,160,158,239),
(159,16,164,157,222),(159,32,172,155,190),(159,56,184,152,164),(159,63,188,151,159),(159,64,188,151,159),(159,65,189,151,158),
(159,72,200,149,155),(159,80,216,147,150),(159,96,248,144,144),(159,112,92,140,136),(159,120,116,135,132),(159,126,126,130,129),
(159,127,127,129,129),(159,128,128,128,128),(159,129,129,127,127),(159,192,151,188,97),(159,255,159,159,2),(159,191,151,189,98),
(159,159,144,0,113),(180,183,155,250,88),(214,195,172,19,40),(14,6,20,8,1),(70,122,123,135,123),(2,176,177,81,253),(21,191,211,76,234),
(84,82,106,4,100),(180,83,14,152,158),(195,202,166,249,51),(189,50,236,164,201),(30,144,148,113,164),(187,84,30,154,164),
(152,137,135,113,125),(4,78,80,180,6),(142,49,144,140,145),(13,61,69,208,12),(57,17,69,40,15),(201,78,37,158,184),
(132,141,131,135,127),(170,159,146,28,109),(8,48,56,216,6),(198,91,60,154,171),(151,102,232,140,136),(170,149,142,86,115),
(192,29,221,178,227),(249,20,13,229,254),(136,149,134,143,125),(4,254,2,6,255),(13,239,252,30,253),(140,197,138,142,115),
(18,188,202,77,236),(225,108,104,144,170),(242,13,255,229,253),(179,120,117,135,134),(42,126,126,130,125),(208,111,105,143,153),
(183,212,161,218,56),(209,134,134,122,120),(33,103,107,157,79),(155,246,154,156,26),(49,147,153,113,154),(46,36,73,10,26),
(16,240,0,32,252),(49,137,139,120,141),(242,165,160,84,26),(160,195,152,190,93),(84,112,115,157,117),(124,114,125,122,127),
(128,221,128,128,128),(164,27,178,158,205),(191,28,218,177,227),(18,170,179,95,226),(239,36,19,203,246),(88,36,98,70,63),
(188,237,178,203,21),(88,192,48,102,168),(5,173,176,86,248),(192,109,101,143,147),(47,63,87,240,46),(161,134,133,121,125),
(203,122,122,134,135),(38,172,191,98,194),(113,215,111,114,153),(70,202,22,96,192),(111,9,112,110,35),(111,67,114,102,112),
(19,189,205,76,235),(84,128,128,128,128),(177,58,220,157,181),(106,218,101,111,162),(11,237,248,30,253),(32,172,188,97,204),
(21,181,192,86,228),(146,155,139,188,121),(102,54,109,93,99),(112,172,99,115,139),(129,44,129,129,130),(92,20,98,82,38),
(34,98,102,169,70),(26,248,18,34,253),(25,13,38,12,5),(171,222,158,188,56),(111,27,113,108,84),(61,93,103,195,90),
(249,108,107,147,232),(44,120,120,137,115),(190,69,6,158,185),(131,234,131,131,120),(135,68,136,134,134),(122,160,121,123,131),
(131,72,131,131,130),(166,137,135,115,123),(32,184,208,88,216),(99,173,50,112,146),(220,135,135,121,115),(252,181,179,73,5),
(156,41,164,151,173),(11,233,244,34,252),(122,34,122,122,117),(62,8,67,54,8),(222,213,186,9,23),(74,156,186,110,150),
(171,170,149,2,102),(213,18,231,195,244),(174,133,132,122,125),(108,134,136,124,130),(1,163,164,94,254),(222,1,223,221,255),
(145,108,232,137,133),(236,29,9,207,247),(21,107,110,152,67),(191,248,187,198,8),(107,151,16,117,135),(68,128,128,128,128),
(209,158,152,80,85),(197,214,174,239,39),(27,253,24,30,255),(212,167,156,67,71),(230,109,106,144,177),(193,92,57,153,165),
(88,106,114,176,115),(118,230,117,119,153),(23,145,148,112,179),(140,215,139,141,111),(218,9,227,209,251),(225,190,174,37,33),
(27,139,140,118,154),(194,159,151,69,96),(236,125,125,131,137),(17,79,88,186,25),(191,244,185,202,12),(117,171,114,120,135),
(214,139,138,116,113),(248,237,229,11,2),(228,7,235,221,253),(235,146,144,107,71),(61,159,186,105,160),(154,105,24,140,136),
(91,23,98,80,42),(69,211,29,92,204),(98,104,114,208,118),(0,100,100,156,0),(74,98,108,196,104),(98,170,36,112,146),
(11,217,228,50,249),(72,0,72,72,0),(86,66,102,40,89),(60,38,81,22,36),(156,133,132,122,126),(160,49,184,154,175),
(225,88,72,158,202),(184,195,158,237,70),(38,140,141,117,148),(183,222,166,208,44),(125,169,125,125,130),(72,22,83,58,28),
(118,82,120,115,121),(236,113,112,142,179),(135,130,130,125,127),(127,207,127,127,129),(182,27,199,168,221),(153,232,150,156,66),
(173,58,212,156,178),(18,218,236,56,245),(135,32,135,135,142),(204,181,159,34,67),(216,201,176,15,34),(98,36,102,86,72),
(218,185,166,40,46),(2,104,104,152,6),(128,199,128,128,128),(86,128,128,128,128),(253,44,41,209,254),(168,241,160,176,26),
(242,57,43,188,244),(9,93,96,168,17),(133,194,133,133,123),(231,78,66,166,220),(220,39,3,186,234),(181,112,101,141,141),
(136,39,137,136,142),(109,193,101,113,147),(224,221,190,3,18),(170,65,214,154,168),(141,206,139,143,113),(203,170,156,55,77),
(35,129,129,127,130),(132,127,126,129,129),(79,123,124,134,125),(107,101,116,48,120),(37,51,76,242,29),(15,1,16,14,1),
(99,157,0,114,141),(200,133,133,123,122),(132,125,120,130,129),(21,211,232,65,241),(44,84,98,196,68),(14,150,152,108,210),
(185,204,160,230,63),(141,160,137,148,122),(103,63,111,92,103),(45,123,123,133,121),(139,72,142,136,136),(192,255,192,193,1),
(178,215,159,205,59),(248,69,65,183,247),(123,111,124,121,127),(207,172,157,55,72),(211,188,166,27,51),(127,25,127,127,125),
(15,81,88,182,23),(101,89,113,54,113),(187,252,185,189,5),(229,172,160,70,44),(245,94,88,159,235),(2,106,106,150,6),
(70,20,80,56,24),(52,104,110,158,100),(206,165,155,66,78),(52,50,83,2,41),(156,117,112,136,132),(117,131,132,126,129),
(188,163,152,50,97),(118,32,119,117,108),(0,26,26,230,0),(44,118,119,139,114),(140,181,137,143,120),(244,125,125,131,143),
(213,38,251,184,230),(140,133,132,120,127),(200,31,231,180,229),(5,175,178,84,248),(140,201,138,142,114),(118,188,116,120,136),
(61,87,101,207,84),(139,224,138,140,106),(209,46,255,178,222),(234,21,255,213,249),(251,80,78,174,248),(64,158,184,106,158),
(243,188,182,59,15),(197,202,168,251,50),(63,191,253,96,192),(40,56,80,240,35),(32,154,158,106,180),(133,100,134,132,130),
(174,179,152,246,98),(108,132,134,124,129),(187,70,2,157,180),(166,201,155,195,82),(168,193,154,207,87),(60,178,224,99,181),
(1,235,236,22,255),(128,121,128,128,128),(227,12,239,215,251),(32,92,99,180,60),(68,190,4,98,186),(15,81,88,182,23),
(7,255,6,8,255),(212,113,110,142,151),(171,66,218,154,168),(66,4,68,64,4),(228,57,29,182,231),(51,121,121,135,120),
(121,9,121,121,77),(239,0,239,239,0),(86,204,56,100,180),(233,254,231,235,1),(13,239,252,30,253),(62,160,191,104,162),
(125,71,125,125,126),(243,64,51,186,243),(134,83,135,133,132),(41,91,100,186,70),(233,118,117,137,156),(32,200,232,76,228),
(249,154,153,101,19),(55,115,117,143,113),(141,250,141,141,33),(91,123,124,134,125),(171,208,157,198,72),(247,246,237,1,1),
(187,248,183,191,9),(85,55,100,51,78),(1,169,170,88,254),(208,165,155,67,76),(16,112,112,146,64),(216,239,199,233,11),
(70,0,70,70,0),(16,202,218,67,242),(255,154,154,102,3),(13,185,192,78,240),(172,89,10,149,153),(47,213,4,77,224),
(226,209,186,17,22),(62,108,113,156,107),(254,183,182,72,3),(64,84,101,216,84),(178,161,149,34,103),(166,241,160,174,27),
(212,205,176,7,35),(244,49,37,195,247),(215,60,19,174,218),(2,188,189,69,254),(191,40,230,171,215),(212,125,125,131,132),
(203,38,241,178,225),(114,190,112,116,141),(29,225,254,60,242),(12,62,69,206,12),(194,101,85,147,156),(67,195,9,96,191),
(158,157,143,8,115),(10,78,83,183,14),(246,83,78,168,240),(57,157,176,106,159),(166,141,137,110,121),(220,35,255,188,236),
(21,175,186,92,224),(68,124,124,133,124),(238,149,147,105,61),(218,111,106,143,158),(133,130,130,124,127),(135,202,135,135,120),
(87,129,129,127,129),(72,194,18,98,185),(157,180,146,192,106),(189,236,179,206,22),(225,168,158,72,54),(35,211,246,72,231),
(54,208,6,83,216),(249,148,147,107,24),(165,82,238,149,153),(0,78,78,178,0),(120,238,119,120,158),(159,120,116,135,132),
(210,245,199,221,8),(30,6,36,24,3),(76,40,96,48,55),(216,3,219,213,254),(41,149,154,112,159),(110,148,16,118,133),
(217,188,168,33,44),(151,38,156,146,165),(216,195,174,21,38),(4,226,230,34,254),(37,127,127,129,126),(129,96,129,129,129),
(52,36,76,16,29),(128,205,128,128,128),(130,91,130,130,129),(209,190,166,21,50),(237,50,31,190,241),(96,184,48,106,156),
(209,32,241,184,232),(178,97,44,148,152),(149,136,134,113,125),(245,106,105,149,220),(212,145,143,106,101),(166,17,174,159,225),
(133,202,133,133,122),(107,1,107,107,3),(153,138,135,112,125),(63,205,12,89,206),(228,53,25,184,233),(97,211,78,103,176),
(192,63,255,160,193),(117,219,116,118,146),(126,54,126,126,125),(112,128,128,128,128),(55,75,98,225,69),(207,24,231,188,238),
(248,159,158,96,17),(200,65,10,163,198),(105,165,73,114,140),(104,238,102,106,202),(37,245,26,48,250),(194,207,168,243,47),
(236,93,83,158,218),(251,110,109,145,237),(90,56,102,60,83),(42,134,134,122,136),(79,63,100,31,78),(173,38,192,158,195),
(184,81,18,154,163),(143,206,141,146,108),(115,111,121,84,125),(177,118,115,136,135),(0,218,218,38,0),(77,137,140,120,135),
(76,28,90,60,38),(130,3,130,130,176),(95,193,63,104,162),(214,129,129,127,126),(12,94,97,168,23),(128,163,128,128,128),
(88,6,91,85,10),(210,187,164,28,53),(228,111,108,143,170),(51,181,221,97,190),(2,178,179,79,253),(3,25,28,234,1),
(97,73,107,54,102),(65,53,92,13,55),(89,35,99,72,62),(251,216,211,35,3),(205,192,166,13,51),(61,51,88,10,49),
(157,220,152,166,75),(193,26,219,180,230),(4,106,106,150,13),(232,55,31,184,235),(87,23,97,76,40),(133,132,130,96,127),
(209,244,197,221,9),(29,223,252,62,241),(100,46,106,89,90),(26,76,89,194,36),(38,206,244,76,226),(61,75,98,231,73),
(103,219,98,108,171),(244,109,108,146,212),(11,71,76,190,13),(83,67,102,32,88),(209,226,186,239,22),(177,144,141,100,116),
(129,20,129,129,132),(72,232,56,84,226),(109,11,110,108,40),(167,200,155,198,82),(25,143,144,114,168),(118,180,115,120,135),
(209,142,141,113,109),(201,0,201,201,0),(160,145,140,92,120),(28,126,126,130,123),(238,233,215,5,6),(222,131,131,125,122),
(0,68,68,188,0),(16,104,106,154,48),(184,97,56,149,155),(193,232,180,217,24),(121,121,124,0,127),(199,162,153,66,87),
(249,172,168,80,11),(91,199,61,102,171),(224,241,209,239,8),(244,105,104,150,218),(75,151,167,113,144),(252,1,253,251,255),
(169,198,155,204,82),(155,114,99,137,133),(240,151,149,103,50),(240,71,62,177,236),(137,56,139,136,139),(68,180,240,100,174),
(1,117,117,139,6),(243,164,159,86,24),(101,121,122,137,125),(7,77,80,182,10),(227,194,178,33,28),(239,188,180,55,19),
(93,31,99,78,59),(145,68,154,142,143),(240,217,201,23,10),(106,96,114,72,117),(70,118,120,140,120),(36,118,119,139,112),
(216,149,144,102,97),(178,175,152,6,98),(134,255,134,134,12),(46,254,44,48,255),(3,101,101,155,8),(155,28,158,152,187),
(234,203,186,31,18),(168,191,154,210,90),(252,41,37,211,253),(147,142,136,76,124),(149,54,156,144,153),(232,133,133,123,114),
(198,55,253,168,206),(157,192,149,180,99),(61,199,4,91,202),(94,106,114,182,117),(26,142,143,115,160),(255,110,110,146,252),
(222,155,151,97,77),(202,105,98,144,155),(181,194,158,232,74),(255,102,102,154,253),(72,170,228,104,159),(159,194,151,187,96),
(233,50,27,188,238),(148,9,149,147,224),(169,156,144,50,113),(121,33,121,121,114),(55,223,22,76,228),(128,249,128,128,128),
(224,83,67,159,205),(83,251,80,86,248),(242,195,186,47,13),(164,189,152,206,96),(66,254,65,67,254),(85,87,107,252,103),
(255,124,124,132,240),(198,27,225,182,232),(33,35,66,254,18),(117,153,109,121,132),(26,106,109,153,74),(104,214,99,109,161),
(129,252,129,129,112),(231,40,15,192,240),];
#[rustfmt::skip]
pub static SP16: &[(u16,u16,u16,u16,u16)] = &[
(0,0,0,0,0),(0,1,1,65535,0),(0,2,2,65534,0),(0,256,256,65280,0),
(0,2048,2048,63488,0),(0,8192,8192,57344,0),(0,12288,12288,53248,0),(0,16383,16383,49153,0),
(0,16384,16384,49152,0),(0,16385,16385,49151,0),(0,18432,18432,47104,0),(0,20480,20480,45056,0),
(0,24576,24576,40960,0),(0,28672,28672,36864,0),(0,30720,30720,34816,0),(0,32766,32766,32770,0),
(0,32767,32767,32769,0),(0,32768,32768,32768,32768),(0,32769,32769,32767,0),(0,49152,49152,16384,0),
(0,65535,65535,1,0),(0,49151,49151,16385,0),(0,40959,40959,24577,0),(1,0,1,1,0),
(1,1,2,0,1),(1,2,2,65534,1),(1,256,256,65280,1),(1,2048,2048,63488,1),
(1,8192,8192,57344,1),(1,12288,12288,53248,1),(1,16383,16383,49153,1),(1,16384,16384,49152,1),
(1,16385,16385,49151,1),(1,18432,18432,47104,1),(1,20480,20480,45056,2),(1,24576,24576,40960,2),
(1,28672,28672,36864,4),(1,30720,30720,34816,8),(1,32766,32766,32770,8192),(1,32767,32767,32769,16384),
(1,32768,32768,32768,32768),(1,32769,32769,32767,49152),(1,49152,49152,16384,65535),(1,65535,0,2,65535),
(1,49151,49151,16385,65535),(1,40959,40959,24577,65534),(2,0,2,2,0),(2,1,2,2,1),
(2,2,3,0,1),(2,256,256,65280,1),(2,2048,2048,63488,1),(2,8192,8192,57344,1),
(2,12288,12288,53248,2),(2,16383,16383,49153,2),(2,16384,16384,49152,2),(2,16385,16385,49151,2),
(2,18432,18432,47104,2),(2,20480,20480,45056,3),(2,24576,24576,40960,4),(2,28672,28672,36864,8),
(2,30720,30720,34816,16),(2,32766,32766,32770,16384),(2,32767,32767,32769,24576),(2,32768,32768,32768,32768),
(2,32769,32769,32767,40960),(2,49152,49152,16384,65534),(2,65535,2,2,65535),(2,49151,49151,16385,65534),
(2,40959,40959,24577,65532),(256,0,256,256,0),(256,1,256,256,1),(256,2,256,256,1),
(256,256,384,0,4),(256,2048,2064,63504,32),(256,8192,8196,57348,128),(256,12288,12290,53252,192),
(256,16383,16384,49155,256),(256,16384,16385,49154,256),(256,16385,16386,49152,256),(256,18432,18433,47105,320),
(256,20480,20480,45057,384),(256,24576,24576,40960,512),(256,28672,28672,36864,1024),(256,30720,30720,34816,2048),
(256,32766,32766,32770,32640),(256,32767,32767,32769,32704),(256,32768,32768,32768,32768),(256,32769,32769,32767,32832),
(256,49152,49154,16385,65280),(256,65535,256,256,65535),(256,49151,49152,16386,65280),(256,40959,40959,24577,65024),
(2048,0,2048,2048,0),(2048,1,2048,2048,1),(2048,2,2048,2048,1),(2048,256,2064,2032,32),
(2048,2048,3072,0,256),(2048,8192,8448,57600,1024),(2048,12288,12416,53504,1536),(2048,16383,16448,49281,2048),
(2048,16384,16448,49280,2048),(2048,16385,16449,49278,2048),(2048,18432,18496,47168,2560),(2048,20480,20512,45120,3072),
(2048,24576,24584,40992,4096),(2048,28672,28673,36868,8192),(2048,30720,30720,34816,16384),(2048,32766,32766,32770,32752),
(2048,32767,32767,32769,32760),(2048,32768,32768,32768,32768),(2048,32769,32769,32767,32776),(2048,49152,49280,16448,63488),
(2048,65535,2048,2048,65535),(2048,49151,49278,16449,63488),(2048,40959,40988,24585,61439),(8192,0,8192,8192,0),
(8192,1,8192,8192,1),(8192,2,8192,8192,1),(8192,256,8196,8188,128),(8192,2048,8448,7936,1024),
(8192,8192,12288,0,4096),(8192,12288,14336,57344,6144),(8192,16383,17408,51201,8192),(8192,16384,17408,51200,8192),
(8192,16385,17409,51198,8193),(8192,18432,19456,48128,10240),(8192,20480,20992,46080,12288),(8192,24576,24704,41472,16384),
(8192,28672,28688,36928,24576),(8192,30720,30722,34824,28672),(8192,32766,32766,32770,32764),(8192,32767,32767,32769,32766),
(8192,32768,32768,32768,32768),(8192,32769,32769,32767,32770),(8192,49152,51200,17408,57344),(8192,65535,8192,8192,65535),
(8192,49151,51198,17409,57343),(8192,40959,41468,24705,49150),(12288,0,12288,12288,0),(12288,1,12288,12288,1),
(12288,2,12288,12288,2),(12288,256,12290,12284,192),(12288,2048,12416,12032,1536),(12288,8192,14336,8192,6144),
(12288,12288,16384,0,8192),(12288,16383,18432,53250,12287),(12288,16384,18432,53248,12288),(12288,16385,18433,53246,12289),
(12288,18432,20480,49152,14336),(12288,20480,21504,47104,16384),(12288,24576,24832,41984,20480),(12288,28672,28704,36992,26624),
(12288,30720,30724,34832,29696),(12288,32766,32766,32770,32765),(12288,32767,32767,32769,32766),(12288,32768,32768,32768,32768),
(12288,32769,32769,32767,32770),(12288,49152,53248,18432,53248),(12288,65535,12288,12288,65535),(12288,49151,53246,18433,53247),
(12288,40959,41980,24833,45054),(16383,0,16383,16383,0),(16383,1,16383,16383,1),(16383,2,16383,16383,2),
(16383,256,16384,16381,256),(16383,2048,16448,16255,2048),(16383,8192,17408,14335,8192),(16383,12288,18432,12286,12287),
(16383,16383,20479,0,16382),(16383,16384,20480,65344,16383),(16383,16385,20480,65216,16384),(16383,18432,21504,53247,18431),
(16383,20480,22528,49152,20479),(16383,24576,25088,43008,24575),(16383,28672,28736,37120,28672),(16383,30720,30728,34848,30720),
(16383,32766,32766,32770,32766),(16383,32767,32767,32769,32767),(16383,32768,32768,32768,32768),(16383,32769,32769,32767,32769),
(16383,49152,65344,20480,49153),(16383,65535,16383,16383,65535),(16383,49151,65216,20480,49152),(16383,40959,43004,25089,40959),
(16384,0,16384,16384,0),(16384,1,16384,16384,1),(16384,2,16384,16384,2),(16384,256,16385,16382,256),
(16384,2048,16448,16256,2048),(16384,8192,17408,14336,8192),(16384,12288,18432,12288,12288),(16384,16383,20480,192,16383),
(16384,16384,20480,0,16384),(16384,16385,20480,65280,16385),(16384,18432,21504,53248,18432),(16384,20480,22528,49152,20480),
(16384,24576,25088,43008,24576),(16384,28672,28736,37120,28672),(16384,30720,30728,34848,30720),(16384,32766,32766,32770,32766),
(16384,32767,32767,32769,32767),(16384,32768,32768,32768,32768),(16384,32769,32769,32767,32769),(16384,49152,0,20480,49152),
(16384,65535,16384,16384,65535),(16384,49151,65280,20480,49151),(16384,40959,43004,25089,40959),(16385,0,16385,16385,0),
(16385,1,16385,16385,1),(16385,2,16385,16385,2),(16385,256,16386,16384,256),(16385,2048,16449,16258,2048),
(16385,8192,17409,14338,8193),(16385,12288,18433,12290,12289),(16385,16383,20480,320,16384),(16385,16384,20480,256,16385),
(16385,16385,20481,0,16386),(16385,18432,21504,53252,18434),(16385,20480,22528,49154,20481),(16385,24576,25088,43008,24576),
(16385,28672,28736,37120,28672),(16385,30720,30728,34848,30720),(16385,32766,32766,32770,32766),(16385,32767,32767,32769,32767),
(16385,32768,32768,32768,32768),(16385,32769,32769,32767,32769),(16385,49152,256,20480,49151),(16385,65535,16385,16385,65535),
(16385,49151,0,20481,49150),(16385,40959,43004,25089,40958),(18432,0,18432,18432,0),(18432,1,18432,18432,1),
(18432,2,18432,18432,2),(18432,256,18433,18431,320),(18432,2048,18496,18368,2560),(18432,8192,19456,17408,10240),
(18432,12288,20480,16384,14336),(18432,16383,21504,12289,18431),(18432,16384,21504,12288,18432),(18432,16385,21504,12284,18434),
(18432,18432,22528,0,20992),(18432,20480,23552,53248,22528),(18432,24576,25344,44032,25600),(18432,28672,28768,37248,29184),
(18432,30720,30732,34864,30976),(18432,32766,32766,32770,32766),(18432,32767,32767,32769,32767),(18432,32768,32768,32768,32768),
(18432,32769,32769,32767,32769),(18432,49152,12288,21504,47104),(18432,65535,18432,18432,65535),(18432,49151,12284,21504,47102),
(18432,40959,44028,25345,39934),(20480,0,20480,20480,0),(20480,1,20480,20480,2),(20480,2,20480,20480,3),
(20480,256,20480,20479,384),(20480,2048,20512,20416,3072),(20480,8192,20992,19456,12288),(20480,12288,21504,18432,16384),
(20480,16383,22528,16384,20479),(20480,16384,22528,16384,20480),(20480,16385,22528,16382,20481),(20480,18432,23552,12288,22528),
(20480,20480,24576,0,24576),(20480,24576,25600,45056,26624),(20480,28672,28800,37376,29696),(20480,30720,30736,34880,31232),
(20480,32766,32766,32770,32766),(20480,32767,32767,32769,32767),(20480,32768,32768,32768,32768),(20480,32769,32769,32767,32769),
(20480,49152,16384,22528,45056),(20480,65535,20480,20480,65534),(20480,49151,16382,22528,45055),(20480,40959,45052,25601,38911),
(24576,0,24576,24576,0),(24576,1,24576,24576,2),(24576,2,24576,24576,4),(24576,256,24576,24576,512),
(24576,2048,24584,24544,4096),(24576,8192,24704,24064,16384),(24576,12288,24832,23552,20480),(24576,16383,25088,22528,24575),
(24576,16384,25088,22528,24576),(24576,16385,25088,22528,24576),(24576,18432,25344,21504,25600),(24576,20480,25600,20480,26624),
(24576,24576,26624,0,28672),(24576,28672,28928,37888,30720),(24576,30720,30752,34944,31744),(24576,32766,32766,32770,32767),
(24576,32767,32767,32769,32767),(24576,32768,32768,32768,32768),(24576,32769,32769,32767,32769),(24576,49152,22528,25088,40960),
(24576,65535,24576,24576,65534),(24576,49151,22528,25088,40960),(24576,40959,64768,26624,36864),(28672,0,28672,28672,0),
(28672,1,28672,28672,4),(28672,2,28672,28672,8),(28672,256,28672,28672,1024),(28672,2048,28673,28668,8192),
(28672,8192,28688,28608,24576),(28672,12288,28704,28544,26624),(28672,16383,28736,28416,28672),(28672,16384,28736,28416,28672),
(28672,16385,28736,28416,28672),(28672,18432,28768,28288,29184),(28672,20480,28800,28160,29696),(28672,24576,28928,27648,30720),
(28672,28672,29696,0,31744),(28672,30720,30848,35328,32256),(28672,32766,32766,32770,32767),(28672,32767,32767,32769,32767),
(28672,32768,32768,32768,32768),(28672,32769,32769,32767,32769),(28672,49152,28416,28736,36864),(28672,65535,28672,28672,65532),
(28672,49151,28416,28736,36864),(28672,40959,27648,28928,34816),(30720,0,30720,30720,0),(30720,1,30720,30720,8),
(30720,2,30720,30720,16),(30720,256,30720,30720,2048),(30720,2048,30720,30720,16384),(30720,8192,30722,30712,28672),
(30720,12288,30724,30704,29696),(30720,16383,30728,30688,30720),(30720,16384,30728,30688,30720),(30720,16385,30728,30688,30720),
(30720,18432,30732,30672,30976),(30720,20480,30736,30656,31232),(30720,24576,30752,30592,31744),(30720,28672,30848,30208,32256),
(30720,30720,31232,0,32512),(30720,32766,32766,32770,32767),(30720,32767,32767,32769,32767),(30720,32768,32768,32768,32768),
(30720,32769,32769,32767,32769),(30720,49152,30688,30728,34816),(30720,65535,30720,30720,65528),(30720,49151,30688,30728,34816),
(30720,40959,30592,30752,33792),(32766,0,32766,32766,0),(32766,1,32766,32766,8192),(32766,2,32766,32766,16384),
(32766,256,32766,32766,32640),(32766,2048,32766,32766,32752),(32766,8192,32766,32766,32764),(32766,12288,32766,32766,32765),
(32766,16383,32766,32766,32766),(32766,16384,32766,32766,32766),(32766,16385,32766,32766,32766),(32766,18432,32766,32766,32766),
(32766,20480,32766,32766,32766),(32766,24576,32766,32766,32767),(32766,28672,32766,32766,32767),(32766,30720,32766,32766,32767),
(32766,32766,32766,0,32767),(32766,32767,32767,32769,32767),(32766,32768,32768,32768,32768),(32766,32769,32769,32767,32769),
(32766,49152,32766,32766,32770),(32766,65535,32766,32766,57344),(32766,49151,32766,32766,32770),(32766,40959,32766,32766,32769),
(32767,0,32767,32767,0),(32767,1,32767,32767,16384),(32767,2,32767,32767,24576),(32767,256,32767,32767,32704),
(32767,2048,32767,32767,32760),(32767,8192,32767,32767,32766),(32767,12288,32767,32767,32766),(32767,16383,32767,32767,32767),
(32767,16384,32767,32767,32767),(32767,16385,32767,32767,32767),(32767,18432,32767,32767,32767),(32767,20480,32767,32767,32767),
(32767,24576,32767,32767,32767),(32767,28672,32767,32767,32767),(32767,30720,32767,32767,32767),(32767,32766,32767,32767,32767),
(32767,32767,32767,0,32767),(32767,32768,32768,32768,32768),(32767,32769,0,32767,32769),(32767,49152,32767,32767,32769),
(32767,65535,32767,32767,49152),(32767,49151,32767,32767,32769),(32767,40959,32767,32767,32769),(32768,0,32768,32768,32768),
(32768,1,32768,32768,32768),(32768,2,32768,32768,32768),(32768,256,32768,32768,32768),(32768,2048,32768,32768,32768),
(32768,8192,32768,32768,32768),(32768,12288,32768,32768,32768),(32768,16383,32768,32768,32768),(32768,16384,32768,32768,32768),
(32768,16385,32768,32768,32768),(32768,18432,32768,32768,32768),(32768,20480,32768,32768,32768),(32768,24576,32768,32768,32768),
(32768,28672,32768,32768,32768),(32768,30720,32768,32768,32768),(32768,32766,32768,32768,32768),(32768,32767,32768,32768,32768),
(32768,32768,32768,32768,32768),(32768,32769,32768,32768,32768),(32768,49152,32768,32768,32768),(32768,65535,32768,32768,32768),
(32768,49151,32768,32768,32768),(32768,40959,32768,32768,32768),(32769,0,32769,32769,0),(32769,1,32769,32769,49152),
(32769,2,32769,32769,40960),(32769,256,32769,32769,32832),(32769,2048,32769,32769,32776),(32769,8192,32769,32769,32770),
(32769,12288,32769,32769,32770),(32769,16383,32769,32769,32769),(32769,16384,32769,32769,32769),(32769,16385,32769,32769,32769),
(32769,18432,32769,32769,32769),(32769,20480,32769,32769,32769),(32769,24576,32769,32769,32769),(32769,28672,32769,32769,32769),
(32769,30720,32769,32769,32769),(32769,32766,32769,32769,32769),(32769,32767,0,32769,32769),(32769,32768,32768,32768,32768),
(32769,32769,32769,0,32767),(32769,49152,32769,32769,32767),(32769,65535,32769,32769,16384),(32769,49151,32769,32769,32767),
(32769,40959,32769,32769,32767),(49152,0,49152,49152,0),(49152,1,49152,49152,65535),(49152,2,49152,49152,65534),
(49152,256,49154,49151,65280),(49152,2048,49280,49088,63488),(49152,8192,51200,48128,57344),(49152,12288,53248,47104,53248),
(49152,16383,65344,45056,49153),(49152,16384,0,45056,49152),(49152,16385,256,45056,49151),(49152,18432,12288,44032,47104),
(49152,20480,16384,43008,45056),(49152,24576,22528,40448,40960),(49152,28672,28416,36800,36864),(49152,30720,30688,34808,34816),
(49152,32766,32766,32770,32770),(49152,32767,32767,32769,32769),(49152,32768,32768,32768,32768),(49152,32769,32769,32767,32767),
(49152,49152,45056,0,16384),(49152,65535,49152,49152,1),(49152,49151,45056,256,16385),(49152,40959,40447,22532,24577),
(65535,0,65535,65535,0),(65535,1,0,65534,65535),(65535,2,2,65534,65535),(65535,256,256,65280,65535),
(65535,2048,2048,63488,65535),(65535,8192,8192,57344,65535),(65535,12288,12288,53248,65535),(65535,16383,16383,49153,65535),
(65535,16384,16384,49152,65535),(65535,16385,16385,49151,65535),(65535,18432,18432,47104,65535),(65535,20480,20480,45056,65534),
(65535,24576,24576,40960,65534),(65535,28672,28672,36864,65532),(65535,30720,30720,34816,65528),(65535,32766,32766,32770,57344),
(65535,32767,32767,32769,49152),(65535,32768,32768,32768,32768),(65535,32769,32769,32767,16384),(65535,49152,49152,16384,1),
(65535,65535,65534,0,1),(65535,49151,49151,16385,1),(65535,40959,40959,24577,2),(49151,0,49151,49151,0),
(49151,1,49151,49151,65535),(49151,2,49151,49151,65534),(49151,256,49152,49150,65280),(49151,2048,49278,49087,63488),
(49151,8192,51198,48127,57343),(49151,12288,53246,47103,53247),(49151,16383,65216,45056,49152),(49151,16384,65280,45056,49151),
(49151,16385,0,45055,49150),(49151,18432,12284,44032,47102),(49151,20480,16382,43008,45055),(49151,24576,22528,40448,40960),
(49151,28672,28416,36800,36864),(49151,30720,30688,34808,34816),(49151,32766,32766,32770,32770),(49151,32767,32767,32769,32769),
(49151,32768,32768,32768,32768),(49151,32769,32769,32767,32767),(49151,49152,45056,65280,16385),(49151,65535,49151,49151,1),
(49151,49151,45055,0,16386),(49151,40959,40447,22532,24578),(40959,0,40959,40959,0),(40959,1,40959,40959,65534),
(40959,2,40959,40959,65532),(40959,256,40959,40959,65024),(40959,2048,40988,40951,61439),(40959,8192,41468,40831,49150),
(40959,12288,41980,40703,45054),(40959,16383,43004,40447,40959),(40959,16384,43004,40447,40959),(40959,16385,43004,40447,40958),
(40959,18432,44028,40191,39934),(40959,20480,45052,39935,38911),(40959,24576,64768,38912,36864),(40959,28672,27648,36608,34816),
(40959,30720,30592,34784,33792),(40959,32766,32766,32770,32769),(40959,32767,32767,32769,32769),(40959,32768,32768,32768,32768),
(40959,32769,32769,32767,32767),(40959,49152,40447,43004,24577),(40959,65535,40959,40959,2),(40959,49151,40447,43004,24578),
(40959,40959,38911,0,28673),(22518,32985,32985,32551,32889),(51608,20491,17634,43611,47497),(8811,25839,25986,39844,19911),(9190,56865,3086,13026,60643),
(16861,47134,55276,21728,46422),(18670,37887,38286,28048,36691),(29976,38898,29718,30234,33720),(65117,19681,19678,45852,64986),
(59448,25064,25001,40409,52341),(11051,59325,8936,12727,61692),(8498,5104,10026,6970,2666),(471,14868,14875,50675,431),
(59232,54446,52743,8882,3933),(60551,55454,53986,8614,3121),(41647,16426,43716,40614,41570),(49194,12586,53928,46976,52973),
(17864,17731,21894,3112,19698),(60681,53395,52620,10738,3426),(65010,38025,38025,27511,1798),(18912,32115,32116,33422,32278),
(25417,65487,25417,25417,65424),(23536,23879,26190,58696,27848),(22589,59341,22327,22851,55080),(45378,56480,44597,46618,12957),
(11545,41219,42150,24744,46035),(59521,47376,46880,17664,6940),(58978,54062,52424,9012,4265),(776,16654,16662,48890,793),
(35852,19988,35972,35786,34950),(57224,5175,58788,55660,62903),(62431,45048,44982,20364,4166),(61095,22714,22564,42672,57742),
(35467,1886,35467,35467,52640),(6352,36065,36074,29480,41119),(7608,27011,27066,38580,20560),(33680,59031,33680,33680,30403),
(47770,42351,40623,20412,24802),(63973,36694,36693,28841,6610),(19912,27987,28464,38026,29235),(32585,30199,32585,32585,32742),
(30428,46385,30374,30482,34592),(34843,52171,34823,34863,29948),(31388,41321,31373,31403,33473),(47211,41435,40324,21082,25371),
(41048,29976,29849,35433,34171),(10226,28477,28573,37155,25447),(12963,65030,12955,12971,65134),(11898,31398,31400,34140,30854),
(47059,8316,48114,46004,55064),(47932,5450,48357,47507,59232),(27104,14643,27306,26902,26509),(1409,38346,38348,27192,61198),
(26721,35569,35837,30235,33709),(11172,46835,48604,20470,51805),(17246,30808,30818,34738,30934),(55464,13593,8922,49054,57500),
(50995,46717,44299,14905,17350),(62033,33781,33781,31755,27611),(39346,40961,38105,42695,29479),(30977,46003,30963,30991,34136),
(35860,43532,35762,36036,30904),(45656,34108,34101,31421,31816),(10038,20216,21091,46806,13943),(1125,34605,34605,30931,54515),
(7523,49049,50660,17344,57927),(9894,14187,16735,55248,8339),(6597,37558,37597,28017,44998),(53779,28023,27903,37393,39784),
(41581,35433,35315,29985,31381),(51005,19443,16163,43990,47711),(50596,33071,33071,32465,32428),(42989,47074,40696,47096,24850),
(23053,8185,23564,22542,14850),(52614,28061,27913,37327,38984),(31238,40306,31202,31259,33450),(14536,17081,20253,54956,15616),
(55932,22216,21528,42632,49502),(35941,41533,35771,36179,31113),(53305,47065,45044,16437,14332),(65270,14987,14985,50547,65294),
(32830,14526,32830,32830,32840),(15183,20729,22477,48054,19704),(57368,11736,7664,51488,59690),(24451,52220,23170,24865,44106),
(31595,59741,31595,31595,36287),(22991,28348,28797,38014,30193),(4449,3843,6194,2236,1038),(989,40602,40604,24936,63391),
(41767,48545,40574,44118,24648),(33946,12051,33948,33944,34483),(39309,54270,39085,39533,22859),(42969,47830,40785,46300,24563),
(27171,50743,26965,27377,38869),(21115,56863,20543,21687,52057),(29283,71,29283,29283,377),(4487,51300,51910,14846,61689),
(33012,41205,33012,33012,32645),(30964,39173,30904,31024,33438),(3959,22697,22816,42958,7041),(13912,42548,43978,24418,44541),
(15992,62980,15800,16184,63053),(6376,24793,24864,40814,13235),(1624,59476,59776,6252,64986),(38532,28841,26920,36088,34109),
(6664,8252,10820,60312,3351),(23420,58058,22997,23843,51534),(7567,34420,34422,31118,36349),(11384,36384,36412,29180,38284),
(13116,54874,7378,16392,57493),(38774,59864,38746,38802,15928),(25099,20495,26127,22557,27156),(49007,11729,52678,47099,53537),
(24010,14833,24850,22350,22566),(60354,29333,29327,36197,43995),(47920,38470,38137,26733,27815),(8426,42539,43080,23538,50353),
(36775,57208,36758,36792,24828),(34502,52811,34498,34506,30500),(54551,23421,22560,41254,47330),(2187,50266,50411,15415,63507),
(39250,16608,39790,38811,39044),(22625,60049,22410,22840,56200),(37636,58146,37585,37687,21730),(6244,22356,22624,43448,10360),
(51450,8683,54239,49156,58140),(6504,4954,7957,3958,1878),(30204,29207,30786,29153,32274),(57651,1585,57791,57511,64765),
(42109,629,42112,42106,64383),(50481,1787,50576,50386,63873),(44598,17642,49836,41921,43199),(35555,41270,35432,35678,31350),
(54260,59219,52644,56481,3995),(59485,41677,41427,23609,11401),(58568,33025,33025,32511,32102),(53827,47399,45496,16084,13628),
(45973,32178,32177,33357,33215),(10185,34246,34247,31291,35169),(44365,2391,44408,44322,61890),(18053,51528,13906,20720,49158),
(32474,31911,32500,32448,32754),(2974,37385,37393,28159,54632),(7533,10263,12994,58710,4635),(51079,28616,28420,36829,37870),
(63255,3385,2441,61522,65075),(26467,36205,36697,29760,34007),(58167,4401,59344,56990,63572),(57683,32337,32337,33199,33665),
(2285,62396,63589,3770,65112),(52059,23565,22244,40882,44519),(14325,62682,14096,14554,63142),(59315,18108,17577,46897,58421),
(11569,51499,57223,17079,56108),(63609,11721,11495,53589,64184),(26578,51101,26188,26796,39922),(27474,8452,27542,27406,22548),
(5190,17902,18295,48027,6249),(34533,10920,34536,34530,35540),(30461,49488,30430,30492,35148),(46290,2363,46374,46206,62351),
(55785,61978,55030,56540,2066),(7038,61640,6084,7962,63848),(46889,17927,58560,43153,44775),(22347,12581,23444,21250,18678),
(37383,53475,37259,37507,26006),(42370,63049,42324,42416,4470),(8677,44774,45637,21335,52448),(52283,4963,53012,51554,61687),
(10629,57494,6683,13432,60341),(52439,23182,21956,41128,45107),(20923,30680,30728,34927,31276),(13623,16541,19256,55290,13831),
(44892,2818,44948,44836,61622),(56212,21795,21142,43088,50438),(47433,37499,37136,27674,28876),(35231,23372,35340,35122,34120),
(48378,45315,42750,14318,21100),(7329,23768,24172,42172,14020),(55905,7573,59382,52838,61139),(7918,30035,30042,35508,27120),
(8057,62727,7611,8503,64161),(16173,19475,21973,50951,19290),(20043,59927,19598,20484,58069),(29187,42023,28964,29410,34658),
(64687,31382,31382,34154,54468),(38883,13324,39175,38723,40406),(30564,42634,30462,30666,34063),(58183,5953,60879,56230,62959),
(38703,28609,26080,36316,34260),(38750,15856,39067,38510,38892),(28043,13200,28200,27886,26695),(48631,27468,27179,37779,37700),
(34458,53527,34454,34462,30353),(39797,49923,39333,40261,25437),(5189,29997,30000,35542,24513),(22151,56298,21508,22794,50104),
(11485,1988,11726,11244,1382),(39627,10558,39829,39425,43818),(27884,11061,27993,27775,25341),(9763,175,9765,9761,102),
(46446,33156,33156,32380,32465),(12679,1572,12748,12610,1112),(55080,33414,33414,32122,31781),(39939,41467,38465,44561,29088),
(26744,57512,26683,26805,44994),(2409,44347,44390,21232,61863),(46241,23944,20401,40242,39775),(22323,21853,25380,7856,26493),
(16055,61706,15610,16442,61778),(2152,44664,44699,20907,62252),(29988,54990,29975,30001,36852),(34019,39210,33989,34049,32313),
(60568,61249,58860,63150,1310),(46303,35958,35849,29469,30308),(8430,42287,42829,23791,50080),(65445,14618,14618,50918,65458),
(22504,7495,22929,22079,13271),(61629,3612,63922,60065,64669),(47360,44658,41714,14392,22844),(21934,8837,22527,21341,14616),
(53120,26655,26422,38749,40864),(24335,14961,24939,22643,22954),(23109,57265,22587,23631,50489),(25166,60682,25122,25210,54211),
(41552,37652,36824,26934,30206),(39218,8320,39350,39086,45431),(51393,20752,18048,43296,46902),(9138,41845,42475,24321,48751),
(42355,16121,44337,40813,42573),(20164,3417,20335,19993,4680),(17155,18245,21796,57080,19366),(58507,7554,3098,55049,62250),
(26425,5559,26480,26370,14873),(14940,12072,17656,9616,10666),(64374,2816,2491,62430,65337),(278,27796,27796,37740,984),
(30541,42211,30433,30649,34024),(31082,39704,31030,31134,33439),(28206,39794,26574,28957,34616),(20676,2405,20719,20633,3495),
(10807,63395,10528,11086,64109),(43660,35033,34947,30417,31334),(59272,46663,46121,18331,7581),(16107,11350,18059,12480,11105),
(41358,46925,40269,44520,25536),(19299,36661,36771,28985,35814),(60267,4733,63440,58487,63984),(53017,15559,10176,47401,53658),
(42878,432,42879,42877,64754),(48051,16900,59100,44248,47396),(47488,26355,25635,38686,38269),(29438,60315,29432,29444,43605),
(55436,58941,53092,57935,3880),(53425,60240,52524,55049,3637),(54918,40107,39903,25225,21003),(33106,24272,33106,33106,32940),
(9837,40289,40468,25426,45626),(64539,59683,59562,5732,353),(35889,2921,35891,35887,49938),(20799,20573,24679,5664,24786),
(5053,35034,35037,30505,40323),(30027,59745,30023,30031,40532),(52979,62894,52777,53181,1886),(1477,50318,50378,15278,64196),
(37511,54882,37409,37613,25289),(41806,21384,48556,39922,38718),(27439,42553,26604,28264,35711),(44853,40235,39160,23177,27486),
(7889,62636,7420,8358,64155),(42053,64589,42046,42060,1778),(55541,13316,8445,49270,57750),(62828,4486,3644,60208,64779),
(16933,50657,9302,20276,49761),(34858,39354,34769,35086,31935),(31241,17597,31246,31236,31395),(4980,36946,36969,28613,47501),
(18930,3041,19056,18804,3683),(51638,27557,27379,37801,38884),(58930,29566,29556,35960,40657),(44056,28992,28833,36385,35192),
(38818,56845,38746,38890,21190),(5873,17052,17530,48962,6320),(7449,58723,3320,10166,62376),(9321,36961,37043,28657,40457),
(22785,23027,25789,59616,27171),(7040,2487,7406,6674,1038),(56420,11484,6464,51140,59176),(41349,11142,42230,40837,46537),
(43601,45893,40701,49850,25020),(13155,36805,36844,28770,38336),(54170,58557,52268,57053,4607),(44084,4204,44219,43949,58772),
(49484,27086,26840,38204,38552),(60061,34824,34821,30709,25942),(39704,9262,39865,39543,44985),(14310,53257,8149,17393,55329),
(35817,49342,35786,35857,29693),(29887,17302,29926,29848,30159),(1169,42200,42210,23346,63397),(401,39890,39890,25646,64582),
(9317,30061,30071,35485,28117),(25799,5582,25854,25744,13836),(28773,10181,28797,28749,25871),(57034,5111,58566,55502,62865),
(47632,37732,37381,27453,28754),(19778,21848,24830,50468,25026),(65010,12425,12417,53103,65140),(23720,8209,24234,23206,15558),
(28177,10381,28275,28079,25291),(23452,52267,22183,24612,44772),(38771,2205,38776,38766,58915),(10700,39071,39277,26648,42804),
(63086,6658,6302,58522,64578),(6838,45827,46512,20394,56472),(48293,10908,50840,46590,53224),(11209,16350,18145,52742,11179),
(28193,47805,27853,28533,36686),(23176,21053,25393,16534,26399),(50649,53266,47857,56224,10776),(41266,14064,42734,40670,43499),
(56477,42596,41976,22320,16136),(13864,7748,15690,11788,6625),(7544,56642,60788,12315,61469),(43640,54060,42718,44562,17254),
(3466,49937,50292,15954,62206),(43223,11846,44192,42254,47639),(49050,25701,25176,39310,39756),(24045,59414,23790,24300,53820),
(3654,15322,15724,50616,3446),(32557,51347,32557,32557,33008),(57282,765,57314,57250,65151),(50104,10815,53679,47948,55502),
(53163,37108,36977,28297,26460),(38101,63164,38096,38106,7860),(26705,1729,26708,26702,4980),(54924,33,54924,54924,65514),
(1633,13869,13945,51743,1356),(37121,10339,37219,37023,40082),(20723,43154,50708,25112,39831),(8003,48061,49038,18452,56492),
(18314,28037,28414,37876,28921),(4638,37818,37838,27738,49397),(60957,10881,9616,53390,62440),(23700,12077,24606,22702,19416),
(32819,63987,32819,32819,32220),(21184,4709,21350,21018,7214),(43777,33303,33302,32232,32416),(62163,28150,28140,37376,52719),
(4781,60872,980,6770,64151),(47635,4519,47944,47326,60102),(64580,22716,22709,42813,63826),(39693,4987,39739,39647,52587),
(22941,12398,23992,21890,19021),(60814,59349,58012,3556,1707),(47450,32936,32936,32600,32637),(6057,49094,50038,16943,59422),
(55609,18123,16665,45955,53191),(11398,16223,18129,52964,11254),(12001,5372,12976,10339,3652),(58325,35154,35148,30376,27177),
(48832,26557,26005,38670,38788),(56882,23822,23252,41144,49110),(5172,30492,30495,35047,25304),(55026,37343,37243,28093,25360),
(21820,3222,21893,21747,5164),(50447,31045,31038,34484,34623),(20215,38314,38809,27717,36608),(60929,45981,45661,19235,6366),
(29626,47581,29537,29705,35496),(65006,37781,37781,27755,1875),(46578,15897,51709,43891,46975),(7717,51033,52844,16314,58650),
(46231,52286,44379,48760,16621),(42022,32494,32494,33042,32920),(5011,15732,16428,50545,4775),(10766,6618,12788,8244,4101),
(25961,31715,31742,33848,32336),(12244,65163,12236,12252,65286),(17846,38589,38961,27294,37743),(35024,15297,35052,34996,35268),
(18934,42725,47040,24966,40401),(33000,17385,33000,33000,32978),(64302,41816,41805,23709,2317),(27166,36682,38726,29502,34053),
(16596,15189,20094,7334,15551),(59491,16243,15244,48723,59560),(59341,34626,34625,30909,27454),(5324,38885,38911,26677,50706),
(46474,26721,25971,38392,37413),(48369,41928,40592,21168,24679),(2703,15706,15916,50040,2564),(26016,29547,29840,36425,31529),
(15181,44155,46748,23128,44889),(25059,5088,25106,25012,11610),(32711,2808,32711,32711,32416),(14061,57280,11674,16141,58460),
(56959,55811,52289,4344,5127),(38775,16281,39144,38522,38802),(21414,13953,22854,19468,19363),(32428,36689,32427,32429,32846),
(58895,13827,12554,50436,59987),(61615,18574,18340,46728,60614),(52639,5572,53792,51758,61464),(30447,58818,30442,30452,38688),
(30857,22584,30881,30833,31702),(51336,55065,48650,55799,8771),(25335,31218,31247,34362,32090),(48001,33462,33461,32073,32167),
(15923,29839,29869,35727,29773),(16294,55897,13522,17725,55958),(12717,34958,34976,30596,35811),(47135,25775,25011,38997,38537),
(62886,51149,50946,14184,2254),(60162,55380,53717,8493,3278),(9444,4013,10426,8462,2307),(24818,16051,25309,23579,24725),
(63502,46206,46143,19267,2760),(48278,11375,51044,46458,52928),(16375,59976,15497,16818,59980),(2460,12943,13122,52772,1857),
(45866,6348,46429,45303,57381),(49661,33598,33597,31937,31910),(17848,43827,48158,24489,41924),(52901,33400,33400,32136,31913),
(12668,61982,12292,13044,62866),(49274,4986,50008,48846,60594),(59868,37135,37107,28373,19049),(13293,55498,8356,16264,57740),
(50683,59568,49703,51663,5235),(19297,10167,20647,17779,13386),(7224,55296,58424,12828,61142),(9648,45563,46951,20920,52136),
(37464,31100,30991,34327,33218),(61582,8943,7990,55640,63384),(45418,22152,15604,40587,40251),(23589,13277,24647,22318,20856),
(54010,52703,49070,5752,8305),(58244,13123,10762,50815,59640),(60389,57202,55652,6784,2627),(5708,39264,39321,26329,50653),
(63570,52514,52396,12904,1579),(14392,42056,43606,24690,43781),(4352,25890,25926,39682,11660),(54632,31426,31424,34108,34741),
(37559,1106,37560,37558,61515),(32986,20827,32986,32986,32913),(57657,6331,60392,55422,62456),(12362,26282,26543,39515,24028),
(44775,28794,28613,36605,35639),(7194,48802,50001,17508,58077),(22879,63533,22848,22910,61936),(64157,41512,41498,24010,2641),
(50028,36330,36273,29149,29039),(49777,36789,36730,28688,28637),(21994,17857,24627,17939,24011),(30986,58232,30984,30988,36669),
(28350,21475,28751,27714,29845),(19332,39955,40836,26462,38335),(30187,28096,30627,29747,32069),(63771,30249,30249,35287,52779),
(53381,48228,46213,14202,13130),(30748,8684,30750,30746,28858),(24239,30674,30739,34985,31680),(6589,9934,12358,58095,3825),
(48387,28345,28041,36887,36770),(52260,61116,51667,52853,3520),(61025,30205,30203,35329,41777),(54358,25726,25505,39589,43623),
(19254,64544,19239,19269,64208),(4056,20935,21060,44726,6327),(37028,40069,36538,38498,30913),(39676,6345,39746,39606,50026),
(20664,45081,5192,24619,40875),(17721,6643,18358,17084,7474),(58624,54986,52709,7734,4267),(9703,31852,31852,33684,31205),
(30612,32379,32385,33165,32718),(52295,22047,20785,42227,46267),(23923,26377,27443,41295,29419),(30599,63656,30599,30599,50901),
(20313,58247,19515,20796,55184),(15232,56311,12668,17090,57032),(35200,47763,35157,35243,30765),(46886,30152,30102,35334,34753),
(44835,4797,45007,44663,58543),(54232,13951,8406,48566,56373),(55763,25760,25583,39599,44672),(23145,37533,38378,28716,35450),
(23800,22081,25806,15068,27155),(50861,34400,34394,31130,30942),(63340,54658,54365,10585,1482),(62121,59660,58842,4509,1151),
(53214,52161,48592,6202,9322),(22,5526,5526,60010,7),(11325,15653,17826,53747,10680),(49183,45663,43319,15201,19844),
(41723,45950,40238,45688,25837),(61336,22599,22464,42802,58175),(27959,2093,27963,27955,7628),(24445,61059,24293,24581,56660),
(62366,40953,40935,24534,6348),(3206,57631,58210,8484,63974),(63773,7599,7414,57752,64708),(40020,48236,39394,40646,26184),
(59412,12996,11666,51521,61098),(32673,47902,32673,32673,32853),(13288,30607,30627,34949,29876),(45728,24517,20757,40035,39275),
(1594,60086,60371,5735,65043),(62179,8646,7992,56236,63785),(4101,8549,9576,58014,2140),(24679,55655,24265,24860,47172),
];
#[rustfmt::skip]
pub static SP32: &[(u32,u32,u32,u32,u32)] = &[
(0u32,0,0,0,0),(0u32,1,1,4294967295,0),(0u32,2,2,4294967294,0),
(0u32,65536,65536,4294901760,0),(0u32,8388608,8388608,4286578688,0),(0u32,536870912,536870912,3758096384,0),
(0u32,939524096,939524096,3355443200,0),(0u32,1073741823,1073741823,3221225473,0),(0u32,1073741824,1073741824,3221225472,0),
(0u32,1073741825,1073741825,3221225471,0),(0u32,1207959552,1207959552,3087007744,0),(0u32,1342177280,1342177280,2952790016,0),
(0u32,1610612736,1610612736,2684354560,0),(0u32,1879048192,1879048192,2415919104,0),(0u32,2013265920,2013265920,2281701376,0),
(0u32,2147483646,2147483646,2147483650,0),(0u32,2147483647,2147483647,2147483649,0),(0u32,2147483648,2147483648,2147483648,2147483648),
(0u32,2147483649,2147483649,2147483647,0),(0u32,3221225472,3221225472,1073741824,0),(0u32,4294967295,4294967295,1,0),
(0u32,3221225471,3221225471,1073741825,0),(0u32,2684354559,2684354559,1610612737,0),(1u32,0,1,1,0),
(1u32,1,1,0,1),(1u32,2,2,4294967294,1),(1u32,65536,65536,4294901760,1),
(1u32,8388608,8388608,4286578688,1),(1u32,536870912,536870912,3758096384,1),(1u32,939524096,939524096,3355443200,1),
(1u32,1073741823,1073741823,3221225473,1),(1u32,1073741824,1073741824,3221225472,1),(1u32,1073741825,1073741825,3221225471,1),
(1u32,1207959552,1207959552,3087007744,1),(1u32,1342177280,1342177280,2952790016,2),(1u32,1610612736,1610612736,2684354560,2),
(1u32,1879048192,1879048192,2415919104,4),(1u32,2013265920,2013265920,2281701376,8),(1u32,2147483646,2147483646,2147483650,536870912),
(1u32,2147483647,2147483647,2147483649,1073741824),(1u32,2147483648,2147483648,2147483648,2147483648),(1u32,2147483649,2147483649,2147483647,3221225472),
(1u32,3221225472,3221225472,1073741824,4294967295),(1u32,4294967295,0,1,4294967295),(1u32,3221225471,3221225471,1073741825,4294967295),
(1u32,2684354559,2684354559,1610612737,4294967294),(2u32,0,2,2,0),(2u32,1,2,2,1),
(2u32,2,2,0,1),(2u32,65536,65536,4294901760,1),(2u32,8388608,8388608,4286578688,1),
(2u32,536870912,536870912,3758096384,1),(2u32,939524096,939524096,3355443200,2),(2u32,1073741823,1073741823,3221225473,2),
(2u32,1073741824,1073741824,3221225472,2),(2u32,1073741825,1073741825,3221225471,2),(2u32,1207959552,1207959552,3087007744,2),
(2u32,1342177280,1342177280,2952790016,3),(2u32,1610612736,1610612736,2684354560,4),(2u32,1879048192,1879048192,2415919104,8),
(2u32,2013265920,2013265920,2281701376,16),(2u32,2147483646,2147483646,2147483650,1073741824),(2u32,2147483647,2147483647,2147483649,1610612736),
(2u32,2147483648,2147483648,2147483648,2147483648),(2u32,2147483649,2147483649,2147483647,2684354560),(2u32,3221225472,3221225472,1073741824,4294967294),
(2u32,4294967295,2,2,4294967295),(2u32,3221225471,3221225471,1073741825,4294967294),(2u32,2684354559,2684354559,1610612737,4294967292),
(65536u32,0,65536,65536,0),(65536u32,1,65536,65536,1),(65536u32,2,65536,65536,1),
(65536u32,65536,81920,0,4),(65536u32,8388608,8388608,4286578688,512),(65536u32,536870912,536870912,3758096384,32768),
(65536u32,939524096,939524096,3355443200,57344),(65536u32,1073741823,1073741823,3221225473,65536),(65536u32,1073741824,1073741824,3221225472,65536),
(65536u32,1073741825,1073741825,3221225471,65536),(65536u32,1207959552,1207959552,3087007744,81920),(65536u32,1342177280,1342177280,2952790016,98304),
(65536u32,1610612736,1610612736,2684354560,131072),(65536u32,1879048192,1879048192,2415919104,262144),(65536u32,2013265920,2013265920,2281701376,524288),
(65536u32,2147483646,2147483646,2147483650,2147450880),(65536u32,2147483647,2147483647,2147483649,2147467264),(65536u32,2147483648,2147483648,2147483648,2147483648),
(65536u32,2147483649,2147483649,2147483647,2147500032),(65536u32,3221225472,3221225472,1073741824,4294901760),(65536u32,4294967295,65536,65536,4294967295),
(65536u32,3221225471,3221225471,1073741825,4294901760),(65536u32,2684354559,2684354559,1610612737,4294836224),(8388608u32,0,8388608,8388608,0),
(8388608u32,1,8388608,8388608,1),(8388608u32,2,8388608,8388608,1),(8388608u32,65536,8388608,8388608,512),
(8388608u32,8388608,10485760,0,65536),(8388608u32,536870912,536870920,3758096392,4194304),(8388608u32,939524096,939524097,3355443202,7340032),
(8388608u32,1073741823,1073741824,3221225474,8388608),(8388608u32,1073741824,1073741824,3221225473,8388608),(8388608u32,1073741825,1073741826,3221225472,8388608),
(8388608u32,1207959552,1207959552,3087007744,10485760),(8388608u32,1342177280,1342177280,2952790016,12582912),(8388608u32,1610612736,1610612736,2684354560,16777216),
(8388608u32,1879048192,1879048192,2415919104,33554432),(8388608u32,2013265920,2013265920,2281701376,67108864),(8388608u32,2147483646,2147483646,2147483650,2147483392),
(8388608u32,2147483647,2147483647,2147483649,2147483520),(8388608u32,2147483648,2147483648,2147483648,2147483648),(8388608u32,2147483649,2147483649,2147483647,2147483776),
(8388608u32,3221225472,3221225473,1073741824,4286578688),(8388608u32,4294967295,8388608,8388608,4294967295),(8388608u32,3221225471,3221225472,1073741826,4286578688),
(8388608u32,2684354559,2684354559,1610612737,4278190080),(536870912u32,0,536870912,536870912,0),(536870912u32,1,536870912,536870912,1),
(536870912u32,2,536870912,536870912,1),(536870912u32,65536,536870912,536870912,32768),(536870912u32,8388608,536870920,536870904,4194304),
(536870912u32,536870912,671088640,0,268435456),(536870912u32,939524096,956301312,3388997632,469762048),(536870912u32,1073741823,1082130432,3238002689,536870912),
(536870912u32,1073741824,1082130432,3238002688,536870912),(536870912u32,1073741825,1082130433,3238002686,536870913),(536870912u32,1207959552,1212153856,3095396352,671088640),
(536870912u32,1342177280,1344274432,2956984320,805306368),(536870912u32,1610612736,1610874880,2685403136,1073741824),(536870912u32,1879048192,1879056384,2415951872,1610612736),
(536870912u32,2013265920,2013266176,2281702400,1879048192),(536870912u32,2147483646,2147483646,2147483650,2147483644),(536870912u32,2147483647,2147483647,2147483649,2147483646),
(536870912u32,2147483648,2147483648,2147483648,2147483648),(536870912u32,2147483649,2147483649,2147483647,2147483650),(536870912u32,3221225472,3238002688,1082130432,3758096384),
(536870912u32,4294967295,536870912,536870912,4294967295),(536870912u32,3221225471,3238002686,1082130433,3758096383),(536870912u32,2684354559,2685403132,1610874881,3221225470),
(939524096u32,0,939524096,939524096,0),(939524096u32,1,939524096,939524096,1),(939524096u32,2,939524096,939524096,2),
(939524096u32,65536,939524096,939524096,57344),(939524096u32,8388608,939524097,939524094,7340032),(939524096u32,536870912,956301312,905969664,469762048),
(939524096u32,939524096,1073741824,0,805306368),(939524096u32,1073741823,1140850688,3355443202,939524095),(939524096u32,1073741824,1140850688,3355443200,939524096),
(939524096u32,1073741825,1140850689,3355443198,939524097),(939524096u32,1207959552,1241513984,3154116608,1073741824),(939524096u32,1342177280,1358954496,2986344448,1207959552),
(939524096u32,1610612736,1612709888,2692743168,1476395008),(939524096u32,1879048192,1879113728,2416181248,1811939328),(939524096u32,2013265920,2013267968,2281709568,1979711488),
(939524096u32,2147483646,2147483646,2147483650,2147483646),(939524096u32,2147483647,2147483647,2147483649,2147483647),(939524096u32,2147483648,2147483648,2147483648,2147483648),
(939524096u32,2147483649,2147483649,2147483647,2147483649),(939524096u32,3221225472,3355443200,1140850688,3355443200),(939524096u32,4294967295,939524096,939524096,4294967295),
(939524096u32,3221225471,3355443198,1140850689,3355443199),(939524096u32,2684354559,2692743164,1612709889,2818572286),(1073741823u32,0,1073741823,1073741823,0),
(1073741823u32,1,1073741823,1073741823,1),(1073741823u32,2,1073741823,1073741823,2),(1073741823u32,65536,1073741823,1073741823,65536),
(1073741823u32,8388608,1073741824,1073741822,8388608),(1073741823u32,536870912,1082130432,1056964607,536870912),(1073741823u32,939524096,1140850688,939524094,939524095),
(1073741823u32,1073741823,1207959551,0,1073741822),(1073741823u32,1073741824,1207959552,4286578688,1073741823),(1073741823u32,1073741825,1207959552,4283432960,1073741824),
(1073741823u32,1207959552,1275068416,3221225472,1207959551),(1073741823u32,1342177280,1375731712,3019898880,1342177279),(1073741823u32,1610612736,1614807040,2701131776,1610612735),
(1073741823u32,1879048192,1879179264,2416443392,1879048192),(1073741823u32,2013265920,2013270016,2281717760,2013265920),(1073741823u32,2147483646,2147483646,2147483650,2147483646),
(1073741823u32,2147483647,2147483647,2147483649,2147483647),(1073741823u32,2147483648,2147483648,2147483648,2147483648),(1073741823u32,2147483649,2147483649,2147483647,2147483649),
(1073741823u32,3221225472,4286578688,1207959552,3221225473),(1073741823u32,4294967295,1073741823,1073741823,4294967295),(1073741823u32,3221225471,4283432960,1207959552,3221225472),
(1073741823u32,2684354559,2701131772,1614807041,2684354559),(1073741824u32,0,1073741824,1073741824,0),(1073741824u32,1,1073741824,1073741824,1),
(1073741824u32,2,1073741824,1073741824,2),(1073741824u32,65536,1073741824,1073741824,65536),(1073741824u32,8388608,1073741824,1073741823,8388608),
(1073741824u32,536870912,1082130432,1056964608,536870912),(1073741824u32,939524096,1140850688,939524096,939524096),(1073741824u32,1073741823,1207959552,8388608,1073741823),
(1073741824u32,1073741824,1207959552,0,1073741824),(1073741824u32,1073741825,1207959552,4284481536,1073741825),(1073741824u32,1207959552,1275068416,3221225472,1207959552),
(1073741824u32,1342177280,1375731712,3019898880,1342177280),(1073741824u32,1610612736,1614807040,2701131776,1610612736),(1073741824u32,1879048192,1879179264,2416443392,1879048192),
(1073741824u32,2013265920,2013270016,2281717760,2013265920),(1073741824u32,2147483646,2147483646,2147483650,2147483646),(1073741824u32,2147483647,2147483647,2147483649,2147483647),
(1073741824u32,2147483648,2147483648,2147483648,2147483648),(1073741824u32,2147483649,2147483649,2147483647,2147483649),(1073741824u32,3221225472,0,1207959552,3221225472),
(1073741824u32,4294967295,1073741824,1073741824,4294967295),(1073741824u32,3221225471,4284481536,1207959552,3221225471),(1073741824u32,2684354559,2701131772,1614807041,2684354559),
(1073741825u32,0,1073741825,1073741825,0),(1073741825u32,1,1073741825,1073741825,1),(1073741825u32,2,1073741825,1073741825,2),
(1073741825u32,65536,1073741825,1073741825,65536),(1073741825u32,8388608,1073741826,1073741824,8388608),(1073741825u32,536870912,1082130433,1056964610,536870913),
(1073741825u32,939524096,1140850689,939524098,939524097),(1073741825u32,1073741823,1207959552,11534336,1073741824),(1073741825u32,1073741824,1207959552,10485760,1073741825),
(1073741825u32,1073741825,1207959553,0,1073741826),(1073741825u32,1207959552,1275068416,3221225474,1207959553),(1073741825u32,1342177280,1375731712,3019898880,1342177281),
(1073741825u32,1610612736,1614807040,2701131776,1610612736),(1073741825u32,1879048192,1879179264,2416443392,1879048192),(1073741825u32,2013265920,2013270016,2281717760,2013265920),
(1073741825u32,2147483646,2147483646,2147483650,2147483646),(1073741825u32,2147483647,2147483647,2147483649,2147483647),(1073741825u32,2147483648,2147483648,2147483648,2147483648),
(1073741825u32,2147483649,2147483649,2147483647,2147483649),(1073741825u32,3221225472,10485760,1207959552,3221225471),(1073741825u32,4294967295,1073741825,1073741825,4294967295),
(1073741825u32,3221225471,0,1207959553,3221225470),(1073741825u32,2684354559,2701131772,1614807041,2684354558),(1207959552u32,0,1207959552,1207959552,0),
(1207959552u32,1,1207959552,1207959552,1),(1207959552u32,2,1207959552,1207959552,2),(1207959552u32,65536,1207959552,1207959552,81920),
(1207959552u32,8388608,1207959552,1207959552,10485760),(1207959552u32,536870912,1212153856,1199570944,671088640),(1207959552u32,939524096,1241513984,1140850688,1073741824),
(1207959552u32,1073741823,1275068416,1073741824,1207959551),(1207959552u32,1073741824,1275068416,1073741824,1207959552),(1207959552u32,1073741825,1275068416,1073741822,1207959553),
(1207959552u32,1207959552,1342177280,0,1342177280),(1207959552u32,1342177280,1409286144,3087007744,1476395008),(1207959552u32,1610612736,1619001344,2717908992,1677721600),
(1207959552u32,1879048192,1879310336,2416967680,1912602624),(1207959552u32,2013265920,2013274112,2281734144,2030043136),(1207959552u32,2147483646,2147483646,2147483650,2147483646),
(1207959552u32,2147483647,2147483647,2147483649,2147483647),(1207959552u32,2147483648,2147483648,2147483648,2147483648),(1207959552u32,2147483649,2147483649,2147483647,2147483649),
(1207959552u32,3221225472,1073741824,1275068416,3087007744),(1207959552u32,4294967295,1207959552,1207959552,4294967295),(1207959552u32,3221225471,1073741822,1275068416,3087007743),
(1207959552u32,2684354559,2717908988,1619001345,2617245695),(1342177280u32,0,1342177280,1342177280,0),(1342177280u32,1,1342177280,1342177280,2),
(1342177280u32,2,1342177280,1342177280,3),(1342177280u32,65536,1342177280,1342177280,98304),(1342177280u32,8388608,1342177280,1342177280,12582912),
(1342177280u32,536870912,1344274432,1337982976,805306368),(1342177280u32,939524096,1358954496,1308622848,1207959552),(1342177280u32,1073741823,1375731712,1275068416,1342177279),
(1342177280u32,1073741824,1375731712,1275068416,1342177280),(1342177280u32,1073741825,1375731712,1275068416,1342177281),(1342177280u32,1207959552,1409286144,1207959552,1476395008),
(1342177280u32,1342177280,1476395008,0,1610612736),(1342177280u32,1610612736,1627389952,2751463424,1744830464),(1342177280u32,1879048192,1879572480,2418016256,1946157056),
(1342177280u32,2013265920,2013282304,2281766912,2046820352),(1342177280u32,2147483646,2147483646,2147483650,2147483646),(1342177280u32,2147483647,2147483647,2147483649,2147483647),
(1342177280u32,2147483648,2147483648,2147483648,2147483648),(1342177280u32,2147483649,2147483649,2147483647,2147483649),(1342177280u32,3221225472,1275068416,1375731712,2952790016),
(1342177280u32,4294967295,1342177280,1342177280,4294967294),(1342177280u32,3221225471,1275068416,1375731712,2952790015),(1342177280u32,2684354559,2751463420,1627389953,2550136831),
(1610612736u32,0,1610612736,1610612736,0),(1610612736u32,1,1610612736,1610612736,2),(1610612736u32,2,1610612736,1610612736,4),
(1610612736u32,65536,1610612736,1610612736,131072),(1610612736u32,8388608,1610612736,1610612736,16777216),(1610612736u32,536870912,1610874880,1609564160,1073741824),
(1610612736u32,939524096,1612709888,1602224128,1476395008),(1610612736u32,1073741823,1614807040,1593835520,1610612735),(1610612736u32,1073741824,1614807040,1593835520,1610612736),
(1610612736u32,1073741825,1614807040,1593835520,1610612736),(1610612736u32,1207959552,1619001344,1577058304,1677721600),(1610612736u32,1342177280,1627389952,1543503872,1744830464),
(1610612736u32,1610612736,1677721600,0,1879048192),(1610612736u32,1879048192,1881145344,2424307712,2013265920),(1610612736u32,2013265920,2013331456,2281963520,2080374784),
(1610612736u32,2147483646,2147483646,2147483650,2147483647),(1610612736u32,2147483647,2147483647,2147483649,2147483647),(1610612736u32,2147483648,2147483648,2147483648,2147483648),
(1610612736u32,2147483649,2147483649,2147483647,2147483649),(1610612736u32,3221225472,1593835520,1614807040,2684354560),(1610612736u32,4294967295,1610612736,1610612736,4294967294),
(1610612736u32,3221225471,1593835520,1614807040,2684354560),(1610612736u32,2684354559,4269801472,1677721600,2415919104),(1879048192u32,0,1879048192,1879048192,0),
(1879048192u32,1,1879048192,1879048192,4),(1879048192u32,2,1879048192,1879048192,8),(1879048192u32,65536,1879048192,1879048192,262144),
(1879048192u32,8388608,1879048192,1879048192,33554432),(1879048192u32,536870912,1879056384,1879015424,1610612736),(1879048192u32,939524096,1879113728,1878786048,1811939328),
(1879048192u32,1073741823,1879179264,1878523904,1879048192),(1879048192u32,1073741824,1879179264,1878523904,1879048192),(1879048192u32,1073741825,1879179264,1878523904,1879048192),
(1879048192u32,1207959552,1879310336,1877999616,1912602624),(1879048192u32,1342177280,1879572480,1876951040,1946157056),(1879048192u32,1610612736,1881145344,1870659584,2013265920),
(1879048192u32,1879048192,1912602624,0,2080374784),(1879048192u32,2013265920,2014314496,2285895680,2113929216),(1879048192u32,2147483646,2147483646,2147483650,2147483647),
(1879048192u32,2147483647,2147483647,2147483649,2147483647),(1879048192u32,2147483648,2147483648,2147483648,2147483648),(1879048192u32,2147483649,2147483649,2147483647,2147483649),
(1879048192u32,3221225472,1878523904,1879179264,2415919104),(1879048192u32,4294967295,1879048192,1879048192,4294967292),(1879048192u32,3221225471,1878523904,1879179264,2415919104),
(1879048192u32,2684354559,1870659584,1881145344,2281701376),(2013265920u32,0,2013265920,2013265920,0),(2013265920u32,1,2013265920,2013265920,8),
(2013265920u32,2,2013265920,2013265920,16),(2013265920u32,65536,2013265920,2013265920,524288),(2013265920u32,8388608,2013265920,2013265920,67108864),
(2013265920u32,536870912,2013266176,2013264896,1879048192),(2013265920u32,939524096,2013267968,2013257728,1979711488),(2013265920u32,1073741823,2013270016,2013249536,2013265920),
(2013265920u32,1073741824,2013270016,2013249536,2013265920),(2013265920u32,1073741825,2013270016,2013249536,2013265920),(2013265920u32,1207959552,2013274112,2013233152,2030043136),
(2013265920u32,1342177280,2013282304,2013200384,2046820352),(2013265920u32,1610612736,2013331456,2013003776,2080374784),(2013265920u32,1879048192,2014314496,2009071616,2113929216),
(2013265920u32,2013265920,2030043136,0,2130706432),(2013265920u32,2147483646,2147483646,2147483650,2147483647),(2013265920u32,2147483647,2147483647,2147483649,2147483647),
(2013265920u32,2147483648,2147483648,2147483648,2147483648),(2013265920u32,2147483649,2147483649,2147483647,2147483649),(2013265920u32,3221225472,2013249536,2013270016,2281701376),
(2013265920u32,4294967295,2013265920,2013265920,4294967288),(2013265920u32,3221225471,2013249536,2013270016,2281701376),(2013265920u32,2684354559,2013003776,2013331456,2214592512),
(2147483646u32,0,2147483646,2147483646,0),(2147483646u32,1,2147483646,2147483646,536870912),(2147483646u32,2,2147483646,2147483646,1073741824),
(2147483646u32,65536,2147483646,2147483646,2147450880),(2147483646u32,8388608,2147483646,2147483646,2147483392),(2147483646u32,536870912,2147483646,2147483646,2147483644),
(2147483646u32,939524096,2147483646,2147483646,2147483646),(2147483646u32,1073741823,2147483646,2147483646,2147483646),(2147483646u32,1073741824,2147483646,2147483646,2147483646),
(2147483646u32,1073741825,2147483646,2147483646,2147483646),(2147483646u32,1207959552,2147483646,2147483646,2147483646),(2147483646u32,1342177280,2147483646,2147483646,2147483646),
(2147483646u32,1610612736,2147483646,2147483646,2147483647),(2147483646u32,1879048192,2147483646,2147483646,2147483647),(2147483646u32,2013265920,2147483646,2147483646,2147483647),
(2147483646u32,2147483646,2147483646,0,2147483647),(2147483646u32,2147483647,2147483647,2147483649,2147483647),(2147483646u32,2147483648,2147483648,2147483648,2147483648),
(2147483646u32,2147483649,2147483649,2147483647,2147483649),(2147483646u32,3221225472,2147483646,2147483646,2147483650),(2147483646u32,4294967295,2147483646,2147483646,3758096384),
(2147483646u32,3221225471,2147483646,2147483646,2147483650),(2147483646u32,2684354559,2147483646,2147483646,2147483649),(2147483647u32,0,2147483647,2147483647,0),
(2147483647u32,1,2147483647,2147483647,1073741824),(2147483647u32,2,2147483647,2147483647,1610612736),(2147483647u32,65536,2147483647,2147483647,2147467264),
(2147483647u32,8388608,2147483647,2147483647,2147483520),(2147483647u32,536870912,2147483647,2147483647,2147483646),(2147483647u32,939524096,2147483647,2147483647,2147483647),
(2147483647u32,1073741823,2147483647,2147483647,2147483647),(2147483647u32,1073741824,2147483647,2147483647,2147483647),(2147483647u32,1073741825,2147483647,2147483647,2147483647),
(2147483647u32,1207959552,2147483647,2147483647,2147483647),(2147483647u32,1342177280,2147483647,2147483647,2147483647),(2147483647u32,1610612736,2147483647,2147483647,2147483647),
(2147483647u32,1879048192,2147483647,2147483647,2147483647),(2147483647u32,2013265920,2147483647,2147483647,2147483647),(2147483647u32,2147483646,2147483647,2147483647,2147483647),
(2147483647u32,2147483647,2147483647,0,2147483647),(2147483647u32,2147483648,2147483648,2147483648,2147483648),(2147483647u32,2147483649,0,2147483647,2147483649),
(2147483647u32,3221225472,2147483647,2147483647,2147483649),(2147483647u32,4294967295,2147483647,2147483647,3221225472),(2147483647u32,3221225471,2147483647,2147483647,2147483649),
(2147483647u32,2684354559,2147483647,2147483647,2147483649),(2147483648u32,0,2147483648,2147483648,2147483648),(2147483648u32,1,2147483648,2147483648,2147483648),
(2147483648u32,2,2147483648,2147483648,2147483648),(2147483648u32,65536,2147483648,2147483648,2147483648),(2147483648u32,8388608,2147483648,2147483648,2147483648),
(2147483648u32,536870912,2147483648,2147483648,2147483648),(2147483648u32,939524096,2147483648,2147483648,2147483648),(2147483648u32,1073741823,2147483648,2147483648,2147483648),
(2147483648u32,1073741824,2147483648,2147483648,2147483648),(2147483648u32,1073741825,2147483648,2147483648,2147483648),(2147483648u32,1207959552,2147483648,2147483648,2147483648),
(2147483648u32,1342177280,2147483648,2147483648,2147483648),(2147483648u32,1610612736,2147483648,2147483648,2147483648),(2147483648u32,1879048192,2147483648,2147483648,2147483648),
(2147483648u32,2013265920,2147483648,2147483648,2147483648),(2147483648u32,2147483646,2147483648,2147483648,2147483648),(2147483648u32,2147483647,2147483648,2147483648,2147483648),
(2147483648u32,2147483648,2147483648,2147483648,2147483648),(2147483648u32,2147483649,2147483648,2147483648,2147483648),(2147483648u32,3221225472,2147483648,2147483648,2147483648),
(2147483648u32,4294967295,2147483648,2147483648,2147483648),(2147483648u32,3221225471,2147483648,2147483648,2147483648),(2147483648u32,2684354559,2147483648,2147483648,2147483648),
(2147483649u32,0,2147483649,2147483649,0),(2147483649u32,1,2147483649,2147483649,3221225472),(2147483649u32,2,2147483649,2147483649,2684354560),
(2147483649u32,65536,2147483649,2147483649,2147500032),(2147483649u32,8388608,2147483649,2147483649,2147483776),(2147483649u32,536870912,2147483649,2147483649,2147483650),
(2147483649u32,939524096,2147483649,2147483649,2147483649),(2147483649u32,1073741823,2147483649,2147483649,2147483649),(2147483649u32,1073741824,2147483649,2147483649,2147483649),
(2147483649u32,1073741825,2147483649,2147483649,2147483649),(2147483649u32,1207959552,2147483649,2147483649,2147483649),(2147483649u32,1342177280,2147483649,2147483649,2147483649),
(2147483649u32,1610612736,2147483649,2147483649,2147483649),(2147483649u32,1879048192,2147483649,2147483649,2147483649),(2147483649u32,2013265920,2147483649,2147483649,2147483649),
(2147483649u32,2147483646,2147483649,2147483649,2147483649),(2147483649u32,2147483647,0,2147483649,2147483649),(2147483649u32,2147483648,2147483648,2147483648,2147483648),
(2147483649u32,2147483649,2147483649,0,2147483647),(2147483649u32,3221225472,2147483649,2147483649,2147483647),(2147483649u32,4294967295,2147483649,2147483649,1073741824),
(2147483649u32,3221225471,2147483649,2147483649,2147483647),(2147483649u32,2684354559,2147483649,2147483649,2147483647),(3221225472u32,0,3221225472,3221225472,0),
(3221225472u32,1,3221225472,3221225472,4294967295),(3221225472u32,2,3221225472,3221225472,4294967294),(3221225472u32,65536,3221225472,3221225472,4294901760),
(3221225472u32,8388608,3221225473,3221225472,4286578688),(3221225472u32,536870912,3238002688,3212836864,3758096384),(3221225472u32,939524096,3355443200,3154116608,3355443200),
(3221225472u32,1073741823,4286578688,3087007744,3221225473),(3221225472u32,1073741824,0,3087007744,3221225472),(3221225472u32,1073741825,10485760,3087007744,3221225471),
(3221225472u32,1207959552,1073741824,3019898880,3087007744),(3221225472u32,1342177280,1275068416,2919235584,2952790016),(3221225472u32,1610612736,1593835520,2680160256,2684354560),
(3221225472u32,1879048192,1878523904,2415788032,2415919104),(3221225472u32,2013265920,2013249536,2281697280,2281701376),(3221225472u32,2147483646,2147483646,2147483650,2147483650),
(3221225472u32,2147483647,2147483647,2147483649,2147483649),(3221225472u32,2147483648,2147483648,2147483648,2147483648),(3221225472u32,2147483649,2147483649,2147483647,2147483647),
(3221225472u32,3221225472,3087007744,0,1073741824),(3221225472u32,4294967295,3221225472,3221225472,1),(3221225472u32,3221225471,3087007744,10485760,1073741825),
(3221225472u32,2684354559,2680160255,1593835524,1610612737),(4294967295u32,0,4294967295,4294967295,0),(4294967295u32,1,0,4294967295,4294967295),
(4294967295u32,2,2,4294967294,4294967295),(4294967295u32,65536,65536,4294901760,4294967295),(4294967295u32,8388608,8388608,4286578688,4294967295),
(4294967295u32,536870912,536870912,3758096384,4294967295),(4294967295u32,939524096,939524096,3355443200,4294967295),(4294967295u32,1073741823,1073741823,3221225473,4294967295),
(4294967295u32,1073741824,1073741824,3221225472,4294967295),(4294967295u32,1073741825,1073741825,3221225471,4294967295),(4294967295u32,1207959552,1207959552,3087007744,4294967295),
(4294967295u32,1342177280,1342177280,2952790016,4294967294),(4294967295u32,1610612736,1610612736,2684354560,4294967294),(4294967295u32,1879048192,1879048192,2415919104,4294967292),
(4294967295u32,2013265920,2013265920,2281701376,4294967288),(4294967295u32,2147483646,2147483646,2147483650,3758096384),(4294967295u32,2147483647,2147483647,2147483649,3221225472),
(4294967295u32,2147483648,2147483648,2147483648,2147483648),(4294967295u32,2147483649,2147483649,2147483647,1073741824),(4294967295u32,3221225472,3221225472,1073741824,1),
(4294967295u32,4294967295,4294967295,0,1),(4294967295u32,3221225471,3221225471,1073741825,1),(4294967295u32,2684354559,2684354559,1610612737,2),
(3221225471u32,0,3221225471,3221225471,0),(3221225471u32,1,3221225471,3221225471,4294967295),(3221225471u32,2,3221225471,3221225471,4294967294),
(3221225471u32,65536,3221225471,3221225471,4294901760),(3221225471u32,8388608,3221225472,3221225470,4286578688),(3221225471u32,536870912,3238002686,3212836863,3758096383),
(3221225471u32,939524096,3355443198,3154116607,3355443199),(3221225471u32,1073741823,4283432960,3087007744,3221225472),(3221225471u32,1073741824,4284481536,3087007744,3221225471),
(3221225471u32,1073741825,0,3087007743,3221225470),(3221225471u32,1207959552,1073741822,3019898880,3087007743),(3221225471u32,1342177280,1275068416,2919235584,2952790015),
(3221225471u32,1610612736,1593835520,2680160256,2684354560),(3221225471u32,1879048192,1878523904,2415788032,2415919104),(3221225471u32,2013265920,2013249536,2281697280,2281701376),
(3221225471u32,2147483646,2147483646,2147483650,2147483650),(3221225471u32,2147483647,2147483647,2147483649,2147483649),(3221225471u32,2147483648,2147483648,2147483648,2147483648),
(3221225471u32,2147483649,2147483649,2147483647,2147483647),(3221225471u32,3221225472,3087007744,4284481536,1073741825),(3221225471u32,4294967295,3221225471,3221225471,1),
(3221225471u32,3221225471,3087007743,0,1073741826),(3221225471u32,2684354559,2680160255,1593835524,1610612738),(2684354559u32,0,2684354559,2684354559,0),
(2684354559u32,1,2684354559,2684354559,4294967294),(2684354559u32,2,2684354559,2684354559,4294967292),(2684354559u32,65536,2684354559,2684354559,4294836224),
(2684354559u32,8388608,2684354559,2684354559,4278190080),(2684354559u32,536870912,2685403132,2684092415,3221225470),(2684354559u32,939524096,2692743164,2682257407,2818572286),
(2684354559u32,1073741823,2701131772,2680160255,2684354559),(2684354559u32,1073741824,2701131772,2680160255,2684354559),(2684354559u32,1073741825,2701131772,2680160255,2684354558),
(2684354559u32,1207959552,2717908988,2675965951,2617245695),(2684354559u32,1342177280,2751463420,2667577343,2550136831),(2684354559u32,1610612736,4269801472,2617245696,2415919104),
(2684354559u32,1879048192,1870659584,2413821952,2281701376),(2684354559u32,2013265920,2013003776,2281635840,2214592512),(2684354559u32,2147483646,2147483646,2147483650,2147483649),
(2684354559u32,2147483647,2147483647,2147483649,2147483649),(2684354559u32,2147483648,2147483648,2147483648,2147483648),(2684354559u32,2147483649,2147483649,2147483647,2147483647),
(2684354559u32,3221225472,2680160255,2701131772,1610612737),(2684354559u32,4294967295,2684354559,2684354559,2),(2684354559u32,3221225471,2680160255,2701131772,1610612738),
(2684354559u32,2684354559,2617245695,0,1879048193),(2518994197u32,1577542095,2533704498,2504283896,2339291104),(12778700u32,3683633717,3683633752,611333614,4287941896),(2907633889u32,4128669008,2907617865,2907649913,245185185),
(1486554538u32,1008474401,1499252540,1471318064,1426506267),(3940567379u32,1007664385,1004977996,3284616522,3964033400),(575586875u32,1896067455,1896078010,2398910396,1673827874),
(3700951517u32,285535886,3711477679,3690425355,4134272776),(4134175955u32,1871250714,1871250485,2423716353,3665774665),(9703824u32,2328190387,2328190387,1966776909,4233616979),
(1822546888u32,2173266559,2173266855,2121701033,2154747265),(1867057003u32,2893098917,1864027178,1870086828,2338218483),(2447541434u32,2928750387,2445068663,2450014205,1939533780),
(3376128429u32,3106413998,3065742093,1126615741,1035145757),(1203955221u32,805586585,1222769630,1170330735,936071839),(856606804u32,2421702852,2421884022,1873445614,2528483814),
(2113552709u32,2159494279,2159526312,2135505050,2147860852),(2842422222u32,2189954969,2189954736,2105012094,2121331841),(3723614662u32,1391365109,1388729180,2900966258,3393354588),
(3251833762u32,1804338485,1803409473,2489699799,2505066272),(704835711u32,2388331103,2388351607,1906656697,2540729899),(2782448523u32,3026778332,2733836738,2843548328,1666894487),
(2256510509u32,1240681041,2256515604,2256505414,2233591908),(99752069u32,1502051828,1502052824,2792916464,173100949),(994807311u32,1807317715,1808057953,2488389819,1769209462),
(61267174u32,305424607,305595475,3989713557,16823658),(596498382u32,595918817,730426328,137755456,338216877),(3049008734u32,4044554626,3048816992,3049200476,327292727),
(3624077057u32,2500649295,2500518320,1794187026,1575197729),(1068321613u32,1725915803,1727970610,2571106300,1723587620),(1218779806u32,444020523,1220474747,1217084865,519874432),
(2925622149u32,2908090402,2782638548,945560344,1651070444),(1542656834u32,1377854948,1614860685,1439023264,1737498184),(2894060591u32,100386903,2894062622,2894058560,4146464546),
(268880391u32,3765610067,3774054292,537801454,4162417975),(1886369759u32,1702461296,1892110294,1880629224,2041238392),(387862926u32,802148013,811191407,3507747717,260337748),
(55990896u32,3019926212,3019926641,1275041513,4223566725),(1107843857u32,1681305575,1683935571,2616291717,1699267208),(3227114360u32,2472326862,2471814076,1822127648,1820933453),
(969440291u32,1108771867,1190838828,3315299309,1012278286),(4061581267u32,2191750796,2191750796,2103216500,1935572727),(2741506913u32,3259513607,2727122705,2755891121,1523324141),
(2814413489u32,808683492,2818854368,2810113650,3079367179),(999856619u32,1120186904,1212710791,3322885563,1067179335),(2849422716u32,2760494854,2673691505,1354964848,1762819247),
(845405464u32,1545034914,1550482315,2755379783,1337205518),(1708792475u32,68708462,1708792510,1708792440,187987996),(2742780734u32,298482616,2742875613,2742685855,3740294948),
(1251869007u32,3300429453,1201162724,1299176876,3104304471),(4284742864u32,4155117353,4155116393,139848983,1335647),(3117265271u32,106338261,3117276234,3117254308,4174382586),
(2456907706u32,3543344101,2456802846,2457012566,1685197398),(1306860770u32,2937302619,3224495712,1474224150,2692771452),(2296610759u32,4247103736,2296610759,2296610759,357476338),
(1341709737u32,272721490,1341988623,1341430851,406814867),(2462986270u32,1872260094,1758279736,2395828488,2227461219),(3513803945u32,3827207712,3485205528,3546857761,321650449),
(2512993084u32,2573198922,2470221616,2587004974,2018073531),(3511782150u32,3771804048,3470594023,3572037182,379014530),(3354324931u32,3080364764,3046530765,1153577514,1081558421),
(3140788377u32,1212796824,924909348,2974843060,2998834385),(1935129095u32,2323215539,2353701741,1989751848,2179053735),(2761083546u32,958663055,2770668339,2751498753,2867964630),
(1138606684u32,3687935704,1125833034,1151380334,3606521093),(3320609285u32,2203812785,2203812745,2091154471,2085563597),(3911710966u32,2702920327,2702696067,1591822709,750629977),
(8338898u32,2891511593,2891511593,1403455703,4281499314),(2631314567u32,1743306782,1683232354,2520861459,2322972227),(1462294046u32,789889074,1470200864,1454387228,1179251169),
(135832882u32,2406979832,2406979866,1887987498,3714157500),(1929529801u32,3564838682,1929518005,1929541597,2477449268),(3216994212u32,3122231419,3035395088,994831954,1180087959),
(715797579u32,1597838051,1600633780,2699924974,1244153476),(1888989190u32,3461766886,1888949612,1889028768,2512175803),(1849134043u32,3026874892,1847615679,1850652407,2378160565),
(3960448488u32,3653615779,3636966752,624702490,193436358),(383124450u32,1741494117,1741522117,2553501179,1028982542),(4273861643u32,3975867683,3975865570,319097500,6093357),
(3226349625u32,2121761305,2121761303,2173205989,2173355497),(2375207773u32,709269899,2375218295,2375197251,2512660522),(3195344504u32,2989187668,2930964168,1225730280,1346350174),
(1023222160u32,3931684819,1020258191,1026186129,3949535068),(2625739372u32,3290661464,2622630005,2628848739,1636706981),(28857180u32,1815115002,1815115002,2479852294,100144141),
(692873875u32,4133107334,692395776,693351974,4193298801),(3980256107u32,1395139181,1394917727,2899606661,3813251208),(857295209u32,360055227,863021445,851568973,264880802),
(1444668280u32,257690302,1444778365,1444558195,434948343),(1900141867u32,584283217,1900152953,1900130781,1684565243),(4013156089u32,1780686708,1780681796,2514275676,3376903619),
(1732904010u32,1074315970,1735010133,1730797887,1733427138),(1936597959u32,3438865984,1936575374,1936620544,2409808745),(2980745116u32,1855962499,1854083746,2437126044,2366139780),
(2221769272u32,3560625980,2221769178,2221769366,2032670248),(3739544978u32,4131520713,3738563989,3740525967,84974143),(1076336264u32,383351717,1078131831,1074540697,385573058),
(1677361170u32,2830840210,1645340228,1693551856,2422397023),(3656803185u32,643658743,245283648,3519838141,3920809140),(1016321232u32,3765946233,1000525247,1032117217,3792977381),
(2009585335u32,1539249370,2009777788,2009392882,2070103311),(3736083571u32,1871839371,1871801229,2423089783,2677543717),(4115162698u32,3967689734,3957857996,315880844,52637809),
(556997070u32,3128216701,3137863194,1176397088,3631014644),(318151333u32,3749805776,3764408869,559764613,4132283507),(232900653u32,1199022333,1199276741,3096199371,264286714),
(2482426108u32,3787489885,2482400516,2482451700,1419488220),(1985623065u32,2430248497,1981876555,1989369575,2189002164),(1508818749u32,286461187,1508901888,1508735610,508354228),
(2178943961u32,3129351566,2178943954,2178943968,2119225684),(1605349941u32,2090385425,2090386429,2204582875,2118836405),(1475466705u32,300245562,1475659906,1475273504,501230073),
(203777662u32,2580509490,2580511688,1714460004,3780883411),(3320734036u32,3673909398,3293433447,3348034625,540095644),(3003677639u32,2833808112,2771803242,1352385268,1646104013),
(4076017157u32,868340073,867540417,3425827567,4123143024),(3236505739u32,1476900890,1445762373,2802244207,2832898384),(1536094698u32,2175456905,2175456928,2119510414,2162326183),
(2483356004u32,2559431270,2451961164,2545817649,2027643197),(3892351042u32,1949876706,1949876194,2345090078,2676935772),(1897826529u32,3626151344,1897810284,1897842774,2580575165),
(3780740331u32,1680043298,1679934339,2614815039,3124575626),(4049871736u32,4053611838,4009842870,4164383184,54996622),(2117894356u32,240143573,2117894356,2117894356,2015366984),
(1843230988u32,1585774846,1850843412,1835618564,1990804899),(2979657087u32,1048738133,3040515028,2935794581,3002158218),(2995095783u32,972184118,3036815220,2953376346,3080647866),
(139850498u32,4052867172,4057765572,246998524,4263849201),(3433063124u32,2270762769,2270761313,2024203071,1985560267),(3725476223u32,2021122621,2021122303,2273844357,2388231690),
(2387223225u32,1391540412,2387940338,2386506112,2306237751),(1519875533u32,2945091686,1421440000,1590833562,2590409312),(3566683382u32,1871681535,1871588072,2423192298,2593900994),
(4067071760u32,2444592702,2444591785,1850373677,860204326),(1414832818u32,3345803127,1396850593,1432815043,2999493711),(1070007161u32,1785295679,1786329666,2510705604,1783799033),
(3568602649u32,2742501701,2739540861,1549504755,1222188377),(415719047u32,1191547386,1194052846,3105925370,477926022),(643998809u32,883840849,941850676,3471462853,498294080),
(1892089791u32,326073728,1892090743,1892088839,1246974422),(97567611u32,671013949,671110784,3624072326,57168176),(3389755077u32,1804896408,1804439135,2489613615,2573435452),
(1717602185u32,1542489286,1742641186,1692563184,1918967045),(1331729487u32,3994855079,1331343606,1332115368,3864482192),(4234794538u32,2838351622,2838351322,1456615374,102118040),
(1658623256u32,939223602,1660718060,1656528452,1572158312),(1187270758u32,2178744646,2178744653,2116222657,2175050363),(2151557828u32,2697881489,2151557828,2151557828,2145430321),
(2530754334u32,2279180512,2278842655,2015448927,2101199284),(3863610353u32,202656694,3867970920,3859249786,4219732986),(2469023393u32,4222849660,2469023383,2469023403,253991361),
(2657086040u32,3033187212,2645333649,2668838431,1742834905),(1131689227u32,3642556321,1116079365,1147299089,3579302050),(3227061790u32,2505964418,2504938640,1787977100,1786583403),
(1972625653u32,192305780,1972625681,1972625625,1147342892),(339258304u32,577514135,595219847,3735158873,180352284),(410302210u32,3998342892,370302330,434126663,4184541267),
(2894415441u32,729675933,2900440598,2888390284,3217112878),(555648044u32,103821860,555803792,555492296,53305443),(1022647104u32,3844039670,1015435647,1029858561,3866002036),
(1376870577u32,3231403568,1344588407,1409152747,2924501211),(693630124u32,686288965,824177272,318785136,422800514),(680038117u32,1381402296,1385876271,2918038975,990314066),
(1190036917u32,612931070,1203179285,1176894549,733109171),(3639688021u32,2426580067,2426518391,1868325553,1659783826),(2169672187u32,318450200,2169672187,2169672187,2223114114),
(4124006988u32,3578517496,3577943393,715875697,108466259),(3292905047u32,3703455979,3269297780,3316512314,541081054),(1373529770u32,1040134375,1402883271,1344176269,1352800792),
(920131398u32,1032369896,1115316550,3418794358,881748320),(2584288645u32,3812019966,2584210233,2584367057,1178977030),(458939619u32,3681759642,3743457292,672996972,4045246516),
(717812089u32,3342343899,3419715186,997858691,3693713547),(3810965542u32,4192615638,3810821280,3811109804,44746309),(3697149231u32,4178055909,3696891221,3697407241,62337104),
(1235360640u32,1068089271,1301056366,1131370276,1231957368),(3697271048u32,2980715722,2974620626,1308156478,845841108),(2570140275u32,1619895495,2608336086,2541040648,2350912680),
(2334223950u32,1770094354,2337110599,2331337301,2206415160),(3224893804u32,1146637726,954766504,3051476876,3151159902),(2725927557u32,3491278704,2721758531,2730096583,1299237054),
(4095820334u32,629689130,627660091,3663249127,4183623461),(718065980u32,1991673758,1991676523,2303296303,1906941693),(3643526417u32,2992570059,2984795444,1294622622,883007937),
(3803222518u32,734350677,689804880,3516070822,3962556776),(2423599759u32,3390872362,2423372214,2423827304,1787557815),(653469852u32,1862101453,1862162688,2432927078,1653077768),
(721371230u32,1305307486,1316838756,3001191080,964465441),(3980354572u32,1144363460,1143478412,3149718788,3940084768),(1661797367u32,1989477424,1989939508,2305951956,2081531334),
(97460792u32,1387475580,1387477433,2907493569,141258958),(480594712u32,3383871374,3403356756,930581304,3889735705),(3214968705u32,2341603022,2341568726,1953329978,1955264441),
(1952141635u32,3826112289,1952140618,1952142652,2605810946),(1909073103u32,2511692614,1895878968,1917434931,2223146537),(867047424u32,3912188976,859900995,874193853,4010170029),
(2698647224u32,3571649685,2695733994,2701560454,1250261295),(25382860u32,3524016723,3524016992,770950842,4278537631),(606263015u32,488098442,681398456,520817757,266137310),
(4205840287u32,4145504336,4139999800,143958424,12391351),(1879792272u32,1193666597,1880040458,1879544086,1910438308),(3636398773u32,3629808096,3498885706,254052008,393566683),
(2490283283u32,1429949625,2497220473,2483346093,2363421577),(3658822752u32,1685063176,1684835157,2609676101,2962190622),(644899844u32,1564280268,1566172820,2732579580,1139958524),
(4159802567u32,1037680158,1037612772,3257219752,4164437496),(3452586722u32,2389780215,2389738396,1905145262,1821012534),(4279146874u32,2515114696,2515114696,1779852600,51797182),
(1980234749u32,3204361034,1980216306,1980253192,2310450690),(3430466716u32,2238222869,2238222500,2056744058,2032504617),(3202770545u32,926291709,3311917152,3138969778,3344514193),
(3944899984u32,107562331,3945639867,3944160101,4262601468),(2294128913u32,4173381139,2294128911,2294128915,941692501),(629332911u32,2042287576,2042287792,2252679936,1961617170),
(4188132979u32,1322739999,1322734396,2972221694,4151730867),(1621712909u32,489394573,1621882326,1621543492,1007484146),(2048394734u32,2526711397,2048306322,2048483146,2179043004),
(816480825u32,2664855933,2665991809,1631247239,2899371542),(784607951u32,1417605466,1425347248,2885103612,1133004714),(590420536u32,2892953100,2895886965,1404948061,3353922054),
(4052363488u32,2291991729,2291991690,2002975528,1481968647),(262877944u32,3625835165,3633529084,673957345,4133201269),(1800988264u32,3023228324,1797894559,1804081969,2404012984),
(2284011839u32,4148078717,2284011833,2284011845,1118059344),(917465709u32,2980515833,3011312967,1343712938,3134513610),(1437900710u32,1744756505,1751979146,2564582113,1902947373),
(2393621735u32,243747502,2393622059,2393621411,3214222855),(3412799419u32,1468626724,1455434272,2815860204,3016254681),(2349542602u32,3362211859,2349510660,2349574544,1910196564),
(195158595u32,822628679,823104780,3472814718,135066282),(3877433381u32,4007682181,3855943750,3905531912,110140825),(1799168260u32,2718931526,1784552104,1812861872,2329463068),
(3221345522u32,48016347,3221346405,3221344639,4246957417),(2584773708u32,4077139524,2584770653,2584776763,551205259),(1568091944u32,487525238,1568755007,1567428881,948162620),
(1280903392u32,1518174961,1569965353,2838593166,1678524695),(2829051316u32,2256484223,2256468479,2038467329,2084102546),(838072017u32,3880748412,828237696,847906338,3995759861),
(153339254u32,3449167740,3449373505,846005321,4177161956),(2430692418u32,170393114,2430692694,2430692142,3634765554),(2193848166u32,1407707144,2193848356,2193847976,2176441018),
(772482520u32,1258505619,1273231344,3051187402,967477549),(407259096u32,1169309015,1171550102,3127899368,458322244),(3251039469u32,9173620,3251039470,3251039468,4286113786),
(3829067904u32,3348931937,3340784745,936252238,403883794),(2034295915u32,3485474659,2034295387,2034296443,2305438393),(1787701149u32,1141210258,1789276822,1786125476,1827462444),
(3918926571u32,864085006,857359677,3424156961,4016276014),(3620939334u32,3714699658,3532132107,3795614466,359187531),(3619954857u32,4263944872,3619954142,3619955572,18610727),
(1308444141u32,2496029734,2499696958,1802604786,2396481902),(3157139822u32,833349292,3197704985,3116574659,3384142550),(2099681889u32,119303957,2099681889,2099681889,1707662450),
(4143788683u32,1884359214,1884359166,2410608034,3658270427),(2697126842u32,1589037309,3348810608,2625832623,2432579674),(1023293996u32,16567640,1023294011,1023293981,15818779),
(1138844354u32,979914887,1217054083,1029338365,1064609037),(1439973862u32,1503219941,1612766326,3041083448,1747317849),(2540370692u32,1618898930,2568302081,2521521928,2339181141),
(3078696877u32,70543026,3078698111,3078695643,4206395550),(2282611455u32,1338943226,2282676201,2282546709,2249000758),(1212794167u32,1928657789,1928793582,2366445300,1963999193),
(1339452875u32,3737899984,1334627434,1343227798,3471031708),(3474370679u32,1887723735,1887687234,2407207060,2523163964),(3637231062u32,611688237,3867326982,3526037332,3927213181),
(437854035u32,4040858029,424658366,451049704,4190963976),(3340036062u32,2222651793,2222651508,2072315218,2058464930),(3971631138u32,3062985778,3062509178,1231504918,407467592),
(2106792538u32,3946441454,2106792538,2106792538,2275467789),(3200180923u32,424694206,3202966857,3197394989,3856294913),(1417371293u32,1729605472,1742693706,2578450058,1891908038),
(60971070u32,3391673102,3391678297,903299389,4243820804),(2042200360u32,3076241450,2042195935,2042204785,2233668740),(443172314u32,433498065,505444054,240023588,173491843),
(722132702u32,334937315,730483372,713782032,213878144),(760613210u32,1781904328,1782122826,2513281466,1630340698),(2896833199u32,1582839098,1487751826,2667526151,2531996615),
(2414775248u32,363307719,2414776696,2414773800,3025012638),(3266886722u32,2649660858,2646180011,1641825591,1627989678),(247950849u32,234569885,281349712,187119306,53545063),
(3248173404u32,1350815806,1299082451,2913965550,2964195320),(955062302u32,2709849518,2719209264,1594477524,2817257320),(427336741u32,3250453549,3256190575,1050250773,3877625196),
(468593813u32,3235411340,3243726933,1067871549,3833404680),(3409651303u32,1098787307,1016719114,3142623151,3369675753),(4122726264u32,2021680870,2021680868,2273286424,2992846846),
(2246188971u32,2167624020,2167614872,2127334128,2145737242),(4079215350u32,2768623795,2768600367,1526320073,400105929),(1504419778u32,889026685,1511230342,1497609214,1337185509),
(2774482381u32,1636782326,1536983461,2615426879,2426216834),(2401809367u32,3464558448,2401770470,2401848264,1790879011),(1156721310u32,1362405707,1416705010,3020931769,1457891324),
(438825689u32,2706123644,2706527087,1589247095,3434067362),(3124751402u32,1607588210,1578751735,2677901573,2637417155),(3870713408u32,3845298828,3790897254,302984912,171932209),
(3598572729u32,1269901632,1259931404,3015095436,3390734123),(4234156818u32,2041864100,2041864100,2253103196,3615199986),(2106744347u32,2599656551,2106743701,2106744993,2163331394),
(26444447u32,2979521114,2979521135,1315446203,4259945618),(763042590u32,2245323432,2245323648,2049644080,2282751462),(407562621u32,1714521071,1714556236,2580481390,1028326139),
(4038130472u32,867586270,865851575,3425646331,4086561051),(4288728063u32,2017629608,2017629608,2277337688,4242717028),(1805941379u32,374469302,1805954323,1805928435,1142114864),
(1810971859u32,2384956010,2401612292,1919635096,2216120709),(3060277246u32,914288705,3094346764,3029877238,3209625581),(1046756833u32,1562357210,1577447864,2747700740,1540223199),
(100115457u32,42429193,100944049,99006112,3691344),(3976693663u32,326078288,163100536,3905682472,4200683665),(2916910158u32,4137938630,2916896397,2916923919,237043235),
(224123035u32,4285540842,224122844,224123226,4293065377),(2311844665u32,1065192095,2311860527,2311828803,2313022027),(799422026u32,2381424806,2381440831,1913558515,2482660527),
(326804087u32,3965463283,4172704592,395262914,4197900799),(958156390u32,2638557050,2640945332,1658798528,2695629624),(395525028u32,2275439827,2275439888,2019527530,2529984890),
(3051118842u32,1556522683,1513996026,2695917956,2616439586),(795731254u32,1813295996,1813422393,2481797697,1675550594),(1136379162u32,3847140368,1132870330,1139887994,3809972530),
(3847957880u32,2008139042,2008138617,2286827829,2514296136),(3957042728u32,634033012,616660734,3643562006,4100852940),(1777294162u32,3611824484,1777151318,1777437006,2735759553),
(1984059462u32,3420196214,1984053246,1984065678,2358400215),(356395244u32,687468477,698463450,3618493792,217119329),(4183839522u32,719985412,719878999,3574875471,4226052599),
(926780978u32,3802806702,904404126,944340963,3874164645),(1953416797u32,3370003601,1953401302,1953432292,2377318762),(1246139528u32,1050950561,1307550576,1161497408,1231502261),
(2710551446u32,2089976161,2089975237,2204990211,2176705896),(3869367331u32,2955540315,2954133196,1338019862,580919115),(3476361845u32,3951248657,3471656646,3481067044,242697934),
(160507867u32,228102996,238972581,4081825443,31890854),(1395259250u32,2267297820,2267320684,2027692340,2226390693),(989853548u32,2124305282,2124305283,2170662015,2122373431),
(1288556453u32,572988794,1293879441,1283233465,807399176),(1166757312u32,2665294683,2672395721,1636773651,2611411885),(2522556365u32,3368272578,2522057134,2523055596,1700776565),
(2960438727u32,3596209516,2951555407,2970556656,962580485),(3385304566u32,3111753533,3069558877,1123570240,1021887446),(2385447763u32,9560453,2385447763,2385447763,4248937608),
(3268674310u32,422685312,3274120622,3263227998,3887685086),(3885197781u32,3878722118,3814851086,219577464,145292549),(3765742322u32,2207170343,2207170335,2087796945,2026308883),
(1676708761u32,1006283982,1678785318,1673568486,1643234366),(915515927u32,584248451,950219420,870117110,485330113),(3699902874u32,4195499785,3699776473,3700029275,53540180),
(1659304247u32,548509957,1659589124,1659019370,1191208717),(3612875639u32,2392626817,2392609090,1902322752,1733626633),(1001140204u32,1615531187,1618591091,2682496013,1552363901),
(4211791466u32,3590854982,3590822908,704080240,52174377),(3412236532u32,2361843909,2361818074,1933097552,1888128177),(2197290052u32,1996325564,2197388037,2197192067,2154206326),
(2891273913u32,707228244,2896597580,2885950246,3241223604),(2491754928u32,571887587,2491837562,2491672294,2794559389),(759561148u32,2004885323,2004888721,2290085371,1927768327),
(3857427893u32,3122771886,3119584540,1169008064,491059277),(2471485249u32,1795731647,2605768322,2415059384,2247635689),(3352915486u32,1363843906,1346750726,2914030210,3062405358),
(3419315956u32,1605517001,1599124417,2684030348,2886328277),(4155754740u32,3178893925,3178856279,1116035725,151370785),(1489690369u32,986884863,1501039025,1478341713,1407524878),
(1434865770u32,1679820362,1694002001,2641411449,1861831704),(4188837062u32,3543940207,3543853316,750940198,68077899),(3317088215u32,2025375592,2025372959,2269589071,2279907690),
(3411635430u32,1719019455,1718190380,2575118766,2665749740),(2477048880u32,3930358200,2477043010,2477054750,1149008625),(1844537019u32,1321749174,1846474576,1842599462,1925107604),
(3226974115u32,3201732620,3078698479,715808300,1089942908),(1314307628u32,1543510096,1603651547,2811598651,1700827701),(2675182688u32,171310200,2675184952,2675180424,3942207925),
(3486615936u32,1111116435,1076800755,3149535181,3448393409),(3136486086u32,4010241715,3135834531,3137137641,336462244),(3079187630u32,1404524151,1324833180,2819424224,2744772701),
(3191686427u32,3759216977,3183367856,3200004998,565042740),(1627082531u32,3254194557,1623403369,1630761693,2678149847),(3282108447u32,433825247,3288251005,3275965889,3883432827),
(4245849428u32,4099896670,4099653491,194827447,8055530),(3903413300u32,3182527372,3180603645,1110516197,414852563),(432898955u32,3430390348,3442559677,876746277,3956358608),
(800089720u32,2689702068,2693814862,1609378022,2963250251),(4285240965u32,4218437864,4218431155,76522723,691900),(676960873u32,2635633437,2636180663,1659881085,2979430016),
(3197355387u32,198368305,3197480681,3197230093,4089415386),(3009828297u32,2238237474,2238234248,2056726596,2082494270),(4250702388u32,2783192592,2783192551,1511774663,77399147),
(4124863068u32,2440480136,2440479862,1854486886,637209085),(189942275u32,3895987799,3902953367,404299125,4231085822),(1798769547u32,569042780,1798850792,1798688302,1492240310),
(2698995090u32,3343384537,2689852816,2708137364,1480475724),(872523366u32,328793258,876506699,868540033,249152265),(2578687955u32,1311462492,2586116726,2571259184,2456560759),
(2097255924u32,2057202655,2098104659,2095662378,2143624306),(1998209224u32,1072645705,1998225541,1998192907,1997996676),(528624261u32,994520976,1010267361,3316192705,491447594),
(4103488975u32,2371877508,2371877453,1923089733,955620216),(3221841009u32,3769387769,3213850344,3237206802,525297650),(561548332u32,3438605876,3478329663,896085207,3849754357),
(388371160u32,2502813949,2502828590,1792167988,3150932926),(79309932u32,1541260084,1541260526,2753707654,143646277),(555234738u32,995305817,1014378511,3318734173,510650882),
(273873227u32,2367123065,2367123342,1927844508,3010225719),(2278817509u32,3746512984,2278817231,2278817787,1888209549),(2895825112u32,4177054537,2895820901,2895829323,183358744),
(158124191u32,3368277710,3368502167,926914043,4166947221),(985146083u32,1750436454,1751138953,2545233341,1708044117),(2102360306u32,410229379,2102360307,2102360305,2026752555),
(253345142u32,1910379404,1910379801,2384588289,1140705097),(1033817259u32,1747434482,1748327103,2548425435,1729301623),(74270725u32,1839018965,1839018976,2455948342,268524445),
(3650378994u32,3812100299,3597021918,3730592807,273621581),(3453037082u32,4007612110,3450348688,3455725476,222523722),(3836642259u32,915753492,900405902,3363866214,3914623650),
(3857212800u32,2652689739,2652589924,1642177742,955743659),(3237928481u32,1656130525,1652197206,2634903452,2645844802),(3921588618u32,2200104553,2200104552,2094862742,1991468897),
(1589121525u32,3977493654,1589008100,1589234950,3678617710),(627736175u32,181719379,629220602,626251748,103801135),(3921497137u32,2976455401,2975634817,1317691311,498427983),
(1747473052u32,4039976249,1747469777,1747476327,3534985848),(4171551027u32,4108694609,4097318122,174896200,21189469),(2082032505u32,3766650799,2082032498,2082032512,2279666547),
(1071090016u32,2810347122,2835344912,1501231652,2811754280),(2575345166u32,2615141570,2528134504,2671870616,1968816257),(782183307u32,3158415132,3189079181,1167216213,3443822608),
(668685106u32,1326344468,1334657966,2976936326,921429515),(782545094u32,2407729191,2407759181,1887268095,2540836208),(213182455u32,2593821688,2593824460,1701148380,3769793057),
(1724537055u32,1289100206,1731267004,1717807106,1836228811),(2861472793u32,2772281185,2678144347,1343442263,1753551840),(2603361391u32,2320533479,2319267961,1973168299,2081314125),
(4123606824u32,3072616278,3072580006,1222314746,208897526),(2441689624u32,2071965292,2071859387,2222896099,2167570228),(3788458544u32,1775261860,1775211149,2519654725,2936057504),
(2854965525u32,1348985591,3039193112,2766255887,2629557043),(3800396018u32,2703492755,2702774645,1590756431,976035894),(453610078u32,3548565194,3578081634,775918542,4001482764),
(283195863u32,1635544676,1635564664,2659442608,627223027),(706318264u32,1251431079,1262021538,3054126676,895417976),(2013672898u32,2039548201,2047480325,2264011192,2134071411),
(1324564859u32,451123513,1326370784,1322758934,618644949),(2743152715u32,2169848043,2169848031,2125119241,2135535277),(1045344426u32,152913739,1045446478,1045242374,147386240),
(884854533u32,3857831387,872155584,897553482,3945630393),(4086571184u32,4270793969,4086563961,4086578407,4265026),(735389432u32,729690805,866757846,292504624,473952111),
(3755131792u32,3397485079,3363189499,863186637,451241391),(3801146579u32,3124924890,3119226919,1164344435,559232989),(3210420857u32,4233636477,3210419514,3210422200,62216259),
(4265059689u32,3125391459,3125391387,1169575765,33293330),(2698730435u32,22838708,2698730438,2698730432,4249939118),(1063856207u32,2347370975,2347402536,1947627882,2348659681),
(1834764812u32,1021702552,1835187461,1834342163,1817330014),(2770689147u32,2259773443,2259751214,2035171624,2086861617),(515926547u32,464195079,580251926,433440287,222059713),
(1730755035u32,675446120,1731025690,1730484380,1456045171),(3120866194u32,1015025237,3230225785,3051507252,3172176708),(555891465u32,3673267519,3827806352,723013349,3968596405),
(185520581u32,1389894950,1389920000,2905097396,270868858),(1122378908u32,1288916949,1361260818,3107947762,1354534105),(326614026u32,3000701426,3001190830,1294755274,3856497333),
(1508285265u32,2916590119,1369757897,1593494078,2578900054),(543581347u32,8380586,543581355,543581339,4242518),(3292820971u32,2280449984,2280446980,2014514308,1999037558),
(289197583u32,457888851,474809323,3859046193,120687728),(2805282107u32,2327015825,2326727724,1967663370,2043680653),(1227641650u32,4142171924,1227616195,1227667105,4100972685),
(4177398554u32,2734059916,2734057852,1560905316,222872629),(3032514159u32,1960674643,1960582499,2334200509,2281581171),(2429356697u32,2690979532,2421175119,2437538275,2005056700),
(4051431393u32,3613573246,3610935164,678755968,146113492),(4069513854u32,3041368650,3041255991,1253485987,278621687),(1367263230u32,3446670833,1356187741,1378338719,3145114368),
(4280400314u32,3977565257,3977564759,317401541,4028118),(1815138209u32,2111006334,2111008480,2183963108,2136432266),(1465556786u32,330147468,1465808389,1465305183,526272850),
(3350257345u32,3416796988,3246716511,3614645388,751953725),(4279709794u32,137184898,137179674,4157777174,4293030544),(1520630927u32,3092609718,1487776742,1553485112,2664098673),
(3299589571u32,746977912,3352116321,3247062821,3609325714),(1140158348u32,58648147,1140159368,1140157328,62817393),(280358751u32,2357637953,2357638254,1937329644,2949735708),
(211111527u32,2724535611,2724556773,1570452847,3885718842),(3158571457u32,2350460530,2350364401,1944410637,1960610230),(1876476078u32,1652333231,1881806081,1862872408,2023174649),
(545204314u32,300581002,557611115,532797513,153371789),(2909681419u32,2786216357,2697553194,1363780545,1720649969),(504669302u32,2566082750,2566182375,1728984171,3041433561),
(2420070815u32,4196573420,2420070785,2420070845,389704590),(3057213101u32,2155292496,2155292496,2139674800,2141084846),(3160939806u32,3019655844,2937597082,1148159958,1354013197),
(2931792689u32,3555461191,2925460339,2938125039,1039642272),(3983483287u32,1265072660,1264642358,3029464334,3880906855),(2225975776u32,1743950467,2226008329,2225943223,2175531629),
(151369574u32,3045500296,3045525055,1249491759,4094362141),(2691943107u32,95813014,2691943983,2691942231,4104964174),(2963878893u32,3027057354,2861250396,3236947084,1528324452),
(3245085247u32,807118299,3313100076,3199147945,3510218946),(3666445392u32,828867416,739494104,3409632700,3826663725),(3358759518u32,3986401514,3355425747,3362110743,254283757),
(96593211u32,964053041,964067438,3330928652,84545242),(676497633u32,3537647024,3730668834,851126680,3844756226),(3379880411u32,173350616,3380186137,3379574685,4158733602),
(3608609509u32,1248146848,1238803918,3037477518,3429632617),(2426312651u32,2427140132,2387768316,3143608064,2075188374),(753461076u32,223765402,755210865,751711287,145842072),
(2065525213u32,3709240398,2065525169,2065525257,2297783175),(3825760966u32,2044730291,2044730227,2250236941,2386805346),(451630916u32,87544042,451790566,451471266,34003145),
(2873279947u32,4280046208,2873279946,2873279948,24223821),(300730917u32,3394976497,3398082882,903097184,4051258328),(1641484484u32,2902593509,1618432705,1664536263,2482824489),
(2991805114u32,1519000223,1446895259,2718611984,2608793039),(3611183466u32,182398840,3611936296,3610430636,4184712018),];
#[rustfmt::skip]
pub static SPQ8: &[(&[(u8,u8,bool)],u32,u8)] = &[
(&[(56,60,false),(11,29,true),(244,235,false),(217,140,true),(188,231,false),(221,216,true),(185,64,false),],4294951021u32,144),
(&[(199,190,true),(138,9,true),(125,159,false),(231,162,true),(20,214,true),(44,136,true),],4294778824u32,130),
(&[(52,10,false),(207,28,false),(29,159,false),(18,2,false),(136,189,false),(206,237,false),(62,130,true),],159006u32,126),
(&[(229,122,false),(197,20,false),(33,95,true),(60,114,false),(33,15,true),(222,147,false),],519u32,8),
(&[(7,237,false),(249,38,false),(179,44,false),(209,254,true),(164,29,true),(157,144,true),(24,16,false),],4294927795u32,135),
(&[(242,253,false),],42u32,1),
(&[(110,186,true),(171,12,false),(80,190,true),(174,235,false),(130,173,false),],234492u32,127),
(&[(188,29,true),(68,112,false),],20520u32,114),
(&[(168,17,true),(12,232,true),],2192u32,34),
(&[(100,102,false),(235,2,false),(124,208,true),(0,78,false),],77270u32,124),
(&[(97,113,true),(9,251,false),(201,64,false),(242,81,true),(37,105,true),(182,243,false),(135,46,false),(38,68,false),],4294892923u32,132),
(&[(184,69,true),(64,206,true),(231,176,true),(116,104,false),(70,160,true),],90176u32,125),
(&[(225,76,false),(64,170,true),(236,213,false),(94,212,true),],10500u32,101),
(&[(231,254,true),(53,87,true),(254,155,false),],4294961752u32,181),
(&[(65,133,false),(194,101,true),(109,251,false),(150,147,false),(215,74,false),],4294962228u32,184),
(&[(106,254,true),(180,19,true),(114,8,false),(26,132,true),(146,97,true),],63912u32,124),
(&[(127,37,true),(39,183,false),(118,64,false),(124,128,true),(139,240,true),(209,250,true),],2147483648u32,128),
(&[(22,120,false),(128,169,false),(132,241,false),],2147483648u32,128),
(&[(114,36,false),(9,13,true),(45,57,true),(117,173,false),],4294933702u32,136),
(&[(172,163,false),],12688u32,105),
(&[(47,55,true),(128,185,false),],2147483648u32,128),
(&[(54,184,true),(171,4,false),(184,255,false),(19,47,true),],3083u32,48),
(&[(86,210,true),(190,23,true),(226,143,false),(133,72,false),(245,238,true),(201,0,false),(57,109,true),(228,127,true),],44758u32,121),
(&[(246,51,true),(74,162,true),(70,184,true),(223,84,false),(72,78,false),(206,119,true),(118,60,false),(248,175,false),],72598u32,124),
(&[(226,17,true),],510u32,8),
(&[(185,236,true),],4294965736u32,232),
(&[(100,48,false),(131,44,false),(86,136,true),(158,39,true),(169,246,true),(166,71,true),(220,221,false),],10216u32,100),
(&[(166,131,false),(235,136,true),(112,26,false),(125,189,false),(52,34,false),(130,221,false),(215,206,true),],137958u32,126),
(&[(84,204,true),(21,73,true),(159,80,false),(44,72,false),(255,248,true),(48,124,false),(244,71,true),(34,120,false),],61638u32,124),
(&[(152,153,false),(105,89,true),(159,140,true),],4294927600u32,135),
(&[(36,2,false),(99,201,false),(117,67,true),(191,48,false),(193,162,true),(148,97,true),],4294949372u32,143),
(&[(37,139,false),(169,186,true),(4,16,false),(1,167,false),],4294943494u32,140),
(&[(117,133,false),(218,175,false),(18,104,false),],4294601740u32,129),
(&[(7,155,false),],4294966120u32,238),
(&[(227,8,false),(40,242,true),],328u32,5),
(&[(214,159,false),(68,160,true),(44,172,true),(137,74,false),(254,15,true),(93,51,true),(10,82,false),],4294941288u32,139),
(&[(141,64,false),(121,43,true),],4294917248u32,134),
(&[(164,17,true),(240,167,false),(176,121,true),(158,219,false),(111,189,false),(110,64,false),(126,248,true),(71,21,true),],83378u32,125),
(&[(78,60,false),(111,65,true),],4294956448u32,155),
(&[(152,147,false),(5,171,false),(253,102,false),(89,71,true),(33,47,true),(98,124,false),(249,78,false),],179855u32,126),
(&[(231,12,false),(143,146,true),(200,235,false),(232,237,false),(119,101,true),],4294818868u32,130),
(&[(122,106,false),(61,177,false),(211,84,false),(79,165,false),(19,109,true),],133830u32,126),
(&[(206,65,true),(216,151,false),(33,63,true),(247,176,true),(20,148,true),],12837u32,105),
(&[(5,219,false),(20,138,true),(222,111,true),(107,73,true),(130,135,false),(185,130,true),(230,229,false),],1151173u32,127),
(&[(125,111,true),(89,239,false),(38,108,false),(110,132,true),(29,43,true),(228,9,true),(195,252,true),],4294837463u32,130),
(&[(149,148,true),(217,14,false),(222,119,true),(55,35,true),(38,100,false),(193,30,false),],4294936951u32,137),
(&[(37,69,true),(174,95,true),(13,223,false),(11,221,false),],9048u32,98),
(&[(7,161,false),(87,35,true),(108,98,false),],27524u32,117),
(&[(70,2,false),(72,132,true),(242,117,true),],87896u32,125),
(&[(113,157,false),(9,121,true),(111,223,false),(117,217,false),],4294893352u32,132),
(&[(80,106,false),(103,227,false),(167,16,false),(16,158,true),(239,190,true),(188,177,false),],20724u32,114),
(&[(88,248,true),(169,120,false),(213,104,false),(121,159,false),(153,10,false),],4294814736u32,130),
(&[(118,146,true),(215,66,false),(148,53,true),(236,171,false),(216,79,true),],122484u32,126),
(&[(132,93,true),],124928u32,126),
(&[(201,32,false),(160,223,false),(100,200,true),(76,162,true),],22336u32,115),
(&[(71,11,true),(23,235,false),(203,204,true),(115,41,true),(252,249,false),],4294948795u32,143),
(&[(218,115,true),(83,181,false),(22,144,true),(205,164,true),(118,64,false),],32788u32,120),
(&[(11,149,false),(202,241,false),(128,189,false),(60,76,false),(34,174,true),(151,100,false),(70,154,true),(146,151,false),],2147483648u32,128),
(&[(3,97,true),(174,245,false),(17,97,true),],4294965676u32,231),
(&[(143,164,true),(22,44,false),(163,118,false),(237,248,true),(4,138,true),(171,136,true),(41,7,true),],4294826129u32,130),
(&[(244,213,false),(135,190,true),(196,13,true),(102,42,false),(135,226,true),(201,20,false),],4294912164u32,133),
(&[(45,53,true),(90,208,true),(66,234,true),(111,1,true),(203,192,true),],1039u32,16),
(&[(47,169,false),(154,243,false),(140,89,true),(241,146,true),(79,219,false),(244,213,false),],34332u32,120),
(&[(191,118,false),(65,247,false),(247,68,false),],4294936486u32,137),
];
#[rustfmt::skip]
pub static SPQ32: &[(&[(u32,u32,bool)],u32)] = &[
(&[(1105084u32,263868933,true),(2300557742u32,3396087133,true),],2341418106),
(&[(791167228u32,2810425213,true),(2801234445u32,1769324457,false),(2535381035u32,1647677275,true),(1758573920u32,2530561546,false),],2277087760),
(&[(2053445253u32,3402948072,true),(1176248463u32,2476071694,false),(1536136926u32,2296446579,true),],2070425785),
(&[(1226929875u32,516481278,true),(3302725730u32,2468116434,true),],2502882802),
(&[(3904441980u32,4062471008,false),(1578707905u32,809224662,true),(507996306u32,1060471491,false),],2980920703),
(&[(203534713u32,1288473691,true),(1331172740u32,1177371823,false),(883376077u32,1125917426,true),(1968098875u32,2233384295,true),(3679171822u32,1149491207,true),],2133966703),
(&[(1245580228u32,3354789587,false),(1487947234u32,1266556393,false),(1686237797u32,2717567169,false),(3417313098u32,2993028564,true),],2386137229),
(&[(4262273683u32,3066559510,false),(2062678658u32,3334797815,false),],2246096399),
(&[(1066238945u32,1168261286,true),(2167776188u32,3168708603,false),(3337497212u32,32958760,false),(1122602215u32,1206879806,false),(4227972639u32,320068259,false),(1435825725u32,3957846161,false),(1504021318u32,1790759376,true),(3913917195u32,59282061,false),],2129097413),
(&[(1682450038u32,825486266,true),(3539547624u32,3534404995,false),],2788225061),
(&[(3337447335u32,530429096,true),],475107214),
(&[(2354027203u32,2944783670,false),(3225712314u32,866128087,false),(272982972u32,2679932539,true),],2011736241),
(&[(114687072u32,4246425496,true),(3369148921u32,2630082042,true),(848237640u32,4083554400,false),(3681717704u32,41425619,false),(4191268826u32,2109258245,true),],1696187009),
(&[(2085507926u32,3148405360,false),(373307627u32,3687572058,false),(2050835416u32,3546074975,true),(611213763u32,134655424,true),(3075666426u32,2274192025,false),(4050309856u32,2162868037,true),],2200736381),
(&[(2143742190u32,1289789119,false),(1456429794u32,3511041239,false),(4110525476u32,215887468,false),(2330461730u32,1516510894,true),(3627798697u32,3321539912,false),(867524742u32,2400512967,false),],2144600068),
(&[(2614346843u32,1723340051,true),(2594529082u32,287873796,false),(4104672932u32,3549572873,true),(2199236357u32,3668895003,true),(388005229u32,2199045847,false),(3329345399u32,1125128505,true),(3418335013u32,896774443,true),(488766000u32,1470838212,true),],2237737697),
(&[(3969464774u32,408730165,true),(1740603933u32,1348590169,true),(2700192178u32,3694028385,true),],2415240802),
(&[(3466702333u32,1059336678,true),],819830355),
(&[(1384172740u32,2905898077,true),(2860424162u32,2371542613,true),(3427863124u32,474070336,false),(3428922470u32,3592695694,true),(1527959705u32,569635704,false),(3451687563u32,3347982702,false),],2279869768),
(&[(541993688u32,2344943757,false),(1089391839u32,525059718,true),],2539480591),
(&[(2061902662u32,1962147456,true),(684972367u32,3039284541,true),(4264516348u32,3251125065,true),],2161320725),
(&[(754413001u32,476631378,false),(4004271192u32,3977190128,true),(1170122484u32,1462822585,false),(4024366118u32,2309259342,false),(1150774651u32,1554546017,true),(2046192560u32,2569497447,true),],2111240568),
(&[(3647718669u32,621277639,false),(1660589115u32,2948272083,false),],2496207062),
(&[(2552520989u32,2467417759,false),(685210903u32,2795599405,true),(1758802942u32,2869274137,true),(3805726787u32,1267668243,true),(4084919270u32,3526895537,false),(2485685001u32,385693791,true),(3601152068u32,3173442356,false),],2034612756),
(&[(4057561808u32,3077864485,true),(2900397222u32,3497043007,true),(992527906u32,2985778990,false),(723202916u32,1340693506,false),(2969873190u32,2009639920,true),(2970285290u32,3310263171,false),],2042986076),
(&[(1233186980u32,2712754245,true),],1681900899),
(&[(3525271029u32,2412690958,false),(574466739u32,3859356966,false),(1629265041u32,3367739880,true),],1751754868),
(&[(976649432u32,1107568161,true),(856916577u32,328408357,true),(2581362235u32,1192960023,true),],1774118284),
(&[(3770351515u32,2206141604,true),],2267761497),
(&[(4279683506u32,2704197793,false),(2095813706u32,3753513442,true),(1778275259u32,1131815388,true),],2044916736),
(&[(4215920804u32,2952258069,true),(2840349824u32,649065497,true),(1064975594u32,472953363,true),],1023199127),
(&[(1642671692u32,1787358992,false),],1986660279),
(&[(583322889u32,867509971,false),(818525422u32,1851186183,true),(4197378207u32,3429855886,true),(2664500404u32,493028269,false),],2565758531),
(&[(4175208637u32,4016740028,true),(3507134472u32,2727458632,false),(2298427178u32,1431192516,true),(3716303839u32,3804256392,true),(1611380109u32,3957023142,true),(4121899864u32,429898558,false),(3189314271u32,1494120250,false),(3603295646u32,2418721221,false),],2051021475),
(&[(1160065724u32,1023825881,false),(3029335468u32,3473017175,true),(2048410804u32,772921661,true),(3223814692u32,1816380448,false),(478207295u32,3013833541,true),],2281999411),
(&[(2286619339u32,3036433950,false),(1218933344u32,3064898692,true),(2689852u32,2807567914,false),],2034682414),
(&[(3799973484u32,552081552,true),(2205489976u32,2421047054,false),(1119182257u32,1246067530,false),(2234781946u32,496174683,true),(4289628922u32,443689327,true),(518086480u32,2663205358,true),(3380624556u32,3357775829,false),(862788145u32,3078712389,true),],2132895203),
(&[(4050535084u32,958117161,true),(2141308691u32,4218888285,true),(1253080815u32,373507538,true),],2058651053),
(&[(893376366u32,1456321344,false),(1841848406u32,1999447318,false),(2297228329u32,1411456945,false),(3295308653u32,769901819,false),(325064073u32,1077319650,true),(1841339273u32,4289779966,true),(3922584962u32,4064632521,false),],2106476633),
(&[(2741720627u32,1317039199,true),],1706264460),
(&[(476586666u32,752031855,true),(3752672468u32,4053652397,false),],3977720133),
(&[(3623827009u32,3817830509,true),(3050260774u32,4231683636,false),(3882271687u32,1851793280,true),(3515701760u32,726712500,true),(823915757u32,3146864708,false),],1292382310),
(&[(1047098253u32,2892816938,false),(2956017932u32,37544078,true),(2495952890u32,175375125,true),(2324706191u32,4154986536,false),],2931306522),
(&[(4162752853u32,571365687,true),(2876291285u32,2463812836,true),(3735497405u32,3705105320,true),(2297130721u32,3758432380,false),(2089389910u32,1382648264,true),],2186068421),
(&[(388423350u32,3498049163,false),(1187042737u32,913971290,false),(3063602975u32,1113705825,true),],1334059416),
(&[(867711319u32,3543268581,false),(1320257872u32,2917187138,false),(1745273185u32,3524048035,false),(1511648320u32,2825834392,true),(2329277487u32,808891399,true),(531806494u32,3319290860,true),(3126131643u32,3060915340,true),],1905487439),
(&[(365211433u32,3780103223,true),(397052115u32,2285472002,false),(1204537701u32,99919799,false),(4131335614u32,1197866085,true),(3226459264u32,333079353,true),(1922387468u32,4257376144,true),],2562985507),
(&[(3992551168u32,241257982,true),(3527090116u32,3243645179,false),],748598241),
(&[(750680552u32,611483419,true),(3841182751u32,549768263,true),(2465747639u32,2688282578,true),(1769238420u32,1473897035,true),(696329161u32,1719661518,true),(1675246998u32,2532977773,true),(2060675315u32,2653328098,true),],2108339185),
(&[(2719421204u32,1620146226,false),(1837555438u32,3968968915,false),],2416203339),
(&[(2986034448u32,2984245146,true),(1956201064u32,3719686892,true),(3461915405u32,630944011,true),(542110115u32,3301402240,true),(2188984733u32,3315758174,false),],2100207974),
(&[(112532450u32,1210632533,true),],4165087130),
(&[(1692319485u32,1105665216,true),(1015803772u32,2997004194,true),(115863993u32,1628794906,false),(3940072130u32,3222666039,true),(3000599227u32,3111649150,false),],2601215923),
(&[(737042260u32,269539050,true),(943927324u32,3255054716,false),(494444114u32,527678446,true),(662526359u32,2258577124,true),(1160495530u32,1077329065,false),(2095932967u32,2078266667,true),(2831516801u32,3790933960,true),],2150766658),
(&[(3218515636u32,539240185,false),],3752969440),
(&[(3771297957u32,457730820,false),(3984133927u32,3942044921,false),(1598206302u32,704881596,true),(974203052u32,46178813,false),(141467009u32,2409431290,true),(1701145651u32,2535770667,true),],2001076157),
(&[(2190233741u32,2119486316,false),(1317667081u32,4229986123,true),(53129519u32,3938406285,false),(4031872566u32,2059178314,false),(107768093u32,88561295,false),(1468414037u32,1365737829,true),],2148497990),
(&[(150871018u32,1487822173,true),(464413834u32,3910621891,false),],4032202643),
(&[(2226655667u32,2032364880,false),(3854546421u32,278599646,true),(2691393053u32,538154897,false),(3823369111u32,820525472,true),(1822670352u32,3180297580,false),(483592295u32,3058325431,false),(1496748869u32,1074695971,true),(4219749320u32,3045374287,true),],2155391745),
(&[(2252351691u32,2800482906,false),(3882381144u32,3160041862,true),(118336876u32,1906928950,false),],2088638845),
(&[(4226244836u32,3684570917,true),],4255568754),
(&[(2156225495u32,788954320,true),(1962111201u32,2824506944,false),(1036078858u32,3827322644,false),(3428233887u32,3628423226,false),(2160705458u32,3167453261,true),(151094277u32,3949471309,true),(1384795275u32,881400530,true),(2926927967u32,449084767,true),],2163611056),
(&[(2781418794u32,694324608,true),(2494186506u32,4086780418,false),],1159090721),
(&[(1945826071u32,2577474353,true),(1351648749u32,937525158,true),(803384752u32,3447063787,false),(1983845318u32,1101880417,true),(729167524u32,3152802761,false),(4187760130u32,1044045518,true),(1026234754u32,2193977137,true),],2100398940),
];
#[rustfmt::skip]
pub static SPQ16: &[(&[(u16,u16,bool)],u16)] = &[
(&[(21236,13137,true),(65253,24664,false),(64333,23547,false),(5883,5654,false),(48121,27854,true),],28311),
(&[(54576,8858,true),],6038),
(&[(10350,11710,true),(30945,28240,false),(38697,58439,true),(3007,26216,false),],32293),
(&[(48836,60601,false),(22646,18758,false),(21272,62398,true),(1422,11781,true),(21767,24173,true),(40206,33204,true),],32954),
(&[(25247,51098,true),(9760,6764,false),(18710,4,false),(45470,42365,true),(32101,15071,false),],32043),
(&[(19814,31356,false),(29839,51622,true),(29254,46882,false),(14077,51664,true),(29667,22468,true),],31462),
(&[(34526,52307,true),(20537,4825,false),(6877,54696,true),(2839,58561,false),(19346,61829,false),(50852,2601,true),(14109,8755,true),(39870,30985,true),],32011),
(&[(44729,38308,true),],36456),
(&[(29787,46707,true),],30453),
(&[(56478,3751,false),],63480),
(&[(63898,51945,false),(53242,46309,false),(9225,55809,true),(9158,9217,true),(33001,30632,true),],32738),
(&[(62111,54970,true),(16916,30096,true),(25033,64330,false),(20584,61128,true),(60895,452,true),(39678,21067,true),],35734),
(&[(35621,51059,true),(44821,36107,true),(6392,41161,false),(61911,9204,true),],34615),
(&[(35769,1262,true),(39589,4304,true),(36788,18347,false),],36303),
(&[(36233,43218,true),(20949,8758,false),(10985,42236,true),(8680,54699,false),],34744),
(&[(3860,54794,false),(37812,64915,false),],64328),
(&[(51282,6466,false),(52743,50779,true),(20397,25714,false),(63154,15327,false),(64080,63908,true),(28781,10189,false),],28821),
(&[(20969,25354,false),(56498,25483,false),(9087,56569,false),(14538,21051,true),],26819),
(&[(54056,41614,true),(60663,65262,true),(32702,64193,false),(31846,12574,false),],33965),
(&[(40291,4761,false),(40757,35659,true),(33996,51909,false),(53528,19130,true),(23646,23910,false),(3260,58789,false),],36854),
(&[(7495,54461,false),],60592),
(&[(30027,53601,true),],28945),
(&[(30121,12546,false),(41023,58047,false),(1691,23638,false),(29324,40297,true),(33231,5388,false),(58530,42987,false),(50360,45873,true),],28816),
(&[(31847,42335,true),(19162,37071,false),(9862,38731,true),(39424,26932,false),(38739,65213,false),(20816,29170,true),(12466,29779,true),(3635,1263,false),],32258),
(&[(29596,57979,true),(1709,38368,true),(49414,23812,false),(50143,1432,true),(19040,48372,true),],25084),
(&[(46786,62255,true),(48183,22159,false),(51777,54677,false),(18836,28679,true),(46709,39001,true),],35536),
(&[(54197,41810,false),(3213,9172,true),(42626,2383,true),(3532,41175,false),],18282),
(&[(43767,5218,false),(3355,38849,false),(64283,53805,true),(47660,25688,false),(55001,63284,false),(15909,34585,true),(63711,41710,true),],30836),
(&[(59517,51437,false),(60340,26979,true),(36307,1032,false),(30776,33480,true),(59878,60341,false),(1920,12687,false),(43112,11064,false),(45308,37021,false),],32683),
(&[(63850,6680,false),(60760,61058,true),(9328,64568,false),(20255,17473,true),(20724,6997,true),(33867,52611,false),],31257),
(&[(49188,22180,true),(28143,13044,true),],40225),
(&[(55388,38124,true),(29332,58737,true),(45470,40829,true),(40785,45103,true),(41270,13300,true),(44018,35365,true),(13089,2823,true),],34290),
(&[(54038,2352,false),],63912),
(&[(47127,28839,false),],36108),
(&[(44673,29084,true),(46883,25741,false),],29930),
(&[(37759,17305,false),(59796,48455,true),(49238,55894,false),(39494,8434,true),(9707,1376,false),(63224,28437,true),(39774,59368,true),],37428),
(&[(22837,52423,false),(23127,59171,true),(56289,16406,false),(19420,3147,true),(58098,31159,false),(20169,7700,false),(52694,40909,false),(38965,60997,true),],36358),
(&[(42709,22232,true),],26876),
(&[(26354,1727,false),(1412,57487,false),],4620),
(&[(48752,21772,false),(28831,38846,true),(41587,1527,false),(1572,25384,false),(31981,27988,false),(23703,4590,true),(20421,12826,false),(40431,60692,false),],32553),
(&[(21985,40202,false),(52625,58442,false),],37150),
(&[(47619,54711,false),],12816),
(&[(55877,63153,false),(20174,43475,false),(36048,53705,false),(42442,45569,true),(19007,47979,true),(15284,59075,false),(40777,30263,true),(24509,36418,false),],31238),
(&[(1008,21495,false),(3345,2891,true),(40798,25568,true),(2949,40658,true),(13125,11363,true),(7702,52650,true),],29288),
(&[(53747,36496,true),],38346),
(&[(35231,21836,false),(23235,63670,true),(41034,7562,true),],34276),
(&[(3697,59437,true),(50812,4848,true),(57740,56655,true),(30755,61971,true),(60145,7524,false),(29282,58374,false),(25514,11245,false),(9827,48879,false),],12668),
(&[(28244,55176,true),(3827,63534,false),(51358,36495,false),(13446,31599,true),(38817,14542,true),(38893,46466,true),(33429,39632,true),],33011),
(&[(42822,44936,true),(18434,25618,false),(9934,22275,true),(30159,38628,true),(24156,58336,true),(27735,34127,true),(10550,740,true),],32415),
(&[(50621,19318,false),(19400,53599,true),(3167,63879,false),],52610),
(&[(57557,34388,false),(47100,64403,false),(35993,23488,true),(37821,7130,true),],31251),
(&[(31850,24082,false),(50594,12457,false),(50101,19826,false),(55246,42465,false),(33627,33949,false),(42197,40668,true),(47092,61339,false),(37585,50100,true),],32711),
(&[(43047,53943,false),(14007,54554,false),],16653),
(&[(49646,10221,false),(39839,49512,false),(11715,37208,false),(2682,51438,true),(1346,59336,true),],48209),
(&[(13382,27566,true),(13432,1552,false),(4448,61250,false),(13128,4398,false),(14773,37510,true),(21187,30886,true),(6124,707,false),(55254,505,false),],34035),
(&[(63452,57139,true),(39189,35175,true),],33654),
(&[(38502,30410,true),(53946,24479,false),(36009,12272,true),],32011),
(&[(52879,28882,true),],27266),
(&[(58439,591,true),(30380,45377,true),(2227,24674,false),(39206,50580,true),(16353,54238,true),(42262,50140,true),(10377,24728,true),],30947),
(&[(39233,36915,true),(60844,59767,true),],34396),
(&[(61025,6653,false),(6347,58938,false),(61732,23494,true),(53628,7646,true),(21921,36170,false),(47673,33037,true),(54065,10967,false),(27136,53972,true),],33004),
(&[(58151,21793,true),(63660,16477,true),],12644),
(&[(5205,36669,true),(16081,49900,true),(51345,35648,false),(56602,48672,false),(63630,42751,false),(51550,844,false),(42978,60461,true),],29608),
(&[(45724,27897,false),(53952,13669,true),(46507,49664,false),(42351,997,false),(4763,17022,false),],36487),
];
