//! Tests for `ratchet_stdlib::bcd_complex` (BCD
//! double-dabble conversion, digitwise BCD add/sub/cmp,
//! complex Q-format arithmetic).
//!
//! Equivalence judge: decimal/`u128` goldens — exhaustive
//! bin->BCD->bin round-trip over all `u16` inputs (D=5)
//! and all values below 10^4 with overflow checks (D=4);
//! BCD add/sub exhaustive over all valid 2-digit operand
//! pairs x carry/borrow-in, randomized at D=8/19 against
//! `u128`; invalid-digit directed corners. Complex ops
//! against an exact `i128` golden (single RNE rounding,
//! saturate) over directed corners including `i32::MIN`
//! and deterministic randomized operands at several
//! `frac` values; mul3 bit-identical to mul.

use ratchet::Bits;
use ratchet_stdlib::bcd_complex::pure;

fn digits_of<const D: usize>(v: u128) -> [Bits<4>; D] {
    let mut d = [Bits::<4>::ZERO; D];
    let mut v = v;
    for slot in d.iter_mut() {
        *slot = Bits::<4>::from_u64((v % 10) as u64);
        v /= 10;
    }
    d
}

fn value_of<const D: usize>(d: [Bits<4>; D]) -> u128 {
    let mut v = 0u128;
    for i in (0..D).rev() {
        v = v * 10 + d[i].to_u64() as u128;
    }
    v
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

#[test]
fn bin_to_bcd_exhaustive_u16() {
    for v in 0..=u16::MAX as u64 {
        let (d, ovf) = pure::bin_to_bcd::<5>(v);
        assert!(!ovf, "v={v}");
        assert_eq!(value_of(d), v as u128, "v={v}");
        assert!(pure::bcd_is_valid(d));
        let (back, valid) = pure::bcd_to_bin(d);
        assert!(valid);
        assert_eq!(back, v);
    }
}

#[test]
fn bin_to_bcd_overflow_low_digits() {
    // D=4: exhaustive over u16, overflow iff v >= 10^4,
    // digits are the low 4 decimal digits.
    for v in 0..=u16::MAX as u64 {
        let (d, ovf) = pure::bin_to_bcd::<4>(v);
        assert_eq!(ovf, v >= 10_000, "v={v}");
        assert_eq!(value_of(d), (v % 10_000) as u128, "v={v}");
    }
    // Wide: D=20 never overflows for u64; D=19 boundary.
    let (d, ovf) = pure::bin_to_bcd::<20>(u64::MAX);
    assert!(!ovf);
    assert_eq!(value_of(d), u64::MAX as u128);
    let (_, ovf) = pure::bin_to_bcd::<19>(9_999_999_999_999_999_999);
    assert!(!ovf);
    let (d, ovf) = pure::bin_to_bcd::<19>(10_000_000_000_000_000_000);
    assert!(ovf);
    assert_eq!(value_of(d), 0);
    let (d, ovf) = pure::bin_to_bcd::<1>(9);
    assert!(!ovf && value_of(d) == 9);
    let (d, ovf) = pure::bin_to_bcd::<1>(10);
    assert!(ovf && value_of(d) == 0);
}

#[test]
fn bcd_add_sub_exhaustive_two_digit() {
    for a in 0..100u128 {
        for b in 0..100u128 {
            for carry in [false, true] {
                let (d, cout, valid) = pure::bcd_add(digits_of::<2>(a), digits_of::<2>(b), carry);
                assert!(valid);
                let expect = a + b + carry as u128;
                assert_eq!(value_of(d), expect % 100, "a={a} b={b} c={carry}");
                assert_eq!(cout, expect >= 100);
                assert!(pure::bcd_is_valid(d));
            }
            for borrow in [false, true] {
                let (d, bout, valid) = pure::bcd_sub(digits_of::<2>(a), digits_of::<2>(b), borrow);
                assert!(valid);
                let expect = a as i128 - b as i128 - borrow as i128;
                assert_eq!(bout, expect < 0, "a={a} b={b} borrow={borrow}");
                assert_eq!(value_of(d), expect.rem_euclid(100) as u128);
                assert!(pure::bcd_is_valid(d));
            }
            assert_eq!(
                pure::bcd_cmp(digits_of::<2>(a), digits_of::<2>(b)),
                a.cmp(&b) as i32
            );
        }
    }
}

#[test]
fn bcd_add_sub_random_wide_and_chained() {
    let mut rng = Lcg(0xbc0d);
    for _ in 0..20_000 {
        let a = (rng.next() % 100_000_000) as u128;
        let b = (rng.next() % 100_000_000) as u128;
        let (d, cout, valid) = pure::bcd_add(digits_of::<8>(a), digits_of::<8>(b), false);
        assert!(valid);
        assert_eq!(value_of(d), (a + b) % 100_000_000);
        assert_eq!(cout, a + b >= 100_000_000);
        let (d, bout, _) = pure::bcd_sub(digits_of::<8>(a), digits_of::<8>(b), false);
        assert_eq!(bout, a < b);
        assert_eq!(
            value_of(d),
            (a as i128 - b as i128).rem_euclid(100_000_000) as u128
        );
    }
    // Chained multi-precision: 16 digits as two 8-digit
    // halves with carry/borrow propagation.
    for _ in 0..5_000 {
        let a = ((rng.next() as u128) << 53 | rng.next() as u128) % 10u128.pow(16);
        let b = ((rng.next() as u128) << 53 | rng.next() as u128) % 10u128.pow(16);
        let (lo, carry, _) = pure::bcd_add(
            digits_of::<8>(a % 100_000_000),
            digits_of::<8>(b % 100_000_000),
            false,
        );
        let (hi, cout, _) = pure::bcd_add(
            digits_of::<8>(a / 100_000_000),
            digits_of::<8>(b / 100_000_000),
            carry,
        );
        let expect = a + b;
        assert_eq!(
            value_of(lo) + value_of(hi) * 100_000_000,
            expect % 10u128.pow(16)
        );
        assert_eq!(cout, expect >= 10u128.pow(16));
    }
}

#[test]
fn bcd_invalid_digits_flagged() {
    let bad = [Bits::<4>::from_u64(0xa), Bits::<4>::from_u64(1)];
    assert!(!pure::bcd_is_valid(bad));
    let (_, valid) = pure::bcd_to_bin(bad);
    assert!(!valid);
    let (_, _, valid) = pure::bcd_add(bad, digits_of::<2>(1), false);
    assert!(!valid);
    let (_, _, valid) = pure::bcd_sub(digits_of::<2>(1), bad, false);
    assert!(!valid);
    assert!(pure::bcd_is_valid(digits_of::<8>(99_999_999)));
}

#[test]
fn bcd_pack_unpack() {
    let d = digits_of::<8>(12_345_678);
    assert_eq!(pure::bcd_pack_u32(d), 0x1234_5678);
    assert_eq!(pure::bcd_unpack_u32::<8>(0x1234_5678), d);
    assert_eq!(pure::bcd_pack_u32(digits_of::<4>(907)), 0x0907);
    let mut rng = Lcg(7);
    for _ in 0..10_000 {
        let v = (rng.next() % 100_000_000) as u128;
        let d = digits_of::<8>(v);
        assert_eq!(pure::bcd_unpack_u32::<8>(pure::bcd_pack_u32(d)), d);
    }
}

// ---- complex Q ----

fn round_sat_golden(v: i128, frac: u32) -> i32 {
    // Exact rational rounding: nearest, ties to even, on
    // the signed value (equivalent to magnitude form).
    if frac == 0 {
        return v.clamp(i32::MIN as i128, i32::MAX as i128) as i32;
    }
    let denom = 1i128 << frac;
    let q = v.div_euclid(denom);
    let r = v.rem_euclid(denom);
    let rounded = if 2 * r > denom || (2 * r == denom && q % 2 != 0) {
        q + 1
    } else {
        q
    };
    rounded.clamp(i32::MIN as i128, i32::MAX as i128) as i32
}

fn cx_mul_golden(a: (i32, i32), b: (i32, i32), frac: u32) -> (i32, i32) {
    let re = a.0 as i128 * b.0 as i128 - a.1 as i128 * b.1 as i128;
    let im = a.0 as i128 * b.1 as i128 + a.1 as i128 * b.0 as i128;
    (round_sat_golden(re, frac), round_sat_golden(im, frac))
}

#[test]
fn cx_add_sub_conj_neg_saturating() {
    assert_eq!(pure::cx_add_sat(i32::MAX, 1, 1, -2), (i32::MAX, -1));
    assert_eq!(pure::cx_add_sat(i32::MIN, -1, -1, 2), (i32::MIN, 1));
    assert_eq!(pure::cx_sub_sat(i32::MIN, 0, 1, -1), (i32::MIN, 1));
    assert_eq!(pure::cx_sub_sat(i32::MAX, 0, -1, 1), (i32::MAX, -1));
    assert_eq!(pure::cx_conj_sat(3, i32::MIN), (3, i32::MAX));
    assert_eq!(pure::cx_conj_sat(3, -4), (3, 4));
    assert_eq!(pure::cx_neg_sat(i32::MIN, i32::MAX), (i32::MAX, -i32::MAX));
    assert_eq!(pure::cx_neg_sat(0, 0), (0, 0));
}

#[test]
fn cx_mul_directed() {
    // Q1.15-style values in i32 containers, frac=15.
    let one = 1 << 15;
    assert_eq!(pure::cx_mul_rne_sat(one, 0, one, 0, 15), (one, 0));
    // i * i = -1
    assert_eq!(pure::cx_mul_rne_sat(0, one, 0, one, 15), (-one, 0));
    // (1+i)(1-i) = 2
    assert_eq!(pure::cx_mul_rne_sat(one, one, one, -one, 15), (2 * one, 0));
    // Saturation: max * max at frac=0.
    assert_eq!(
        pure::cx_mul_rne_sat(i32::MAX, 0, i32::MAX, 0, 0),
        (i32::MAX, 0)
    );
    assert_eq!(
        pure::cx_mul_rne_sat(i32::MIN, 0, i32::MIN, 0, 0),
        (i32::MAX, 0)
    );
    assert_eq!(pure::cx_mul_rne_sat(i32::MIN, 0, 2, 0, 0), (i32::MIN, 0));
    // RNE ties: 1.5 ulp -> 2, 2.5 ulp -> 2, -1.5 -> -2,
    // -2.5 -> -2 (frac=1, product = 3,5,-3,-5).
    assert_eq!(pure::cx_mul_rne_sat(3, 0, 1, 0, 1), (2, 0));
    assert_eq!(pure::cx_mul_rne_sat(5, 0, 1, 0, 1), (2, 0));
    assert_eq!(pure::cx_mul_rne_sat(-3, 0, 1, 0, 1), (-2, 0));
    assert_eq!(pure::cx_mul_rne_sat(-5, 0, 1, 0, 1), (-2, 0));
    // Single rounding: products that would each round
    // down but whose exact sum rounds up.
    // a=(3,3) b=(1,-1) frac=2: re=3+3=6 -> 6/4=1.5 -> 2.
    assert_eq!(pure::cx_mul_rne_sat(3, 3, 1, -1, 2), (2, 0));
}

#[test]
fn cx_mul_random_golden_and_mul3_identity() {
    let mut rng = Lcg(0xc0ffee);
    let corners = [
        0,
        1,
        -1,
        i32::MAX,
        i32::MIN,
        i32::MAX - 1,
        i32::MIN + 1,
        1 << 30,
        -(1 << 30),
        0x5555_5555,
        -0x5555_5555,
    ];
    for &frac in &[0u32, 1, 8, 15, 16, 30, 31] {
        for _ in 0..20_000 {
            let pick = |rng: &mut Lcg| -> i32 {
                if rng.next() % 4 == 0 {
                    corners[(rng.next() % corners.len() as u64) as usize]
                } else {
                    rng.next() as u32 as i32
                }
            };
            let a = (pick(&mut rng), pick(&mut rng));
            let b = (pick(&mut rng), pick(&mut rng));
            let expect = cx_mul_golden(a, b, frac);
            assert_eq!(
                pure::cx_mul_rne_sat(a.0, a.1, b.0, b.1, frac),
                expect,
                "a={a:?} b={b:?} frac={frac}"
            );
            assert_eq!(
                pure::cx_mul3_rne_sat(a.0, a.1, b.0, b.1, frac),
                expect,
                "mul3 a={a:?} b={b:?} frac={frac}"
            );
            // dot = conj(a)*b
            let re = a.0 as i128 * b.0 as i128 + a.1 as i128 * b.1 as i128;
            let im = a.0 as i128 * b.1 as i128 - a.1 as i128 * b.0 as i128;
            assert_eq!(
                pure::cx_dot_rne_sat(a.0, a.1, b.0, b.1, frac),
                (round_sat_golden(re, frac), round_sat_golden(im, frac))
            );
            let mag2 = a.0 as i128 * a.0 as i128 + a.1 as i128 * a.1 as i128;
            assert_eq!(
                pure::cx_mag2_rne_sat(a.0, a.1, frac),
                round_sat_golden(mag2, frac)
            );
        }
    }
}
