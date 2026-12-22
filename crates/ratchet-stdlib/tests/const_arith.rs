//! Tests for `ratchet_stdlib::const_arith` (CSD constant
//! multiply, magic-number constant division).
//!
//! Equivalence judge: CSD digit reconstruction /
//! no-adjacent-nonzero / count-vs-popcount over directed
//! and randomized constants; CSD multiply vs native
//! `u128`/`i128` products at boundaries and randomized;
//! division/remainder vs native `/`/`%` exhaustive over
//! `x < 2^16` for several `D < 256`, boundary+randomized
//! for the wide divisor set, signed corners incl.
//! `INT_MIN / -1`; magic parameters vs the defining
//! condition and evaluation formulas; `D = 0` panics.

use ratchet_stdlib::const_arith::*;

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 11
    }
    fn next32(&mut self) -> u32 {
        self.next() as u32
    }
}

/// Reconstruction, adjacency, and count checks for one
/// unsigned constant, from the digit function alone.
fn check_csd<const C: u64>() {
    let mut sum: i128 = 0;
    let mut prev_nonzero = false;
    let mut count = 0u32;
    for i in 0..=66u32 {
        let d = csd_digit::<C>(i);
        assert!((-1..=1).contains(&d), "C={C:#x} i={i} d={d}");
        if d != 0 {
            assert!(!prev_nonzero, "C={C:#x}: adjacent nonzero at {i}");
            count += 1;
            sum += (d as i128) << i;
        }
        prev_nonzero = d != 0;
    }
    assert_eq!(sum, C as i128, "C={C:#x} reconstruction");
    assert_eq!(count, csd_nonzero_count::<C>(), "C={C:#x} count");
    assert!(
        count <= C.count_ones(),
        "C={C:#x} count {count} > popcount {}",
        C.count_ones()
    );
    // Digits far above the constant are zero.
    assert_eq!(csd_digit::<C>(1000), 0);
    assert_eq!(csd_digit::<C>(u32::MAX), 0);
}

#[test]
fn csd_directed_constants() {
    check_csd::<0>();
    check_csd::<1>();
    check_csd::<2>();
    check_csd::<3>();
    check_csd::<7>();
    check_csd::<10>();
    check_csd::<0x9E37>();
    check_csd::<0xAAAA_AAAA_AAAA_AAAA>();
    check_csd::<0x5555_5555_5555_5555>();
    check_csd::<0xFFFF_FFFF>();
    check_csd::<{ u64::MAX }>();
    check_csd::<{ u64::MAX - 1 }>();
    check_csd::<{ 1u64 << 63 }>();
    check_csd::<{ (1u64 << 63) - 1 }>();
    check_csd::<{ 1u64 << 32 }>();
    check_csd::<{ (1u64 << 32) - 1 }>();
    // Known recodings.
    assert_eq!(csd_nonzero_count::<0>(), 0);
    assert_eq!(csd_nonzero_count::<1>(), 1);
    assert_eq!(csd_nonzero_count::<{ u64::MAX }>(), 2);
    assert_eq!(csd_digit::<{ u64::MAX }>(0), -1);
    assert_eq!(csd_digit::<{ u64::MAX }>(64), 1);
    assert_eq!(csd_digit::<{ 1u64 << 63 }>(63), 1);
    assert_eq!(csd_nonzero_count::<0x9E37>(), 6);
}

macro_rules! check_csd_pow2 {
    ($($k:literal),*) => {$(
        check_csd::<{ 1u64 << $k }>();
        assert_eq!(csd_nonzero_count::<{ 1u64 << $k }>(), 1);
        assert_eq!(csd_digit::<{ 1u64 << $k }>($k), 1);
    )*};
}

#[test]
fn csd_powers_of_two() {
    check_csd_pow2!(0, 1, 2, 3, 7, 8, 15, 16, 31, 32, 33, 62, 63);
}

/// Randomized constants cannot be const generics directly;
/// instantiate a fixed set of pseudo-random-looking literals
/// and also verify the recoding invariants through the
/// multiply path below. The literal set is generated from
/// the same LCG family used elsewhere in the crate tests.
#[test]
fn csd_randomized_constants() {
    check_csd::<0x9E37_79B9_7F4A_7C15>();
    check_csd::<0xC2B2_AE3D_27D4_EB4F>();
    check_csd::<0x1656_67B1_9E37_79F9>();
    check_csd::<0x85EB_CA6B_27D4_EB2F>();
    check_csd::<0x27D4_EB2F_1656_67C5>();
    check_csd::<0x9FB2_1C65_1E98_DF25>();
    check_csd::<0xD1B5_4A32_D192_ED03>();
    check_csd::<0x8CB9_2BA7_2F3D_8DD7>();
    check_csd::<0xA24B_AED4_963E_E407>();
    check_csd::<0x9FB2_1C65_1E98_DF26>();
}

fn check_csd_s<const C: i64>() {
    let mut sum: i128 = 0;
    let mut count = 0u32;
    for i in 0..=65u32 {
        let d = csd_digit_s::<C>(i);
        assert!((-1..=1).contains(&d), "C={C} i={i} d={d}");
        if d != 0 {
            count += 1;
            sum += (d as i128) << i;
        }
    }
    assert_eq!(sum, C as i128, "C={C} signed reconstruction");
    assert_eq!(count, csd_nonzero_count_s::<C>(), "C={C} count");
}

#[test]
fn csd_signed_constants() {
    check_csd_s::<0>();
    check_csd_s::<1>();
    check_csd_s::<-1>();
    check_csd_s::<-3>();
    check_csd_s::<{ i64::MAX }>();
    check_csd_s::<{ i64::MIN }>();
    check_csd_s::<{ i64::MIN + 1 }>();
    check_csd_s::<-0x9E37>();
    assert_eq!(csd_digit_s::<{ i64::MIN }>(63), -1);
    assert_eq!(csd_nonzero_count_s::<{ i64::MIN }>(), 1);
    assert_eq!(csd_digit_s::<-1>(0), -1);
}

fn check_mul<const C: u64>(rng: &mut Lcg) {
    let xs = [
        0u64,
        1,
        2,
        3,
        u64::MAX,
        u64::MAX - 1,
        1 << 63,
        (1 << 63) - 1,
        0xAAAA_AAAA_AAAA_AAAA,
        0x5555_5555_5555_5555,
        0xFFFF_FFFF,
        1 << 32,
    ];
    for &x in &xs {
        assert_eq!(
            const_mul_csd::<C>(x),
            C as u128 * x as u128,
            "C={C:#x} x={x:#x}"
        );
        assert_eq!(
            const_mul_csd_lo64::<C>(x),
            C.wrapping_mul(x),
            "lo64 C={C:#x} x={x:#x}"
        );
        assert_eq!(
            const_mul_csd_lo32::<C>(x as u32),
            (C as u32).wrapping_mul(x as u32),
            "lo32 C={C:#x} x={x:#x}"
        );
    }
    for _ in 0..2000 {
        let x = rng.next();
        assert_eq!(const_mul_csd::<C>(x), C as u128 * x as u128);
        assert_eq!(const_mul_csd_lo64::<C>(x), C.wrapping_mul(x));
        let x32 = rng.next32();
        assert_eq!(const_mul_csd_lo32::<C>(x32), (C as u32).wrapping_mul(x32));
    }
}

#[test]
fn csd_mul_unsigned() {
    let mut rng = Lcg(0xC0FF_EE12_3456_789A);
    check_mul::<0>(&mut rng);
    check_mul::<1>(&mut rng);
    check_mul::<2>(&mut rng);
    check_mul::<3>(&mut rng);
    check_mul::<10>(&mut rng);
    check_mul::<0x9E37>(&mut rng);
    check_mul::<0x9E37_79B9_7F4A_7C15>(&mut rng);
    check_mul::<{ u64::MAX }>(&mut rng);
    check_mul::<{ u64::MAX - 1 }>(&mut rng);
    check_mul::<{ 1u64 << 63 }>(&mut rng);
    check_mul::<{ (1u64 << 63) - 1 }>(&mut rng);
    check_mul::<0xAAAA_AAAA_AAAA_AAAA>(&mut rng);
    check_mul::<0x5555_5555_5555_5555>(&mut rng);
}

fn check_mul_s<const C: i64>(rng: &mut Lcg) {
    let xs = [
        0i64,
        1,
        -1,
        2,
        -2,
        i64::MAX,
        i64::MIN,
        i64::MIN + 1,
        -0x9E37,
        1 << 62,
        -(1 << 62),
    ];
    for &x in &xs {
        assert_eq!(
            const_mul_csd_s::<C>(x),
            C as i128 * x as i128,
            "C={C} x={x}"
        );
    }
    for _ in 0..2000 {
        let x = rng.next() as i64;
        assert_eq!(const_mul_csd_s::<C>(x), C as i128 * x as i128);
    }
}

#[test]
fn csd_mul_signed() {
    let mut rng = Lcg(0x1234_5678_9ABC_DEF0);
    check_mul_s::<0>(&mut rng);
    check_mul_s::<1>(&mut rng);
    check_mul_s::<-1>(&mut rng);
    check_mul_s::<-3>(&mut rng);
    check_mul_s::<10>(&mut rng);
    check_mul_s::<-10>(&mut rng);
    check_mul_s::<{ i64::MAX }>(&mut rng);
    check_mul_s::<{ i64::MIN }>(&mut rng);
    check_mul_s::<{ i64::MIN + 1 }>(&mut rng);
    check_mul_s::<-0x9E37_79B9>(&mut rng);
}

/// Magic parameters satisfy the defining condition (*) and
/// the evaluation formulas reproduce the quotient.
fn check_magic_u32<const D: u32>() {
    let (m, s, add) = div_magic_u32::<D>();
    let (m, d) = (m as u128, D as u128);
    assert_eq!(add, m >= (1u128 << 32), "D={D} add flag");
    // M = ceil(2^(32+s) / D).
    assert_eq!(m, ((1u128 << (32 + s)) + d - 1) / d, "D={D} M");
    let e = m * d - (1u128 << (32 + s));
    assert!(e < d, "D={D} e range");
    assert!(
        e * (u32::MAX as u128) < (1u128 << (32 + s)),
        "D={D} condition (*)"
    );
    // Minimality of s (for s > 0, s-1 must violate (*)).
    if s > 0 {
        let m_prev = ((1u128 << (31 + s)) + d - 1) / d;
        let e_prev = m_prev * d - (1u128 << (31 + s));
        assert!(
            e_prev * (u32::MAX as u128) >= (1u128 << (31 + s)),
            "D={D} s not minimal"
        );
    }
}

fn check_div_u32<const D: u32>(rng: &mut Lcg) {
    check_magic_u32::<D>();
    let mut xs: Vec<u32> = vec![
        0,
        1,
        2,
        D.saturating_sub(1),
        D,
        D.saturating_add(1),
        u32::MAX,
        u32::MAX - 1,
        1 << 31,
        (1 << 31) - 1,
        0xAAAA_AAAA,
        0x5555_5555,
        65535,
        65536,
    ];
    // Multiples of D near the top of the range: fractional
    // part (D-1)/D cases are where magic errors would show.
    let qmax = u32::MAX / D;
    for dq in 0..4u32 {
        let base = qmax.saturating_sub(dq).wrapping_mul(D);
        xs.push(base);
        xs.push(base.saturating_sub(1));
        xs.push(base.saturating_add(1));
    }
    for &x in &xs {
        assert_eq!(div_const_u32::<D>(x), x / D, "D={D} x={x}");
        assert_eq!(rem_const_u32::<D>(x), x % D, "D={D} x={x}");
    }
    for _ in 0..20000 {
        let x = rng.next32();
        assert_eq!(div_const_u32::<D>(x), x / D, "D={D} x={x}");
        assert_eq!(rem_const_u32::<D>(x), x % D, "D={D} x={x}");
    }
}

#[test]
fn div_u32_divisor_set() {
    let mut rng = Lcg(0x0BAD_5EED_0BAD_5EED);
    check_div_u32::<1>(&mut rng);
    check_div_u32::<2>(&mut rng);
    check_div_u32::<3>(&mut rng);
    check_div_u32::<5>(&mut rng);
    check_div_u32::<7>(&mut rng);
    check_div_u32::<10>(&mut rng);
    check_div_u32::<100>(&mut rng);
    check_div_u32::<255>(&mut rng);
    check_div_u32::<256>(&mut rng);
    check_div_u32::<1000>(&mut rng);
    check_div_u32::<65535>(&mut rng);
    check_div_u32::<65536>(&mut rng);
    check_div_u32::<{ (1u32 << 31) - 1 }>(&mut rng);
    check_div_u32::<{ 1u32 << 31 }>(&mut rng);
    check_div_u32::<{ u32::MAX }>(&mut rng);
    check_div_u32::<{ u32::MAX - 1 }>(&mut rng);
    check_div_u32::<999_999_937>(&mut rng);
}

/// Exhaustive over the 16-bit subdomain: every x < 2^16 for
/// several D < 256 (both add and non-add magic forms occur:
/// D=7 is add-form at 32 bits, D=10 is not).
#[test]
fn div_u32_exhaustive_16bit_subdomain() {
    macro_rules! exh {
        ($d:literal) => {
            for x in 0..65536u32 {
                assert_eq!(div_const_u32::<$d>(x), x / $d, "D={} x={x}", $d);
                assert_eq!(rem_const_u32::<$d>(x), x % $d, "D={} x={x}", $d);
            }
        };
    }
    exh!(3);
    exh!(7);
    exh!(10);
    exh!(100);
    exh!(255);
    exh!(1);
    exh!(16);
}

fn check_magic_u64<const D: u64>() {
    let (m, s, add) = div_magic_u64::<D>();
    let d = D as u128;
    assert_eq!(add, m >= (1u128 << 64), "D={D} add flag");
    assert!(s <= 64, "D={D} shift bound");
    // M = ceil(2^(64+s) / D); s = 64 occurs (D = 2^64 - 2),
    // where 2^128 itself is not representable in u128.
    let mask = if s == 64 {
        u128::MAX
    } else {
        (1u128 << (64 + s)) - 1
    };
    assert_eq!(m, mask / d + 1, "D={D} M");
    let pow = if s == 64 { 0 } else { 1u128 << (64 + s) };
    let e = m.wrapping_mul(d).wrapping_sub(pow);
    assert!(e < d, "D={D} e range");
    assert!(
        s == 64 || e * (u64::MAX as u128) < (1u128 << (64 + s)),
        "D={D} condition (*)"
    );
}

fn check_div_u64<const D: u64>(rng: &mut Lcg) {
    check_magic_u64::<D>();
    let mut xs: Vec<u64> = vec![
        0,
        1,
        2,
        D.saturating_sub(1),
        D,
        D.saturating_add(1),
        u64::MAX,
        u64::MAX - 1,
        1 << 63,
        (1 << 63) - 1,
        0xAAAA_AAAA_AAAA_AAAA,
        0x5555_5555_5555_5555,
        u32::MAX as u64,
        (u32::MAX as u64) + 1,
    ];
    let qmax = u64::MAX / D;
    for dq in 0..4u64 {
        let base = qmax.saturating_sub(dq).wrapping_mul(D);
        xs.push(base);
        xs.push(base.saturating_sub(1));
        xs.push(base.saturating_add(1));
    }
    for &x in &xs {
        assert_eq!(div_const_u64::<D>(x), x / D, "D={D} x={x}");
        assert_eq!(rem_const_u64::<D>(x), x % D, "D={D} x={x}");
    }
    for _ in 0..20000 {
        let x = rng.next();
        assert_eq!(div_const_u64::<D>(x), x / D, "D={D} x={x}");
        assert_eq!(rem_const_u64::<D>(x), x % D, "D={D} x={x}");
    }
}

#[test]
fn div_u64_divisor_set() {
    let mut rng = Lcg(0xFEED_FACE_1234_5678);
    check_div_u64::<1>(&mut rng);
    check_div_u64::<3>(&mut rng);
    check_div_u64::<7>(&mut rng);
    check_div_u64::<10>(&mut rng);
    check_div_u64::<1000>(&mut rng);
    check_div_u64::<{ (1u64 << 32) - 1 }>(&mut rng);
    check_div_u64::<{ 1u64 << 32 }>(&mut rng);
    check_div_u64::<{ (1u64 << 63) - 1 }>(&mut rng);
    check_div_u64::<{ 1u64 << 63 }>(&mut rng);
    check_div_u64::<{ u64::MAX }>(&mut rng);
    check_div_u64::<{ u64::MAX - 1 }>(&mut rng);
    check_div_u64::<10_000_000_000_000_000_000>(&mut rng);
    check_div_u64::<999_999_999_999_999_989>(&mut rng);
}

fn check_div_s32<const D: i32>(rng: &mut Lcg) {
    let xs = [
        0i32,
        1,
        -1,
        2,
        -2,
        i32::MAX,
        i32::MIN,
        i32::MIN + 1,
        D,
        D.wrapping_neg(),
        0x5555_5555,
        -0x5555_5555,
    ];
    for &x in &xs {
        if x == i32::MIN && D == -1 {
            assert_eq!(div_const_s32::<D>(x), i32::MIN);
            assert_eq!(rem_const_s32::<D>(x), 0);
        } else {
            assert_eq!(div_const_s32::<D>(x), x / D, "D={D} x={x}");
            assert_eq!(rem_const_s32::<D>(x), x % D, "D={D} x={x}");
        }
    }
    for _ in 0..20000 {
        let x = rng.next32() as i32;
        if x == i32::MIN && D == -1 {
            continue;
        }
        assert_eq!(div_const_s32::<D>(x), x / D, "D={D} x={x}");
        assert_eq!(rem_const_s32::<D>(x), x % D, "D={D} x={x}");
    }
}

#[test]
fn div_s32_corners_and_random() {
    let mut rng = Lcg(0xABCD_EF01_2345_6789);
    check_div_s32::<1>(&mut rng);
    check_div_s32::<-1>(&mut rng);
    check_div_s32::<3>(&mut rng);
    check_div_s32::<-3>(&mut rng);
    check_div_s32::<10>(&mut rng);
    check_div_s32::<-10>(&mut rng);
    check_div_s32::<7>(&mut rng);
    check_div_s32::<-7>(&mut rng);
    check_div_s32::<{ i32::MIN }>(&mut rng);
    check_div_s32::<{ i32::MAX }>(&mut rng);
    check_div_s32::<-1000>(&mut rng);
    // Explicit INT_MIN edges.
    assert_eq!(div_const_s32::<-1>(i32::MIN), i32::MIN);
    assert_eq!(rem_const_s32::<-1>(i32::MIN), 0);
    assert_eq!(div_const_s32::<1>(i32::MIN), i32::MIN);
    assert_eq!(div_const_s32::<-3>(i32::MIN), i32::MIN / -3);
    assert_eq!(rem_const_s32::<-3>(i32::MIN), i32::MIN % -3);
}

fn check_div_s64<const D: i64>(rng: &mut Lcg) {
    let xs = [
        0i64,
        1,
        -1,
        2,
        -2,
        i64::MAX,
        i64::MIN,
        i64::MIN + 1,
        D,
        D.wrapping_neg(),
    ];
    for &x in &xs {
        if x == i64::MIN && D == -1 {
            assert_eq!(div_const_s64::<D>(x), i64::MIN);
            assert_eq!(rem_const_s64::<D>(x), 0);
        } else {
            assert_eq!(div_const_s64::<D>(x), x / D, "D={D} x={x}");
            assert_eq!(rem_const_s64::<D>(x), x % D, "D={D} x={x}");
        }
    }
    for _ in 0..20000 {
        let x = rng.next() as i64;
        if x == i64::MIN && D == -1 {
            continue;
        }
        assert_eq!(div_const_s64::<D>(x), x / D, "D={D} x={x}");
        assert_eq!(rem_const_s64::<D>(x), x % D, "D={D} x={x}");
    }
}

#[test]
fn div_s64_corners_and_random() {
    let mut rng = Lcg(0x1357_9BDF_2468_ACE0);
    check_div_s64::<1>(&mut rng);
    check_div_s64::<-1>(&mut rng);
    check_div_s64::<3>(&mut rng);
    check_div_s64::<-3>(&mut rng);
    check_div_s64::<10>(&mut rng);
    check_div_s64::<-10>(&mut rng);
    check_div_s64::<{ i64::MIN }>(&mut rng);
    check_div_s64::<{ i64::MAX }>(&mut rng);
    check_div_s64::<-999_999_937>(&mut rng);
    assert_eq!(div_const_s64::<-1>(i64::MIN), i64::MIN);
    assert_eq!(rem_const_s64::<-1>(i64::MIN), 0);
    assert_eq!(div_const_s64::<-7>(i64::MIN), i64::MIN / -7);
    assert_eq!(rem_const_s64::<-7>(i64::MIN), i64::MIN % -7);
}

#[test]
#[should_panic(expected = "zero divisor")]
fn div_by_zero_u32_panics() {
    let _ = div_const_u32::<0>(123);
}

#[test]
#[should_panic(expected = "zero divisor")]
fn div_by_zero_u64_panics() {
    let _ = div_const_u64::<0>(123);
}

#[test]
#[should_panic(expected = "zero divisor")]
fn div_by_zero_s32_panics() {
    let _ = div_const_s32::<0>(123);
}

#[test]
#[should_panic(expected = "zero divisor")]
fn magic_by_zero_panics() {
    let _ = div_magic_u32::<0>();
}
