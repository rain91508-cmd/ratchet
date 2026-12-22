//! Tests for `ratchet_stdlib::saturating` (saturating
//! arithmetic, rounding shifts, Q-resize pure helpers).
//!
//! Equivalence judge: exhaustive `i128`/`u128` goldens at
//! N=8 (every operand pair for add/sub/mul/clamp, every input
//! and shift for rounding/resize), directed saturation
//! corners at 32/64, deterministic randomized goldens at
//! 32/64.

use ratchet::Bits;
use ratchet_stdlib::saturating::pure;

fn b<const N: usize>(v: u128) -> Bits<N> {
    Bits::<N>::from_u128(v)
}

fn to_signed(v: u128, n: usize) -> i128 {
    let v = v & ((1u128 << n) - 1);
    if v >> (n - 1) & 1 != 0 {
        v as i128 - (1i128 << n)
    } else {
        v as i128
    }
}

fn from_signed(v: i128, n: usize) -> u128 {
    (v as u128) & ((1u128 << n) - 1)
}

fn clamp_s(v: i128, n: usize) -> i128 {
    v.clamp(-(1i128 << (n - 1)), (1i128 << (n - 1)) - 1)
}

fn round_rne_mag(mag: u128, sh: u32) -> u128 {
    if sh == 0 {
        return mag;
    }
    let kept = mag >> sh;
    let guard = mag >> (sh - 1) & 1 != 0;
    let sticky = sh >= 2 && mag & ((1u128 << (sh - 1)) - 1) != 0;
    if guard && (sticky || kept & 1 != 0) {
        kept + 1
    } else {
        kept
    }
}

fn round_half_mag(mag: u128, sh: u32) -> u128 {
    if sh == 0 {
        return mag;
    }
    let kept = mag >> sh;
    if mag >> (sh - 1) & 1 != 0 {
        kept + 1
    } else {
        kept
    }
}

#[test]
fn exhaustive_pairs_8() {
    for a in 0..256u128 {
        for c in 0..256u128 {
            let (x, y) = (b::<8>(a), b::<8>(c));
            let (sa, sc) = (to_signed(a, 8), to_signed(c, 8));
            assert_eq!(pure::sat_add_u(x, y), b::<8>((a + c).min(255)));
            assert_eq!(pure::sat_sub_u(x, y), b::<8>(a.saturating_sub(c)));
            assert_eq!(
                pure::sat_add_s(x, y),
                b::<8>(from_signed(clamp_s(sa + sc, 8), 8)),
                "sat_add_s {sa} {sc}"
            );
            assert_eq!(
                pure::sat_sub_s(x, y),
                b::<8>(from_signed(clamp_s(sa - sc, 8), 8)),
                "sat_sub_s {sa} {sc}"
            );
            assert_eq!(
                pure::sat_mul_u::<8, 16>(x, y),
                b::<8>((a * c).min(255)),
                "sat_mul_u {a} {c}"
            );
            assert_eq!(
                pure::sat_mul_s::<8, 16>(x, y),
                b::<8>(from_signed(clamp_s(sa * sc, 8), 8)),
                "sat_mul_s {sa} {sc}"
            );
            assert_eq!(
                pure::clamp_u(x, b::<8>(10), b::<8>(200)),
                b::<8>(a.clamp(10, 200))
            );
            assert_eq!(
                pure::clamp_s(x, b::<8>(from_signed(-50, 8)), b::<8>(50)),
                b::<8>(from_signed(sa.clamp(-50, 50), 8))
            );
        }
        let x = b::<8>(a);
        let sa = to_signed(a, 8);
        assert_eq!(
            pure::sat_neg_s(x),
            b::<8>(from_signed(clamp_s(-sa, 8), 8)),
            "sat_neg {sa}"
        );
        assert_eq!(
            pure::sat_abs_s(x),
            b::<8>(from_signed(clamp_s(sa.abs(), 8), 8)),
            "sat_abs {sa}"
        );
        // Resize: 8 -> 4 saturating, 8 -> 16 widening.
        assert_eq!(pure::sat_resize_u::<8, 4>(x), b::<4>(a.min(15)));
        assert_eq!(
            pure::sat_resize_s::<8, 4>(x),
            b::<4>(from_signed(clamp_s(sa, 4), 4)),
            "resize_s {sa}"
        );
        assert_eq!(pure::sat_resize_u::<8, 16>(x), b::<16>(a));
        assert_eq!(pure::sat_resize_s::<8, 16>(x), b::<16>(from_signed(sa, 16)));
        assert_eq!(pure::sat_resize_s::<8, 8>(x), x);
        for sh in 0..12u32 {
            assert_eq!(
                pure::round_shift_rne_u(x, sh),
                b::<8>(round_rne_mag(a, sh) & 0xff),
                "rne_u {a} {sh}"
            );
            assert_eq!(
                pure::round_shift_half_up_u(x, sh),
                b::<8>(round_half_mag(a, sh) & 0xff),
                "half_u {a} {sh}"
            );
            let mag = sa.unsigned_abs() as u128;
            let rne_s = if sa < 0 {
                -(round_rne_mag(mag, sh) as i128)
            } else {
                round_rne_mag(mag, sh) as i128
            };
            assert_eq!(
                pure::round_shift_rne_s(x, sh),
                b::<8>(from_signed(rne_s, 8)),
                "rne_s {sa} {sh}"
            );
            let half_s = if sa < 0 {
                -(round_half_mag(mag, sh) as i128)
            } else {
                round_half_mag(mag, sh) as i128
            };
            assert_eq!(
                pure::round_shift_half_up_s(x, sh),
                b::<8>(from_signed(half_s, 8)),
                "half_s {sa} {sh}"
            );
            assert_eq!(
                pure::sra(x, sh),
                b::<8>(from_signed(sa >> sh.min(127), 8)),
                "sra {sa} {sh}"
            );
            // Q-resize 8 -> 5 dropping sh fraction bits.
            assert_eq!(
                pure::q_resize_rne_u::<8, 5>(x, sh),
                b::<5>(round_rne_mag(a, sh).min(31))
            );
            assert_eq!(
                pure::q_resize_rne_s::<8, 5>(x, sh),
                b::<5>(from_signed(clamp_s(rne_s, 5), 5))
            );
            assert_eq!(
                pure::q_resize_half_up_u::<8, 5>(x, sh),
                b::<5>(round_half_mag(a, sh).min(31))
            );
            assert_eq!(
                pure::q_resize_half_up_s::<8, 5>(x, sh),
                b::<5>(from_signed(clamp_s(half_s, 5), 5))
            );
            // rne_increment agrees with the magnitude golden.
            let inc = sh > 0 && round_rne_mag(a, sh) == (a >> sh) + 1;
            assert_eq!(pure::rne_increment(x, sh), inc, "rne_inc {a} {sh}");
        }
    }
}

#[test]
fn directed_corners_64() {
    let max = b::<64>(0x7fff_ffff_ffff_ffff);
    let min = b::<64>(0x8000_0000_0000_0000);
    let neg1 = b::<64>(0xffff_ffff_ffff_ffff);
    assert_eq!(pure::sat_add_s(max, b::<64>(1)), max);
    assert_eq!(pure::sat_sub_s(min, b::<64>(1)), min);
    assert_eq!(pure::sat_add_s(min, neg1), min);
    assert_eq!(pure::sat_neg_s(min), max);
    assert_eq!(pure::sat_abs_s(min), max);
    assert_eq!(pure::sat_add_u(neg1, b::<64>(1)), neg1);
    assert_eq!(pure::sat_sub_u(b::<64>(0), b::<64>(1)), b::<64>(0));
    assert_eq!(pure::sat_mul_s::<64, 128>(min, neg1), max);
    assert_eq!(pure::sat_mul_u::<64, 128>(neg1, b::<64>(2)), neg1);
    // RNE ties: 2.5 -> 2, 3.5 -> 4, -2.5 -> -2, -3.5 -> -4
    // (values scaled by 2, shift 1).
    assert_eq!(pure::round_shift_rne_s(b::<64>(5), 1), b::<64>(2));
    assert_eq!(pure::round_shift_rne_s(b::<64>(7), 1), b::<64>(4));
    assert_eq!(
        pure::round_shift_rne_s(b::<64>(from_signed(-5, 64)), 1),
        b::<64>(from_signed(-2, 64))
    );
    assert_eq!(
        pure::round_shift_rne_s(b::<64>(from_signed(-7, 64)), 1),
        b::<64>(from_signed(-4, 64))
    );
    assert_eq!(pure::round_shift_half_up_s(b::<64>(5), 1), b::<64>(3));
    assert_eq!(
        pure::round_shift_half_up_s(b::<64>(from_signed(-5, 64)), 1),
        b::<64>(from_signed(-3, 64))
    );
    // Q-resize saturation after rounding.
    assert_eq!(pure::q_resize_rne_s::<64, 32>(max, 0), b::<32>(0x7fff_ffff));
    assert_eq!(
        pure::q_resize_rne_u::<64, 32>(neg1, 0),
        b::<32>(0xffff_ffff)
    );
}

struct Lcg(u128);
impl Lcg {
    fn next(&mut self) -> u128 {
        self.0 = self
            .0
            .wrapping_mul(2862933555777941757)
            .wrapping_add(3037000493);
        self.0
    }
}

#[test]
fn randomized_32_64() {
    let mut rng = Lcg(0xfeed_face_cafe_f00d);
    for _ in 0..4000 {
        let (a, c) = (rng.next(), rng.next());
        let (av, cv) = (a & 0xffff_ffff_ffff_ffff, c & 0xffff_ffff_ffff_ffff);
        let (x, y) = (b::<64>(av), b::<64>(cv));
        let (sa, sc) = (av as u64 as i64 as i128, cv as u64 as i64 as i128);
        assert_eq!(
            pure::sat_add_s(x, y).to_u128(),
            from_signed(clamp_s(sa + sc, 64), 64)
        );
        assert_eq!(
            pure::sat_sub_s(x, y).to_u128(),
            from_signed(clamp_s(sa - sc, 64), 64)
        );
        assert_eq!(
            pure::sat_mul_s::<64, 128>(x, y).to_u128(),
            from_signed(clamp_s(sa * sc, 64), 64)
        );
        assert_eq!(
            pure::sat_mul_u::<64, 128>(x, y).to_u128(),
            (av * cv).min(0xffff_ffff_ffff_ffff)
        );
        let sh = (rng.next() % 80) as u32;
        assert_eq!(
            pure::round_shift_rne_u(x, sh).to_u128(),
            round_rne_mag(av, sh) & 0xffff_ffff_ffff_ffff
        );
        let mag = sa.unsigned_abs();
        let rne_s = if sa < 0 {
            -(round_rne_mag(mag, sh) as i128)
        } else {
            round_rne_mag(mag, sh) as i128
        };
        assert_eq!(
            pure::round_shift_rne_s(x, sh).to_u128(),
            from_signed(rne_s, 64)
        );
        // 32-bit resize from 64.
        assert_eq!(
            pure::sat_resize_s::<64, 32>(x),
            b::<32>(from_signed(clamp_s(sa, 32), 32))
        );
        assert_eq!(
            pure::sat_resize_u::<64, 32>(x),
            b::<32>(av.min(0xffff_ffff))
        );
    }
}
