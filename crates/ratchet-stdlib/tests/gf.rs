//! Judge for `ratchet_stdlib::gf`: exhaustive GF(2^8)
//! checks against an independent carry-less golden, the
//! FIPS-197 S-box table, and the NIST GCM known-answer
//! test for GHASH. See the module docs in `src/gf.rs`.

use ratchet_stdlib::gf::{
    aes_inv_sbox, aes_sbox, gf128_mul_ghash, gf16_div_poly, gf16_inv_poly, gf16_mul_poly,
    gf8_div_poly, gf8_inv_aes, gf8_inv_poly, gf8_inv_rs, gf8_mul_aes, gf8_mul_poly, gf8_mul_rs,
    gf8_pow_poly, ghash, AES_POLY, RS_POLY,
};

/// Independent golden: carry-less multiply to a 15-bit
/// product, then polynomial long-division reduction.
/// Deliberately a different algorithm from the xtime
/// shift-and-add in the implementation.
fn golden_mul8(a: u8, b: u8, poly: u16) -> u8 {
    let mut prod: u32 = 0;
    for i in 0..8 {
        if (b >> i) & 1 != 0 {
            prod ^= (a as u32) << i;
        }
    }
    for i in (8..15).rev() {
        if (prod >> i) & 1 != 0 {
            prod ^= (poly as u32) << (i - 8);
        }
    }
    prod as u8
}

fn golden_mul16(a: u16, b: u16, poly: u32) -> u16 {
    let mut prod: u64 = 0;
    for i in 0..16 {
        if (b >> i) & 1 != 0 {
            prod ^= (a as u64) << i;
        }
    }
    for i in (16..31).rev() {
        if (prod >> i) & 1 != 0 {
            prod ^= (poly as u64) << (i - 16);
        }
    }
    prod as u16
}

/// Deterministic xorshift64* for seeded-random checks.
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

#[test]
fn gf8_mul_exhaustive_both_fields() {
    for poly in [AES_POLY, RS_POLY] {
        for a in 0..=255u8 {
            for b in 0..=255u8 {
                assert_eq!(gf8_mul_poly(a, b, poly), golden_mul8(a, b, poly));
            }
        }
    }
    // The two fields genuinely differ.
    assert_ne!(gf8_mul_aes(0x57, 0x83), gf8_mul_rs(0x57, 0x83));
}

#[test]
fn gf8_fips197_examples() {
    // FIPS-197 §4.2 worked examples.
    assert_eq!(gf8_mul_aes(0x57, 0x83), 0xc1);
    assert_eq!(gf8_mul_aes(0x57, 0x13), 0xfe);
}

#[test]
fn gf8_inverse_exhaustive() {
    for poly in [AES_POLY, RS_POLY] {
        assert_eq!(gf8_inv_poly(0, poly), 0);
        for a in 1..=255u8 {
            let inv = gf8_inv_poly(a, poly);
            assert_eq!(gf8_mul_poly(a, inv, poly), 1, "a={a:#x} poly={poly:#x}");
            assert_eq!(gf8_div_poly(a, a, poly), 1);
            assert_eq!(gf8_div_poly(0, a, poly), 0);
        }
        assert_eq!(gf8_div_poly(0x53, 0, poly), 0);
    }
    assert_eq!(gf8_inv_aes(0x53), 0xca);
    // alpha = 2 is primitive in the RS field: order 255.
    assert_eq!(gf8_pow_poly(2, 255, RS_POLY), 1);
    assert_ne!(gf8_pow_poly(2, 85, RS_POLY), 1);
    assert_ne!(gf8_pow_poly(2, 51, RS_POLY), 1);
    let _ = gf8_inv_rs(2);
}

#[test]
fn aes_sbox_fips197_table_exhaustive() {
    // FIPS-197 Table 4 (forward S-box), row-major.
    const SBOX: [u8; 256] = [
        0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab,
        0x76, 0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4,
        0x72, 0xc0, 0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71,
        0xd8, 0x31, 0x15, 0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2,
        0xeb, 0x27, 0xb2, 0x75, 0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6,
        0xb3, 0x29, 0xe3, 0x2f, 0x84, 0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb,
        0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf, 0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45,
        0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8, 0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5,
        0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2, 0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44,
        0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73, 0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a,
        0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb, 0xe0, 0x32, 0x3a, 0x0a, 0x49,
        0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79, 0xe7, 0xc8, 0x37, 0x6d,
        0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08, 0xba, 0x78, 0x25,
        0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a, 0x70, 0x3e,
        0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e, 0xe1,
        0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
        0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb,
        0x16,
    ];
    for a in 0..=255u8 {
        assert_eq!(aes_sbox(a), SBOX[a as usize], "a={a:#x}");
        assert_eq!(aes_inv_sbox(SBOX[a as usize]), a);
        assert_eq!(aes_inv_sbox(aes_sbox(a)), a);
    }
    assert_eq!(aes_sbox(0x00), 0x63);
    assert_eq!(aes_sbox(0x53), 0xed);
}

#[test]
fn ghash_nist_gcm_kat() {
    // NIST GCM test case 2 (McGrew & Viega): K = 0,
    // P = one zero block. H = E_K(0), C as below,
    // E_K(J0) as below; tag must be reproduced by
    // GHASH_H(C || len-block) XOR E_K(J0), where the
    // length block is 0^64 || 128 (AAD length 0,
    // ciphertext length 128 bits).
    let h: u128 = 0x66e9_4bd4_ef8a_2c3b_884c_fa59_ca34_2b2e;
    let c: u128 = 0x0388_dace_60b6_a392_f328_c2b9_71b2_fe78;
    let len_block: u128 = 128;
    let g = ghash([c, len_block], h);
    assert_eq!(g, 0xf38c_bb1a_d692_23dc_c345_7ae5_b6b0_f885);
    let e_j0: u128 = 0x58e2_fcce_fa7e_3061_367f_1d57_a4e7_455a;
    assert_eq!(g ^ e_j0, 0xab6e_47d4_2cec_13bd_f53a_67b2_1257_bddf);
    // Empty input: GHASH of no blocks is zero (test case 1
    // tag is then exactly E_K(J0)).
    assert_eq!(ghash::<0>([], h), 0);
}

#[test]
fn ghash_field_laws() {
    // Reflected-convention identity is 0x8000...0.
    let one: u128 = 0x8000_0000_0000_0000_0000_0000_0000_0000;
    let mut rng = Rng(0x1234_5678_9abc_def1);
    for _ in 0..200 {
        let x = ((rng.next() as u128) << 64) | rng.next() as u128;
        let y = ((rng.next() as u128) << 64) | rng.next() as u128;
        let z = ((rng.next() as u128) << 64) | rng.next() as u128;
        assert_eq!(gf128_mul_ghash(x, one), x);
        assert_eq!(gf128_mul_ghash(x, 0), 0);
        assert_eq!(gf128_mul_ghash(x, y), gf128_mul_ghash(y, x));
        // Distributivity over XOR (field addition).
        assert_eq!(
            gf128_mul_ghash(x, y ^ z),
            gf128_mul_ghash(x, y) ^ gf128_mul_ghash(x, z)
        );
    }
}

#[test]
fn gf16_directed_and_random() {
    // x^16 + x^12 + x^3 + x + 1 (common RS GF(2^16) poly).
    let poly: u32 = 0x1_100b;
    assert_eq!(gf16_mul_poly(0x8000, 2, poly), 0x100b);
    assert_eq!(gf16_mul_poly(0, 0xffff, poly), 0);
    assert_eq!(gf16_mul_poly(1, 0xabcd, poly), 0xabcd);
    let mut rng = Rng(0x0fed_cba9_8765_4321);
    for _ in 0..2000 {
        let a = rng.next() as u16;
        let b = rng.next() as u16;
        assert_eq!(gf16_mul_poly(a, b, poly), golden_mul16(a, b, poly));
        if a != 0 {
            assert_eq!(gf16_mul_poly(a, gf16_inv_poly(a, poly), poly), 1);
            assert_eq!(gf16_div_poly(a, a, poly), 1);
        }
    }
    assert_eq!(gf16_inv_poly(0, poly), 0);
    assert_eq!(gf16_div_poly(7, 0, poly), 0);
}
