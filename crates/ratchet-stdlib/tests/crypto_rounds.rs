//! Tests for `ratchet_stdlib::crypto_rounds` (AES + SHA-2
//! round pure helpers).
//!
//! Equivalence judge: known-answer tests — S-box spot values
//! and exhaustive inverse round-trip, FIPS-197 MixColumns
//! example, full AES-128 encrypt/decrypt composed from the
//! `aes64*` helpers against the FIPS-197 Appendix C vector,
//! and full SHA-256/SHA-512 of "abc" composed from the
//! round/schedule helpers against FIPS 180-4. Round constants
//! below are the FIPS 180-4 K tables (fractional cube roots
//! of the first primes), generated and spot-checked against
//! the published first entries.

use ratchet_stdlib::crypto_rounds::pure;

#[test]
fn aes_sbox_kat() {
    assert_eq!(pure::aes_sbox(0x00), 0x63);
    assert_eq!(pure::aes_sbox(0x53), 0xed);
    assert_eq!(pure::aes_sbox(0x01), 0x7c);
    assert_eq!(pure::aes_sbox(0xff), 0x16);
    assert_eq!(pure::aes_inv_sbox(0x63), 0x00);
    assert_eq!(pure::aes_inv_sbox(0xed), 0x53);
    for i in 0..=255u8 {
        assert_eq!(
            pure::aes_inv_sbox(pure::aes_sbox(i)),
            i,
            "inv(sbox({i:#x}))"
        );
        assert_eq!(
            pure::aes_sbox(pure::aes_inv_sbox(i)),
            i,
            "sbox(inv({i:#x}))"
        );
    }
    // GF spot checks: xtime(0x57) = 0xae, 0x57 * 0x83 = 0xc1
    // (FIPS-197 worked example).
    assert_eq!(pure::gf_xtime(0x57), 0xae);
    assert_eq!(pure::gf_mul8(0x57, 0x83), 0xc1);
}

#[test]
fn aes_mixcolumn_kat() {
    // FIPS-197 column (db,13,53,45) -> (8e,4d,a1,bc); row 0 is
    // the low byte in our packing.
    assert_eq!(pure::aes_mixcolumn32(0x4553_13db), 0xbca1_4d8e);
    assert_eq!(pure::aes_inv_mixcolumn32(0xbca1_4d8e), 0x4553_13db);
    let x = 0x0123_4567_89ab_cdefu64;
    assert_eq!(pure::aes_inv_mixcolumns64(pure::aes_mixcolumns64(x)), x);
    assert_eq!(pure::aes64im(x), pure::aes_inv_mixcolumns64(x));
    assert_eq!(pure::aes_inv_sub_bytes64(pure::aes_sub_bytes64(x)), x);
    // ShiftRows halves are inverse selections: applying fwd
    // then inv with swapped roles restores each half.
    let (s0, s1) = (0x0706_0504_0302_0100u64, 0x0f0e_0d0c_0b0a_0908u64);
    let t0 = pure::aes_shiftrows_fwd64(s0, s1);
    let t1 = pure::aes_shiftrows_fwd64(s1, s0);
    assert_eq!(pure::aes_shiftrows_inv64(t0, t1), s0);
    assert_eq!(pure::aes_shiftrows_inv64(t1, t0), s1);
}

fn aes128_round_keys(key: [u8; 16]) -> [(u64, u64); 11] {
    let mut rk = [(0u64, 0u64); 11];
    rk[0] = (
        u64::from_le_bytes(key[0..8].try_into().unwrap()),
        u64::from_le_bytes(key[8..16].try_into().unwrap()),
    );
    for r in 0..10 {
        let (k0, k1) = rk[r];
        let t = pure::aes64ks1i(k1, r as u32);
        let nk0 = pure::aes64ks2(t, k0);
        let nk1 = pure::aes64ks2(nk0, k1);
        rk[r + 1] = (nk0, nk1);
    }
    rk
}

#[test]
fn aes128_fips197_kat() {
    // FIPS-197 Appendix C.1: key 000102...0f,
    // plaintext 00112233...ff, ciphertext 69c4e0d8...c55a.
    let key: [u8; 16] = core::array::from_fn(|i| i as u8);
    let pt: [u8; 16] = core::array::from_fn(|i| (i as u8) << 4 | i as u8);
    let rk = aes128_round_keys(key);
    // First expanded round key is d6aa74fd d2af72fa daa678f1
    // d6ab76fe (FIPS-197 Appendix A), little-endian halves:
    assert_eq!(
        rk[1].0,
        u64::from_le_bytes([0xd6, 0xaa, 0x74, 0xfd, 0xd2, 0xaf, 0x72, 0xfa])
    );
    assert_eq!(
        rk[1].1,
        u64::from_le_bytes([0xda, 0xa6, 0x78, 0xf1, 0xd6, 0xab, 0x76, 0xfe])
    );

    let mut s0 = u64::from_le_bytes(pt[0..8].try_into().unwrap()) ^ rk[0].0;
    let mut s1 = u64::from_le_bytes(pt[8..16].try_into().unwrap()) ^ rk[0].1;
    for r in 1..10 {
        let (t0, t1) = (
            pure::aes64esm(s0, s1) ^ rk[r].0,
            pure::aes64esm(s1, s0) ^ rk[r].1,
        );
        s0 = t0;
        s1 = t1;
    }
    let (c0, c1) = (
        pure::aes64es(s0, s1) ^ rk[10].0,
        pure::aes64es(s1, s0) ^ rk[10].1,
    );
    let mut ct = [0u8; 16];
    ct[0..8].copy_from_slice(&c0.to_le_bytes());
    ct[8..16].copy_from_slice(&c1.to_le_bytes());
    assert_eq!(
        ct,
        [
            0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30, 0xd8, 0xcd, 0xb7, 0x80, 0x70, 0xb4,
            0xc5, 0x5a
        ]
    );

    // Decrypt: equivalent inverse cipher (aes64im-prepared
    // middle round keys), back to the plaintext.
    let (mut d0, mut d1) = (c0 ^ rk[10].0, c1 ^ rk[10].1);
    for r in (1..10).rev() {
        let (t0, t1) = (
            pure::aes64dsm(d0, d1) ^ pure::aes64im(rk[r].0),
            pure::aes64dsm(d1, d0) ^ pure::aes64im(rk[r].1),
        );
        d0 = t0;
        d1 = t1;
    }
    let (p0, p1) = (
        pure::aes64ds(d0, d1) ^ rk[0].0,
        pure::aes64ds(d1, d0) ^ rk[0].1,
    );
    let mut back = [0u8; 16];
    back[0..8].copy_from_slice(&p0.to_le_bytes());
    back[8..16].copy_from_slice(&p1.to_le_bytes());
    assert_eq!(back, pt);
}

#[test]
fn aes_rcon_values() {
    let expected = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36];
    for (r, e) in expected.iter().enumerate() {
        assert_eq!(pure::aes_rcon(r as u32), *e);
    }
}

const K256: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];
const K512: [u64; 80] = [
    0x428a2f98d728ae22,
    0x7137449123ef65cd,
    0xb5c0fbcfec4d3b2f,
    0xe9b5dba58189dbbc,
    0x3956c25bf348b538,
    0x59f111f1b605d019,
    0x923f82a4af194f9b,
    0xab1c5ed5da6d8118,
    0xd807aa98a3030242,
    0x12835b0145706fbe,
    0x243185be4ee4b28c,
    0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f,
    0x80deb1fe3b1696b1,
    0x9bdc06a725c71235,
    0xc19bf174cf692694,
    0xe49b69c19ef14ad2,
    0xefbe4786384f25e3,
    0x0fc19dc68b8cd5b5,
    0x240ca1cc77ac9c65,
    0x2de92c6f592b0275,
    0x4a7484aa6ea6e483,
    0x5cb0a9dcbd41fbd4,
    0x76f988da831153b5,
    0x983e5152ee66dfab,
    0xa831c66d2db43210,
    0xb00327c898fb213f,
    0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2,
    0xd5a79147930aa725,
    0x06ca6351e003826f,
    0x142929670a0e6e70,
    0x27b70a8546d22ffc,
    0x2e1b21385c26c926,
    0x4d2c6dfc5ac42aed,
    0x53380d139d95b3df,
    0x650a73548baf63de,
    0x766a0abb3c77b2a8,
    0x81c2c92e47edaee6,
    0x92722c851482353b,
    0xa2bfe8a14cf10364,
    0xa81a664bbc423001,
    0xc24b8b70d0f89791,
    0xc76c51a30654be30,
    0xd192e819d6ef5218,
    0xd69906245565a910,
    0xf40e35855771202a,
    0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8,
    0x1e376c085141ab53,
    0x2748774cdf8eeb99,
    0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63,
    0x4ed8aa4ae3418acb,
    0x5b9cca4f7763e373,
    0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc,
    0x78a5636f43172f60,
    0x84c87814a1f0ab72,
    0x8cc702081a6439ec,
    0x90befffa23631e28,
    0xa4506cebde82bde9,
    0xbef9a3f7b2c67915,
    0xc67178f2e372532b,
    0xca273eceea26619c,
    0xd186b8c721c0c207,
    0xeada7dd6cde0eb1e,
    0xf57d4f7fee6ed178,
    0x06f067aa72176fba,
    0x0a637dc5a2c898a6,
    0x113f9804bef90dae,
    0x1b710b35131c471b,
    0x28db77f523047d84,
    0x32caab7b40c72493,
    0x3c9ebe0a15c9bebc,
    0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6,
    0x597f299cfc657e2a,
    0x5fcb6fab3ad6faec,
    0x6c44198c4a475817,
];

#[test]
fn sha256_abc_kat() {
    // FIPS 180-4: SHA-256("abc") =
    // ba7816bf 8f01cfea 414140de 5dae2223
    // b00361a3 96177a9c b410ff61 f20015ad
    let mut w = [0u32; 64];
    w[0] = 0x6162_6380;
    w[15] = 24;
    for t in 16..64 {
        w[t] = pure::sha256_schedule_word(w[t - 16], w[t - 15], w[t - 7], w[t - 2]);
    }
    let h0: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let mut state = h0;
    for t in 0..64 {
        state = pure::sha256_round(state, K256[t], w[t]);
    }
    let digest: [u32; 8] = core::array::from_fn(|i| h0[i].wrapping_add(state[i]));
    assert_eq!(
        digest,
        [
            0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61,
            0xf20015ad
        ]
    );
}

#[test]
fn sha512_abc_kat() {
    // FIPS 180-4: SHA-512("abc") =
    // ddaf35a193617aba cc417349ae204131
    // 12e6fa4e89a97ea2 0a9eeee64b55d39a
    // 2192992a274fc1a8 36ba3c23a3feebbd
    // 454d4423643ce80e 2a9ac94fa54ca49f
    let mut w = [0u64; 80];
    w[0] = 0x6162_6380_0000_0000;
    w[15] = 24;
    for t in 16..80 {
        w[t] = pure::sha512_schedule_word(w[t - 16], w[t - 15], w[t - 7], w[t - 2]);
    }
    let h0: [u64; 8] = [
        0x6a09e667f3bcc908,
        0xbb67ae8584caa73b,
        0x3c6ef372fe94f82b,
        0xa54ff53a5f1d36f1,
        0x510e527fade682d1,
        0x9b05688c2b3e6c1f,
        0x1f83d9abfb41bd6b,
        0x5be0cd19137e2179,
    ];
    let mut state = h0;
    for t in 0..80 {
        state = pure::sha512_round(state, K512[t], w[t]);
    }
    let digest: [u64; 8] = core::array::from_fn(|i| h0[i].wrapping_add(state[i]));
    assert_eq!(
        digest,
        [
            0xddaf35a193617aba,
            0xcc417349ae204131,
            0x12e6fa4e89a97ea2,
            0x0a9eeee64b55d39a,
            0x2192992a274fc1a8,
            0x36ba3c23a3feebbd,
            0x454d4423643ce80e,
            0x2a9ac94fa54ca49f
        ]
    );
}

#[test]
fn sha_sigma_spot() {
    // Ch/Maj truth-table spot checks and sigma of zero.
    assert_eq!(
        pure::sha256_ch(0xffff_ffff, 0x1234_5678, 0x9abc_def0),
        0x1234_5678
    );
    assert_eq!(pure::sha256_ch(0, 0x1234_5678, 0x9abc_def0), 0x9abc_def0);
    assert_eq!(
        pure::sha512_maj(0xffff_ffff_ffff_ffff, 0x1234, 0x5678),
        0x1234 | 0x5678
    );
    assert_eq!(pure::sha256_sig0(0), 0);
    assert_eq!(pure::sha512_sum1(0), 0);
    assert_eq!(
        pure::sha256_sig0(1),
        (1u32).rotate_right(7) ^ (1u32).rotate_right(18)
    );
}
