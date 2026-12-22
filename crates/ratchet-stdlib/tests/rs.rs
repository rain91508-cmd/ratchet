//! Judge for `ratchet_stdlib::rs`: directed KAT, seeded-
//! random error/erasure/mixed corruption sweeps up to the
//! `2e + s <= NSYM` bound, beyond-bound behaviour, and the
//! erasure-matrix MDS sweep. See module docs in
//! `src/rs.rs` — in particular erasure recovery and error
//! decoding are different contracts with different parity
//! constructions.

use ratchet_stdlib::rs::{
    rs_decode, rs_decode_erasures, rs_encode, rs_erasure_parity, rs_erasure_recover, rs_gf_exp,
    rs_gf_inv, rs_gf_log, rs_gf_mul, rs_syndromes,
};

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
    fn byte(&mut self) -> u8 {
        self.next() as u8
    }
    /// `count` distinct positions in `0..n`.
    fn positions(&mut self, n: usize, count: usize) -> Vec<usize> {
        let mut pool: Vec<usize> = (0..n).collect();
        for i in 0..count {
            let j = i + (self.next() as usize) % (n - i);
            pool.swap(i, j);
        }
        pool.truncate(count);
        pool
    }
}

#[test]
fn gf_primitive_element() {
    // alpha = 2 generates GF(2^8)/0x11d.
    let mut seen = [false; 256];
    for e in 0..255u32 {
        let v = rs_gf_exp(e);
        assert_ne!(v, 0);
        assert!(!seen[v as usize]);
        seen[v as usize] = true;
        assert_eq!(rs_gf_log(v), e);
    }
    assert_eq!(rs_gf_exp(255), 1);
    for a in 1..=255u8 {
        assert_eq!(rs_gf_mul(a, rs_gf_inv(a)), 1);
    }
}

#[test]
fn encode_known_answer() {
    // Directed KAT: 16-byte message, NSYM = 10, fcr = 0.
    // Parity cross-checked against an independent Python
    // implementation of the same generator-polynomial
    // definition; zero syndromes asserted here.
    let msg: [u8; 16] = [
        0x40, 0xd2, 0x75, 0x47, 0x76, 0x17, 0x32, 0x06, 0x27, 0x26, 0x96, 0xc6, 0xc6, 0x96, 0x70,
        0xec,
    ];
    let cw = rs_encode::<16, 26>(msg, 0);
    let want_parity: [u8; 10] = [0xbc, 0x2a, 0x90, 0x13, 0x6b, 0xaf, 0xef, 0xfd, 0x4b, 0xe0];
    assert_eq!(&cw[..16], &msg);
    assert_eq!(&cw[16..], &want_parity);
    assert_eq!(rs_syndromes::<26, 10>(cw, 0), [0u8; 10]);
    // Wrong fcr must not validate.
    assert_ne!(rs_syndromes::<26, 10>(cw, 1), [0u8; 10]);
    // Clean decode is the identity with zero corrections.
    let dec = rs_decode::<26, 10>(cw, 0);
    assert!(dec.success);
    assert_eq!(dec.codeword, cw);
    assert_eq!(dec.errors_corrected, 0);
}

/// One (K, NSYM, fcr) configuration: every error count
/// 0..=t, erasure counts 0..=NSYM, and mixed patterns on
/// the 2e + s = NSYM boundary, seeded-random positions
/// and magnitudes.
fn sweep<const K: usize, const N: usize, const NSYM: usize>(fcr: u32, trials: usize, seed: u64) {
    assert_eq!(K + NSYM, N);
    let mut rng = Rng(seed);
    for _ in 0..trials {
        let mut msg = [0u8; K];
        for v in msg.iter_mut() {
            *v = rng.byte();
        }
        let cw = rs_encode::<K, N>(msg, fcr);
        assert_eq!(rs_syndromes::<N, NSYM>(cw, fcr), [0u8; NSYM]);
        // Errors only, 0..=t.
        for e in 0..=(NSYM / 2) {
            let mut rc = cw;
            for p in rng.positions(N, e) {
                rc[p] ^= rng.byte() | 1;
            }
            let dec = rs_decode::<N, NSYM>(rc, fcr);
            assert!(dec.success, "K={K} NSYM={NSYM} fcr={fcr} e={e}");
            assert_eq!(dec.codeword, cw);
            assert_eq!(dec.errors_corrected as usize, e);
        }
        // Erasures only, 0..=NSYM (values overwritten with
        // garbage, positions known).
        for s in 0..=NSYM {
            let pos = rng.positions(N, s);
            let mut rc = cw;
            for &p in &pos {
                rc[p] = rng.byte();
            }
            let mut erasures = [0u32; 64];
            for (i, &p) in pos.iter().enumerate() {
                erasures[i] = p as u32;
            }
            // S is a const generic; dispatch on the values
            // this sweep uses via a fixed-size call with
            // padding is not possible (duplicates are
            // rejected), so use the array-slice form below.
            let dec = decode_with_erasures::<N, NSYM>(rc, &erasures[..s], fcr);
            assert!(dec.success, "K={K} NSYM={NSYM} fcr={fcr} s={s}");
            assert_eq!(dec.codeword, cw);
        }
        // Mixed: 2e + s = NSYM or NSYM - 1.
        for s in 0..=NSYM {
            let e = (NSYM - s) / 2;
            let pos = rng.positions(N, s + e);
            let mut rc = cw;
            for &p in &pos[..s] {
                rc[p] = rng.byte();
            }
            for &p in &pos[s..] {
                rc[p] ^= rng.byte() | 1;
            }
            let erasures: Vec<u32> = pos[..s].iter().map(|&p| p as u32).collect();
            let dec = decode_with_erasures::<N, NSYM>(rc, &erasures, fcr);
            assert!(dec.success, "K={K} NSYM={NSYM} fcr={fcr} s={s} e={e}");
            assert_eq!(dec.codeword, cw);
        }
    }
}

/// The decoder takes erasures as a const-generic array;
/// this test helper instantiates the sizes the sweeps
/// need (0..=32) without duplicating the sweep body.
fn decode_with_erasures<const N: usize, const NSYM: usize>(
    cw: [u8; N],
    erasures: &[u32],
    fcr: u32,
) -> ratchet_stdlib::rs::RsDecoded<N> {
    macro_rules! dispatch {
        ($($s:literal),*) => {
            match erasures.len() {
                $(
                    $s => {
                        let mut arr = [0u32; $s];
                        arr.copy_from_slice(erasures);
                        rs_decode_erasures::<N, NSYM, $s>(cw, arr, fcr)
                    }
                )*
                _ => panic!("unsupported erasure count in test helper"),
            }
        };
    }
    dispatch!(
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
        25, 26, 27, 28, 29, 30, 31, 32
    )
}

#[test]
fn corruption_sweeps() {
    sweep::<16, 26, 10>(0, 30, 0xaaaa_0001);
    sweep::<16, 26, 10>(1, 30, 0xaaaa_0002);
    sweep::<32, 48, 16>(0, 20, 0xbbbb_0003);
    sweep::<32, 48, 16>(1, 20, 0xbbbb_0004);
    sweep::<10, 14, 4>(0, 30, 0xcccc_0005);
    sweep::<223, 255, 32>(0, 3, 0xdddd_0006);
    sweep::<223, 255, 32>(1, 3, 0xdddd_0007);
    sweep::<1, 9, 8>(0, 10, 0xeeee_0008);
}

#[test]
fn beyond_bound_never_silently_original() {
    // t + 1 errors: the decoder must either report failure
    // or miscorrect to a *different* valid codeword; it
    // must never report success with the original codeword
    // (that would mean the corruption was not actually
    // beyond the bound) and never report success with a
    // non-codeword. Count both outcomes.
    let mut rng = Rng(0x9999_1111);
    let (mut detected, mut miscorrected) = (0u32, 0u32);
    for _ in 0..300 {
        let mut msg = [0u8; 32];
        for v in msg.iter_mut() {
            *v = rng.byte();
        }
        let cw = rs_encode::<32, 48>(msg, 0);
        let mut rc = cw;
        for p in rng.positions(48, 9) {
            rc[p] ^= rng.byte() | 1;
        }
        let dec = rs_decode::<48, 16>(rc, 0);
        if dec.success {
            assert_ne!(dec.codeword, cw);
            assert_eq!(rs_syndromes::<48, 16>(dec.codeword, 0), [0u8; 16]);
            miscorrected += 1;
        } else {
            assert_eq!(dec.codeword, rc);
            detected += 1;
        }
    }
    // With NSYM = 16 the overwhelming majority of t+1
    // patterns are detected; require at least 90% so a
    // decoder that always miscorrects cannot pass.
    assert!(
        detected >= 270,
        "detected={detected} miscorrected={miscorrected}"
    );
}

#[test]
fn invalid_erasure_positions_rejected() {
    let cw = rs_encode::<16, 26>([7u8; 16], 0);
    // Out of range.
    assert!(!rs_decode_erasures::<26, 10, 1>(cw, [26], 0).success);
    // Duplicate.
    assert!(!rs_decode_erasures::<26, 10, 2>(cw, [3, 3], 0).success);
    // More erasures than parity symbols.
    let many: [u32; 11] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10];
    assert!(!rs_decode_erasures::<26, 10, 11>(cw, many, 0).success);
}

#[test]
fn erasure_matrix_mds_sweep() {
    // Every surviving K-subset of K+M shards recovers the
    // data (MDS property of the Cauchy matrix), small sizes
    // exhaustively over subsets.
    fn check<const K: usize, const M: usize>(seed: u64) {
        let mut rng = Rng(seed);
        let mut data = [0u8; K];
        for v in data.iter_mut() {
            *v = rng.byte();
        }
        let parity = rs_erasure_parity::<K, M>(data);
        let mut shards = vec![0u8; K + M];
        shards[..K].copy_from_slice(&data);
        shards[K..].copy_from_slice(&parity);
        // Enumerate K-subsets of K+M via bitmask (K+M <= 12
        // in the exhaustive calls).
        let total = K + M;
        for mask in 0..(1u32 << total) {
            if mask.count_ones() as usize != K {
                continue;
            }
            let mut indices = [0u32; K];
            let mut values = [0u8; K];
            let mut w = 0;
            for i in 0..total {
                if (mask >> i) & 1 != 0 {
                    indices[w] = i as u32;
                    values[w] = shards[i];
                    w += 1;
                }
            }
            let rec = rs_erasure_recover::<K>(indices, values);
            assert!(rec.success, "K={K} M={M} mask={mask:b}");
            assert_eq!(rec.data, data);
        }
    }
    check::<4, 3>(0x1111);
    check::<8, 4>(0x2222);
    check::<1, 4>(0x3333);
    check::<6, 6>(0x4444);
}

#[test]
fn erasure_matrix_random_subsets_large() {
    let mut rng = Rng(0x5555_6666);
    let mut data = [0u8; 16];
    for v in data.iter_mut() {
        *v = rng.byte();
    }
    let parity = rs_erasure_parity::<16, 8>(data);
    let mut shards = [0u8; 24];
    shards[..16].copy_from_slice(&data);
    shards[16..].copy_from_slice(&parity);
    for _ in 0..200 {
        let pos = rng.positions(24, 16);
        let mut indices = [0u32; 16];
        let mut values = [0u8; 16];
        for (i, &p) in pos.iter().enumerate() {
            indices[i] = p as u32;
            values[i] = shards[p];
        }
        let rec = rs_erasure_recover::<16>(indices, values);
        assert!(rec.success);
        assert_eq!(rec.data, data);
    }
    // Duplicate indices are rejected, not silently solved.
    let mut indices = [0u32; 16];
    for i in 0..16 {
        indices[i] = i as u32;
    }
    indices[15] = 0;
    assert!(!rs_erasure_recover::<16>(indices, data).success);
}
