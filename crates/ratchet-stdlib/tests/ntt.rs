//! Judge for `ratchet_stdlib::ntt`: generated zetas vs the
//! pq-crystals tables, reductions vs an exact modular
//! golden, forward NTT vs the FIPS 203 definition, and
//! NTT-domain multiplication vs naive negacyclic
//! polynomial multiplication for both moduli. See the
//! module docs in `src/ntt.rs`.

use ratchet_stdlib::ntt::{
    dilithium_caddq, dilithium_freeze, dilithium_invntt_tomont, dilithium_montgomery_reduce,
    dilithium_ntt, dilithium_pointwise_montgomery, dilithium_reduce32, dilithium_zeta,
    kyber_barrett_reduce, kyber_caddq, kyber_freeze, kyber_invntt_tomont, kyber_montgomery_reduce,
    kyber_ntt, kyber_poly_basemul_montgomery, kyber_zeta, DILITHIUM_Q, KYBER_Q,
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
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn mod_norm(x: i128, q: i128) -> i128 {
    ((x % q) + q) % q
}

/// Naive negacyclic product mod x^256 + 1, canonical
/// residues. The independent golden for both moduli.
fn naive_mul(a: &[i128; 256], b: &[i128; 256], q: i128) -> [i128; 256] {
    let mut c = [0i128; 256];
    for i in 0..256 {
        for j in 0..256 {
            let sign = if i + j < 256 { 1 } else { -1 };
            c[(i + j) % 256] += sign * a[i] * b[j];
        }
    }
    for v in c.iter_mut() {
        *v = mod_norm(*v, q);
    }
    c
}

#[test]
fn kyber_zetas_match_pqcrystals_table() {
    // pq-crystals kyber/ref/ntt.c `zetas[128]`.
    const ZETAS: [i16; 128] = [
        -1044, -758, -359, -1517, 1493, 1422, 287, 202, -171, 622, 1577, 182, 962, -1202, -1474,
        1468, 573, -1325, 264, 383, -829, 1458, -1602, -130, -681, 1017, 732, 608, -1542, 411,
        -205, -1571, 1223, 652, -552, 1015, -1293, 1491, -282, -1544, 516, -8, -320, -666, -1618,
        -1162, 126, 1469, -853, -90, -271, 830, 107, -1421, -247, -951, -398, 961, -1508, -725,
        448, -1065, 677, -1275, -1103, 430, 555, 843, -1251, 871, 1550, 105, 422, 587, 177, -235,
        -291, -460, 1574, 1653, -246, 778, 1159, -147, -777, 1483, -602, 1119, -1590, 644, -872,
        349, 418, 329, -156, -75, 817, 1097, 603, 610, 1322, -1285, -1465, 384, -1215, -136, 1218,
        -1335, -874, 220, -1187, -1659, -1185, -1530, -1278, 794, -1510, -854, -870, 478, -108,
        -308, 996, 991, 958, -1460, 1522, 1628,
    ];
    for k in 0..128u32 {
        assert_eq!(kyber_zeta(k), ZETAS[k as usize], "k={k}");
    }
}

#[test]
fn dilithium_zetas_match_pqcrystals_table() {
    // pq-crystals dilithium/ref/ntt.c `zetas[256]`; index 0
    // is stored as 0 upstream and never read — the
    // definitional value MONT = -4186625 is checked
    // separately, the table is checked from index 1.
    const ZETAS: [i32; 256] = [
        0, 25847, -2608894, -518909, 237124, -777960, -876248, 466468, 1826347, 2353451, -359251,
        -2091905, 3119733, -2884855, 3111497, 2680103, 2725464, 1024112, -1079900, 3585928,
        -549488, -1119584, 2619752, -2108549, -2118186, -3859737, -1399561, -3277672, 1757237,
        -19422, 4010497, 280005, 2706023, 95776, 3077325, 3530437, -1661693, -3592148, -2537516,
        3915439, -3861115, -3043716, 3574422, -2867647, 3539968, -300467, 2348700, -539299,
        -1699267, -1643818, 3505694, -3821735, 3507263, -2140649, -1600420, 3699596, 811944,
        531354, 954230, 3881043, 3900724, -2556880, 2071892, -2797779, -3930395, -1528703,
        -3677745, -3041255, -1452451, 3475950, 2176455, -1585221, -1257611, 1939314, -4083598,
        -1000202, -3190144, -3157330, -3632928, 126922, 3412210, -983419, 2147896, 2715295,
        -2967645, -3693493, -411027, -2477047, -671102, -1228525, -22981, -1308169, -381987,
        1349076, 1852771, -1430430, -3343383, 264944, 508951, 3097992, 44288, -1100098, 904516,
        3958618, -3724342, -8578, 1653064, -3249728, 2389356, -210977, 759969, -1316856, 189548,
        -3553272, 3159746, -1851402, -2409325, -177440, 1315589, 1341330, 1285669, -1584928,
        -812732, -1439742, -3019102, -3881060, -3628969, 3839961, 2091667, 3407706, 2316500,
        3817976, -3342478, 2244091, -2446433, -3562462, 266997, 2434439, -1235728, 3513181,
        -3520352, -3759364, -1197226, -3193378, 900702, 1859098, 909542, 819034, 495491, -1613174,
        -43260, -522500, -655327, -3122442, 2031748, 3207046, -3556995, -525098, -768622, -3595838,
        342297, 286988, -2437823, 4108315, 3437287, -3342277, 1735879, 203044, 2842341, 2691481,
        -2590150, 1265009, 4055324, 1247620, 2486353, 1595974, -3767016, 1250494, 2635921,
        -3548272, -2994039, 1869119, 1903435, -1050970, -1333058, 1237275, -3318210, -1430225,
        -451100, 1312455, 3306115, -1962642, -1279661, 1917081, -2546312, -1374803, 1500165,
        777191, 2235880, 3406031, -542412, -2831860, -1671176, -1846953, -2584293, -3724270,
        594136, -3776993, -2013608, 2432395, 2454455, -164721, 1957272, 3369112, 185531, -1207385,
        -3183426, 162844, 1616392, 3014001, 810149, 1652634, -3694233, -1799107, -3038916, 3523897,
        3866901, 269760, 2213111, -975884, 1717735, 472078, -426683, 1723600, -1803090, 1910376,
        -1667432, -1104333, -260646, -3833893, -2939036, -2235985, -420899, -2286327, 183443,
        -976891, 1612842, -3545687, -554416, 3919660, -48306, -1362209, 3937738, 1400424, -846154,
        1976782,
    ];
    assert_eq!(dilithium_zeta(0), -4186625);
    for k in 1..256u32 {
        assert_eq!(dilithium_zeta(k), ZETAS[k as usize], "k={k}");
    }
}

#[test]
fn kyber_reductions_vs_exact_golden() {
    let q = KYBER_Q as i128;
    // R^-1 mod q via brute force.
    let r = 65536i128 % q;
    let r_inv = (1..q).find(|x| (r * x) % q == 1).unwrap();
    let mut rng = Rng(0x1111_2222_3333_4444);
    // Montgomery: input bound {-q*2^15, ..., q*2^15-1}.
    let bound = (KYBER_Q as i64) * 32768;
    let mut cases: Vec<i32> = vec![0, 1, -1, bound as i32 - 1, -(bound as i32)];
    for _ in 0..5000 {
        cases.push((rng.below((2 * bound) as u64) as i64 - bound) as i32);
    }
    for a in cases {
        let out = kyber_montgomery_reduce(a);
        assert!(out > -KYBER_Q && out < KYBER_Q, "a={a} out={out}");
        assert_eq!(mod_norm(out as i128, q), mod_norm(a as i128 * r_inv, q));
    }
    // Barrett + freeze over the full i16 range (sampled
    // exhaustively: 65536 cases is cheap).
    for a in i16::MIN..=i16::MAX {
        let out = kyber_barrett_reduce(a);
        assert!(out >= -(KYBER_Q - 1) / 2 && out <= (KYBER_Q - 1) / 2);
        assert_eq!(mod_norm(out as i128, q), mod_norm(a as i128, q));
        let f = kyber_freeze(a);
        assert!((0..KYBER_Q).contains(&f));
        assert_eq!(f as i128, mod_norm(a as i128, q));
        assert_eq!(kyber_caddq(-1), KYBER_Q - 1);
        assert_eq!(kyber_caddq(5), 5);
    }
}

#[test]
fn dilithium_reductions_vs_exact_golden() {
    let q = DILITHIUM_Q as i128;
    let r = (1i128 << 32) % q;
    // R^-1 mod q: 2^-32 mod q via Fermat (q prime).
    let mut r_inv = 1i128;
    let mut base = r;
    let mut e = q - 2;
    while e > 0 {
        if e & 1 != 0 {
            r_inv = r_inv * base % q;
        }
        base = base * base % q;
        e >>= 1;
    }
    let mut rng = Rng(0x5555_6666_7777_8888);
    for _ in 0..5000 {
        // Products of two centred coefficients: the actual
        // Montgomery input shape, well inside the bound.
        let a = rng.below((2 * DILITHIUM_Q) as u64) as i64 - DILITHIUM_Q as i64;
        let b = rng.below((2 * DILITHIUM_Q) as u64) as i64 - DILITHIUM_Q as i64;
        let prod = a * b;
        let out = dilithium_montgomery_reduce(prod);
        assert!(out > -DILITHIUM_Q && out < DILITHIUM_Q);
        assert_eq!(mod_norm(out as i128, q), mod_norm(prod as i128 * r_inv, q));
        // reduce32 / freeze on a in the documented range.
        let x = (rng.next() as i32).min(i32::MAX - (1 << 22));
        let red = dilithium_reduce32(x);
        assert!((-6283008..=6283008).contains(&red), "x={x} red={red}");
        assert_eq!(mod_norm(red as i128, q), mod_norm(x as i128, q));
        let f = dilithium_freeze(x);
        assert!((0..DILITHIUM_Q).contains(&f));
        assert_eq!(f as i128, mod_norm(x as i128, q));
    }
    assert_eq!(dilithium_caddq(-1), DILITHIUM_Q - 1);
    assert_eq!(dilithium_caddq(5), 5);
}

/// FIPS 203 Algorithm 9 (NTT) transcribed with plain
/// modular arithmetic: zeta = 17^bitrev7(k) mod q, no
/// Montgomery form anywhere.
fn fips203_ntt(f: [i16; 256]) -> [i16; 256] {
    let q = KYBER_Q as i32;
    let mut out = [0i32; 256];
    for i in 0..256 {
        out[i] = ((f[i] as i32 % q) + q) % q;
    }
    let bitrev7 = |k: u32| -> u32 {
        let mut r = 0u32;
        for i in 0..7 {
            r = (r << 1) | ((k >> i) & 1);
        }
        r
    };
    let mut k = 1u32;
    let mut len = 128usize;
    while len >= 2 {
        let mut start = 0usize;
        while start < 256 {
            let mut zeta = 1i32;
            for _ in 0..bitrev7(k) {
                zeta = zeta * 17 % q;
            }
            k += 1;
            for j in start..start + len {
                let t = zeta * out[j + len] % q;
                out[j + len] = ((out[j] - t) % q + q) % q;
                out[j] = (out[j] + t) % q;
            }
            start += 2 * len;
        }
        len /= 2;
    }
    let mut res = [0i16; 256];
    for i in 0..256 {
        res[i] = out[i] as i16;
    }
    res
}

#[test]
fn kyber_ntt_matches_fips203_definition() {
    let mut rng = Rng(0x9999_aaaa_bbbb_cccc);
    for _ in 0..20 {
        let mut a = [0i16; 256];
        for v in a.iter_mut() {
            *v = rng.below(KYBER_Q as u64) as i16;
        }
        let got = kyber_ntt(a);
        let want = fips203_ntt(a);
        for i in 0..256 {
            assert_eq!(
                mod_norm(got[i] as i128, KYBER_Q as i128),
                want[i] as i128,
                "i={i}"
            );
            assert!(got[i].abs() < 8 * KYBER_Q);
        }
    }
}

#[test]
fn kyber_polymul_vs_naive_golden() {
    let mut rng = Rng(0xdddd_eeee_ffff_0001);
    for trial in 0..10 {
        let mut a = [0i16; 256];
        let mut b = [0i16; 256];
        for i in 0..256 {
            a[i] = if trial == 0 {
                (i % 7) as i16
            } else {
                rng.below(KYBER_Q as u64) as i16
            };
            b[i] = if trial == 0 {
                ((255 - i) % 5) as i16
            } else {
                rng.below(KYBER_Q as u64) as i16
            };
        }
        let prod = kyber_invntt_tomont(kyber_poly_basemul_montgomery(kyber_ntt(a), kyber_ntt(b)));
        let a128: [i128; 256] = a.map(|x| x as i128);
        let b128: [i128; 256] = b.map(|x| x as i128);
        let want = naive_mul(&a128, &b128, KYBER_Q as i128);
        for i in 0..256 {
            assert_eq!(
                mod_norm(prod[i] as i128, KYBER_Q as i128),
                want[i],
                "trial={trial} i={i}"
            );
        }
    }
    // invntt_tomont(ntt(a)) = a * R mod q, not a (upstream
    // Montgomery convention, pinned here so it cannot drift
    // silently). Input to invntt must be reduced first:
    // freeze each NTT coefficient into [0, q) — wait, that
    // changes nothing modulo q, and the inverse transform
    // is linear over Z_q, so the result is still a*R.
    let mut a = [0i16; 256];
    for i in 0..256 {
        a[i] = rng.below(KYBER_Q as u64) as i16;
    }
    let hat = kyber_ntt(a);
    let mut hat_red = [0i16; 256];
    for i in 0..256 {
        hat_red[i] = kyber_freeze(hat[i]);
    }
    let back = kyber_invntt_tomont(hat_red);
    let r = 65536i128 % KYBER_Q as i128;
    for i in 0..256 {
        assert_eq!(
            mod_norm(back[i] as i128, KYBER_Q as i128),
            (a[i] as i128 * r) % KYBER_Q as i128,
            "i={i}"
        );
    }
}

#[test]
fn dilithium_polymul_vs_naive_golden() {
    let mut rng = Rng(0x1234_0000_5678_0000);
    for trial in 0..6 {
        let mut a = [0i32; 256];
        let mut b = [0i32; 256];
        for i in 0..256 {
            a[i] = if trial == 0 {
                (i % 11) as i32
            } else {
                rng.below(DILITHIUM_Q as u64) as i32
            };
            b[i] = if trial == 0 {
                ((255 - i) % 7) as i32
            } else {
                rng.below(DILITHIUM_Q as u64) as i32
            };
        }
        // Pointwise Montgomery output satisfies |c| < q, the
        // documented invntt_tomont input bound.
        let prod = dilithium_invntt_tomont(dilithium_pointwise_montgomery(
            dilithium_ntt(a),
            dilithium_ntt(b),
        ));
        let a128: [i128; 256] = a.map(|x| x as i128);
        let b128: [i128; 256] = b.map(|x| x as i128);
        let want = naive_mul(&a128, &b128, DILITHIUM_Q as i128);
        for i in 0..256 {
            assert_eq!(
                mod_norm(prod[i] as i128, DILITHIUM_Q as i128),
                want[i],
                "trial={trial} i={i}"
            );
        }
    }
    // Round-trip with the Montgomery factor: freeze NTT
    // coefficients into [0, q) first (invntt input bound),
    // then invntt_tomont(ntt(a)) = a * R mod q.
    let mut a = [0i32; 256];
    for i in 0..256 {
        a[i] = rng.below(DILITHIUM_Q as u64) as i32;
    }
    let hat = dilithium_ntt(a);
    let mut hat_red = [0i32; 256];
    for i in 0..256 {
        hat_red[i] = dilithium_freeze(hat[i]);
    }
    let back = dilithium_invntt_tomont(hat_red);
    let r = (1i128 << 32) % DILITHIUM_Q as i128;
    for i in 0..256 {
        assert_eq!(
            mod_norm(back[i] as i128, DILITHIUM_Q as i128),
            (a[i] as i128 * r) % DILITHIUM_Q as i128,
            "i={i}"
        );
    }
}
