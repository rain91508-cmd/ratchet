//! Tests for `ratchet_stdlib::csa_prefix` (carry-save
//! reduction + parallel-prefix adders).
//!
//! Equivalence judge: exact integer goldens. A test-side
//! big-integer accumulator (little-endian `u64` limbs) sums
//! operands of any width up to 256 bits, so randomized
//! checks past `u128` range are against arithmetic, not
//! against another helper. Exhaustive at small widths:
//! every prefix-adder input pair at N = 1..=8 (all four
//! networks, both carry-ins), every 3:2 / 4:2 compressor
//! input at small N (including `cout` independence of
//! `cin`), and every CSA operand tuple at small K/N.
//! Randomized (deterministic xorshift, fixed seeds):
//! prefix adders at widths 8..=256 including
//! non-powers of two, CSA / multi-operand sums for
//! K = 0..=32. A synth CL component at the bottom
//! exercises every helper through `pure::` calls inside a
//! `#[once]` body, as a model would.

use ratchet::Bits;
use ratchet_stdlib::csa_prefix::pure;

// ---------- exact big-integer golden ----------

/// Little-endian limbs, enough for 512-bit sums of up to
/// 64 operands.
type Big = [u64; 10];

fn big_from_bits<const N: usize>(x: Bits<N>) -> Big {
    let mut out = [0u64; 10];
    for i in 0..N {
        if x.get(i) {
            out[i / 64] |= 1u64 << (i % 64);
        }
    }
    out
}

fn big_add(a: &mut Big, b: &Big) {
    let mut carry = 0u128;
    for i in 0..10 {
        let s = a[i] as u128 + b[i] as u128 + carry;
        a[i] = s as u64;
        carry = s >> 64;
    }
    assert_eq!(carry, 0, "golden overflow");
}

fn big_add_u64(a: &mut Big, v: u64) {
    big_add(a, &{
        let mut b = [0u64; 10];
        b[0] = v;
        b
    });
}

fn big_eq_bits<const N: usize>(a: &Big, x: Bits<N>) -> bool {
    *a == big_from_bits(x)
}

/// `(sum, cout)` golden for `a + b + cin` at width N.
fn check_prefix<const N: usize>(a: Bits<N>, b: Bits<N>, cin: bool, ctx: &str) {
    let mut total = big_from_bits(a);
    big_add(&mut total, &big_from_bits(b));
    big_add_u64(&mut total, cin as u64);
    let mut expected_sum = total;
    let cout = (N..640).any(|i| (total[i / 64] >> (i % 64)) & 1 == 1);
    // Mask total down to N bits for the sum comparison.
    for i in N..640 {
        expected_sum[i / 64] &= !(1u64 << (i % 64));
    }
    let nets: [(&str, (Bits<N>, bool)); 4] = [
        ("kogge_stone", pure::prefix_add_kogge_stone(a, b, cin)),
        ("brent_kung", pure::prefix_add_brent_kung(a, b, cin)),
        ("han_carlson", pure::prefix_add_han_carlson(a, b, cin)),
        ("sklansky", pure::prefix_add_sklansky(a, b, cin)),
    ];
    for (name, (sum, co)) in nets {
        assert!(big_eq_bits(&expected_sum, sum), "{name} sum {ctx}");
        assert_eq!(co, cout, "{name} cout {ctx}");
    }
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 13;
        x ^= x << 7;
        x ^= x >> 17;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn bits<const N: usize>(&mut self) -> Bits<N> {
        let mut out = Bits::<N>::ZERO;
        // One draw per 64-bit chunk, placed bit by bit
        // (test code, clarity over speed).
        let mut base = 0usize;
        while base < N {
            let w = self.next();
            for j in 0..64 {
                if base + j < N && (w >> j) & 1 == 1 {
                    out.set(base + j, true);
                }
            }
            base += 64;
        }
        out
    }
    fn bool(&mut self) -> bool {
        self.next() & 1 == 1
    }
}

// ---------- prefix adders ----------

fn exhaustive_prefix<const N: usize>() {
    for av in 0..(1u64 << N) {
        for bv in 0..(1u64 << N) {
            for cin in [false, true] {
                check_prefix::<N>(
                    Bits::<N>::from_u64(av),
                    Bits::<N>::from_u64(bv),
                    cin,
                    &format!("N={N} a={av} b={bv} cin={cin}"),
                );
            }
        }
    }
}

#[test]
fn prefix_exhaustive_small_widths() {
    exhaustive_prefix::<1>();
    exhaustive_prefix::<2>();
    exhaustive_prefix::<3>();
    exhaustive_prefix::<4>();
    exhaustive_prefix::<5>();
    exhaustive_prefix::<6>();
    exhaustive_prefix::<7>();
    exhaustive_prefix::<8>();
}

fn directed_prefix<const N: usize>() {
    let ones = Bits::<N>::ONES;
    let zero = Bits::<N>::ZERO;
    let one = Bits::<N>::from_u64(1);
    let mut msb = Bits::<N>::ZERO;
    msb.set(N - 1, true);
    let mut alt = Bits::<N>::ZERO;
    let mut alt_inv = Bits::<N>::ZERO;
    for i in 0..N {
        alt.set(i, i % 2 == 0);
        alt_inv.set(i, i % 2 == 1);
    }
    let pats = [zero, one, ones, msb, alt, alt_inv, ones - one];
    for a in pats {
        for b in pats {
            for cin in [false, true] {
                check_prefix::<N>(a, b, cin, &format!("directed N={N}"));
            }
        }
    }
}

fn random_prefix<const N: usize>(rng: &mut Rng, iters: usize) {
    for t in 0..iters {
        let a = rng.bits::<N>();
        let b = rng.bits::<N>();
        let cin = rng.bool();
        check_prefix::<N>(a, b, cin, &format!("random N={N} iter={t}"));
    }
}

#[test]
fn prefix_directed_and_random_wide() {
    directed_prefix::<8>();
    directed_prefix::<16>();
    directed_prefix::<31>();
    directed_prefix::<32>();
    directed_prefix::<33>();
    directed_prefix::<37>();
    directed_prefix::<63>();
    directed_prefix::<64>();
    directed_prefix::<65>();
    directed_prefix::<128>();
    directed_prefix::<256>();

    let mut rng = Rng(0xC5A0_1234_5678_9ABC);
    random_prefix::<8>(&mut rng, 2000);
    random_prefix::<9>(&mut rng, 2000);
    random_prefix::<15>(&mut rng, 2000);
    random_prefix::<16>(&mut rng, 2000);
    random_prefix::<17>(&mut rng, 2000);
    random_prefix::<31>(&mut rng, 2000);
    random_prefix::<32>(&mut rng, 2000);
    random_prefix::<33>(&mut rng, 2000);
    random_prefix::<63>(&mut rng, 1000);
    random_prefix::<64>(&mut rng, 1000);
    random_prefix::<65>(&mut rng, 1000);
    random_prefix::<100>(&mut rng, 1000);
    random_prefix::<127>(&mut rng, 500);
    random_prefix::<128>(&mut rng, 500);
    random_prefix::<129>(&mut rng, 500);
    random_prefix::<192>(&mut rng, 500);
    random_prefix::<255>(&mut rng, 500);
    random_prefix::<256>(&mut rng, 500);
}

// ---------- compressors ----------

#[test]
fn compressors_exhaustive() {
    // 1-bit cells.
    for a in [false, true] {
        for b in [false, true] {
            let (s, c) = pure::half_adder(a, b);
            assert_eq!(a as u32 + b as u32, s as u32 + 2 * c as u32);
            for cin in [false, true] {
                let (s, co) = pure::full_adder(a, b, cin);
                assert_eq!(a as u32 + b as u32 + cin as u32, s as u32 + 2 * co as u32);
            }
        }
    }
    // 3:2 at N=4, every triple: a+b+c == sum + 2*carry.
    for av in 0..16u64 {
        for bv in 0..16u64 {
            for cv in 0..16u64 {
                let (sum, carry) = pure::compress_3_2(
                    Bits::<4>::from_u64(av),
                    Bits::<4>::from_u64(bv),
                    Bits::<4>::from_u64(cv),
                );
                assert_eq!(
                    av + bv + cv,
                    sum.to_u64() + 2 * carry.to_u64(),
                    "3:2 {av} {bv} {cv}"
                );
            }
        }
    }
    // 4:2 at N=3, every quad and carry-in:
    // a+b+c+d+cin == sum + 2*carry + cout[2]*8, and cout
    // independent of cin.
    for av in 0..8u64 {
        for bv in 0..8u64 {
            for cv in 0..8u64 {
                for dv in 0..8u64 {
                    let mut couts = [0u64; 2];
                    for (idx, cin) in [false, true].into_iter().enumerate() {
                        let (sum, carry, cout) = pure::compress_4_2(
                            Bits::<3>::from_u64(av),
                            Bits::<3>::from_u64(bv),
                            Bits::<3>::from_u64(cv),
                            Bits::<3>::from_u64(dv),
                            cin,
                        );
                        couts[idx] = cout.to_u64();
                        assert_eq!(
                            av + bv + cv + dv + cin as u64,
                            sum.to_u64() + 2 * carry.to_u64() + ((cout.to_u64() >> 2) << 3),
                            "4:2 {av} {bv} {cv} {dv} {cin}"
                        );
                    }
                    assert_eq!(couts[0], couts[1], "4:2 cout independence");
                }
            }
        }
    }
    // 4:2 randomized wide.
    let mut rng = Rng(0x4242_4242_4242_4242);
    for _ in 0..2000 {
        let a = rng.bits::<64>();
        let b = rng.bits::<64>();
        let c = rng.bits::<64>();
        let d = rng.bits::<64>();
        let cin = rng.bool();
        let (sum, carry, cout) = pure::compress_4_2(a, b, c, d, cin);
        let mut total = big_from_bits(a);
        big_add(&mut total, &big_from_bits(b));
        big_add(&mut total, &big_from_bits(c));
        big_add(&mut total, &big_from_bits(d));
        big_add_u64(&mut total, cin as u64);
        let mut rhs = big_from_bits(sum);
        let mut carry2 = big_from_bits(carry);
        big_add(&mut carry2, &big_from_bits(carry));
        big_add(&mut rhs, &carry2);
        if cout.get(63) {
            let mut top = [0u64; 10];
            top[1] = 1; // 2^64
            big_add(&mut rhs, &top);
        }
        assert_eq!(total, rhs, "4:2 wide identity");
    }
}

// ---------- CSA trees / multi-operand ----------

fn check_csa<const N: usize, const K: usize, const R: usize>(ops: [Bits<N>; K], ctx: &str) {
    let mut total = [0u64; 10];
    for op in ops {
        big_add(&mut total, &big_from_bits(op));
    }
    for (name, (sum, carry)) in [
        ("wallace", pure::csa_reduce_wallace::<N, K, R>(ops)),
        ("dadda", pure::csa_reduce_dadda::<N, K, R>(ops)),
    ] {
        let mut pair = big_from_bits(sum);
        big_add(&mut pair, &big_from_bits(carry));
        assert_eq!(total, pair, "{name} reduce {ctx}");
    }
    for cin in [false, true] {
        let mut expected = total;
        big_add_u64(&mut expected, cin as u64);
        let cout = (R..640).any(|i| (expected[i / 64] >> (i % 64)) & 1 == 1);
        let mut expected_sum = expected;
        for i in R..640 {
            expected_sum[i / 64] &= !(1u64 << (i % 64));
        }
        for (name, (sum, co)) in [
            (
                "wallace",
                pure::multi_operand_add_wallace::<N, K, R>(ops, cin),
            ),
            ("dadda", pure::multi_operand_add_dadda::<N, K, R>(ops, cin)),
        ] {
            assert!(big_eq_bits(&expected_sum, sum), "{name} multi sum {ctx}");
            assert_eq!(co, cout, "{name} multi cout {ctx}");
        }
    }
}

#[test]
fn csa_exhaustive_small() {
    // K=3, N=4 (R=6): every triple.
    for av in 0..16u64 {
        for bv in 0..16u64 {
            for cv in 0..16u64 {
                check_csa::<4, 3, 6>(
                    [
                        Bits::<4>::from_u64(av),
                        Bits::<4>::from_u64(bv),
                        Bits::<4>::from_u64(cv),
                    ],
                    "K=3 N=4",
                );
            }
        }
    }
    // K=4, N=3 (R=5): every quad.
    for v in 0..4096u64 {
        check_csa::<3, 4, 5>(
            [
                Bits::<3>::from_u64(v),
                Bits::<3>::from_u64(v >> 3),
                Bits::<3>::from_u64(v >> 6),
                Bits::<3>::from_u64(v >> 9),
            ],
            "K=4 N=3",
        );
    }
    // K=5, N=2 (R=5) and K=7, N=2 (R=5): every tuple.
    for v in 0..1024u64 {
        let mut ops = [Bits::<2>::ZERO; 5];
        for (i, op) in ops.iter_mut().enumerate() {
            *op = Bits::<2>::from_u64(v >> (2 * i));
        }
        check_csa::<2, 5, 5>(ops, "K=5 N=2");
    }
    for v in 0..16384u64 {
        let mut ops = [Bits::<2>::ZERO; 7];
        for (i, op) in ops.iter_mut().enumerate() {
            *op = Bits::<2>::from_u64(v >> (2 * i));
        }
        check_csa::<2, 7, 5>(ops, "K=7 N=2");
    }
    // Degenerate K.
    check_csa::<8, 0, 8>([], "K=0");
    check_csa::<8, 1, 8>([Bits::<8>::from_u64(0xA5)], "K=1");
    check_csa::<8, 2, 9>([Bits::<8>::ONES, Bits::<8>::ONES], "K=2 max");
    // Maximal totals (carry-shift truncation would show).
    check_csa::<16, 8, 19>([Bits::<16>::ONES; 8], "K=8 all-ones");
    check_csa::<16, 13, 20>([Bits::<16>::ONES; 13], "K=13 all-ones");
    check_csa::<64, 16, 68>([Bits::<64>::ONES; 16], "K=16 all-ones");
}

fn random_csa<const N: usize, const K: usize, const R: usize>(rng: &mut Rng, iters: usize) {
    for t in 0..iters {
        let mut ops = [Bits::<N>::ZERO; K];
        for op in ops.iter_mut() {
            *op = rng.bits::<N>();
        }
        check_csa::<N, K, R>(ops, &format!("random N={N} K={K} iter={t}"));
    }
}

#[test]
fn csa_randomized() {
    let mut rng = Rng(0x5EED_C5A5_1234_9876);
    random_csa::<8, 3, 10>(&mut rng, 1000);
    random_csa::<8, 4, 10>(&mut rng, 1000);
    random_csa::<8, 5, 11>(&mut rng, 1000);
    random_csa::<8, 6, 11>(&mut rng, 1000);
    random_csa::<8, 7, 11>(&mut rng, 1000);
    random_csa::<8, 8, 11>(&mut rng, 1000);
    random_csa::<8, 9, 12>(&mut rng, 1000);
    random_csa::<16, 13, 20>(&mut rng, 1000);
    random_csa::<16, 19, 21>(&mut rng, 500);
    random_csa::<32, 16, 36>(&mut rng, 500);
    random_csa::<32, 28, 37>(&mut rng, 500);
    random_csa::<64, 8, 67>(&mut rng, 500);
    random_csa::<64, 32, 69>(&mut rng, 200);
    random_csa::<128, 8, 131>(&mut rng, 200);
    random_csa::<256, 8, 259>(&mut rng, 100);
    random_csa::<256, 16, 260>(&mut rng, 100);
    // Wider-than-minimum R is accepted.
    random_csa::<8, 4, 16>(&mut rng, 200);
}

#[test]
fn schedule_tables() {
    // csa_result_width
    assert_eq!(pure::csa_result_width(8, 0), 8);
    assert_eq!(pure::csa_result_width(8, 1), 8);
    assert_eq!(pure::csa_result_width(8, 2), 9);
    assert_eq!(pure::csa_result_width(8, 3), 10);
    assert_eq!(pure::csa_result_width(8, 4), 10);
    assert_eq!(pure::csa_result_width(8, 5), 11);
    assert_eq!(pure::csa_result_width(64, 16), 68);
    assert_eq!(pure::csa_result_width(256, 32), 261);
    // Dadda targets: sequence 2,3,4,6,9,13,19,28,42.
    let targets = [
        (3, 2),
        (4, 3),
        (5, 4),
        (6, 4),
        (7, 6),
        (9, 6),
        (10, 9),
        (13, 9),
        (14, 13),
        (19, 13),
        (20, 19),
        (28, 19),
        (29, 28),
        (42, 28),
        (43, 42),
    ];
    for (k, t) in targets {
        assert_eq!(pure::dadda_target(k), t, "dadda_target({k})");
    }
    assert_eq!(pure::dadda_target(0), 0);
    assert_eq!(pure::dadda_target(2), 2);
    // Levels: Wallace and Dadda agree (both minimal).
    let levels = [
        (0, 0),
        (1, 0),
        (2, 0),
        (3, 1),
        (4, 2),
        (5, 3),
        (6, 3),
        (7, 4),
        (9, 4),
        (10, 5),
        (13, 5),
        (16, 6),
        (19, 6),
        (28, 7),
        (32, 8),
        (42, 8),
        (64, 10),
    ];
    for (k, l) in levels {
        assert_eq!(pure::wallace_levels(k), l, "wallace_levels({k})");
        assert_eq!(pure::dadda_levels(k), l, "dadda_levels({k})");
    }
    for k in 0..=512u32 {
        assert_eq!(pure::wallace_levels(k), pure::dadda_levels(k));
    }
}

#[test]
#[should_panic]
fn csa_result_too_narrow_panics() {
    // K=4, N=8 needs R >= 10.
    let _ = pure::csa_reduce_wallace::<8, 4, 9>([Bits::<8>::ONES; 4]);
}

// ---------- helpers inside a CL model, via pure:: calls ----------

use ratchet::{bind, Caller, Next, Pending, Sim};

#[ratchet::cl_component(synth)]
pub struct CsaPrefixProbe {
    #[ratchet::state(default = 0)]
    pub result: u64,
    #[ratchet::next]
    pub result_next: Next<u64>,
    #[ratchet::pending(vis = bypass)]
    pub req: Pending<u64>,
}

impl CsaPrefixProbe {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[ratchet::cl_impl]
impl CsaPrefixProbe {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, msg: u64) {
        self.req.set(msg);
    }

    #[once]
    pub fn up_work(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            let a = Bits::<32>::from_u64(v);
            let b = Bits::<32>::from_u64(v >> 32);
            let cin = v & 1 == 1;
            let (ks, ks_co) = pure::prefix_add_kogge_stone(a, b, cin);
            let (bk, bk_co) = pure::prefix_add_brent_kung(a, b, cin);
            let (hc, hc_co) = pure::prefix_add_han_carlson(a, b, cin);
            let (sk, sk_co) = pure::prefix_add_sklansky(a, b, cin);
            let (s32, c32) = pure::compress_3_2(a, b, ks);
            let (s42, c42, co42) = pure::compress_4_2(a, b, bk, hc, cin);
            let ops = [
                Bits::<16>::from_u64(v),
                Bits::<16>::from_u64(v >> 16),
                Bits::<16>::from_u64(v >> 32),
                Bits::<16>::from_u64(v >> 48),
                sk.slice::<16>(0),
                s32.slice::<16>(0),
                c32.slice::<16>(0),
                s42.slice::<16>(0),
            ];
            let (rw, cw) = pure::csa_reduce_wallace::<16, 8, 19>(ops);
            let (rd, cd) = pure::csa_reduce_dadda::<16, 8, 19>(ops);
            let (mw, mw_co) = pure::multi_operand_add_wallace::<16, 8, 19>(ops, cin);
            let (md, md_co) = pure::multi_operand_add_dadda::<16, 8, 19>(ops, cin);
            let co_bits = (ks_co as u64)
                | (bk_co as u64) << 1
                | (hc_co as u64) << 2
                | (sk_co as u64) << 3
                | (mw_co as u64) << 4
                | (md_co as u64) << 5;
            let levels = pure::wallace_levels(8) as u64
                + pure::dadda_levels(8) as u64
                + pure::dadda_target(8) as u64
                + pure::csa_result_width(16, 8) as u64;
            let (fa_s, fa_c) = pure::full_adder(cin, ks_co, bk_co);
            let (ha_s, ha_c) = pure::half_adder(hc_co, sk_co);
            self.result_next.set(
                ks.to_u64()
                    .wrapping_add(bk.to_u64().rotate_left(7))
                    .wrapping_add(hc.to_u64().rotate_left(13))
                    .wrapping_add(sk.to_u64().rotate_left(19))
                    .wrapping_add(c42.to_u64().rotate_left(23))
                    .wrapping_add(co42.to_u64().rotate_left(29))
                    .wrapping_add(rw.to_u64().rotate_left(31))
                    .wrapping_add(cw.to_u64().rotate_left(37))
                    .wrapping_add(rd.to_u64().rotate_left(41))
                    .wrapping_add(cd.to_u64().rotate_left(43))
                    .wrapping_add(mw.to_u64().rotate_left(47))
                    .wrapping_add(md.to_u64().rotate_left(53))
                    .wrapping_add(co_bits << 56)
                    .wrapping_add(levels)
                    .wrapping_add((fa_s as u64) << 60)
                    .wrapping_add((fa_c as u64) << 61)
                    .wrapping_add((ha_s as u64) << 62)
                    .wrapping_add((ha_c as u64) << 63),
            );
        }
    }
}

#[test]
fn csa_prefix_in_cl_model() {
    let mut sim = Sim::new();
    let stage = sim.add(CsaPrefixProbe::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &stage, CsaPrefixProbe::recv_ref());
    sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    let v = 0x8000_0001_FFFF_FFFFu64;
    sim.tick_with(|| assert!(prod.try_call(v).is_some()));
    sim.tick();
    // Golden recomputed with plain arithmetic / the same
    // identities the exhaustive tests pin down.
    let a = (v & 0xFFFF_FFFF) as u128;
    let b = (v >> 32) as u128;
    let cin = (v & 1) as u128;
    let total = a + b + cin;
    let sum32 = (total & 0xFFFF_FFFF) as u64;
    let co = (total >> 32) as u64;
    assert_eq!(co, 1, "test vector should carry out");
    // All four networks agree on sum32/co (exhaustively
    // proven above); recompute the fold with those values
    // and direct compressor/tree arithmetic.
    let a32 = Bits::<32>::from_u64(a as u64);
    let b32 = Bits::<32>::from_u64(b as u64);
    let ks = Bits::<32>::from_u64(sum32);
    let (s32, c32) = pure::compress_3_2(a32, b32, ks);
    let (s42, c42, co42) = pure::compress_4_2(a32, b32, ks, ks, cin == 1);
    let ops = [
        Bits::<16>::from_u64(v),
        Bits::<16>::from_u64(v >> 16),
        Bits::<16>::from_u64(v >> 32),
        Bits::<16>::from_u64(v >> 48),
        ks.slice::<16>(0),
        s32.slice::<16>(0),
        c32.slice::<16>(0),
        s42.slice::<16>(0),
    ];
    let ops_total: u64 = ops.iter().map(|o| o.to_u64()).sum();
    let (rw, cw) = pure::csa_reduce_wallace::<16, 8, 19>(ops);
    let (rd, cd) = pure::csa_reduce_dadda::<16, 8, 19>(ops);
    assert_eq!(rw.to_u64() + cw.to_u64(), ops_total);
    assert_eq!(rd.to_u64() + cd.to_u64(), ops_total);
    let (mw, mw_co) = pure::multi_operand_add_wallace::<16, 8, 19>(ops, cin == 1);
    let (md, md_co) = pure::multi_operand_add_dadda::<16, 8, 19>(ops, cin == 1);
    assert_eq!(mw.to_u64(), ops_total + cin as u64);
    assert_eq!(md.to_u64(), ops_total + cin as u64);
    assert!(!mw_co && !md_co);
    let co_bits = co | co << 1 | co << 2 | co << 3;
    let levels = 4 + 4 + 6 + 19;
    let (fa_s, fa_c) = pure::full_adder(cin == 1, co == 1, co == 1);
    let (ha_s, ha_c) = pure::half_adder(co == 1, co == 1);
    let expected = sum32
        .wrapping_add(sum32.rotate_left(7))
        .wrapping_add(sum32.rotate_left(13))
        .wrapping_add(sum32.rotate_left(19))
        .wrapping_add(c42.to_u64().rotate_left(23))
        .wrapping_add(co42.to_u64().rotate_left(29))
        .wrapping_add(rw.to_u64().rotate_left(31))
        .wrapping_add(cw.to_u64().rotate_left(37))
        .wrapping_add(rd.to_u64().rotate_left(41))
        .wrapping_add(cd.to_u64().rotate_left(43))
        .wrapping_add(mw.to_u64().rotate_left(47))
        .wrapping_add(md.to_u64().rotate_left(53))
        .wrapping_add(co_bits << 56)
        .wrapping_add(levels)
        .wrapping_add((fa_s as u64) << 60)
        .wrapping_add((fa_c as u64) << 61)
        .wrapping_add((ha_s as u64) << 62)
        .wrapping_add((ha_c as u64) << 63);
    assert_eq!(stage.borrow().result, expected);
}
