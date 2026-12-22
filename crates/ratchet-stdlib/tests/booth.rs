//! Tests for `ratchet_stdlib::booth` (radix-4 Booth recoding,
//! partial products, full multiply, truncated high-half
//! multiply with/without correction, `BoothMulCL`).
//!
//! Equivalence judge: exhaustive operand pairs at N = 1..=8
//! against i128/u128 goldens (full product ss/uu/su/us,
//! high/low halves, partial-product sum, digit reconstruction,
//! truncated exact = mulh, approx error bound, correction
//! bound), directed corners at 32/64/128, deterministic
//! randomized goldens at 32/64 (i128/u128) and 128 (64-bit-limb
//! golden), a CL component exercising `pure::` in a `#[once]`
//! body, and `BoothMulCL` latency/throughput checks.

use ratchet::{bind, Bits, Caller, Sim};
use ratchet_stdlib::booth::{pure, BoothMulCL, BoothReq};

fn b<const N: usize>(v: u128) -> Bits<N> {
    Bits::<N>::from_u128(v)
}

fn mask(n: usize) -> u128 {
    if n >= 128 {
        u128::MAX
    } else {
        (1u128 << n) - 1
    }
}

/// Signed interpretation of the low `n` bits of `v`.
fn signed(v: u128, n: usize) -> i128 {
    let low = v & mask(n);
    if n < 128 && low >> (n - 1) & 1 != 0 {
        low as i128 - (1i128 << n)
    } else {
        low as i128
    }
}

/// Golden full product (low 2n bits) for n <= 64.
fn golden_prod(sign_a: bool, sign_b: bool, a: u128, b_: u128, n: usize) -> u128 {
    let av = if sign_a {
        signed(a, n) as u128
    } else {
        a & mask(n)
    };
    let bv = if sign_b {
        signed(b_, n) as u128
    } else {
        b_ & mask(n)
    };
    // For n <= 64 the signed values fit i128 and the product
    // fits u128 modulo 2^128; mask to 2n bits.
    av.wrapping_mul(bv) & mask(2 * n)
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
    fn next128(&mut self) -> u128 {
        ((self.next() as u128) << 64) | self.next() as u128
    }
}

const SIGNS: [(bool, bool); 4] = [(true, true), (false, false), (true, false), (false, true)];

/// Golden product in width R (sign-extended if either operand
/// is signed, zero-extended for uu), n <= 64.
fn golden_prod_r(sign_a: bool, sign_b: bool, a: u128, b_: u128, n: usize, r: usize) -> u128 {
    let av = if sign_a {
        signed(a, n)
    } else {
        (a & mask(n)) as i128
    };
    let bv = if sign_b {
        signed(b_, n)
    } else {
        (b_ & mask(n)) as i128
    };
    (av.wrapping_mul(bv)) as u128 & mask(r)
}

fn check_pair<const N: usize, const R: usize>(av: u128, bv: u128) {
    let a = b::<N>(av);
    let b_ = b::<N>(bv);
    for (sa, sb) in SIGNS {
        let prod = golden_prod_r(sa, sb, av, bv, N, R);
        assert_eq!(
            pure::booth4_mul::<N, R>(sa, sb, a, b_),
            b::<R>(prod),
            "mul N={N} sa={sa} sb={sb} a={av:#x} b={bv:#x}"
        );
        // Partial products sum to the full product; zero beyond
        // the digit count.
        let digits = pure::booth4_digit_count::<N>(sb);
        let mut sum = Bits::<R>::ZERO;
        for idx in 0..digits + 2 {
            let pp = pure::booth4_partial::<N, R>(sa, sb, a, b_, idx);
            if idx >= digits {
                assert_eq!(pp, Bits::<R>::ZERO, "pp beyond digits N={N} idx={idx}");
            }
            sum = sum + pp;
        }
        assert_eq!(sum, b::<R>(prod), "pp sum N={N} sa={sa} sb={sb}");
    }
    // Named wrappers / halves.
    assert_eq!(
        pure::booth4_mul_ss::<N, R>(a, b_),
        b::<R>(golden_prod_r(true, true, av, bv, N, R))
    );
    assert_eq!(
        pure::booth4_mul_uu::<N, R>(a, b_),
        b::<R>(golden_prod_r(false, false, av, bv, N, R))
    );
    assert_eq!(
        pure::booth4_mul_su::<N, R>(a, b_),
        b::<R>(golden_prod_r(true, false, av, bv, N, R))
    );
    assert_eq!(
        pure::booth4_mul_us::<N, R>(a, b_),
        b::<R>(golden_prod_r(false, true, av, bv, N, R))
    );
    let lo = golden_prod(false, false, av, bv, N) & mask(N);
    assert_eq!(pure::booth4_mul_lo::<N, R>(a, b_), b::<N>(lo), "lo N={N}");
    assert_eq!(
        pure::booth4_mulh::<N, R>(a, b_),
        b::<N>(golden_prod(true, true, av, bv, N) >> N),
        "mulh N={N} a={av:#x} b={bv:#x}"
    );
    assert_eq!(
        pure::booth4_mulhu::<N, R>(a, b_),
        b::<N>(golden_prod(false, false, av, bv, N) >> N),
        "mulhu N={N}"
    );
    assert_eq!(
        pure::booth4_mulhsu::<N, R>(a, b_),
        b::<N>(golden_prod(true, false, av, bv, N) >> N),
        "mulhsu N={N}"
    );
    // Partial-product wrappers agree with the core.
    for idx in 0..pure::booth4_digit_count::<N>(false) + 1 {
        assert_eq!(
            pure::booth4_partial_ss::<N, R>(a, b_, idx),
            pure::booth4_partial::<N, R>(true, true, a, b_, idx)
        );
        assert_eq!(
            pure::booth4_partial_uu::<N, R>(a, b_, idx),
            pure::booth4_partial::<N, R>(false, false, a, b_, idx)
        );
        assert_eq!(
            pure::booth4_partial_su::<N, R>(a, b_, idx),
            pure::booth4_partial::<N, R>(true, false, a, b_, idx)
        );
        assert_eq!(
            pure::booth4_partial_us::<N, R>(a, b_, idx),
            pure::booth4_partial::<N, R>(false, true, a, b_, idx)
        );
    }
}

fn check_trunc_pair<const N: usize, const R: usize>(av: u128, bv: u128) {
    // R = N + 4 at the call sites.
    let a = b::<N>(av);
    let b_ = b::<N>(bv);
    let t_bound = ((N - 1).div_ceil(2) as u32).saturating_sub(1);
    for (sa, sb) in SIGNS {
        let exact_hi = golden_prod(sa, sb, av, bv, N) >> N;
        let exact = pure::trunc_mulh::<N, R>(sa, sb, a, b_);
        assert_eq!(
            exact,
            b::<N>(exact_hi),
            "trunc exact N={N} sa={sa} sb={sb} a={av:#x} b={bv:#x}"
        );
        let t = pure::trunc_correction::<N, R>(sa, sb, a, b_);
        assert!(t <= t_bound, "correction bound N={N} t={t} bound={t_bound}");
        let approx = pure::trunc_mulh_approx::<N, R>(sa, sb, a, b_);
        // One-sided bound modulo 2^N: 0 <= exact-approx <= ceil(t/2).
        let diff = exact_hi.wrapping_sub(approx.to_u128()) & mask(N);
        assert!(
            diff <= (t as u128).div_ceil(2),
            "approx bound N={N} sa={sa} sb={sb} a={av:#x} b={bv:#x} diff={diff} t={t}"
        );
    }
    // Named wrappers.
    assert_eq!(
        pure::trunc_mulh_ss::<N, R>(a, b_),
        pure::trunc_mulh::<N, R>(true, true, a, b_)
    );
    assert_eq!(
        pure::trunc_mulh_uu::<N, R>(a, b_),
        pure::trunc_mulh::<N, R>(false, false, a, b_)
    );
    assert_eq!(
        pure::trunc_mulh_su::<N, R>(a, b_),
        pure::trunc_mulh::<N, R>(true, false, a, b_)
    );
    assert_eq!(
        pure::trunc_mulh_us::<N, R>(a, b_),
        pure::trunc_mulh::<N, R>(false, true, a, b_)
    );
    assert_eq!(
        pure::trunc_mulh_approx_ss::<N, R>(a, b_),
        pure::trunc_mulh_approx::<N, R>(true, true, a, b_)
    );
    assert_eq!(
        pure::trunc_mulh_approx_uu::<N, R>(a, b_),
        pure::trunc_mulh_approx::<N, R>(false, false, a, b_)
    );
    assert_eq!(
        pure::trunc_mulh_approx_su::<N, R>(a, b_),
        pure::trunc_mulh_approx::<N, R>(true, false, a, b_)
    );
    assert_eq!(
        pure::trunc_mulh_approx_us::<N, R>(a, b_),
        pure::trunc_mulh_approx::<N, R>(false, true, a, b_)
    );
    assert_eq!(
        pure::trunc_correction_ss::<N, R>(a, b_),
        pure::trunc_correction::<N, R>(true, true, a, b_)
    );
    assert_eq!(
        pure::trunc_correction_uu::<N, R>(a, b_),
        pure::trunc_correction::<N, R>(false, false, a, b_)
    );
    assert_eq!(
        pure::trunc_correction_su::<N, R>(a, b_),
        pure::trunc_correction::<N, R>(true, false, a, b_)
    );
    assert_eq!(
        pure::trunc_correction_us::<N, R>(a, b_),
        pure::trunc_correction::<N, R>(false, true, a, b_)
    );
}

#[test]
fn digit_table_and_select() {
    // Triplet (b_{2i+1} b_{2i} b_{2i-1}) -> digit.
    let table = [0, 1, 1, 2, -2, -1, -1, 0];
    for t in 0..8u128 {
        let trip = b::<3>(t);
        assert_eq!(
            pure::booth4_digit(trip),
            table[t as usize],
            "triplet {t:03b}"
        );
        let (neg, two, one) = pure::booth4_select(trip);
        let mag = if two {
            2
        } else if one {
            1
        } else {
            0
        };
        let d = if neg { -mag } else { mag };
        assert_eq!(d, table[t as usize], "select {t:03b}");
        assert!(!(two && one), "select {t:03b} two+one");
    }
    assert_eq!(pure::booth4_digit_count::<1>(true), 1);
    assert_eq!(pure::booth4_digit_count::<1>(false), 1);
    assert_eq!(pure::booth4_digit_count::<32>(true), 16);
    assert_eq!(pure::booth4_digit_count::<32>(false), 17);
    assert_eq!(pure::booth4_digit_count::<33>(true), 17);
    assert_eq!(pure::booth4_digit_count::<33>(false), 17);
    assert_eq!(pure::booth4_digit_count::<64>(true), 32);
    assert_eq!(pure::booth4_digit_count::<64>(false), 33);
}

fn check_digit_reconstruction<const N: usize>() {
    for bv in 0..(1u128 << N) {
        let b_ = b::<N>(bv);
        for sb in [true, false] {
            let digits = pure::booth4_digit_count::<N>(sb);
            let mut sum: i128 = 0;
            for idx in 0..digits {
                let d = if sb {
                    pure::booth4_digit_at_signed(b_, idx)
                } else {
                    pure::booth4_digit_at_unsigned(b_, idx)
                };
                assert_eq!(d, pure::booth4_digit_at(sb, b_, idx));
                assert!((-2..=2).contains(&d));
                sum += d as i128 * (1i128 << (2 * idx));
            }
            let want = if sb { signed(bv, N) } else { bv as i128 };
            assert_eq!(sum, want, "reconstruct N={N} sb={sb} b={bv:#x}");
        }
    }
}

#[test]
fn exhaustive_small_widths() {
    check_digit_reconstruction::<1>();
    check_digit_reconstruction::<2>();
    check_digit_reconstruction::<3>();
    check_digit_reconstruction::<5>();
    check_digit_reconstruction::<8>();
    for av in 0..2u128 {
        for bv in 0..2u128 {
            check_pair::<1, 2>(av, bv);
        }
    }
    for av in 0..4u128 {
        for bv in 0..4u128 {
            check_pair::<2, 4>(av, bv);
            check_trunc_pair::<2, 6>(av, bv);
        }
    }
    for av in 0..8u128 {
        for bv in 0..8u128 {
            check_pair::<3, 6>(av, bv);
            check_trunc_pair::<3, 7>(av, bv);
        }
    }
    for av in 0..16u128 {
        for bv in 0..16u128 {
            check_pair::<4, 8>(av, bv);
            check_trunc_pair::<4, 8>(av, bv);
        }
    }
    for av in 0..32u128 {
        for bv in 0..32u128 {
            check_pair::<5, 10>(av, bv);
            check_trunc_pair::<5, 9>(av, bv);
        }
    }
    for av in 0..64u128 {
        for bv in 0..64u128 {
            check_pair::<6, 12>(av, bv);
        }
    }
    for av in 0..128u128 {
        for bv in 0..128u128 {
            check_pair::<7, 14>(av, bv);
            check_trunc_pair::<7, 11>(av, bv);
        }
    }
    for av in 0..256u128 {
        for bv in 0..256u128 {
            check_pair::<8, 16>(av, bv);
            check_trunc_pair::<8, 12>(av, bv);
        }
    }
    // Wider result width than 2N (sign/zero extension above).
    check_pair::<8, 24>(0x80, 0x80);
    check_pair::<8, 24>(0xff, 0x7f);
    check_trunc_pair::<8, 20>(0x80, 0xff);
}

fn corners<const N: usize>() -> Vec<u128> {
    let m = mask(N);
    let int_min = 1u128 << (N - 1);
    let int_max = int_min - 1;
    let mut alt1 = 0u128;
    let mut alt2 = 0u128;
    for i in 0..N {
        if i % 2 == 0 {
            alt1 |= 1u128 << i;
        } else {
            alt2 |= 1u128 << i;
        }
    }
    vec![
        0,
        1,
        2,
        3,
        m,       // -1
        m - 1,   // -2
        int_min, // INT_MIN
        int_min + 1,
        int_max, // INT_MAX
        int_max - 1,
        alt1 & m,
        alt2 & m,
        (1u128 << (N / 2)) & m,
        ((1u128 << (N / 2)) - 1) & m,
    ]
}

#[test]
fn directed_corners_32_64() {
    for &av in &corners::<32>() {
        for &bv in &corners::<32>() {
            check_pair::<32, 64>(av, bv);
            check_trunc_pair::<32, 36>(av, bv);
        }
    }
    for &av in &corners::<64>() {
        for &bv in &corners::<64>() {
            check_pair::<64, 128>(av, bv);
            check_trunc_pair::<64, 68>(av, bv);
        }
    }
    // INT_MIN x INT_MIN / -1 spot values (signed).
    let min32 = b::<32>(0x8000_0000);
    let neg1_32 = b::<32>(0xffff_ffff);
    assert_eq!(
        pure::booth4_mulh::<32, 64>(min32, min32),
        b::<32>(0x4000_0000)
    );
    assert_eq!(pure::booth4_mul_lo::<32, 64>(min32, min32), b::<32>(0));
    assert_eq!(pure::booth4_mulh::<32, 64>(min32, neg1_32), b::<32>(0));
    assert_eq!(
        pure::booth4_mul_lo::<32, 64>(min32, neg1_32),
        b::<32>(0x8000_0000)
    );
    assert_eq!(
        pure::trunc_mulh_ss::<32, 36>(min32, min32),
        b::<32>(0x4000_0000)
    );
}

#[test]
fn randomized_32_64() {
    let mut rng = Lcg(0xb007_4);
    for _ in 0..4000 {
        let av = rng.next128() & mask(32);
        let bv = rng.next128() & mask(32);
        check_pair::<32, 64>(av, bv);
        check_trunc_pair::<32, 36>(av, bv);
    }
    for _ in 0..4000 {
        let av = rng.next128() & mask(64);
        let bv = rng.next128() & mask(64);
        check_pair::<64, 128>(av, bv);
        check_trunc_pair::<64, 68>(av, bv);
    }
    // Odd widths randomized.
    for _ in 0..2000 {
        let av = rng.next128() & mask(33);
        let bv = rng.next128() & mask(33);
        check_pair::<33, 66>(av, bv);
        check_trunc_pair::<33, 37>(av, bv);
    }
    for _ in 0..2000 {
        let av = rng.next128() & mask(17);
        let bv = rng.next128() & mask(17);
        check_pair::<17, 34>(av, bv);
        check_trunc_pair::<17, 21>(av, bv);
    }
}

/// 256-bit golden product as (hi, lo) u128 pair for 128-bit
/// operands, via 64-bit limbs; signedness by correction of the
/// unsigned product.
fn golden128(sign_a: bool, sign_b: bool, a: u128, b_: u128) -> (u128, u128) {
    let (a0, a1) = (a as u64 as u128, a >> 64);
    let (b0, b1) = (b_ as u64 as u128, b_ >> 64);
    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;
    // mid = p01 + p10 + (p00 >> 64), tracking carry into hi.
    let s1 = p01.wrapping_add(p10);
    let c1 = (s1 < p01) as u128;
    let s2 = s1.wrapping_add(p00 >> 64);
    let c2 = (s2 < s1) as u128;
    let lo = (s2 << 64) | (p00 & mask(64));
    let mut hi = p11.wrapping_add(s2 >> 64).wrapping_add((c1 + c2) << 64);
    if sign_a && a >> 127 != 0 {
        hi = hi.wrapping_sub(b_);
    }
    if sign_b && b_ >> 127 != 0 {
        hi = hi.wrapping_sub(a);
    }
    (hi, lo)
}

fn check_pair128(av: u128, bv: u128) {
    let a = b::<128>(av);
    let b_ = b::<128>(bv);
    for (sa, sb) in SIGNS {
        let (hi, lo) = golden128(sa, sb, av, bv);
        let prod = pure::booth4_mul::<128, 256>(sa, sb, a, b_);
        assert_eq!(prod.slice::<128>(0), b::<128>(lo), "128 lo sa={sa} sb={sb}");
        assert_eq!(
            prod.slice::<128>(128),
            b::<128>(hi),
            "128 hi sa={sa} sb={sb} a={av:#x} b={bv:#x}"
        );
        // Truncated exact = high half; approx bound holds.
        assert_eq!(
            pure::trunc_mulh::<128, 132>(sa, sb, a, b_),
            b::<128>(hi),
            "128 trunc sa={sa} sb={sb}"
        );
        let t = pure::trunc_correction::<128, 132>(sa, sb, a, b_);
        assert!(t <= 63, "128 correction bound t={t}");
        let approx = pure::trunc_mulh_approx::<128, 132>(sa, sb, a, b_);
        let diff = hi.wrapping_sub(approx.to_u128());
        assert!(
            diff <= (t as u128).div_ceil(2),
            "128 approx bound diff={diff} t={t}"
        );
    }
}

#[test]
fn directed_and_random_128() {
    for &av in &corners::<128>() {
        for &bv in &corners::<128>() {
            check_pair128(av, bv);
        }
    }
    let mut rng = Lcg(0x128b_007);
    for _ in 0..1500 {
        check_pair128(rng.next128(), rng.next128());
    }
    // INT_MIN x INT_MIN at 128: hi = 2^126, lo = 0.
    let min = b::<128>(1u128 << 127);
    assert_eq!(
        pure::booth4_mulh::<128, 256>(min, min),
        b::<128>(1u128 << 126)
    );
    assert_eq!(
        pure::trunc_mulh_ss::<128, 132>(min, min),
        b::<128>(1u128 << 126)
    );
}

// ---- CL component exercising pure:: in a #[once] body ----

use ratchet::{cl_component, cl_impl, Pending};

#[cl_component(synth)]
pub struct BoothProbeCL {
    #[state(default = Bits::<32>::ZERO)]
    pub result: Bits<32>,
    #[next]
    pub result_next: ratchet::Next<Bits<32>>,
    #[pending(vis = bypass)]
    pub req: Pending<(Bits<32>, Bits<32>)>,
}

impl BoothProbeCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl BoothProbeCL {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, msg: (Bits<32>, Bits<32>)) {
        self.req.set(msg);
    }

    #[callee]
    pub fn result(&self) -> Bits<32> {
        self.result
    }

    #[once]
    pub fn up_mul(&mut self) {
        if self.req.valid() {
            let (a, b_) = self.req.consume();
            let hi = pure::trunc_mulh_ss::<32, 36>(a, b_);
            self.result_next.set(hi);
        }
    }
}

#[test]
fn pure_in_once_body() {
    let mut sim = Sim::new();
    let dut = sim.add(BoothProbeCL::construct());
    let mut recv: Caller<(Bits<32>, Bits<32>), ()> = Caller::unbound();
    let mut result: Caller<(), Bits<32>> = Caller::unbound();
    bind(&mut recv, &dut, BoothProbeCL::recv_ref());
    bind(&mut result, &dut, BoothProbeCL::result_ref());
    sim.declare_external(&recv);
    sim.declare_external(&result);
    sim.elaborate().expect("elaborate");
    let mut rng = Lcg(0x9e37);
    let mut pending: Option<u128> = None;
    for _ in 0..200 {
        let av = rng.next128() & mask(32);
        let bv = rng.next128() & mask(32);
        let mut got = None;
        sim.tick_with(|| {
            got = result.try_call(());
            assert!(recv.try_call((b::<32>(av), b::<32>(bv))).is_some());
        });
        if let Some(want) = pending {
            assert_eq!(got.expect("result query"), b::<32>(want));
        }
        pending = Some(golden_prod(true, true, av, bv, 32) >> 32);
    }
    let mut got = None;
    sim.tick_with(|| {
        got = result.try_call(());
    });
    assert_eq!(got.expect("result query"), b::<32>(pending.unwrap()));
}

// ---- BoothMulCL pipelined component ----

struct BoothH<const N: usize, const R: usize> {
    sim: Sim,
    issue: Caller<BoothReq<N>, ()>,
    valid: Caller<(), bool>,
    hi: Caller<(), Bits<N>>,
    lo: Caller<(), Bits<N>>,
}

impl<const N: usize, const R: usize> BoothH<N, R> {
    fn new(seed: Option<u64>) -> Self {
        let mut sim = Sim::new();
        if let Some(s) = seed {
            sim.set_sched_seed(s);
        }
        let dut = sim.add(BoothMulCL::<N, R>::construct());
        let mut h = BoothH {
            sim,
            issue: Caller::unbound(),
            valid: Caller::unbound(),
            hi: Caller::unbound(),
            lo: Caller::unbound(),
        };
        bind(&mut h.issue, &dut, BoothMulCL::issue_ref());
        bind(&mut h.valid, &dut, BoothMulCL::valid_ref());
        bind(&mut h.hi, &dut, BoothMulCL::hi_ref());
        bind(&mut h.lo, &dut, BoothMulCL::lo_ref());
        h.sim.declare_external(&h.issue);
        h.sim.declare_external(&h.valid);
        h.sim.declare_external(&h.hi);
        h.sim.declare_external(&h.lo);
        h.sim.elaborate().expect("elaborate");
        h
    }
}

#[test]
fn booth_mul_cl_latency_throughput() {
    // Back-to-back issues at 32 bits, all signednesses, corners
    // then randomized; result of issue k checked in cycle k+1
    // while issue k+1 is presented (latency 1, throughput 1).
    // Idle cycles drop valid and hold hi/lo.
    for seed in [None, Some(7), Some(99)] {
        let mut h = BoothH::<32, 64>::new(seed);
        let mut pending: Option<(bool, bool, u128, u128)> = None;
        let mut last_hi_lo: Option<(u128, u128)> = None;
        let step = |h: &mut BoothH<32, 64>,
                    pending: &mut Option<(bool, bool, u128, u128)>,
                    last: &mut Option<(u128, u128)>,
                    next: Option<(bool, bool, u128, u128)>| {
            let (valid, hi, lo, issue) = (&mut h.valid, &mut h.hi, &mut h.lo, &mut h.issue);
            let mut obs = None;
            h.sim.tick_with(|| {
                obs = Some((
                    valid.try_call(()).unwrap(),
                    hi.try_call(()).unwrap().to_u128(),
                    lo.try_call(()).unwrap().to_u128(),
                ));
                if let Some((sa, sb, av, bv)) = next {
                    assert!(
                        issue
                            .try_call(BoothReq {
                                a: b::<32>(av),
                                b: b::<32>(bv),
                                sign_a: sa,
                                sign_b: sb
                            })
                            .is_some(),
                        "issue not ready"
                    );
                }
            });
            let (v, hi_v, lo_v) = obs.unwrap();
            match *pending {
                Some((sa, sb, av, bv)) => {
                    assert!(v, "valid low after issue");
                    let prod = golden_prod(sa, sb, av, bv, 32);
                    assert_eq!(hi_v, prod >> 32, "hi sa={sa} sb={sb}");
                    assert_eq!(lo_v, prod & mask(32), "lo sa={sa} sb={sb}");
                    *last = Some((hi_v, lo_v));
                }
                None => {
                    assert!(!v, "valid high with no issue");
                    if let Some((lh, ll)) = *last {
                        assert_eq!((hi_v, lo_v), (lh, ll), "hi/lo must hold on idle");
                    }
                }
            }
            *pending = next;
        };
        for (sa, sb) in SIGNS {
            for &av in &corners::<32>() {
                let bv = corners::<32>()[(av as usize) % corners::<32>().len()];
                step(
                    &mut h,
                    &mut pending,
                    &mut last_hi_lo,
                    Some((sa, sb, av, bv)),
                );
            }
        }
        let mut rng = Lcg(0xc1);
        for i in 0..600 {
            if i % 9 == 4 {
                step(&mut h, &mut pending, &mut last_hi_lo, None);
            }
            let (sa, sb) = SIGNS[(rng.next() % 4) as usize];
            step(
                &mut h,
                &mut pending,
                &mut last_hi_lo,
                Some((sa, sb, rng.next128() & mask(32), rng.next128() & mask(32))),
            );
        }
        step(&mut h, &mut pending, &mut last_hi_lo, None);
        step(&mut h, &mut pending, &mut last_hi_lo, None);
    }
}

#[test]
fn booth_mul_cl_64_and_double_issue() {
    let mut h = BoothH::<64, 128>::new(None);
    let mut rng = Lcg(0x64);
    let mut pending: Option<(bool, bool, u128, u128)> = None;
    for _ in 0..300 {
        let (sa, sb) = SIGNS[(rng.next() % 4) as usize];
        let av = rng.next128() & mask(64);
        let bv = rng.next128() & mask(64);
        let (valid, hi, lo, issue) = (&mut h.valid, &mut h.hi, &mut h.lo, &mut h.issue);
        let mut obs = None;
        let mut second_ready = true;
        h.sim.tick_with(|| {
            obs = Some((
                valid.try_call(()).unwrap(),
                hi.try_call(()).unwrap().to_u128(),
                lo.try_call(()).unwrap().to_u128(),
            ));
            assert!(issue
                .try_call(BoothReq {
                    a: b::<64>(av),
                    b: b::<64>(bv),
                    sign_a: sa,
                    sign_b: sb
                })
                .is_some());
            second_ready = issue
                .try_call(BoothReq {
                    a: b::<64>(1),
                    b: b::<64>(1),
                    sign_a: true,
                    sign_b: true,
                })
                .is_some();
        });
        assert!(!second_ready, "second issue same cycle must not be ready");
        let (v, hi_v, lo_v) = obs.unwrap();
        match pending {
            Some((psa, psb, pav, pbv)) => {
                assert!(v);
                let prod = golden_prod(psa, psb, pav, pbv, 64);
                assert_eq!(hi_v, prod >> 64);
                assert_eq!(lo_v, prod & mask(64));
            }
            None => assert!(!v),
        }
        pending = Some((sa, sb, av, bv));
    }
}
