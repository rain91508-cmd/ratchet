//! Tests for `ratchet_stdlib::chunked_mul` (chunked
//! partial-product multiply pure helpers + digit-serial
//! component).
//!
//! Equivalence judge: exhaustive `i128`/`u128` goldens at
//! small widths (every operand pair at 4x4 / 6x6 across
//! chunk widths including non-divisors and `C` wider than
//! the operand, every pair at 8x8 for representative
//! configurations; full forms and truncated forms at
//! several keep-from points, truncation also checked
//! against the full form's slice), deterministic
//! randomized goldens at 32/64 including asymmetric and
//! non-divisor chunking, and component cycle tests for
//! exact latency, backpressure hold, busy/held issue
//! rejection, issue spacing, and sched-seed invariance.
//! Formal SAT twin: `tests/chunked_mul_formal/`.

use ratchet::{bind, Bits, Caller, Sim};
use ratchet_stdlib::chunked_mul::{
    chunked_mul_latency, chunked_mul_partials, pure, ChunkedMulReq, DigitSerialMulCL,
};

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

fn mask(n: usize) -> u128 {
    if n >= 128 {
        u128::MAX
    } else {
        (1u128 << n) - 1
    }
}

fn sext_val(v: u128, n: usize) -> i128 {
    let v = v & mask(n);
    if v >> (n - 1) & 1 != 0 {
        v as i128 - (1i128 << n)
    } else {
        v as i128
    }
}

/// Golden full product as an `R`-bit pattern.
fn golden_full<const R: usize>(
    sign_a: bool,
    sign_b: bool,
    na: usize,
    nb: usize,
    a: u128,
    b: u128,
) -> Bits<R> {
    if !sign_a && !sign_b {
        Bits::<R>::from_u128((a & mask(na)) * (b & mask(nb)))
    } else {
        let va = if sign_a {
            sext_val(a, na)
        } else {
            (a & mask(na)) as i128
        };
        let vb = if sign_b {
            sext_val(b, nb)
        } else {
            (b & mask(nb)) as i128
        };
        Bits::<R>::from_u128((va * vb) as u128)
    }
}

/// Golden exact truncated product: bits `[na+nb-1 : k]` of
/// the full product, extended to `R` bits.
fn golden_trunc<const R: usize>(
    sign_a: bool,
    sign_b: bool,
    na: usize,
    nb: usize,
    k: usize,
    a: u128,
    b: u128,
) -> Bits<R> {
    if !sign_a && !sign_b {
        Bits::<R>::from_u128(((a & mask(na)) * (b & mask(nb))) >> k)
    } else {
        let va = if sign_a {
            sext_val(a, na)
        } else {
            (a & mask(na)) as i128
        };
        let vb = if sign_b {
            sext_val(b, nb)
        } else {
            (b & mask(nb)) as i128
        };
        Bits::<R>::from_u128(((va * vb) >> k) as u128)
    }
}

fn check_pair_full<const NA: usize, const NB: usize, const C: usize, const R: usize>(
    a: u128,
    b: u128,
) {
    let av = Bits::<NA>::from_u128(a);
    let bv = Bits::<NB>::from_u128(b);
    assert_eq!(
        pure::mul_chunked_u::<NA, NB, C, R>(av, bv),
        golden_full::<R>(false, false, NA, NB, a, b),
        "u {NA}x{NB} C={C} a={a:#x} b={b:#x}"
    );
    assert_eq!(
        pure::mul_chunked_s::<NA, NB, C, R>(av, bv),
        golden_full::<R>(true, true, NA, NB, a, b),
        "s {NA}x{NB} C={C} a={a:#x} b={b:#x}"
    );
    assert_eq!(
        pure::mul_chunked_su::<NA, NB, C, R>(av, bv),
        golden_full::<R>(true, false, NA, NB, a, b),
        "su {NA}x{NB} C={C} a={a:#x} b={b:#x}"
    );
}

fn check_pair_trunc<
    const NA: usize,
    const NB: usize,
    const C: usize,
    const K: usize,
    const R: usize,
    const W: usize,
>(
    a: u128,
    b: u128,
) {
    let av = Bits::<NA>::from_u128(a);
    let bv = Bits::<NB>::from_u128(b);
    assert_eq!(
        pure::mul_chunked_trunc_u::<NA, NB, C, K, R, W>(av, bv),
        golden_trunc::<R>(false, false, NA, NB, K, a, b),
        "trunc u {NA}x{NB} C={C} K={K} a={a:#x} b={b:#x}"
    );
    assert_eq!(
        pure::mul_chunked_trunc_s::<NA, NB, C, K, R, W>(av, bv),
        golden_trunc::<R>(true, true, NA, NB, K, a, b),
        "trunc s {NA}x{NB} C={C} K={K} a={a:#x} b={b:#x}"
    );
    assert_eq!(
        pure::mul_chunked_trunc_su::<NA, NB, C, K, R, W>(av, bv),
        golden_trunc::<R>(true, false, NA, NB, K, a, b),
        "trunc su {NA}x{NB} C={C} K={K} a={a:#x} b={b:#x}"
    );
    // Truncation exactness against the full form's slice
    // (full width NA+NB <= 128 in every instantiation here,
    // so the i128 readback is the exact signed product).
    let full_s = pure::mul_chunked_s::<NA, NB, C, W>(av, bv);
    assert_eq!(
        pure::mul_chunked_trunc_s::<NA, NB, C, K, R, W>(av, bv),
        Bits::<R>::from_u128(((full_s.to_i128()) >> K) as u128),
        "trunc s vs full slice {NA}x{NB} C={C} K={K} a={a:#x} b={b:#x}"
    );
    let full_u = pure::mul_chunked_u::<NA, NB, C, W>(av, bv);
    assert_eq!(
        pure::mul_chunked_trunc_u::<NA, NB, C, K, R, W>(av, bv),
        Bits::<R>::from_u128(full_u.to_u128() >> K),
        "trunc u vs full slice {NA}x{NB} C={C} K={K} a={a:#x} b={b:#x}"
    );
}

fn exhaustive_full<const NA: usize, const NB: usize, const C: usize, const R: usize>() {
    for a in 0..(1u128 << NA) {
        for b in 0..(1u128 << NB) {
            check_pair_full::<NA, NB, C, R>(a, b);
        }
    }
}

fn exhaustive_trunc<
    const NA: usize,
    const NB: usize,
    const C: usize,
    const K: usize,
    const R: usize,
    const W: usize,
>() {
    for a in 0..(1u128 << NA) {
        for b in 0..(1u128 << NB) {
            check_pair_trunc::<NA, NB, C, K, R, W>(a, b);
        }
    }
}

#[test]
fn exhaustive_small_full() {
    // 4x4: every chunk width, including C wider than the
    // operand (single signed top chunk) and C = 1.
    exhaustive_full::<4, 4, 1, 8>();
    exhaustive_full::<4, 4, 2, 8>();
    exhaustive_full::<4, 4, 3, 8>();
    exhaustive_full::<4, 4, 4, 8>();
    exhaustive_full::<4, 4, 5, 8>();
    // Asymmetric widths, non-divisor chunking both sides.
    exhaustive_full::<5, 3, 2, 8>();
    exhaustive_full::<3, 5, 4, 8>();
    exhaustive_full::<1, 4, 2, 5>();
    exhaustive_full::<4, 1, 3, 5>();
    // 6x6 divisors and non-divisors; R wider than NA+NB
    // (sign/zero extension past the exact product).
    exhaustive_full::<6, 6, 2, 12>();
    exhaustive_full::<6, 6, 4, 12>();
    exhaustive_full::<6, 6, 5, 16>();
    // 8x8 representative configurations.
    exhaustive_full::<8, 8, 4, 16>();
    exhaustive_full::<8, 8, 3, 16>();
    exhaustive_full::<8, 8, 8, 16>();
}

#[test]
fn exhaustive_small_trunc() {
    // 4x4 at every keep-from point, two chunk widths.
    exhaustive_trunc::<4, 4, 2, 1, 7, 8>();
    exhaustive_trunc::<4, 4, 2, 2, 6, 8>();
    exhaustive_trunc::<4, 4, 2, 3, 5, 8>();
    exhaustive_trunc::<4, 4, 2, 4, 4, 8>();
    exhaustive_trunc::<4, 4, 2, 7, 1, 8>();
    exhaustive_trunc::<4, 4, 3, 5, 3, 8>();
    exhaustive_trunc::<4, 4, 1, 4, 4, 8>();
    // R wider than the slice (extension), asymmetric.
    exhaustive_trunc::<5, 3, 2, 3, 8, 8>();
    exhaustive_trunc::<6, 6, 4, 6, 6, 12>();
    exhaustive_trunc::<6, 6, 5, 11, 1, 12>();
    exhaustive_trunc::<8, 8, 4, 8, 8, 16>();
    exhaustive_trunc::<8, 8, 3, 5, 11, 16>();
    exhaustive_trunc::<8, 8, 8, 15, 1, 16>();
}

fn random_full<const NA: usize, const NB: usize, const C: usize, const R: usize>(
    iters: usize,
    seed: u64,
) {
    let mut rng = Lcg(seed);
    // Directed corners first, then random.
    let corners: [u128; 8] = [
        0,
        1,
        2,
        mask(NA),
        mask(NA) - 1,
        1u128 << (NA - 1),
        (1u128 << (NA - 1)) - 1,
        0xaaaa_aaaa_aaaa_aaaa & mask(NA),
    ];
    for &a in &corners {
        for &b in &corners {
            check_pair_full::<NA, NB, C, R>(a & mask(NA), b & mask(NB));
        }
    }
    for _ in 0..iters {
        let a = ((rng.next() as u128) << 64 | rng.next() as u128) & mask(NA);
        let b = ((rng.next() as u128) << 64 | rng.next() as u128) & mask(NB);
        check_pair_full::<NA, NB, C, R>(a, b);
    }
}

fn random_trunc<
    const NA: usize,
    const NB: usize,
    const C: usize,
    const K: usize,
    const R: usize,
    const W: usize,
>(
    iters: usize,
    seed: u64,
) {
    let mut rng = Lcg(seed);
    let corners: [u128; 6] = [
        0,
        1,
        mask(NA),
        1u128 << (NA - 1),
        (1u128 << (NA - 1)) - 1,
        0x1234_5678_9abc_def0 & mask(NA),
    ];
    for &a in &corners {
        for &b in &corners {
            check_pair_trunc::<NA, NB, C, K, R, W>(a & mask(NA), b & mask(NB));
        }
    }
    for _ in 0..iters {
        let a = ((rng.next() as u128) << 64 | rng.next() as u128) & mask(NA);
        let b = ((rng.next() as u128) << 64 | rng.next() as u128) & mask(NB);
        check_pair_trunc::<NA, NB, C, K, R, W>(a, b);
    }
}

#[test]
fn randomized_32_64_full() {
    // 16x16 partials configurations.
    random_full::<32, 32, 16, 64>(2000, 0xC0FFEE);
    random_full::<64, 64, 16, 128>(2000, 0xBADDCAFE);
    // Finer chunking and non-divisors.
    random_full::<64, 64, 8, 128>(1000, 7);
    random_full::<64, 64, 4, 128>(300, 8);
    random_full::<32, 32, 7, 64>(2000, 9);
    random_full::<64, 64, 21, 128>(1000, 10);
    // Asymmetric.
    random_full::<64, 32, 16, 96>(2000, 11);
    random_full::<32, 64, 16, 96>(2000, 12);
    random_full::<64, 32, 13, 96>(1000, 13);
    // Single chunk (C >= width) and R past exact width.
    random_full::<32, 32, 32, 64>(500, 14);
    random_full::<32, 32, 16, 80>(500, 15);
}

#[test]
fn randomized_32_64_trunc() {
    // Fixed-point shape: keep the top half.
    random_trunc::<32, 32, 16, 32, 32, 64>(2000, 21);
    random_trunc::<64, 64, 16, 64, 64, 128>(2000, 22);
    // Keep-from inside a chunk / not chunk-aligned.
    random_trunc::<32, 32, 16, 17, 47, 64>(2000, 23);
    random_trunc::<64, 64, 16, 63, 65, 128>(1000, 24);
    random_trunc::<64, 64, 8, 100, 28, 128>(1000, 25);
    // Extreme keep-from: sign bit only, and K = 1.
    random_trunc::<32, 32, 16, 63, 1, 64>(1000, 26);
    random_trunc::<32, 32, 16, 1, 63, 64>(1000, 27);
    // Asymmetric, non-divisor chunking.
    random_trunc::<64, 32, 13, 40, 56, 96>(1000, 28);
    // R wider than the slice.
    random_trunc::<32, 32, 16, 32, 48, 64>(500, 29);
}

#[test]
fn latency_formula() {
    assert_eq!(chunked_mul_partials(32, 32, 16), 4);
    assert_eq!(chunked_mul_partials(64, 64, 16), 16);
    assert_eq!(chunked_mul_partials(64, 32, 16), 8);
    assert_eq!(chunked_mul_partials(32, 32, 7), 25);
    assert_eq!(chunked_mul_latency(32, 32, 16, 1), 4);
    assert_eq!(chunked_mul_latency(32, 32, 16, 2), 2);
    assert_eq!(chunked_mul_latency(32, 32, 16, 4), 1);
    assert_eq!(chunked_mul_latency(32, 32, 16, 100), 1);
    assert_eq!(chunked_mul_latency(64, 64, 16, 2), 8);
    assert_eq!(chunked_mul_latency(64, 32, 16, 3), 3);
    assert_eq!(chunked_mul_latency(32, 32, 7, 2), 13);
}

// ---------------- component harness ----------------

struct MulH<const NA: usize, const NB: usize, const C: usize, const CPC: usize, const R: usize> {
    sim: Sim,
    issue: Caller<ChunkedMulReq<NA, NB, 4>, ()>,
    take: Caller<(), ()>,
    in_ready: Caller<(), bool>,
    out_valid: Caller<(), bool>,
    result: Caller<(), Bits<R>>,
    id_out: Caller<(), Bits<4>>,
}

impl<const NA: usize, const NB: usize, const C: usize, const CPC: usize, const R: usize>
    MulH<NA, NB, C, CPC, R>
{
    fn new(seed: Option<u64>) -> Self {
        let mut sim = Sim::new();
        if let Some(s) = seed {
            sim.set_sched_seed(s);
        }
        let dut = sim.add(DigitSerialMulCL::<NA, NB, C, CPC, R, 4>::construct());
        let mut h = MulH {
            sim,
            issue: Caller::unbound(),
            take: Caller::unbound(),
            in_ready: Caller::unbound(),
            out_valid: Caller::unbound(),
            result: Caller::unbound(),
            id_out: Caller::unbound(),
        };
        bind(&mut h.issue, &dut, DigitSerialMulCL::issue_ref());
        bind(&mut h.take, &dut, DigitSerialMulCL::take_result_ref());
        bind(&mut h.in_ready, &dut, DigitSerialMulCL::in_ready_ref());
        bind(&mut h.out_valid, &dut, DigitSerialMulCL::out_valid_ref());
        bind(&mut h.result, &dut, DigitSerialMulCL::result_ref());
        bind(&mut h.id_out, &dut, DigitSerialMulCL::id_out_ref());
        h.sim.declare_external(&h.issue);
        h.sim.declare_external(&h.take);
        h.sim.declare_external(&h.in_ready);
        h.sim.declare_external(&h.out_valid);
        h.sim.declare_external(&h.result);
        h.sim.declare_external(&h.id_out);
        h.sim.elaborate().expect("elaborate");
        h
    }

    fn req(sign_a: bool, sign_b: bool, a: u128, b: u128, id: u8) -> ChunkedMulReq<NA, NB, 4> {
        ChunkedMulReq {
            sign_a,
            sign_b,
            a: Bits::<NA>::from_u128(a),
            b: Bits::<NB>::from_u128(b),
            id: Bits::<4>::from_u64(id as u64),
        }
    }

    /// Issue one multiply from idle, check exact latency,
    /// busy-cycle rejection of issue/take, result/id,
    /// backpressure hold for `hold` extra cycles (with
    /// issue rejection while held), then take. Returns the
    /// observed latency. Leaves the unit idle for the next
    /// cycle.
    fn run_one(&mut self, sign_a: bool, sign_b: bool, a: u128, b: u128, id: u8, hold: u32) -> u32 {
        let exp_lat = chunked_mul_latency(NA, NB, C, CPC);
        let exp = golden_full::<R>(sign_a, sign_b, NA, NB, a, b);
        // Accept cycle.
        let mut accepted = false;
        let mut ready_before = false;
        let mut valid_before = true;
        let issue = &mut self.issue;
        let in_ready = &mut self.in_ready;
        let out_valid = &mut self.out_valid;
        self.sim.tick_with(|| {
            ready_before = in_ready.try_call(()).unwrap();
            valid_before = out_valid.try_call(()).unwrap();
            accepted = issue
                .try_call(Self::req(sign_a, sign_b, a, b, id))
                .is_some();
        });
        assert!(ready_before && accepted, "issue not accepted");
        assert!(!valid_before, "out_valid while idle");
        // Busy cycles, then the first out_valid cycle.
        let mut lat = 0u32;
        loop {
            lat += 1;
            let mut obs_valid = false;
            let mut obs_result = Bits::<R>::ZERO;
            let mut obs_id = 0u64;
            let mut obs_ready = true;
            let mut issue_rejected = false;
            let mut take_rejected = false;
            let issue = &mut self.issue;
            let take = &mut self.take;
            let in_ready = &mut self.in_ready;
            let out_valid = &mut self.out_valid;
            let result = &mut self.result;
            let id_out = &mut self.id_out;
            self.sim.tick_with(|| {
                obs_valid = out_valid.try_call(()).unwrap();
                obs_ready = in_ready.try_call(()).unwrap();
                if obs_valid {
                    obs_result = result.try_call(()).unwrap();
                    obs_id = id_out.try_call(()).unwrap().to_u64();
                } else {
                    // Busy: issue and take must both reject.
                    issue_rejected = issue.try_call(Self::req(false, false, 1, 1, 15)).is_none();
                    take_rejected = take.try_call(()).is_none();
                }
            });
            assert!(!obs_ready, "in_ready while busy/held lat={lat}");
            if obs_valid {
                assert_eq!(lat, exp_lat, "latency {NA}x{NB} C={C} CPC={CPC}");
                assert_eq!(obs_result, exp, "result a={a:#x} b={b:#x}");
                assert_eq!(obs_id, id as u64, "id");
                break;
            }
            assert!(issue_rejected && take_rejected, "busy rejection lat={lat}");
            assert!(lat < exp_lat, "out_valid late: lat={lat} exp={exp_lat}");
        }
        // Backpressure hold: result/id stable, issue rejected.
        for _ in 0..hold {
            let mut obs_valid = false;
            let mut obs_result = Bits::<R>::ZERO;
            let mut obs_id = 0u64;
            let mut issue_rejected = false;
            let issue = &mut self.issue;
            let out_valid = &mut self.out_valid;
            let result = &mut self.result;
            let id_out = &mut self.id_out;
            self.sim.tick_with(|| {
                obs_valid = out_valid.try_call(()).unwrap();
                obs_result = result.try_call(()).unwrap();
                obs_id = id_out.try_call(()).unwrap().to_u64();
                issue_rejected = issue.try_call(Self::req(false, false, 2, 2, 14)).is_none();
            });
            assert!(obs_valid && issue_rejected, "hold valid/rejection");
            assert_eq!(obs_result, exp, "held result stable");
            assert_eq!(obs_id, id as u64, "held id stable");
        }
        // Take cycle: still valid during it, idle next cycle.
        let mut took = false;
        let mut obs_valid = false;
        let take = &mut self.take;
        let out_valid = &mut self.out_valid;
        self.sim.tick_with(|| {
            obs_valid = out_valid.try_call(()).unwrap();
            took = take.try_call(()).is_some();
        });
        assert!(obs_valid && took, "take");
        lat
    }
}

fn component_cases<
    const NA: usize,
    const NB: usize,
    const C: usize,
    const CPC: usize,
    const R: usize,
>(
    seed: Option<u64>,
) {
    let mut h = MulH::<NA, NB, C, CPC, R>::new(seed);
    let corners_a: [u128; 6] = [
        0,
        1,
        mask(NA),
        1u128 << (NA - 1),
        (1u128 << (NA - 1)) - 1,
        0x1234_5678_9abc_def0 & mask(NA),
    ];
    let corners_b: [u128; 6] = [
        0,
        1,
        mask(NB),
        1u128 << (NB - 1),
        (1u128 << (NB - 1)) - 1,
        0xfedc_ba98_7654_3210 & mask(NB),
    ];
    let mut id = 0u8;
    for (sign_a, sign_b) in [(false, false), (true, true), (true, false), (false, true)] {
        for (i, &a) in corners_a.iter().enumerate() {
            let b = corners_b[(i + id as usize) % corners_b.len()];
            h.run_one(sign_a, sign_b, a, b, id % 16, 0);
            id += 1;
        }
    }
    // Held result under backpressure, then a fresh issue in
    // the cycle right after the take (spacing latency + 1
    // when hold = 0, exercised by every run_one above).
    h.run_one(true, true, mask(NA), mask(NB), 9, 3);
    h.run_one(false, false, 3, 5, 10, 0);
    // Random operands, all sign modes.
    let mut rng = Lcg(0x5EED + NA as u64);
    for k in 0..24 {
        let a = ((rng.next() as u128) << 64 | rng.next() as u128) & mask(NA);
        let b = ((rng.next() as u128) << 64 | rng.next() as u128) & mask(NB);
        h.run_one(k % 2 == 0, k % 3 == 0, a, b, (k % 16) as u8, 0);
    }
}

#[test]
fn component_latency_and_handshake() {
    // 32x32, 16-bit chunks: 4 partials.
    component_cases::<32, 32, 16, 1, 64>(None); // latency 4
    component_cases::<32, 32, 16, 2, 64>(None); // latency 2
    component_cases::<32, 32, 16, 4, 64>(None); // latency 1
    component_cases::<32, 32, 16, 7, 64>(None); // CPC past partials, latency 1
                                                // 64x64: 16 partials.
    component_cases::<64, 64, 16, 2, 128>(None); // latency 8
    component_cases::<64, 64, 16, 16, 128>(None); // latency 1
                                                  // Asymmetric, CPC not dividing the partial count.
    component_cases::<64, 32, 16, 3, 96>(None); // 8 partials, latency 3
                                                // Non-divisor chunk width: 5x5 = 25 partials.
    component_cases::<32, 32, 7, 2, 64>(None); // latency 13
                                               // Small, chunk wider than a side.
    component_cases::<8, 8, 3, 5, 16>(None); // 9 partials, latency 2
    component_cases::<8, 16, 16, 1, 24>(None); // 1 partial, latency 1
}

#[test]
fn component_sched_seed_invariance() {
    component_cases::<32, 32, 16, 1, 64>(Some(1));
    component_cases::<32, 32, 16, 1, 64>(Some(42));
    component_cases::<64, 32, 16, 3, 96>(Some(12345));
}
