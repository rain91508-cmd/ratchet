//! Tests for `ratchet_stdlib::fir` (exact dot product,
//! rounding/saturating scaling, `FirSeqCL`, `FirParallelCL`).
//!
//! Equivalence judge: independent `i128` naive convolution
//! and rational rounding goldens; rounding/saturation
//! exhaustive over small accumulators/shifts plus directed
//! `i64` extremes at shifts `0..=70` and `u32::MAX`;
//! impulse/step responses; sequential vs parallel vs pure
//! equality on shared deterministic random sequences;
//! exact latency / throughput / backpressure cycle checks;
//! `K = 1` edge; accumulator-bound violation is loud.

use ratchet::{bind, Caller, Sim};
use ratchet_stdlib::fir::{pure, FirParallelCL, FirSeqCL};

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 11
    }
    /// Value in `[-bound, bound]`.
    fn range(&mut self, bound: i64) -> i32 {
        let span = (2 * bound + 1) as u64;
        ((self.next() % span) as i64 - bound) as i32
    }
}

/// Golden rounding/saturation via exact rational arithmetic:
/// `round_half_away(acc / 2^shift)` clamped to `i32`.
fn golden_round_sat(acc: i64, shift: u32) -> i32 {
    if shift >= 65 {
        return 0;
    }
    // |acc| * 2 + 2^shift over 2^(shift+1), floored, is
    // round-half-up of the magnitude; sign reapplied.
    let mag = (acc as i128).abs();
    let denom = 1i128 << shift;
    let rounded_mag = (2 * mag + denom) / (2 * denom);
    let rounded = if acc < 0 { -rounded_mag } else { rounded_mag };
    rounded.clamp(i32::MIN as i128, i32::MAX as i128) as i32
}

/// Golden unscaled convolution output for sample index `n`
/// (zero history before the sequence starts).
fn golden_dot<const K: usize>(xs: &[i32], coeffs: [i32; K], n: usize) -> i128 {
    let mut acc = 0i128;
    for k in 0..K {
        if n >= k {
            acc += xs[n - k] as i128 * coeffs[k] as i128;
        }
    }
    acc
}

fn golden_out<const K: usize>(xs: &[i32], coeffs: [i32; K], shift: u32, n: usize) -> i32 {
    let acc = golden_dot(xs, coeffs, n);
    assert!(acc >= i64::MIN as i128 && acc <= i64::MAX as i128);
    golden_round_sat(acc as i64, shift)
}

// ---- pure helpers ----

#[test]
fn round_sat_exhaustive_small() {
    for acc in -1024i64..=1024 {
        for shift in 0..=12u32 {
            assert_eq!(
                pure::fir_round_sat(acc, shift),
                golden_round_sat(acc, shift),
                "acc={acc} shift={shift}"
            );
        }
    }
}

#[test]
fn round_sat_corners_all_shifts() {
    let accs = [
        i64::MIN,
        i64::MIN + 1,
        -(1i64 << 62),
        -(1i64 << 62) + 1,
        -3,
        -2,
        -1,
        0,
        1,
        2,
        3,
        (1i64 << 62) - 1,
        1i64 << 62,
        i64::MAX - 1,
        i64::MAX,
        i32::MIN as i64,
        i32::MAX as i64,
        (i32::MAX as i64) + 1,
        (i32::MIN as i64) - 1,
    ];
    for &acc in &accs {
        for shift in (0..=70u32).chain([100, 1000, u32::MAX]) {
            assert_eq!(
                pure::fir_round_sat(acc, shift),
                golden_round_sat(acc, shift),
                "acc={acc} shift={shift}"
            );
        }
    }
    // Directed tie / saturation values, spelled out.
    assert_eq!(pure::fir_round_sat(3, 1), 2); // 1.5 -> 2
    assert_eq!(pure::fir_round_sat(-3, 1), -2); // -1.5 -> -2
    assert_eq!(pure::fir_round_sat(5, 2), 1); // 1.25 -> 1
    assert_eq!(pure::fir_round_sat(6, 2), 2); // 1.5 -> 2
    assert_eq!(pure::fir_round_sat(-6, 2), -2);
    assert_eq!(pure::fir_round_sat(i64::MAX, 0), i32::MAX);
    assert_eq!(pure::fir_round_sat(i64::MIN, 0), i32::MIN);
    assert_eq!(pure::fir_round_sat(i64::MIN, 63), -1);
    assert_eq!(pure::fir_round_sat(i64::MIN, 64), -1);
    assert_eq!(pure::fir_round_sat(i64::MAX, 64), 0);
    assert_eq!(pure::fir_round_sat(i64::MIN, 65), 0);
    assert_eq!(pure::fir_round_sat(1i64 << 62, 63), 1); // exact half
    assert_eq!(pure::fir_round_sat((1i64 << 62) - 1, 63), 0);
}

#[test]
fn dot_exact_corners_and_random() {
    // K = 0 / 1 edges, full-range operands exact at K = 1.
    assert_eq!(pure::fir_dot::<0>([], []), 0);
    assert_eq!(pure::fir_dot([i32::MIN], [i32::MIN]), 1i64 << 62);
    assert_eq!(
        pure::fir_dot([i32::MIN], [i32::MAX]),
        -(1i64 << 62) + (1i64 << 31)
    );
    assert_eq!(
        pure::fir_dot([i32::MAX], [i32::MAX]),
        (1i64 << 62) - (1i64 << 32) + 1
    );
    // Near-bound multi-tap exactness.
    assert_eq!(
        pure::fir_dot([i32::MIN, 1], [i32::MIN, i32::MAX]),
        (1i64 << 62) + i32::MAX as i64
    );
    assert_eq!(pure::fir_dot([5, -7, 11], [3, 2, -1]), 15 - 14 - 11);

    let mut rng = Lcg(0xF12);
    for _ in 0..2000 {
        // Q1.15-scale operands, K = 64: far inside bound.
        let mut samples = [0i32; 64];
        let mut coeffs = [0i32; 64];
        for k in 0..64 {
            samples[k] = rng.range(1 << 15);
            coeffs[k] = rng.range(1 << 15);
        }
        let golden: i128 = (0..64)
            .map(|k| samples[k] as i128 * coeffs[k] as i128)
            .sum();
        assert_eq!(pure::fir_dot(samples, coeffs) as i128, golden);
        for shift in [0u32, 1, 15, 30, 31, 40] {
            assert_eq!(
                pure::fir_parallel(samples, coeffs, shift),
                golden_round_sat(golden as i64, shift),
                "shift={shift}"
            );
        }
    }
    // Wider operands, smaller K.
    for _ in 0..2000 {
        let mut samples = [0i32; 4];
        let mut coeffs = [0i32; 4];
        for k in 0..4 {
            samples[k] = rng.range(1 << 28);
            coeffs[k] = rng.range(1 << 28);
        }
        let golden: i128 = (0..4).map(|k| samples[k] as i128 * coeffs[k] as i128).sum();
        assert_eq!(pure::fir_dot(samples, coeffs) as i128, golden);
    }
}

#[test]
#[should_panic(expected = "exceeds i64 accumulator bound")]
fn dot_bound_violation_is_loud() {
    // 2 * 2^62 = 2^63 > i64::MAX.
    let _ = pure::fir_dot([i32::MIN, i32::MIN], [i32::MIN, i32::MIN]);
}

// ---- component harnesses ----

struct ParH<const K: usize> {
    sim: Sim,
    issue: Caller<i32, ()>,
    valid: Caller<(), bool>,
    out: Caller<(), i32>,
}

impl<const K: usize> ParH<K> {
    fn new(coeffs: [i32; K], shift: u32, seed: Option<u64>) -> Self {
        let mut sim = Sim::new();
        if let Some(s) = seed {
            sim.set_sched_seed(s);
        }
        let dut = sim.add(FirParallelCL::<K>::construct(coeffs, shift));
        let mut h = ParH {
            sim,
            issue: Caller::unbound(),
            valid: Caller::unbound(),
            out: Caller::unbound(),
        };
        bind(&mut h.issue, &dut, FirParallelCL::issue_ref());
        bind(&mut h.valid, &dut, FirParallelCL::valid_ref());
        bind(&mut h.out, &dut, FirParallelCL::out_ref());
        h.sim.declare_external(&h.issue);
        h.sim.declare_external(&h.valid);
        h.sim.declare_external(&h.out);
        h.sim.elaborate().expect("elaborate");
        h
    }

    /// One cycle: observe (valid, out), optionally issue.
    fn cycle(&mut self, sample: Option<i32>) -> (bool, i32) {
        let (issue, valid, out) = (&mut self.issue, &mut self.valid, &mut self.out);
        let mut obs = None;
        self.sim.tick_with(|| {
            obs = Some((valid.try_call(()).unwrap(), out.try_call(()).unwrap()));
            if let Some(x) = sample {
                assert!(issue.try_call(x).is_some(), "parallel issue not ready");
            }
        });
        obs.unwrap()
    }
}

struct SeqH<const K: usize> {
    sim: Sim,
    issue: Caller<i32, ()>,
    in_ready: Caller<(), bool>,
    valid: Caller<(), bool>,
    out: Caller<(), i32>,
}

impl<const K: usize> SeqH<K> {
    fn new(coeffs: [i32; K], shift: u32, seed: Option<u64>) -> Self {
        let mut sim = Sim::new();
        if let Some(s) = seed {
            sim.set_sched_seed(s);
        }
        let dut = sim.add(FirSeqCL::<K>::construct(coeffs, shift));
        let mut h = SeqH {
            sim,
            issue: Caller::unbound(),
            in_ready: Caller::unbound(),
            valid: Caller::unbound(),
            out: Caller::unbound(),
        };
        bind(&mut h.issue, &dut, FirSeqCL::issue_ref());
        bind(&mut h.in_ready, &dut, FirSeqCL::in_ready_ref());
        bind(&mut h.valid, &dut, FirSeqCL::valid_ref());
        bind(&mut h.out, &dut, FirSeqCL::out_ref());
        h.sim.declare_external(&h.issue);
        h.sim.declare_external(&h.in_ready);
        h.sim.declare_external(&h.valid);
        h.sim.declare_external(&h.out);
        h.sim.elaborate().expect("elaborate");
        h
    }

    /// One cycle: observe (in_ready, valid, out); if
    /// `sample` is given, attempt issue and report whether
    /// it was accepted.
    fn cycle(&mut self, sample: Option<i32>) -> (bool, bool, i32, bool) {
        let (issue, in_ready, valid, out) = (
            &mut self.issue,
            &mut self.in_ready,
            &mut self.valid,
            &mut self.out,
        );
        let mut obs = None;
        self.sim.tick_with(|| {
            let r = in_ready.try_call(()).unwrap();
            let v = valid.try_call(()).unwrap();
            let o = out.try_call(()).unwrap();
            let accepted = match sample {
                Some(x) => issue.try_call(x).is_some(),
                None => false,
            };
            obs = Some((r, v, o, accepted));
        });
        obs.unwrap()
    }

    /// Feed one sample respecting backpressure; return the
    /// output observed in its valid cycle. Asserts exact
    /// latency K from the accept cycle and not-ready while
    /// busy (probed with a junk issue that must reject).
    fn feed(&mut self, x: i32) -> i32 {
        // Wait for idle (should already be idle between
        // feeds), then accept.
        loop {
            let (ready, valid, _, accepted) = self.cycle(Some(x));
            if accepted {
                assert!(ready, "accepted while in_ready low");
                assert!(!valid, "stale valid in accept cycle");
                break;
            }
            assert!(!ready, "rejected while in_ready high");
        }
        // Cycles accept+1 .. accept+K-1: busy, no valid.
        for i in 1..K {
            let (ready, valid, _, accepted) = self.cycle(Some(0x5eed));
            assert!(!ready, "ready while busy (tap cycle {i})");
            assert!(!accepted, "junk issue accepted while busy");
            assert!(!valid, "valid early at accept+{i}, K={K}");
        }
        // Cycle accept+K: valid pulse, idle again.
        let (ready, valid, out, _) = self.cycle(None);
        assert!(valid, "no valid at accept+K, K={K}");
        assert!(ready, "not idle in valid cycle, K={K}");
        out
    }
}

/// Run a whole sequence through both components and the
/// naive golden; all three output streams must agree.
fn check_sequence<const K: usize>(coeffs: [i32; K], shift: u32, xs: &[i32]) {
    let golden: Vec<i32> = (0..xs.len())
        .map(|n| golden_out(xs, coeffs, shift, n))
        .collect();

    // Parallel: back-to-back throughput 1, latency 1.
    for seed in [None, Some(7)] {
        let mut h = ParH::<K>::new(coeffs, shift, seed);
        let mut got = Vec::new();
        for &x in xs {
            let (valid, out) = h.cycle(Some(x));
            if valid {
                got.push(out);
            }
        }
        let (valid, out) = h.cycle(None);
        assert!(valid, "parallel: last output missing");
        got.push(out);
        // Idle: valid falls, out holds.
        let (valid, held) = h.cycle(None);
        assert!(!valid, "parallel: valid stuck high");
        assert_eq!(held, *got.last().unwrap(), "parallel: out must hold");
        assert_eq!(got, golden, "parallel vs golden, K={K} shift={shift}");
    }

    // Sequential: one feed at a time, exact latency K.
    for seed in [None, Some(99)] {
        let mut h = SeqH::<K>::new(coeffs, shift, seed);
        // Initially idle, no valid.
        let (ready, valid, _, _) = h.cycle(None);
        assert!(ready && !valid, "seq: initial state");
        let got: Vec<i32> = xs.iter().map(|&x| h.feed(x)).collect();
        assert_eq!(got, golden, "seq vs golden, K={K} shift={shift}");
        // Valid is a pulse; out holds after it.
        let (ready, valid, held, _) = h.cycle(None);
        assert!(ready && !valid, "seq: valid must pulse");
        assert_eq!(held, *golden.last().unwrap(), "seq: out must hold");
    }
}

#[test]
fn impulse_and_step_response() {
    // Impulse: outputs are the scaled coefficients in order.
    let coeffs = [1000, -2000, 3000, -4000, 5000];
    let mut xs = vec![0i32; 8];
    xs[0] = 1 << 10;
    check_sequence(coeffs, 10, &xs);
    // Spelled out: round_sat(1024 * c, 10) = c, then zeros.
    let mut h = ParH::<5>::new(coeffs, 10, None);
    let mut got = Vec::new();
    for &x in &xs {
        let (valid, out) = h.cycle(Some(x));
        if valid {
            got.push(out);
        }
    }
    got.push(h.cycle(None).1);
    assert_eq!(got, vec![1000, -2000, 3000, -4000, 5000, 0, 0, 0]);

    // Step: outputs are scaled partial sums of coefficients,
    // settling at the DC gain.
    let coeffs = [3, 5, -2, 7];
    let xs = vec![100i32; 10];
    check_sequence(coeffs, 0, &xs);
    let mut h = SeqH::<4>::new(coeffs, 0, None);
    let got: Vec<i32> = xs.iter().map(|&x| h.feed(x)).collect();
    assert_eq!(
        got,
        vec![300, 800, 600, 1300, 1300, 1300, 1300, 1300, 1300, 1300]
    );
}

#[test]
fn random_sequences_seq_parallel_pure() {
    let mut rng = Lcg(0xC0FFEE);
    // Q1.15-style: samples/coeffs <= 2^15, shift 15.
    let mut coeffs = [0i32; 16];
    for c in coeffs.iter_mut() {
        *c = rng.range(1 << 15);
    }
    let xs: Vec<i32> = (0..200).map(|_| rng.range(1 << 15)).collect();
    check_sequence(coeffs, 15, &xs);

    // Wider operands, saturating output (shift 0).
    let mut coeffs = [0i32; 8];
    for c in coeffs.iter_mut() {
        *c = rng.range(1 << 20);
    }
    let xs: Vec<i32> = (0..120).map(|_| rng.range(1 << 20)).collect();
    check_sequence(coeffs, 0, &xs);
    check_sequence(coeffs, 41, &xs);

    // K = 64 Q1.15.
    let mut coeffs = [0i32; 64];
    for c in coeffs.iter_mut() {
        *c = rng.range(1 << 15);
    }
    let xs: Vec<i32> = (0..40).map(|_| rng.range(1 << 15)).collect();
    check_sequence(coeffs, 15, &xs);
}

#[test]
fn k1_edge_and_saturation_through_components() {
    // K = 1: seq latency 1, throughput 1 (back-to-back
    // issues in consecutive cycles, valid every cycle).
    let xs = [10i32, -20, 30, i32::MAX, i32::MIN, 0];
    check_sequence([3], 1, &xs);
    let mut h = SeqH::<1>::new([3], 1, None);
    let mut expect_valid = false;
    for (i, &x) in xs.iter().enumerate() {
        let (ready, valid, out, accepted) = h.cycle(Some(x));
        assert!(ready && accepted, "K=1 seq must accept every cycle");
        assert_eq!(valid, expect_valid, "K=1 seq valid at cycle {i}");
        if valid {
            assert_eq!(out, golden_out(&xs, [3], 1, i - 1));
        }
        expect_valid = true;
    }
    let (_, valid, out, _) = h.cycle(None);
    assert!(valid);
    assert_eq!(out, golden_out(&xs, [3], 1, xs.len() - 1));

    // Saturation at full range through both components.
    check_sequence([i32::MAX], 0, &[i32::MAX, i32::MIN, 2, -2]);
    check_sequence([i32::MIN, i32::MIN], 31, &[i32::MIN, 1, -1, i32::MAX]);
}

#[test]
fn seq_initiation_interval_exactly_k() {
    // K = 4: issue at cycle 0, next issue accepted in the
    // valid cycle 4 (II = 4), second valid at cycle 8.
    let coeffs = [1, 2, 4, 8];
    let mut h = SeqH::<4>::new(coeffs, 0, None);
    let mut valid_cycles = Vec::new();
    let mut accept_cycles = Vec::new();
    let inputs = [(0usize, 10i32), (4, 20)];
    for cycle in 0..10usize {
        let sample = inputs.iter().find(|(c, _)| *c == cycle).map(|(_, x)| *x);
        let (ready, valid, out, accepted) = h.cycle(sample);
        if accepted {
            accept_cycles.push(cycle);
        }
        if valid {
            valid_cycles.push((cycle, out));
        }
        // Ready exactly in cycles 0, 4, 8, 9 (idle), busy
        // in between.
        assert_eq!(ready, matches!(cycle, 0 | 4 | 8 | 9), "ready cycle {cycle}");
    }
    assert_eq!(accept_cycles, vec![0, 4]);
    // y0 = 10; y1 = 20 + 2*10 = 40 (zero history beyond).
    assert_eq!(valid_cycles, vec![(4, 10), (8, 40)]);
}
