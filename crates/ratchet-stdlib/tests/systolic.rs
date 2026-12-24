//! Tests for `ratchet_stdlib::systolic::SystolicWsCL`
//! (weight-stationary int8 systolic tile, valid-only
//! lock-step).
//!
//! Equivalence judge: cycle-accurate golden. Naive matmul
//! values are checked against the exact valid schedule —
//! a beat issued in cycle `t` presents column `c` with
//! `out_valid[c]` in cycle `t + ROWS + c + 1` — with the
//! full valid mask asserted every cycle (no spurious,
//! missing, or shifted valids), over several tile shapes,
//! bubble patterns, back-to-back streaming, weight reload
//! after drain, zero-weight initial state, and full-range
//! extremes. Scheduler seeds varied.

use ratchet::{bind, Caller, Sim};
use ratchet_stdlib::systolic::{SystolicOsBeat, SystolicOsCL, SystolicWsCL};

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 11
    }
    fn i8(&mut self) -> i8 {
        (self.next() & 0xff) as u8 as i8
    }
}

struct H<const ROWS: usize, const COLS: usize> {
    sim: Sim,
    issue: Caller<[i8; ROWS], ()>,
    load: Caller<[[i8; COLS]; ROWS], ()>,
    out: Caller<(), [i32; COLS]>,
    out_valid: Caller<(), [bool; COLS]>,
    cycle: usize,
}

impl<const ROWS: usize, const COLS: usize> H<ROWS, COLS> {
    fn new(seed: Option<u64>) -> Self {
        let mut sim = Sim::new();
        if let Some(s) = seed {
            sim.set_sched_seed(s);
        }
        let dut = sim.add(SystolicWsCL::<ROWS, COLS>::construct());
        let mut h = H {
            sim,
            issue: Caller::unbound(),
            load: Caller::unbound(),
            out: Caller::unbound(),
            out_valid: Caller::unbound(),
            cycle: 0,
        };
        bind(&mut h.issue, &dut, SystolicWsCL::issue_ref());
        bind(&mut h.load, &dut, SystolicWsCL::load_weights_ref());
        bind(&mut h.out, &dut, SystolicWsCL::out_ref());
        bind(&mut h.out_valid, &dut, SystolicWsCL::out_valid_ref());
        h.sim.declare_external(&h.issue);
        h.sim.declare_external(&h.load);
        h.sim.declare_external(&h.out);
        h.sim.declare_external(&h.out_valid);
        h.sim.elaborate().expect("elaborate");
        h
    }

    /// One cycle: observe (out, out_valid) for the current
    /// cycle, optionally load weights and/or issue a beat.
    /// Issue/load are always ready (valid-only lock-step);
    /// a rejected call is a contract violation.
    fn tick(
        &mut self,
        load: Option<[[i8; COLS]; ROWS]>,
        beat: Option<[i8; ROWS]>,
    ) -> ([i32; COLS], [bool; COLS]) {
        let (issue, load_c, out, out_valid) = (
            &mut self.issue,
            &mut self.load,
            &mut self.out,
            &mut self.out_valid,
        );
        let mut obs = None;
        self.sim.tick_with(|| {
            obs = Some((out.try_call(()).unwrap(), out_valid.try_call(()).unwrap()));
            if let Some(w) = load {
                assert!(load_c.try_call(w).is_some(), "load_weights not ready");
            }
            if let Some(a) = beat {
                assert!(
                    issue.try_call(a).is_some(),
                    "issue not ready (lock-step violated)"
                );
            }
        });
        self.cycle += 1;
        obs.unwrap()
    }
}

/// Run a beat stream (None = bubble) against weights `w`
/// loaded in cycle 0, checking every cycle's valid mask
/// and values against the naive-matmul + schedule golden.
/// Returns the cycle count consumed (stream + drain).
fn check_stream<const ROWS: usize, const COLS: usize>(
    w: [[i8; COLS]; ROWS],
    beats: &[Option<[i8; ROWS]>],
    seed: Option<u64>,
) {
    let mut h = H::<ROWS, COLS>::new(seed);
    // Beat issued in cycle t (t >= 1 here; cycle 0 loads)
    // presents column c in cycle t + ROWS + c + 1.
    let total = 1 + beats.len() + ROWS + COLS + 2;
    for t in 0..total {
        let load = if t == 0 { Some(w) } else { None };
        let beat = if t >= 1 && t - 1 < beats.len() {
            beats[t - 1]
        } else {
            None
        };
        let (out, valid) = h.tick(load, beat);
        for c in 0..COLS {
            // Which beat (if any) presents column c now?
            let expect = if t >= ROWS + c + 2 {
                let issue_cycle = t - (ROWS + c + 1);
                if issue_cycle >= 1 && issue_cycle - 1 < beats.len() {
                    beats[issue_cycle - 1]
                } else {
                    None
                }
            } else {
                None
            };
            match expect {
                Some(a) => {
                    assert!(
                        valid[c],
                        "missing valid t={t} c={c} ROWS={ROWS} COLS={COLS}"
                    );
                    let want: i32 = (0..ROWS).map(|r| a[r] as i32 * w[r][c] as i32).sum();
                    assert_eq!(out[c], want, "value t={t} c={c} ROWS={ROWS} COLS={COLS}");
                }
                None => {
                    assert!(
                        !valid[c],
                        "spurious valid t={t} c={c} ROWS={ROWS} COLS={COLS}"
                    );
                }
            }
        }
    }
}

fn rand_w<const ROWS: usize, const COLS: usize>(rng: &mut Lcg) -> [[i8; COLS]; ROWS] {
    core::array::from_fn(|_| core::array::from_fn(|_| rng.i8()))
}
fn rand_beats<const ROWS: usize>(
    rng: &mut Lcg,
    n: usize,
    bubble_pct: u64,
) -> Vec<Option<[i8; ROWS]>> {
    (0..n)
        .map(|_| {
            if rng.next() % 100 < bubble_pct {
                None
            } else {
                Some(core::array::from_fn(|_| rng.i8()))
            }
        })
        .collect()
}

#[test]
fn shapes_streaming_and_bubbles() {
    let mut rng = Lcg(0x5157);
    // Back-to-back streaming, asymmetric weights (lane /
    // transpose swaps are caught by the golden).
    check_stream::<1, 1>(rand_w(&mut rng), &rand_beats::<1>(&mut rng, 20, 0), None);
    check_stream::<2, 2>(rand_w(&mut rng), &rand_beats::<2>(&mut rng, 40, 0), Some(7));
    check_stream::<4, 4>(rand_w(&mut rng), &rand_beats::<4>(&mut rng, 60, 0), None);
    check_stream::<3, 5>(
        rand_w(&mut rng),
        &rand_beats::<3>(&mut rng, 50, 0),
        Some(99),
    );
    check_stream::<5, 3>(rand_w(&mut rng), &rand_beats::<5>(&mut rng, 50, 0), None);
    check_stream::<8, 2>(rand_w(&mut rng), &rand_beats::<8>(&mut rng, 40, 0), None);
    // Bubbles interleaved: grid advances regardless, valid
    // mask tracks exactly.
    check_stream::<4, 4>(
        rand_w(&mut rng),
        &rand_beats::<4>(&mut rng, 80, 40),
        Some(3),
    );
    check_stream::<2, 6>(rand_w(&mut rng), &rand_beats::<2>(&mut rng, 60, 70), None);
    // Single beat, long drain.
    check_stream::<4, 3>(rand_w(&mut rng), &rand_beats::<4>(&mut rng, 1, 0), None);
    // All bubbles: never valid.
    check_stream::<3, 3>(rand_w(&mut rng), &vec![None; 20], None);
}

#[test]
fn exact_latency_schedule_directed() {
    // ROWS=2, COLS=3: beat issued cycle 1 -> valids at
    // cycles 4, 5, 6 for columns 0, 1, 2 (t + ROWS + c + 1).
    let w = [[1i8, 2, 3], [4, 5, 6]];
    let mut h = H::<2, 3>::new(None);
    let mut valid_at: Vec<(usize, usize, i32)> = Vec::new();
    for t in 0..10 {
        let load = if t == 0 { Some(w) } else { None };
        let beat = if t == 1 { Some([10i8, 20]) } else { None };
        let (out, valid) = h.tick(load, beat);
        for c in 0..3 {
            if valid[c] {
                valid_at.push((t, c, out[c]));
            }
        }
    }
    // out = [10*1+20*4, 10*2+20*5, 10*3+20*6] = [90,120,150]
    assert_eq!(valid_at, vec![(4, 0, 90), (5, 1, 120), (6, 2, 150)]);
}

#[test]
fn zero_weights_initially_and_reload_after_drain() {
    let mut rng = Lcg(0x2E10);
    // No load: weights are zero, outputs zero but valids
    // still schedule exactly.
    let beats = rand_beats::<3>(&mut rng, 10, 0);
    let mut h = H::<3, 2>::new(None);
    let mut seen = 0;
    for t in 0..(beats.len() + 8) {
        let beat = if t < beats.len() { beats[t] } else { None };
        let (out, valid) = h.tick(None, beat);
        for c in 0..2 {
            if valid[c] {
                assert_eq!(out[c], 0, "zero-weight output t={t} c={c}");
                seen += 1;
            }
        }
    }
    assert_eq!(seen, 10 * 2);

    // Reload after drain: second tile fully replaces first.
    let w1 = rand_w::<4, 4>(&mut rng);
    let w2 = rand_w::<4, 4>(&mut rng);
    let beats1 = rand_beats::<4>(&mut rng, 16, 0);
    let beats2 = rand_beats::<4>(&mut rng, 16, 20);
    let mut h = H::<4, 4>::new(Some(11));
    // Phase 1: load w1 cycle 0, stream, drain fully
    // (last valid at 1 + 15 + 4 + 3 + 1 = 24).
    let phase1_cycles = 26;
    let mut expect: Vec<(usize, usize, i32)> = Vec::new();
    for (i, b) in beats1.iter().enumerate() {
        if let Some(a) = b {
            for c in 0..4 {
                let want: i32 = (0..4).map(|r| a[r] as i32 * w1[r][c] as i32).sum();
                expect.push((1 + i + 4 + c + 1, c, want));
            }
        }
    }
    let load_cycle = phase1_cycles;
    for (i, b) in beats2.iter().enumerate() {
        if let Some(a) = b {
            for c in 0..4 {
                let want: i32 = (0..4).map(|r| a[r] as i32 * w2[r][c] as i32).sum();
                expect.push((load_cycle + 1 + i + 4 + c + 1, c, want));
            }
        }
    }
    let total = load_cycle + 1 + beats2.len() + 4 + 4 + 2;
    let mut got: Vec<(usize, usize, i32)> = Vec::new();
    for t in 0..total {
        let load = if t == 0 {
            Some(w1)
        } else if t == load_cycle {
            Some(w2)
        } else {
            None
        };
        let beat = if t >= 1 && t - 1 < beats1.len() {
            beats1[t - 1]
        } else if t > load_cycle && t - load_cycle - 1 < beats2.len() {
            beats2[t - load_cycle - 1]
        } else {
            None
        };
        let (out, valid) = h.tick(load, beat);
        for c in 0..4 {
            if valid[c] {
                got.push((t, c, out[c]));
            }
        }
    }
    expect.sort();
    got.sort();
    assert_eq!(got, expect);
}

#[test]
fn full_range_extremes() {
    // -128 x -128 products, ROWS=8: exact 8 * 16384.
    let w = [[-128i8; 2]; 8];
    let beats: Vec<Option<[i8; 8]>> = vec![
        Some([-128; 8]),
        Some([127; 8]),
        Some([-128, 127, -128, 127, -128, 127, -128, 127]),
    ];
    check_stream::<8, 2>(w, &beats, None);
    // Identity tile: out[c] = a[c] (ROWS=COLS), staggered.
    let mut w = [[0i8; 4]; 4];
    for i in 0..4 {
        w[i][i] = 1;
    }
    let mut rng = Lcg(0x1D);
    check_stream::<4, 4>(w, &rand_beats::<4>(&mut rng, 30, 10), Some(5));
}

struct OsH<const ROWS: usize, const COLS: usize> {
    sim: Sim,
    issue: Caller<SystolicOsBeat<ROWS, COLS>, ()>,
    out: Caller<(), [[i32; COLS]; ROWS]>,
    out_valid: Caller<(), bool>,
    cycle: usize,
}

impl<const ROWS: usize, const COLS: usize> OsH<ROWS, COLS> {
    fn new(seed: Option<u64>) -> Self {
        let mut sim = Sim::new();
        if let Some(seed) = seed {
            sim.set_sched_seed(seed);
        }
        let dut = sim.add(SystolicOsCL::<ROWS, COLS>::construct());
        let mut h = OsH {
            sim,
            issue: Caller::unbound(),
            out: Caller::unbound(),
            out_valid: Caller::unbound(),
            cycle: 0,
        };
        bind(&mut h.issue, &dut, SystolicOsCL::issue_ref());
        bind(&mut h.out, &dut, SystolicOsCL::out_ref());
        bind(&mut h.out_valid, &dut, SystolicOsCL::out_valid_ref());
        h.sim.declare_external(&h.issue);
        h.sim.declare_external(&h.out);
        h.sim.declare_external(&h.out_valid);
        h.sim.elaborate().expect("elaborate OS systolic tile");
        h
    }

    fn tick(&mut self, beat: Option<SystolicOsBeat<ROWS, COLS>>) -> ([[i32; COLS]; ROWS], bool) {
        let (issue, out, out_valid) = (&mut self.issue, &mut self.out, &mut self.out_valid);
        let mut obs = None;
        self.sim.tick_with(|| {
            obs = Some((out.try_call(()).unwrap(), out_valid.try_call(()).unwrap()));
            if let Some(beat) = beat {
                assert!(issue.try_call(beat).is_some(), "OS issue not ready");
            }
        });
        self.cycle += 1;
        obs.unwrap()
    }

    fn reset(&mut self) {
        self.sim.tick_reset();
        self.cycle = 0;
    }
}

fn os_matrix_golden<const ROWS: usize, const COLS: usize>(
    a_by_k: &[[i8; ROWS]],
    b_by_k: &[[i8; COLS]],
) -> [[i32; COLS]; ROWS] {
    assert_eq!(a_by_k.len(), b_by_k.len());
    let mut out = [[0i32; COLS]; ROWS];
    for r in 0..ROWS {
        for c in 0..COLS {
            let mut sum = 0i32;
            for k in 0..a_by_k.len() {
                sum = sum.wrapping_add((a_by_k[k][r] as i32).wrapping_mul(b_by_k[k][c] as i32));
            }
            out[r][c] = sum;
        }
    }
    out
}

fn os_beats<const ROWS: usize, const COLS: usize>(
    a_by_k: &[[i8; ROWS]],
    b_by_k: &[[i8; COLS]],
) -> Vec<SystolicOsBeat<ROWS, COLS>> {
    assert_eq!(a_by_k.len(), b_by_k.len());
    assert!(
        !a_by_k.is_empty(),
        "OS operation needs at least one reduction step"
    );
    (0..a_by_k.len())
        .map(|k| SystolicOsBeat {
            a: a_by_k[k],
            b: b_by_k[k],
            first: k == 0,
            last: k + 1 == a_by_k.len(),
        })
        .collect()
}

fn check_os_events<const ROWS: usize, const COLS: usize>(
    schedule: &[Option<SystolicOsBeat<ROWS, COLS>>],
    events: &[(usize, [[i32; COLS]; ROWS])],
    seed: Option<u64>,
) {
    let last_done = events.last().expect("at least one expected OS result").0;
    let mut h = OsH::<ROWS, COLS>::new(seed);
    for t in 0..=last_done + 1 {
        let beat = schedule.get(t).copied().flatten();
        let (out, valid) = h.tick(beat);
        let expected = events.iter().find(|(cycle, _)| *cycle == t);
        assert_eq!(
            valid,
            expected.is_some(),
            "OS completion pulse at cycle {t}, shape={ROWS}x{COLS}"
        );
        if let Some((_, want)) = expected {
            assert_eq!(out, *want, "OS matrix at cycle {t}, shape={ROWS}x{COLS}");
        }
    }
}

fn check_os_operation<const ROWS: usize, const COLS: usize>(
    schedule: &[Option<SystolicOsBeat<ROWS, COLS>>],
    expected: [[i32; COLS]; ROWS],
    seed: Option<u64>,
) -> usize {
    let last_issue = schedule
        .iter()
        .rposition(Option::is_some)
        .expect("OS schedule contains an issued beat");
    let done_at = last_issue + ROWS + COLS;
    check_os_events(schedule, &[(done_at, expected)], seed);
    done_at
}

fn random_os_case<const ROWS: usize, const COLS: usize>(
    rng: &mut Lcg,
    reduction_len: usize,
    seed: u64,
) {
    let a_by_k: Vec<[i8; ROWS]> = (0..reduction_len)
        .map(|_| core::array::from_fn(|_| rng.i8()))
        .collect();
    let b_by_k: Vec<[i8; COLS]> = (0..reduction_len)
        .map(|_| core::array::from_fn(|_| rng.i8()))
        .collect();
    let expected = os_matrix_golden(&a_by_k, &b_by_k);
    let tokens = os_beats(&a_by_k, &b_by_k);
    let mut schedule = Vec::new();
    if rng.next() & 1 != 0 {
        schedule.push(None);
    }
    for token in tokens {
        for _ in 0..(rng.next() % 4) {
            schedule.push(None);
        }
        schedule.push(Some(token));
    }
    check_os_operation(&schedule, expected, Some(seed));
}

#[test]
fn os_matrix_golden_rectangles_and_seeded_random() {
    let a = [[-128i8, 127], [127, -128], [3, -5]];
    let b = [[127i8, -128, 1], [-128, 127, -2], [11, 13, -17]];
    let tokens = os_beats(&a, &b);
    let expected = os_matrix_golden(&a, &b);
    let schedule = vec![
        None,
        Some(tokens[0]),
        None,
        Some(tokens[1]),
        Some(tokens[2]),
    ];
    check_os_operation(&schedule, expected, Some(0x05_1A_1C));

    let mut rng = Lcg(0x05_051A_1C);
    random_os_case::<1, 1>(&mut rng, 1, 0x0101);
    random_os_case::<2, 3>(&mut rng, 3, 0x0203);
    random_os_case::<3, 2>(&mut rng, 5, 0x0302);
    random_os_case::<1, 4>(&mut rng, 2, 0x0104);
    random_os_case::<4, 2>(&mut rng, 7, 0x0402);
}

#[test]
fn os_first_clears_previous_matrix_and_last_sets_exact_schedule() {
    let a1 = [[2i8, -3], [5, 7]];
    let b1 = [[11i8, -13, 17], [-19, 23, -29]];
    let a2 = [[-128i8, 127]];
    let b2 = [[127i8, -128, 1]];
    let tokens1 = os_beats(&a1, &b1);
    let tokens2 = os_beats(&a2, &b2);
    let want1 = os_matrix_golden(&a1, &b1);
    let want2 = os_matrix_golden(&a2, &b2);

    let mut schedule = vec![None; 2];
    for token in tokens1 {
        schedule.push(Some(token));
    }
    let last_issue1 = schedule.len() - 1;
    let done1 = last_issue1 + 2 + 3;
    let start2 = done1 + 1;
    schedule.resize(start2, None);
    for token in tokens2 {
        schedule.push(Some(token));
    }
    let last_issue2 = schedule.len() - 1;
    let done2 = last_issue2 + 2 + 3;
    check_os_events(
        &schedule,
        &[(done1, want1), (done2, want2)],
        Some(0x0F1A_57),
    );
}

#[test]
fn os_reset_discards_partial_operation_and_clears_mesh() {
    let mut h = OsH::<2, 2>::new(Some(0x0E5E7));
    let partial = SystolicOsBeat {
        a: [91, -83],
        b: [-71, 67],
        first: true,
        last: false,
    };
    let (_, valid) = h.tick(Some(partial));
    assert!(!valid);
    h.reset();

    let a = [[-128i8, 127]];
    let b = [[-128i8, 127]];
    let tokens = os_beats(&a, &b);
    let expected = os_matrix_golden(&a, &b);
    let schedule = [Some(tokens[0])];
    check_os_operation(&schedule, expected, Some(0x0E5E7));
}

#[test]
fn os_accumulation_wraps_at_i32_width() {
    // 131,072 products of (-128 * -128) sum to 2^31, which wraps to i32::MIN.
    const K: usize = 131_072;
    let a = vec![[-128i8; 1]; K];
    let b = vec![[-128i8; 1]; K];
    let expected = os_matrix_golden(&a, &b);
    assert_eq!(expected, [[i32::MIN]]);
    let tokens = os_beats(&a, &b);
    let schedule: Vec<Option<SystolicOsBeat<1, 1>>> = tokens.into_iter().map(Some).collect();
    check_os_operation(&schedule, expected, Some(0x1_32_0F));
}

#[test]
#[should_panic(expected = "beat without first marker")]
fn os_rejects_beat_without_first() {
    let mut h = OsH::<1, 1>::new(None);
    let beat = SystolicOsBeat {
        a: [1],
        b: [2],
        first: false,
        last: true,
    };
    h.tick(Some(beat));
    h.tick(None);
}
