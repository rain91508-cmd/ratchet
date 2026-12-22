//! Item 5 counter tests: replay of original-SV stimulus/expected
//! vectors (see counters.rs header for judge), directed Chisel
//! Counter cases from source-read spec, randomized golden cross-check
//! of the pure next-state helpers, schedule-seed invariance.

use ratchet::{bind, Bits, Caller, Sim};
use ratchet_stdlib::counters::pure::{
    counter_next, delta_counter_next, range_counter_next, CounterState,
};
use ratchet_stdlib::counters::{
    CounterCL, CounterInputs, DeltaCounterCL, DeltaCounterInputs, WrapCounterCL, WrapCounterInputs,
};

fn delta_inp(v: [u8; 6]) -> DeltaCounterInputs<4> {
    DeltaCounterInputs {
        clr: v[0] != 0,
        en: v[1] != 0,
        load: v[2] != 0,
        down: v[3] != 0,
        delta: Bits::<4>::from_u64(v[4] as u64),
        d: Bits::<4>::from_u64(v[5] as u64),
    }
}

#[test]
fn cc_counter_sv_vector_replay() {
    // Three instances in parallel, exactly as in the SV testbench:
    // delta transient, delta sticky, cc_counter (delta=1) transient.
    let mut sim = Sim::new();
    let dt = sim.add(DeltaCounterCL::<4, false>::construct());
    let ds = sim.add(DeltaCounterCL::<4, true>::construct());
    let cc = sim.add(CounterCL::<4, false>::construct());
    let mut step_t = Caller::unbound();
    let mut step_s = Caller::unbound();
    let mut step_c = Caller::unbound();
    let mut q_t = Caller::unbound();
    let mut ov_t = Caller::unbound();
    let mut q_s = Caller::unbound();
    let mut ov_s = Caller::unbound();
    let mut q_c = Caller::unbound();
    let mut ov_c = Caller::unbound();
    bind(&mut step_t, &dt, DeltaCounterCL::<4, false>::step_ref());
    bind(&mut step_s, &ds, DeltaCounterCL::<4, true>::step_ref());
    bind(&mut step_c, &cc, CounterCL::<4, false>::step_ref());
    bind(&mut q_t, &dt, DeltaCounterCL::<4, false>::q_ref());
    bind(&mut ov_t, &dt, DeltaCounterCL::<4, false>::overflow_ref());
    bind(&mut q_s, &ds, DeltaCounterCL::<4, true>::q_ref());
    bind(&mut ov_s, &ds, DeltaCounterCL::<4, true>::overflow_ref());
    bind(&mut q_c, &cc, CounterCL::<4, false>::q_ref());
    bind(&mut ov_c, &cc, CounterCL::<4, false>::overflow_ref());
    sim.declare_external(&step_t);
    sim.declare_external(&step_s);
    sim.declare_external(&step_c);
    sim.declare_external(&q_t);
    sim.declare_external(&ov_t);
    sim.declare_external(&q_s);
    sim.declare_external(&ov_s);
    sim.declare_external(&q_c);
    sim.declare_external(&ov_c);
    sim.elaborate().expect("elaborate");

    for (cycle, (inp, exp)) in COUNTER_VECTORS.iter().enumerate() {
        let di = delta_inp(*inp);
        let ci = CounterInputs {
            clr: di.clr,
            en: di.en,
            load: di.load,
            down: di.down,
            d: di.d,
        };
        sim.tick_with(|| {
            assert!(step_t.try_call(di).is_some(), "cycle {cycle} step_t");
            assert!(step_s.try_call(di).is_some(), "cycle {cycle} step_s");
            assert!(step_c.try_call(ci).is_some(), "cycle {cycle} step_c");
        });
        // Query cycle: no step = hold, outputs are post-edge values.
        let mut got = [0u8; 6];
        sim.tick_with(|| {
            got[0] = q_t.try_call(()).unwrap().to_u64() as u8;
            got[1] = ov_t.try_call(()).unwrap() as u8;
            got[2] = q_s.try_call(()).unwrap().to_u64() as u8;
            got[3] = ov_s.try_call(()).unwrap() as u8;
            got[4] = q_c.try_call(()).unwrap().to_u64() as u8;
            got[5] = ov_c.try_call(()).unwrap() as u8;
        });
        assert_eq!(&got, exp, "cycle {cycle} inputs {inp:?}");
    }
}

/// Independent golden: Width+1-bit accumulator + sticky flag, written
/// directly from the SV structure (not via the helper's toggle form).
fn golden_next<const W: usize>(
    acc: u64,
    sticky: bool,
    clr: bool,
    en: bool,
    load: bool,
    down: bool,
    delta: u64,
    d: u64,
) -> (u64, bool) {
    let mask = (1u64 << (W + 1)) - 1;
    if clr {
        return (0, false);
    }
    if load {
        return (d, false);
    }
    if !en {
        return (acc, sticky);
    }
    let q = acc & ((1u64 << W) - 1);
    let crosses = if down {
        delta > q
    } else {
        q > ((1u64 << W) - 1) - delta
    };
    let acc = if down {
        acc.wrapping_sub(delta) & mask
    } else {
        (acc + delta) & mask
    };
    (acc, sticky || crosses)
}

#[test]
fn delta_counter_randomized_vs_golden() {
    // xorshift64*, fixed seed.
    let mut s = 0x9e37_79b9_7f4a_7c15u64;
    let mut rnd = move || {
        s ^= s >> 12;
        s ^= s << 25;
        s ^= s >> 27;
        s.wrapping_mul(0x2545_f491_4f6c_dd1d)
    };
    for width_case in 0..3 {
        let (mut acc, mut sticky) = (0u64, false);
        let mut state = CounterState::<8> {
            q: Bits::<8>::ZERO,
            ext: false,
            sticky: false,
        };
        for cycle in 0..4000 {
            let r = rnd();
            let (clr, en, load, down) = (r % 23 == 0, r % 5 != 0, r % 11 == 0, (r >> 8) & 1 == 1);
            let (delta, d) = ((r >> 16) & 0xff, (r >> 24) & 0xff);
            let inp = DeltaCounterInputs::<8> {
                clr,
                en,
                load,
                down,
                delta: Bits::<8>::from_u64(delta),
                d: Bits::<8>::from_u64(d),
            };
            state = delta_counter_next(state, inp);
            let (gacc, gsticky) = golden_next::<8>(acc, sticky, clr, en, load, down, delta, d);
            acc = gacc;
            sticky = gsticky;
            assert_eq!(
                state.q.to_u64(),
                acc & 0xff,
                "case {width_case} cycle {cycle}"
            );
            assert_eq!(state.ext, acc >> 8 == 1, "case {width_case} cycle {cycle}");
            assert_eq!(state.sticky, sticky, "case {width_case} cycle {cycle}");
            // counter_next is delta=1 by construction; spot-check the
            // equivalence on the same state.
            let via_counter = counter_next(
                state,
                CounterInputs::<8> {
                    clr,
                    en,
                    load,
                    down,
                    d: Bits::<8>::from_u64(d),
                },
            );
            let via_delta = delta_counter_next(
                state,
                DeltaCounterInputs::<8> {
                    delta: Bits::<8>::from_u64(1),
                    ..inp
                },
            );
            assert_eq!(via_counter, via_delta);
        }
    }
}

#[test]
fn wrap_counter_chisel_semantics() {
    // Counter(cond, 5): values 0..4, wrap returned in the cycle the
    // value is 4 and enable is set; new value visible next cycle.
    let run = |seed: Option<u64>| -> Vec<(u32, bool)> {
        let mut sim = Sim::new();
        if let Some(seed) = seed {
            sim.set_sched_seed(seed);
        }
        let c = sim.add(WrapCounterCL::<5>::construct());
        let mut step = Caller::unbound();
        let mut value = Caller::unbound();
        bind(&mut step, &c, WrapCounterCL::<5>::step_ref());
        bind(&mut value, &c, WrapCounterCL::<5>::value_ref());
        sim.declare_external(&step);
        sim.declare_external(&value);
        sim.elaborate().expect("elaborate");
        // (enable, reset) script: count to wrap, hold at max with
        // enable low (no wrap), wrap, reset beats enable, count.
        let script = [
            (true, false),
            (true, false),
            (true, false),
            (true, false),  // value 4 next
            (false, false), // hold at 4, wrap not reported
            (true, false),  // wrap reported, value 0 next
            (true, false),
            (true, true), // reset beats enable, no wrap
            (true, false),
        ];
        let mut trace = Vec::new();
        for (enable, reset) in script {
            let mut wrap = false;
            let mut before = 0;
            sim.tick_with(|| {
                before = value.try_call(()).unwrap();
                wrap = step.try_call(WrapCounterInputs { enable, reset }).unwrap();
            });
            trace.push((before, wrap));
        }
        let mut last = 0;
        sim.tick_with(|| last = value.try_call(()).unwrap());
        trace.push((last, false));
        trace
    };
    let expected = vec![
        (0, false),
        (1, false),
        (2, false),
        (3, false),
        (4, false), // enable low at max: hold, no wrap
        (4, true),  // wrap cycle
        (0, false),
        (1, false), // reset cycle: wrap suppressed
        (0, false),
        (1, false),
    ];
    assert_eq!(run(None), expected);
    assert_eq!(run(Some(7)), expected, "schedule-seed invariance");
}

#[test]
fn wrap_counter_length_one() {
    // Chisel length-1: constant value, inc always wraps when enabled.
    let mut sim = Sim::new();
    let c = sim.add(WrapCounterCL::<1>::construct());
    let mut step = Caller::unbound();
    let mut value = Caller::unbound();
    bind(&mut step, &c, WrapCounterCL::<1>::step_ref());
    bind(&mut value, &c, WrapCounterCL::<1>::value_ref());
    sim.declare_external(&step);
    sim.declare_external(&value);
    sim.elaborate().expect("elaborate");
    for (enable, reset, exp_wrap) in [
        (true, false, true),
        (false, false, false),
        (true, true, false),
    ] {
        let mut wrap = false;
        let mut v = 99;
        sim.tick_with(|| {
            v = value.try_call(()).unwrap();
            wrap = step.try_call(WrapCounterInputs { enable, reset }).unwrap();
        });
        assert_eq!((v, wrap), (0, exp_wrap));
    }
}

#[test]
fn range_counter_helper_ranges() {
    // 0 until 10 by 2 (Chisel doc example): 0,2,4,6,8 then wrap.
    let mut v = 0;
    let mut seq = Vec::new();
    for _ in 0..6 {
        let (next, wrap) = range_counter_next(v, 0, 8, 2, false, true, false);
        seq.push((v, wrap));
        v = next;
    }
    assert_eq!(
        seq,
        vec![
            (0, false),
            (2, false),
            (4, false),
            (6, false),
            (8, true),
            (0, false)
        ]
    );
    // Down range 10 to 0 by -3 in Scala terms: head 10, last 1.
    let mut v = 10;
    let mut seq = Vec::new();
    for _ in 0..5 {
        let (next, wrap) = range_counter_next(v, 10, 1, 3, true, true, false);
        seq.push((v, wrap));
        v = next;
    }
    assert_eq!(
        seq,
        vec![(10, false), (7, false), (4, false), (1, true), (10, false)]
    );
    // Non-zero head reset target; reset beats enable.
    assert_eq!(
        range_counter_next(7, 3, 9, 2, false, true, true),
        (3, false)
    );
    // Disabled holds, no wrap even at last.
    assert_eq!(
        range_counter_next(9, 3, 9, 2, false, false, false),
        (9, false)
    );
}
// 239 cycles: (clr,en,load,down,delta,d) -> (q_t,ov_t,q_s,ov_s,q_c,ov_c)
const COUNTER_VECTORS: &[([u8; 6], [u8; 6])] = &[
    ([0, 0, 1, 0, 1, 14], [14, 0, 14, 0, 14, 0]),
    ([0, 1, 0, 0, 1, 0], [15, 0, 15, 0, 15, 0]),
    ([0, 1, 0, 0, 1, 0], [0, 1, 0, 1, 0, 1]),
    ([0, 1, 0, 0, 1, 0], [1, 1, 1, 1, 1, 1]),
    ([0, 1, 0, 1, 1, 0], [0, 1, 0, 1, 0, 1]),
    ([0, 1, 0, 1, 3, 0], [13, 0, 13, 1, 15, 0]),
    ([0, 0, 1, 0, 5, 2], [2, 0, 2, 0, 2, 0]),
    ([0, 1, 0, 1, 5, 0], [13, 1, 13, 1, 1, 0]),
    ([0, 1, 0, 0, 1, 0], [14, 1, 14, 1, 2, 0]),
    ([0, 1, 1, 0, 1, 7], [7, 0, 7, 0, 7, 0]),
    ([1, 1, 1, 0, 1, 9], [0, 0, 0, 0, 0, 0]),
    ([0, 1, 0, 1, 1, 0], [15, 1, 15, 1, 15, 1]),
    ([0, 1, 0, 1, 15, 0], [0, 1, 0, 1, 14, 1]),
    ([0, 1, 0, 1, 1, 0], [15, 0, 15, 1, 13, 1]),
    ([0, 1, 0, 0, 0, 0], [15, 0, 15, 1, 14, 1]),
    ([0, 0, 0, 0, 7, 3], [15, 0, 15, 1, 14, 1]),
    ([0, 0, 1, 0, 1, 15], [15, 0, 15, 0, 15, 0]),
    ([0, 1, 0, 0, 15, 0], [14, 1, 14, 1, 0, 1]),
    ([1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]),
    ([0, 1, 1, 1, 6, 9], [9, 0, 9, 0, 9, 0]),
    ([0, 1, 0, 1, 5, 13], [4, 0, 4, 0, 8, 0]),
    ([0, 0, 0, 1, 3, 10], [4, 0, 4, 0, 8, 0]),
    ([0, 1, 0, 0, 6, 12], [10, 0, 10, 0, 9, 0]),
    ([0, 1, 0, 1, 0, 2], [10, 0, 10, 0, 8, 0]),
    ([0, 1, 0, 0, 3, 8], [13, 0, 13, 0, 9, 0]),
    ([0, 1, 0, 0, 3, 7], [0, 1, 0, 1, 10, 0]),
    ([0, 1, 0, 0, 4, 10], [4, 1, 4, 1, 11, 0]),
    ([0, 1, 1, 0, 3, 12], [12, 0, 12, 0, 12, 0]),
    ([0, 1, 1, 1, 14, 12], [12, 0, 12, 0, 12, 0]),
    ([0, 1, 0, 1, 15, 15], [13, 1, 13, 1, 11, 0]),
    ([0, 0, 1, 1, 13, 14], [14, 0, 14, 0, 14, 0]),
    ([0, 0, 0, 0, 1, 4], [14, 0, 14, 0, 14, 0]),
    ([0, 1, 1, 0, 12, 12], [12, 0, 12, 0, 12, 0]),
    ([0, 0, 1, 0, 2, 11], [11, 0, 11, 0, 11, 0]),
    ([0, 1, 0, 1, 12, 15], [15, 1, 15, 1, 10, 0]),
    ([0, 1, 0, 1, 0, 13], [15, 1, 15, 1, 9, 0]),
    ([0, 0, 0, 0, 10, 7], [15, 1, 15, 1, 9, 0]),
    ([0, 1, 0, 1, 5, 5], [10, 1, 10, 1, 8, 0]),
    ([0, 1, 0, 0, 3, 12], [13, 1, 13, 1, 9, 0]),
    ([0, 1, 0, 1, 9, 0], [4, 1, 4, 1, 8, 0]),
    ([0, 1, 0, 0, 14, 10], [2, 0, 2, 1, 9, 0]),
    ([0, 0, 0, 0, 10, 12], [2, 0, 2, 1, 9, 0]),
    ([0, 1, 0, 1, 9, 14], [9, 1, 9, 1, 8, 0]),
    ([0, 1, 0, 1, 3, 5], [6, 1, 6, 1, 7, 0]),
    ([0, 1, 0, 1, 3, 2], [3, 1, 3, 1, 6, 0]),
    ([0, 1, 1, 1, 14, 12], [12, 0, 12, 0, 12, 0]),
    ([0, 0, 0, 0, 2, 4], [12, 0, 12, 0, 12, 0]),
    ([0, 1, 0, 0, 13, 10], [9, 1, 9, 1, 13, 0]),
    ([0, 0, 0, 0, 4, 10], [9, 1, 9, 1, 13, 0]),
    ([0, 1, 0, 1, 6, 5], [3, 1, 3, 1, 12, 0]),
    ([0, 1, 0, 0, 4, 10], [7, 1, 7, 1, 13, 0]),
    ([0, 1, 0, 0, 7, 9], [14, 1, 14, 1, 14, 0]),
    ([0, 1, 1, 0, 2, 7], [7, 0, 7, 0, 7, 0]),
    ([0, 1, 1, 0, 4, 1], [1, 0, 1, 0, 1, 0]),
    ([0, 1, 0, 0, 2, 9], [3, 0, 3, 0, 2, 0]),
    ([0, 1, 0, 0, 12, 15], [15, 0, 15, 0, 3, 0]),
    ([0, 1, 0, 1, 7, 11], [8, 0, 8, 0, 2, 0]),
    ([0, 1, 0, 0, 1, 2], [9, 0, 9, 0, 3, 0]),
    ([0, 1, 0, 0, 1, 3], [10, 0, 10, 0, 4, 0]),
    ([0, 1, 0, 1, 9, 7], [1, 0, 1, 0, 3, 0]),
    ([0, 1, 0, 0, 7, 12], [8, 0, 8, 0, 4, 0]),
    ([0, 0, 0, 0, 6, 5], [8, 0, 8, 0, 4, 0]),
    ([0, 0, 0, 1, 2, 4], [8, 0, 8, 0, 4, 0]),
    ([0, 0, 0, 0, 4, 0], [8, 0, 8, 0, 4, 0]),
    ([0, 1, 0, 0, 8, 7], [0, 1, 0, 1, 5, 0]),
    ([0, 1, 0, 0, 10, 2], [10, 1, 10, 1, 6, 0]),
    ([0, 1, 0, 0, 15, 2], [9, 0, 9, 1, 7, 0]),
    ([0, 1, 0, 1, 3, 7], [6, 0, 6, 1, 6, 0]),
    ([0, 1, 0, 0, 1, 5], [7, 0, 7, 1, 7, 0]),
    ([0, 1, 0, 1, 8, 3], [15, 1, 15, 1, 6, 0]),
    ([0, 1, 0, 1, 9, 0], [6, 1, 6, 1, 5, 0]),
    ([0, 1, 0, 1, 6, 4], [0, 1, 0, 1, 4, 0]),
    ([0, 0, 1, 1, 0, 12], [12, 0, 12, 0, 12, 0]),
    ([0, 1, 0, 1, 8, 14], [4, 0, 4, 0, 11, 0]),
    ([0, 1, 0, 0, 4, 5], [8, 0, 8, 0, 12, 0]),
    ([0, 1, 0, 0, 8, 6], [0, 1, 0, 1, 13, 0]),
    ([0, 1, 0, 1, 14, 2], [2, 0, 2, 1, 12, 0]),
    ([0, 0, 0, 1, 11, 7], [2, 0, 2, 1, 12, 0]),
    ([0, 0, 0, 1, 6, 8], [2, 0, 2, 1, 12, 0]),
    ([0, 1, 0, 0, 9, 2], [11, 0, 11, 1, 13, 0]),
    ([0, 1, 0, 0, 10, 0], [5, 1, 5, 1, 14, 0]),
    ([0, 1, 0, 1, 12, 3], [9, 0, 9, 1, 13, 0]),
    ([1, 1, 0, 1, 12, 12], [0, 0, 0, 0, 0, 0]),
    ([1, 1, 0, 0, 11, 8], [0, 0, 0, 0, 0, 0]),
    ([0, 1, 0, 1, 14, 7], [2, 1, 2, 1, 15, 1]),
    ([0, 1, 0, 1, 9, 9], [9, 0, 9, 1, 14, 1]),
    ([0, 1, 1, 1, 6, 10], [10, 0, 10, 0, 10, 0]),
    ([0, 1, 0, 1, 0, 5], [10, 0, 10, 0, 9, 0]),
    ([0, 1, 0, 1, 9, 5], [1, 0, 1, 0, 8, 0]),
    ([0, 1, 0, 1, 8, 13], [9, 1, 9, 1, 7, 0]),
    ([0, 1, 0, 1, 11, 3], [14, 0, 14, 1, 6, 0]),
    ([0, 1, 0, 0, 0, 7], [14, 0, 14, 1, 7, 0]),
    ([0, 1, 0, 1, 5, 5], [9, 0, 9, 1, 6, 0]),
    ([0, 1, 0, 0, 4, 11], [13, 0, 13, 1, 7, 0]),
    ([0, 1, 1, 0, 5, 12], [12, 0, 12, 0, 12, 0]),
    ([0, 1, 0, 1, 6, 10], [6, 0, 6, 0, 11, 0]),
    ([0, 0, 0, 1, 10, 11], [6, 0, 6, 0, 11, 0]),
    ([0, 1, 0, 1, 3, 15], [3, 0, 3, 0, 10, 0]),
    ([0, 0, 0, 1, 8, 6], [3, 0, 3, 0, 10, 0]),
    ([0, 0, 0, 1, 10, 12], [3, 0, 3, 0, 10, 0]),
    ([0, 0, 0, 0, 8, 0], [3, 0, 3, 0, 10, 0]),
    ([0, 0, 1, 0, 11, 12], [12, 0, 12, 0, 12, 0]),
    ([0, 1, 0, 1, 7, 3], [5, 0, 5, 0, 11, 0]),
    ([0, 1, 0, 0, 3, 0], [8, 0, 8, 0, 12, 0]),
    ([0, 1, 0, 0, 5, 2], [13, 0, 13, 0, 13, 0]),
    ([0, 0, 0, 1, 3, 9], [13, 0, 13, 0, 13, 0]),
    ([0, 0, 0, 1, 8, 10], [13, 0, 13, 0, 13, 0]),
    ([0, 0, 0, 0, 7, 7], [13, 0, 13, 0, 13, 0]),
    ([0, 1, 0, 1, 4, 0], [9, 0, 9, 0, 12, 0]),
    ([0, 0, 0, 0, 15, 2], [9, 0, 9, 0, 12, 0]),
    ([0, 1, 0, 0, 13, 14], [6, 1, 6, 1, 13, 0]),
    ([0, 1, 0, 1, 6, 11], [0, 1, 0, 1, 12, 0]),
    ([0, 0, 0, 0, 13, 0], [0, 1, 0, 1, 12, 0]),
    ([0, 1, 0, 1, 9, 9], [7, 0, 7, 1, 11, 0]),
    ([0, 1, 0, 0, 1, 8], [8, 0, 8, 1, 12, 0]),
    ([0, 1, 0, 0, 0, 14], [8, 0, 8, 1, 13, 0]),
    ([0, 0, 0, 0, 2, 12], [8, 0, 8, 1, 13, 0]),
    ([1, 0, 0, 1, 5, 15], [0, 0, 0, 0, 0, 0]),
    ([0, 1, 0, 0, 9, 15], [9, 0, 9, 0, 1, 0]),
    ([0, 1, 0, 0, 8, 11], [1, 1, 1, 1, 2, 0]),
    ([0, 1, 0, 0, 9, 6], [10, 1, 10, 1, 3, 0]),
    ([1, 1, 1, 1, 6, 10], [0, 0, 0, 0, 0, 0]),
    ([0, 1, 0, 1, 0, 11], [0, 0, 0, 0, 15, 1]),
    ([0, 1, 0, 1, 9, 14], [7, 1, 7, 1, 14, 1]),
    ([0, 1, 0, 0, 11, 4], [2, 0, 2, 1, 15, 1]),
    ([0, 1, 0, 1, 2, 13], [0, 0, 0, 1, 14, 1]),
    ([0, 1, 0, 1, 8, 0], [8, 1, 8, 1, 13, 1]),
    ([0, 1, 0, 1, 5, 7], [3, 1, 3, 1, 12, 1]),
    ([0, 1, 0, 0, 15, 0], [2, 0, 2, 1, 13, 1]),
    ([0, 1, 0, 1, 7, 6], [11, 1, 11, 1, 12, 1]),
    ([0, 1, 0, 0, 3, 4], [14, 1, 14, 1, 13, 1]),
    ([0, 1, 0, 1, 2, 10], [12, 1, 12, 1, 12, 1]),
    ([0, 1, 0, 1, 6, 3], [6, 1, 6, 1, 11, 1]),
    ([0, 1, 0, 1, 11, 11], [11, 0, 11, 1, 10, 1]),
    ([0, 1, 1, 0, 1, 13], [13, 0, 13, 0, 13, 0]),
    ([0, 0, 0, 0, 7, 6], [13, 0, 13, 0, 13, 0]),
    ([0, 1, 0, 0, 1, 13], [14, 0, 14, 0, 14, 0]),
    ([0, 1, 0, 0, 11, 13], [9, 1, 9, 1, 15, 0]),
    ([0, 1, 0, 0, 5, 9], [14, 1, 14, 1, 0, 1]),
    ([0, 1, 0, 1, 0, 7], [14, 1, 14, 1, 15, 0]),
    ([0, 1, 0, 1, 3, 13], [11, 1, 11, 1, 14, 0]),
    ([0, 0, 0, 1, 11, 10], [11, 1, 11, 1, 14, 0]),
    ([0, 0, 1, 1, 11, 11], [11, 0, 11, 0, 11, 0]),
    ([0, 1, 0, 1, 6, 10], [5, 0, 5, 0, 10, 0]),
    ([0, 1, 0, 1, 0, 5], [5, 0, 5, 0, 9, 0]),
    ([0, 0, 0, 1, 5, 10], [5, 0, 5, 0, 9, 0]),
    ([0, 1, 0, 0, 7, 8], [12, 0, 12, 0, 10, 0]),
    ([0, 1, 0, 1, 13, 12], [15, 1, 15, 1, 9, 0]),
    ([0, 1, 0, 1, 14, 3], [1, 1, 1, 1, 8, 0]),
    ([0, 1, 0, 0, 6, 3], [7, 1, 7, 1, 9, 0]),
    ([0, 1, 0, 0, 10, 14], [1, 0, 1, 1, 10, 0]),
    ([0, 1, 1, 0, 3, 4], [4, 0, 4, 0, 4, 0]),
    ([0, 1, 0, 1, 5, 13], [15, 1, 15, 1, 3, 0]),
    ([0, 1, 0, 1, 10, 5], [5, 1, 5, 1, 2, 0]),
    ([0, 0, 0, 1, 14, 2], [5, 1, 5, 1, 2, 0]),
    ([0, 1, 0, 0, 11, 10], [0, 0, 0, 1, 3, 0]),
    ([0, 1, 0, 1, 7, 8], [9, 1, 9, 1, 2, 0]),
    ([0, 1, 0, 1, 4, 0], [5, 1, 5, 1, 1, 0]),
    ([0, 0, 1, 1, 4, 14], [14, 0, 14, 0, 14, 0]),
    ([0, 1, 0, 1, 2, 11], [12, 0, 12, 0, 13, 0]),
    ([0, 1, 1, 0, 3, 11], [11, 0, 11, 0, 11, 0]),
    ([0, 1, 0, 1, 14, 13], [13, 1, 13, 1, 10, 0]),
    ([0, 1, 0, 0, 3, 10], [0, 0, 0, 1, 11, 0]),
    ([0, 1, 0, 1, 8, 3], [8, 1, 8, 1, 10, 0]),
    ([0, 0, 0, 1, 7, 9], [8, 1, 8, 1, 10, 0]),
    ([0, 1, 0, 0, 4, 9], [12, 1, 12, 1, 11, 0]),
    ([0, 1, 0, 0, 2, 14], [14, 1, 14, 1, 12, 0]),
    ([0, 1, 0, 0, 12, 5], [10, 0, 10, 1, 13, 0]),
    ([0, 1, 0, 0, 13, 6], [7, 1, 7, 1, 14, 0]),
    ([1, 1, 0, 0, 9, 7], [0, 0, 0, 0, 0, 0]),
    ([0, 1, 0, 1, 6, 14], [10, 1, 10, 1, 15, 1]),
    ([0, 1, 0, 0, 10, 2], [4, 0, 4, 1, 0, 0]),
    ([0, 0, 1, 0, 14, 14], [14, 0, 14, 0, 14, 0]),
    ([0, 1, 0, 0, 6, 3], [4, 1, 4, 1, 15, 0]),
    ([0, 1, 1, 1, 11, 12], [12, 0, 12, 0, 12, 0]),
    ([0, 1, 0, 0, 13, 15], [9, 1, 9, 1, 13, 0]),
    ([0, 1, 0, 1, 13, 12], [12, 0, 12, 1, 12, 0]),
    ([0, 1, 0, 1, 6, 6], [6, 0, 6, 1, 11, 0]),
    ([0, 1, 0, 1, 14, 7], [8, 1, 8, 1, 10, 0]),
    ([0, 1, 0, 1, 0, 5], [8, 1, 8, 1, 9, 0]),
    ([0, 1, 1, 0, 15, 0], [0, 0, 0, 0, 0, 0]),
    ([0, 1, 0, 0, 15, 8], [15, 0, 15, 0, 1, 0]),
    ([0, 1, 0, 1, 9, 0], [6, 0, 6, 0, 0, 0]),
    ([0, 1, 0, 1, 1, 15], [5, 0, 5, 0, 15, 1]),
    ([0, 0, 0, 0, 3, 0], [5, 0, 5, 0, 15, 1]),
    ([0, 1, 0, 1, 7, 15], [14, 1, 14, 1, 14, 1]),
    ([0, 1, 0, 0, 13, 6], [11, 0, 11, 1, 15, 1]),
    ([0, 1, 0, 0, 7, 13], [2, 1, 2, 1, 0, 0]),
    ([0, 0, 0, 0, 8, 13], [2, 1, 2, 1, 0, 0]),
    ([0, 1, 0, 1, 6, 2], [12, 0, 12, 1, 15, 1]),
    ([0, 1, 0, 1, 7, 12], [5, 0, 5, 1, 14, 1]),
    ([0, 1, 0, 1, 10, 9], [11, 1, 11, 1, 13, 1]),
    ([0, 1, 0, 1, 2, 15], [9, 1, 9, 1, 12, 1]),
    ([0, 1, 0, 0, 4, 12], [13, 1, 13, 1, 13, 1]),
    ([1, 1, 1, 1, 2, 11], [0, 0, 0, 0, 0, 0]),
    ([0, 1, 0, 1, 1, 4], [15, 1, 15, 1, 15, 1]),
    ([0, 1, 0, 1, 4, 6], [11, 1, 11, 1, 14, 1]),
    ([0, 1, 0, 0, 11, 10], [6, 0, 6, 1, 15, 1]),
    ([0, 1, 0, 1, 12, 10], [10, 1, 10, 1, 14, 1]),
    ([1, 0, 1, 0, 12, 13], [0, 0, 0, 0, 0, 0]),
    ([0, 1, 0, 1, 11, 4], [5, 1, 5, 1, 15, 1]),
    ([0, 1, 0, 0, 7, 0], [12, 1, 12, 1, 0, 0]),
    ([0, 0, 0, 0, 5, 12], [12, 1, 12, 1, 0, 0]),
    ([0, 1, 0, 0, 6, 1], [2, 0, 2, 1, 1, 0]),
    ([0, 0, 1, 0, 15, 1], [1, 0, 1, 0, 1, 0]),
    ([0, 1, 0, 1, 14, 1], [3, 1, 3, 1, 0, 0]),
    ([0, 1, 1, 1, 3, 14], [14, 0, 14, 0, 14, 0]),
    ([0, 0, 0, 1, 14, 11], [14, 0, 14, 0, 14, 0]),
    ([0, 1, 0, 1, 10, 4], [4, 0, 4, 0, 13, 0]),
    ([0, 1, 0, 0, 12, 7], [0, 1, 0, 1, 14, 0]),
    ([0, 1, 0, 0, 12, 7], [12, 1, 12, 1, 15, 0]),
    ([0, 1, 0, 1, 12, 2], [0, 1, 0, 1, 14, 0]),
    ([0, 1, 0, 1, 4, 12], [12, 0, 12, 1, 13, 0]),
    ([0, 1, 0, 0, 9, 8], [5, 1, 5, 1, 14, 0]),
    ([0, 1, 0, 0, 1, 3], [6, 1, 6, 1, 15, 0]),
    ([0, 1, 0, 0, 6, 13], [12, 1, 12, 1, 0, 1]),
    ([0, 1, 0, 0, 10, 15], [6, 0, 6, 1, 1, 1]),
    ([0, 1, 0, 1, 3, 3], [3, 0, 3, 1, 0, 1]),
    ([0, 1, 0, 0, 2, 0], [5, 0, 5, 1, 1, 1]),
    ([0, 1, 0, 0, 9, 15], [14, 0, 14, 1, 2, 1]),
    ([0, 1, 0, 0, 10, 1], [8, 1, 8, 1, 3, 1]),
    ([0, 1, 0, 0, 9, 2], [1, 0, 1, 1, 4, 1]),
    ([0, 1, 0, 0, 10, 12], [11, 0, 11, 1, 5, 1]),
    ([0, 1, 0, 1, 15, 0], [12, 1, 12, 1, 4, 1]),
    ([0, 1, 0, 0, 0, 2], [12, 1, 12, 1, 5, 1]),
    ([0, 1, 0, 0, 1, 11], [13, 1, 13, 1, 6, 1]),
    ([0, 1, 1, 1, 4, 7], [7, 0, 7, 0, 7, 0]),
    ([0, 0, 0, 1, 3, 1], [7, 0, 7, 0, 7, 0]),
    ([0, 1, 0, 0, 1, 15], [8, 0, 8, 0, 8, 0]),
    ([0, 1, 0, 1, 15, 0], [9, 1, 9, 1, 7, 0]),
    ([0, 1, 0, 0, 9, 5], [2, 0, 2, 1, 8, 0]),
    ([0, 1, 0, 0, 0, 4], [2, 0, 2, 1, 9, 0]),
    ([0, 1, 0, 1, 3, 6], [15, 1, 15, 1, 8, 0]),
    ([0, 1, 0, 0, 3, 10], [2, 0, 2, 1, 9, 0]),
    ([0, 1, 0, 0, 10, 7], [12, 0, 12, 1, 10, 0]),
    ([0, 1, 0, 1, 11, 8], [1, 0, 1, 1, 9, 0]),
    ([0, 1, 0, 0, 5, 5], [6, 0, 6, 1, 10, 0]),
    ([0, 1, 0, 1, 8, 11], [14, 1, 14, 1, 9, 0]),
    ([0, 1, 0, 0, 1, 6], [15, 1, 15, 1, 10, 0]),
];
