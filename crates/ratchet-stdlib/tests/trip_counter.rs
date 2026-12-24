use ratchet::{bind, Bits, Caller, Sim};
use ratchet_stdlib::counters::pure::{
    trip_counter_exceeds_bound, trip_counter_next, trip_counter_outputs,
};
use ratchet_stdlib::counters::{TripCounterCL, TripCounterInputs, TripCounterOutputs};

fn inputs(en: bool, clr: bool, delta: u64, bound: u64) -> TripCounterInputs<4> {
    TripCounterInputs {
        clr,
        en,
        delta: Bits::<4>::from_u64(delta),
        bound: Bits::<4>::from_u64(bound),
    }
}

#[test]
fn trip_counter_exact_bound_and_cycle_flags() {
    let run = |seed: Option<u64>| -> Vec<(u64, TripCounterOutputs)> {
        let mut sim = Sim::new();
        if let Some(seed) = seed {
            sim.set_sched_seed(seed);
        }
        let counter = sim.add(TripCounterCL::<4>::construct());
        let mut step = Caller::unbound();
        let mut q = Caller::unbound();
        bind(&mut step, &counter, TripCounterCL::<4>::step_ref());
        bind(&mut q, &counter, TripCounterCL::<4>::q_ref());
        sim.declare_external(&step);
        sim.declare_external(&q);
        sim.elaborate().expect("elaborate");

        let script = [
            inputs(true, false, 2, 6),  // 0 -> 2
            inputs(true, false, 2, 6),  // 2 -> 4
            inputs(true, false, 2, 6),  // 4 -> 6
            inputs(false, false, 2, 6), // last while disabled; no trip
            inputs(true, false, 2, 6),  // trip at 6 clears to 0
            inputs(true, false, 1, 2),  // 0 -> 1 with a new bound
            inputs(true, true, 2, 6),   // synchronous clear has priority
        ];
        let mut trace = Vec::new();
        for inp in script {
            let mut flags = TripCounterOutputs {
                last: false,
                trip: false,
            };
            let mut before = 0;
            sim.tick_with(|| {
                before = q.try_call(()).unwrap().to_u64();
                flags = step.try_call(inp).unwrap();
            });
            trace.push((before, flags));
        }
        // COMMIT consumes the final request at the start of this query cycle.
        let mut final_q = 0;
        sim.tick_with(|| final_q = q.try_call(()).unwrap().to_u64());
        trace.push((
            final_q,
            TripCounterOutputs {
                last: false,
                trip: false,
            },
        ));
        trace
    };

    let expected = vec![
        (
            0,
            TripCounterOutputs {
                last: false,
                trip: false,
            },
        ),
        (
            2,
            TripCounterOutputs {
                last: false,
                trip: false,
            },
        ),
        (
            4,
            TripCounterOutputs {
                last: false,
                trip: false,
            },
        ),
        (
            6,
            TripCounterOutputs {
                last: true,
                trip: false,
            },
        ),
        (
            6,
            TripCounterOutputs {
                last: true,
                trip: true,
            },
        ),
        (
            0,
            TripCounterOutputs {
                last: false,
                trip: false,
            },
        ),
        (
            1,
            TripCounterOutputs {
                last: false,
                trip: false,
            },
        ),
        (
            0,
            TripCounterOutputs {
                last: false,
                trip: false,
            },
        ),
    ];
    assert_eq!(run(None), expected);
    assert_eq!(run(Some(19)), expected, "schedule-seed invariance");
}

#[test]
fn trip_counter_clear_suppresses_overshoot_assertion_and_trip_is_combinational() {
    // At q == bound, `trip` remains asserted even when clear is also high,
    // matching the independent RTL assignment `trip_o = last_o && en_i`.
    let q = Bits::<4>::from_u64(5);
    let inp = inputs(true, true, 3, 5);
    let flags = trip_counter_outputs(q, inp);
    assert_eq!(
        flags,
        TripCounterOutputs {
            last: true,
            trip: true
        }
    );
    assert_eq!(trip_counter_next(q, inp), Bits::<4>::ZERO);

    // Clear excludes the source assertion, even when the attempted step
    // would otherwise cross the bound.
    let clearing_overshoot = inputs(true, true, 7, 3);
    assert!(trip_counter_exceeds_bound(
        Bits::<4>::from_u64(1),
        clearing_overshoot.delta,
        clearing_overshoot.bound
    ));
    assert_eq!(
        trip_counter_next(Bits::<4>::from_u64(1), clearing_overshoot),
        Bits::<4>::ZERO
    );
}

#[test]
fn trip_counter_pure_helpers_match_widened_arithmetic_exhaustively() {
    for q in 0u64..16 {
        for delta in 0u64..16 {
            for bound in 0u64..16 {
                let q_bits = Bits::<4>::from_u64(q);
                let delta_bits = Bits::<4>::from_u64(delta);
                let bound_bits = Bits::<4>::from_u64(bound);
                assert_eq!(
                    trip_counter_exceeds_bound(q_bits, delta_bits, bound_bits),
                    q + delta > bound,
                    "q={q} delta={delta} bound={bound}"
                );
                for en in [false, true] {
                    for clr in [false, true] {
                        let inp = inputs(en, clr, delta, bound);
                        let flags = trip_counter_outputs(q_bits, inp);
                        assert_eq!(flags.last, q == bound);
                        assert_eq!(flags.trip, q == bound && en);
                        let expected_next = if clr || (q == bound && en) {
                            0
                        } else if en {
                            (q + delta) & 0x0f
                        } else {
                            q
                        };
                        assert_eq!(
                            trip_counter_next(q_bits, inp).to_u64(),
                            expected_next,
                            "next q={q} delta={delta} bound={bound} en={en} clr={clr}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
#[should_panic(expected = "TripCounterCL enabled increment exceeds bound")]
fn trip_counter_component_rejects_non_landing_increment() {
    let mut sim = Sim::new();
    let counter = sim.add(TripCounterCL::<4>::construct());
    let mut step = Caller::unbound();
    bind(&mut step, &counter, TripCounterCL::<4>::step_ref());
    sim.declare_external(&step);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| {
        let _ = step.try_call(inputs(true, false, 3, 2));
    });
}
