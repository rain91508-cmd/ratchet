//! End-to-end tests for the 3-stage pipeline model
//! (`ratchet_stdlib::pipeline`): directed retire trace + exact cycle count,
//! flush correctness, schedule-seed invariance, reset mid-run.

use ratchet::{Caller, Sim};
use ratchet_stdlib::pipeline::{demo_program, TopPipelineCL};

const EXPECTED_TRACE: &[(u32, i64)] = &[
    (0, 6),   // r1 = 6
    (1, 3),   // r2 = 3
    (2, 9),   // r3 = 6 + 3
    (3, 3),   // r4 = 9 / 3 (DIV, multi-cycle)
    (4, 7),   // r5 = 3 + 4
    (5, 14),  // r6 = 7 + 7
    (6, 0),   // beq not taken
    (7, 15),  // r7 = 14 + 1
    (8, 12),  // r7 = 15 - 3
    (9, 1),   // bne taken -> 12
    (12, 20), // r1 = 12 + 8
    (13, 23), // r2 = 20 + 3
    (14, 9),  // r3 = 23 - 14
    (15, 9),  // halt, result r3
];

// Exact cycle count, derived from the design's latencies (verified
// against a cycle-by-cycle trace during bring-up; state counters
// printed after a tick lag one cycle because #[next] values commit
// at the next tick's COMMIT, which the trace accounting allowed for):
//   - 1 fill cycle: fetch issues pc 0 in cycle 1; fetch->execute
//     latency is 1 cycle (bypass queue: decode dequeues the same
//     cycle fetch enqueues; pipe queue: execute dequeues the cycle
//     after decode enqueues), and normal ops retire in their
//     dequeue cycle, so retire sends run 1 cycle behind fetch.
//   - 15 cycles for the first 10 retired instructions (pc 0..=9,
//     retire sends in cycles 2..=16): 10 instructions at 1/cycle,
//     plus DIV occupying execute for 6 cycles instead of 1 (+5).
//     During DIV the queues fill and fetch stalls 3 cycles, but
//     those stalls overlap execute occupancy and add no cycles
//     beyond the +5.
//   - 2 flush cycles: pcs 10 and 11 were already fetched when the
//     branch at pc 9 resolved; execute spends one dequeue-and-drop
//     cycle on each. (Fetch itself loses no extra cycle beyond the
//     redirect-consumption cycle, which overlaps the first drop.)
//   - 4 cycles for the remaining instructions (pc 12..=15).
//   - 1 final tick: the retire sink logs in COMMIT, so the halt is
//     observed one tick after execute sends it.
// Total: 1 + 15 + 2 + 4 + 1 = 23 ticks until the sink reports halted.
const EXPECTED_CYCLES: u64 = 23;

fn build(seed: Option<u64>) -> (Sim, ratchet::CompHandle<TopPipelineCL>, Caller<(), u64>) {
    let mut sim = Sim::new();
    if let Some(s) = seed {
        sim.set_sched_seed(s);
    }
    let top = TopPipelineCL::construct(&mut sim, demo_program());
    let status = top.borrow().status.clone();
    sim.declare_external(&status);
    sim.elaborate().expect("pipeline elaborates");
    (sim, top, status)
}

fn run_to_halt(sim: &mut Sim, top: &ratchet::CompHandle<TopPipelineCL>, status: &Caller<(), u64>) -> u64 {
    let sink = top.borrow().sink.clone();
    let mut cycles = 0u64;
    loop {
        cycles += 1;
        assert!(
            cycles <= 200,
            "program did not retire fully within 200 cycles; trace so far: {:?}",
            sink.borrow().trace()
        );
        sim.tick_with(|| {
            let _ = status.try_call(());
        });
        if sink.borrow().halted {
            return cycles;
        }
    }
}

#[test]
fn pipeline_end_to_end_exact_trace_and_cycles() {
    let (mut sim, top, status) = build(None);
    let cycles = run_to_halt(&mut sim, &top, &status);
    let sink = top.borrow().sink.clone();
    let fetch = top.borrow().fetch.clone();
    let execute = top.borrow().execute.clone();
    assert_eq!(sink.borrow().trace(), EXPECTED_TRACE);
    assert_eq!(cycles, EXPECTED_CYCLES, "exact cycle count");
    // Multi-cycle DIV backpressure reached fetch.
    assert_eq!(
        fetch.borrow().stall_cycles, 3,
        "fetch stalls exactly 3 cycles while DIV blocks the pipeline"
    );
    // Final architectural state.
    assert_eq!(execute.borrow().regs, [0, 20, 23, 9, 3, 7, 14, 12]);
}

#[test]
fn pipeline_flush_correctness() {
    let (mut sim, top, status) = build(None);
    run_to_halt(&mut sim, &top, &status);
    let sink = top.borrow().sink.clone();
    let execute = top.borrow().execute.clone();
    let pcs: Vec<u32> = sink.borrow().trace().iter().map(|&(pc, _)| pc).collect();
    assert!(!pcs.contains(&10), "flushed pc 10 retired: {pcs:?}");
    assert!(!pcs.contains(&11), "flushed pc 11 retired: {pcs:?}");
    assert_eq!(
        pcs.iter().filter(|&&pc| pc == 12).count(),
        1,
        "pc 12 retires exactly once (the fresh fetch, not a stale copy)"
    );
    assert_eq!(
        execute.borrow().dropped, 2,
        "exactly pcs 10 and 11 were dropped at execute"
    );
}

#[test]
fn pipeline_sched_seed_invariance() {
    for seed in [None, Some(42), Some(7)] {
        let (mut sim, top, status) = build(seed);
        let cycles = run_to_halt(&mut sim, &top, &status);
        let sink = top.borrow().sink.clone();
        assert_eq!(sink.borrow().trace(), EXPECTED_TRACE, "seed {seed:?}");
        assert_eq!(cycles, EXPECTED_CYCLES, "seed {seed:?}");
    }
}

#[test]
fn pipeline_reset_mid_run_reruns_identically() {
    let (mut sim, top, status) = build(None);
    // Run partway (into the DIV stall), then reset and re-run.
    for _ in 0..8 {
        sim.tick_with(|| {
            let _ = status.try_call(());
        });
    }
    sim.tick_reset();
    let sink = top.borrow().sink.clone();
    assert_eq!(sink.borrow().count, 0, "reset clears the retire log");
    let cycles = run_to_halt(&mut sim, &top, &status);
    assert_eq!(sink.borrow().trace(), EXPECTED_TRACE);
    assert_eq!(cycles, EXPECTED_CYCLES);
}
