//! Tests for `ratchet_stdlib::elastic`: directed contract tests,
//! randomized tests against an independent golden queue model,
//! and replay of a stimulus/expected trace captured from the
//! original PULP `common_cells` SystemVerilog and LiteX
//! (Migen-generated Verilog) blocks under Verilator. See the
//! module docs in `src/elastic.rs` for the judge method, the
//! interface mapping, and per-block E/P classification.
//!
//! Harness mapping, per cycle: `valid_i` = attempt `enq`,
//! `ready_o` = `enq.rdy()` at the producer schedule position
//! (checked equal to the attempt outcome), `valid_o`/`data_o`
//! = `peek()` result, `ready_i` = attempt `deq` (checked to
//! return the peeked beat iff valid). Each interface runs in
//! its own `tick_parts` closure at its derived schedule
//! position, so visibility-class ordering is exercised exactly
//! as a producer/consumer pair of `#[once]` blocks would see it.

use ratchet::{bind, Caller, ExternalId, Sim};
use ratchet_stdlib::elastic::{
    BufferCL, BufferValidReadyCL, DelayCL, FallThroughRegisterCL, PipeReadyCL, PipeValidCL,
    SpillRegisterCL, StreamForkCL, StreamForkSignals, StreamJoinCL, StreamJoinSignals,
    StreamRegisterCL,
};
use std::collections::VecDeque;

// ============================ harness ============================

struct Handles {
    enq: Caller<u64, ()>,
    deq: Caller<(), u64>,
    peek: Caller<(), u64>,
    enq_id: ExternalId,
    deq_id: ExternalId,
    peek_id: ExternalId,
}

fn declare(
    sim: &mut Sim,
    enq: Caller<u64, ()>,
    deq: Caller<(), u64>,
    peek: Caller<(), u64>,
) -> Handles {
    let enq_id = sim.declare_external(&enq);
    let deq_id = sim.declare_external(&deq);
    let peek_id = sim.declare_external(&peek);
    Handles {
        enq,
        deq,
        peek,
        enq_id,
        deq_id,
        peek_id,
    }
}

macro_rules! handles_for {
    ($sim:expr, $comp:ty) => {{
        let comp = $sim.add(<$comp>::construct());
        let mut enq = Caller::unbound();
        let mut deq = Caller::unbound();
        let mut peek = Caller::unbound();
        bind(&mut enq, &comp, <$comp>::enq_ref());
        bind(&mut deq, &comp, <$comp>::deq_ref());
        bind(&mut peek, &comp, <$comp>::peek_ref());
        declare($sim, enq, deq, peek)
    }};
}

fn buffer_vr_handles(sim: &mut Sim) -> Handles {
    let top = BufferValidReadyCL::<u64>::construct(sim);
    let enq = top.borrow().enq.clone();
    let deq = top.borrow().deq.clone();
    let peek = top.borrow().peek.clone();
    declare(sim, enq, deq, peek)
}

/// One cycle of stimulus: (valid_i, ready_i, data_i).
type Stim = (bool, bool, u64);
/// One cycle of observation: (ready_o, valid_o ? Some(data_o) : None).
type Obs = (bool, Option<u64>);

fn run(sim: &mut Sim, h: &Handles, stim: &[Stim]) -> Vec<Obs> {
    let mut trace = Vec::with_capacity(stim.len());
    for &(valid_i, ready_i, data_i) in stim {
        let mut ready_o = false;
        let mut enq_ok: Option<bool> = None;
        let mut peeked: Option<u64> = None;
        let mut dequeued: Option<u64> = None;
        {
            let enq = &h.enq;
            let deq = &h.deq;
            let peek = &h.peek;
            let mut enq_part = || {
                ready_o = enq.rdy();
                if valid_i {
                    enq_ok = Some(enq.try_call(data_i).is_some());
                }
            };
            let mut deq_part = || {
                if ready_i {
                    dequeued = deq.try_call(());
                }
            };
            let mut peek_part = || {
                peeked = peek.try_call(());
            };
            sim.tick_parts(&mut [
                (h.enq_id, &mut enq_part),
                (h.deq_id, &mut deq_part),
                (h.peek_id, &mut peek_part),
            ]);
        }
        if valid_i {
            assert_eq!(
                enq_ok,
                Some(ready_o),
                "enq attempt outcome must equal ready_o (stim valid={valid_i} ready_i={ready_i} data={data_i})"
            );
        }
        if ready_i {
            assert_eq!(
                dequeued, peeked,
                "deq must return the peeked beat iff valid_o (stim valid={valid_i} data={data_i})"
            );
        }
        trace.push((ready_o, peeked));
    }
    trace
}

fn run_fresh<F: FnOnce(&mut Sim) -> Handles>(setup: F, stim: &[Stim]) -> Vec<Obs> {
    let mut sim = Sim::new();
    let h = setup(&mut sim);
    sim.elaborate().expect("elaborate");
    run(&mut sim, &h, stim)
}

// ============================ golden model ============================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    /// StreamRegister / PipeValid / Buffer default / Delay(1):
    /// cap 1, latency 1, ready = !valid_o || ready_i.
    Pipe,
    /// FallThrough / PipeReady: cap 1 skid, latency 0 bypass,
    /// ready = !occupied (state only).
    Skid,
    /// Spill / BufferValidReady: cap 2, latency 1,
    /// ready = occupancy < 2 (state only).
    Spill,
    /// Delay(N): N PipeValid stages.
    Delay(usize),
}

struct Model {
    kind: Kind,
    queue: VecDeque<u64>,
    stages: Vec<Option<u64>>,
}

impl Model {
    fn new(kind: Kind) -> Self {
        let stages = match kind {
            Kind::Delay(n) => vec![None; n],
            _ => Vec::new(),
        };
        Model {
            kind,
            queue: VecDeque::new(),
            stages,
        }
    }

    fn step(&mut self, (valid_i, ready_i, data_i): Stim) -> Obs {
        match self.kind {
            Kind::Pipe => {
                let valid_o = !self.queue.is_empty();
                let ready_o = !valid_o || ready_i;
                let obs = (ready_o, self.queue.front().copied());
                if valid_o && ready_i {
                    self.queue.pop_front();
                }
                if valid_i && ready_o {
                    self.queue.push_back(data_i);
                }
                obs
            }
            Kind::Skid => {
                let occupied = !self.queue.is_empty();
                let ready_o = !occupied;
                let head = if occupied {
                    self.queue.front().copied()
                } else if valid_i {
                    Some(data_i)
                } else {
                    None
                };
                if occupied {
                    if ready_i {
                        self.queue.pop_front();
                    }
                } else if valid_i && !ready_i {
                    self.queue.push_back(data_i);
                }
                (ready_o, head)
            }
            Kind::Spill => {
                let ready_o = self.queue.len() < 2;
                let obs = (ready_o, self.queue.front().copied());
                if !self.queue.is_empty() && ready_i {
                    self.queue.pop_front();
                }
                if valid_i && ready_o {
                    self.queue.push_back(data_i);
                }
                obs
            }
            Kind::Delay(n) => {
                // Stage-chain equations: stage i accepts its input
                // iff stage i is empty or stage i+1 accepts.
                let mut stage_ready = vec![false; n + 1];
                stage_ready[n] = ready_i;
                for i in (0..n).rev() {
                    stage_ready[i] = self.stages[i].is_none() || stage_ready[i + 1];
                }
                let obs = (stage_ready[0], self.stages[n - 1]);
                let mut next = self.stages.clone();
                for i in 0..n {
                    if stage_ready[i] {
                        next[i] = if i == 0 {
                            if valid_i {
                                Some(data_i)
                            } else {
                                None
                            }
                        } else {
                            self.stages[i - 1]
                        };
                    }
                }
                self.stages = next;
                obs
            }
        }
    }
}

fn model_trace(kind: Kind, stim: &[Stim]) -> Vec<Obs> {
    let mut m = Model::new(kind);
    stim.iter().map(|&s| m.step(s)).collect()
}

// ============================ RTL replay fixture ============================
//
// Captured 2026-12-22 from the originals under Verilator 5.020
// (PULP SystemVerilog as-is, assertions off; LiteX via Migen
// Verilog generation), one shared 70-cycle stimulus, sampled
// before each clock edge after reset. Encoding: STIM entries
// are "valid_i,ready_i,data_i"; EXPECTED entries are
// "ready_o,data_o" with "-" for data_o when valid_o = 0
// (masked). See src/elastic.rs header for revisions and setup.

const STIM: &str = concat!(
    "1,0,16;1,0,17;1,0,18;1,1,19;1,1,20;1,0,21;0,0,22;0,1,23;1,1,24;0,1,25;1,0,26;1,1,27;1,1,28;1,1,2",
    "9;0,0,30;0,1,31;1,1,32;1,1,33;1,0,34;1,0,35;1,0,36;0,0,37;1,1,38;1,0,39;1,1,40;1,0,41;1,0,42;0,0",
    ",43;0,1,44;0,0,45;0,1,46;1,0,47;1,1,48;1,0,49;0,0,50;1,1,51;0,1,52;0,1,53;1,0,54;1,1,55;1,0,56;1",
    ",1,57;0,1,58;1,0,59;0,0,60;0,1,61;1,0,62;0,0,63;1,1,64;1,0,65;1,0,66;1,1,67;1,1,68;1,0,69;0,1,70",
    ";0,0,71;1,0,72;1,0,73;1,1,74;1,1,75;1,1,76;0,0,77;1,1,78;1,0,79;0,1,80;0,1,81;0,1,82;0,1,83;0,1,",
    "84;0,1,85"
);
const EXPECTED_SPILL: &str = concat!(
    "1,-;1,16;0,16;0,16;1,17;1,20;0,20;0,20;1,21;1,24;1,-;1,26;1,27;1,28;1,29;1,29;1,-;1,32;1,33;0,33",
    ";0,33;0,33;0,33;1,34;0,34;1,39;0,39;0,39;0,39;1,41;1,41;1,-;1,47;1,48;0,48;0,48;1,49;1,-;1,-;1,5",
    "4;1,55;0,55;1,56;1,-;1,59;1,59;1,-;1,62;1,62;1,64;0,64;0,64;1,65;1,68;0,68;1,69;1,69;0,69;0,69;1",
    ",72;1,75;1,76;1,76;1,78;0,78;1,79;1,-;1,-;1,-;1,-"
);
const EXPECTED_STREAM: &str = concat!(
    "1,-;0,16;0,16;1,16;1,19;0,20;0,20;1,20;1,-;1,24;1,-;1,26;1,27;1,28;0,29;1,29;1,-;1,32;0,33;0,33;",
    "0,33;0,33;1,33;0,38;1,38;0,40;0,40;0,40;1,40;1,-;1,-;1,-;1,47;0,48;0,48;1,48;1,51;1,-;1,-;1,54;0",
    ",55;1,55;1,57;1,-;0,59;1,59;1,-;0,62;1,62;0,64;0,64;1,64;1,67;0,68;1,68;1,-;1,-;0,72;1,72;1,74;1",
    ",75;0,76;1,76;0,78;1,78;1,-;1,-;1,-;1,-;1,-"
);
const EXPECTED_FALL: &str = concat!(
    "1,16;0,16;0,16;0,16;1,20;1,21;0,21;0,21;1,24;1,-;1,26;0,26;1,28;1,29;1,-;1,-;1,32;1,33;1,34;0,34",
    ";0,34;0,34;0,34;1,39;0,39;1,41;0,41;0,41;0,41;1,-;1,-;1,47;0,47;1,49;0,49;0,49;1,-;1,-;1,54;0,54",
    ";1,56;0,56;1,-;1,59;0,59;0,59;1,62;0,62;0,62;1,65;0,65;0,65;1,68;1,69;0,69;1,-;1,72;0,72;0,72;1,",
    "75;1,76;1,-;1,78;1,79;0,79;1,-;1,-;1,-;1,-;1,-"
);
const EXPECTED_PIPE_VALID: &str = concat!(
    "1,-;0,16;0,16;1,16;1,19;0,20;0,20;1,20;1,-;1,24;1,-;1,26;1,27;1,28;0,29;1,29;1,-;1,32;0,33;0,33;",
    "0,33;0,33;1,33;0,38;1,38;0,40;0,40;0,40;1,40;1,-;1,-;1,-;1,47;0,48;0,48;1,48;1,51;1,-;1,-;1,54;0",
    ",55;1,55;1,57;1,-;0,59;1,59;1,-;0,62;1,62;0,64;0,64;1,64;1,67;0,68;1,68;1,-;1,-;0,72;1,72;1,74;1",
    ",75;0,76;1,76;0,78;1,78;1,-;1,-;1,-;1,-;1,-"
);
const EXPECTED_PIPE_READY: &str = concat!(
    "1,16;0,16;0,16;0,16;1,20;1,21;0,21;0,21;1,24;1,-;1,26;0,26;1,28;1,29;1,-;1,-;1,32;1,33;1,34;0,34",
    ";0,34;0,34;0,34;1,39;0,39;1,41;0,41;0,41;0,41;1,-;1,-;1,47;0,47;1,49;0,49;0,49;1,-;1,-;1,54;0,54",
    ";1,56;0,56;1,-;1,59;0,59;0,59;1,62;0,62;0,62;1,65;0,65;0,65;1,68;1,69;0,69;1,-;1,72;0,72;0,72;1,",
    "75;1,76;1,-;1,78;1,79;0,79;1,-;1,-;1,-;1,-;1,-"
);
const EXPECTED_BUFFER_V: &str = concat!(
    "1,-;0,16;0,16;1,16;1,19;0,20;0,20;1,20;1,-;1,24;1,-;1,26;1,27;1,28;0,29;1,29;1,-;1,32;0,33;0,33;",
    "0,33;0,33;1,33;0,38;1,38;0,40;0,40;0,40;1,40;1,-;1,-;1,-;1,47;0,48;0,48;1,48;1,51;1,-;1,-;1,54;0",
    ",55;1,55;1,57;1,-;0,59;1,59;1,-;0,62;1,62;0,64;0,64;1,64;1,67;0,68;1,68;1,-;1,-;0,72;1,72;1,74;1",
    ",75;0,76;1,76;0,78;1,78;1,-;1,-;1,-;1,-;1,-"
);
const EXPECTED_BUFFER_VR: &str = concat!(
    "1,-;1,16;0,16;0,16;1,17;1,20;0,20;0,20;1,21;1,24;1,-;1,26;1,27;1,28;1,29;1,29;1,-;1,32;1,33;0,33",
    ";0,33;0,33;0,33;1,34;0,34;1,39;0,39;0,39;0,39;1,41;1,41;1,-;1,47;1,48;0,48;0,48;1,49;1,-;1,-;1,5",
    "4;1,55;0,55;1,56;1,-;1,59;1,59;1,-;1,62;1,62;1,64;0,64;0,64;1,65;1,68;0,68;1,69;1,69;0,69;0,69;1",
    ",72;1,75;1,76;1,76;1,78;0,78;1,79;1,-;1,-;1,-;1,-"
);
const EXPECTED_DELAY1: &str = concat!(
    "1,-;0,16;0,16;1,16;1,19;0,20;0,20;1,20;1,-;1,24;1,-;1,26;1,27;1,28;0,29;1,29;1,-;1,32;0,33;0,33;",
    "0,33;0,33;1,33;0,38;1,38;0,40;0,40;0,40;1,40;1,-;1,-;1,-;1,47;0,48;0,48;1,48;1,51;1,-;1,-;1,54;0",
    ",55;1,55;1,57;1,-;0,59;1,59;1,-;0,62;1,62;0,64;0,64;1,64;1,67;0,68;1,68;1,-;1,-;0,72;1,72;1,74;1",
    ",75;0,76;1,76;0,78;1,78;1,-;1,-;1,-;1,-;1,-"
);
const EXPECTED_DELAY3: &str = concat!(
    "1,-;1,-;1,-;1,16;1,17;0,18;0,18;1,18;1,19;1,20;1,-;1,24;1,-;1,26;0,27;1,27;1,28;1,29;1,-;0,32;0,",
    "32;0,32;1,32;0,33;1,33;0,34;0,34;0,34;1,34;1,38;1,38;1,40;1,40;1,-;0,47;1,47;1,48;1,49;1,51;1,51",
    ";1,-;1,54;1,55;1,56;0,56;1,56;1,57;0,57;1,57;0,59;0,59;1,59;1,62;0,64;1,64;1,67;1,67;0,67;1,67;1",
    ",68;1,72;0,74;1,74;0,75;1,75;1,76;1,78;1,-;1,-;1,-"
);

fn parse_stim(s: &str) -> Vec<Stim> {
    s.split(';')
        .map(|e| {
            let mut it = e.split(',');
            let v = it.next().unwrap() == "1";
            let r = it.next().unwrap() == "1";
            let d: u64 = it.next().unwrap().parse().unwrap();
            (v, r, d)
        })
        .collect()
}

fn parse_expected(s: &str) -> Vec<Obs> {
    s.split(';')
        .map(|e| {
            let mut it = e.split(',');
            let ready = it.next().unwrap() == "1";
            let data = match it.next().unwrap() {
                "-" => None,
                d => Some(d.parse().unwrap()),
            };
            (ready, data)
        })
        .collect()
}

#[test]
fn rtl_replay_fixture() {
    let stim = parse_stim(STIM);
    assert_eq!(stim.len(), 70);
    let cases: Vec<(&str, Vec<Obs>, Vec<Obs>)> = vec![
        (
            "SpillRegisterCL vs cc_spill_register",
            run_fresh(|sim| handles_for!(sim, SpillRegisterCL<u64>), &stim),
            parse_expected(EXPECTED_SPILL),
        ),
        (
            "StreamRegisterCL vs cc_stream_register",
            run_fresh(|sim| handles_for!(sim, StreamRegisterCL<u64>), &stim),
            parse_expected(EXPECTED_STREAM),
        ),
        (
            "FallThroughRegisterCL vs cc_fall_through_register",
            run_fresh(|sim| handles_for!(sim, FallThroughRegisterCL<u64>), &stim),
            parse_expected(EXPECTED_FALL),
        ),
        (
            "PipeValidCL vs LiteX PipeValid",
            run_fresh(|sim| handles_for!(sim, PipeValidCL<u64>), &stim),
            parse_expected(EXPECTED_PIPE_VALID),
        ),
        (
            "PipeReadyCL vs LiteX PipeReady",
            run_fresh(|sim| handles_for!(sim, PipeReadyCL<u64>), &stim),
            parse_expected(EXPECTED_PIPE_READY),
        ),
        (
            "BufferCL vs LiteX Buffer(pipe_valid=true, pipe_ready=false)",
            run_fresh(|sim| handles_for!(sim, BufferCL<u64>), &stim),
            parse_expected(EXPECTED_BUFFER_V),
        ),
        (
            "BufferValidReadyCL vs LiteX Buffer(pipe_valid=true, pipe_ready=true)",
            run_fresh(buffer_vr_handles, &stim),
            parse_expected(EXPECTED_BUFFER_VR),
        ),
        (
            "PipeValidCL vs LiteX Delay(1)",
            run_fresh(|sim| handles_for!(sim, PipeValidCL<u64>), &stim),
            parse_expected(EXPECTED_DELAY1),
        ),
        (
            "DelayCL<3> vs LiteX Delay(3)",
            run_fresh(|sim| handles_for!(sim, DelayCL<u64, 3>), &stim),
            parse_expected(EXPECTED_DELAY3),
        ),
    ];
    for (name, got, expected) in cases {
        assert_eq!(got.len(), expected.len(), "{name}: trace length");
        for (cycle, (g, e)) in got.iter().zip(expected.iter()).enumerate() {
            assert_eq!(
                g, e,
                "{name}: cycle {cycle} stim {:?} (ready_o, valid_o/data_o)",
                stim[cycle]
            );
        }
    }
}

// ============================ randomized vs golden model ============================

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 33
    }
    fn chance(&mut self, pct: u64) -> bool {
        self.next() % 100 < pct
    }
}

fn random_stim(seed: u64, cycles: usize, valid_pct: u64, ready_pct: u64) -> Vec<Stim> {
    let mut rng = Lcg(seed);
    let mut stim: Vec<Stim> = (0..cycles)
        .map(|i| {
            (
                rng.chance(valid_pct),
                rng.chance(ready_pct),
                1000 + i as u64,
            )
        })
        .collect();
    // Drain tail so held beats are observed leaving.
    stim.extend((0..8).map(|i| (false, true, 9000 + i)));
    stim
}

#[test]
fn randomized_vs_golden_model() {
    // (name, kind, runner) — runner takes stimulus, returns trace.
    type Runner = fn(&[Stim]) -> Vec<Obs>;
    let cases: Vec<(&str, Kind, Runner)> = vec![
        ("SpillRegisterCL", Kind::Spill, |s| {
            run_fresh(|sim| handles_for!(sim, SpillRegisterCL<u64>), s)
        }),
        ("StreamRegisterCL", Kind::Pipe, |s| {
            run_fresh(|sim| handles_for!(sim, StreamRegisterCL<u64>), s)
        }),
        ("FallThroughRegisterCL", Kind::Skid, |s| {
            run_fresh(|sim| handles_for!(sim, FallThroughRegisterCL<u64>), s)
        }),
        ("PipeValidCL", Kind::Pipe, |s| {
            run_fresh(|sim| handles_for!(sim, PipeValidCL<u64>), s)
        }),
        ("PipeReadyCL", Kind::Skid, |s| {
            run_fresh(|sim| handles_for!(sim, PipeReadyCL<u64>), s)
        }),
        ("BufferCL", Kind::Pipe, |s| {
            run_fresh(|sim| handles_for!(sim, BufferCL<u64>), s)
        }),
        ("BufferValidReadyCL", Kind::Spill, |s| {
            run_fresh(buffer_vr_handles, s)
        }),
        ("DelayCL<2>", Kind::Delay(2), |s| {
            run_fresh(|sim| handles_for!(sim, DelayCL<u64, 2>), s)
        }),
        ("DelayCL<3>", Kind::Delay(3), |s| {
            run_fresh(|sim| handles_for!(sim, DelayCL<u64, 3>), s)
        }),
        ("DelayCL<5>", Kind::Delay(5), |s| {
            run_fresh(|sim| handles_for!(sim, DelayCL<u64, 5>), s)
        }),
    ];
    for (name, kind, runner) in cases {
        for (seed, valid_pct, ready_pct) in [
            (1u64, 70u64, 50u64),
            (42, 95, 20),
            (7, 30, 90),
            (12345, 85, 85),
        ] {
            let stim = random_stim(seed, 400, valid_pct, ready_pct);
            let got = runner(&stim);
            let expected = model_trace(kind, &stim);
            for (cycle, (g, e)) in got.iter().zip(expected.iter()).enumerate() {
                assert_eq!(
                    g, e,
                    "{name} seed {seed} cycle {cycle} stim {:?}",
                    stim[cycle]
                );
            }
        }
    }
}

// ============================ directed contracts ============================

#[test]
fn pipe_latency1_refill_ready() {
    // StreamRegister/PipeValid: enq cycle 0 -> valid cycle 1;
    // full + drain + enq same cycle accepts (refill), so a
    // continuous stream has no bubble. Full + stall rejects.
    let stim = vec![
        (true, false, 10), // accept, not yet valid
        (true, false, 11), // full, stall: reject, valid=10
        (true, true, 12),  // drain 10 + refill accept 12
        (false, true, 0),  // valid=12, drain
        (false, true, 0),  // empty
    ];
    let expected = vec![
        (true, None),
        (false, Some(10)),
        (true, Some(10)),
        (true, Some(12)),
        (true, None),
    ];
    assert_eq!(
        run_fresh(|sim| handles_for!(sim, StreamRegisterCL<u64>), &stim),
        expected
    );
    assert_eq!(
        run_fresh(|sim| handles_for!(sim, PipeValidCL<u64>), &stim),
        expected
    );
}

#[test]
fn skid_latency0_state_only_ready() {
    // FallThrough/PipeReady: empty bypasses same cycle; a
    // stalled beat is stored; full + drain + enq rejects
    // (ready is state-only, no refill).
    let stim = vec![
        (true, true, 10),  // bypass: valid=10 same cycle, taken
        (true, false, 11), // bypass valid=11, stall -> stored
        (true, true, 12),  // stored 11 drains; 12 rejected
        (true, true, 12),  // retry: bypass 12
        (false, true, 0),  // empty
    ];
    let expected = vec![
        (true, Some(10)),
        (true, Some(11)),
        (false, Some(11)),
        (true, Some(12)),
        (true, None),
    ];
    assert_eq!(
        run_fresh(|sim| handles_for!(sim, FallThroughRegisterCL<u64>), &stim),
        expected
    );
    assert_eq!(
        run_fresh(|sim| handles_for!(sim, PipeReadyCL<u64>), &stim),
        expected
    );
}

#[test]
fn spill_capacity2_no_refill() {
    // Spill/BufferValidReady: latency 1, two beats buffered
    // under stall, third rejected even in the drain cycle.
    let stim = vec![
        (true, false, 10), // accept
        (true, false, 11), // accept (2nd), valid=10
        (true, false, 12), // full: reject
        (true, true, 12),  // drain 10; still full at ready eval: reject
        (true, true, 12),  // accept 12, valid=11 drains
        (false, true, 0),  // valid=12 drains
        (false, true, 0),  // empty
    ];
    let expected = vec![
        (true, None),
        (true, Some(10)),
        (false, Some(10)),
        (false, Some(10)),
        (true, Some(11)),
        (true, Some(12)),
        (true, None),
    ];
    assert_eq!(
        run_fresh(|sim| handles_for!(sim, SpillRegisterCL<u64>), &stim),
        expected
    );
    assert_eq!(run_fresh(buffer_vr_handles, &stim), expected);
}

#[test]
fn delay3_latency_capacity_stall() {
    // Delay<3>: first beat valid exactly 3 cycles after enq;
    // capacity 3 under stall; ready returns when a stage frees.
    let stim = vec![
        (true, false, 10),
        (true, false, 11),
        (true, false, 12), // 3 in flight, none valid yet
        (true, false, 13), // full, stall: reject; valid=10
        (true, true, 13),  // drain 10, refill chain accepts 13
        (false, true, 0),  // 11
        (false, true, 0),  // 12
        (false, true, 0),  // 13
        (false, true, 0),  // empty
    ];
    let expected = vec![
        (true, None),
        (true, None),
        (true, None),
        (false, Some(10)),
        (true, Some(10)),
        (true, Some(11)),
        (true, Some(12)),
        (true, Some(13)),
        (true, None),
    ];
    assert_eq!(
        run_fresh(|sim| handles_for!(sim, DelayCL<u64, 3>), &stim),
        expected
    );
}

#[test]
fn reset_clears_occupancy() {
    let stim = vec![(true, false, 10), (true, false, 11)];
    let mut sim = Sim::new();
    let h = handles_for!(&mut sim, SpillRegisterCL<u64>);
    sim.elaborate().expect("elaborate");
    let trace = run(&mut sim, &h, &stim);
    assert_eq!(trace, vec![(true, None), (true, Some(10))]);
    sim.tick_reset();
    let trace = run(
        &mut sim,
        &h,
        &[(false, true, 0), (true, true, 20), (false, true, 0)],
    );
    assert_eq!(trace, vec![(true, None), (true, None), (true, Some(20))]);
}

#[test]
fn sched_seed_invariant() {
    let stim = random_stim(99, 200, 75, 45);
    let run_seed = |seed: Option<u64>| -> Vec<Obs> {
        let mut sim = Sim::new();
        if let Some(s) = seed {
            sim.set_sched_seed(s);
        }
        let h = handles_for!(&mut sim, DelayCL<u64, 3>);
        sim.elaborate().expect("elaborate");
        run(&mut sim, &h, &stim)
    };
    assert_eq!(run_seed(None), run_seed(Some(42)));
    assert_eq!(run_seed(None), run_seed(Some(7)));
}

// ============================ PULP fork / static join ============================

fn run_stream_fork<const N: usize>(stim: &[(bool, [bool; N])]) -> Vec<StreamForkSignals<N>> {
    let mut sim = Sim::new();
    let dut = sim.add(StreamForkCL::<N>::construct());
    let mut step = Caller::unbound();
    bind(&mut step, &dut, StreamForkCL::<N>::step_ref());
    sim.declare_external(&step);
    sim.elaborate().expect("elaborate StreamForkCL");

    stim.iter()
        .map(|&(valid_i, ready_i)| {
            let mut observed = None;
            sim.tick_with(|| observed = step.try_call((valid_i, ready_i)));
            observed.expect("StreamForkCL step accepted")
        })
        .collect()
}

fn run_stream_join<const N: usize>(stim: &[([bool; N], bool)]) -> Vec<StreamJoinSignals<N>> {
    let mut sim = Sim::new();
    let dut = sim.add(StreamJoinCL::<N>::construct());
    let mut step = Caller::unbound();
    bind(&mut step, &dut, StreamJoinCL::<N>::step_ref());
    sim.declare_external(&step);
    sim.elaborate().expect("elaborate StreamJoinCL");

    stim.iter()
        .map(|&(valid_i, ready_i)| {
            let mut observed = None;
            sim.tick_with(|| observed = step.try_call((valid_i, ready_i)));
            observed.expect("StreamJoinCL step accepted")
        })
        .collect()
}

fn stream_fork_golden<const N: usize>(
    served: &mut [bool; N],
    valid_i: bool,
    ready_i: [bool; N],
) -> StreamForkSignals<N> {
    let valid_o = std::array::from_fn(|i| valid_i && !served[i]);
    let ready_o = valid_i && (0..N).all(|i| served[i] || ready_i[i]);

    if ready_o {
        *served = [false; N];
    } else if valid_i {
        for i in 0..N {
            if !served[i] && ready_i[i] {
                served[i] = true;
            }
        }
    }

    StreamForkSignals { ready_o, valid_o }
}

fn stream_join_golden<const N: usize>(valid_i: [bool; N], ready_i: bool) -> StreamJoinSignals<N> {
    let oup_valid_o = valid_i.into_iter().all(|v| v);
    let inp_ready_o = [oup_valid_o && ready_i; N];
    StreamJoinSignals {
        inp_ready_o,
        oup_valid_o,
    }
}

#[test]
fn stream_fork_directed_and_randomized_vs_golden() {
    let mut stim = vec![
        (false, [true; 3]),
        (true, [false, true, true]),
        (true, [true, false, true]),
        (true, [false, false, true]),
        (true, [true; 3]),
        (true, [true; 3]),
    ];
    let mut rng = Lcg(0x5eed_f04c);
    // Keep valid asserted throughout the random segment, as a source
    // must hold valid until the fork accepts the outstanding beat.
    stim.extend((0..600).map(|_| (true, [rng.chance(50), rng.chance(50), rng.chance(50)])));

    let got = run_stream_fork(&stim);
    let mut served = [false; 3];
    for (cycle, &(valid_i, ready_i)) in stim.iter().enumerate() {
        let expected = stream_fork_golden(&mut served, valid_i, ready_i);
        assert_eq!(
            got[cycle], expected,
            "fork cycle {cycle}, input {valid_i:?}/{ready_i:?}"
        );
    }

    let single = run_stream_fork::<1>(&[(false, [true]), (true, [false]), (true, [true])]);
    assert_eq!(
        single,
        vec![
            StreamForkSignals {
                ready_o: false,
                valid_o: [false]
            },
            StreamForkSignals {
                ready_o: false,
                valid_o: [true]
            },
            StreamForkSignals {
                ready_o: true,
                valid_o: [true]
            },
        ]
    );
}

#[test]
fn stream_join_directed_and_randomized_vs_golden() {
    let mut stim = Vec::new();
    for mask in 0..(1u8 << 3) {
        let valid_i = std::array::from_fn(|i| (mask & (1 << i)) != 0);
        stim.push((valid_i, false));
        stim.push((valid_i, true));
    }
    let mut rng = Lcg(0x51a7_10a1);
    stim.extend((0..800).map(|_| {
        (
            [rng.chance(50), rng.chance(50), rng.chance(50)],
            rng.chance(50),
        )
    }));

    let got = run_stream_join(&stim);
    for (cycle, &(valid_i, ready_i)) in stim.iter().enumerate() {
        assert_eq!(
            got[cycle],
            stream_join_golden(valid_i, ready_i),
            "join cycle {cycle}, input {valid_i:?}/{ready_i:?}"
        );
    }
}
