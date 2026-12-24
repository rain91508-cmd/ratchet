//! Tier 3 spike differential gate (trace generation leg).
//!
//! Drives BypassQueueCL in the Rust simulator and the
//! formal encoder transition system on identical attempt
//! traces, asserts they agree every cycle (acceptance,
//! returns, boundary count/head/tail/pending/ghost), and
//! writes the trace to `formal-lean/traces/bypass_queue.txt`
//! for replay through the Lean semantics slice
//! (`formal-lean/Differential.lean`). The Lean leg is run
//! by `formal-lean/check.sh` (skip-with-lines when the
//! Lean toolchain is absent); this test is the
//! simulator/encoder leg and trace producer, and runs in
//! the normal suite with no solver/tool requirement.

use ratchet::{bind, Caller, Sim};
use ratchet_formal::{encode, EncodeConfig};
use ratchet_stdlib::BypassQueueCL;
use std::collections::BTreeMap;
use std::fmt::Write as _;

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 33
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// One attempt cycle: (enq attempt+value, deq, peek).
type Attempt = (Option<u64>, bool, bool);

fn run<const N: usize>(
    trace: &mut String,
    trials: &[Vec<Attempt>],
) -> usize {
    let src = include_str!("../../ratchet-stdlib/src/lib.rs");
    let enc = encode(
        &[src],
        &EncodeConfig::new("BypassQueueCL")
            .type_param("T", "u64")
            .const_param("N", N as i64),
    )
    .expect("encode BypassQueueCL");
    let ts = &enc.ts;
    let mut cycles = 0usize;
    for attempts in trials {
        writeln!(trace, "reset {N}").unwrap();
        let mut sim = Sim::new();
        let q = sim.add(BypassQueueCL::<u64, N>::construct());
        let mut enq = Caller::unbound();
        let mut deq = Caller::unbound();
        let mut peek = Caller::unbound();
        bind(&mut enq, &q, BypassQueueCL::enq_ref());
        bind(&mut deq, &q, BypassQueueCL::deq_ref());
        bind(&mut peek, &q, BypassQueueCL::peek_ref());
        sim.declare_external(&enq);
        sim.declare_external(&deq);
        sim.declare_external(&peek);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for &(enq_att, deq_att, peek_att) in attempts {
            let val = enq_att.unwrap_or(0);
            let mut got = (false, None, None);
            sim.tick_with(|| {
                if enq_att.is_some() {
                    got.0 = enq.try_call(val).is_some();
                }
                if deq_att {
                    got.1 = deq.try_call(());
                }
                if peek_att {
                    got.2 = peek.try_call(());
                }
            });
            let mut inputs = BTreeMap::new();
            inputs.insert("enq_called".into(), got.0 as u128);
            inputs.insert("enq_arg0".into(), val as u128);
            inputs.insert("deq_called".into(), got.1.is_some() as u128);
            inputs.insert("peek_called".into(), got.2.is_some() as u128);
            let (next, outputs, _leaves) =
                ts.step_concrete(&state, &inputs);
            if let Some(v) = got.1 {
                assert_eq!(outputs["deq_ret"], v as u128, "deq return");
            }
            if let Some(v) = got.2 {
                assert_eq!(outputs["peek_ret"], v as u128, "peek return");
            }
            let b = q.borrow();
            assert_eq!(next["count"], b.count as u128, "count");
            assert_eq!(next["head"], b.head as u128, "head");
            assert_eq!(next["tail"], b.tail as u128, "tail");
            assert_eq!(
                next["push_req.valid"],
                b.push_req.valid() as u128,
                "push valid"
            );
            assert_eq!(
                next["pop_req.valid"],
                b.pop_req.valid() as u128,
                "pop valid"
            );
            assert_eq!(
                next["bypassed.valid"],
                b.bypassed.valid() as u128,
                "bypassed valid"
            );
            assert_eq!(next["hist"] as i64, b.hist, "ghost hist");
            writeln!(
                trace,
                "cycle {} {} {} {} {} {} {} {} {} {} {} {} {} {}",
                enq_att.is_some() as u8,
                val,
                deq_att as u8,
                peek_att as u8,
                got.0 as u8,
                got.1.map(|v| v as i64).unwrap_or(-1),
                got.2.map(|v| v as i64).unwrap_or(-1),
                b.count,
                b.head,
                b.tail,
                b.push_req.valid() as u8,
                b.pop_req.valid() as u8,
                b.bypassed.valid() as u8,
                b.hist,
            )
            .unwrap();
            drop(b);
            state = next;
            cycles += 1;
        }
    }
    cycles
}

fn random_trials(
    rng: &mut Lcg,
    trials: usize,
    cycles: usize,
) -> Vec<Vec<Attempt>> {
    (0..trials)
        .map(|_| {
            (0..cycles)
                .map(|_| {
                    let enq = if rng.below(2) == 0 {
                        Some(rng.below(1000))
                    } else {
                        None
                    };
                    (enq, rng.below(2) == 0, rng.below(3) == 0)
                })
                .collect()
        })
        .collect()
}

#[test]
fn tier3_bypass_queue_trace() {
    let mut trace = String::new();
    let mut rng = Lcg(0x5eed);
    // Directed prefix: bypass, fill, drain, peek-after-deq.
    let directed: Vec<Attempt> = vec![
        (Some(10), false, false),
        (None, false, false),
        (Some(20), true, false),
        (None, true, false),
        (Some(30), true, true),
        (None, false, true),
        (Some(40), false, true),
        (Some(50), false, false),
        (Some(60), false, false),
        (None, true, true),
        (None, true, false),
        (None, true, false),
        (None, true, false),
    ];
    let mut total = run::<2>(&mut trace, &[directed.clone()]);
    total += run::<2>(&mut trace, &random_trials(&mut rng, 200, 24));
    total += run::<4>(&mut trace, &[directed]);
    total += run::<4>(&mut trace, &random_trials(&mut rng, 200, 24));
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../formal-lean/traces/bypass_queue.txt"
    );
    std::fs::create_dir_all(
        std::path::Path::new(path).parent().unwrap(),
    )
    .expect("create trace dir");
    std::fs::write(path, &trace).expect("write trace");
    println!(
        "tier3 differential trace: {total} cycles \
         (simulator = encoder), written to {path}"
    );
}
