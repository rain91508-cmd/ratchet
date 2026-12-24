//! Tier 3 step 2 differential gate (trace generation leg):
//! general CL semantics instantiations CcFifoCL (batch),
//! ArbiterCL (family), TopCL (hierarchy).
//!
//! Drives the Rust simulator and the formal encoder on
//! identical attempt traces, asserts agreement every cycle
//! (acceptance, returns, boundary state), and writes traces
//! to `formal-lean/traces/{cc_fifo,arbiter,top}.txt` for
//! replay through the Lean semantics
//! (`formal-lean/SemDifferential.lean`, run by
//! `formal-lean/check.sh`, skip-with-lines without Lean).
//!
//! Named encoder-leg limits: ArbiterCL corpus encoding is
//! fixed-priority with downstream readiness as environment
//! inputs (round-robin trials are simulator = Lean only);
//! TopCL corpus encoding is base=0/limit=16 (other
//! base/limit trials are simulator = Lean only). Trace
//! reset lines carry the flags; the Lean replay checks all
//! trials regardless.

use ratchet::{bind, Caller, Sim};
use ratchet_formal::corpus::*;
use ratchet_formal::{encode, EncodeConfig};
use ratchet_stdlib::fifo_flagship::CcFifoCL;
use ratchet_stdlib::{ArbPolicy, ArbiterCL, SinkCL, TopCL};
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
    fn coin(&mut self, d: u64) -> bool {
        self.below(d) == 0
    }
}

fn write_trace(name: &str, trace: &str, cycles: usize) {
    let path = format!(
        "{}/../../formal-lean/traces/{name}.txt",
        env!("CARGO_MANIFEST_DIR")
    );
    std::fs::create_dir_all(std::path::Path::new(&path).parent().unwrap())
        .expect("create trace dir");
    std::fs::write(&path, trace).expect("write trace");
    println!("tier3 semantics {name}: {cycles} cycles (simulator = encoder), written to {path}");
}

// ---------------- CcFifoCL (batch) ----------------

#[derive(Clone, Copy, Default)]
struct CcAttempt {
    enq: Option<u64>,
    deq: bool,
    peek: bool,
    flush: bool,
    clr: bool,
    empty: bool,
    full: bool,
    usage: bool,
}

fn cc_run<const DEPTH: usize>(
    trace: &mut String,
    trials: &[Vec<CcAttempt>],
) -> usize {
    let enc = encode(
        &stdlib_sources("fifo_flagship"),
        &EncodeConfig::new("CcFifoCL")
            .type_param("T", "u64")
            .const_param("DEPTH", DEPTH as i64),
    )
    .expect("encode CcFifoCL");
    let ts = &enc.ts;
    let mut cycles = 0usize;
    for attempts in trials {
        writeln!(trace, "reset {DEPTH}").unwrap();
        let mut sim = Sim::new();
        let q = sim.add(CcFifoCL::<u64, DEPTH>::construct());
        let mut enq = Caller::unbound();
        let mut deq = Caller::unbound();
        let mut peek = Caller::unbound();
        let mut flush = Caller::unbound();
        let mut clr = Caller::unbound();
        let mut empty = Caller::unbound();
        let mut full = Caller::unbound();
        let mut usage = Caller::unbound();
        bind(&mut enq, &q, CcFifoCL::enq_ref());
        bind(&mut deq, &q, CcFifoCL::deq_ref());
        bind(&mut peek, &q, CcFifoCL::peek_ref());
        bind(&mut flush, &q, CcFifoCL::flush_ref());
        bind(&mut clr, &q, CcFifoCL::clr_ref());
        bind(&mut empty, &q, CcFifoCL::empty_ref());
        bind(&mut full, &q, CcFifoCL::full_ref());
        bind(&mut usage, &q, CcFifoCL::usage_ref());
        let ei = sim.declare_external(&enq);
        let di = sim.declare_external(&deq);
        let pi = sim.declare_external(&peek);
        let fi = sim.declare_external(&flush);
        let ci = sim.declare_external(&clr);
        let emi = sim.declare_external(&empty);
        let fui = sim.declare_external(&full);
        let ui = sim.declare_external(&usage);
        sim.elaborate().expect("elaborate CcFifo");
        let mut state = ts.initial_state();
        for a in attempts {
            let val = a.enq.unwrap_or(0);
            let mut got = (false, None, None, false, false, None, None, None);
            {
                let mut ep = || {
                    if a.enq.is_some() {
                        got.0 = enq.try_call(val).is_some();
                    }
                };
                let mut dp = || {
                    if a.deq {
                        got.1 = deq.try_call(());
                    }
                };
                let mut pp = || {
                    if a.peek {
                        got.2 = peek.try_call(());
                    }
                };
                let mut fp = || {
                    if a.flush {
                        got.3 = flush.try_call(()).is_some();
                    }
                };
                let mut cp = || {
                    if a.clr {
                        got.4 = clr.try_call(()).is_some();
                    }
                };
                let mut emp = || {
                    if a.empty {
                        got.5 = empty.try_call(());
                    }
                };
                let mut fup = || {
                    if a.full {
                        got.6 = full.try_call(());
                    }
                };
                let mut up = || {
                    if a.usage {
                        got.7 = usage.try_call(());
                    }
                };
                sim.tick_parts(&mut [
                    (ei, &mut ep),
                    (di, &mut dp),
                    (pi, &mut pp),
                    (fi, &mut fp),
                    (ci, &mut cp),
                    (emi, &mut emp),
                    (fui, &mut fup),
                    (ui, &mut up),
                ]);
            }
            let mut inputs = BTreeMap::new();
            for v in &ts.inputs {
                inputs.insert(v.name.clone(), 0u128);
            }
            inputs.insert("enq_called".into(), got.0 as u128);
            inputs.insert("enq_arg0".into(), val as u128);
            inputs.insert("deq_called".into(), got.1.is_some() as u128);
            inputs.insert("peek_called".into(), got.2.is_some() as u128);
            inputs.insert("flush_called".into(), got.3 as u128);
            inputs.insert("clr_called".into(), got.4 as u128);
            inputs.insert("empty_called".into(), got.5.is_some() as u128);
            inputs.insert("full_called".into(), got.6.is_some() as u128);
            inputs.insert("usage_called".into(), got.7.is_some() as u128);
            let (next, outputs, _) = ts.step_concrete(&state, &inputs);
            if let Some(v) = got.1 {
                assert_eq!(outputs["deq_ret"], v as u128, "cc deq ret");
            }
            if let Some(v) = got.2 {
                assert_eq!(outputs["peek_ret"], v as u128, "cc peek ret");
            }
            let b = q.borrow();
            assert_eq!(next["count"], b.count as u128, "cc count");
            assert_eq!(next["head"], b.head as u128, "cc head");
            assert_eq!(next["tail"], b.tail as u128, "cc tail");
            assert_eq!(next["push_batch.len"], b.push_batch.len() as u128, "cc batch len");
            if !b.push_batch.is_empty() {
                assert_eq!(next["push_batch.entry[0]"], b.push_batch[0] as u128, "cc batch entry");
            }
            assert_eq!(next["pop_req.valid"], b.pop_req.valid() as u128, "cc pop");
            assert_eq!(next["flush_req.valid"], b.flush_req.valid() as u128, "cc flush");
            assert_eq!(next["clr_req.valid"], b.clr_req.valid() as u128, "cc clr");
            writeln!(
                trace,
                "cycle {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {}",
                a.enq.is_some() as u8, val, a.deq as u8, a.peek as u8,
                a.flush as u8, a.clr as u8, a.empty as u8, a.full as u8,
                a.usage as u8, got.0 as u8,
                got.1.map(|v| v as i64).unwrap_or(-1),
                got.2.map(|v| v as i64).unwrap_or(-1),
                got.3 as u8, got.4 as u8,
                got.5.map(|v| v as i64).unwrap_or(-1),
                got.6.map(|v| v as i64).unwrap_or(-1),
                got.7.map(|v| v as i64).unwrap_or(-1),
                b.count, b.head, b.tail, b.push_batch.len(),
                if b.push_batch.is_empty() { -1 } else { b.push_batch[0] as i64 },
                b.pop_req.valid() as u8, b.flush_req.valid() as u8,
                b.clr_req.valid() as u8,
            )
            .unwrap();
            drop(b);
            state = next;
            cycles += 1;
        }
    }
    cycles
}

#[test]
fn tier3_cc_fifo_trace() {
    let mut trace = String::new();
    let mut rng = Lcg(0xccf1f0);
    let directed: Vec<CcAttempt> = [
        (Some(10), true, true, false, false),
        (None, true, true, false, false),
        (Some(20), false, false, false, false),
        (Some(30), true, false, true, false),
        (None, true, true, false, false),
        (Some(40), false, false, false, false),
        (Some(50), false, false, false, false),
        (Some(60), true, true, false, false),
        (None, true, false, false, true),
        (None, true, true, false, false),
        (Some(70), false, true, true, true),
        (None, false, true, false, false),
    ]
    .iter()
    .map(|&(enq, deq, peek, flush, clr)| CcAttempt {
        enq, deq, peek, flush, clr,
        empty: true, full: true, usage: true,
    })
    .collect();
    let random = |rng: &mut Lcg, trials: usize, cycles: usize| -> Vec<Vec<CcAttempt>> {
        (0..trials)
            .map(|_| {
                (0..cycles)
                    .map(|_| CcAttempt {
                        enq: if rng.coin(2) { Some(rng.below(1000)) } else { None },
                        deq: rng.coin(2),
                        peek: rng.coin(3),
                        flush: rng.coin(8),
                        clr: rng.coin(8),
                        empty: rng.coin(3),
                        full: rng.coin(3),
                        usage: rng.coin(3),
                    })
                    .collect()
            })
            .collect()
    };
    let mut total = cc_run::<2>(&mut trace, &[directed.clone()]);
    total += cc_run::<2>(&mut trace, &random(&mut rng, 100, 32));
    total += cc_run::<4>(&mut trace, &[directed]);
    total += cc_run::<4>(&mut trace, &random(&mut rng, 100, 32));
    write_trace("cc_fifo", &trace, total);
}

// ---------------- ArbiterCL (family) ----------------

fn arb_run(
    trace: &mut String,
    policy: ArbPolicy,
    encoder_leg: bool,
    trials: &[Vec<(bool, [Option<u64>; 4])>],
) -> usize {
    let enc = if encoder_leg {
        Some(
            encode(&stdlib_sources("lib"), &corpus_config("ArbiterCL"))
                .expect("encode ArbiterCL"),
        )
    } else {
        None
    };
    let mut cycles = 0usize;
    for attempts in trials {
        writeln!(
            trace,
            "reset 4 {} {}",
            matches!(policy, ArbPolicy::RoundRobin) as u8,
            encoder_leg as u8
        )
        .unwrap();
        let mut sim = Sim::new();
        let arb = sim.add(ArbiterCL::<u64, 4>::construct(policy));
        let sink = sim.add(SinkCL::construct());
        bind(&mut arb.borrow_mut().send, &sink, SinkCL::recv_ref());
        let mut recvs = Vec::new();
        for i in 0..4 {
            let mut c = Caller::unbound();
            bind(&mut c, &arb, ArbiterCL::recv_ref(i));
            sim.declare_external(&c);
            recvs.push(c);
        }
        sim.elaborate().expect("elaborate Arbiter");
        let mut state = enc.as_ref().map(|e| e.ts.initial_state());
        for (ready, atts) in attempts {
            sink.borrow_mut().ready = *ready;
            let mut got = [false; 4];
            sim.tick_with(|| {
                for i in 0..4 {
                    if let Some(v) = atts[i] {
                        got[i] = recvs[i].try_call(v).is_some();
                    }
                }
            });
            let a = arb.borrow();
            let s = sink.borrow();
            if let (Some(enc), Some(st)) = (&enc, &state) {
                let ts = &enc.ts;
                let mut inputs = BTreeMap::new();
                for v in &ts.inputs {
                    inputs.insert(v.name.clone(), 0u128);
                }
                for i in 0..4 {
                    inputs.insert(format!("recv_{i}_called"), got[i] as u128);
                    inputs.insert(
                        format!("recv_{i}_arg0"),
                        atts[i].unwrap_or(0) as u128,
                    );
                }
                // Downstream readiness environment: every
                // unrolled send site sees the same ready.
                for v in &ts.inputs {
                    if v.name.starts_with("send_site") {
                        inputs.insert(v.name.clone(), *ready as u128);
                    }
                }
                let (next, _outputs, _) = ts.step_concrete(st, &inputs);
                for i in 0..4 {
                    assert_eq!(next[&format!("req[{i}].valid")], a.req[i].valid() as u128, "arb req[{i}] valid");
                    assert_eq!(next[&format!("req[{i}].consumed")], a.req[i].consumed() as u128, "arb req[{i}] consumed");
                    if a.req[i].valid() {
                        assert_eq!(next[&format!("req[{i}].payload")], a.req[i].peek() as u128, "arb req[{i}] payload");
                    }
                }
                assert_eq!(next["rr_ptr"], a.rr_ptr as u128, "arb rr_ptr");
                assert_eq!(next["rr_ptr_next.valid"], a.rr_ptr_next.valid() as u128, "arb rr_next valid");
                if a.rr_ptr_next.valid() {
                    assert_eq!(next["rr_ptr_next.value"], a.rr_ptr_next.peek() as u128, "arb rr_next value");
                }
                state = Some(next);
            }
            let mut line = format!("cycle {}", *ready as u8);
            for i in 0..4 {
                line += &format!(" {}", atts[i].is_some() as u8);
            }
            for i in 0..4 {
                line += &format!(" {}", atts[i].unwrap_or(0));
            }
            for i in 0..4 {
                line += &format!(" {}", got[i] as u8);
            }
            for i in 0..4 {
                line += &format!(" {}", a.req[i].valid() as u8);
            }
            for i in 0..4 {
                line += &format!(" {}", a.req[i].consumed() as u8);
            }
            for i in 0..4 {
                line += &format!(
                    " {}",
                    if a.req[i].valid() { a.req[i].peek() as i64 } else { -1 }
                );
            }
            line += &format!(
                " {} {} {} {} {} {} {}",
                a.rr_ptr,
                a.rr_ptr_next.valid() as u8,
                if a.rr_ptr_next.valid() { a.rr_ptr_next.peek() as i64 } else { -1 },
                s.count,
                s.last,
                s.req.valid() as u8,
                if s.req.valid() { s.req.peek() as i64 } else { -1 },
            );
            writeln!(trace, "{line}").unwrap();
            cycles += 1;
        }
    }
    cycles
}

#[test]
fn tier3_arbiter_trace() {
    let mut trace = String::new();
    let mut rng = Lcg(0xa2b17e);
    let directed: Vec<(bool, [Option<u64>; 4])> = vec![
        (true, [Some(10), None, Some(20), None]),
        (true, [None, Some(11), Some(21), None]),
        (false, [None, None, None, Some(30)]),
        (true, [None, None, None, None]),
        (true, [Some(12), None, None, None]),
        (true, [None, None, None, None]),
        (true, [None, None, None, None]),
        (false, [Some(13), Some(14), Some(15), Some(16)]),
        (true, [None, None, None, None]),
        (true, [None, None, None, None]),
        (true, [None, None, None, None]),
        (true, [None, None, None, None]),
    ];
    let random = |rng: &mut Lcg, trials: usize, cycles: usize| {
        (0..trials)
            .map(|_| {
                (0..cycles)
                    .map(|_| {
                        (
                            !rng.coin(4),
                            [
                                if rng.coin(2) { Some(rng.below(1000)) } else { None },
                                if rng.coin(2) { Some(rng.below(1000)) } else { None },
                                if rng.coin(2) { Some(rng.below(1000)) } else { None },
                                if rng.coin(2) { Some(rng.below(1000)) } else { None },
                            ],
                        )
                    })
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>()
    };
    let mut total = arb_run(&mut trace, ArbPolicy::FixedPriority, true, &[directed.clone()]);
    total += arb_run(&mut trace, ArbPolicy::FixedPriority, true, &random(&mut rng, 100, 32));
    total += arb_run(&mut trace, ArbPolicy::RoundRobin, false, &[directed]);
    total += arb_run(&mut trace, ArbPolicy::RoundRobin, false, &random(&mut rng, 100, 32));
    write_trace("arbiter", &trace, total);
}

// ---------------- TopCL (hierarchy) ----------------

fn top_run(
    trace: &mut String,
    base: u64,
    limit: u64,
    encoder_leg: bool,
    trials: &[Vec<bool>],
) -> usize {
    let enc = if encoder_leg {
        Some(encode(&stdlib_sources("lib"), &corpus_config("TopCL")).expect("encode TopCL"))
    } else {
        None
    };
    let mut cycles = 0usize;
    for attempts in trials {
        writeln!(trace, "reset {base} {limit} {}", encoder_leg as u8).unwrap();
        let mut sim = Sim::new();
        let top = TopCL::construct(&mut sim, base, limit);
        let send = top.borrow().send.clone();
        let sid = sim.declare_external(&send);
        sim.elaborate().expect("elaborate Top");
        let mut state = enc.as_ref().map(|e| e.ts.initial_state());
        for &want in attempts {
            let mut got = None;
            {
                let mut part = || {
                    if want {
                        got = send.try_call(());
                    }
                };
                sim.tick_parts(&mut [(sid, &mut part)]);
            }
            let b = top.borrow();
            let src = b.source.borrow();
            let stg = b.stage.borrow();
            let q = b.queue.borrow();
            if let (Some(enc), Some(st)) = (&enc, &state) {
                let ts = &enc.ts;
                let mut inputs = BTreeMap::new();
                for v in &ts.inputs {
                    inputs.insert(v.name.clone(), 0u128);
                }
                inputs.insert("send_called".into(), got.is_some() as u128);
                let (next, outputs, _) = ts.step_concrete(st, &inputs);
                if let Some(v) = got {
                    assert_eq!(outputs["send_ret"], v as u128, "top send ret");
                }
                assert_eq!(next["source.cur"], src.cur as u128, "top cur");
                assert_eq!(next["source.cur_next.valid"], src.cur_next.valid() as u128, "top cur_next valid");
                if src.cur_next.valid() {
                    assert_eq!(next["source.cur_next.value"], src.cur_next.peek() as u128, "top cur_next value");
                }
                assert_eq!(next["stage.val"], stg.val as u128, "top val");
                assert_eq!(next["stage.req.valid"], stg.req.valid() as u128, "top req valid");
                assert_eq!(next["stage.req.consumed"], stg.req.consumed() as u128, "top req consumed");
                if stg.req.valid() {
                    assert_eq!(next["stage.req.payload"], stg.req.peek() as u128, "top req payload");
                }
                assert_eq!(next["stage.out.valid"], stg.out.valid() as u128, "top out valid");
                assert_eq!(next["stage.out.consumed"], stg.out.consumed() as u128, "top out consumed");
                if stg.out.valid() {
                    assert_eq!(next["stage.out.payload"], stg.out.peek() as u128, "top out payload");
                }
                assert_eq!(next["stage.val_next.valid"], stg.val_next.valid() as u128, "top val_next valid");
                if stg.val_next.valid() {
                    assert_eq!(next["stage.val_next.value"], stg.val_next.peek() as u128, "top val_next value");
                }
                assert_eq!(next["queue.count"], q.count as u128, "top q count");
                assert_eq!(next["queue.head"], q.head as u128, "top q head");
                assert_eq!(next["queue.tail"], q.tail as u128, "top q tail");
                assert_eq!(next["queue.push_req.valid"], q.push_req.valid() as u128, "top push");
                assert_eq!(next["queue.pop_req.valid"], q.pop_req.valid() as u128, "top pop");
                assert_eq!(next["queue.bypassed.valid"], q.bypassed.valid() as u128, "top bypassed");
                assert_eq!(next["queue.hist"] as i64, q.hist, "top hist");
                state = Some(next);
            }
            writeln!(
                trace,
                "cycle {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {}",
                want as u8,
                got.map(|v| v as i64).unwrap_or(-1),
                src.cur,
                src.cur_next.valid() as u8,
                if src.cur_next.valid() { src.cur_next.peek() as i64 } else { -1 },
                stg.val,
                stg.req.valid() as u8,
                stg.req.consumed() as u8,
                if stg.req.valid() { stg.req.peek() as i64 } else { -1 },
                stg.out.valid() as u8,
                stg.out.consumed() as u8,
                if stg.out.valid() { stg.out.peek() as i64 } else { -1 },
                stg.val_next.valid() as u8,
                if stg.val_next.valid() { stg.val_next.peek() as i64 } else { -1 },
                q.count, q.head, q.tail,
                q.push_req.valid() as u8,
                q.pop_req.valid() as u8,
                q.bypassed.valid() as u8,
                q.hist,
            )
            .unwrap();
            cycles += 1;
        }
    }
    cycles
}

#[test]
fn tier3_top_trace() {
    let mut trace = String::new();
    let mut rng = Lcg(0x70c1);
    let directed: Vec<bool> = (0..24).map(|i| i % 2 == 0).collect();
    let random = |rng: &mut Lcg, trials: usize, cycles: usize| {
        (0..trials)
            .map(|_| (0..cycles).map(|_| rng.coin(2)).collect::<Vec<_>>())
            .collect::<Vec<_>>()
    };
    let mut total = top_run(&mut trace, 0, 16, true, &[directed.clone()]);
    total += top_run(&mut trace, 0, 16, true, &random(&mut rng, 100, 40));
    total += top_run(&mut trace, 100, 6, false, &[directed]);
    total += top_run(&mut trace, 100, 6, false, &random(&mut rng, 50, 40));
    write_trace("top", &trace, total);
}
