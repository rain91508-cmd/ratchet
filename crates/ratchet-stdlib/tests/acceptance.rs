//! Acceptance tests: §8 IncrStage with backpressure, §7 stdlib queues
//! and delay pipes, ArbiterCL over an indexed family, hierarchy ticked
//! from a testbench closure (§9).

use ratchet::{bind, Caller, Sim, TraceValue};
use ratchet_stdlib::{
    ArbPolicy, ArbiterCL, BypassQueueCL, DelayPipeDeq0CL, DelayPipeDeqCL, DelayPipeSend0CL,
    DelayPipeSendCL, IncrStage, NormalQueueCL, PipeQueueCL, SinkCL, SourceCL, TopCL,
};

/// External caller handles for a queue's enq/deq/peek, declared as
/// testbench interfaces.
fn queue_handles<T: Copy + TraceValue + 'static, const N: usize>(
    sim: &mut Sim,
    q: &ratchet::CompHandle<BypassQueueCL<T, N>>,
) -> (Caller<T, ()>, Caller<(), T>, Caller<(), T>) {
    let mut enq = Caller::unbound();
    let mut deq = Caller::unbound();
    let mut peek = Caller::unbound();
    bind(&mut enq, q, BypassQueueCL::enq_ref());
    bind(&mut deq, q, BypassQueueCL::deq_ref());
    bind(&mut peek, q, BypassQueueCL::peek_ref());
    sim.declare_external(&enq);
    sim.declare_external(&deq);
    sim.declare_external(&peek);
    (enq, deq, peek)
}

#[test]
fn incr_stage_backpressure_no_loss_in_order() {
    let mut sim = Sim::new();
    let stage = sim.add(IncrStage::construct());
    let sink = sim.add(SinkCL::construct());
    bind(&mut stage.borrow_mut().send, &sink, SinkCL::recv_ref());
    let mut prod = Caller::unbound();
    bind(&mut prod, &stage, IncrStage::recv_req_ref());
    sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    println!("schedule:\n{}", sim.schedule_listing());

    // Downstream not ready: values must be held, producer backpressured.
    sink.borrow_mut().ready = false;
    let mut accepted = Vec::new();
    sim.tick_with(|| accepted.push(prod.try_call(10).is_some()));
    // 10 processed into `out` (11), held there. req is free again.
    sim.tick_with(|| accepted.push(prod.try_call(20).is_some()));
    // 20 held in req (out occupied). Producer now backpressured.
    sim.tick_with(|| accepted.push(prod.try_call(30).is_some()));
    assert_eq!(accepted, vec![true, true, false]);
    assert_eq!(sink.borrow().count, 0);

    sink.borrow_mut().ready = true;
    // Drain: 11, then 21; then producer can send 30 -> 31.
    sim.tick();
    sim.tick();
    let mut ok30 = false;
    sim.tick_with(|| ok30 = prod.try_call(30).is_some());
    assert!(ok30);
    sim.tick();
    sim.tick();
    sim.tick();
    assert_eq!(sink.borrow().received(), vec![11, 21, 31]);
    assert_eq!(stage.borrow().val, 31);
}

#[test]
fn incr_stage_sched_seed_invariant() {
    // §5.4 permutation hook: another linear extension, same result.
    let run = |seed: Option<u64>| -> Vec<u64> {
        let mut sim = Sim::new();
        if let Some(s) = seed {
            sim.set_sched_seed(s);
        }
        let stage = sim.add(IncrStage::construct());
        let sink = sim.add(SinkCL::construct());
        bind(&mut stage.borrow_mut().send, &sink, SinkCL::recv_ref());
        let mut prod = Caller::unbound();
        bind(&mut prod, &stage, IncrStage::recv_req_ref());
        sim.declare_external(&prod);
        sim.elaborate().expect("elaborate");
        for v in [1u64, 2, 3, 4] {
            sim.tick_with(|| {
                assert!(prod.try_call(v).is_some());
            });
        }
        sim.tick();
        sim.tick();
        let received = sink.borrow().received();
        received
    };
    assert_eq!(run(None), vec![2, 3, 4, 5]);
    assert_eq!(run(Some(42)), vec![2, 3, 4, 5]);
    assert_eq!(run(Some(7)), vec![2, 3, 4, 5]);
}

#[test]
fn bypass_queue_zero_cycle_and_double_deq() {
    let mut sim = Sim::new();
    let q = sim.add(BypassQueueCL::<u64, 4>::construct());
    let (enq, deq, peek) = queue_handles(&mut sim, &q);
    sim.elaborate().expect("elaborate");

    let mut results = Vec::new();
    sim.tick_with(|| {
        results.push(enq.try_call(42).is_some());
        // 0-cycle: deq sees the enqueued value in the same cycle.
        results.push(deq.try_call(()) == Some(42));
        // Double-deq same cycle cannot take the bypassed value twice.
        results.push(deq.try_call(()) == None);
        // Peek after bypass deq does not return it either.
        results.push(peek.try_call(()) == None);
    });
    assert_eq!(results, vec![true, true, true, true]);

    // The bypassed value never entered state.
    let mut got = Some(0);
    sim.tick_with(|| got = deq.try_call(()));
    assert_eq!(got, None);
    assert_eq!(q.borrow().count, 0);

    // State path: enq, wait, peek then deq.
    sim.tick_with(|| assert!(enq.try_call(7).is_some()));
    let mut seen = Vec::new();
    sim.tick_with(|| {
        seen.push(peek.try_call(()));
        seen.push(deq.try_call(()));
        seen.push(deq.try_call(()));
    });
    assert_eq!(seen, vec![Some(7), Some(7), None]);
}

#[test]
fn pipe_queue_one_cycle_latency() {
    let mut sim = Sim::new();
    let q = sim.add(PipeQueueCL::<u64, 4>::construct());
    let mut enq = Caller::unbound();
    let mut deq = Caller::unbound();
    bind(&mut enq, &q, PipeQueueCL::enq_ref());
    bind(&mut deq, &q, PipeQueueCL::deq_ref());
    sim.declare_external(&enq);
    sim.declare_external(&deq);
    sim.elaborate().expect("elaborate");

    let mut same_cycle = Some(0);
    sim.tick_with(|| {
        assert!(enq.try_call(42).is_some());
        // 1-cycle: deq reads old data; nothing yet.
        same_cycle = deq.try_call(());
    });
    assert_eq!(same_cycle, None);
    let mut next_cycle = None;
    sim.tick_with(|| next_cycle = deq.try_call(()));
    assert_eq!(next_cycle, Some(42));
}

#[test]
fn normal_queue_full_with_pending_pop() {
    let mut sim = Sim::new();
    let q = sim.add(NormalQueueCL::<u64, 2>::construct());
    let mut enq = Caller::unbound();
    let mut deq = Caller::unbound();
    bind(&mut enq, &q, NormalQueueCL::enq_ref());
    bind(&mut deq, &q, NormalQueueCL::deq_ref());
    sim.declare_external(&enq);
    sim.declare_external(&deq);
    sim.elaborate().expect("elaborate");

    sim.tick_with(|| assert!(enq.try_call(1).is_some()));
    sim.tick_with(|| assert!(enq.try_call(2).is_some()));
    // Full (count == 2), no pop pending: not ready.
    let mut full_try = true;
    sim.tick_with(|| full_try = enq.try_call(3).is_some());
    assert!(!full_try);
    // Deq in the same cycle makes room via the pending-aware guard.
    let mut out = Vec::new();
    sim.tick_with(|| {
        out.push(deq.try_call(()));
        out.push(if enq.try_call(3).is_some() { Some(3) } else { None });
    });
    assert_eq!(out, vec![Some(1), Some(3)]);
    let mut rest = Vec::new();
    sim.tick_with(|| rest.push(deq.try_call(())));
    sim.tick_with(|| rest.push(deq.try_call(())));
    assert_eq!(rest, vec![Some(2), Some(3)]);
}

#[test]
fn delay_pipe_deq_latency_d0_d1_d3() {
    // D = 0: same cycle.
    {
        let mut sim = Sim::new();
        let p = sim.add(DelayPipeDeq0CL::<u64>::construct());
        let mut enq = Caller::unbound();
        let mut deq = Caller::unbound();
        bind(&mut enq, &p, DelayPipeDeq0CL::enq_ref());
        bind(&mut deq, &p, DelayPipeDeq0CL::deq_ref());
        sim.declare_external(&enq);
        sim.declare_external(&deq);
        sim.elaborate().expect("elaborate");
        let mut got = None;
        sim.tick_with(|| {
            assert!(enq.try_call(9).is_some());
            got = deq.try_call(());
        });
        assert_eq!(got, Some(9), "D=0 latency must be 0 cycles");
    }
    // D = 1 and D = 3: first deq success exactly D cycles after enq.
    fn latency<const D: usize>() -> usize {
        let mut sim = Sim::new();
        let p = sim.add(DelayPipeDeqCL::<u64, D>::construct());
        let mut enq = Caller::unbound();
        let mut deq = Caller::unbound();
        bind(&mut enq, &p, DelayPipeDeqCL::enq_ref());
        bind(&mut deq, &p, DelayPipeDeqCL::deq_ref());
        sim.declare_external(&enq);
        sim.declare_external(&deq);
        sim.elaborate().expect("elaborate");
        let mut first = None;
        for cycle in 0..10 {
            let mut got = None;
            sim.tick_with(|| {
                if cycle == 0 {
                    assert!(enq.try_call(9).is_some());
                }
                got = deq.try_call(());
            });
            if got == Some(9) && first.is_none() {
                first = Some(cycle);
            }
        }
        first.expect("value emerges")
    }
    assert_eq!(latency::<1>(), 1, "D=1 latency");
    assert_eq!(latency::<3>(), 3, "D=3 latency");
}

#[test]
fn delay_pipe_deq_throughput_and_backpressure() {
    let mut sim = Sim::new();
    let p = sim.add(DelayPipeDeqCL::<u64, 3>::construct());
    let mut enq = Caller::unbound();
    let mut deq = Caller::unbound();
    bind(&mut enq, &p, DelayPipeDeqCL::enq_ref());
    bind(&mut deq, &p, DelayPipeDeqCL::deq_ref());
    sim.declare_external(&enq);
    sim.declare_external(&deq);
    sim.elaborate().expect("elaborate");

    // Stream 1..=6 in, deq every cycle once flowing: in order, 1/cycle.
    let mut sent = 0u64;
    let mut received = Vec::new();
    for _ in 0..20 {
        sim.tick_with(|| {
            if sent < 6 && enq.try_call(sent + 1).is_some() {
                sent += 1;
            }
            if let Some(v) = deq.try_call(()) {
                received.push(v);
            }
        });
        if received.len() == 6 {
            break;
        }
    }
    assert_eq!(received, vec![1, 2, 3, 4, 5, 6]);
}

#[test]
fn delay_pipe_send_latency_and_stall() {
    // D = 2 send pipe into a sink.
    let mut sim = Sim::new();
    let p = sim.add(DelayPipeSendCL::<u64, 2>::construct());
    let sink = sim.add(SinkCL::construct());
    bind(&mut p.borrow_mut().send, &sink, SinkCL::recv_ref());
    let mut enq = Caller::unbound();
    bind(&mut enq, &p, DelayPipeSendCL::enq_ref());
    sim.declare_external(&enq);
    sim.elaborate().expect("elaborate");

    sim.tick_with(|| assert!(enq.try_call(5).is_some())); // cycle 0
    sim.tick(); // cycle 1: push -> slots[0]
    assert_eq!(sink.borrow().count, 0);
    sim.tick(); // cycle 2: advance to tail, forward sends
    sim.tick(); // cycle 3: sink commit logs
    assert_eq!(sink.borrow().received(), vec![5]);

    // D = 0: forwards in the enq cycle.
    let mut sim = Sim::new();
    let p = sim.add(DelayPipeSend0CL::<u64>::construct());
    let sink = sim.add(SinkCL::construct());
    bind(&mut p.borrow_mut().send, &sink, SinkCL::recv_ref());
    let mut enq = Caller::unbound();
    bind(&mut enq, &p, DelayPipeSend0CL::enq_ref());
    sim.declare_external(&enq);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| assert!(enq.try_call(6).is_some()));
    sim.tick();
    assert_eq!(sink.borrow().received(), vec![6]);
}

fn arbiter_run(policy: ArbPolicy) -> Vec<u64> {
    let mut sim = Sim::new();
    let arb = sim.add(ArbiterCL::<u64, 3>::construct(policy));
    let sink = sim.add(SinkCL::construct());
    bind(&mut arb.borrow_mut().send, &sink, SinkCL::recv_ref());
    // Three requesters, each the unique caller of its recv[i] entry.
    for i in 0..3 {
        let src = sim.add(SourceCL::construct(100 * (i as u64 + 1), 2));
        bind(&mut src.borrow_mut().out, &arb, ArbiterCL::recv_ref(i));
    }
    sim.elaborate().expect("elaborate");
    for _ in 0..30 {
        sim.tick();
        if sink.borrow().count == 6 {
            break;
        }
    }
    let received = sink.borrow().received();
    received
}

#[test]
fn arbiter_fixed_priority() {
    assert_eq!(
        arbiter_run(ArbPolicy::FixedPriority),
        vec![100, 101, 200, 201, 300, 301]
    );
}

#[test]
fn arbiter_round_robin() {
    assert_eq!(
        arbiter_run(ArbPolicy::RoundRobin),
        vec![100, 200, 300, 101, 201, 301]
    );
}

#[test]
fn hierarchy_top_ticked_from_testbench_closure() {
    let mut sim = Sim::new();
    let top = TopCL::construct(&mut sim, 40, 3);
    let send = top.borrow().send.clone();
    sim.declare_external(&send);
    sim.elaborate().expect("elaborate");
    println!("schedule:\n{}", sim.schedule_listing());

    // Source sends 40,41,42; stage increments; queue holds 41,42,43.
    // Testbench dequeues through the forwarded interface each cycle.
    let mut received = Vec::new();
    for _ in 0..20 {
        sim.tick_with(|| {
            if let Some(v) = send.try_call(()) {
                received.push(v);
            }
        });
        if received.len() == 3 {
            break;
        }
    }
    assert_eq!(received, vec![41, 42, 43]);
}

#[test]
fn reset_consumes_cycle_and_clears() {
    let mut sim = Sim::new();
    let q = sim.add(BypassQueueCL::<u64, 4>::construct());
    let (enq, deq, _peek) = queue_handles(&mut sim, &q);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| assert!(enq.try_call(1).is_some()));
    sim.tick(); // stored
    assert_eq!(q.borrow().count, 1);
    sim.tick_reset();
    assert_eq!(q.borrow().count, 0);
    let mut got = Some(0);
    sim.tick_with(|| got = deq.try_call(()));
    assert_eq!(got, None);
}

// ---- consume-before-set: derived rdy skips the freed slot (§3) ----

#[ratchet::cl_component]
pub struct ReplaceStage {
    #[ratchet::pending(vis = bypass)]
    pub req: ratchet::Pending<u64>,
    #[ratchet::state(default = 0)]
    pub seen: u64,
    #[ratchet::next]
    pub seen_next: ratchet::Next<u64>,
}

impl ReplaceStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[ratchet::cl_impl]
impl ReplaceStage {
    // try_consume dominates the set: req is freed on every path, so
    // derived rdy does not require req invalid — replace is always
    // ready. This method is also req's unique consumer.
    #[callee(vis = bypass)]
    pub fn replace(&mut self, msg: u64) {
        let _old = self.req.try_consume();
        self.req.set(msg);
    }

    #[once]
    pub fn up_observe(&mut self) {
        if self.req.valid() {
            self.seen_next.set(self.req.peek());
        }
    }
}

#[test]
fn consume_before_set_derived_rdy() {
    let mut sim = Sim::new();
    let stage = sim.add(ReplaceStage::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &stage, ReplaceStage::replace_ref());
    sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    // Replace every cycle without any other consumer clearing req:
    // derived rdy must stay true because the body frees the slot first.
    for v in [10u64, 20, 30] {
        sim.tick_with(|| assert!(prod.try_call(v).is_some(), "replace {v} ready"));
    }
    sim.tick();
    assert_eq!(stage.borrow().seen, 30);
}

// ---- caller array with dynamic index (§3) ----

#[ratchet::cl_component]
pub struct Distributor {
    #[ratchet::state(default = 0)]
    pub cur_idx: usize,
    #[ratchet::next]
    pub cur_idx_next: ratchet::Next<usize>,
    #[ratchet::caller]
    pub send: Vec<Caller<u64, ()>>,
}

impl Distributor {
    pub fn construct(n: usize) -> Self {
        let mut s = Self::cl_new();
        s.send = (0..n).map(|_| Caller::unbound()).collect();
        s
    }
}

#[ratchet::cl_impl]
impl Distributor {
    #[once]
    pub fn route(&mut self) {
        let i = self.cur_idx;
        if self.send[i].try_call(10 + i as u64).is_some() {
            self.cur_idx_next.set(1 - i);
        }
    }
}

#[test]
fn caller_array_dynamic_index() {
    let mut sim = Sim::new();
    let dist = sim.add(Distributor::construct(2));
    let sink0 = sim.add(SinkCL::construct());
    let sink1 = sim.add(SinkCL::construct());
    bind(&mut dist.borrow_mut().send[0], &sink0, SinkCL::recv_ref());
    bind(&mut dist.borrow_mut().send[1], &sink1, SinkCL::recv_ref());
    sim.elaborate().expect("elaborate");
    for _ in 0..7 {
        sim.tick();
    }
    assert_eq!(sink0.borrow().received(), vec![10, 10, 10]);
    assert_eq!(sink1.borrow().received(), vec![11, 11, 11]);
}
