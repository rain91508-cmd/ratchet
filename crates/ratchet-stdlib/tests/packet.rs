//! Tests for `ratchet_stdlib::packet`: directed contract
//! tests, randomized tests against independent golden
//! models (Status/RoundRobin, dispatcher lock, inner-FIFO
//! composition), schedule-seed invariance, and replay of
//! stimulus/expected traces captured from the original
//! LiteX blocks (Migen-generated Verilog, Icarus Verilog).
//! See the module docs in `src/packet.rs` for the judge
//! method, interface mapping, and E/P classification:
//! arbiter/dispatcher replay masks input `ready` (P-class),
//! PacketFIFO replay compares it (E-class).
//!
//! Replay result (2026-12-22): PASS — arbiter 220 cycles
//! (42 grant changes, 120 transfers), dispatcher binary
//! 220 cycles (90 accepted, 11 sunk on invalid sel),
//! dispatcher one-hot 220 cycles (77 accepted, 34 sunk),
//! PacketFIFO (4,2) unbuffered 240 cycles (108 in/out, 75
//! sink-stall cycles), (4,2) buffered 240 cycles (108
//! in/out, 44 stall), (1,0) 240 cycles (40 in/out, 20
//! stall), all matching the CL replay cycle by cycle
//! under the masking rules above.

use ratchet::{bind, Caller, ExternalId, Sim};
use ratchet_stdlib::packet::{PacketArbiterCL, PacketBeat, PacketDispatcherCL, PacketFifoCL};
use std::collections::VecDeque;

type Beat = PacketBeat<u64, u64>;

fn beat(first: bool, last: bool, data: u64, tag: u64) -> Beat {
    PacketBeat::new(first, last, data, tag)
}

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
    fn pct(&mut self, p: u64) -> bool {
        self.below(100) < p
    }
}

// ============================ arbiter harness ============================

struct ArbH {
    sim: Sim,
    enq: [Caller<Beat, ()>; 3],
    enq_id: Vec<ExternalId>,
    deq: Caller<(), Beat>,
    deq_id: ExternalId,
    peek: Caller<(), Beat>,
    peek_id: ExternalId,
    grant: Caller<(), u32>,
    grant_id: ExternalId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ArbObs {
    accepted: [bool; 3],
    peek: Option<Beat>,
    deq: Option<Beat>,
    grant: u32,
}

impl ArbH {
    fn new(seed: Option<u64>) -> Self {
        let mut sim = Sim::new();
        if let Some(s) = seed {
            sim.set_sched_seed(s);
        }
        let comp = sim.add(PacketArbiterCL::<u64, u64, 3>::construct());
        let mut enq = [Caller::unbound(), Caller::unbound(), Caller::unbound()];
        let mut enq_id = Vec::new();
        for i in 0..3 {
            bind(
                &mut enq[i],
                &comp,
                PacketArbiterCL::<u64, u64, 3>::enq_ref(i),
            );
            enq_id.push(sim.declare_external(&enq[i]));
        }
        let mut deq = Caller::unbound();
        bind(&mut deq, &comp, PacketArbiterCL::<u64, u64, 3>::deq_ref());
        let deq_id = sim.declare_external(&deq);
        let mut peek = Caller::unbound();
        bind(&mut peek, &comp, PacketArbiterCL::<u64, u64, 3>::peek_ref());
        let peek_id = sim.declare_external(&peek);
        let mut grant = Caller::unbound();
        bind(
            &mut grant,
            &comp,
            PacketArbiterCL::<u64, u64, 3>::grant_ref(),
        );
        let grant_id = sim.declare_external(&grant);
        sim.elaborate().expect("elaborate arbiter");
        ArbH {
            sim,
            enq,
            enq_id,
            deq,
            deq_id,
            peek,
            peek_id,
            grant,
            grant_id,
        }
    }

    fn cycle(&mut self, valid: [Option<Beat>; 3], ready: bool) -> ArbObs {
        let mut acc = [false; 3];
        let mut peeked = None;
        let mut dequeued = None;
        let mut grant = 0u32;
        {
            let (e0, e1, e2) = (&self.enq[0], &self.enq[1], &self.enq[2]);
            let [a0, a1, a2] = &mut acc;
            let deq = &self.deq;
            let peek = &self.peek;
            let grant_c = &self.grant;
            let mut p0 = || {
                if let Some(b) = valid[0] {
                    *a0 = e0.try_call(b).is_some();
                }
            };
            let mut p1 = || {
                if let Some(b) = valid[1] {
                    *a1 = e1.try_call(b).is_some();
                }
            };
            let mut p2 = || {
                if let Some(b) = valid[2] {
                    *a2 = e2.try_call(b).is_some();
                }
            };
            let mut pd = || {
                if ready {
                    dequeued = deq.try_call(());
                }
            };
            let mut pp = || peeked = peek.try_call(());
            let mut pg = || grant = grant_c.try_call(()).unwrap();
            self.sim.tick_parts(&mut [
                (self.enq_id[0], &mut p0),
                (self.enq_id[1], &mut p1),
                (self.enq_id[2], &mut p2),
                (self.deq_id, &mut pd),
                (self.peek_id, &mut pp),
                (self.grant_id, &mut pg),
            ]);
        }
        ArbObs {
            accepted: acc,
            peek: peeked,
            deq: dequeued,
            grant,
        }
    }
}

#[test]
fn arbiter_grant_latency_lock_and_rr_order() {
    let mut h = ArbH::new(None);
    let a1 = beat(true, false, 10, 1);
    let a2 = beat(false, true, 11, 1);
    let b1 = beat(true, true, 20, 2);
    let c1 = beat(true, true, 30, 3);
    // Cycle 0: master1 requests, grant is reset 0: nothing
    // presented; grant switches at the edge.
    let o = h.cycle([None, Some(b1), None], true);
    assert_eq!((o.grant, o.peek, o.deq), (0, None, None));
    // Cycle 1: grant 1, b1 transfers. Masters 0 and 2 also
    // request this cycle; last accepted, so grant moves to
    // the next requester after 1: master 2 (not 0).
    let o = h.cycle([Some(a1), Some(b1), Some(c1)], true);
    assert_eq!((o.grant, o.deq), (1, Some(b1)));
    // Cycle 2: grant 2, c1 transfers; master 0 still
    // requesting, grant wraps to 0.
    let o = h.cycle([Some(a1), None, Some(c1)], true);
    assert_eq!((o.grant, o.deq), (2, Some(c1)));
    // Cycle 3: grant 0, a1 transfers (not last: lock held).
    // Master 1 requests a new packet.
    let o = h.cycle([Some(a1), Some(b1), None], true);
    assert_eq!((o.grant, o.deq), (0, Some(a1)));
    // Cycle 4: master 0 drops valid mid-packet; grant must
    // stay locked on 0 despite master 1 requesting.
    let o = h.cycle([None, Some(b1), None], true);
    assert_eq!((o.grant, o.peek, o.deq), (0, None, None));
    // Cycle 5: a2 (last) transfers; grant then moves to 1.
    let o = h.cycle([Some(a2), Some(b1), None], true);
    assert_eq!((o.grant, o.deq), (0, Some(a2)));
    let o = h.cycle([None, Some(b1), None], true);
    assert_eq!((o.grant, o.deq), (1, Some(b1)));
}

#[test]
fn arbiter_stall_holds_beat_and_backpressures_slot() {
    let mut h = ArbH::new(None);
    let a1 = beat(true, false, 10, 1);
    let a2 = beat(false, true, 11, 1);
    // Downstream stalled: beat is held presented; the
    // producer's next beat cannot deposit (slot full) —
    // the P-class ready difference, data held in order.
    let o = h.cycle([Some(a1), None, None], false);
    assert_eq!((o.peek, o.accepted[0]), (Some(a1), true));
    let o = h.cycle([Some(a2), None, None], false);
    assert_eq!((o.peek, o.accepted[0]), (Some(a1), false));
    // Ready: a1 transfers, a2 deposits and transfers next.
    let o = h.cycle([Some(a2), None, None], true);
    assert_eq!(o.deq, Some(a1));
    let o = h.cycle([Some(a2), None, None], true);
    assert_eq!(o.deq, Some(a2));
}

// ============================ dispatcher harness ============================

struct DispH<const OH: bool> {
    sim: Sim,
    set_sel: Caller<u32, ()>,
    set_sel_id: ExternalId,
    enq: Caller<Beat, ()>,
    enq_id: ExternalId,
    deq: [Caller<(), Beat>; 3],
    deq_id: Vec<ExternalId>,
    peek: [Caller<(), Beat>; 3],
    peek_id: Vec<ExternalId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct DispObs {
    accepted: bool,
    peek: [Option<Beat>; 3],
    deq: [Option<Beat>; 3],
}

impl<const OH: bool> DispH<OH> {
    fn new() -> Self {
        let mut sim = Sim::new();
        let comp = sim.add(PacketDispatcherCL::<u64, u64, 3, OH>::construct());
        let mut set_sel = Caller::unbound();
        bind(
            &mut set_sel,
            &comp,
            PacketDispatcherCL::<u64, u64, 3, OH>::set_sel_ref(),
        );
        let set_sel_id = sim.declare_external(&set_sel);
        let mut enq = Caller::unbound();
        bind(
            &mut enq,
            &comp,
            PacketDispatcherCL::<u64, u64, 3, OH>::enq_ref(),
        );
        let enq_id = sim.declare_external(&enq);
        let mut deq = [Caller::unbound(), Caller::unbound(), Caller::unbound()];
        let mut deq_id = Vec::new();
        let mut peek = [Caller::unbound(), Caller::unbound(), Caller::unbound()];
        let mut peek_id = Vec::new();
        for i in 0..3 {
            bind(
                &mut deq[i],
                &comp,
                PacketDispatcherCL::<u64, u64, 3, OH>::deq_ref(i),
            );
            deq_id.push(sim.declare_external(&deq[i]));
            bind(
                &mut peek[i],
                &comp,
                PacketDispatcherCL::<u64, u64, 3, OH>::peek_ref(i),
            );
            peek_id.push(sim.declare_external(&peek[i]));
        }
        sim.elaborate().expect("elaborate dispatcher");
        DispH {
            sim,
            set_sel,
            set_sel_id,
            enq,
            enq_id,
            deq,
            deq_id,
            peek,
            peek_id,
        }
    }

    fn cycle(&mut self, sel: u32, valid: Option<Beat>, ready: [bool; 3]) -> DispObs {
        let mut accepted = false;
        let mut peeked = [None; 3];
        let mut dequeued = [None; 3];
        {
            let set_sel = &self.set_sel;
            let enq = &self.enq;
            let (d0, d1, d2) = (&self.deq[0], &self.deq[1], &self.deq[2]);
            let (k0, k1, k2) = (&self.peek[0], &self.peek[1], &self.peek[2]);
            let [q0, q1, q2] = &mut dequeued;
            let [r0, r1, r2] = &mut peeked;
            let mut ps = || {
                set_sel.try_call(sel);
            };
            let mut pe = || {
                if let Some(b) = valid {
                    accepted = enq.try_call(b).is_some();
                }
            };
            let mut pd0 = || {
                if ready[0] {
                    *q0 = d0.try_call(());
                }
            };
            let mut pd1 = || {
                if ready[1] {
                    *q1 = d1.try_call(());
                }
            };
            let mut pd2 = || {
                if ready[2] {
                    *q2 = d2.try_call(());
                }
            };
            let mut pk0 = || *r0 = k0.try_call(());
            let mut pk1 = || *r1 = k1.try_call(());
            let mut pk2 = || *r2 = k2.try_call(());
            self.sim.tick_parts(&mut [
                (self.set_sel_id, &mut ps),
                (self.enq_id, &mut pe),
                (self.deq_id[0], &mut pd0),
                (self.deq_id[1], &mut pd1),
                (self.deq_id[2], &mut pd2),
                (self.peek_id[0], &mut pk0),
                (self.peek_id[1], &mut pk1),
                (self.peek_id[2], &mut pk2),
            ]);
        }
        DispObs {
            accepted,
            peek: peeked,
            deq: dequeued,
        }
    }
}

#[test]
fn dispatcher_lock_stall_midpacket_and_invalid_sink() {
    let mut h = DispH::<false>::new();
    let a1 = beat(true, false, 10, 1);
    let a2 = beat(false, true, 11, 1);
    // First beat presented with sel=1 but downstream 1
    // stalled: route locks to 1 at the edge.
    let o = h.cycle(1, Some(a1), [true, false, true]);
    assert_eq!(o.peek, [None, Some(a1), None]);
    // sel changes to 2 while stalled: still routed to 1.
    let o = h.cycle(2, Some(a1), [true, false, true]);
    assert_eq!(o.peek, [None, Some(a1), None]);
    // Drain a1 on 1; a2 next cycle still locked to 1
    // despite sel=2, transfers and unlocks.
    let o = h.cycle(2, Some(a1), [true, true, true]);
    assert_eq!(o.deq, [None, Some(a1), None]);
    let o = h.cycle(2, Some(a2), [true, true, true]);
    assert_eq!(o.deq, [None, Some(a2), None]);
    // Invalid sel=3: whole packet sunk, no output valid,
    // producer advances beat by beat.
    let b1 = beat(true, false, 20, 2);
    let b2 = beat(false, true, 21, 2);
    let o = h.cycle(3, Some(b1), [true, true, true]);
    assert_eq!(o.peek, [None, None, None]);
    // Route locked to invalid even though sel now valid.
    let o = h.cycle(0, Some(b2), [true, true, true]);
    assert_eq!(o.peek, [None, None, None]);
    // Next packet routes by live sel again. Single-beat
    // packet does not lock: sel change next packet applies.
    let c1 = beat(true, true, 30, 3);
    let o = h.cycle(2, Some(c1), [true, true, true]);
    assert_eq!(o.deq, [None, None, Some(c1)]);
    let o = h.cycle(0, Some(c1), [true, true, true]);
    assert_eq!(o.deq, [Some(c1), None, None]);
}

#[test]
fn dispatcher_one_hot_invalid_and_single_output() {
    let mut h = DispH::<true>::new();
    let a1 = beat(true, true, 10, 1);
    // sel=0 and multi-hot sel=3 are invalid: sunk.
    let o = h.cycle(0, Some(a1), [true; 3]);
    assert_eq!(o.peek, [None; 3]);
    let o = h.cycle(3, Some(a1), [true; 3]);
    assert_eq!(o.peek, [None; 3]);
    // sel=4 routes to output 2.
    let o = h.cycle(4, Some(a1), [true; 3]);
    assert_eq!(o.deq, [None, None, Some(a1)]);

    // N=1 binary: sel ignored entirely (direct connect).
    let mut sim = Sim::new();
    let comp = sim.add(PacketDispatcherCL::<u64, u64, 1, false>::construct());
    let mut set_sel = Caller::unbound();
    bind(
        &mut set_sel,
        &comp,
        PacketDispatcherCL::<u64, u64, 1, false>::set_sel_ref(),
    );
    let ss_id = sim.declare_external(&set_sel);
    let mut enq = Caller::unbound();
    bind(
        &mut enq,
        &comp,
        PacketDispatcherCL::<u64, u64, 1, false>::enq_ref(),
    );
    let enq_id = sim.declare_external(&enq);
    let mut deq = Caller::unbound();
    bind(
        &mut deq,
        &comp,
        PacketDispatcherCL::<u64, u64, 1, false>::deq_ref(0),
    );
    let deq_id = sim.declare_external(&deq);
    sim.elaborate().expect("elaborate dispatcher N=1");
    let mut got = None;
    {
        let mut ps = || {
            set_sel.try_call(7);
        };
        let mut pe = || {
            enq.try_call(a1);
        };
        let mut pd = || got = deq.try_call(());
        sim.tick_parts(&mut [(ss_id, &mut ps), (enq_id, &mut pe), (deq_id, &mut pd)]);
    }
    assert_eq!(got, Some(a1));
}

// ============================ PacketFIFO harness ============================

struct PfH<const PD: usize, const PAD: usize, const BUF: bool> {
    sim: Sim,
    enq: Caller<Beat, ()>,
    enq_id: ExternalId,
    deq: Caller<(), Beat>,
    deq_id: ExternalId,
    peek: Caller<(), Beat>,
    peek_id: ExternalId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PfObs {
    ready: bool,
    accepted: bool,
    peek: Option<Beat>,
    deq: Option<Beat>,
}

impl<const PD: usize, const PAD: usize, const BUF: bool> PfH<PD, PAD, BUF> {
    fn new(seed: Option<u64>) -> Self {
        let mut sim = Sim::new();
        if let Some(s) = seed {
            sim.set_sched_seed(s);
        }
        let comp = sim.add(PacketFifoCL::<u64, u64, PD, PAD, BUF>::construct());
        let mut enq = Caller::unbound();
        bind(
            &mut enq,
            &comp,
            PacketFifoCL::<u64, u64, PD, PAD, BUF>::enq_ref(),
        );
        let enq_id = sim.declare_external(&enq);
        let mut deq = Caller::unbound();
        bind(
            &mut deq,
            &comp,
            PacketFifoCL::<u64, u64, PD, PAD, BUF>::deq_ref(),
        );
        let deq_id = sim.declare_external(&deq);
        let mut peek = Caller::unbound();
        bind(
            &mut peek,
            &comp,
            PacketFifoCL::<u64, u64, PD, PAD, BUF>::peek_ref(),
        );
        let peek_id = sim.declare_external(&peek);
        sim.elaborate().expect("elaborate packet fifo");
        PfH {
            sim,
            enq,
            enq_id,
            deq,
            deq_id,
            peek,
            peek_id,
        }
    }

    fn cycle(&mut self, valid: Option<Beat>, ready: bool) -> PfObs {
        let mut obs = PfObs {
            ready: false,
            accepted: false,
            peek: None,
            deq: None,
        };
        {
            let enq = &self.enq;
            let deq = &self.deq;
            let peek = &self.peek;
            let mut pe = || {
                obs.ready = enq.rdy();
                if let Some(b) = valid {
                    obs.accepted = enq.try_call(b).is_some();
                }
            };
            let mut pd = || {
                if ready {
                    obs.deq = deq.try_call(());
                }
            };
            let mut pp = || obs.peek = peek.try_call(());
            self.sim.tick_parts(&mut [
                (self.enq_id, &mut pe),
                (self.deq_id, &mut pd),
                (self.peek_id, &mut pp),
            ]);
        }
        obs
    }
}

#[test]
fn packet_fifo_param_gating_and_presentation() {
    // Unbuffered (4,2): packet invisible until last beat
    // enqueued; param presented with every beat.
    let mut h = PfH::<4, 2, false>::new(None);
    let a1 = beat(true, false, 10, 7);
    let a2 = beat(false, false, 11, 7);
    let a3 = beat(false, true, 12, 7);
    assert!(h.cycle(Some(a1), true).accepted);
    let o = h.cycle(Some(a2), true);
    assert_eq!(o.peek, None, "no param yet: packet not readable");
    assert!(o.accepted);
    let o = h.cycle(Some(a3), true);
    assert_eq!(o.peek, None);
    assert!(o.accepted);
    // Next cycle: whole packet readable, tag on each beat.
    let o = h.cycle(None, true);
    assert_eq!(o.deq, Some(a1));
    let o = h.cycle(None, true);
    assert_eq!(o.deq, Some(a2));
    let o = h.cycle(None, false);
    assert_eq!(o.peek, Some(a3));
    let o = h.cycle(None, true);
    assert_eq!(o.deq, Some(a3));
    let o = h.cycle(None, true);
    assert_eq!((o.peek, o.deq), (None, None));
}

#[test]
fn packet_fifo_phantom_gating_and_buffered_latency() {
    // Fill payload (4) with two 2-beat packets while the
    // consumer stalls; a third packet's last beat stalls
    // on the full payload FIFO for several cycles. Its
    // param must be enqueued once, not per stall cycle:
    // draining yields exactly three packets, no phantom.
    let mut h = PfH::<4, 2, false>::new(None);
    let mk = |base: u64, tag: u64| {
        [
            beat(true, false, base, tag),
            beat(false, true, base + 1, tag),
        ]
    };
    let (p1, p2, p3) = (mk(10, 1), mk(20, 2), mk(30, 3));
    for b in [p1[0], p1[1], p2[0], p2[1]] {
        assert!(h.cycle(Some(b), false).accepted);
    }
    // Payload full: p3 first beat stalls too (ready low).
    for _ in 0..3 {
        let o = h.cycle(Some(p3[0]), false);
        assert!(!o.ready && !o.accepted);
    }
    // Drain p1 (2 beats); p3[0] deposits as space frees
    // (no same-cycle refill: acceptance the cycle after a
    // pop frees the slot... level drops at the pop edge).
    let mut out = Vec::new();
    let mut pending = VecDeque::from([p3[0], p3[1]]);
    for _ in 0..40 {
        let cur = pending.front().copied();
        let o = h.cycle(cur, true);
        if o.accepted {
            pending.pop_front();
        }
        if let Some(b) = o.deq {
            out.push(b);
        }
        if out.len() == 6 && pending.is_empty() {
            break;
        }
    }
    assert_eq!(out, vec![p1[0], p1[1], p2[0], p2[1], p3[0], p3[1]]);
    // No phantom packet afterwards.
    for _ in 0..4 {
        let o = h.cycle(None, true);
        assert_eq!((o.peek, o.deq), (None, None));
    }

    // Buffered (4,2): single-beat packet readable two
    // cycles after enqueue (inner FIFO + output register),
    // vs one cycle unbuffered (checked above).
    let mut h = PfH::<4, 2, true>::new(None);
    let a1 = beat(true, true, 10, 7);
    assert!(h.cycle(Some(a1), true).accepted);
    assert_eq!(h.cycle(None, true).peek, None);
    assert_eq!(h.cycle(None, true).deq, Some(a1));

    // Depth-1 payload / param (1,0): refill ready — a
    // beat transfers and the next deposits in one cycle.
    let mut h = PfH::<1, 0, false>::new(None);
    let b1 = beat(true, true, 20, 8);
    let b2 = beat(true, true, 21, 9);
    assert!(h.cycle(Some(b1), false).accepted);
    let o = h.cycle(Some(b2), true);
    assert!(o.ready && o.accepted, "depth-1 refill ready");
    assert_eq!(o.deq, Some(b1));
    let o = h.cycle(None, true);
    assert_eq!(o.deq, Some(b2));
}

// ============================ golden models ============================

fn random_packets(rng: &mut Lcg, n: usize, max_len: u64, base: u64) -> VecDeque<(u64, Beat)> {
    // (gap_before, beat)
    let mut q = VecDeque::new();
    let mut ctr = base;
    for _ in 0..n {
        let len = 1 + rng.below(max_len);
        let tag = rng.below(16);
        for i in 0..len {
            let gap = if i == 0 { rng.below(3) } else { rng.below(2) };
            q.push_back((gap, beat(i == 0, i == len - 1, ctr, tag)));
            ctr += 1;
        }
    }
    q
}

struct ArbModel {
    grant: usize,
    ongoing: [bool; 3],
}

impl ArbModel {
    fn step(&mut self, valid: [Option<Beat>; 3], ready: bool) -> (Option<Beat>, u32, [bool; 3]) {
        let peek = valid[self.grant];
        let transfer = peek.is_some() && ready;
        let mut ready_i = [false; 3];
        ready_i[self.grant] = ready;
        let mut request = [false; 3];
        for i in 0..3 {
            let last_acc = transfer && i == self.grant && peek.unwrap().last;
            request[i] = (valid[i].is_some() || self.ongoing[i]) && !last_acc;
        }
        self.ongoing = request;
        let g = self.grant;
        if !request[g] {
            for k in 1..3 {
                let t = (g + k) % 3;
                if request[t] {
                    self.grant = t;
                    break;
                }
            }
        }
        (peek, g as u32, ready_i)
    }
}

#[test]
fn arbiter_randomized_golden() {
    for seed in [1u64, 42, 777] {
        let mut rng = Lcg(seed ^ 0xA8B);
        let mut queues: [VecDeque<(u64, Beat)>; 3] = [
            random_packets(&mut rng, 30, 5, 100),
            random_packets(&mut rng, 30, 5, 200),
            random_packets(&mut rng, 30, 5, 300),
        ];
        let mut h = ArbH::new(None);
        let mut model = ArbModel {
            grant: 0,
            ongoing: [false; 3],
        };
        for cycle in 0..600 {
            let mut valid = [None; 3];
            for i in 0..3 {
                if let Some(&(gap, b)) = queues[i].front() {
                    if gap == 0 {
                        valid[i] = Some(b);
                    }
                }
            }
            let ready = rng.pct(65);
            let (exp_peek, exp_grant, ready_i) = model.step(valid, ready);
            let obs = h.cycle(valid, ready);
            assert_eq!(obs.peek, exp_peek, "seed {seed} cycle {cycle} peek");
            assert_eq!(obs.grant, exp_grant, "seed {seed} cycle {cycle} grant");
            assert_eq!(
                obs.deq,
                if ready { exp_peek } else { None },
                "seed {seed} cycle {cycle} deq"
            );
            for i in 0..3 {
                if valid[i].is_some() && ready_i[i] {
                    queues[i].pop_front();
                } else if let Some(front) = queues[i].front_mut() {
                    if front.0 > 0 {
                        front.0 -= 1;
                    }
                }
            }
        }
    }
}

struct DispModel {
    first: bool,
    locked: bool,
    ongoing_sel: u32,
}

impl DispModel {
    fn decode(sel: u32, one_hot: bool) -> u32 {
        if one_hot {
            if sel.is_power_of_two() && sel.trailing_zeros() < 3 {
                sel.trailing_zeros()
            } else {
                3
            }
        } else if sel < 3 {
            sel
        } else {
            3
        }
    }

    fn step(
        &mut self,
        valid: Option<Beat>,
        sel: u32,
        ready: [bool; 3],
        one_hot: bool,
    ) -> ([Option<Beat>; 3], bool) {
        let route = if self.locked {
            self.ongoing_sel
        } else {
            Self::decode(sel, one_hot)
        };
        let mut slave = [None; 3];
        if route < 3 {
            slave[route as usize] = valid;
        }
        let master_ready = if route >= 3 {
            true
        } else {
            ready[route as usize]
        };
        let accepted = valid.is_some() && master_ready;
        let last_acc = accepted && valid.unwrap().last;
        if last_acc {
            self.locked = false;
            self.first = true;
        } else {
            if self.first && valid.is_some() && !self.locked {
                self.ongoing_sel = route;
                self.locked = true;
            }
            if accepted {
                self.first = false;
            }
        }
        (slave, master_ready)
    }
}

fn dispatcher_randomized<const OH: bool>(seed: u64) {
    let mut rng = Lcg(seed ^ 0xD15);
    let mut queue = random_packets(&mut rng, 60, 5, 100);
    let mut h = DispH::<OH>::new();
    let mut model = DispModel {
        first: true,
        locked: false,
        ongoing_sel: 0,
    };
    let sel_choices: &[u32] = if OH {
        &[1, 2, 4, 0, 3, 7, 5]
    } else {
        &[0, 1, 2, 3, 7]
    };
    let mut sel = sel_choices[0];
    for cycle in 0..600 {
        if rng.pct(25) {
            sel = sel_choices[rng.below(sel_choices.len() as u64) as usize];
        }
        let valid = match queue.front() {
            Some(&(0, b)) => Some(b),
            _ => None,
        };
        let ready = [rng.pct(70), rng.pct(70), rng.pct(70)];
        let (exp_slave, master_ready) = model.step(valid, sel, ready, OH);
        let obs = h.cycle(sel, valid, ready);
        assert_eq!(
            obs.peek, exp_slave,
            "OH={OH} seed {seed} cycle {cycle} peek sel={sel}"
        );
        for i in 0..3 {
            assert_eq!(
                obs.deq[i],
                if ready[i] { exp_slave[i] } else { None },
                "OH={OH} seed {seed} cycle {cycle} deq[{i}]"
            );
        }
        if valid.is_some() && master_ready {
            queue.pop_front();
        } else if let Some(front) = queue.front_mut() {
            if front.0 > 0 {
                front.0 -= 1;
            }
        }
    }
}

#[test]
fn dispatcher_randomized_golden() {
    dispatcher_randomized::<false>(1);
    dispatcher_randomized::<false>(42);
    dispatcher_randomized::<true>(7);
    dispatcher_randomized::<true>(99);
}

/// Inner LiteX `stream.SyncFIFO` model (depth-1 Buffer /
/// Migen SyncFIFO / SyncFIFOBuffered).
struct FifoModel<T: Copy> {
    depth: usize,
    buffered: bool,
    inner: VecDeque<T>,
    out: Option<T>,
}

impl<T: Copy> FifoModel<T> {
    fn new(depth: usize, buffered: bool) -> Self {
        FifoModel {
            depth,
            buffered,
            inner: VecDeque::new(),
            out: None,
        }
    }
    fn writable(&self, re: bool) -> bool {
        if self.depth == 1 {
            self.out.is_none() || re
        } else {
            self.inner.len() < self.depth
        }
    }
    fn readable(&self) -> bool {
        if self.depth == 1 || self.buffered {
            self.out.is_some()
        } else {
            !self.inner.is_empty()
        }
    }
    fn head(&self) -> Option<T> {
        if self.depth == 1 || self.buffered {
            self.out
        } else {
            self.inner.front().copied()
        }
    }
    fn step(&mut self, we: bool, val: T, re: bool) {
        let write = we && self.writable(re);
        if self.depth == 1 {
            if self.out.is_none() || re {
                self.out = if write { Some(val) } else { None };
            }
        } else if self.buffered {
            let prefetch = !self.inner.is_empty() && (self.out.is_none() || re);
            if prefetch {
                self.out = self.inner.pop_front();
            } else if re {
                self.out = None;
            }
            if write {
                self.inner.push_back(val);
            }
        } else {
            if re && self.readable() {
                self.inner.pop_front();
            }
            if write {
                self.inner.push_back(val);
            }
        }
    }
}

struct PfModel {
    pay: FifoModel<Beat>,
    param: FifoModel<u64>,
}

impl PfModel {
    fn step(&mut self, valid: Option<Beat>, ready: bool) -> (bool, Option<Beat>) {
        let source_valid = self.param.readable();
        let head_last = self.pay.head().map(|b| b.last).unwrap_or(false);
        let pay_re = source_valid && ready;
        let param_re = source_valid && head_last && ready;
        let pay_w = self.pay.writable(pay_re);
        let param_w = self.param.writable(param_re);
        let sink_ready = pay_w && param_w;
        let peek = if source_valid {
            let b = self.pay.head().expect("payload head with param readable");
            Some(beat(b.first, b.last, b.payload, self.param.head().unwrap()))
        } else {
            None
        };
        let dummy = beat(false, false, 0, 0);
        let pay_we = valid.is_some() && param_w;
        let param_we = valid.map(|b| b.last).unwrap_or(false) && pay_w;
        self.pay.step(pay_we, valid.unwrap_or(dummy), pay_re);
        self.param
            .step(param_we, valid.map(|b| b.param).unwrap_or(0), param_re);
        (sink_ready, peek)
    }
}

fn packet_fifo_randomized<const PD: usize, const PAD: usize, const BUF: bool>(seed: u64) {
    let mut rng = Lcg(seed ^ 0x9F1);
    let mut queue = random_packets(&mut rng, 80, 6, 100);
    let mut h = PfH::<PD, PAD, BUF>::new(None);
    let mut model = PfModel {
        pay: FifoModel::new(PD, BUF),
        param: FifoModel::new(PAD + 1, BUF),
    };
    for cycle in 0..700 {
        let valid = match queue.front() {
            Some(&(0, b)) => Some(b),
            _ => None,
        };
        let ready = rng.pct(60);
        let (exp_ready, exp_peek) = model.step(valid, ready);
        let obs = h.cycle(valid, ready);
        assert_eq!(
            obs.ready, exp_ready,
            "PD={PD} PAD={PAD} BUF={BUF} seed {seed} cycle {cycle} ready"
        );
        assert_eq!(
            obs.accepted,
            valid.is_some() && exp_ready,
            "cycle {cycle} accepted"
        );
        assert_eq!(
            obs.peek, exp_peek,
            "PD={PD} PAD={PAD} BUF={BUF} seed {seed} cycle {cycle} peek"
        );
        assert_eq!(
            obs.deq,
            if ready { exp_peek } else { None },
            "cycle {cycle} deq"
        );
        if valid.is_some() && exp_ready {
            queue.pop_front();
        } else if let Some(front) = queue.front_mut() {
            if front.0 > 0 {
                front.0 -= 1;
            }
        }
    }
}

#[test]
fn packet_fifo_randomized_golden() {
    packet_fifo_randomized::<4, 2, false>(1);
    packet_fifo_randomized::<4, 2, true>(42);
    packet_fifo_randomized::<1, 0, false>(7);
    packet_fifo_randomized::<2, 1, true>(99);
    packet_fifo_randomized::<3, 5, false>(123);
    packet_fifo_randomized::<5, 1, true>(555);
}

#[test]
fn packet_fifo_depth0_never_ready_never_valid() {
    // PAYLOAD_DEPTH = 0 upstream is a wire gated by the
    // param FIFO: source.valid (param readable) resets 0,
    // the wire ready is source.valid & source.ready, and
    // the param enqueue is qualified by the wire ready, so
    // the param FIFO can never fill and no beat ever
    // transfers (module docs). Directed: hold a
    // single-beat packet, then a multi-beat packet, with
    // the consumer always ready; nothing is ever accepted
    // or presented, for every param depth / buffered.
    fn directed<const PAD: usize, const BUF: bool>() {
        let mut h = PfH::<0, PAD, BUF>::new(None);
        for cyc in 0..10 {
            let o = h.cycle(Some(beat(true, true, 0xA0 + cyc, 7)), true);
            assert_eq!(
                (o.ready, o.accepted, o.peek, o.deq),
                (false, false, None, None),
                "PAD={PAD} BUF={BUF} single-beat cycle {cyc}"
            );
        }
        for cyc in 0..10 {
            let last = cyc == 9;
            let o = h.cycle(Some(beat(cyc == 0, last, 0xB0 + cyc, 9)), true);
            assert_eq!(
                (o.ready, o.accepted, o.peek, o.deq),
                (false, false, None, None),
                "PAD={PAD} BUF={BUF} multi-beat cycle {cyc}"
            );
        }
    }
    directed::<0, false>();
    directed::<0, true>();
    directed::<2, false>();
    directed::<2, true>();

    // Levels stay 0.
    let mut sim = Sim::new();
    let comp = sim.add(PacketFifoCL::<u64, u64, 0, 2, true>::construct());
    let mut enq = Caller::unbound();
    bind(
        &mut enq,
        &comp,
        PacketFifoCL::<u64, u64, 0, 2, true>::enq_ref(),
    );
    let mut pay_level = Caller::unbound();
    bind(
        &mut pay_level,
        &comp,
        PacketFifoCL::<u64, u64, 0, 2, true>::payload_level_ref(),
    );
    let mut param_level = Caller::unbound();
    bind(
        &mut param_level,
        &comp,
        PacketFifoCL::<u64, u64, 0, 2, true>::param_level_query_ref(),
    );
    sim.declare_external(&enq);
    sim.declare_external(&pay_level);
    sim.declare_external(&param_level);
    sim.elaborate().expect("elaborate depth-0 packet fifo");
    for cyc in 0..5 {
        sim.tick_with(|| {
            assert!(!enq.rdy(), "depth-0 enq never ready");
            assert!(enq.try_call(beat(true, true, cyc, 1)).is_none());
            assert_eq!(pay_level.try_call(()), Some(0));
            assert_eq!(param_level.try_call(()), Some(0));
        });
    }
}

#[test]
fn packet_fifo_depth0_randomized_golden() {
    // Golden model is the upstream-equation invariant:
    // ready = peek = deq = absent on every cycle, whatever
    // valid/ready/framing pattern is presented.
    fn run<const PAD: usize, const BUF: bool>(seed: u64) {
        let mut h = PfH::<0, PAD, BUF>::new(None);
        let mut rng = Lcg(seed);
        for cyc in 0..300u64 {
            let valid = if rng.pct(75) {
                Some(beat(rng.pct(30), rng.pct(30), cyc, rng.below(16)))
            } else {
                None
            };
            let o = h.cycle(valid, rng.pct(60));
            assert_eq!(
                (o.ready, o.accepted, o.peek, o.deq),
                (false, false, None, None),
                "PAD={PAD} BUF={BUF} seed {seed} cycle {cyc}"
            );
        }
    }
    run::<0, false>(1);
    run::<0, true>(42);
    run::<1, false>(7);
    run::<3, true>(99);
}

#[test]
fn sched_seed_invariant() {
    let run_arb = |seed: Option<u64>| -> Vec<ArbObs> {
        let mut h = ArbH::new(seed);
        let mut rng = Lcg(0x5EED);
        let mut trace = Vec::new();
        for c in 0..120u64 {
            let mut mk = |i: u64| {
                if rng.pct(70) {
                    Some(beat(c % 3 == 0, c % 3 == 2, i * 1000 + c, i))
                } else {
                    None
                }
            };
            let valid = [mk(0), mk(1), mk(2)];
            trace.push(h.cycle(valid, rng.pct(65)));
        }
        trace
    };
    assert_eq!(run_arb(None), run_arb(Some(42)));
    assert_eq!(run_arb(None), run_arb(Some(7)));

    let run_pf = |seed: Option<u64>| -> Vec<PfObs> {
        let mut h = PfH::<4, 2, true>::new(seed);
        let mut rng = Lcg(0x5EED);
        let mut trace = Vec::new();
        for c in 0..120u64 {
            let valid = if rng.pct(75) {
                Some(beat(c % 4 == 0, c % 4 == 3, c, c % 16))
            } else {
                None
            };
            trace.push(h.cycle(valid, rng.pct(60)));
        }
        trace
    };
    assert_eq!(run_pf(None), run_pf(Some(42)));
    assert_eq!(run_pf(None), run_pf(Some(7)));
}

// ============================ RTL replay fixtures ============================
//
// Packed per cycle (u128), captured from LiteX Verilog
// under Icarus (see file header). Arbiter: per master
// 16 bits {valid,ready,first,last,data[7:0],tag[3:0]} at
// shifts 0/16/32 (ready masked in replay, P-class), then
// at shift 48 {slave_ready,slave_valid,slave_first,
// slave_last,grant[1:0],slave_data[7:0],slave_tag[3:0]}.
// Dispatcher: master 16 bits as above, sel at shift 16
// (4 bits), per slave 16 bits at shifts 20/36/52 (master
// ready masked). PacketFIFO: sink 16 bits as above, then
// {source_ready,source_valid,source_first,source_last,
// source_data[7:0],source_tag[3:0]} at shift 16 (sink
// ready compared, E-class).

fn unpack_beat(v: u128, shift: u32) -> (bool, bool, Option<Beat>) {
    let f = (v >> shift) & 0xffff;
    let valid = f & 1 != 0;
    let ready = f & 2 != 0;
    let b = beat(
        f & 4 != 0,
        f & 8 != 0,
        ((f >> 4) & 0xff) as u64,
        ((f >> 12) & 0xf) as u64,
    );
    (valid, ready, if valid { Some(b) } else { None })
}

#[test]
fn rtl_replay_arbiter() {
    let mut h = ArbH::new(None);
    let mut masked_diffs = 0usize;
    for (cycle, &v) in ARB.iter().enumerate() {
        let mut valid = [None; 3];
        let mut rtl_ready = [false; 3];
        for i in 0..3 {
            let (val, rdy, b) = unpack_beat(v, 16 * i as u32);
            rtl_ready[i] = rdy;
            if val {
                valid[i] = b;
            }
        }
        let s = v >> 48;
        let slave_ready = s & 1 != 0;
        let slave_valid = s & 2 != 0;
        let slave_beat = beat(
            s & 4 != 0,
            s & 8 != 0,
            ((s >> 6) & 0xff) as u64,
            ((s >> 14) & 0xf) as u64,
        );
        let grant = ((s >> 4) & 3) as u32;
        let obs = h.cycle(valid, slave_ready);
        assert_eq!(obs.grant, grant, "cycle {cycle} grant");
        assert_eq!(
            obs.peek,
            if slave_valid { Some(slave_beat) } else { None },
            "cycle {cycle} slave valid/data"
        );
        assert_eq!(
            obs.deq,
            if slave_ready && slave_valid {
                Some(slave_beat)
            } else {
                None
            },
            "cycle {cycle} transfer"
        );
        for i in 0..3 {
            if valid[i].is_some() && obs.accepted[i] != rtl_ready[i] {
                masked_diffs += 1;
            }
        }
    }
    assert!(
        masked_diffs > 0,
        "P-class ready difference must be exercised"
    );
}

fn replay_dispatcher<const OH: bool>(vec: &[u128]) {
    let mut h = DispH::<OH>::new();
    let mut masked_diffs = 0usize;
    for (cycle, &v) in vec.iter().enumerate() {
        let (mvalid, mready, mbeat) = unpack_beat(v, 0);
        let sel = ((v >> 16) & 0xf) as u32;
        let mut ready = [false; 3];
        let mut exp_peek = [None; 3];
        for i in 0..3 {
            let (svalid, sready, sbeat) = unpack_beat(v, 20 + 16 * i as u32);
            ready[i] = sready;
            if svalid {
                exp_peek[i] = sbeat;
            }
        }
        let obs = h.cycle(sel, if mvalid { mbeat } else { None }, ready);
        assert_eq!(
            obs.peek, exp_peek,
            "OH={OH} cycle {cycle} slave valid/data sel={sel}"
        );
        for i in 0..3 {
            assert_eq!(
                obs.deq[i],
                if ready[i] { exp_peek[i] } else { None },
                "OH={OH} cycle {cycle} deq[{i}]"
            );
        }
        if mvalid && obs.accepted != mready {
            masked_diffs += 1;
        }
    }
    assert!(
        masked_diffs > 0,
        "P-class ready difference must be exercised"
    );
}

#[test]
fn rtl_replay_dispatcher() {
    replay_dispatcher::<false>(DISP);
    replay_dispatcher::<true>(DISPOH);
}

fn replay_pfifo<const PD: usize, const PAD: usize, const BUF: bool>(vec: &[u128]) {
    let mut h = PfH::<PD, PAD, BUF>::new(None);
    for (cycle, &v) in vec.iter().enumerate() {
        let (svalid, sready, sbeat) = unpack_beat(v, 0);
        let s = v >> 16;
        let source_ready = s & 1 != 0;
        let source_valid = s & 2 != 0;
        let source_beat = beat(
            s & 4 != 0,
            s & 8 != 0,
            ((s >> 4) & 0xff) as u64,
            ((s >> 12) & 0xf) as u64,
        );
        let obs = h.cycle(if svalid { sbeat } else { None }, source_ready);
        assert_eq!(
            obs.ready, sready,
            "PD={PD} PAD={PAD} BUF={BUF} cycle {cycle} sink ready"
        );
        assert_eq!(obs.accepted, svalid && sready, "cycle {cycle} accepted");
        assert_eq!(
            obs.peek,
            if source_valid {
                Some(source_beat)
            } else {
                None
            },
            "PD={PD} PAD={PAD} BUF={BUF} cycle {cycle} source valid/data"
        );
        assert_eq!(
            obs.deq,
            if source_ready && source_valid {
                Some(source_beat)
            } else {
                None
            },
            "cycle {cycle} transfer"
        );
    }
}

#[test]
fn rtl_replay_packet_fifo() {
    replay_pfifo::<4, 2, false>(PFIFO4);
    replay_pfifo::<4, 2, true>(PFIFOB);
    replay_pfifo::<1, 0, false>(PFIFO1);
}
// ARB: 220 cycles
#[rustfmt::skip]
const ARB: &[u128] = &[
    0x00000000000000000001000000000002, 0x00000000000000000000d79500000000, 0x00000000000000035e66d79533d57015, 0x00000000000000035e67d79733d57015,
    0x00000000000000035eabd7ab33d57015, 0x0000000000000001c046d7a033d57015, 0x0000000000000001c04797b533d57017, 0x0000000000000001c08397b533d57023,
    0x0000000000000001c0c397b533d57033, 0x0000000000000001c10297b533d57041, 0x0000000000000001c10397b533d57043, 0x0000000000000001c14a97b533d57059,
    0x0000000000000001c14a97b533d57059, 0x0000000000000001c14a97b533d57059, 0x0000000000000001c14a97b533d57059, 0x0000000000000001c14a97b533d57059,
    0x0000000000000001c14b97b533d5705b, 0x0000000000000000cf5797b533d7406d, 0x0000000000000000cf9297b533e1406d, 0x0000000000000000cf9397b533e3406d,
    0x0000000000000000cfdb97b533fb406d, 0x00000000000000025ee797b733f0406d, 0x00000000000000025f2397c333f0406d, 0x0000000000000000002197c23405406d,
    0x00000000000000025f6a97d93405406d, 0x00000000000000025f6a97d93405406d, 0x00000000000000025f6a97d93405406d, 0x00000000000000025f6b97db3405406d,
    0x0000000000000001018e97d03405406d, 0x0000000000000001018e37e53405406d, 0x0000000000000001018f37e53405406f, 0x0000000000000000d01737e534074060,
    0x0000000000000000001137e534024060, 0x0000000000000000d05337e534133075, 0x0000000000000000d09b37e5342b3075, 0x0000000000000000dfa637e584353075,
    0x0000000000000000dfa737e784353075, 0x0000000000000000dfeb37fb84353075, 0x0000000000000000c1c6580584353075, 0x0000000000000000c1c7580584353077,
    0x0000000000000000c20b58058435308b, 0x000000000000000210d6580584353080, 0x000000000000000210d658058435e095, 0x000000000000000210d658058435e095,
    0x000000000000000210d758058437e095, 0x0000000000000000001058058430e095, 0x0000000000000002111258058441e095, 0x0000000000000002111358058443e095,
    0x0000000000000002115258058451e095, 0x0000000000000002115358058453e095, 0x0000000000000002119b5805846be095, 0x0000000000000001602658058460e095,
    0x0000000000000001602658058460e095, 0x0000000000000001602758071475e095, 0x0000000000000001606b581b1475e095, 0x0000000000000003824658101475e095,
    0x00000000000000038247e8251475e097, 0x00000000000000038283e8251475e0a3, 0x000000000000000382cbe8251475e0bb, 0x000000000000000051d6e8251475e0b0,
    0x000000000000000051d7e8251477f0cd, 0x00000000000000000011e8251472f0cd, 0x00000000000000005212e8251481f0cd, 0x00000000000000005212e8251481f0cd,
    0x00000000000000005213e8251483f0cd, 0x00000000000000005252e8251491f0cd, 0x00000000000000005252e8251491f0cd, 0x00000000000000005253e8251493f0cd,
    0x00000000000000000011e8251492f0cd, 0x0000000000000000529be82514abf0cd, 0x0000000000000003a0a7e82714a0f0cd, 0x0000000000000003a0e2e831e4b5f0cd,
    0x0000000000000003a0e3e833e4b5f0cd, 0x0000000000000003a122e841e4b5f0cd, 0x0000000000000003a123e843e4b5f0cd, 0x0000000000000003a16ae859e4b5f0cd,
    0x0000000000000003a16ae859e4b5f0cd, 0x0000000000000003a16ae859e4b5f0cd, 0x0000000000000003a16be85be4b5f0cd, 0x0000000000000003c30fd865e4b5f0cf,
    0x000000000000000392d7d865e4b7f0c0, 0x00000000000000039313d865e4c3f0c0, 0x00000000000000000011d865e4c290d5, 0x00000000000000039352d865e4d190d5,
    0x00000000000000039353d865e4d390d5, 0x0000000000000003939bd865e4eb90d5, 0x000000000000000361a7d86714fd90d5, 0x00000000000000000021d86214fd90d5,
    0x000000000000000361e2d87114fd90d5, 0x000000000000000361e3d87314fd90d5, 0x00000000000000000020d87014fd90d5, 0x00000000000000036223d88314fd90d5,
    0x00000000000000000021d88214fd90d5, 0x00000000000000036263d89314fd90d5, 0x000000000000000362aad8a914fd90d5, 0x000000000000000362abd8ab14fd90d5,
    0x00000000000000024347f8bd14fd90d7, 0x0000000000000002438af8bd14fd90e9, 0x0000000000000002438bf8bd14fd90eb, 0x000000000000000053dff8bd14fff0fd,
    0x0000000000000003e2eff8bfe505f0fd, 0x0000000000000003c3cff8b0e505f0ff, 0x0000000000000003941728c5e507f0f0, 0x0000000000000003945328c5e513f105,
    0x0000000000000003949a28c5e529f105, 0x0000000000000003949a28c5e529f105, 0x0000000000000003949b28c5e52bf105, 0x0000000000000000a32728c71535f105,
    0x0000000000000000a36328d31535f105, 0x0000000000000000002128d21535f105, 0x0000000000000000a3ab28eb1535f105, 0x0000000000000003c40728e01535f107,
    0x0000000000000003c44328e01535f113, 0x0000000000000000000188f51535f112, 0x0000000000000003c48b88f51535f12b, 0x000000000000000054d788f515378135,
    0x0000000000000000551b88f5154b8135, 0x000000000000000223e788f715408135, 0x0000000000000000002088f0e5558135, 0x000000000000000224228901e5558135,
    0x000000000000000224228901e5558135, 0x000000000000000224228901e5558135, 0x000000000000000224238903e5558135, 0x000000000000000224638913e5558135,
    0x000000000000000224aa8929e5558135, 0x000000000000000224ab892be5558135, 0x000000000000000204c7993de5558137, 0x00000000000000020503993de5558143,
    0x0000000000000002054b993de555815b, 0x00000000000000039557993de5578150, 0x00000000000000039593993de563216d, 0x000000000000000395d3993de573216d,
    0x0000000000000003961b993de58b216d, 0x000000000000000264ef993f6595216d, 0x0000000000000000858f69456595216f, 0x0000000000000001965769456597a17d,
    0x00000000000000019692694565a1a17d, 0x00000000000000019693694565a3a17d, 0x000000000000000196d3694565b3a17d, 0x00000000000000019713694565c3a17d,
    0x0000000000000001975b694565dba17d, 0x0000000000000001a527694755e5a17d, 0x0000000000000001a562695155e5a17d, 0x0000000000000001a562695155e5a17d,
    0x0000000000000001a562695155e5a17d, 0x0000000000000001a562695155e5a17d, 0x0000000000000001a563695355e5a17d, 0x0000000000000001a5aa696955e5a17d,
    0x0000000000000001a5ab696b55e5a17d, 0x000000000000000285ce397555e5a17d, 0x000000000000000285cf397555e5a17f, 0x00000000000000015797397555e7d185,
    0x00000000000000000011397555e2d185, 0x000000000000000157da397555f9d185, 0x000000000000000157db397555fbd185, 0x0000000000000000e5e73977e605d185,
    0x0000000000000000e6223981e605d185, 0x0000000000000000e6233983e605d185, 0x0000000000000000e6623991e605d185, 0x0000000000000000e6633993e605d185,
    0x000000000000000000213992e605d185, 0x0000000000000000e6ab39abe605d185, 0x0000000000000003460779b5e605d187, 0x0000000000000003464379b5e605d193,
    0x0000000000000003468379b5e605d1a3, 0x000000000000000346c379b5e605d1b3, 0x0000000000000003470b79b5e605d1cb, 0x0000000000000003981779b5e607d1c0,
    0x0000000000000000001179b5e602d1c0, 0x0000000000000003985379b5e61371dd, 0x0000000000000003989a79b5e62971dd, 0x0000000000000003989a79b5e62971dd,
    0x0000000000000003989b79b5e62b71dd, 0x0000000000000001e6e779b7563571dd, 0x0000000000000001e72379c3563571dd, 0x0000000000000001e76379d3563571dd,
    0x0000000000000001e7a379e3563571dd, 0x0000000000000001e7ea79f9563571dd, 0x0000000000000001e7eb79fb563571dd, 0x0000000000000001c74f79f0563571df,
    0x000000000000000158d679f0563571d0, 0x000000000000000158d74a05563771d0, 0x000000000000000159134a05564301e5, 0x000000000000000159524a05565101e5,
    0x000000000000000159534a05565301e5, 0x0000000000000001599a4a05566901e5, 0x0000000000000001599b4a05566b01e5, 0x000000000000000128274a07566001e5,
    0x000000000000000128624a11d67501e5, 0x000000000000000128634a13d67501e5, 0x000000000000000000214a12d67501e5, 0x000000000000000128a24a21d67501e5,
    0x000000000000000128a34a23d67501e5, 0x000000000000000000204a20d67501e5, 0x000000000000000128e24a31d67501e5, 0x000000000000000128e34a33d67501e5,
    0x0000000000000001292b4a4bd67501e5, 0x000000000000000007874a40d67501e7, 0x000000000000000007c24a40d67501f1, 0x000000000000000007c24a40d67501f1,
    0x000000000000000007c34a40d67501f3, 0x0000000000000000080b4a40d675020b, 0x000000000000000359d74a40d6770200, 0x00000000000000035a1b4a40d68b0200,
    0x000000000000000000114a40d6820200, 0x000000000000000000114a40d6820200, 0x000000000000000000104a40d6800200, 0x000000000000000000104a40d6800200,
    0x000000000000000000114a40d6820200, 0x000000000000000000114a40d6820200, 0x000000000000000000114a40d6820200, 0x000000000000000000114a40d6820200,
    0x000000000000000000114a40d6820200, 0x000000000000000000114a40d6820200, 0x000000000000000000114a40d6820200, 0x000000000000000000114a40d6820200,
    0x000000000000000000114a40d6820200, 0x000000000000000000104a40d6800200, 0x000000000000000000104a40d6800200, 0x000000000000000000114a40d6820200,
];
// DISP: 220 cycles
#[rustfmt::skip]
const DISP: &[u128] = &[
    0x00000000000000000000000a0370a037, 0x00000000000000000020002a04b0a04b, 0x00000000000000000020000305503055, 0x00000000000000000000002305713057,
    0x00000000000000000020002306313063, 0x00000000000000000000002307b3307b, 0x00000000000000000020002000038087, 0x00000000000000000020002000038093,
    0x000000000000000000200020002080ab, 0x0000000000000000002000250b7050b7, 0x0000000000000000000000050cb350cb, 0x0000000000000000002000000003c0d7,
    0x0000000000000000002000200021c0e3, 0x0000000000000000002000000001c0fb, 0x00000000000000000023107000213107, 0x00000000000000000023113000013113,
    0x00000000000000000020002000213112, 0x00000000000000000023123000223123, 0x0000000000000000002313b00022313b, 0x00000000000000041450000000224145,
    0x00000000000000041450002000014145, 0x00000000000000041470002000214147, 0x00000000000000000000002000214140, 0x00000000000000041510002000214151,
    0x00000000000000041530002000014153, 0x00000000000000041630002000014163, 0x00000000000000041710000000214171, 0x00000000000000041730002000014173,
    0x000000000000000418b000200002418b, 0x0000000000000000002d19700001d197, 0x0000000000000000002d1a300001d1a3, 0x0000000000000000002000200021d1a2,
    0x0000000000000000002d1b300001d1b3, 0x0000000000000000002d1c300022d1c3, 0x0000000000000000002d1db00002d1db, 0x00000000000000071e700020002271e7,
    0x00000000000000071f300020002271f3, 0x00000000000000072030000000227203, 0x00000000000000000020002000227202, 0x00000000000000072110002000227211,
    0x00000000000000072130000000227213, 0x00000000000000000020000000027212, 0x00000000000000072290002000227229, 0x000000000000000722b000000022722b,
    0x00000000000000000000002000227220, 0x000000000000000d237000000002d237, 0x000000000000000d249000200022d249, 0x000000000000000d24b000200002d24b,
    0x00000000000000062570002000226257, 0x00000000000000062630002000226263, 0x00000000000000062730002000226273, 0x00000000000000062830002000226283,
    0x00000000000000062990002000226299, 0x000000000000000629b000000002629b, 0x000000000000000d2a7000200022d2a7, 0x000000000000000d2b3000200022d2b3,
    0x000000000000000d2cb000200022d2cb, 0x0000000000000000002000200022d2c2, 0x00000000000000072d700000002272d7, 0x000000000000000000200020002272d2,
    0x00000000000000072e300000002272e3, 0x00000000000000072f300000002272f3, 0x00000000000000073030002000227303, 0x00000000000000000020002000027302,
    0x000000000000000731b000200022731b, 0x00000000000000000020002000227312, 0x00000000000000023270002000222327, 0x00000000000000023330002000222333,
    0x00000000000000023410002000202341, 0x00000000000000023410000000202341, 0x00000000000000023410002000202341, 0x00000000000000023430002000202343,
    0x00000000000000023530002000002353, 0x00000000000000023690002000002369, 0x00000000000000023690002000202369, 0x00000000000000023690002000202369,
    0x000000000000000236b000200020236b, 0x0000000000000000002000000023637f, 0x00000000000000000020002000036372, 0x00000000000000000020002000231387,
    0x00000000000000000000002000031393, 0x000000000000000000200020002313a3, 0x000000000000000000200020000213bb, 0x00000000000000053c700000002253c7,
    0x00000000000000053d300020002253d3, 0x00000000000000053e300020002253e3, 0x00000000000000053f300020002253f3, 0x000000000000000000200020002253f2,
    0x000000000000000540b000200022540b, 0x00000000000000094170000000229417, 0x000000000000000942b000000002942b, 0x00000000000000084350002000228435,
    0x00000000000000084350000000228435, 0x00000000000000084370002000228437, 0x00000000000000000020002000228432, 0x00000000000000084410002000028441,
    0x00000000000000084430002000228443, 0x00000000000000000020002000228442, 0x000000000000000845b000200022845b, 0x0000000000000000002846f00021846f,
    0x00000000000000000020002047500475, 0x00000000000000000020002047700477, 0x00000000000000000020002000000470, 0x00000000000000000000002048100481,
    0x00000000000000000020002048320483, 0x00000000000000000020002049120491, 0x00000000000000000020000049320493, 0x0000000000000000002000204a1304a1,
    0x0000000000000000000000204a3304a3, 0x0000000000000000002000204bb204bb, 0x000000000000000d4c7000200002d4c7, 0x0000000000000000002000000021d4c2,
    0x000000000000000d4d1000000021d4d1, 0x000000000000000d4d3000200001d4d3, 0x0000000000000000002000200021d4d2, 0x000000000000000d4e1000200021d4e1,
    0x000000000000000d4e1000200021d4e1, 0x000000000000000d4e3000000001d4e3, 0x0000000000000000002000200000d4e2, 0x000000000000000d4f1000000021d4f1,
    0x000000000000000d4f1000200021d4f1, 0x000000000000000d4f3000000021d4f3, 0x000000000000000d50b000200021d50b, 0x0000000000000000002000200001d502,
    0x0000000000000000000f51f00001f51f, 0x00000000000000000020527000210527, 0x00000000000000000020533000210533, 0x00000000000000000020549000010549,
    0x0000000000000000000054b00021054b, 0x00000000000000000020000000010540, 0x00000000000000000020000a5570a557, 0x00000000000000000000000a5610a561,
    0x00000000000000000020002a5610a561, 0x00000000000000000020000a5630a563, 0x00000000000000000000002a5790a579, 0x00000000000000000000002a57b0a57b,
    0x0000000000000000000000200020a572, 0x00000000000000000020000358503585, 0x00000000000000000020002358703587, 0x00000000000000000020002359303593,
    0x0000000000000000000000235a3135a3, 0x0000000000000000000000235b3135b3, 0x0000000000000000002000035c9135c9, 0x0000000000000000002000235c9135c9,
    0x0000000000000000002000235cb135cb, 0x000000000000000000000000000135c0, 0x000000000000000000200020000135c2, 0x000000000000000000200020002035c2,
    0x000000000000000000200000002035c2, 0x000000000000000000000020002035c2, 0x000000000000000000200020002035c2, 0x000000000000000000000000002035c2,
    0x000000000000000000200020002035c2, 0x000000000000000000000020002035c2, 0x000000000000000000000020002235c0, 0x000000000000000000200000000235c2,
    0x000000000000000000200020002235c2, 0x000000000000000000200020002235c2, 0x000000000000000000000020002235c0, 0x000000000000000000200020002235c2,
    0x000000000000000000200020002235c2, 0x000000000000000000200020002235c2, 0x000000000000000000000020000235c0, 0x000000000000000000200020002335c2,
    0x000000000000000000000020000335c2, 0x000000000000000000200020002335c2, 0x000000000000000000000020002335c2, 0x000000000000000000200020002335c2,
    0x000000000000000000200000002335c2, 0x000000000000000000000020002335c2, 0x000000000000000000200020002335c2, 0x000000000000000000200020002335c2,
    0x000000000000000000200000002335c2, 0x000000000000000000200020000035c0, 0x000000000000000000200020002035c2, 0x000000000000000000200020000035c0,
    0x000000000000000000000000000035c0, 0x000000000000000000000000002035c2, 0x000000000000000000200020000035c0, 0x000000000000000000200020000035c0,
    0x000000000000000000200020000035c0, 0x000000000000000000000020000035c0, 0x000000000000000000200000000035c0, 0x000000000000000000200000002035c2,
    0x000000000000000000200020000235c2, 0x000000000000000000000000002035c2, 0x000000000000000000000020002035c2, 0x000000000000000000200000002035c2,
    0x000000000000000000200000002035c2, 0x000000000000000000000000002235c0, 0x000000000000000000200020002235c2, 0x000000000000000000200020002235c2,
    0x000000000000000000000020002235c0, 0x000000000000000000200020002235c2, 0x000000000000000000200000002235c2, 0x000000000000000000200020002235c2,
    0x000000000000000000200020002235c2, 0x000000000000000000200020002235c2, 0x000000000000000000200020002235c2, 0x000000000000000000000020002235c0,
    0x000000000000000000000020000235c0, 0x000000000000000000200020000235c2, 0x000000000000000000200020002235c2, 0x000000000000000000200020002235c2,
    0x000000000000000000200020000235c2, 0x000000000000000000200020000235c2, 0x000000000000000000200020002235c2, 0x000000000000000000200020002335c2,
    0x000000000000000000200020000035c0, 0x000000000000000000200020002035c2, 0x000000000000000000200020000035c0, 0x000000000000000000200000000035c0,
    0x000000000000000000000020000035c0, 0x000000000000000000000000000035c0, 0x000000000000000000200020002035c2, 0x000000000000000000000020002035c2,
    0x000000000000000000000000002035c2, 0x000000000000000000200020002035c2, 0x000000000000000000200000000035c0, 0x000000000000000000000020002035c2,
];
// DISPOH: 220 cycles
#[rustfmt::skip]
const DISPOH: &[u128] = &[
    0x00000000000000000020000003710037, 0x00000000000000000020002004310043, 0x00000000000000000000000000210042, 0x00000000000000000000000005320053,
    0x00000000000000000000002006320063, 0x00000000000000000000002000200062, 0x00000000000000000020002007900079, 0x00000000000000000000002007b0007b,
    0x00000000000000000020002000200072, 0x00000000000000000020002000201087, 0x00000000000000000020002000211093, 0x000000000000000000200020002110a3,
    0x000000000000000000200020000110bb, 0x00000000000000000000002a0c51a0c5, 0x00000000000000000000002a0c71a0c7, 0x00000000000000000000002a0d31a0d3,
    0x00000000000000000020002a0e94a0e9, 0x00000000000000000020002a0eb4a0eb, 0x00000000000000060f700020002460f7, 0x000000000000000000200000000460f2,
    0x00000000000000061010000000246101, 0x00000000000000061030002000246103, 0x00000000000000000000002000246100, 0x00000000000000061190002000016119,
    0x000000000000000611b000200021611b, 0x00000000000000000020000000076112, 0x0000000000000000000000000027c12f, 0x00000000000000000008135000228135,
    0x00000000000000000028135000228135, 0x00000000000000000028135000238135, 0x00000000000000000028137000238137, 0x0000000000000000000814b00003814b,
    0x00000000000000000020002000048142, 0x00000000000000011570000000241157, 0x00000000000000011630002000001163, 0x00000000000000000020002000201162,
    0x00000000000000011710002000021171, 0x00000000000000011730002000221173, 0x000000000000000118b000200002118b, 0x00000000000000000025197000225197,
    0x000000000000000000051ab0002051ab, 0x000000000000000000000020002021bf, 0x000000000000000000200000000021b2, 0x00000000000000000000002e1c71e1c7,
    0x00000000000000000000002e1d91e1d9, 0x00000000000000000020002e1d91e1d9, 0x00000000000000000020002e1db1e1db, 0x00000000000000000020000a1e71a1e7,
    0x00000000000000000020002a1f11a1f1, 0x00000000000000000020002a1f31a1f3, 0x00000000000000000020002a2031a203, 0x00000000000000000000000a2131a213,
    0x00000000000000000000002a22b1a22b, 0x00000000000000000020000023510235, 0x00000000000000000020002023710237, 0x00000000000000000020002024310243,
    0x00000000000000000020002025340253, 0x00000000000000000020002026b4026b, 0x000000000000000d277000200004d277, 0x000000000000000d28b000200024d28b,
    0x0000000000000000002000200023d282, 0x0000000000000000002000200023a297, 0x0000000000000000000000200027a292, 0x0000000000000000002000200027a2a3,
    0x0000000000000000000000000007a2a2, 0x0000000000000000002000200027a2b3, 0x0000000000000000002000200024a2c3, 0x0000000000000000002000200004a2c2,
    0x0000000000000000002000000021a2db, 0x0000000000000000000000282e7182e7, 0x000000000000000000200000000182e0, 0x0000000000000000002000282f3182f3,
    0x00000000000000000020000830b1830b, 0x00000000000000000000002000048300, 0x000000000000000931f000000024931f, 0x00000000000000000020002000249312,
    0x000000000000000132f000200024132f, 0x00000000000000000020000000241322, 0x00000000000000000020337000020337, 0x0000000000000000002034b00022034b,
    0x00000000000000000020000000200342, 0x00000000000000000000002000001357, 0x00000000000000000020002000201363, 0x00000000000000000000002000201373,
    0x0000000000000000000000200020138b, 0x0000000000000000002000200000a397, 0x0000000000000000002000200000a392, 0x0000000000000000002000200020a3a3,
    0x0000000000000000002000000000a3a2, 0x0000000000000000000000200021a3b3, 0x0000000000000000000000200023a3c3, 0x0000000000000000000000200003a3db,
    0x0000000000000000002000000003f3e7, 0x0000000000000000000000200003f3f3, 0x0000000000000000002000200023f403, 0x0000000000000000002000200023f413,
    0x0000000000000000002000200023f412, 0x0000000000000000000000200023f42b, 0x00000000000000000027435000227435, 0x00000000000000000027435000247435,
    0x00000000000000000007437000247437, 0x00000000000000000027449000247449, 0x0000000000000000002744b00024744b, 0x00000000000000000020002000047442,
    0x00000000000000084550002000248455, 0x00000000000000084550002000248455, 0x00000000000000084550002000238455, 0x00000000000000084570002000038457,
    0x00000000000000084690002000238469, 0x00000000000000084690002000238469, 0x000000000000000846b000200023846b, 0x00000000000000000000002000238462,
    0x00000000000000000020002000233477, 0x00000000000000000020000000233483, 0x0000000000000000002000200023349b, 0x000000000000000000200020000324a7,
    0x000000000000000000200020002324b3, 0x000000000000000000000000002324cb, 0x0000000000000000002000200023f4d7, 0x0000000000000000002000200024f4e3,
    0x0000000000000000000000000021f4fb, 0x0000000000000000000000200020f4f2, 0x0000000000000000002000000000f4f2, 0x0000000000000000000000200002f4f2,
    0x0000000000000000002000200022f4f2, 0x0000000000000000002000200022f4f2, 0x0000000000000000002000000022f4f0, 0x0000000000000000002000000022f4f0,
    0x0000000000000000002000000022f4f0, 0x0000000000000000002000000022f4f0, 0x0000000000000000002000000022f4f0, 0x0000000000000000002000200002f4f2,
    0x0000000000000000002000200020f4f2, 0x0000000000000000002000200021f4f2, 0x0000000000000000002000200021f4f2, 0x0000000000000000002000000021f4f2,
    0x0000000000000000002000200021f4f2, 0x0000000000000000002000000021f4f2, 0x0000000000000000002000200021f4f2, 0x0000000000000000000000200021f4f2,
    0x0000000000000000002000200021f4f2, 0x0000000000000000000000200021f4f2, 0x0000000000000000002000000021f4f2, 0x0000000000000000000000200001f4f0,
    0x0000000000000000002000200021f4f2, 0x0000000000000000002000000001f4f0, 0x0000000000000000000000200021f4f2, 0x0000000000000000000000200021f4f2,
    0x0000000000000000002000200020f4f2, 0x0000000000000000002000000020f4f2, 0x0000000000000000002000200020f4f2, 0x0000000000000000000000200020f4f2,
    0x0000000000000000000000000000f4f2, 0x0000000000000000002000200020f4f2, 0x0000000000000000000000200020f4f2, 0x0000000000000000000000200020f4f2,
    0x0000000000000000002000200004f4f2, 0x0000000000000000002000000004f4f2, 0x0000000000000000002000200024f4f2, 0x0000000000000000002000200024f4f2,
    0x0000000000000000002000200024f4f2, 0x0000000000000000002000200022f4f2, 0x0000000000000000000000200022f4f2, 0x0000000000000000002000200022f4f2,
    0x0000000000000000002000200002f4f2, 0x0000000000000000002000200024f4f2, 0x0000000000000000002000200004f4f2, 0x0000000000000000000000000024f4f0,
    0x0000000000000000002000200024f4f2, 0x0000000000000000002000200027f4f2, 0x0000000000000000002000200027f4f2, 0x0000000000000000002000200022f4f2,
    0x0000000000000000002000200022f4f2, 0x0000000000000000002000000022f4f0, 0x0000000000000000002000000002f4f0, 0x0000000000000000002000200022f4f2,
    0x0000000000000000002000200002f4f2, 0x0000000000000000002000200022f4f2, 0x0000000000000000000000000022f4f0, 0x0000000000000000002000200027f4f2,
    0x0000000000000000002000000027f4f2, 0x0000000000000000002000000027f4f2, 0x0000000000000000002000200027f4f2, 0x0000000000000000002000200021f4f2,
    0x0000000000000000000000200021f4f2, 0x0000000000000000000000000021f4f2, 0x0000000000000000000000200001f4f0, 0x0000000000000000002000000021f4f2,
    0x0000000000000000000000200003f4f2, 0x0000000000000000002000200022f4f2, 0x0000000000000000000000200023f4f2, 0x0000000000000000002000200023f4f2,
    0x0000000000000000002000000003f4f2, 0x0000000000000000002000000023f4f2, 0x0000000000000000000000200024f4f0, 0x0000000000000000002000200024f4f2,
    0x0000000000000000000000000024f4f0, 0x0000000000000000000000200023f4f2, 0x0000000000000000000000200023f4f2, 0x0000000000000000002000200023f4f2,
    0x0000000000000000002000200003f4f2, 0x0000000000000000000000000023f4f2, 0x0000000000000000002000200003f4f2, 0x0000000000000000002000200022f4f2,
    0x0000000000000000002000200027f4f2, 0x0000000000000000000000000007f4f2, 0x0000000000000000000000000027f4f2, 0x0000000000000000002000200027f4f2,
    0x0000000000000000000000000007f4f2, 0x0000000000000000002000200027f4f2, 0x0000000000000000002000200007f4f2, 0x0000000000000000002000000020f4f2,
    0x0000000000000000002000200000f4f2, 0x0000000000000000000000200000f4f2, 0x0000000000000000002000000020f4f2, 0x0000000000000000002000200000f4f2,
    0x0000000000000000002000200020f4f2, 0x0000000000000000002000200020f4f2, 0x0000000000000000002000000020f4f2, 0x0000000000000000002000000020f4f2,
];
// PFIFO4: 240 cycles
#[rustfmt::skip]
const PFIFO4: &[u128] = &[
    0x00000000000000000000000000000057, 0x00000000000000000000000000000063, 0x0000000000000000000000000000007b, 0x00000000000000000000000000560072,
    0x0000000000000000000000000056f087, 0x0000000000000000000000000056f080, 0x0000000000000000000000000057f091, 0x0000000000000000000000000063f093,
    0x000000000000000000000000007bf0a3, 0x0000000000000000000000000001f0a2, 0x0000000000000000000000000001f0bb, 0x000000000000000000000000f086f0b0,
    0x000000000000000000000000f08790c5, 0x000000000000000000000000f09290c7, 0x000000000000000000000000f09390d1, 0x000000000000000000000000f0a290d3,
    0x000000000000000000000000f0a390e1, 0x000000000000000000000000f0ba90e3, 0x000000000000000000000000f0ba90f9, 0x000000000000000000000000f0ba90f9,
    0x000000000000000000000000f0ba90f9, 0x000000000000000000000000f0ba90f9, 0x000000000000000000000000f0ba90f9, 0x000000000000000000000000f0bb90f9,
    0x000000000000000000000000000090fb, 0x00000000000000000000000090c690f0, 0x00000000000000000000000090c66105, 0x00000000000000000000000090c76105,
    0x00000000000000000000000090d36107, 0x00000000000000000000000090e36113, 0x00000000000000000000000090fa6112, 0x00000000000000000000000090fa612b,
    0x00000000000000000000000090fa6120, 0x00000000000000000000000090fa5135, 0x00000000000000000000000090fb5135, 0x00000000000000000000000061075137,
    0x00000000000000000000000061135143, 0x000000000000000000000000612b5153, 0x00000000000000000000000000005152, 0x0000000000000000000000000000516b,
    0x00000000000000000000000051365160, 0x00000000000000000000000051365160, 0x00000000000000000000000051365160, 0x00000000000000000000000051376175,
    0x00000000000000000000000051436177, 0x00000000000000000000000051536172, 0x000000000000000000000000516a6183, 0x000000000000000000000000516b619b,
    0x0000000000000000000000006177e1af, 0x0000000000000000000000006182e1a2, 0x0000000000000000000000006182d1bf, 0x000000000000000000000000618261c5,
    0x000000000000000000000000618261c5, 0x000000000000000000000000618361c5, 0x000000000000000000000000619b61c5, 0x000000000000000000000000e1ae61c7,
    0x000000000000000000000000e1ae61d3, 0x000000000000000000000000e1ae61e9, 0x000000000000000000000000e1ae61e9, 0x000000000000000000000000e1af61e9,
    0x000000000000000000000000d1be61eb, 0x000000000000000000000000d1bf61e0, 0x00000000000000000000000061c761f7, 0x00000000000000000000000061d261f2,
    0x00000000000000000000000061d26203, 0x00000000000000000000000061d26219, 0x00000000000000000000000061d36219, 0x00000000000000000000000061ea621b,
    0x00000000000000000000000061ea6210, 0x00000000000000000000000061eba225, 0x00000000000000000000000061f6a227, 0x00000000000000000000000061f6a231,
    0x00000000000000000000000061f7a231, 0x0000000000000000000000006202a233, 0x0000000000000000000000006202a241, 0x0000000000000000000000006203a241,
    0x000000000000000000000000621ba243, 0x0000000000000000000000000000a25b, 0x000000000000000000000000a2270265, 0x000000000000000000000000a2330267,
    0x000000000000000000000000a2430273, 0x000000000000000000000000a25a0272, 0x000000000000000000000000a25b028b, 0x00000000000000000000000002667297,
    0x000000000000000000000000026672a9, 0x000000000000000000000000026772a9, 0x000000000000000000000000027372ab, 0x000000000000000000000000028a72a2,
    0x000000000000000000000000028ae2bf, 0x000000000000000000000000028ae2b0, 0x000000000000000000000000028b22c5, 0x000000000000000000000000729722c7,
    0x00000000000000000000000072aa22db, 0x00000000000000000000000072aa22d0, 0x00000000000000000000000072ab42e5, 0x000000000000000000000000e2bf42e7,
    0x00000000000000000000000022c742f3, 0x00000000000000000000000022da4303, 0x00000000000000000000000022db4319, 0x0000000000000000000000000000431b,
    0x00000000000000000000000042e64310, 0x00000000000000000000000042e74310, 0x00000000000000000000000042f34312, 0x0000000000000000000000004302d327,
    0x0000000000000000000000004303d322, 0x000000000000000000000000431ad333, 0x000000000000000000000000431ad343, 0x000000000000000000000000431bd359,
    0x0000000000000000000000000001d35b, 0x000000000000000000000000d3271365, 0x000000000000000000000000d3331367, 0x000000000000000000000000d342137b,
    0x000000000000000000000000d342838d, 0x000000000000000000000000d342838d, 0x000000000000000000000000d343838d, 0x000000000000000000000000d35a838f,
    0x000000000000000000000000d35b3395, 0x00000000000000000000000013673397, 0x000000000000000000000000137a33a3, 0x000000000000000000000000137a33a0,
    0x000000000000000000000000137a33b1, 0x000000000000000000000000137b33b1, 0x000000000000000000000000838e33b3, 0x000000000000000000000000838f33c9,
    0x000000000000000000000000000033cb, 0x0000000000000000000000003396e3dd, 0x0000000000000000000000003396e3dd, 0x0000000000000000000000003396e3dd,
    0x0000000000000000000000003397e3dd, 0x00000000000000000000000033a3e3df, 0x00000000000000000000000033b303e7, 0x00000000000000000000000033ca03f3,
    0x00000000000000000000000033ca0401, 0x00000000000000000000000033cb0401, 0x000000000000000000000000e3df0403, 0x0000000000000000000000000001041b,
    0x00000000000000000000000003e60410, 0x00000000000000000000000003e6e42d, 0x00000000000000000000000003e7e42d, 0x00000000000000000000000003f2e42f,
    0x00000000000000000000000003f2e420, 0x00000000000000000000000003f26435, 0x00000000000000000000000003f36435, 0x00000000000000000000000004036437,
    0x000000000000000000000000041a644b, 0x000000000000000000000000041b6440, 0x000000000000000000000000e42f6442, 0x00000000000000000000000064366442,
    0x00000000000000000000000064365457, 0x00000000000000000000000064365463, 0x00000000000000000000000064375460, 0x000000000000000000000000644a547b,
    0x000000000000000000000000644b9485, 0x00000000000000000000000054569487, 0x00000000000000000000000054569491, 0x00000000000000000000000054579491,
    0x00000000000000000000000054639493, 0x000000000000000000000000547b94ab, 0x000000000000000000000000948694a2, 0x000000000000000000000000948794a2,
    0x000000000000000000000000949294a2, 0x000000000000000000000000949384b7, 0x00000000000000000000000094ab84c3, 0x000000000000000000000000000184d3,
    0x000000000000000000000000000184eb, 0x00000000000000000000000084b624f5, 0x00000000000000000000000084b624f5, 0x00000000000000000000000084b724f5,
    0x00000000000000000000000084c324f7, 0x00000000000000000000000084d3250b, 0x00000000000000000000000084eba517, 0x00000000000000000000000024f6a523,
    0x00000000000000000000000024f6a531, 0x00000000000000000000000024f6a531, 0x00000000000000000000000024f6a531, 0x00000000000000000000000024f7a531,
    0x000000000000000000000000250aa533, 0x000000000000000000000000250aa549, 0x000000000000000000000000250ba549, 0x0000000000000000000000000001a54b,
    0x000000000000000000000000a5177555, 0x000000000000000000000000a5227557, 0x000000000000000000000000a5237561, 0x000000000000000000000000a5327563,
    0x000000000000000000000000a5337579, 0x000000000000000000000000a54b757b, 0x00000000000000000000000075571587, 0x00000000000000000000000075631593,
    0x000000000000000000000000757b1592, 0x000000000000000000000000000015ab, 0x000000000000000000000000158715a2, 0x000000000000000000000000159365b7,
    0x00000000000000000000000015ab65b2, 0x000000000000000000000000000065cb, 0x00000000000000000000000065b7e5df, 0x00000000000000000000000065cbe5d2,
    0x000000000000000000000000e5df05e7, 0x000000000000000000000000000005f3, 0x00000000000000000000000000010603, 0x0000000000000000000000000000061b,
    0x00000000000000000000000005e70610, 0x00000000000000000000000005f2262f, 0x00000000000000000000000005f32620, 0x0000000000000000000000000602163f,
    0x00000000000000000000000006031630, 0x000000000000000000000000061a1630, 0x000000000000000000000000061b1630, 0x000000000000000000000000262f4647,
    0x000000000000000000000000163f4642, 0x00000000000000000000000000004653, 0x0000000000000000000000000001466b, 0x00000000000000000000000046464662,
    0x0000000000000000000000004647d677, 0x0000000000000000000000004653d68b, 0x000000000000000000000000466ad682, 0x000000000000000000000000466bd682,
    0x000000000000000000000000d677d682, 0x000000000000000000000000d68b4697, 0x000000000000000000000000000046a3, 0x000000000000000000000000000146b3,
    0x000000000000000000000000000046cb, 0x000000000000000000000000469776d5, 0x00000000000000000000000046a276d7, 0x00000000000000000000000046a276e1,
    0x00000000000000000000000046a376e1, 0x00000000000000000000000046b276e3, 0x00000000000000000000000046b376f1, 0x00000000000000000000000046ca76f3,
    0x00000000000000000000000046ca7709, 0x00000000000000000000000046cb7709, 0x0000000000000000000000000001770b, 0x00000000000000000000000076d67700,
    0x00000000000000000000000076d67700, 0x00000000000000000000000076d77700, 0x00000000000000000000000076e37702, 0x00000000000000000000000076f27702,
    0x00000000000000000000000076f37702, 0x000000000000000000000000770a7702, 0x000000000000000000000000770b7702, 0x00000000000000000000000000007702,
];
// PFIFOB: 240 cycles
#[rustfmt::skip]
const PFIFOB: &[u128] = &[
    0x00000000000000000000000000000002, 0x0000000000000000000000000000f05f, 0x00000000000000000000000000008067, 0x000000000000000000000000f05e8062,
    0x000000000000000000000000f05e8073, 0x000000000000000000000000f05e8072, 0x000000000000000000000000f05f8083, 0x0000000000000000000000000001809b,
    0x00000000000000000000000000018092, 0x0000000000000000000000008067f0a7, 0x0000000000000000000000008073f0b3, 0x0000000000000000000000008083f0c3,
    0x000000000000000000000000809af0c2, 0x000000000000000000000000809af0db, 0x000000000000000000000000809a40e5, 0x000000000000000000000000809a40e5,
    0x000000000000000000000000809b40e5, 0x000000000000000000000000f0a740e7, 0x000000000000000000000000f0b340f3, 0x000000000000000000000000f0c3410b,
    0x000000000000000000000000f0dbc117, 0x00000000000000000000000040e6c123, 0x00000000000000000000000040e7c131, 0x00000000000000000000000040f3c133,
    0x000000000000000000000000410bc132, 0x0000000000000000000000000001c14b, 0x0000000000000000000000000001215f, 0x000000000000000000000000c117c165,
    0x000000000000000000000000c123c167, 0x000000000000000000000000c132c173, 0x000000000000000000000000c132c189, 0x000000000000000000000000c133c189,
    0x000000000000000000000000c14ac18b, 0x000000000000000000000000c14bc180, 0x000000000000000000000000215e4197, 0x000000000000000000000000215e4190,
    0x000000000000000000000000215e41a9, 0x000000000000000000000000215f41a9, 0x000000000000000000000000c16741ab, 0x000000000000000000000000c17341a2,
    0x000000000000000000000000c18a31b7, 0x000000000000000000000000c18a31cb, 0x000000000000000000000000c18a31c0, 0x000000000000000000000000c18bf1d5,
    0x0000000000000000000000004196f1d7, 0x0000000000000000000000004197f1e1, 0x00000000000000000000000041aaf1e3, 0x00000000000000000000000041abf1f9,
    0x00000000000000000000000031b6f1fb, 0x00000000000000000000000031b7a20d, 0x00000000000000000000000031cba20f, 0x000000000000000000000000f1d7a202,
    0x000000000000000000000000f1e3a202, 0x000000000000000000000000f1faa202, 0x000000000000000000000000f1fb1217, 0x000000000000000000000000a20f1212,
    0x0000000000000000000000000000122b, 0x00000000000000000000000000017237, 0x00000000000000000000000012177232, 0x000000000000000000000000122a7243,
    0x000000000000000000000000122b7242, 0x00000000000000000000000000017253, 0x0000000000000000000000000001726b, 0x00000000000000000000000000017262,
    0x0000000000000000000000007236f277, 0x0000000000000000000000007236f281, 0x0000000000000000000000007237f281, 0x0000000000000000000000007242f283,
    0x0000000000000000000000007242f291, 0x0000000000000000000000007243f291, 0x0000000000000000000000007253f293, 0x000000000000000000000000726af2ab,
    0x000000000000000000000000726a32b5, 0x000000000000000000000000726b32b5, 0x000000000000000000000000f27732b7, 0x000000000000000000000000f28232c3,
    0x000000000000000000000000f28332d9, 0x000000000000000000000000f29232db, 0x000000000000000000000000f29342e5, 0x000000000000000000000000f2ab42e7,
    0x00000000000000000000000032b642f3, 0x00000000000000000000000032b64301, 0x00000000000000000000000032b64301, 0x00000000000000000000000032b64301,
    0x00000000000000000000000032b74301, 0x00000000000000000000000032c34303, 0x00000000000000000000000032db431b, 0x00000000000000000000000000014312,
    0x00000000000000000000000042e74312, 0x00000000000000000000000042f34312, 0x00000000000000000000000043033327, 0x000000000000000000000000431b3333,
    0x00000000000000000000000000013332, 0x0000000000000000000000000000334b, 0x00000000000000000000000000013342, 0x00000000000000000000000033263357,
    0x0000000000000000000000003327336b, 0x0000000000000000000000003332637f, 0x00000000000000000000000033336370, 0x000000000000000000000000334b6372,
    0x00000000000000000000000033566372, 0x0000000000000000000000003356a387, 0x0000000000000000000000003357a393, 0x000000000000000000000000336ba3a3,
    0x000000000000000000000000637ea3bb, 0x000000000000000000000000637f53c5, 0x000000000000000000000000a38653c7, 0x000000000000000000000000a38753d1,
    0x000000000000000000000000a39253d3, 0x000000000000000000000000a39353e1, 0x000000000000000000000000a3a353e3, 0x000000000000000000000000a3ba53fb,
    0x000000000000000000000000a3ba7405, 0x000000000000000000000000a3bb7405, 0x00000000000000000000000053c77407, 0x00000000000000000000000053d27413,
    0x00000000000000000000000053d27429, 0x00000000000000000000000053d37429, 0x00000000000000000000000053e2742b, 0x00000000000000000000000053e3d435,
    0x00000000000000000000000053fbd437, 0x0000000000000000000000007407d443, 0x0000000000000000000000007413d453, 0x000000000000000000000000742bd452,
    0x0000000000000000000000000000d46b, 0x0000000000000000000000000000d462, 0x000000000000000000000000d4360477, 0x000000000000000000000000d4370470,
    0x000000000000000000000000d443048b, 0x000000000000000000000000d453f49f, 0x000000000000000000000000d46a44a7, 0x000000000000000000000000d46a44b9,
    0x000000000000000000000000d46a44b9, 0x000000000000000000000000d46a44b9, 0x000000000000000000000000d46b44b9, 0x000000000000000000000000047644bb,
    0x0000000000000000000000000477e4c5, 0x000000000000000000000000048be4c7, 0x000000000000000000000000f49fe4c2, 0x00000000000000000000000044a6e4db,
    0x00000000000000000000000044a704e7, 0x00000000000000000000000044ba04f3, 0x00000000000000000000000044ba04f0, 0x00000000000000000000000044bb0509,
    0x000000000000000000000000e4c6050b, 0x000000000000000000000000e4c70500, 0x000000000000000000000000e4db0502, 0x00000000000000000000000004e60502,
    0x00000000000000000000000004e6151f, 0x00000000000000000000000004e71512, 0x00000000000000000000000004f31512, 0x000000000000000000000000050a1512,
    0x000000000000000000000000050ae527, 0x000000000000000000000000050be53b, 0x000000000000000000000000151fe532, 0x000000000000000000000000e527e532,
    0x000000000000000000000000e53be532, 0x00000000000000000000000000016547, 0x00000000000000000000000000006553, 0x00000000000000000000000000006552,
    0x00000000000000000000000000006563, 0x0000000000000000000000000001657b, 0x00000000000000000000000000016572, 0x00000000000000000000000065462587,
    0x00000000000000000000000065472591, 0x00000000000000000000000065532593, 0x00000000000000000000000065632592, 0x000000000000000000000000657b25a3,
    0x000000000000000000000000000125bb, 0x000000000000000000000000000125b2, 0x000000000000000000000000258725c7, 0x000000000000000000000000259325d3,
    0x00000000000000000000000025a225e3, 0x00000000000000000000000025a225e0, 0x00000000000000000000000025a225f9, 0x00000000000000000000000025a325f9,
    0x00000000000000000000000025bb25fb, 0x000000000000000000000000000025f2, 0x00000000000000000000000025c725f2, 0x00000000000000000000000025d225f2,
    0x00000000000000000000000025d37607, 0x00000000000000000000000025e27613, 0x00000000000000000000000025e37623, 0x00000000000000000000000025fa763b,
    0x00000000000000000000000025fa464d, 0x00000000000000000000000025fb464d, 0x0000000000000000000000007607464f, 0x00000000000000000000000076134657,
    0x0000000000000000000000007623466b, 0x000000000000000000000000763b1677, 0x000000000000000000000000464f1683, 0x0000000000000000000000004657169b,
    0x000000000000000000000000466a1692, 0x000000000000000000000000466b1692, 0x00000000000000000000000016771692, 0x000000000000000000000000168286a7,
    0x000000000000000000000000168386bb, 0x000000000000000000000000169b86b2, 0x00000000000000000000000086a786b2, 0x00000000000000000000000086ba86b2,
    0x00000000000000000000000086bb86c7, 0x000000000000000000000000000186d3, 0x000000000000000000000000000186eb, 0x0000000000000000000000000000d6f7,
    0x00000000000000000000000086c7d70b, 0x00000000000000000000000086d3d702, 0x00000000000000000000000086ead702, 0x00000000000000000000000086ead702,
    0x00000000000000000000000086ebd702, 0x000000000000000000000000d6f6d702, 0x000000000000000000000000d6f7d702, 0x000000000000000000000000d70bd702,
    0x0000000000000000000000000000d702, 0x0000000000000000000000000001d702, 0x0000000000000000000000000000d702, 0x0000000000000000000000000001d702,
    0x0000000000000000000000000001d702, 0x0000000000000000000000000001d702, 0x0000000000000000000000000001d702, 0x0000000000000000000000000000d702,
    0x0000000000000000000000000000d702, 0x0000000000000000000000000001d702, 0x0000000000000000000000000001d702, 0x0000000000000000000000000001d702,
    0x0000000000000000000000000001d702, 0x0000000000000000000000000001d702, 0x0000000000000000000000000001d702, 0x0000000000000000000000000000d702,
    0x0000000000000000000000000001d702, 0x0000000000000000000000000001d702, 0x0000000000000000000000000000d702, 0x0000000000000000000000000001d702,
    0x0000000000000000000000000001d702, 0x0000000000000000000000000001d702, 0x0000000000000000000000000000d702, 0x0000000000000000000000000001d702,
    0x0000000000000000000000000000d702, 0x0000000000000000000000000001d702, 0x0000000000000000000000000000d702, 0x0000000000000000000000000001d702,
];
// PFIFO1: 240 cycles
#[rustfmt::skip]
const PFIFO1: &[u128] = &[
    0x00000000000000000000000000000002, 0x0000000000000000000000000000705f, 0x000000000000000000000000705e606d, 0x000000000000000000000000705e606d,
    0x000000000000000000000000705e606d, 0x000000000000000000000000705e606d, 0x000000000000000000000000705f606f, 0x000000000000000000000000606fc07f,
    0x000000000000000000000000c07fc072, 0x0000000000000000000000000001c072, 0x0000000000000000000000000001c072, 0x0000000000000000000000000000308f,
    0x000000000000000000000000308fc09f, 0x000000000000000000000000c09fc092, 0x0000000000000000000000000001c0af, 0x000000000000000000000000c0af40bf,
    0x00000000000000000000000040bfd0cf, 0x000000000000000000000000d0ced0c0, 0x000000000000000000000000d0cfa0df, 0x000000000000000000000000a0dfa0d2,
    0x0000000000000000000000000001a0d2, 0x0000000000000000000000000001a0d2, 0x000000000000000000000000000120ef, 0x00000000000000000000000020efd0ff,
    0x000000000000000000000000d0ffd0f2, 0x0000000000000000000000000001e10f, 0x000000000000000000000000e10ee100, 0x000000000000000000000000e10fe102,
    0x0000000000000000000000000000e102, 0x0000000000000000000000000000911f, 0x000000000000000000000000911f9112, 0x0000000000000000000000000000d12f,
    0x000000000000000000000000d12f913f, 0x000000000000000000000000913e9130, 0x000000000000000000000000913f9132, 0x00000000000000000000000000019132,
    0x0000000000000000000000000000114f, 0x000000000000000000000000114e715d, 0x000000000000000000000000114e715d, 0x000000000000000000000000114e715d,
    0x000000000000000000000000114f715f, 0x000000000000000000000000715f616f, 0x000000000000000000000000616e6160, 0x000000000000000000000000616ef17d,
    0x000000000000000000000000616ef17d, 0x000000000000000000000000616ff17f, 0x000000000000000000000000f17fa18f, 0x000000000000000000000000a18fc19f,
    0x000000000000000000000000c19e51ad, 0x000000000000000000000000c19f51af, 0x00000000000000000000000051af51a2, 0x0000000000000000000000000001d1bf,
    0x000000000000000000000000d1bf91cf, 0x00000000000000000000000091cf51df, 0x00000000000000000000000051de91ed, 0x00000000000000000000000051de91ed,
    0x00000000000000000000000051df91ef, 0x00000000000000000000000091ef11ff, 0x00000000000000000000000011fe520d, 0x00000000000000000000000011fe520d,
    0x00000000000000000000000011ff520f, 0x000000000000000000000000520e5200, 0x000000000000000000000000520e521d, 0x000000000000000000000000520f521f,
    0x000000000000000000000000521f722f, 0x000000000000000000000000722e7220, 0x000000000000000000000000722f7222, 0x00000000000000000000000000017222,
    0x0000000000000000000000000000223f, 0x000000000000000000000000223f2232, 0x00000000000000000000000000012232, 0x00000000000000000000000000002232,
    0x0000000000000000000000000001824f, 0x000000000000000000000000824e225d, 0x000000000000000000000000824e225d, 0x000000000000000000000000824e225d,
    0x000000000000000000000000824f225f, 0x000000000000000000000000225fe26f, 0x000000000000000000000000e26ee260, 0x000000000000000000000000e26f827f,
    0x000000000000000000000000827fa28f, 0x000000000000000000000000a28fa282, 0x0000000000000000000000000001a282, 0x0000000000000000000000000001a282,
    0x0000000000000000000000000001629f, 0x000000000000000000000000629e12ad, 0x000000000000000000000000629e12ad, 0x000000000000000000000000629f12af,
    0x00000000000000000000000012af12a2, 0x000000000000000000000000000012a2, 0x000000000000000000000000000112a2, 0x0000000000000000000000000001b2bf,
    0x000000000000000000000000b2bfe2cf, 0x000000000000000000000000e2cee2c0, 0x000000000000000000000000e2cee2c0, 0x000000000000000000000000e2cee2c0,
    0x000000000000000000000000e2cee2c0, 0x000000000000000000000000e2cee2c0, 0x000000000000000000000000e2cfe2c2, 0x0000000000000000000000000000e2c2,
    0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000000e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2,
    0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000000e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2,
    0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2,
    0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000000e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000000e2c2,
    0x0000000000000000000000000000e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000000e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000000e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000000e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2,
    0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2,
    0x0000000000000000000000000000e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2, 0x0000000000000000000000000000e2c2,
    0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000000e2c2,
    0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2, 0x0000000000000000000000000001e2c2,
];
