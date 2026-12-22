//! Tests for `ratchet_stdlib::gearbox`: directed contract
//! tests, randomized tests against independent golden
//! models (bitstream queue for Gearbox, accumulation
//! models for Pack/UpConverter), schedule-seed invariance,
//! and replay of stimulus/expected traces captured from
//! the original LiteX blocks (Migen-generated Verilog,
//! Icarus Verilog). See the module docs in
//! `src/gearbox.rs` for the judge method and contracts
//! (all E-class; stale Pack chunks / UpConverter slices
//! beyond the token count masked in replay).
//!
//! Replay result (2026-12-22): PASS — Gearbox 8->12
//! msb-first, 12->8 lsb-first, 10->2 lsb-first, 3->5
//! msb-first, 240 cycles each (sink stalls 89/150/203/15,
//! push+pop same-cycle 12/22/15/65); Pack n=3 both chunk
//! orders 240 cycles each; Converter 8->24 both chunk
//! orders 240 cycles each (token counts 1/2/3 exercised),
//! all matching the CL replay cycle by cycle, ready
//! included.

use ratchet::{bind, Bits, Caller, ExternalId, Sim};
use ratchet_stdlib::gearbox::{gearbox_lcm, GearboxCL, PackCL, UpConverterCL};
use ratchet_stdlib::packet::PacketBeat;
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

fn random_packets(rng: &mut Lcg, n: usize, max_len: u64, base: u64) -> VecDeque<(u64, Beat)> {
    let mut q = VecDeque::new();
    let mut ctr = base;
    for _ in 0..n {
        let len = 1 + rng.below(max_len);
        let tag = rng.below(16);
        for i in 0..len {
            let gap = if i == 0 { rng.below(3) } else { rng.below(2) };
            q.push_back((gap, beat(i == 0, i == len - 1, ctr & 0xff, tag)));
            ctr += 1;
        }
    }
    q
}

// ============================ gearbox harness ============================

struct GearH<const I: usize, const O: usize, const LCM: usize, const MSB: bool> {
    sim: Sim,
    enq: Caller<Bits<I>, ()>,
    enq_id: ExternalId,
    deq: Caller<(), Bits<O>>,
    deq_id: ExternalId,
    peek: Caller<(), Bits<O>>,
    peek_id: ExternalId,
    level: Caller<(), u32>,
    level_id: ExternalId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct GearObs {
    ready: bool,
    accepted: bool,
    peek: Option<u64>,
    deq: Option<u64>,
    level: u32,
}

impl<const I: usize, const O: usize, const LCM: usize, const MSB: bool> GearH<I, O, LCM, MSB> {
    fn new(seed: Option<u64>) -> Self {
        let mut sim = Sim::new();
        if let Some(s) = seed {
            sim.set_sched_seed(s);
        }
        let comp = sim.add(GearboxCL::<I, O, LCM, MSB>::construct());
        let mut enq = Caller::unbound();
        bind(&mut enq, &comp, GearboxCL::<I, O, LCM, MSB>::enq_ref());
        let enq_id = sim.declare_external(&enq);
        let mut deq = Caller::unbound();
        bind(&mut deq, &comp, GearboxCL::<I, O, LCM, MSB>::deq_ref());
        let deq_id = sim.declare_external(&deq);
        let mut peek = Caller::unbound();
        bind(&mut peek, &comp, GearboxCL::<I, O, LCM, MSB>::peek_ref());
        let peek_id = sim.declare_external(&peek);
        let mut level = Caller::unbound();
        bind(&mut level, &comp, GearboxCL::<I, O, LCM, MSB>::level_ref());
        let level_id = sim.declare_external(&level);
        sim.elaborate().expect("elaborate gearbox");
        GearH {
            sim,
            enq,
            enq_id,
            deq,
            deq_id,
            peek,
            peek_id,
            level,
            level_id,
        }
    }

    fn cycle(&mut self, valid: Option<u64>, ready: bool) -> GearObs {
        let mut obs = GearObs {
            ready: false,
            accepted: false,
            peek: None,
            deq: None,
            level: 0,
        };
        {
            let enq = &self.enq;
            let deq = &self.deq;
            let peek = &self.peek;
            let level = &self.level;
            let mut pe = || {
                obs.ready = enq.rdy();
                if let Some(v) = valid {
                    obs.accepted = enq.try_call(Bits::<I>::from_u64(v)).is_some();
                }
            };
            let mut pd = || {
                if ready {
                    obs.deq = deq.try_call(()).map(|b| b.to_u64());
                }
            };
            let mut pp = || obs.peek = peek.try_call(()).map(|b| b.to_u64());
            let mut pl = || obs.level = level.try_call(()).unwrap();
            self.sim.tick_parts(&mut [
                (self.enq_id, &mut pe),
                (self.deq_id, &mut pd),
                (self.peek_id, &mut pp),
                (self.level_id, &mut pl),
            ]);
        }
        obs
    }
}

#[test]
fn gearbox_lcm_values() {
    assert_eq!(gearbox_lcm(8, 12), 24);
    assert_eq!(gearbox_lcm(12, 8), 24);
    assert_eq!(gearbox_lcm(10, 2), 20);
    assert_eq!(gearbox_lcm(2, 10), 20);
    assert_eq!(gearbox_lcm(3, 5), 15);
    assert_eq!(gearbox_lcm(5, 5), 10);
    assert_eq!(gearbox_lcm(8, 8), 16);
    assert_eq!(gearbox_lcm(1, 7), 14);
    assert_eq!(gearbox_lcm(7, 1), 14);
    assert_eq!(gearbox_lcm(4, 6), 12);
}

#[test]
fn gearbox_msb_first_stream_and_ready_boundary() {
    let mut h = GearH::<8, 12, 24, true>::new(None);
    // Push 0xAB: level 8 < 12, no output yet.
    let o = h.cycle(Some(0xAB), true);
    assert_eq!(
        (o.ready, o.accepted, o.peek, o.level),
        (true, true, None, 0)
    );
    // Push 0xCD: level 16 next; ready during this cycle is
    // level(8) < 16.
    let o = h.cycle(Some(0xCD), false);
    assert_eq!((o.ready, o.accepted, o.level), (true, true, 8));
    // Level 16: ready = 16 < 16 = false (exact-fill beat
    // refused, and a same-cycle pop does not refill).
    // Output head is the first 12 stream bits 0xABC.
    let o = h.cycle(Some(0xEF), true);
    assert_eq!(
        (o.ready, o.accepted, o.peek, o.deq, o.level),
        (false, false, Some(0xABC), Some(0xABC), 16)
    );
    // Level 4: push 0xEF, level 12 next, head 0xDEF.
    let o = h.cycle(Some(0xEF), true);
    assert_eq!(
        (o.ready, o.accepted, o.peek, o.level),
        (true, true, None, 4)
    );
    let o = h.cycle(None, true);
    assert_eq!((o.peek, o.deq, o.level), (Some(0xDEF), Some(0xDEF), 12));
    let o = h.cycle(None, true);
    assert_eq!((o.peek, o.level), (None, 0));
}

// ============================ pack harness ============================

struct PackH<const N: usize, const REV: bool> {
    sim: Sim,
    enq: Caller<Beat, ()>,
    enq_id: ExternalId,
    deq: Caller<(), PacketBeat<[Option<u64>; N], u64>>,
    deq_id: ExternalId,
    peek: Caller<(), PacketBeat<[Option<u64>; N], u64>>,
    peek_id: ExternalId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PackObs<const N: usize> {
    ready: bool,
    accepted: bool,
    peek: Option<PacketBeat<[Option<u64>; N], u64>>,
    deq: Option<PacketBeat<[Option<u64>; N], u64>>,
}

impl<const N: usize, const REV: bool> PackH<N, REV> {
    fn new(seed: Option<u64>) -> Self {
        let mut sim = Sim::new();
        if let Some(s) = seed {
            sim.set_sched_seed(s);
        }
        let comp = sim.add(PackCL::<u64, u64, N, REV>::construct());
        let mut enq = Caller::unbound();
        bind(&mut enq, &comp, PackCL::<u64, u64, N, REV>::enq_ref());
        let enq_id = sim.declare_external(&enq);
        let mut deq = Caller::unbound();
        bind(&mut deq, &comp, PackCL::<u64, u64, N, REV>::deq_ref());
        let deq_id = sim.declare_external(&deq);
        let mut peek = Caller::unbound();
        bind(&mut peek, &comp, PackCL::<u64, u64, N, REV>::peek_ref());
        let peek_id = sim.declare_external(&peek);
        sim.elaborate().expect("elaborate pack");
        PackH {
            sim,
            enq,
            enq_id,
            deq,
            deq_id,
            peek,
            peek_id,
        }
    }

    fn cycle(&mut self, valid: Option<Beat>, ready: bool) -> PackObs<N> {
        let mut obs = PackObs {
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
fn pack_early_last_refill_and_reverse() {
    let mut h = PackH::<3, false>::new(None);
    // Two-beat packet: output after last, chunk2 never
    // written (None), param from last beat.
    assert!(h.cycle(Some(beat(true, false, 10, 7)), true).accepted);
    assert!(h.cycle(Some(beat(false, true, 11, 7)), true).accepted);
    let o = h.cycle(None, false);
    assert_eq!(
        o.peek,
        Some(PacketBeat::new(true, true, [Some(10), Some(11), None], 7))
    );
    // Refill ready: transfer and next packet's first beat
    // deposit in the same cycle; sink ready high despite
    // strobe. While strobe held without ready, ready low.
    let o = h.cycle(Some(beat(true, false, 20, 8)), false);
    assert!(!o.ready && !o.accepted);
    let o = h.cycle(Some(beat(true, false, 20, 8)), true);
    assert!(o.ready && o.accepted);
    assert_eq!(o.deq.unwrap().payload, [Some(10), Some(11), None]);
    // Complete the second packet (3 beats): stale chunk2
    // is overwritten, first/last OR-accumulated.
    assert!(h.cycle(Some(beat(false, false, 21, 8)), true).accepted);
    assert!(h.cycle(Some(beat(false, true, 22, 8)), true).accepted);
    let o = h.cycle(None, true);
    assert_eq!(
        o.deq,
        Some(PacketBeat::new(
            true,
            true,
            [Some(20), Some(21), Some(22)],
            8
        ))
    );

    // Reverse chunk order.
    let mut h = PackH::<3, true>::new(None);
    assert!(h.cycle(Some(beat(true, false, 10, 7)), true).accepted);
    assert!(h.cycle(Some(beat(false, true, 11, 7)), true).accepted);
    let o = h.cycle(None, true);
    assert_eq!(
        o.deq,
        Some(PacketBeat::new(true, true, [None, Some(11), Some(10)], 7))
    );
}

// ============================ up-converter harness ============================

struct UpH<const FROM: usize, const TO: usize, const RATIO: usize, const REV: bool> {
    sim: Sim,
    enq: Caller<PacketBeat<Bits<FROM>>, ()>,
    enq_id: ExternalId,
    deq: Caller<(), PacketBeat<Bits<TO>, u32>>,
    deq_id: ExternalId,
    peek: Caller<(), PacketBeat<Bits<TO>, u32>>,
    peek_id: ExternalId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct UpObs {
    ready: bool,
    accepted: bool,
    peek: Option<(bool, bool, u64, u32)>,
    deq: Option<(bool, bool, u64, u32)>,
}

impl<const FROM: usize, const TO: usize, const RATIO: usize, const REV: bool>
    UpH<FROM, TO, RATIO, REV>
{
    fn new() -> Self {
        let mut sim = Sim::new();
        let comp = sim.add(UpConverterCL::<FROM, TO, RATIO, REV>::construct());
        let mut enq = Caller::unbound();
        bind(
            &mut enq,
            &comp,
            UpConverterCL::<FROM, TO, RATIO, REV>::enq_ref(),
        );
        let enq_id = sim.declare_external(&enq);
        let mut deq = Caller::unbound();
        bind(
            &mut deq,
            &comp,
            UpConverterCL::<FROM, TO, RATIO, REV>::deq_ref(),
        );
        let deq_id = sim.declare_external(&deq);
        let mut peek = Caller::unbound();
        bind(
            &mut peek,
            &comp,
            UpConverterCL::<FROM, TO, RATIO, REV>::peek_ref(),
        );
        let peek_id = sim.declare_external(&peek);
        sim.elaborate().expect("elaborate up converter");
        UpH {
            sim,
            enq,
            enq_id,
            deq,
            deq_id,
            peek,
            peek_id,
        }
    }

    fn cycle(&mut self, valid: Option<Beat>, ready: bool) -> UpObs {
        let mut obs = UpObs {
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
                    let msg =
                        PacketBeat::no_param(b.first, b.last, Bits::<FROM>::from_u64(b.payload));
                    obs.accepted = enq.try_call(msg).is_some();
                }
            };
            let mut pd = || {
                if ready {
                    obs.deq = deq
                        .try_call(())
                        .map(|b| (b.first, b.last, b.payload.to_u64(), b.param));
                }
            };
            let mut pp = || {
                obs.peek = peek
                    .try_call(())
                    .map(|b| (b.first, b.last, b.payload.to_u64(), b.param))
            };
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
fn up_converter_early_last_count_and_reverse() {
    let mut h = UpH::<8, 24, 3, false>::new();
    assert!(h.cycle(Some(beat(true, false, 0xAA, 0)), true).accepted);
    assert!(h.cycle(Some(beat(false, true, 0xBB, 0)), true).accepted);
    let o = h.cycle(None, true);
    // Chunk0 = 0xAA, chunk1 = 0xBB, chunk2 stale zero
    // (masked by token count 2).
    assert_eq!(o.deq, Some((true, true, 0x00BBAA, 2)));

    let mut h = UpH::<8, 24, 3, true>::new();
    assert!(h.cycle(Some(beat(true, false, 0xAA, 0)), true).accepted);
    assert!(h.cycle(Some(beat(false, false, 0xBB, 0)), true).accepted);
    assert!(h.cycle(Some(beat(false, true, 0xCC, 0)), true).accepted);
    let o = h.cycle(None, true);
    assert_eq!(o.deq, Some((true, true, 0xAABBCC, 3)));
}

// ============================ golden models ============================

/// Bitstream-queue gearbox model: ready/valid from the
/// level equations, data as a FIFO of bits (msb-first:
/// push/pop high bit first; lsb-first: low bit first,
/// matching the port bit-reversals).
struct GearModel {
    i_dw: usize,
    o_dw: usize,
    lcm: usize,
    msb: bool,
    bits: VecDeque<bool>,
}

impl GearModel {
    fn step(&mut self, valid: Option<u64>, ready: bool) -> (bool, Option<u64>) {
        let level = self.bits.len();
        let sink_ready = level < self.lcm - self.i_dw;
        let source_valid = level >= self.o_dw;
        let peek = if source_valid {
            let mut v = 0u64;
            for j in 0..self.o_dw {
                if self.bits[j] {
                    if self.msb {
                        v |= 1 << (self.o_dw - 1 - j);
                    } else {
                        v |= 1 << j;
                    }
                }
            }
            Some(v)
        } else {
            None
        };
        if source_valid && ready {
            for _ in 0..self.o_dw {
                self.bits.pop_front();
            }
        }
        if let Some(w) = valid {
            if sink_ready {
                for j in 0..self.i_dw {
                    let bit = if self.msb {
                        (w >> (self.i_dw - 1 - j)) & 1 != 0
                    } else {
                        (w >> j) & 1 != 0
                    };
                    self.bits.push_back(bit);
                }
            }
        }
        (sink_ready, peek)
    }
}

fn gearbox_randomized<const I: usize, const O: usize, const LCM: usize, const MSB: bool>(
    seed: u64,
) {
    let mut rng = Lcg(seed ^ 0x6EA);
    let mut h = GearH::<I, O, LCM, MSB>::new(None);
    let mut model = GearModel {
        i_dw: I,
        o_dw: O,
        lcm: LCM,
        msb: MSB,
        bits: VecDeque::new(),
    };
    let mask = if I >= 64 { u64::MAX } else { (1u64 << I) - 1 };
    let mut queue: VecDeque<(u64, u64)> = (0..300)
        .map(|_| (rng.below(2), rng.next() & mask))
        .collect();
    for cycle in 0..700 {
        let valid = match queue.front() {
            Some(&(0, v)) => Some(v),
            _ => None,
        };
        let ready = rng.pct(60);
        let level_before = model.bits.len() as u32;
        let (exp_ready, exp_peek) = model.step(valid, ready);
        let obs = h.cycle(valid, ready);
        assert_eq!(
            obs.ready, exp_ready,
            "I={I} O={O} MSB={MSB} seed {seed} cycle {cycle} ready"
        );
        assert_eq!(
            obs.accepted,
            valid.is_some() && exp_ready,
            "cycle {cycle} accepted"
        );
        assert_eq!(
            obs.peek, exp_peek,
            "I={I} O={O} MSB={MSB} seed {seed} cycle {cycle} peek"
        );
        assert_eq!(
            obs.deq,
            if ready { exp_peek } else { None },
            "cycle {cycle} deq"
        );
        assert_eq!(obs.level, level_before, "cycle {cycle} level");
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
fn gearbox_randomized_golden() {
    gearbox_randomized::<8, 12, 24, true>(1);
    gearbox_randomized::<12, 8, 24, false>(42);
    gearbox_randomized::<10, 2, 20, false>(7);
    gearbox_randomized::<3, 5, 15, true>(99);
    gearbox_randomized::<5, 5, 10, true>(123);
    gearbox_randomized::<1, 7, 14, false>(555);
    gearbox_randomized::<7, 1, 14, true>(777);
}

/// Accumulation model shared by Pack/UpConverter control:
/// strobe, demux, first/last OR-accumulation with
/// transfer reset.
struct AccModel {
    n: usize,
    demux: usize,
    strobe: bool,
    first: bool,
    last: bool,
}

impl AccModel {
    fn new(n: usize) -> Self {
        AccModel {
            n,
            demux: 0,
            strobe: false,
            first: false,
            last: false,
        }
    }
    /// Returns (sink_ready, transfer, load_demux_index).
    fn step(&mut self, valid: Option<Beat>, ready: bool) -> (bool, bool, Option<usize>) {
        let sink_ready = !self.strobe || ready;
        let transfer = self.strobe && ready;
        let load = valid.is_some() && sink_ready;
        let idx = if load { Some(self.demux) } else { None };
        if load {
            let b = valid.unwrap();
            if self.demux == self.n - 1 || b.last {
                self.demux = 0;
                self.strobe = true;
            } else {
                self.demux += 1;
                if transfer {
                    self.strobe = false;
                }
            }
            if transfer {
                self.first = b.first;
                self.last = b.last;
            } else {
                self.first = self.first || b.first;
                self.last = self.last || b.last;
            }
        } else if transfer {
            self.strobe = false;
            self.first = false;
            self.last = false;
        }
        (sink_ready, transfer, idx)
    }
}

fn pack_randomized<const N: usize, const REV: bool>(seed: u64) {
    let mut rng = Lcg(seed ^ 0x9AC);
    let mut queue = random_packets(&mut rng, 80, 7, 100);
    let mut h = PackH::<N, REV>::new(None);
    let mut model = AccModel::new(N);
    let mut chunks: [Option<u64>; N] = [None; N];
    let mut param = 0u64;
    for cycle in 0..700 {
        let valid = match queue.front() {
            Some(&(0, b)) => Some(b),
            _ => None,
        };
        let ready = rng.pct(60);
        let exp_peek = if model.strobe {
            Some(PacketBeat::new(model.first, model.last, chunks, param))
        } else {
            None
        };
        let (exp_ready, _transfer, load_idx) = model.step(valid, ready);
        let obs = h.cycle(valid, ready);
        assert_eq!(
            obs.ready, exp_ready,
            "N={N} REV={REV} seed {seed} cycle {cycle} ready"
        );
        assert_eq!(
            obs.accepted,
            valid.is_some() && exp_ready,
            "cycle {cycle} accepted"
        );
        assert_eq!(
            obs.peek, exp_peek,
            "N={N} REV={REV} seed {seed} cycle {cycle} peek"
        );
        assert_eq!(
            obs.deq,
            if ready { exp_peek } else { None },
            "cycle {cycle} deq"
        );
        if let Some(idx) = load_idx {
            let b = valid.unwrap();
            let chunk = if REV { N - 1 - idx } else { idx };
            chunks[chunk] = Some(b.payload);
            param = b.param;
            queue.pop_front();
        } else if let Some(front) = queue.front_mut() {
            if front.0 > 0 {
                front.0 -= 1;
            }
        }
    }
}

#[test]
fn pack_randomized_golden() {
    pack_randomized::<3, false>(1);
    pack_randomized::<3, true>(42);
    pack_randomized::<1, false>(7);
    pack_randomized::<4, true>(99);
}

fn up_randomized<const FROM: usize, const TO: usize, const RATIO: usize, const REV: bool>(
    seed: u64,
) {
    let mut rng = Lcg(seed ^ 0x090);
    let mut queue = random_packets(&mut rng, 80, 7, 100);
    let mut h = UpH::<FROM, TO, RATIO, REV>::new();
    let mut model = AccModel::new(RATIO);
    let mut data: u64 = 0;
    let mut count: u32 = 0;
    let chunk_mask = (1u64 << FROM) - 1;
    for cycle in 0..700 {
        let valid = match queue.front() {
            Some(&(0, b)) => Some(b),
            _ => None,
        };
        let ready = rng.pct(60);
        let exp_peek = if model.strobe {
            Some((model.first, model.last, data, count))
        } else {
            None
        };
        let (exp_ready, _transfer, load_idx) = model.step(valid, ready);
        let obs = h.cycle(valid, ready);
        assert_eq!(
            obs.ready, exp_ready,
            "FROM={FROM} RATIO={RATIO} REV={REV} seed {seed} cycle {cycle} ready"
        );
        assert_eq!(
            obs.accepted,
            valid.is_some() && exp_ready,
            "cycle {cycle} accepted"
        );
        assert_eq!(
            obs.peek, exp_peek,
            "FROM={FROM} RATIO={RATIO} REV={REV} seed {seed} cycle {cycle} peek"
        );
        assert_eq!(
            obs.deq,
            if ready { exp_peek } else { None },
            "cycle {cycle} deq"
        );
        if let Some(idx) = load_idx {
            let b = valid.unwrap();
            let chunk = if REV { RATIO - 1 - idx } else { idx };
            let shift = chunk * FROM;
            data = (data & !(chunk_mask << shift)) | ((b.payload & chunk_mask) << shift);
            count = idx as u32 + 1;
            queue.pop_front();
        } else if let Some(front) = queue.front_mut() {
            if front.0 > 0 {
                front.0 -= 1;
            }
        }
    }
}

#[test]
fn up_converter_randomized_golden() {
    up_randomized::<8, 24, 3, false>(1);
    up_randomized::<8, 24, 3, true>(42);
    up_randomized::<4, 16, 4, false>(7);
    up_randomized::<16, 32, 2, true>(99);
}

#[test]
fn sched_seed_invariant() {
    let run_gear = |seed: Option<u64>| -> Vec<GearObs> {
        let mut h = GearH::<8, 12, 24, true>::new(seed);
        let mut rng = Lcg(0x5EED);
        (0..150)
            .map(|_| {
                let valid = if rng.pct(75) {
                    Some(rng.below(256))
                } else {
                    None
                };
                h.cycle(valid, rng.pct(60))
            })
            .collect()
    };
    assert_eq!(run_gear(None), run_gear(Some(42)));
    assert_eq!(run_gear(None), run_gear(Some(7)));

    let run_pack = |seed: Option<u64>| -> Vec<PackObs<3>> {
        let mut h = PackH::<3, false>::new(seed);
        let mut rng = Lcg(0x5EED);
        (0..150u64)
            .map(|c| {
                let valid = if rng.pct(75) {
                    Some(beat(c % 5 == 0, c % 5 == 4, c & 0xff, c % 16))
                } else {
                    None
                };
                h.cycle(valid, rng.pct(60))
            })
            .collect()
    };
    assert_eq!(run_pack(None), run_pack(Some(42)));
    assert_eq!(run_pack(None), run_pack(Some(7)));
}

// ============================ RTL replay fixtures ============================
//
// Packed per cycle (u64). Gearbox: {sink_valid,
// sink_ready, sink_data[11:0], source_ready,
// source_valid, source_first, source_last,
// source_data[11:0]} at shifts 0,1,2,14,15,16,17,18.
// Pack: sink beat 16 bits {valid,ready,first,last,
// data[7:0],tag[3:0]}, then {source_ready,
// source_valid,source_first,source_last,source_tag[3:0],
// chunk0,chunk1,chunk2 [7:0] each, written_mask[2:0]} at
// shifts 16,17,18,19,20,24,32,40,48. UpConverter: sink
// {valid,ready,first,last,data[7:0]} then {source_ready,
// source_valid,source_first,source_last,data[23:0],
// valid_token_count[1:0]} at shifts 12,13,14,15,16,40.

fn replay_gear<const I: usize, const O: usize, const LCM: usize, const MSB: bool>(vec: &[u64]) {
    let mut h = GearH::<I, O, LCM, MSB>::new(None);
    for (cycle, &v) in vec.iter().enumerate() {
        let svalid = v & 1 != 0;
        let sready = v & 2 != 0;
        let sdata = (v >> 2) & 0xfff;
        let source_ready = v & (1 << 14) != 0;
        let source_valid = v & (1 << 15) != 0;
        let source_data = (v >> 18) & 0xfff;
        let obs = h.cycle(if svalid { Some(sdata) } else { None }, source_ready);
        assert_eq!(
            obs.ready, sready,
            "I={I} O={O} MSB={MSB} cycle {cycle} sink ready"
        );
        assert_eq!(obs.accepted, svalid && sready, "cycle {cycle} accepted");
        assert_eq!(
            obs.peek,
            if source_valid {
                Some(source_data)
            } else {
                None
            },
            "I={I} O={O} MSB={MSB} cycle {cycle} source valid/data"
        );
        assert_eq!(
            obs.deq,
            if source_ready && source_valid {
                Some(source_data)
            } else {
                None
            },
            "cycle {cycle} transfer"
        );
    }
}

#[test]
fn rtl_replay_gearbox() {
    replay_gear::<8, 12, 24, true>(GEAR1);
    replay_gear::<12, 8, 24, false>(GEAR2);
    replay_gear::<10, 2, 20, false>(GEAR3);
    replay_gear::<3, 5, 15, true>(GEAR4);
}

fn replay_pack<const REV: bool>(vec: &[u64]) {
    let mut h = PackH::<3, REV>::new(None);
    for (cycle, &v) in vec.iter().enumerate() {
        let svalid = v & 1 != 0;
        let sready = v & 2 != 0;
        let sbeat = beat(v & 4 != 0, v & 8 != 0, (v >> 4) & 0xff, (v >> 12) & 0xf);
        let source_ready = v & (1 << 16) != 0;
        let source_valid = v & (1 << 17) != 0;
        let source_first = v & (1 << 18) != 0;
        let source_last = v & (1 << 19) != 0;
        let source_tag = (v >> 20) & 0xf;
        let chunks = [(v >> 24) & 0xff, (v >> 32) & 0xff, (v >> 40) & 0xff];
        let mask = (v >> 48) & 0x7;
        let obs = h.cycle(if svalid { Some(sbeat) } else { None }, source_ready);
        assert_eq!(obs.ready, sready, "REV={REV} cycle {cycle} sink ready");
        assert_eq!(obs.accepted, svalid && sready, "cycle {cycle} accepted");
        assert_eq!(
            obs.peek.is_some(),
            source_valid,
            "REV={REV} cycle {cycle} source valid"
        );
        if let Some(b) = obs.peek {
            assert_eq!(
                (b.first, b.last, b.param),
                (source_first, source_last, source_tag),
                "cycle {cycle} framing/tag"
            );
            for i in 0..3 {
                if mask & (1 << i) != 0 {
                    assert_eq!(b.payload[i], Some(chunks[i]), "cycle {cycle} chunk{i}");
                } else {
                    assert_eq!(b.payload[i], None, "cycle {cycle} chunk{i} unwritten");
                }
            }
        }
        assert_eq!(
            obs.deq,
            if source_ready { obs.peek } else { None },
            "cycle {cycle} transfer"
        );
    }
}

#[test]
fn rtl_replay_pack() {
    replay_pack::<false>(PACK);
    replay_pack::<true>(PACKR);
}

fn replay_up<const REV: bool>(vec: &[u64]) {
    let mut h = UpH::<8, 24, 3, REV>::new();
    for (cycle, &v) in vec.iter().enumerate() {
        let svalid = v & 1 != 0;
        let sready = v & 2 != 0;
        let sbeat = beat(v & 4 != 0, v & 8 != 0, (v >> 4) & 0xff, 0);
        let source_ready = v & (1 << 12) != 0;
        let source_valid = v & (1 << 13) != 0;
        let source_first = v & (1 << 14) != 0;
        let source_last = v & (1 << 15) != 0;
        let source_data = (v >> 16) & 0xffffff;
        let count = ((v >> 40) & 0x3) as u32;
        let obs = h.cycle(if svalid { Some(sbeat) } else { None }, source_ready);
        assert_eq!(obs.ready, sready, "REV={REV} cycle {cycle} sink ready");
        assert_eq!(obs.accepted, svalid && sready, "cycle {cycle} accepted");
        assert_eq!(
            obs.peek.is_some(),
            source_valid,
            "REV={REV} cycle {cycle} source valid"
        );
        if let Some((f, l, data, cnt)) = obs.peek {
            assert_eq!(
                (f, l, cnt),
                (source_first, source_last, count),
                "cycle {cycle} framing/count"
            );
            // Compare only slices written by this output
            // word (token count); stale slices masked.
            for idx in 0..count as usize {
                let chunk = if REV { 2 - idx } else { idx };
                let shift = chunk * 8;
                assert_eq!(
                    (data >> shift) & 0xff,
                    (source_data >> shift) & 0xff,
                    "cycle {cycle} chunk{chunk}"
                );
            }
        }
        assert_eq!(
            obs.deq,
            if source_ready { obs.peek } else { None },
            "cycle {cycle} transfer"
        );
    }
}

#[test]
fn rtl_replay_up_converter() {
    replay_up::<false>(UP);
    replay_up::<true>(UPR);
}
// GEAR1: 240 cycles
#[rustfmt::skip]
const GEAR1: &[u64] = &[
    0x0000000000000247, 0x00000000000000ab, 0x000000002448c0a8, 0x00000000000041db,
    0x0000000029d8835f, 0x0000000029d8c1a9, 0x00000000000041ab, 0x0000000035d8c02d,
    0x000000000000002f, 0x00000000282cc187, 0x0000000000004186, 0x0000000000004027,
    0x0000000018408065, 0x000000001840c065, 0x0000000000000067, 0x000000002464c0cf,
    0x00000000000043af, 0x000000000cf883ac, 0x000000000cf8c161, 0x0000000000000163,
    0x000000002d60c162, 0x00000000000040cb, 0x0000000000004117, 0x000000000c908389,
    0x000000000c908389, 0x000000000c90c389, 0x000000000000438b, 0x000000001788838a,
    0x00000000178880fb, 0x00000000178882d9, 0x000000001788c2d9, 0x00000000000042db,
    0x000000000facc235, 0x0000000000004237, 0x000000001a34c117, 0x0000000000000113,
    0x0000000011508110, 0x000000001150c0f9, 0x00000000000040fb, 0x0000000010f8825b,
    0x0000000010f8c22d, 0x000000000000422f, 0x0000000025a0c22c, 0x00000000000000af,
    0x000000002cac82e7, 0x000000002cacc215, 0x0000000000004217, 0x000000002e60c145,
    0x0000000000004147, 0x000000001544c146, 0x000000000000015b, 0x000000000000415a,
    0x000000000000007f, 0x000000001584807c, 0x00000000158481a9, 0x00000000158481a9,
    0x000000001584c1a9, 0x00000000000041ab, 0x000000003da8c2ef, 0x00000000000042ee,
    0x0000000000000113, 0x000000002ed08055, 0x000000002ed0c055, 0x0000000000004057,
    0x000000001054833b, 0x000000001054c1b5, 0x00000000000041b7, 0x000000003398c32d,
    0x000000000000032f, 0x00000000372cc293, 0x000000000000425b, 0x000000002924c135,
    0x0000000000004137, 0x000000001934c136, 0x0000000000004313, 0x000000000000421b,
    0x0000000031208218, 0x0000000031208095, 0x000000003120c095, 0x0000000000000097,
    0x000000001894800b, 0x000000001894c008, 0x000000000000422b, 0x0000000000a0c228,
    0x00000000000000cb, 0x0000000028c88087, 0x0000000028c8c3ad, 0x00000000000043af,
    0x0000000008788039, 0x0000000008788039, 0x000000000878c039, 0x000000000000003b,
    0x000000002c388153, 0x000000002c38c3d5, 0x00000000000043d7, 0x00000000153cc141,
    0x0000000000000143, 0x0000000015408167, 0x0000000015408131, 0x0000000015408131,
    0x000000001540c131, 0x0000000000004133, 0x000000001650c15d, 0x000000000000415f,
    0x00000000315cc0df, 0x00000000000000de, 0x00000000000001f7, 0x000000000ddcc0dd,
    0x00000000000000df, 0x0000000034dc83ff, 0x0000000034dcc075, 0x0000000000000077,
    0x000000003fc48065, 0x000000003fc4c065, 0x0000000000004067, 0x000000003464825f,
    0x0000000034648249, 0x0000000034648249, 0x000000003464c249, 0x000000000000424b,
    0x0000000025e48275, 0x0000000025e48275, 0x0000000025e48275, 0x0000000025e4c275,
    0x0000000000004277, 0x000000000a7482f3, 0x000000000a74c035, 0x0000000000000037,
    0x000000002f00c139, 0x000000000000013b, 0x000000003538c017, 0x0000000000000016,
    0x00000000000041a3, 0x000000000158c329, 0x000000000000432b, 0x000000002328c32a,
    0x000000000000425b, 0x000000000000025a, 0x000000000000012f, 0x0000000025908195,
    0x0000000025908195, 0x0000000025908195, 0x000000002590c195, 0x0000000000004197,
    0x000000002d948017, 0x000000002d94c0f9, 0x00000000000000fb, 0x00000000014cc1a5,
    0x00000000000041a7, 0x0000000039a4c1a6, 0x000000000000039f, 0x000000000000039e,
    0x00000000000042f7, 0x0000000039ec83f5, 0x0000000039ec83f5, 0x0000000039ecc3f5,
    0x00000000000043f7, 0x0000000037f483f6, 0x0000000037f481ab, 0x0000000037f48195,
    0x0000000037f4c195, 0x0000000000000197, 0x000000001a9881a5, 0x000000001a98c1a5,
    0x00000000000041a7, 0x0000000015a4826f, 0x0000000015a4835d, 0x0000000015a4c35d,
    0x000000000000435f, 0x0000000026f4835c, 0x0000000026f4c03d, 0x000000000000003f,
    0x000000001c3c8147, 0x000000001c3c8144, 0x000000001c3cc2a9, 0x00000000000042ab,
    0x00000000146882fd, 0x000000001468c2fd, 0x00000000000042ff, 0x000000002afcc14f,
    0x000000000000014e, 0x000000000000014f, 0x0000000014d4c325, 0x0000000000000327,
    0x000000000f248233, 0x000000000f24c3f9, 0x00000000000003fb, 0x00000000233c81e1,
    0x00000000233cc1e1, 0x00000000000041e3, 0x0000000039e08317, 0x0000000039e0c3cd,
    0x00000000000003cf, 0x00000000317cc0f5, 0x00000000000040f7, 0x000000000cf4c16f,
    0x000000000000013f, 0x0000000016d0c03d, 0x000000000000403f, 0x000000003c3cc173,
    0x0000000000000337, 0x0000000017308159, 0x0000000017308159, 0x000000001730c159,
    0x000000000000415b, 0x000000003558c1a3, 0x0000000000004283, 0x000000001a28c280,
    0x000000000000427b, 0x000000000278c27a, 0x000000000000026b, 0x00000000000000a7,
    0x000000002688834d, 0x000000002688c34d, 0x000000000000434f, 0x00000000274c8193,
    0x00000000274cc190, 0x000000000000408b, 0x000000001908c2cd, 0x00000000000042cf,
    0x000000000acc827b, 0x000000000accc379, 0x000000000000437b, 0x0000000027b4c3dd,
    0x00000000000043df, 0x000000003bdc816f, 0x000000003bdc826d, 0x000000003bdcc26d,
    0x000000000000426f, 0x0000000016e483c5, 0x0000000016e4c3c5, 0x00000000000003c7,
    0x000000002fc4836b, 0x000000002fc4c3f5, 0x00000000000043f7, 0x0000000036bcc2f9,
    0x00000000000002fb, 0x0000000036f8c023, 0x0000000000004022, 0x0000000000004123,
];
// GEAR2: 240 cycles
#[rustfmt::skip]
const GEAR2: &[u64] = &[
    0x0000000000000e83, 0x0000000002808e80, 0x000000000280d2f5, 0x00000000000052f7,
    0x00000000034ca755, 0x00000000034ce755, 0x00000000012ce757, 0x000000000354c8dd,
    0x00000000000048df, 0x0000000001e490c1, 0x0000000001e4d0c1, 0x00000000008c90c3,
    0x00000000008c90c0, 0x00000000008c9605, 0x00000000008cd605, 0x0000000000c09605,
    0x0000000000c09605, 0x0000000000c09605, 0x0000000000c0d605, 0x0000000000001607,
    0x000000000050b4e9, 0x000000000050f4e9, 0x000000000160b4eb, 0x000000000160c621,
    0x0000000000e8c621, 0x0000000000004623, 0x000000000234abd5, 0x000000000234ebd5,
    0x000000000060ebd7, 0x0000000003d49c21, 0x0000000003d4dc21, 0x0000000000001c23,
    0x000000000228d3dd, 0x0000000001c093df, 0x0000000001c0cc19, 0x0000000003dc8c19,
    0x0000000003dc8c19, 0x0000000003dc8c19, 0x0000000003dccc19, 0x0000000000004c1b,
    0x000000000190fd59, 0x0000000000c0fd5b, 0x000000000158fd58, 0x000000000000106b,
    0x0000000002bce0fd, 0x000000000104e0ff, 0x0000000000fce0fc, 0x0000000000001c6f,
    0x0000000002e08c51, 0x0000000002e0cc51, 0x0000000001c4cc53, 0x000000000050ebf5,
    0x0000000000006bf7, 0x00000000034cabf4, 0x00000000034cebc1, 0x0000000002bcabc3,
    0x0000000002bcebc0, 0x0000000003c086ad, 0x0000000003c086ad, 0x0000000003c0c6ad,
    0x00000000000046af, 0x0000000002e8c7d9, 0x000000000068c7db, 0x0000000003d8d0fd,
    0x00000000000050ff, 0x0000000003c49c91, 0x0000000003c49c91, 0x0000000003c4dc91,
    0x00000000010c9c93, 0x00000000010c80e9, 0x00000000010c80e9, 0x00000000010cc0e9,
    0x000000000090c0e9, 0x00000000000040eb, 0x00000000029cae95, 0x00000000029cee95,
    0x00000000000cee97, 0x000000000294c485, 0x0000000000000487, 0x00000000006c94c1,
    0x00000000006c94c1, 0x00000000006c94c1, 0x00000000006cd4c1, 0x000000000048d4c3,
    0x0000000000c0b049, 0x0000000000c0b049, 0x0000000000c0b049, 0x0000000000c0f049,
    0x000000000000704b, 0x0000000000949f11, 0x0000000000949f11, 0x0000000000949f11,
    0x0000000000949f11, 0x000000000094df11, 0x0000000003049f13, 0x000000000304bad9,
    0x000000000304bad9, 0x000000000304bad9, 0x000000000304bad9, 0x000000000304bad9,
    0x000000000304fad9, 0x000000000310bad9, 0x000000000310fad9, 0x0000000000003adb,
    0x00000000019cbad8, 0x00000000019cc901, 0x0000000003ac8903, 0x0000000003ac87d9,
    0x0000000003acc7d9, 0x000000000100c7d9, 0x00000000000047db, 0x000000000188c7d8,
    0x00000000007ca02f, 0x00000000007ceb39, 0x00000000002cab39, 0x00000000002ceb39,
    0x0000000000002b3b, 0x0000000003a0eb38, 0x0000000002b0b4c7, 0x0000000002b0d835,
    0x0000000000c4d835, 0x0000000000005837, 0x000000000374c34d, 0x000000000180c34f,
    0x00000000034cd4b5, 0x00000000000014b7, 0x000000000340a0ed, 0x000000000340e0ed,
    0x000000000148e0ef, 0x0000000000eccc49, 0x0000000000000c4b, 0x0000000000a0cf15,
    0x0000000000c48f17, 0x0000000000c48035, 0x0000000000c4c035, 0x0000000003148035,
    0x000000000314c035, 0x0000000000000037, 0x00000000034cef61, 0x000000000000ef63,
    0x000000000360b73d, 0x000000000360b73d, 0x000000000360f73d, 0x000000000000373f,
    0x0000000003ecbadd, 0x0000000003ecfadd, 0x000000000370fadf, 0x0000000002dcab79,
    0x0000000002dceb79, 0x0000000000002b7b, 0x0000000003b8c3e9, 0x0000000002b4c3eb,
    0x0000000003e89e19, 0x0000000003e8de19, 0x0000000000001e1b, 0x000000000180ffc1,
    0x0000000001e0ffc3, 0x0000000003c0cd91, 0x0000000000004d93, 0x00000000013cedad,
    0x0000000000d8adaf, 0x0000000000d89bb9, 0x0000000000d8dbb9, 0x0000000001ac9bb9,
    0x0000000001acdbb9, 0x0000000000001bbb, 0x0000000003accbfd, 0x0000000001b8cbff,
    0x0000000003fce481, 0x0000000000002483, 0x000000000008998d, 0x000000000008998d,
    0x000000000008d98d, 0x000000000248d98f, 0x00000000018c998c, 0x00000000018cf36d,
    0x000000000000336f, 0x0000000002d88045, 0x0000000002d8c045, 0x0000000003348047,
    0x0000000003348d0d, 0x000000000334cd0d, 0x000000000044cd0d, 0x0000000000004d0f,
    0x0000000000c0dfed, 0x0000000000d09fef, 0x0000000000d0d4f5, 0x0000000003ecd4f5,
    0x00000000000014f7, 0x00000000035c94f4, 0x00000000035cf639, 0x00000000014cb63b,
    0x00000000014cb1c1, 0x00000000014cb1c1, 0x00000000014cf1c1, 0x000000000238f1c1,
    0x00000000000031c3, 0x000000000034d795, 0x00000000031cd797, 0x00000000039487b5,
    0x00000000039487b5, 0x000000000394c7b5, 0x00000000000007b7, 0x0000000003548395,
    0x0000000003548395, 0x0000000003548395, 0x000000000354c395, 0x000000000078c397,
    0x000000000394d73d, 0x000000000000173f, 0x0000000003c0bc39, 0x0000000003c0fc39,
    0x000000000170fc3b, 0x000000000038bc38, 0x000000000038e651, 0x0000000000002653,
    0x00000000013ca3c9, 0x00000000013ca3c9, 0x00000000013ce3c9, 0x000000000264a3cb,
    0x000000000264a3c8, 0x000000000264ddd5, 0x0000000003c89dd5, 0x0000000003c8ddd5,
    0x0000000000005dd7, 0x000000000160b3dd, 0x000000000160f3dd, 0x0000000001dcf3df,
    0x0000000003dcce6d, 0x0000000000004e6f, 0x0000000002f0ce6c, 0x0000000000e4ff2b,
    0x00000000032885c9, 0x00000000032885c9, 0x000000000328c5c9, 0x00000000000005cb,
    0x0000000000bcef45, 0x00000000005cef47, 0x000000000344f2ad, 0x00000000000072af,
];
// GEAR3: 240 cycles
#[rustfmt::skip]
const GEAR3: &[u64] = &[
    0x0000000000000002, 0x0000000000000e6f, 0x00000000000cc459, 0x000000000008c45b,
    0x00000000000486a5, 0x000000000004c6a5, 0x000000000008c6a5, 0x00000000000cc6a5,
    0x000000000008c6a5, 0x00000000000486a7, 0x0000000000048439, 0x000000000004c439,
    0x0000000000048439, 0x0000000000048439, 0x0000000000048439, 0x000000000004c439,
    0x000000000000c439, 0x000000000004c439, 0x0000000000048439, 0x000000000004c439,
    0x000000000008c43b, 0x0000000000088438, 0x0000000000088bfd, 0x000000000008cbfd,
    0x0000000000088bfd, 0x000000000008cbfd, 0x000000000004cbfd, 0x000000000008cbfd,
    0x00000000000c8bff, 0x00000000000cc8dd, 0x000000000000c8dd, 0x00000000000088dd,
    0x00000000000088dd, 0x00000000000088dd, 0x00000000000088dd, 0x00000000000088dd,
    0x000000000000c8dd, 0x00000000000488dd, 0x00000000000488dd, 0x000000000004c8dd,
    0x00000000000c88dd, 0x00000000000c88dd, 0x00000000000cc8dd, 0x00000000000c88df,
    0x00000000000c8aa5, 0x00000000000c8aa5, 0x00000000000c8aa5, 0x00000000000c8aa5,
    0x00000000000ccaa5, 0x00000000000ccaa5, 0x00000000000ccaa5, 0x000000000008caa5,
    0x00000000000ccaa5, 0x0000000000048aa7, 0x0000000000048f9d, 0x000000000004cf9d,
    0x00000000000c8f9d, 0x00000000000ccf9d, 0x0000000000008f9d, 0x000000000000cf9d,
    0x0000000000088f9d, 0x0000000000088f9d, 0x0000000000088f9d, 0x000000000008cf9d,
    0x000000000004cf9d, 0x0000000000088f9f, 0x000000000008cd95, 0x0000000000088d95,
    0x0000000000088d95, 0x0000000000088d95, 0x0000000000088d95, 0x000000000008cd95,
    0x0000000000088d95, 0x000000000008cd95, 0x0000000000088d95, 0x000000000008cd95,
    0x00000000000ccd95, 0x000000000004cd97, 0x000000000008cd94, 0x00000000000cc621,
    0x00000000000cc621, 0x0000000000048621, 0x0000000000048621, 0x000000000004c621,
    0x000000000004c623, 0x000000000008cb2d, 0x000000000004cb2d, 0x00000000000ccb2d,
    0x000000000000cb2d, 0x000000000008cb2f, 0x0000000000008b2c, 0x0000000000008545,
    0x000000000000c545, 0x000000000008c545, 0x0000000000048545, 0x0000000000048545,
    0x0000000000048545, 0x0000000000048545, 0x000000000004c545, 0x00000000000c8545,
    0x00000000000c8545, 0x00000000000cc545, 0x000000000008c547, 0x000000000000c189,
    0x00000000000cc189, 0x000000000008c189, 0x0000000000048189, 0x000000000004c189,
    0x000000000000c18b, 0x0000000000048188, 0x000000000004cc15, 0x000000000004cc15,
    0x000000000004cc15, 0x000000000008cc15, 0x0000000000008c17, 0x000000000000c04d,
    0x000000000008804d, 0x000000000008804d, 0x000000000008c04d, 0x000000000004804d,
    0x000000000004c04d, 0x000000000000804d, 0x000000000000c04d, 0x000000000004c04d,
    0x000000000004c04f, 0x00000000000084d5, 0x00000000000084d5, 0x000000000000c4d5,
    0x000000000000c4d5, 0x00000000000cc4d5, 0x00000000000cc4d5, 0x000000000000c4d7,
    0x000000000004c869, 0x0000000000008869, 0x000000000000c869, 0x0000000000008869,
    0x000000000000c869, 0x0000000000048869, 0x000000000004c869, 0x000000000004886b,
    0x000000000004c139, 0x00000000000c8139, 0x00000000000c8139, 0x00000000000cc139,
    0x0000000000008139, 0x000000000000c139, 0x000000000004c139, 0x0000000000088139,
    0x000000000008c139, 0x000000000008813b, 0x0000000000088739, 0x0000000000088739,
    0x0000000000088739, 0x0000000000088739, 0x0000000000088739, 0x000000000008c739,
    0x0000000000048739, 0x000000000004c739, 0x000000000000c739, 0x000000000008c739,
    0x000000000008c739, 0x00000000000cc73b, 0x000000000000c825, 0x0000000000048825,
    0x0000000000048825, 0x0000000000048825, 0x0000000000048825, 0x000000000004c825,
    0x0000000000008825, 0x0000000000008825, 0x000000000000c825, 0x000000000008c825,
    0x00000000000c8827, 0x00000000000cc824, 0x0000000000008991, 0x000000000000c991,
    0x00000000000cc991, 0x0000000000048991, 0x0000000000048991, 0x000000000004c991,
    0x000000000004c991, 0x0000000000088993, 0x000000000008cfad, 0x000000000000cfad,
    0x0000000000008fad, 0x0000000000008fad, 0x000000000000cfad, 0x000000000008cfad,
    0x000000000000cfad, 0x000000000004cfaf, 0x000000000008cfac, 0x000000000004c835,
    0x000000000008c835, 0x00000000000cc835, 0x0000000000088837, 0x00000000000889b1,
    0x000000000008c9b1, 0x000000000008c9b1, 0x00000000000cc9b1, 0x00000000000cc9b1,
    0x000000000004c9b1, 0x00000000000c89b3, 0x00000000000ccc5d, 0x000000000000cc5d,
    0x000000000000cc5d, 0x000000000008cc5d, 0x000000000000cc5d, 0x00000000000c8c5f,
    0x00000000000cccd1, 0x0000000000088cd1, 0x0000000000088cd1, 0x000000000008ccd1,
    0x000000000004ccd1, 0x000000000008ccd1, 0x00000000000cccd1, 0x000000000004ccd3,
    0x000000000004801d, 0x000000000004c01d, 0x000000000000c01d, 0x00000000000c801d,
    0x00000000000cc01d, 0x000000000000c01d, 0x000000000004c01f, 0x00000000000c8c39,
    0x00000000000c8c39, 0x00000000000ccc39, 0x0000000000008c39, 0x0000000000008c39,
    0x000000000000cc39, 0x00000000000c8c39, 0x00000000000ccc39, 0x00000000000ccc39,
    0x000000000004cc3b, 0x000000000000cc38, 0x000000000000c345, 0x000000000000c345,
    0x0000000000088345, 0x000000000008c345, 0x00000000000cc347, 0x0000000000008ab1,
];
// GEAR4: 240 cycles
#[rustfmt::skip]
const GEAR4: &[u64] = &[
    0x0000000000000003, 0x0000000000000003, 0x000000000000c01b, 0x0000000000004003,
    0x0000000000308002, 0x000000000030c01b, 0x000000000018c003, 0x0000000000004003,
    0x0000000000008007, 0x000000000000c00b, 0x000000000008c00a, 0x000000000000001b,
    0x000000000058801a, 0x000000000058c01b, 0x000000000000400f, 0x000000000064c017,
    0x0000000000004007, 0x000000000068c006, 0x000000000000401f, 0x00000000003cc013,
    0x0000000000004007, 0x000000000040c006, 0x000000000000001b, 0x000000000000001b,
    0x000000000074c01b, 0x000000000058c013, 0x000000000000400f, 0x000000000044c00e,
    0x0000000000004003, 0x0000000000004003, 0x000000000040c01f, 0x00000000001cc013,
    0x000000000000000f, 0x000000000044c00e, 0x0000000000004013, 0x000000000000401f,
    0x000000000064801e, 0x0000000000648017, 0x000000000064c00f, 0x000000000074c00e,
    0x0000000000004003, 0x000000000030c002, 0x000000000000401b, 0x0000000000004007,
    0x000000000030c01b, 0x000000000038c017, 0x0000000000004007, 0x000000000050c007,
    0x0000000000000003, 0x000000000048c00f, 0x00000000000c800f, 0x00000000000cc00e,
    0x000000000000400b, 0x000000000034c013, 0x000000000000400f, 0x000000000020801b,
    0x000000000020c01a, 0x000000000078c007, 0x000000000000000f, 0x000000000014c017,
    0x0000000000004016, 0x000000000000401b, 0x00000000006cc01a, 0x0000000000004003,
    0x000000000040c00b, 0x0000000000004003, 0x000000000020c002, 0x0000000000000003,
    0x0000000000000003, 0x000000000000800f, 0x000000000000c017, 0x00000000000c800f,
    0x00000000000c800b, 0x00000000000c801d, 0x00000000000cc01d, 0x000000000054801f,
    0x000000000054c005, 0x000000000054c007, 0x000000000064c00b, 0x0000000000004003,
    0x0000000000208002, 0x000000000020800f, 0x000000000020800f, 0x0000000000208005,
    0x000000000020c005, 0x000000000018c007, 0x000000000064c017, 0x000000000000001f,
    0x00000000005cc01e, 0x0000000000000013, 0x000000000000000b, 0x000000000060800a,
    0x0000000000608013, 0x000000000060c00f, 0x000000000050800e, 0x000000000050801b,
    0x000000000050801a, 0x000000000050c017, 0x00000000003cc016, 0x0000000000004017,
    0x00000000002cc016, 0x000000000000401b, 0x000000000038801a, 0x0000000000388013,
    0x000000000038c003, 0x000000000040c017, 0x0000000000004016, 0x000000000000401f,
    0x00000000002c8013, 0x00000000002cc00b, 0x000000000070800f, 0x000000000070c01f,
    0x000000000024c00b, 0x000000000078800a, 0x000000000078c00f, 0x00000000004cc00e,
    0x0000000000000007, 0x000000000000400b, 0x000000000014c007, 0x000000000000000b,
    0x000000000008800a, 0x000000000008c00f, 0x00000000004cc007, 0x0000000000004006,
    0x000000000000001f, 0x00000000001c801e, 0x00000000001c8003, 0x00000000001c8003,
    0x00000000001cc019, 0x000000000040801b, 0x000000000040c00b, 0x000000000018c007,
    0x000000000020c01f, 0x000000000000401e, 0x0000000000000013, 0x00000000007c800b,
    0x00000000007c800a, 0x00000000007c8013, 0x00000000007cc001, 0x0000000000088003,
    0x000000000008c003, 0x000000000040c017, 0x000000000004801f, 0x000000000004c013,
    0x00000000003c8007, 0x00000000003cc017, 0x000000000040c017, 0x00000000006cc017,
    0x0000000000348013, 0x000000000034800b, 0x000000000034800b, 0x000000000034c015,
    0x000000000044c017, 0x000000000014c00f, 0x00000000002cc00f, 0x0000000000000017,
    0x0000000000388007, 0x000000000038c006, 0x000000000000400f, 0x0000000000488013,
    0x0000000000488012, 0x000000000048c00b, 0x000000000070c017, 0x000000000028c01f,
    0x0000000000004003, 0x000000000078801f, 0x000000000078800b, 0x0000000000788001,
    0x000000000078c001, 0x00000000001cc003, 0x0000000000208013, 0x0000000000208013,
    0x000000000020c019, 0x000000000024801b, 0x000000000024800f, 0x000000000024c011,
    0x000000000018c013, 0x0000000000388013, 0x000000000038801b, 0x0000000000388005,
    0x000000000038c005, 0x0000000000248007, 0x000000000024c017, 0x000000000044c003,
    0x000000000050c01b, 0x0000000000004017, 0x0000000000348016, 0x000000000034c013,
    0x0000000000308013, 0x000000000030c003, 0x0000000000408002, 0x000000000040c013,
    0x000000000000400f, 0x000000000020800b, 0x000000000020c017, 0x0000000000688017,
    0x0000000000688016, 0x000000000068c01b, 0x000000000058c007, 0x000000000070c00f,
    0x00000000002cc00e, 0x000000000000400f, 0x000000000000001f, 0x00000000003cc01f,
    0x000000000000001f, 0x00000000007c8007, 0x00000000007c800f, 0x00000000007cc001,
    0x000000000064c003, 0x000000000030c002, 0x0000000000000013, 0x000000000000401b,
    0x000000000024c01a, 0x0000000000004007, 0x000000000044c006, 0x0000000000000006,
    0x0000000000004006, 0x0000000000000006, 0x0000000000004006, 0x0000000000004006,
    0x0000000000004006, 0x0000000000004006, 0x0000000000000006, 0x0000000000000006,
    0x0000000000004006, 0x0000000000004006, 0x0000000000004006, 0x0000000000000006,
    0x0000000000004006, 0x0000000000004006, 0x0000000000000006, 0x0000000000004006,
    0x0000000000004006, 0x0000000000000006, 0x0000000000000006, 0x0000000000004006,
    0x0000000000004006, 0x0000000000004006, 0x0000000000004006, 0x0000000000000006,
];
// PACK: 240 cycles
#[rustfmt::skip]
const PACK: &[u64] = &[
    0x000000000000d0bf, 0x000100000bdfb0c7, 0x000100000000b0d3, 0x000300000000b0e3,
    0x00070e0d0cb7b0f3, 0x000700000001b10b, 0x00070e100fba511d, 0x00070e100fbb511f,
    0x00070e10115f5112, 0x000700000001d127, 0x000700000001d133, 0x000700000001d143,
    0x0007141312d7d15b, 0x0007141315dbe167, 0x000700000001e162, 0x000700000001e17b,
    0x0007141716eee170, 0x0007141716eed185, 0x0007141716eed185, 0x0007141716efd187,
    0x000700000001d182, 0x000700000000d193, 0x000700000001d1a3, 0x00071a1918d7d1b3,
    0x000700000000d1cb, 0x00071a1c1bdbd1c2, 0x00070000000041d7, 0x00070000000141e3,
    0x00070000000041f3, 0x00071f1e1d464209, 0x00071f1e1d47420b, 0x00071f1e204b4202,
    0x0007000000007217, 0x000700000001722b, 0x00071f22217ff237, 0x000700000000f243,
    0x000700000001f253, 0x0007252423f6f261, 0x0007252423f6f261, 0x0007252423f6f261,
    0x0007252423f7f263, 0x000700000001f27b, 0x0007252726faf270, 0x0007252726fb4287,
    0x0007000000014293, 0x00070000000042a3, 0x00072a29284642b1, 0x00072a29284742b3,
    0x00070000000142b2, 0x00070000000142c3, 0x00070000000142db, 0x00072d2c2b4a92e5,
    0x00072d2c2b4a92e5, 0x00072d2c2b4a92e5, 0x00072d2c2b4b92e7, 0x00070000000192e2,
    0x00070000000092fb, 0x00072d2f2e9e92f0, 0x00072d2f2e9f6307, 0x0007000000006313,
    0x000700000001632b, 0x00073231306ef33d, 0x00073231306ef33d, 0x00073231306ef33d,
    0x00073231306ff33f, 0x0007323133ffa347, 0x000700000001a353, 0x000700000001a363,
    0x0007363534a6a371, 0x0007363534a6a371, 0x0007363534a7a373, 0x000700000000a383,
    0x000700000001a382, 0x000700000001a39b, 0x0007393837aaa390, 0x0007393837ab53af,
    0x000739383a5f03b7, 0x00070000000103c3, 0x00070000000003d3, 0x00073d3c3b0703d2,
    0x00070000000003e3, 0x00070000000003f3, 0x000700000001040b, 0x0007403f3e0b4417,
    0x0007000000004423, 0x0007000000004433, 0x0007434241474443, 0x0007000000004442,
    0x0007000000004453, 0x000700000000446b, 0x00074645444ab475, 0x00074645444bb477,
    0x000700000001b472, 0x000700000000b483, 0x000700000001b493, 0x0007494847b6b4a1,
    0x0007494847b7b4a3, 0x000700000001b4a2, 0x000700000000b4b3, 0x000700000000b4cb,
    0x00074c4b4aba44d5, 0x00074c4b4abb44d7, 0x00070000000144d2, 0x00070000000044eb,
    0x00074c4e4d4e44e0, 0x00074c4e4d4e04f5, 0x00074c4e4d4e04f5, 0x00074c4e4d4e04f5,
    0x00074c4e4d4f04f7, 0x0007000000010503, 0x0007000000010513, 0x000751504f070523,
    0x000700000001053b, 0x00075153520b7547, 0x0007000000007542, 0x0007000000007553,
    0x0007000000017563, 0x0007565554767579, 0x000756555477757b, 0x00075655577b6587,
    0x0007000000016593, 0x00070000000165ab, 0x00075a59586f65a2, 0x000700000001d5b7,
    0x000700000001d5c3, 0x000700000000d5c2, 0x000700000001d5d3, 0x00075d5c5bd7d5e3,
    0x000700000000d5e2, 0x000700000000d5fb, 0x00075d5f5edbd5f2, 0x0007000000011607,
    0x0007000000001613, 0x000700000000162b, 0x00076261601e163d, 0x00076261601e163d,
    0x00076261601f163f, 0x00076261631ed64d, 0x00076261631ed64d, 0x00076261631fd64f,
    0x0007626164df3657, 0x0007000000003663, 0x0007000000013673, 0x0007676665363689,
    0x0007676665363689, 0x000767666537368b, 0x00076766683b3682, 0x0007000000003697,
    0x00070000000136a3, 0x00070000000036a2, 0x00070000000136b3, 0x00076b6a693636c1,
    0x00076b6a693736c3, 0x00070000000036c2, 0x00070000000036db, 0x00076b6d6c3b36d2,
    0x000700000001e6e7, 0x000700000001e6f3, 0x000700000001e703, 0x0007706f6ee7e713,
    0x000700000001e723, 0x000700000001e73b, 0x0007737271eaa745, 0x0007737271eba747,
    0x000700000000a742, 0x000700000000a753, 0x000700000001a76b, 0x0007767574aea760,
    0x0007767574aea775, 0x0007767574afa777, 0x000700000001a783, 0x000700000001a782,
    0x000700000001a793, 0x0007797877a7a7ab, 0x000779787aaae7b5, 0x000779787aabe7b7,
    0x000700000001e7c3, 0x000700000001e7d3, 0x00077d7c7be6e7e9, 0x00077d7c7be6e7e9,
    0x00077d7c7be7e7eb, 0x00077d7c7eeb97f7, 0x0007000000019803, 0x0007000000009813,
    0x000781807f969821, 0x000781807f979823, 0x0007000000019822, 0x0007000000019833,
    0x000700000001984b, 0x00078483829b5857, 0x0007000000015863, 0x000700000001587b,
    0x00078786855ee885, 0x00078786855ee885, 0x00078786855ee885, 0x00078786855ee885,
    0x00078786855fe887, 0x000700000000e893, 0x000700000001e8a3, 0x00078a8988e7e8b3,
    0x000700000001e8cb, 0x00078a8c8beaf8d5, 0x00078a8c8bebf8d7, 0x000700000001f8d2,
    0x000700000000f8e3, 0x000700000001f8fb, 0x00078f8e8dfff8f2, 0x000700000000f8f2,
    0x000700000001f8f2, 0x000700000001f8f2, 0x000700000000f8f2, 0x000700000001f8f2,
    0x000700000001f8f2, 0x000700000000f8f2, 0x000700000000f8f2, 0x000700000000f8f2,
    0x000700000001f8f2, 0x000700000001f8f2, 0x000700000000f8f2, 0x000700000001f8f2,
    0x000700000001f8f2, 0x000700000000f8f2, 0x000700000001f8f2, 0x000700000001f8f2,
    0x000700000001f8f2, 0x000700000001f8f2, 0x000700000000f8f2, 0x000700000000f8f2,
    0x000700000000f8f2, 0x000700000000f8f2, 0x000700000001f8f2, 0x000700000001f8f2,
    0x000700000000f8f2, 0x000700000000f8f2, 0x000700000001f8f2, 0x000700000000f8f2,
    0x000700000001f8f2, 0x000700000000f8f2, 0x000700000001f8f2, 0x000700000000f8f2,
];
// PACKR: 240 cycles
#[rustfmt::skip]
const PACKR: &[u64] = &[
    0x0000000000000002, 0x00000000000170b7, 0x00040000000070c3, 0x00060000000070db,
    0x00070b0c0d7f70d2, 0x00070000000130e7, 0x00070000000030e2, 0x00070000000130fb,
    0x00070e0f0d3e510d, 0x00070e0f0d3e510d, 0x00070e0f0d3e510d, 0x00070e0f0d3f510f,
    0x0007100f0d5ed115, 0x0007100f0d5fd117, 0x000700000001d123, 0x000700000000d122,
    0x000700000001d133, 0x0007111213d6d141, 0x0007111213d6d141, 0x0007111213d7d143,
    0x000700000000d153, 0x000700000000d152, 0x000700000001d163, 0x0007141516d3d17b,
    0x0007171516dad170, 0x0007171516db118f, 0x00071815161fa19f, 0x0007191516aec1a5,
    0x0007191516aec1a5, 0x0007191516aec1a5, 0x0007191516afc1a7, 0x000700000001c1b3,
    0x000700000001c1b2, 0x000700000000c1c3, 0x00071a1b1cc6c1c0, 0x00071a1b1cc7c1db,
    0x00071d1b1ccaf1ed, 0x00071d1b1ccaf1ed, 0x00071d1b1ccaf1ed, 0x00071d1b1ccbf1ef,
    0x00071e1b1cffa1f7, 0x000700000001a203, 0x000700000000a213, 0x00071f2021a7a212,
    0x000700000000a22b, 0x0007222021aaa220, 0x0007222021ab4237, 0x0007000000004243,
    0x0007000000004253, 0x000723242547426b, 0x00072624254b6277, 0x0007000000006283,
    0x0007000000016293, 0x00072728296762a3, 0x00070000000062b3, 0x00070000000162c3,
    0x00072a2b2c6362db, 0x00072d2b2c6bb2e7, 0x000700000001b2fb, 0x00072e2f2cbeb2f0,
    0x00072e2f2cbe430d, 0x00072e2f2cbf430f, 0x0007302f2c4e4300, 0x0007302f2c4f2317,
    0x0007000000012312, 0x000700000000232b, 0x000731322c2f2322, 0x0007000000006337,
    0x0007000000016343, 0x000700000000635b, 0x00073334356ef365, 0x00073334356ff367,
    0x000700000000f37b, 0x0007363735ff6387, 0x0007000000006393, 0x0007000000016392,
    0x00070000000063ab, 0x000738393a6e63bd, 0x000738393a6f63bf, 0x00073b393a6f53c7,
    0x00070000000053d3, 0x00070000000153e3, 0x00073c3d3e5753e2, 0x00070000000153f3,
    0x0007000000015403, 0x000700000000541b, 0x00073f40415a2425, 0x00073f40415a2425,
    0x00073f40415b2427, 0x0007000000012433, 0x0007000000002432, 0x000700000001244b,
    0x00074243442fe457, 0x000700000001e463, 0x000700000001e473, 0x0007454647e6e481,
    0x0007454647e7e483, 0x000700000001e482, 0x000700000001e493, 0x000700000000e492,
    0x000700000000e4a3, 0x000748494ae3e4bb, 0x00074b494aebe4b2, 0x000700000000f4c7,
    0x000700000001f4c2, 0x000700000000f4db, 0x00074c4d4affb4e7, 0x000700000001b4f3,
    0x000700000001b4f2, 0x000700000001b503, 0x00074e4f50b7b513, 0x000700000000b523,
    0x000700000001b53b, 0x0007515253bbb532, 0x000700000001b547, 0x000700000001b553,
    0x000700000001b56b, 0x0007545556beb560, 0x0007545556bfa577, 0x000700000001a572,
    0x000700000000a583, 0x000700000000a593, 0x0007575859a6a5a1, 0x0007575859a7a5a3,
    0x000700000001a5a2, 0x000700000001a5b3, 0x000700000001a5c3, 0x00075a5b5ca3a5c2,
    0x000700000001a5db, 0x00075d5b5caba5d2, 0x000700000001b5e7, 0x000700000000b5fb,
    0x00075e5f5cbe8605, 0x00075e5f5cbe8605, 0x00075e5f5cbf8607, 0x0007000000008613,
    0x000700000000862b, 0x00076061628ea63d, 0x00076061628fa63f, 0x0007636162afa632,
    0x000700000001a647, 0x000700000000a642, 0x000700000000a653, 0x000700000001a652,
    0x000700000000a663, 0x0007646566a7a673, 0x000700000001a68b, 0x0007676866aad69d,
    0x0007676866abd69f, 0x0007696866df56a7, 0x00070000000156bb, 0x00076a6b665fd6cf,
    0x00076c6b66df96df, 0x00076d6b669e96d0, 0x00076d6b669e86e5, 0x00076d6b669f86e7,
    0x00070000000086fb, 0x00076e6f668e7705, 0x00076e6f668e7705, 0x00076e6f668e7705,
    0x00076e6f668f7707, 0x0007000000007702, 0x0007000000007713, 0x0007000000007712,
    0x0007000000017723, 0x0007707172777733, 0x0007000000007743, 0x0007000000007753,
    0x0007737475727769, 0x000773747573776b, 0x00077674757b7762, 0x0007000000010777,
    0x0007000000010783, 0x0007000000010793, 0x00077778790707a3, 0x00070000000107b3,
    0x00070000000007b2, 0x00070000000007c3, 0x00077a7b7c0207d9, 0x00077a7b7c0307db,
    0x00077d7b7c0b07d2, 0x00070000000007d2, 0x00070000000107d2, 0x00070000000107d2,
    0x00070000000007d2, 0x00070000000107d2, 0x00070000000007d2, 0x00070000000107d2,
    0x00070000000007d2, 0x00070000000107d2, 0x00070000000007d2, 0x00070000000007d2,
    0x00070000000007d2, 0x00070000000007d2, 0x00070000000107d2, 0x00070000000107d2,
    0x00070000000107d2, 0x00070000000107d2, 0x00070000000107d2, 0x00070000000107d2,
    0x00070000000107d2, 0x00070000000107d2, 0x00070000000007d2, 0x00070000000107d2,
    0x00070000000107d2, 0x00070000000007d2, 0x00070000000107d2, 0x00070000000007d2,
    0x00070000000107d2, 0x00070000000007d2, 0x00070000000107d2, 0x00070000000007d2,
    0x00070000000107d2, 0x00070000000007d2, 0x00070000000107d2, 0x00070000000107d2,
    0x00070000000007d2, 0x00070000000107d2, 0x00070000000107d2, 0x00070000000107d2,
    0x00070000000107d2, 0x00070000000107d2, 0x00070000000107d2, 0x00070000000007d2,
    0x00070000000107d2, 0x00070000000007d2, 0x00070000000007d2, 0x00070000000007d2,
    0x00070000000107d2, 0x00070000000107d2, 0x00070000000007d2, 0x00070000000107d2,
    0x00070000000107d2, 0x00070000000107d2, 0x00070000000007d2, 0x00070000000007d2,
    0x00070000000107d2, 0x00070000000107d2, 0x00070000000007d2, 0x00070000000107d2,
];
// UP: 240 cycles
#[rustfmt::skip]
const UP: &[u64] = &[
    0x0000000000000157, 0x000000000000116b, 0x000002001615e175, 0x000002001615e175,
    0x000002001615f177, 0x0000000000001183, 0x0000000000000193, 0x00000319181771a3,
    0x00000000000011a2, 0x00000000000011b3, 0x00000000000011cb, 0x0000031c1b1ab1c2,
    0x00000000000011d7, 0x00000000000011e3, 0x00000000000001e2, 0x00000000000011f3,
    0x0000031f1e1d7203, 0x0000000000001213, 0x0000000000000223, 0x000003222120323b,
    0x000001222123b232, 0x000000000000124f, 0x000001222124f257, 0x0000000000001252,
    0x0000000000000263, 0x0000000000000273, 0x0000032726256281, 0x0000032726257283,
    0x000000000000129b, 0x000002272928a2a5, 0x000002272928b2a7, 0x00000000000012b3,
    0x00000000000012c3, 0x0000032c2b2a72d3, 0x00000000000002d2, 0x00000000000012eb,
    0x0000022c2e2db2f7, 0x0000000000001303, 0x000000000000131b, 0x00000331302fe310,
    0x00000331302fe32d, 0x00000331302ff32f, 0x000001313032f322, 0x0000000000001337,
    0x0000000000000343, 0x0000000000000353, 0x0000033534337352, 0x0000000000000363,
    0x0000000000000362, 0x0000000000000373, 0x0000000000000372, 0x0000000000001383,
    0x000003383736339b, 0x000001383739a3a5, 0x000001383739b3a7, 0x00000000000003b3,
    0x00000000000013c3, 0x0000033c3b3a73d3, 0x00000000000013d2, 0x00000000000013e3,
    0x00000000000013fb, 0x0000033f3e3db407, 0x000000000000141b, 0x0000023f4140f427,
    0x0000000000001422, 0x0000000000000433, 0x0000000000000432, 0x0000000000001443,
    0x0000034443427442, 0x0000000000001453, 0x000000000000146b, 0x000002444645a475,
    0x000002444645a475, 0x000002444645b477, 0x0000000000001472, 0x000000000000048b,
    0x000002444847f497, 0x00000000000004ab, 0x000002444a49f4a2, 0x00000000000014b7,
    0x00000000000004cb, 0x000002444c4be4d5, 0x000002444c4be4d5, 0x000002444c4bf4d7,
    0x00000000000014e3, 0x00000000000004e2, 0x00000000000014f3, 0x0000034f4e4d7503,
    0x000000000000051b, 0x0000024f5150b527, 0x0000000000000533, 0x0000000000001543,
    0x0000035453526551, 0x0000035453526551, 0x0000035453526551, 0x0000035453527553,
    0x0000000000001552, 0x0000000000001563, 0x0000000000001573, 0x0000035756553572,
    0x000000000000058b, 0x000001575658b597, 0x0000000000000592, 0x00000000000015a3,
    0x00000000000015b3, 0x0000035b5a5975b2, 0x00000000000005c3, 0x00000000000015d3,
    0x00000000000005eb, 0x0000035e5d5cb5e2, 0x00000000000015ff, 0x0000015e5d5ff607,
    0x0000000000001613, 0x0000000000001623, 0x0000036261606631, 0x0000036261607633,
    0x000000000000164b, 0x000002626463a655, 0x000002626463a655, 0x000002626463b657,
    0x0000000000000663, 0x0000000000000673, 0x0000036766657683, 0x0000000000001693,
    0x00000000000006ab, 0x0000036a6968a6b5, 0x0000036a6968b6b7, 0x00000000000006b2,
    0x00000000000006c3, 0x00000000000016c2, 0x00000000000016d3, 0x0000036d6c6b66e9,
    0x0000036d6c6b66e9, 0x0000036d6c6b66e9, 0x0000036d6c6b66e9, 0x0000036d6c6b66e9,
    0x0000036d6c6b66e9, 0x0000036d6c6b66e9, 0x0000036d6c6b76eb, 0x0000016d6c6eb6f7,
    0x000000000000170b, 0x0000026d706fe700, 0x0000026d706fe715, 0x0000026d706fe715,
    0x0000026d706fe715, 0x0000026d706fe715, 0x0000026d706ff717, 0x0000000000000723,
    0x000000000000073b, 0x000003737271f747, 0x0000000000001753, 0x0000000000001763,
    0x0000037675747762, 0x0000000000001773, 0x0000000000000772, 0x000000000000178b,
    0x000002767877b782, 0x0000000000001797, 0x0000000000001792, 0x00000000000007a3,
    0x00000000000017a2, 0x00000000000007b3, 0x0000037b7a7977cb, 0x0000017b7a7cb7d7,
    0x00000000000017e3, 0x00000000000017f3, 0x0000037f7e7d6809, 0x0000037f7e7d6809,
    0x0000037f7e7d6809, 0x0000037f7e7d780b, 0x0000017f7e80b817, 0x0000000000000823,
    0x0000000000000822, 0x0000000000000833, 0x0000038382817832, 0x000000000000184b,
    0x000001838284b857, 0x0000000000000852, 0x0000000000001863, 0x0000000000001862,
    0x000000000000187b, 0x000003878685f88f, 0x000001878688e895, 0x000001878688e895,
    0x000001878688e895, 0x000001878688f897, 0x0000000000000892, 0x00000000000008a3,
    0x00000000000018b3, 0x0000038b8a8978c3, 0x00000000000008c2, 0x00000000000008db,
    0x0000028b8d8ca8e5, 0x0000028b8d8cb8e7, 0x00000000000018e2, 0x00000000000008f3,
    0x00000000000018f2, 0x0000000000001903, 0x000003908f8e7913, 0x0000000000001923,
    0x0000000000001922, 0x000000000000093b, 0x000003939291b947, 0x0000000000001953,
    0x0000000000001952, 0x0000000000000963, 0x0000039695947962, 0x0000000000001973,
    0x000000000000198b, 0x000002969897a980, 0x000002969897a995, 0x000002969897a995,
    0x000002969897a995, 0x000002969897b997, 0x00000000000019a3, 0x00000000000009b3,
    0x0000039b9a9979cb, 0x0000019b9a9ca9c0, 0x0000019b9a9cb9d7, 0x00000000000019eb,
    0x0000029b9e9df9f7, 0x0000000000001a03, 0x0000000000001a13, 0x000003a1a09f7a23,
    0x0000000000001a33, 0x0000000000001a43, 0x000003a4a3a23a5b, 0x000001a4a3a5ba52,
    0x0000000000001a52, 0x0000000000001a52, 0x0000000000000a52, 0x0000000000001a52,
    0x0000000000001a52, 0x0000000000001a52, 0x0000000000001a52, 0x0000000000001a52,
    0x0000000000001a52, 0x0000000000000a52, 0x0000000000001a52, 0x0000000000000a52,
];
// UPR: 240 cycles
#[rustfmt::skip]
const UPR: &[u64] = &[
    0x0000000000000157, 0x0000000000001163, 0x0000000000000173, 0x0000031516176189,
    0x000003151617718b, 0x000001181617b19f, 0x000001191617e1a5, 0x000001191617f1a7,
    0x00000000000011a2, 0x00000000000011b3, 0x00000000000011c3, 0x0000031a1b1c71d3,
    0x00000000000011e3, 0x00000000000001fb, 0x0000031d1e1fa20d, 0x0000031d1e1fb20f,
    0x000001201e1ff202, 0x0000000000001217, 0x0000000000001212, 0x0000000000001223,
    0x0000000000001233, 0x0000032122237232, 0x0000000000000243, 0x0000000000001253,
    0x0000000000000263, 0x000003242526327b, 0x000001272526a28d, 0x000001272526b28f,
    0x000001282526f297, 0x00000000000002ab, 0x000002292a26e2b5, 0x000002292a26f2b7,
    0x00000000000002b2, 0x00000000000012c3, 0x00000000000012d3, 0x0000032b2c2d72e3,
    0x00000000000002fb, 0x0000022e2f2db307, 0x0000000000001313, 0x000000000000132b,
    0x000003303132e335, 0x000003303132f337, 0x0000000000000343, 0x0000000000000353,
    0x0000033334356350, 0x0000033334356361, 0x0000033334357363, 0x0000000000001362,
    0x000000000000137b, 0x000002363735a385, 0x000002363735b387, 0x000000000000139b,
    0x000002383935e390, 0x000002383935f3af, 0x0000013a3935f3a2, 0x00000000000013b7,
    0x00000000000003b2, 0x00000000000013c3, 0x00000000000003c2, 0x00000000000013d3,
    0x0000033b3c3d73d2, 0x00000000000013e3, 0x00000000000003e2, 0x00000000000003fb,
    0x0000023e3f3da405, 0x0000023e3f3da405, 0x0000023e3f3db407, 0x0000000000001402,
    0x0000000000001413, 0x0000000000001423, 0x000003404142743b, 0x000001434142a430,
    0x000001434142b447, 0x0000000000001453, 0x000000000000146b, 0x000003444546f477,
    0x0000000000001483, 0x0000000000000493, 0x00000347484964a9, 0x00000347484964a9,
    0x00000347484974ab, 0x0000014a4849a4a0, 0x0000014a4849b4b7, 0x00000000000004c3,
    0x00000000000004d3, 0x0000034b4c4d64d0, 0x0000034b4c4d64e1, 0x0000034b4c4d64e1,
    0x0000034b4c4d74e3, 0x00000000000014e2, 0x00000000000014fb, 0x0000024e4f4da4f0,
    0x0000024e4f4db507, 0x0000000000001513, 0x0000000000001523, 0x0000035051526531,
    0x0000035051527533, 0x000000000000154b, 0x000002535452a555, 0x000002535452a555,
    0x000002535452b557, 0x0000000000000563, 0x0000000000000573, 0x0000035556577583,
    0x000000000000059b, 0x000002585957b5a7, 0x00000000000015b3, 0x00000000000015c3,
    0x0000035a5b5c65d1, 0x0000035a5b5c75d3, 0x00000000000005e3, 0x00000000000005fb,
    0x0000035d5e5fa605, 0x0000035d5e5fa605, 0x0000035d5e5fb607, 0x0000000000001613,
    0x0000000000001623, 0x0000036061626620, 0x0000036061626639, 0x000003606162763b,
    0x000001636162a630, 0x000001636162a645, 0x000001636162a645, 0x000001636162b647,
    0x0000000000000653, 0x0000000000001663, 0x0000036465666671, 0x0000036465667673,
    0x0000000000000672, 0x000000000000068b, 0x000002676866b682, 0x0000000000000697,
    0x00000000000006a3, 0x00000000000016b3, 0x000003696a6b76cb, 0x0000016c6a6bb6d7,
    0x00000000000016e3, 0x00000000000016f3, 0x0000036d6e6f6701, 0x0000036d6e6f7703,
    0x0000000000001713, 0x000000000000072b, 0x000003707172b737, 0x0000000000001743,
    0x000000000000075b, 0x000003737475e765, 0x000003737475e765, 0x000003737475f767,
    0x0000000000001773, 0x0000000000001783, 0x0000037677787793, 0x00000000000017a3,
    0x00000000000017a2, 0x00000000000017b3, 0x000003797a7b27c9, 0x000003797a7b37cb,
    0x0000017c7a7bb7c2, 0x00000000000017df, 0x0000017d7a7bf7d2, 0x00000000000017e7,
    0x00000000000017f3, 0x0000000000001803, 0x0000037e7f807813, 0x000000000000182b,
    0x000002818280b837, 0x0000000000001843, 0x000000000000085b, 0x000003838485f867,
    0x0000000000001862, 0x0000000000001873, 0x0000000000001883, 0x0000038687887882,
    0x0000000000001893, 0x00000000000008a3, 0x00000000000008a2, 0x00000000000018b3,
    0x000003898a8b38cb, 0x0000018c8a8ba8d5, 0x0000018c8a8bb8d7, 0x00000000000018e3,
    0x00000000000018f3, 0x0000038d8e8f790b, 0x000001908e8fb917, 0x0000000000001923,
    0x000000000000093b, 0x000003919293f947, 0x0000000000001942, 0x0000000000001953,
    0x0000000000000963, 0x0000039495966971, 0x0000039495967973, 0x0000000000000983,
    0x0000000000000993, 0x00000397989939ab, 0x0000019a9899a9b5, 0x0000019a9899b9b7,
    0x00000000000019cb, 0x0000029b9c99e9d5, 0x0000029b9c99f9d7, 0x00000000000009eb,
    0x0000029d9e99f9e2, 0x00000000000009f7, 0x00000000000009f2, 0x0000000000001a03,
    0x0000000000001a02, 0x0000000000001a13, 0x0000039fa0a17a23, 0x0000000000000a3b,
    0x000002a2a3a1aa30, 0x000002a2a3a1ba32, 0x0000000000001a32, 0x0000000000000a32,
    0x0000000000001a32, 0x0000000000001a32, 0x0000000000001a32, 0x0000000000000a32,
    0x0000000000001a32, 0x0000000000001a32, 0x0000000000001a32, 0x0000000000001a32,
    0x0000000000000a32, 0x0000000000001a32, 0x0000000000001a32, 0x0000000000001a32,
    0x0000000000001a32, 0x0000000000001a32, 0x0000000000001a32, 0x0000000000001a32,
    0x0000000000001a32, 0x0000000000000a32, 0x0000000000001a32, 0x0000000000000a32,
    0x0000000000000a32, 0x0000000000001a32, 0x0000000000001a32, 0x0000000000000a32,
    0x0000000000001a32, 0x0000000000001a32, 0x0000000000001a32, 0x0000000000001a32,
];
