// Fixture components for the SV P1 equivalence harness: shapes the
// stdlib corpus does not exercise (PendingBatch, pure helpers with
// the `&mut` single-field form, payload enums/structs, peek_mut,
// multi-site callees/callers, Bits, standalone Next, div/mod cost,
// blackbox shell). This file is both compiled for the CL side
// (included by `equivalence.rs`) and passed as source text to the
// emitter, so both sides lower the identical definition.

use ratchet::{
    cl_component, cl_impl, cl_pure, Bits, Caller, Next, Pending, PendingBatch,
    Poison,
};

// ---- PendingBatch: capped alloc, push through &mut helper,
// commit drains in order. The testbench calls `alloc` up to three
// times per cycle (multi-site callee, method_sites = 3). ----

#[cl_pure]
pub mod pure {
    use super::{Next, PendingBatch};

    pub fn push_req(batch: &mut PendingBatch<u64, 2>, v: u64) {
        batch.push(v);
    }

    pub fn accumulate(next: &mut Next<u64>, cur: u64, d: u64) {
        next.set(cur + d);
    }

    pub fn bump(v: u64) -> u64 {
        v + 1
    }
}

#[cl_component(synth)]
pub struct BatchAlloc {
    #[state(default = [0u64; 8])]
    pub applied: [u64; 8],
    #[state(default = 0)]
    pub applied_len: u32,
    #[pending(vis = bypass)]
    pub alloc_batch: PendingBatch<u64, 2>,
}

impl BatchAlloc {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl BatchAlloc {
    #[callee(vis = bypass)]
    pub fn alloc(&mut self, v: u64) {
        pure::push_req(&mut self.alloc_batch, v);
    }

    #[commit]
    pub fn apply(&mut self) {
        for v in self.alloc_batch.drain() {
            if self.applied_len < 8 {
                self.applied[self.applied_len as usize] = v;
                self.applied_len += 1;
            }
        }
    }
}

// ---- PendingBatch len guard + two pushes in one callee ----

#[cl_component(synth)]
pub struct BatchLenGuard {
    #[state(default = 0)]
    pub total: u64,
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 4>,
}

impl BatchLenGuard {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl BatchLenGuard {
    #[callee(rdy = self.batch.len() < 3, vis = bypass)]
    pub fn push2(&mut self, v: u64) {
        self.batch.push(v);
        self.batch.push(v + 1);
    }

    #[commit]
    pub fn apply(&mut self) {
        for v in self.batch.drain() {
            self.total += v;
        }
    }
}

// ---- Pure helpers + early return + Next auto-commit ----

#[cl_component(synth)]
pub struct HelperStage {
    #[state(default = 0)]
    pub acc: u64,
    #[next]
    pub acc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[pending(vis = bypass)]
    pub out: Pending<u64>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl HelperStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl HelperStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }

    #[once]
    pub fn process(&mut self) {
        if !self.req.valid() || self.out.valid() {
            return;
        }
        let v = self.req.consume();
        pure::accumulate(&mut self.acc_next, self.acc, v);
        self.out.set(pure::bump(v));
    }

    #[once]
    pub fn forward(&mut self) {
        if self.out.valid() && self.send.try_call(self.out.peek()).is_some() {
            self.out.consume();
        }
    }
}

// ---- Payload enum + struct, match, Option local ----

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Msg {
    Data(u64),
    Pair(u32, u32),
    Idle,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Pair {
    pub x: u32,
    pub flag: bool,
}

#[cl_component(synth)]
pub struct EnumStage {
    #[state(default = 0)]
    pub seen: u64,
    #[next]
    pub seen_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<Msg>,
    #[caller]
    pub send: Caller<Pair, ()>,
}

impl EnumStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl EnumStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, m: Msg) {
        self.req.set(m);
    }

    #[once]
    pub fn process(&mut self) {
        if !self.req.valid() {
            return;
        }
        let m = self.req.consume();
        let out: Option<Pair> = match m {
            Msg::Data(v) => Some(Pair {
                x: (v % 1000) as u32,
                flag: v > 100,
            }),
            Msg::Pair(a, b) => Some(Pair {
                x: a + b,
                flag: a > b,
            }),
            Msg::Idle => None,
        };
        self.seen_next.set(self.seen + 1);
        if let Some(p) = out {
            let _ = self.send.try_call(p);
        }
    }
}

// ---- peek_mut payload write; bump ordered before deq by witness ----

#[cl_component(synth)]
pub struct PeekMutStage {
    #[pending(vis = bypass)]
    pub slot: Pending<u64>,
}

impl PeekMutStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl PeekMutStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.slot.set(v);
    }

    #[callee(rdy = self.slot.valid())]
    pub fn bump(&mut self) {
        *self.slot.peek_mut() += 10;
    }

    #[callee(rdy = self.slot.valid())]
    pub fn deq(&mut self) -> u64 {
        self.slot.consume()
    }
}

// ---- Multi-site callee (recv x2) and multi-site caller (send x2) ----

#[cl_component(synth)]
pub struct MultiSiteStage {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[pending(vis = bypass)]
    pub out: Pending<u64>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl MultiSiteStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl MultiSiteStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }

    #[once]
    pub fn process(&mut self) {
        if self.req.valid() && !self.out.valid() {
            let v = self.req.consume();
            self.out.set(v + 1);
        }
    }

    #[once]
    pub fn forward(&mut self) {
        if self.out.valid() {
            let v = self.out.peek();
            if self.send.try_call(v).is_some() {
                self.out.consume();
            } else if self.send.try_call(v + 1000).is_some() {
                self.out.consume();
            }
        }
    }
}

// ---- Bits<12>: wrapping add, slice/concat/zext ----

#[cl_component(synth)]
pub struct BitsStage {
    #[state(default = Bits::<12>::ZERO)]
    pub acc: Bits<12>,
    #[next]
    pub acc_next: Next<Bits<12>>,
    #[pending(vis = bypass)]
    pub req: Pending<Bits<12>>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl BitsStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl BitsStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: Bits<12>) {
        self.req.set(v);
    }

    #[once]
    pub fn process(&mut self) {
        if !self.req.valid() {
            return;
        }
        let v = self.req.consume();
        let sum = self.acc.wrapping_add(v);
        self.acc_next.set(sum);
        let lo: Bits<6> = sum.slice::<6>(0);
        let hi: Bits<6> = sum.slice::<6>(6);
        let rejoined: Bits<12> = hi.concat::<6, 12>(lo);
        let wide: Bits<64> = rejoined.zext::<64>();
        let _ = self.send.try_call(wide.to_u64());
    }
}

// ---- Standalone Next written by a callee, read by a once ----

#[cl_component(synth)]
pub struct NextStage {
    #[state(default = 0)]
    pub total: u64,
    #[next]
    pub total_next: Next<u64>,
    #[next]
    pub bonus: Next<u64>,
    #[pending(vis = bypass)]
    pub bonus_req: Pending<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl NextStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl NextStage {
    #[callee(vis = bypass)]
    pub fn set_bonus(&mut self, v: u64) {
        self.bonus_req.set(v);
    }

    #[once]
    pub fn latch_bonus(&mut self) {
        if self.bonus_req.valid() {
            let v = self.bonus_req.consume();
            self.bonus.set(v);
        }
    }

    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }

    #[once]
    pub fn process(&mut self) {
        if !self.req.valid() {
            return;
        }
        let v = self.req.consume();
        let b = if self.bonus.valid() {
            self.bonus.take()
        } else {
            0
        };
        self.total_next.set(self.total + v + b);
        let _ = self.send.try_call(v + b);
    }
}

// ---- Div/mod cost report + config divisor ----

#[cl_component(synth)]
pub struct DivStage {
    #[state(default = 0)]
    pub acc: u64,
    #[next]
    pub acc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[caller]
    pub send: Caller<u64, ()>,
    pub divisor: u64,
}

impl DivStage {
    pub fn construct(divisor: u64) -> Self {
        Self::cl_new(divisor)
    }
}

#[cl_impl]
impl DivStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }

    #[once]
    pub fn process(&mut self) {
        if !self.req.valid() {
            return;
        }
        let v = self.req.consume();
        let q = v / 3;
        let r = v % self.divisor;
        self.acc_next.set(self.acc + q + r);
        let _ = self.send.try_call(q * 10 + r);
    }
}

// ---- Declared blackbox (D8): shell generation only ----

#[cl_component(blackbox)]
pub struct ExtBlackbox {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl ExtBlackbox {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ExtBlackbox {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }

    #[once]
    pub fn forward(&mut self) {
        if self.req.valid() && self.send.try_call(self.req.peek()).is_some() {
            self.req.consume();
        }
    }
}

// ---- Signed checked arithmetic (fuzz-found regression): the
// range comparison in checked_add/sub lowering must use signed
// literals; bare unsigned literals made it an unsigned compare
// that misjudged negative in-range results as overflow. ----

#[cl_component(synth)]
pub struct CheckedSignedStage {
    #[state(default = 0)]
    pub acc: u64,
    #[next]
    pub acc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<i32>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl CheckedSignedStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl CheckedSignedStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: i32) {
        self.req.set(v);
    }

    #[once]
    pub fn process(&mut self) {
        if !self.req.valid() {
            return;
        }
        let v = self.req.consume();
        let a = v.checked_sub(2000000000).unwrap_or(v) as i64 as u64;
        let b = v.checked_add(2000000000).unwrap_or(0) as i64 as u64;
        let c = v.saturating_sub(2000000000) as i64 as u64;
        let d = v.saturating_add(2000000000) as i64 as u64;
        self.acc_next.set(self.acc.wrapping_add(a ^ b ^ c ^ d));
        let _ = self.send.try_call(a ^ b ^ c ^ d);
    }
}

// ---- Pure-state commit transform (commit-block counter): CL
// runs COMMIT before the first ONCE, so cycle 0 already sees
// cnt = default + step, `seeded` initialized by the initial
// commit, and `drained` still at its default (the aux slot is
// empty at the initial commit). Async reset must load the
// commit transform of the defaults, not the defaults. ----

#[cl_component(synth)]
pub struct CommitCounterStage {
    #[state(default = 5)]
    pub cnt: u32,
    #[state(default = 100)]
    pub acc: u64,
    #[next]
    pub acc_next: Next<u64>,
    #[state(default = 7)]
    pub drained: u64,
    #[state(uninit)]
    pub seeded: Poison<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[pending(vis = bypass)]
    pub aux_req: Pending<u64>,
    #[caller]
    pub send: Caller<u64, ()>,
    pub step: u32,
}

impl CommitCounterStage {
    pub fn construct(step: u32) -> Self {
        Self::cl_new(step)
    }
}

#[cl_impl]
impl CommitCounterStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }

    #[callee(vis = bypass)]
    pub fn aux_recv(&mut self, v: u64) {
        self.aux_req.set(v);
    }

    #[once]
    pub fn process(&mut self) {
        if !self.req.valid() {
            return;
        }
        let v = self.req.consume();
        let t = v
            .wrapping_add(self.cnt as u64)
            .wrapping_add(self.seeded.get())
            .wrapping_add(self.drained);
        self.acc_next.set(self.acc.wrapping_add(t));
        let _ = self.send.try_call(t);
    }

    #[commit]
    pub fn up(&mut self) {
        self.cnt += self.step;
        if let Some(x) = self.aux_req.try_consume() {
            self.drained = self.drained.wrapping_add(x);
        }
        self.seeded.set(0x5eed_u64.wrapping_add(self.cnt as u64));
    }
}
