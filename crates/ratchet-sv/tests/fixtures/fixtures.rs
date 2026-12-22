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

// ---- Batch array + Next array (P3): per-element push (one via
// &mut helper on an element), entry reads, elementwise next
// auto-commit, drain-as-value in commit. ----

#[cl_component(synth)]
pub struct BatchArrayStage {
    #[state(default = 0)]
    pub total: u64,
    #[state(default = [0u64; 2])]
    pub regs: [u64; 2],
    #[next]
    pub regs_next: [Next<u64>; 2],
    #[pending(vis = bypass)]
    pub batches: [PendingBatch<u64, 2>; 2],
}

impl BatchArrayStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl BatchArrayStage {
    #[callee(vis = bypass)]
    pub fn push0(&mut self, v: u64) {
        self.batches[0].push(v);
    }

    #[callee(vis = bypass)]
    pub fn push1(&mut self, v: u64) {
        pure::push_req(&mut self.batches[1], v);
    }

    #[once]
    pub fn latch(&mut self) {
        if self.batches[1].len() >= 2 {
            let a = self.batches[1][0];
            let b = self.batches[1].as_slice()[1];
            self.regs_next[0].set(a.wrapping_add(b));
            self.regs_next[1].set(self.batches[1].iter().count() as u64);
        }
    }

    #[commit]
    pub fn apply(&mut self) {
        for v in self.batches[0].drain() {
            self.total = self.total.wrapping_add(v);
        }
        let d = self.batches[1].drain();
        for v in d {
            self.total = self.total.wrapping_add(v.wrapping_mul(2));
        }
    }
}

// ---- Drain-as-value (P3): next(), for over the remainder,
// break leaving a partially-consumed drain, count(). ----

#[cl_component(synth)]
pub struct BatchDrainValueStage {
    #[state(default = 0)]
    pub total: u64,
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 4>,
}

impl BatchDrainValueStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl BatchDrainValueStage {
    #[callee(vis = bypass)]
    pub fn push(&mut self, v: u64) {
        self.batch.push(v);
    }

    #[commit]
    pub fn apply(&mut self) {
        let mut d = self.batch.drain();
        self.total = self
            .total
            .wrapping_add((d.len() as u64).wrapping_mul(100));
        for v in &mut d {
            if v == 99 {
                break;
            }
            self.total = self.total.wrapping_add(v.wrapping_mul(10));
        }
        self.total = self.total.wrapping_add(d.len() as u64);
        self.total = self.total.wrapping_add((d.count() as u64).wrapping_mul(1000));
    }
}

// ---- Slice/iter entry peek (P3): as_slice held in a local,
// first/last/get, iter().next(), clear. ----

#[cl_component(synth)]
pub struct BatchSliceStage {
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 4>,
    #[pending(vis = bypass)]
    pub out: Pending<u64>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl BatchSliceStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl BatchSliceStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.batch.push(v);
    }

    #[once]
    pub fn process(&mut self) {
        if self.batch.len() < 3 || self.out.valid() {
            return;
        }
        let s = self.batch.as_slice();
        let sum = s[0]
            .wrapping_add(s[1])
            .wrapping_add(*s.last().unwrap())
            .wrapping_add(*s.get(2).unwrap())
            .wrapping_add(*s.first().unwrap());
        let it = self.batch.iter();
        let rest = it.count() as u64;
        let has: u64 = if s.contains(&s[0]) { 1 } else { 0 };
        self.out.set(sum.wrapping_add(rest).wrapping_add(has));
        self.batch.clear();
    }

    #[once]
    pub fn forward(&mut self) {
        if self.out.valid() {
            let v = self.out.consume();
            let _ = self.send.try_call(v);
        }
    }
}

// ---- Freed-before-set + batch segment arithmetic (P3):
// guard-implies-valid consume frees the slot check; pushes
// around a dominating drain split into room + capacity. ----

#[cl_component(synth)]
pub struct FreedSegStage {
    #[state(default = 0)]
    pub total: u64,
    #[next]
    pub total_next: Next<u64>,
    #[state(default = false)]
    pub seeded: bool,
    #[next]
    pub seeded_next: Next<bool>,
    #[pending]
    pub req: Pending<u64>,
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 3>,
    #[pending(vis = bypass)]
    pub staging: Pending<u64>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl FreedSegStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl FreedSegStage {
    #[once]
    pub fn seed_once(&mut self) {
        if !self.seeded {
            self.req.set(7);
            self.seeded_next.set(true);
        }
    }

    #[callee(rdy = self.req.valid())]
    pub fn refill(&mut self, v: u64) {
        let old = self.req.consume();
        self.req.set(v.wrapping_add(old));
    }

    #[callee(vis = bypass)]
    pub fn seg(&mut self, v: u64) {
        self.batch.push(v);
        let mut sum = 0u64;
        for x in self.batch.drain() {
            sum = sum.wrapping_add(x);
        }
        self.staging.set(sum);
        self.batch.push(v.wrapping_add(1));
        self.batch.push(v.wrapping_add(2));
    }

    #[once]
    pub fn process(&mut self) {
        if self.staging.valid() {
            let sum = self.staging.consume();
            self.total_next.set(self.total.wrapping_add(sum));
        }
        if self.req.valid() {
            let v = self.req.peek();
            let _ = self.send.try_call(v);
        }
    }
}
// ---- P3 hole shapes: consume-before-set, drain-before-push,
// next-peek, tuple-struct value. `replace` frees its slot on
// every path before setting it, so derived ready excludes the
// slot-free condition (ready stays high with the slot full);
// `flush_push` drains its batch before pushing, so derived ready
// excludes the batch-full condition. `process` peeks (does not
// take) the standalone Next bonus latched the same cycle. ----

#[derive(Clone, Copy)]
pub struct Wrap(pub u64, pub u32);

#[cl_component(synth)]
pub struct HoleStage {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 4>,
    #[pending(vis = bypass)]
    pub bonus_req: Pending<u64>,
    #[next]
    pub bonus: Next<u64>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl HoleStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl HoleStage {
    #[callee(vis = bypass)]
    pub fn replace(&mut self, v: u64) -> Option<u64> {
        let old = self.req.try_consume();
        self.req.set(v);
        old
    }

    #[callee(vis = bypass)]
    pub fn flush_push(&mut self, v: u64) -> u64 {
        let mut sum = 0u64;
        for x in self.batch.drain() {
            sum = sum.wrapping_add(x);
        }
        self.batch.push(v);
        self.batch.push(v.wrapping_add(1));
        self.batch.push(v.wrapping_add(2));
        self.batch.push(v.wrapping_add(3));
        sum
    }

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

    #[once]
    pub fn process(&mut self) {
        if !self.req.valid() {
            return;
        }
        let b = if self.bonus.valid() {
            self.bonus.peek()
        } else {
            0
        };
        let w = Wrap(self.req.peek().wrapping_add(b), 7);
        let _ = self.send.try_call(w.0.wrapping_add(w.1 as u64));
    }
}

// ---- Integer `!` (bitwise, not logical) + bit-count family.
// Regression: `!u32` must lower to SV `~`, not `!` (which would
// truncate to one bit); directed values carry high bits. ----

pub const INT_MASK: u32 = !0x8000_0000;

#[cl_component(synth)]
pub struct IntStage {
    #[state(default = 0)]
    pub acc: u64,
    #[next]
    pub acc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl IntStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl IntStage {
    #[callee(vis = bypass)]
    pub fn eval(&mut self, v: u64) {
        self.req.set(v);
    }

    #[once]
    pub fn process(&mut self) {
        if !self.req.valid() {
            return;
        }
        let v = self.req.consume();
        let a = !(v as u32);
        let b = !((v >> 32) as i32);
        let c = !v;
        let d = v.count_ones() as u64;
        let e = (v as u32).leading_zeros() as u64;
        let f = v.trailing_zeros() as u64;
        let g = (v as u16).count_zeros() as u64;
        let h = if v == 0 { 0 } else { v.ilog2() as u64 };
        let i = v.rotate_left(13) ^ v.rotate_right(7);
        let j = (v as u32).swap_bytes() as u64;
        let flag = !(v == 0);
        self.acc_next.set(self.acc.wrapping_add(c));
        let out = (a & INT_MASK) as u64
            ^ ((b as u32 as u64) << 32)
            ^ c
            ^ (d << 8)
            ^ (e << 16)
            ^ (f << 24)
            ^ (g << 40)
            ^ (h << 48)
            ^ i
            ^ (j << 32)
            ^ (flag as u64)
            ^ self.acc;
        let _ = self.send.try_call(out);
    }
}
