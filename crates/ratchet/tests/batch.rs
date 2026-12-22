//! PendingBatch tests (spec §1/§3/§4/§5, ruling A): batch occupancy
//! is control state — derived `rdy` includes capacity, guards may do
//! arithmetic over `len()`, entries stay payload.

use ratchet::{bind, cl_component, cl_impl, cl_pure, Caller, Next, Pending, PendingBatch, Sim};

// ---- Nova-shaped capped alloc: cap 2/cycle, commit drains in order ----

#[cl_component]
pub struct CappedAlloc {
    #[state(default = [0u64; 8])]
    pub applied: [u64; 8],
    #[state(default = 0)]
    pub applied_len: usize,
    #[pending(vis = bypass)]
    pub alloc_batch: PendingBatch<u64, 2>,
}

impl CappedAlloc {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl CappedAlloc {
    #[callee(vis = bypass)]
    pub fn alloc(&mut self, v: u64) {
        self.alloc_batch.push(v);
    }

    #[commit]
    pub fn apply(&mut self) {
        for v in self.alloc_batch.drain() {
            self.applied[self.applied_len] = v;
            self.applied_len += 1;
        }
    }
}

fn capped_alloc_sim() -> (Sim, ratchet::CompHandle<CappedAlloc>, Caller<u64, ()>) {
    let mut sim = Sim::new();
    let comp = sim.add(CappedAlloc::construct());
    let mut alloc = Caller::unbound();
    bind(&mut alloc, &comp, CappedAlloc::alloc_ref());
    sim.declare_external(&alloc);
    sim.elaborate().expect("elaborate");
    (sim, comp, alloc)
}

#[test]
fn capped_alloc_rdy_exact_at_cap() {
    let (mut sim, comp, alloc) = capped_alloc_sim();
    let mut got = Vec::new();
    sim.tick_with(|| {
        got.push(alloc.rdy());
        got.push(alloc.try_call(10).is_some());
        got.push(alloc.rdy());
        got.push(alloc.try_call(20).is_some());
        // At cap: rdy falls exactly, try_call is None.
        got.push(alloc.rdy());
        got.push(alloc.try_call(30).is_some());
        got.push(alloc.rdy());
    });
    assert_eq!(got, vec![true, true, true, true, false, false, false]);
    // No side effects from the rejected try_call: only 10, 20 applied,
    // in push order, at the next COMMIT.
    sim.tick();
    assert_eq!(comp.borrow().applied_len, 2);
    assert_eq!(comp.borrow().applied[..2], [10, 20]);
    // Cap is per drain cycle: after COMMIT emptied the batch, two
    // more fit.
    let mut got2 = Vec::new();
    sim.tick_with(|| {
        got2.push(alloc.try_call(30).is_some());
        got2.push(alloc.try_call(40).is_some());
        got2.push(alloc.try_call(50).is_some());
    });
    assert_eq!(got2, vec![true, true, false]);
    sim.tick();
    assert_eq!(comp.borrow().applied[..4], [10, 20, 30, 40]);
}

#[test]
#[should_panic(expected = "rdy() == false")]
fn capped_alloc_call_faults_at_cap() {
    let (mut sim, _comp, alloc) = capped_alloc_sim();
    sim.tick_with(|| {
        alloc.call(1);
        alloc.call(2);
        // rdy() is false at cap: call() faults, never silently drops.
        alloc.call(3);
    });
}

// ---- free-capacity guard arithmetic over two batches (Nova shape) ----

#[cl_component]
pub struct FreeCapacity {
    #[state(default = 3)]
    pub free_count: usize,
    #[state(default = 0)]
    pub applied: usize,
    #[pending]
    pub alloc_batch: PendingBatch<u64, 2>,
    #[pending]
    pub insert_batch: PendingBatch<u64, 2>,
}

impl FreeCapacity {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl FreeCapacity {
    // Guard arithmetic over len()s and state: reservations in both
    // batches count against free capacity. (Spelled with `>` so the
    // guard itself cannot underflow; the derived half adds each
    // batch's own cap conjunct.)
    #[callee(
        rdy = self.free_count
            > self.alloc_batch.len() + self.insert_batch.len()
    )]
    pub fn alloc(&mut self, v: u64) {
        self.alloc_batch.push(v);
    }

    #[callee(
        rdy = self.free_count
            > self.alloc_batch.len() + self.insert_batch.len()
    )]
    pub fn insert(&mut self, v: u64) {
        self.insert_batch.push(v);
    }

    #[commit]
    pub fn apply(&mut self) {
        for _v in self.alloc_batch.drain() {
            self.applied += 1;
            self.free_count -= 1;
        }
        for _v in self.insert_batch.drain() {
            self.applied += 1;
            self.free_count -= 1;
        }
    }
}

#[test]
fn free_capacity_guard_counts_both_batches() {
    let mut sim = Sim::new();
    let comp = sim.add(FreeCapacity::construct());
    let mut alloc = Caller::unbound();
    let mut insert = Caller::unbound();
    bind(&mut alloc, &comp, FreeCapacity::alloc_ref());
    bind(&mut insert, &comp, FreeCapacity::insert_ref());
    sim.declare_external(&alloc);
    sim.declare_external(&insert);
    // Two pushers into different batches, each reading both lens in
    // its guard: sequence the externals with a witness (the Nova
    // declare_schedule shape; vis = bypass on both would cycle
    // setter-vs-guard-reader both ways).
    sim.order_before(comp.id(), "alloc", comp.id(), "insert");
    sim.elaborate().expect("elaborate");

    let mut got = Vec::new();
    sim.tick_with(|| {
        got.push(alloc.try_call(1).is_some()); // alloc len 1
        got.push(alloc.try_call(2).is_some()); // alloc len 2 (cap)
        got.push(alloc.try_call(3).is_some()); // cap: derived rdy false
        got.push(insert.try_call(4).is_some()); // reservations 3 = free
        got.push(insert.try_call(5).is_some()); // free exhausted: guard
        got.push(alloc.rdy());
        got.push(insert.rdy());
    });
    assert_eq!(got, vec![true, true, false, true, false, false, false]);
    sim.tick();
    assert_eq!(comp.borrow().applied, 3);
    assert_eq!(comp.borrow().free_count, 0);
}

// ---- persistence until drained; reset clears ----

#[cl_component]
pub struct Persist {
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 2>,
}

impl Persist {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Persist {
    #[callee(vis = bypass)]
    pub fn push(&mut self, v: u64) {
        self.batch.push(v);
    }

    #[callee]
    pub fn occupancy(&self) -> usize {
        self.batch.len()
    }
}

#[test]
fn batch_persists_until_drained_and_reset_clears() {
    let mut sim = Sim::new();
    let comp = sim.add(Persist::construct());
    let mut push = Caller::unbound();
    let mut occ = Caller::unbound();
    bind(&mut push, &comp, Persist::push_ref());
    bind(&mut occ, &comp, Persist::occupancy_ref());
    sim.declare_external(&push);
    sim.declare_external(&occ);
    sim.order_before(comp.id(), "push", comp.id(), "occupancy");
    sim.elaborate().expect("elaborate");

    // No consumer drains: entries survive COMMIT boundaries (no
    // epoch flip, no end-of-COMMIT clearing).
    sim.tick_with(|| assert!(push.try_call(1).is_some()));
    let mut seen = Vec::new();
    sim.tick_with(|| {
        seen.push(occ.call(()));
        assert!(push.try_call(2).is_some());
        seen.push(occ.call(()));
        assert!(push.try_call(3).is_none());
    });
    assert_eq!(seen, vec![1, 2]);
    sim.tick();
    let mut after = 0;
    sim.tick_with(|| after = occ.call(()));
    assert_eq!(after, 2);

    // Reset empties the batch.
    sim.tick_reset();
    let mut reset_occ = 9;
    sim.tick_with(|| {
        reset_occ = occ.call(());
        assert!(push.rdy());
    });
    assert_eq!(reset_occ, 0);
}

// ---- vis ordering of a len() reader: bypass vs pipe ----

#[cl_component]
pub struct LenReaderBypass {
    #[state(default = 0)]
    pub observed: usize,
    #[next]
    pub observed_next: Next<usize>,
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 4>,
}

impl LenReaderBypass {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl LenReaderBypass {
    #[callee(vis = bypass)]
    pub fn push(&mut self, v: u64) {
        self.batch.push(v);
    }

    #[once]
    pub fn observe(&mut self) {
        self.observed_next.set(self.batch.len());
    }
}

#[cl_component]
pub struct LenReaderPipe {
    #[state(default = 0)]
    pub observed: usize,
    #[next]
    pub observed_next: Next<usize>,
    #[pending(vis = pipe)]
    pub batch: PendingBatch<u64, 4>,
}

impl LenReaderPipe {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl LenReaderPipe {
    #[callee(vis = pipe)]
    pub fn push(&mut self, v: u64) {
        self.batch.push(v);
    }

    #[once]
    pub fn observe(&mut self) {
        self.observed_next.set(self.batch.len());
    }
}

#[test]
fn len_reader_bypass_sees_same_cycle_push() {
    let mut sim = Sim::new();
    let comp = sim.add(LenReaderBypass::construct());
    let mut push = Caller::unbound();
    bind(&mut push, &comp, LenReaderBypass::push_ref());
    sim.declare_external(&push);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| assert!(push.try_call(7).is_some()));
    sim.tick();
    assert_eq!(comp.borrow().observed, 1);
}

#[test]
fn len_reader_pipe_sees_carried_over_len() {
    let mut sim = Sim::new();
    let comp = sim.add(LenReaderPipe::construct());
    let mut push = Caller::unbound();
    bind(&mut push, &comp, LenReaderPipe::push_ref());
    sim.declare_external(&push);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| assert!(push.try_call(7).is_some()));
    sim.tick();
    // Pipe: the reader ran before the pusher in cycle 1 (len 0,
    // auto-committed in cycle 2), then observes the carried-over
    // entry in cycle 2 (auto-committed in cycle 3).
    assert_eq!(comp.borrow().observed, 0);
    sim.tick();
    assert_eq!(comp.borrow().observed, 1);
    let mut sim2 = Sim::new();
    let comp2 = sim2.add(LenReaderPipe::construct());
    let mut push2 = Caller::unbound();
    bind(&mut push2, &comp2, LenReaderPipe::push_ref());
    sim2.declare_external(&push2);
    sim2.elaborate().expect("elaborate");
    sim2.tick_with(|| assert!(push2.try_call(7).is_some()));
    // observed_next holds cycle 1's reading (0) until auto-commit;
    // check via a fresh tick's commit of that value is cycle 2's,
    // so instead assert the schedule orders observe before push.
    let listing = sim2.schedule_listing();
    let observe_pos = listing.find("observe").expect("observe in schedule");
    let push_pos = listing.find("push").expect("push in schedule");
    assert!(observe_pos < push_pos, "pipe schedule:\n{listing}");
}

// ---- ambiguity: unwitnessed pusher vs len() reader ----

#[cl_component]
pub struct LenAmbiguous {
    #[state(default = 0)]
    pub observed: usize,
    #[next]
    pub observed_next: Next<usize>,
    #[pending]
    pub batch: PendingBatch<u64, 4>,
}

impl LenAmbiguous {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl LenAmbiguous {
    #[callee]
    pub fn push(&mut self, v: u64) {
        self.batch.push(v);
    }

    #[once]
    pub fn observe(&mut self) {
        self.observed_next.set(self.batch.len());
    }
}

#[test]
fn unwitnessed_push_vs_len_reader_rejected() {
    let mut sim = Sim::new();
    let comp = sim.add(LenAmbiguous::construct());
    let mut push = Caller::unbound();
    bind(&mut push, &comp, LenAmbiguous::push_ref());
    sim.declare_external(&push);
    let e = sim.elaborate().expect_err("must reject ambiguity");
    let msg = e.to_string();
    assert!(msg.contains("ambiguous ordering"), "{msg}");
    assert!(msg.contains("LenAmbiguous.batch"), "{msg}");
    assert!(msg.contains("len-test"), "{msg}");
}

// ---- unique consumer: drain + clear in two actions ----

#[cl_component]
pub struct TwoConsumers {
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 2>,
}

impl TwoConsumers {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl TwoConsumers {
    #[callee(vis = bypass)]
    pub fn push(&mut self, v: u64) {
        self.batch.push(v);
    }

    #[commit]
    pub fn drain_it(&mut self) {
        for _v in self.batch.drain() {}
    }

    #[commit]
    pub fn clear_it(&mut self) {
        self.batch.clear();
    }
}

#[test]
fn two_batch_consumers_rejected() {
    let mut sim = Sim::new();
    let comp = sim.add(TwoConsumers::construct());
    let mut push = Caller::unbound();
    bind(&mut push, &comp, TwoConsumers::push_ref());
    sim.declare_external(&push);
    let e = sim.elaborate().expect_err("must reject two consumers");
    let msg = e.to_string();
    assert!(msg.contains("unique consumer"), "{msg}");
    assert!(msg.contains("TwoConsumers.batch"), "{msg}");
}

// ---- entries sealed from guards ----

#[cl_component]
pub struct GuardIndex {
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 2>,
}

impl GuardIndex {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl GuardIndex {
    #[callee(rdy = self.batch.len() == 0 || self.batch[0] == 1, vis = bypass)]
    pub fn push(&mut self, v: u64) {
        self.batch.push(v);
    }
}

#[cl_component]
pub struct GuardIter {
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 2>,
}

impl GuardIter {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl GuardIter {
    #[callee(rdy = self.batch.iter().count() < 2, vis = bypass)]
    pub fn push(&mut self, v: u64) {
        self.batch.push(v);
    }
}

#[test]
fn guard_entry_access_rejected() {
    let mut sim = Sim::new();
    let comp = sim.add(GuardIndex::construct());
    let mut push = Caller::unbound();
    bind(&mut push, &comp, GuardIndex::push_ref());
    sim.declare_external(&push);
    let e = sim.elaborate().expect_err("guard index must reject");
    assert!(e.to_string().contains("never payload"), "{e}");

    let mut sim = Sim::new();
    let comp = sim.add(GuardIter::construct());
    let mut push = Caller::unbound();
    bind(&mut push, &comp, GuardIter::push_ref());
    sim.declare_external(&push);
    let e = sim.elaborate().expect_err("guard iteration must reject");
    assert!(e.to_string().contains("never payload"), "{e}");
}

// ---- drain-before-push and multi-push derived rdy ----

#[cl_component]
pub struct Refill {
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 2>,
}

impl Refill {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Refill {
    // Dominating drain empties the batch on every path, then two
    // pushes refill it: ready even when full (capacity conjunct
    // only), the batch analogue of consume-before-set.
    #[callee(vis = bypass)]
    pub fn replace_pair(&mut self, v: u64) {
        for _old in self.batch.drain() {}
        self.batch.push(v);
        self.batch.push(v + 1);
    }

    #[callee]
    pub fn occupancy(&self) -> usize {
        self.batch.len()
    }
}

#[test]
fn drain_before_push_stays_ready_when_full() {
    let mut sim = Sim::new();
    let comp = sim.add(Refill::construct());
    let mut replace = Caller::unbound();
    let mut occ = Caller::unbound();
    bind(&mut replace, &comp, Refill::replace_pair_ref());
    bind(&mut occ, &comp, Refill::occupancy_ref());
    sim.declare_external(&replace);
    sim.declare_external(&occ);
    sim.order_before(comp.id(), "replace_pair", comp.id(), "occupancy");
    sim.elaborate().expect("elaborate");
    let mut got = Vec::new();
    sim.tick_with(|| {
        got.push(replace.try_call(10).is_some() as usize);
        got.push(occ.call(())); // full: len 2
        got.push(replace.rdy() as usize); // still ready: drain first
        got.push(replace.try_call(20).is_some() as usize);
        got.push(occ.call(()));
    });
    assert_eq!(got, vec![1, 2, 1, 1, 2]);
}

#[cl_component]
pub struct PairPush {
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 3>,
}

impl PairPush {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl PairPush {
    #[callee(vis = bypass)]
    pub fn push_pair(&mut self, v: u64) {
        self.batch.push(v);
        self.batch.push(v + 1);
    }
}

#[test]
fn multi_push_derived_rdy_counts_sites() {
    let mut sim = Sim::new();
    let comp = sim.add(PairPush::construct());
    let mut push = Caller::unbound();
    bind(&mut push, &comp, PairPush::push_pair_ref());
    sim.declare_external(&push);
    sim.elaborate().expect("elaborate");
    let mut got = Vec::new();
    sim.tick_with(|| {
        got.push(push.try_call(1).is_some()); // len 2 of 3
        // len() < N holds but room for two does not: rdy exact.
        got.push(push.rdy());
        got.push(push.try_call(3).is_some());
    });
    assert_eq!(got, vec![true, false, false]);
}

// ---- checked-helper form: push through &mut parameter ----

#[cl_pure]
pub mod pure {
    use super::PendingBatch;

    pub fn push_req(batch: &mut PendingBatch<u64, 2>, v: u64) {
        batch.push(v);
    }
}

#[cl_component]
pub struct HelperPush {
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 2>,
}

impl HelperPush {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl HelperPush {
    #[callee(vis = bypass)]
    pub fn push(&mut self, v: u64) {
        pure::push_req(&mut self.batch, v);
    }
}

#[test]
fn helper_push_derived_rdy_includes_capacity() {
    let mut sim = Sim::new();
    let comp = sim.add(HelperPush::construct());
    let mut push = Caller::unbound();
    bind(&mut push, &comp, HelperPush::push_ref());
    sim.declare_external(&push);
    sim.elaborate().expect("elaborate");
    let mut got = Vec::new();
    sim.tick_with(|| {
        got.push(push.try_call(1).is_some());
        got.push(push.try_call(2).is_some());
        got.push(push.rdy());
        got.push(push.try_call(3).is_some());
    });
    assert_eq!(got, vec![true, true, false, false]);
}

// ---- runtime type directly ----

#[test]
fn pending_batch_runtime_semantics() {
    let mut b: PendingBatch<u64, 2> = PendingBatch::new();
    assert!(b.is_empty());
    assert_eq!(b.capacity(), 2);
    b.push(5);
    b.push(6);
    assert!(b.is_full());
    assert_eq!(b.len(), 2);
    assert_eq!(b.as_slice(), [5, 6]);
    assert_eq!(b[1], 6);
    assert_eq!(b.iter().copied().collect::<Vec<_>>(), vec![5, 6]);
    let drained: Vec<u64> = b.drain().collect();
    assert_eq!(drained, vec![5, 6]);
    assert!(b.is_empty());
    assert!(b.drain().next().is_none());
    b.push(7);
    b.clear();
    assert!(b.is_empty());
}

#[test]
#[should_panic(expected = "push() on a full PendingBatch")]
fn pending_batch_push_full_faults() {
    let mut b: PendingBatch<u64, 1> = PendingBatch::new();
    b.push(1);
    b.push(2);
}

// ---- ambiguity: unwitnessed drain vs len() reader ----

#[cl_component]
pub struct DrainVsLen {
    #[state(default = 0)]
    pub observed: usize,
    #[next]
    pub observed_next: Next<usize>,
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 4>,
}

impl DrainVsLen {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl DrainVsLen {
    #[callee(vis = bypass)]
    pub fn push(&mut self, v: u64) {
        self.batch.push(v);
    }

    #[once]
    pub fn consume_it(&mut self) {
        for _v in self.batch.drain() {}
    }

    #[once]
    pub fn observe(&mut self) {
        self.observed_next.set(self.batch.len());
    }
}

#[test]
fn unwitnessed_drain_vs_len_reader_rejected() {
    // vis = bypass sequences the pusher before both blocks, but
    // nothing sequences the drain against the len() reader: does
    // observe see pre- or post-drain occupancy? Unlike a slot's
    // valid-test vs consume, that is observable — rejected.
    let mut sim = Sim::new();
    let comp = sim.add(DrainVsLen::construct());
    let mut push = Caller::unbound();
    bind(&mut push, &comp, DrainVsLen::push_ref());
    sim.declare_external(&push);
    let e = sim.elaborate().expect_err("must reject ambiguity");
    let msg = e.to_string();
    assert!(msg.contains("ambiguous ordering"), "{msg}");
    assert!(msg.contains("len-test"), "{msg}");
    assert!(msg.contains("consume_it") && msg.contains("observe"), "{msg}");
}

// ---- ambiguity: unwitnessed drain vs entry reader ----
//
// The second batch pair the slot does not have (§5): drain/clear
// empties the batch, so an entry reader (as_slice/iter/index, a
// peek) sees the entries or nothing depending on order — unlike a
// slot peek, which reads the payload consume leaves behind.

#[cl_component]
pub struct DrainVsEntry {
    #[state(default = 0)]
    pub observed: u64,
    #[next]
    pub observed_next: Next<u64>,
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 4>,
}

impl DrainVsEntry {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl DrainVsEntry {
    #[callee(vis = bypass)]
    pub fn push(&mut self, v: u64) {
        self.batch.push(v);
    }

    #[once]
    pub fn consume_it(&mut self) {
        for _v in self.batch.drain() {}
    }

    #[once]
    pub fn observe(&mut self) {
        let mut sum = 0u64;
        for v in self.batch.as_slice() {
            sum = sum.wrapping_add(*v);
        }
        self.observed_next.set(sum);
    }
}

fn drain_vs_entry_sim(
    witness: Option<(&str, &str)>,
    seed: u64,
) -> (Sim, ratchet::CompHandle<DrainVsEntry>, Caller<u64, ()>) {
    let mut sim = Sim::new();
    sim.set_sched_seed(seed);
    let comp = sim.add(DrainVsEntry::construct());
    let mut push = Caller::unbound();
    bind(&mut push, &comp, DrainVsEntry::push_ref());
    sim.declare_external(&push);
    if let Some((a, b)) = witness {
        sim.order_before(comp.id(), a, comp.id(), b);
    }
    (sim, comp, push)
}

#[test]
fn unwitnessed_drain_vs_entry_reader_rejected() {
    // Twin of unwitnessed_drain_vs_len_reader_rejected with the
    // len() read replaced by an entry read: vis = bypass sequences
    // the pusher before both blocks, but nothing sequences the
    // drain against the entry reader.
    let (mut sim, _comp, _push) = drain_vs_entry_sim(None, 0);
    let e = sim.elaborate().expect_err("must reject ambiguity");
    let msg = e.to_string();
    assert!(msg.contains("ambiguous ordering"), "{msg}");
    assert!(msg.contains("peek"), "{msg}");
    assert!(msg.contains("consume_it") && msg.contains("observe"), "{msg}");
}

#[test]
fn witnessed_drain_vs_entry_reader_seed_invariant() {
    // Either witness direction elaborates, and the observed sum is
    // the witnessed order's value under every schedule seed.
    for (witness, expected) in [
        (("consume_it", "observe"), 0u64),
        (("observe", "consume_it"), 7u64),
    ] {
        for seed in 0..8u64 {
            let (mut sim, comp, push) = drain_vs_entry_sim(Some(witness), seed);
            sim.elaborate().expect("elaborate");
            sim.tick_with(|| assert!(push.try_call(7).is_some()));
            sim.tick();
            assert_eq!(comp.borrow().observed, expected, "seed {seed}");
        }
    }
}

// ---- commit drain vs entry reader: phase order sequences them ----

#[cl_component]
pub struct CommitDrainEntry {
    #[state(default = 0)]
    pub observed: u64,
    #[next]
    pub observed_next: Next<u64>,
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 4>,
}

impl CommitDrainEntry {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl CommitDrainEntry {
    #[callee(vis = bypass)]
    pub fn push(&mut self, v: u64) {
        self.batch.push(v);
    }

    #[once]
    pub fn observe(&mut self) {
        let mut sum = 0u64;
        for v in self.batch.as_slice() {
            sum = sum.wrapping_add(*v);
        }
        self.observed_next.set(sum);
    }

    #[commit]
    pub fn apply(&mut self) {
        for _v in self.batch.drain() {}
    }
}

#[test]
fn commit_drain_vs_entry_reader_allowed() {
    // The usual shape: drain in #[commit] runs after the ONCE entry
    // reader by phase order, so no witness is needed and the reader
    // always sees the pre-drain entries.
    for seed in 0..8u64 {
        let mut sim = Sim::new();
        sim.set_sched_seed(seed);
        let comp = sim.add(CommitDrainEntry::construct());
        let mut push = Caller::unbound();
        bind(&mut push, &comp, CommitDrainEntry::push_ref());
        sim.declare_external(&push);
        sim.elaborate().expect("elaborate");
        sim.tick_with(|| assert!(push.try_call(7).is_some()));
        sim.tick();
        assert_eq!(comp.borrow().observed, 7, "seed {seed}");
    }
}

// ---- slot peek vs consume stays unobservable ----

#[cl_component]
pub struct SlotPeekConsume {
    #[state(default = 0)]
    pub observed: u64,
    #[next]
    pub observed_next: Next<u64>,
    #[pending(vis = bypass)]
    pub slot: Pending<u64>,
}

impl SlotPeekConsume {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl SlotPeekConsume {
    #[callee(vis = bypass)]
    pub fn put(&mut self, v: u64) {
        self.slot.set(v);
    }

    #[once]
    pub fn peek_it(&mut self) {
        if self.slot.valid() {
            self.observed_next.set(self.slot.peek());
        }
    }

    #[once]
    pub fn consume_it(&mut self) {
        if self.slot.valid() {
            let _ = self.slot.consume();
        }
    }
}

#[test]
fn slot_peek_vs_consume_unwitnessed_allowed() {
    // Contrast with the batch pair: slot consume leaves valid and
    // payload readable, so an unwitnessed peeker racing the consumer
    // elaborates and observes the same value under every seed.
    for seed in 0..8u64 {
        let mut sim = Sim::new();
        sim.set_sched_seed(seed);
        let comp = sim.add(SlotPeekConsume::construct());
        let mut put = Caller::unbound();
        bind(&mut put, &comp, SlotPeekConsume::put_ref());
        sim.declare_external(&put);
        sim.elaborate().expect("elaborate");
        sim.tick_with(|| assert!(put.try_call(7).is_some()));
        sim.tick();
        assert_eq!(comp.borrow().observed, 7, "seed {seed}");
    }
}

// ---- two pushers into one batch, sequenced by witness ----

#[cl_component]
pub struct TwoPushers {
    #[state(default = [0u64; 4])]
    pub applied: [u64; 4],
    #[state(default = 0)]
    pub applied_len: usize,
    #[pending]
    pub batch: PendingBatch<u64, 4>,
}

impl TwoPushers {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl TwoPushers {
    #[callee]
    pub fn push_a(&mut self, v: u64) {
        self.batch.push(v);
    }

    #[callee]
    pub fn push_b(&mut self, v: u64) {
        self.batch.push(v);
    }

    #[commit]
    pub fn apply(&mut self) {
        for v in self.batch.drain() {
            self.applied[self.applied_len] = v;
            self.applied_len += 1;
        }
    }
}

#[test]
fn two_pushers_one_batch_witnessed() {
    // Push -> push is a valid batch lifecycle (no consume-between
    // rule); entry order is the witnessed call order.
    let mut sim = Sim::new();
    let comp = sim.add(TwoPushers::construct());
    let mut a = Caller::unbound();
    let mut b = Caller::unbound();
    bind(&mut a, &comp, TwoPushers::push_a_ref());
    bind(&mut b, &comp, TwoPushers::push_b_ref());
    sim.declare_external(&a);
    sim.declare_external(&b);
    sim.order_before(comp.id(), "push_a", comp.id(), "push_b");
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| {
        assert!(a.try_call(1).is_some());
        assert!(b.try_call(2).is_some());
    });
    sim.tick();
    assert_eq!(comp.borrow().applied[..2], [1, 2]);
}
