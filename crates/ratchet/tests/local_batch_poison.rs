//! Local PendingBatch/Poison construction inside checked bodies
//! (SV P4 emitter lowers these values with packed occupancy/init
//! bits; the CL purity whitelist admits minting them as
//! fixed-size temporaries, spec §1/§2). Positive: a synth model
//! constructing and operating on locals in callee/once/commit
//! and #[cl_pure] helpers elaborates and simulates. Negative:
//! storing a local whole into component storage stays rejected
//! at elaboration — direct assignment to a #[pending] batch
//! field, a plain-field write in any phase, and a #[state]
//! write from #[once] — the lifecycle spellings are
//! push/drain/set/get, never whole-value replacement of a field
//! from a local.

use ratchet::{bind, cl_component, cl_impl, cl_pure, Caller, Next, PendingBatch, Poison, Sim};

#[cl_pure]
pub mod pure {
    use super::{PendingBatch, Poison};

    pub fn empty_batch() -> PendingBatch<u64, 4> {
        PendingBatch::new()
    }

    pub fn digest(v: u64) -> u64 {
        let mut b = empty_batch();
        b.push(v);
        let mut a = [Poison::<u64>::uninit(), Poison::uninit()];
        a[0].set(b[0]);
        a[1].set(if a[0].is_init() { a[0].get() } else { 0 });
        let mut d = b.drain();
        d.next().unwrap_or(0).wrapping_add(a[1].get())
    }
}

#[cl_component(synth)]
pub struct LocalStage {
    #[state(default = 0)]
    pub total: u64,
    #[next]
    pub total_next: Next<u64>,
    #[state(uninit)]
    pub seeded: Poison<u64>,
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 4>,
}

impl LocalStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl LocalStage {
    #[callee(vis = bypass, rdy = self.batch.len() < 4)]
    pub fn recv(&mut self, v: u64) -> u64 {
        let mut b: PendingBatch<u64, 4> = PendingBatch::new();
        b.push(v);
        let mut p: Poison<u64> = Poison::uninit();
        p.set(b[0].wrapping_add(pure::digest(v)));
        self.batch.push(v);
        if p.is_init() && !b.is_full() && b.capacity() == 4 {
            p.get()
        } else {
            0
        }
    }

    #[once]
    pub fn process(&mut self) {
        let mut b: PendingBatch<u64, 2> = Default::default();
        b.push(self.total);
        let mut p: Poison<u64> = Poison::uninit();
        for v in b.drain() {
            p.set(v);
        }
        if p.is_init() {
            self.total_next.set(p.get());
        }
    }

    #[commit]
    pub fn apply(&mut self) {
        let mut b: PendingBatch<u64, 4> = PendingBatch::new();
        for v in self.batch.drain() {
            b.push(v);
        }
        let mut a = [Poison::<u64>::uninit(), Poison::uninit()];
        let mut i = 0usize;
        for v in b.drain() {
            if i < 2 {
                a[i].set(v);
                i += 1;
            }
        }
        if a[0].is_init() {
            self.seeded.set(a[0].get());
            self.total = self.total.wrapping_add(a[0].get());
        }
        if a[1].is_init() {
            self.total = self.total.wrapping_add(a[1].get());
        }
    }
}

#[test]
fn local_batch_poison_model_elaborates_and_simulates() {
    let mut sim = Sim::new();
    let comp = sim.add(LocalStage::construct());
    let mut recv = Caller::unbound();
    bind(&mut recv, &comp, LocalStage::recv_ref());
    sim.declare_external(&recv);
    sim.elaborate().expect("elaborate");

    // recv(10): local batch [10], digest(10) = 10 + 10 = 20,
    // poison holds 10 + 20 = 30, returned to the caller.
    let mut ret = None;
    sim.tick_with(|| {
        ret = recv.try_call(10);
    });
    assert_eq!(ret, Some(30));
    // Next COMMIT drains the pending batch through a local batch
    // and a local poison array into state.
    sim.tick();
    assert_eq!(comp.borrow().total, 10);
    assert!(comp.borrow().seeded.is_init());
    assert_eq!(comp.borrow().seeded.get(), 10);
}

// ---- storage negatives: whole-value store of a local into a
// field stays rejected at elaboration ----

#[cl_component]
pub struct StorePending {
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 2>,
}
impl StorePending {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl StorePending {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        let mut b: PendingBatch<u64, 2> = PendingBatch::new();
        b.push(v);
        self.batch = b;
    }
    #[commit]
    pub fn apply(&mut self) {
        for _ in self.batch.drain() {}
    }
}

#[test]
fn storing_local_batch_into_pending_field_rejected() {
    let mut sim = Sim::new();
    let _comp = sim.add(StorePending::construct());
    let e = sim.elaborate().expect_err("must reject direct assignment");
    let msg = e.to_string();
    assert!(
        msg.contains("direct assignment to #[pending] field `batch`"),
        "{msg}"
    );
}

#[cl_component]
pub struct StorePlain {
    #[state(default = 0)]
    pub total: u64,
    pub saved: PendingBatch<u64, 2>,
}
impl StorePlain {
    pub fn construct() -> Self {
        Self::cl_new(PendingBatch::new())
    }
}
#[cl_impl]
impl StorePlain {
    #[commit]
    pub fn apply(&mut self) {
        let mut b: PendingBatch<u64, 2> = PendingBatch::new();
        b.push(self.total);
        self.saved = b;
    }
}

#[test]
fn storing_local_batch_into_plain_field_rejected() {
    let mut sim = Sim::new();
    let _comp = sim.add(StorePlain::construct());
    let e = sim.elaborate().expect_err("must reject plain write");
    let msg = e.to_string();
    assert!(msg.contains("may not write plain field `saved`"), "{msg}");
}

#[cl_component]
pub struct StoreStateOnce {
    #[state(default = 0)]
    pub total: u64,
    #[next]
    pub total_next: Next<u64>,
    #[state(uninit)]
    pub seeded: Poison<u64>,
}
impl StoreStateOnce {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl StoreStateOnce {
    #[once]
    pub fn process(&mut self) {
        let mut p: Poison<u64> = Poison::uninit();
        p.set(self.total);
        self.seeded = p;
        self.total_next.set(self.total);
    }
}

#[test]
fn storing_local_poison_into_state_from_once_rejected() {
    let mut sim = Sim::new();
    let _comp = sim.add(StoreStateOnce::construct());
    let e = sim.elaborate().expect_err("must reject phase violation");
    let msg = e.to_string();
    assert!(
        msg.contains("#[once] may not write #[state] field") && msg.contains("seeded"),
        "{msg}"
    );
}
