//! Local PendingBatch/Poison construction and operations inside
//! checked bodies (SV P4 emitter lowers these values with packed
//! occupancy/init bits; the CL purity whitelist admits minting
//! them as fixed-size temporaries). The driver must accept:
//! construction in callee/once/commit/component-pure/#[cl_pure]
//! bodies, every local op the emitter lowers (push/index/len/
//! is_empty/is_full/capacity/as_slice/iter/drain/clear/next for
//! the batch, set/get/is_init for poison, array elements
//! included), helper return/by-value/&mut-local forms, and a
//! guard over field occupancy beside the local work.
use ratchet::{cl_component, cl_impl, cl_pure, Caller, Next, PendingBatch, Poison};

#[cl_pure]
pub mod pure {
    use super::{PendingBatch, Poison};

    pub fn empty_batch() -> PendingBatch<u64, 4> {
        PendingBatch::new()
    }

    pub fn poison_array() -> [Poison<u64>; 2] {
        [Poison::uninit(), Poison::uninit()]
    }

    pub fn digest(v: u64) -> u64 {
        let mut b = empty_batch();
        b.push(v);
        b.push(v.wrapping_add(1));
        let mut a = poison_array();
        a[0].set(b[0]);
        a[1].set(b[1]);
        let meta = b.len() as u64
            + b.capacity() as u64
            + if b.is_empty() { 1 } else { 0 }
            + if b.is_full() { 2 } else { 0 }
            + if a[0].is_init() { 4 } else { 0 };
        let mut d = b.drain();
        let first = d.next().unwrap_or(0);
        meta.wrapping_add(first)
            .wrapping_add(a[0].get())
            .wrapping_add(a[1].get())
            .wrapping_add(d.count() as u64)
    }

    pub fn fill(a: &mut [Poison<u64>; 2], v: u64) -> u64 {
        a[0].set(v);
        a[1].set(a[0].get().wrapping_add(1));
        if a[1].is_init() {
            a[1].get()
        } else {
            0
        }
    }

    pub fn drain_all(b: &mut PendingBatch<u64, 4>) -> u64 {
        let n = b.len() as u64
            + b.capacity() as u64
            + if b.is_full() { 1 } else { 0 }
            + if b.is_empty() { 2 } else { 0 };
        b.drain().fold(n, |acc, x| acc.wrapping_add(x))
    }

    pub fn by_value(mut b: PendingBatch<u64, 4>) -> u64 {
        if !b.is_full() {
            b.push(7);
        }
        b.as_slice()[0].wrapping_add(b.len() as u64)
    }
}

#[cl_component(synth)]
pub struct Comp {
    #[state(default = 0)]
    pub total: u64,
    #[state(default = 0)]
    pub total_next_src: u64,
    #[next]
    pub total_next: Next<u64>,
    #[state(uninit)]
    pub seeded: Poison<u64>,
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 4>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl Comp {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Comp {
    #[callee(vis = bypass, rdy = {
        let mut g: PendingBatch<u64, 4> = PendingBatch::new();
        g.push(0);
        self.batch.len() + g.len() < 5
    })]
    pub fn recv(&mut self, v: u64) -> u64 {
        // Every admitted constructor spelling.
        let mut b: PendingBatch<u64, 4> = PendingBatch::new();
        b.push(v);
        let mut c = PendingBatch::<u64, 2>::default();
        c.push(b[0]);
        let mut d: PendingBatch<u64, 2> = Default::default();
        d.push(c[0]);
        let mut e: PendingBatch<u64, 2> = ratchet::PendingBatch::new();
        e.push(d[0]);
        e.clear();
        e.push(v.wrapping_add(3));
        let mut p: Poison<u64> = Poison::uninit();
        let was_init = p.is_init();
        p.set(e[0]);
        let mut a = pure::poison_array();
        let filled = pure::fill(&mut a, p.get());
        let via_helper = pure::digest(v);
        let mut local = pure::empty_batch();
        local.push(v.wrapping_add(5));
        let by_ref = pure::drain_all(&mut local);
        let by_val = pure::by_value(local);
        let slice_sum = b.as_slice()[0];
        let iter_sum = b
            .iter()
            .copied()
            .fold(0u64, |acc, x| acc.wrapping_add(x));
        let meta = b.len() as u64
            + b.capacity() as u64
            + if b.is_empty() { 1 } else { 0 }
            + if b.is_full() { 2 } else { 0 }
            + if was_init { 4 } else { 0 }
            + if self.seeded.is_init() { 8 } else { 0 };
        self.batch.push(v);
        meta.wrapping_add(slice_sum)
            .wrapping_add(iter_sum)
            .wrapping_add(filled)
            .wrapping_add(via_helper)
            .wrapping_add(by_ref)
            .wrapping_add(by_val)
            .wrapping_add(a[1].get())
    }

    pub fn helper(&self, v: u64) -> u64 {
        let mut b: PendingBatch<u64, 2> = PendingBatch::new();
        b.push(v.wrapping_add(self.total));
        let mut p: Poison<u64> = Poison::uninit();
        p.set(b[0]);
        if p.is_init() {
            p.get()
        } else {
            0
        }
    }

    #[once]
    pub fn process(&mut self) {
        let mut b: PendingBatch<u64, 2> = PendingBatch::new();
        b.push(self.helper(self.total));
        let mut p: Poison<u64> = Poison::uninit();
        for v in b.drain() {
            p.set(v);
        }
        if p.is_init() {
            self.total_next.set(p.get());
            let _ = self.send.try_call(p.get());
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
        self.total_next_src = self.total;
    }
}
