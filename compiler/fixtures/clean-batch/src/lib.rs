//! Clean batch model for the driver: concrete and const-generic
//! `PendingBatch` capacities. The const-generic forms are the
//! regression shape for a driver panic resolving `SlotCheck` trait
//! methods whose `Self` mentions the component's const parameters
//! (`cannot find !BoundConst ... in param-env`): resolution must use
//! the caller body owner's typing env, not the trait method def's.
//! Sibling const-generic shapes (slot arrays, batch arrays, frozen
//! `Vec` of batches, `Bits<N>`, state/caller arrays, generic payload)
//! ride along so the class stays covered.

use ratchet::{cl_component, cl_impl, Bits, Caller, Next, Pending, PendingBatch};

#[derive(Clone, Copy)]
pub struct Req {
    pub x: i64,
}

// Concrete capacity (original fixture shape).
#[cl_component]
pub struct Comp {
    #[state(default = 3)]
    pub free_count: usize,
    #[state(default = 0)]
    pub applied: i64,
    #[pending(vis = bypass)]
    pub alloc_batch: PendingBatch<Req, 2>,
    #[pending]
    pub insert_batch: PendingBatch<Req, 2>,
    #[caller]
    pub send: Caller<Req, ()>,
}
impl Comp {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl Comp {
    #[callee(
        rdy = self.free_count
            > self.alloc_batch.len() + self.insert_batch.len(),
        vis = bypass
    )]
    pub fn alloc(&mut self, r: Req) {
        self.alloc_batch.push(r);
    }
    #[commit]
    pub fn apply(&mut self) {
        for r in self.alloc_batch.drain() {
            self.applied += r.x;
            self.free_count -= 1;
        }
        self.insert_batch.clear();
    }
}

// Const-generic capacities, Nova StorageManager shape: per-operation
// caps as const generics, free-capacity guards cross-reading batch
// occupancy, single commit draining in fixed order.
#[cl_component]
pub struct StorageLike<
    const MAX_ALLOCS: usize,
    const MAX_INSERTS: usize,
    const MAX_RELEASES: usize,
> {
    #[state(default = 64)]
    pub free_count: usize,
    #[state(default = 0)]
    pub applied: i64,
    #[pending(vis = bypass)]
    pub alloc_batch: PendingBatch<Req, MAX_ALLOCS>,
    #[pending(vis = bypass)]
    pub insert_batch: PendingBatch<Req, MAX_INSERTS>,
    #[pending]
    pub release_batch: PendingBatch<Req, MAX_RELEASES>,
    #[caller]
    pub send: Caller<Req, ()>,
}
impl<const MAX_ALLOCS: usize, const MAX_INSERTS: usize, const MAX_RELEASES: usize>
    StorageLike<MAX_ALLOCS, MAX_INSERTS, MAX_RELEASES>
{
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl<const MAX_ALLOCS: usize, const MAX_INSERTS: usize, const MAX_RELEASES: usize>
    StorageLike<MAX_ALLOCS, MAX_INSERTS, MAX_RELEASES>
{
    #[callee(
        rdy = self.free_count
            > self.alloc_batch.len() + self.insert_batch.len(),
        vis = bypass
    )]
    pub fn alloc(&mut self, r: Req) {
        self.alloc_batch.push(r);
    }
    #[callee(
        rdy = self.free_count
            > self.alloc_batch.len() + self.insert_batch.len(),
        vis = bypass
    )]
    pub fn insert(&mut self, r: Req) {
        self.insert_batch.push(r);
    }
    #[callee]
    pub fn release(&mut self, r: Req) {
        self.release_batch.push(r);
    }
    #[commit]
    pub fn apply(&mut self) {
        for r in self.alloc_batch.drain() {
            self.applied += r.x;
            self.free_count -= 1;
        }
        for r in self.insert_batch.drain() {
            self.applied += r.x;
            self.free_count -= 1;
        }
        for r in self.release_batch.drain() {
            self.applied -= r.x;
            self.free_count += 1;
        }
    }
}

// Array of pending slots, const-generic length.
#[cl_component]
pub struct SlotArray<const N: usize> {
    #[state(default = 0)]
    pub applied: i64,
    #[pending]
    pub reqs: [Pending<Req>; N],
}
impl<const N: usize> SlotArray<N> {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl<const N: usize> SlotArray<N> {
    #[callee]
    pub fn send(&mut self, r: Req) {
        self.reqs[0].set(r);
    }
    #[commit]
    pub fn apply(&mut self) {
        if self.reqs[0].valid() {
            self.applied += self.reqs[0].consume().x;
        }
    }
}

// Array of batches, both consts generic.
#[cl_component]
pub struct BatchArray<const N: usize, const M: usize> {
    #[state(default = 0)]
    pub applied: i64,
    #[pending]
    pub batches: [PendingBatch<Req, N>; M],
}
impl<const N: usize, const M: usize> BatchArray<N, M> {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl<const N: usize, const M: usize> BatchArray<N, M> {
    #[callee]
    pub fn send(&mut self, r: Req) {
        self.batches[0].push(r);
    }
    #[commit]
    pub fn apply(&mut self) {
        for r in self.batches[0].drain() {
            self.applied += r.x;
        }
    }
}

// Frozen Vec of batches with const-generic capacity.
#[cl_component]
pub struct BatchVec<const N: usize> {
    #[state(default = 0)]
    pub applied: i64,
    #[pending]
    pub batches: Vec<PendingBatch<Req, N>>,
}
impl<const N: usize> BatchVec<N> {
    pub fn construct(n: usize) -> Self {
        let mut s = Self::cl_new();
        s.batches = (0..n).map(|_| PendingBatch::new()).collect();
        s
    }
}
#[cl_impl]
impl<const N: usize> BatchVec<N> {
    #[callee]
    pub fn send(&mut self, r: Req) {
        self.batches[0].push(r);
    }
    #[commit]
    pub fn apply(&mut self) {
        for r in self.batches[0].drain() {
            self.applied += r.x;
        }
    }
}

// Bits<N> state/next/pending with const-generic width + arithmetic.
#[cl_component]
pub struct BitsComp<const N: usize> {
    #[state(default = Bits::ZERO)]
    pub sum: Bits<N>,
    #[next]
    pub sum_next: Next<Bits<N>>,
    #[pending]
    pub req: Pending<Bits<N>>,
}
impl<const N: usize> BitsComp<N> {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl<const N: usize> BitsComp<N> {
    #[callee]
    pub fn send(&mut self, v: Bits<N>) {
        self.req.set(v);
    }
    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            self.sum_next.set(self.sum + v);
        }
    }
}

// State array + caller array, const-generic lengths.
#[cl_component]
pub struct Arrays<const N: usize> {
    #[state(default = [0; N])]
    pub regs: [i64; N],
    #[state(default = 0)]
    pub total: i64,
    #[caller]
    pub send: [Caller<Req, ()>; N],
}
impl<const N: usize> Arrays<N> {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl<const N: usize> Arrays<N> {
    #[once]
    pub fn up(&mut self) {
        self.total = self.regs[0] + 1;
    }
}

// Generic payload type parameter through Pending + batch.
#[cl_component]
pub struct GenericPayload<T: Copy + 'static> {
    #[pending]
    pub req: Pending<T>,
    #[pending]
    pub batch: PendingBatch<T, 4>,
}
impl<T: Copy + 'static> GenericPayload<T> {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl<T: Copy + 'static> GenericPayload<T> {
    #[callee]
    pub fn send(&mut self, v: T) {
        self.req.set(v);
    }
    #[callee]
    pub fn send_batch(&mut self, v: T) {
        self.batch.push(v);
    }
    #[commit]
    pub fn apply(&mut self) {
        if self.req.valid() {
            let _ = self.req.consume();
        }
        for _ in self.batch.drain() {}
    }
}
