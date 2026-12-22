use ratchet::{cl_component, cl_impl, Caller, PendingBatch};
#[derive(Clone, Copy)]
pub struct Req {
    pub x: i64,
}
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
