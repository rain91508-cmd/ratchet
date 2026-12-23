//! Escape negative: a local PendingBatch boxed into heap
//! storage. Construction is admitted, boxing is not — the macro
//! call-target check must reject `Box::new` by name (purity).
use ratchet::{cl_component, cl_impl, Next, PendingBatch};

pub type LocalBatch = PendingBatch<u64, 2>;

#[cl_component(synth)]
pub struct Comp {
    #[state(default = 0)]
    pub total: u64,
    #[next]
    pub total_next: Next<u64>,
}
impl Comp {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl Comp {
    #[once]
    pub fn process(&mut self) {
        let mut b: PendingBatch<u64, 2> = PendingBatch::new();
        b.push(self.total);
        let boxed = Box::new(b);
        self.total_next.set(boxed.len() as u64);
    }
}
