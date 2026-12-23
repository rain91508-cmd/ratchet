//! Laundering negative: a local type spelled `PendingBatch`
//! whose `new` touches a static. The macro admits the
//! constructor spelling by name (syntactic ceiling, like Bits);
//! the driver recurses the resolved local call and must reject
//! the static reference by name.
use ratchet::{cl_component, cl_impl, Next};
use std::sync::atomic::{AtomicU64, Ordering};

pub mod fake {
    use super::{AtomicU64, Ordering};
    static COUNTER: AtomicU64 = AtomicU64::new(0);
    pub struct PendingBatch {
        pub v: u64,
    }
    impl PendingBatch {
        pub fn new() -> Self {
            PendingBatch {
                v: COUNTER.fetch_add(1, Ordering::SeqCst),
            }
        }
    }
}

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
        let b = fake::PendingBatch::new();
        self.total_next.set(b.v.wrapping_add(self.total));
    }
}
