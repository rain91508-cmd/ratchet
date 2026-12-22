//! Recursive pure helper reachable from a synth action: driver
//! call-graph cycle check must reject (subset is acyclic).
use ratchet::{cl_component, cl_impl, cl_pure, Next};

#[cl_pure]
pub mod pure {
    pub fn fib(n: u64) -> u64 {
        if n < 2 {
            n
        } else {
            fib(n - 1) + fib(n - 2)
        }
    }
}

#[cl_component(synth)]
pub struct Comp {
    #[state(default = 0)]
    pub val: u64,
    #[next]
    pub val_next: Next<u64>,
}
impl Comp {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl Comp {
    #[once]
    pub fn up(&mut self) {
        self.val_next.set(pure::fib(self.val));
    }
}
