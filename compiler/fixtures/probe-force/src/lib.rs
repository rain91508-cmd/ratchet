//! Probe force laundered through a checked pure helper (spec
//! probe layers, force/release Q7): force/release are serial
//! testbench actions between ticks, never checked code. The
//! driver must reject the `ProbeHandle::force` accessor call in
//! checked code by name, like a probe read.
use ratchet::{cl_component, cl_impl, cl_pure, Next, Probe, ProbeHandle};

#[cl_pure]
pub mod pure {
    use super::ProbeHandle;
    pub fn inject(h: &ProbeHandle<u64>, v: u64) {
        h.force(v);
    }
    pub fn clear(h: &ProbeHandle<u64>) {
        h.release();
    }
}

#[cl_component]
pub struct Comp {
    #[state(default = 0)]
    pub val: u64,
    #[next]
    pub val_next: Next<u64>,
    #[probe(rw, layer = "debug", target = self.val)]
    pub val_force: Probe<u64>,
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
        self.val_next.set(self.val + 1);
    }
}
