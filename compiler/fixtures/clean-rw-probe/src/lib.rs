//! Clean rw probe layers (spec probe layers, force/release Q7):
//! a synth component with `#[probe(rw, target = ...)]` fields on
//! state/pending/next storage and checked bodies that never
//! touch the probes. The driver must accept: probe storage is
//! payload-checked, the generated target evaluators are checked
//! code, and no probe read/force occurs in checked code (force
//! is a testbench action through `ProbeHandle`).
use ratchet::{cl_component, cl_impl, Next, Pending, Probe};

#[cl_component(synth)]
pub struct Fetch {
    #[state(default = 0)]
    pub pc: u64,
    #[next]
    pub pc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub redir: Pending<u64>,
    #[probe(rw, layer = "debug", target = self.pc)]
    pub pc_force: Probe<u64>,
    #[probe(rw, layer = "debug", target = self.redir)]
    pub redir_force: Probe<u64>,
    #[probe(rw, layer = "perf", target = self.pc_next)]
    pub next_force: Probe<u64>,
}

impl Fetch {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Fetch {
    #[callee(vis = bypass)]
    pub fn redirect(&mut self, v: u64) {
        self.redir.set(v);
    }

    #[once]
    pub fn step(&mut self) {
        if self.redir.valid() {
            self.pc_next.set(self.redir.consume());
        } else {
            self.pc_next.set(self.pc + 4);
        }
    }
}
