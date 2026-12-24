//! Clean probe layers (spec §1, ruled Q6–Q9): a synth component
//! with computed probe fields reading state/plain fields in the
//! expr, and checked bodies that never touch the probes. The
//! driver must accept: probe storage is payload-checked, the
//! evaluator roots are checked code, and no probe read occurs.
use ratchet::{cl_component, cl_impl, Next, Pending, Probe};

#[cl_component(synth)]
pub struct Fetch {
    #[state(default = 0)]
    pub pc: u64,
    #[next]
    pub pc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub redir: Pending<u64>,
    pub base: u64,
    #[probe(layer = "debug", expr = self.pc + self.base)]
    pub pc_probe: Probe<u64>,
    #[probe(layer = "perf", expr = self.pc.wrapping_mul(2))]
    pub pc_x2: Probe<u64>,
}

impl Fetch {
    pub fn construct(base: u64) -> Self {
        Self::cl_new(base)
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
