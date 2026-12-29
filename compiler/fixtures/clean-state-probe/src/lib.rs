//! Clean stateful probe (spec §1): a synth component with a
//! `#[probe(state, ..)]` accumulator written only through
//! `probe!(..)` (including the self-read max form) plus a
//! computed probe on the same layer. The driver must accept:
//! the first field projection through the accumulator is the
//! update expansion, storage is payload-checked, and no
//! accumulator read occurs.
use ratchet::{cl_component, cl_impl, probe, Next, Pending, Probe, ProbeState};

#[cl_component(synth)]
pub struct Fetch {
    #[state(default = 0)]
    pub pc: u64,
    #[next]
    pub pc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub redir: Pending<u64>,
    #[probe(layer = "perf", expr = self.pc)]
    pub pc_probe: Probe<u64>,
    #[probe(state, layer = "perf", default = 0)]
    pub cycles: ProbeState<u64>,
    #[probe(state, layer = "perf", default = 0)]
    pub peak: ProbeState<u64>,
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
        probe!(self.peak = self.peak.max(v));
        self.redir.set(v);
    }

    #[once]
    pub fn step(&mut self) {
        probe!(self.cycles += 1);
        if self.redir.valid() {
            self.pc_next.set(self.redir.consume());
        } else {
            self.pc_next.set(self.pc + 4);
        }
    }
}
