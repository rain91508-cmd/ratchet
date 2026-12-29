//! Stateful probe read laundered through a computed-probe
//! expression (spec §1): the computed probe's expr samples
//! the accumulator. The macro layer does not summary-check
//! attribute expressions, so only the driver — checking the
//! generated `action_probe` evaluator root — can catch the
//! accessor call. Must reject by name: accumulators are
//! write-only in design code and never feed other probes.
use ratchet::{cl_component, cl_impl, probe, Next, Probe, ProbeState};

#[cl_component]
pub struct Comp {
    #[state(default = 0)]
    pub val: u64,
    #[next]
    pub val_next: Next<u64>,
    #[probe(state, layer = "perf", default = 0)]
    pub cycles: ProbeState<u64>,
    #[probe(layer = "perf", expr = self.cycles.get())]
    pub chained: Probe<u64>,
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
        probe!(self.cycles += 1);
        self.val_next.set(self.val + 1);
    }
}
