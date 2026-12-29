//! Probe payload read laundered through a computed-probe
//! expression (spec §1): the probe expr reads the seqnum
//! counter via `.probe_value()`. The macro layer bans that
//! name in checked bodies but does not summary-check
//! attribute expressions, so only the driver — checking
//! the generated `action_probe` evaluator root — can catch
//! the accessor call. Must reject by name: probe payload
//! is write/transform-only in design code.
use ratchet::{cl_component, cl_impl, Next, Probe, ProbeVal};

#[cl_component]
pub struct Comp {
    #[state(default = ProbeVal::new(0))]
    pub seq_ctr: ProbeVal<u64>,
    #[next]
    pub seq_ctr_next: Next<ProbeVal<u64>>,
    #[probe(layer = "perf", expr = self.seq_ctr.probe_value())]
    pub seq_probe: Probe<u64>,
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
        self.seq_ctr_next.set(self.seq_ctr.wrapping_add(1));
    }
}
