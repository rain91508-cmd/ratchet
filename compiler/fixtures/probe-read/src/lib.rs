//! Probe read laundered through a computed-probe expression
//! (spec §1 probe layers): the second probe's expr samples the
//! first probe. The macro layer does not summary-check attribute
//! expressions, so only the driver — checking the generated
//! `action_probe` evaluator root — can catch the place projection
//! through the probe field and the accessor call. Must reject by
//! name: probes never feed design logic, including other probes.
use ratchet::{cl_component, cl_impl, Next, Probe};

#[cl_component]
pub struct Comp {
    #[state(default = 0)]
    pub val: u64,
    #[next]
    pub val_next: Next<u64>,
    #[probe(layer = "debug", expr = self.val + 1)]
    pub val_probe: Probe<u64>,
    #[probe(layer = "debug", expr = self.val_probe.sample().unwrap_or(0))]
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
        self.val_next.set(self.val + 1);
    }
}
