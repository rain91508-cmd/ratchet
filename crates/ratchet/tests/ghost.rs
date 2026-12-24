//! Tier 2 ghost state in the simulator: tracked concretely
//! through `ghost!(..)` only, readable by the test harness,
//! reset with the design, excluded from FST signals (and
//! therefore KDB, whose signal set is the FST set).

use ratchet::{bind, cl_component, cl_impl, ghost, Caller, FieldClass, Pending, Sim};

#[cl_component(synth)]
pub struct CounterCL {
    #[state(default = 0)]
    pub count: u32,
    #[pending(vis = bypass)]
    pub req: Pending<u8>,
    #[ghost(default = 0)]
    pub hist: i64,
}

impl CounterCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl CounterCL {
    #[callee]
    pub fn inc(&mut self, v: u8) {
        self.req.set(v);
        ghost!(self.hist += 1);
    }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            self.req.consume();
            self.count += 1;
        }
    }
}

#[test]
fn ghost_tracked_reset_and_not_traced() {
    let mut sim = Sim::new();
    let c = sim.add(CounterCL::construct());
    let mut inc = Caller::unbound();
    bind(&mut inc, &c, CounterCL::inc_ref());
    sim.declare_external(&inc);
    sim.elaborate().expect("elaborate");
    // No FST signal for the ghost field; snapshot names the
    // class with no trace definitions.
    let snap = sim.design_snapshot();
    assert!(
        snap.trace_signals
            .iter()
            .all(|d| !d.path.iter().any(|p| p == "hist")),
        "ghost in trace signals: {:?}",
        snap.trace_signals
            .iter()
            .map(|d| d.path.join("."))
            .collect::<Vec<_>>()
    );
    let hist = snap.components[0]
        .fields
        .iter()
        .find(|f| f.info.name == "hist")
        .expect("hist snapshot field");
    assert_eq!(hist.info.class, FieldClass::Ghost);
    assert!(hist.trace_defs.is_empty());
    for i in 1..=3 {
        sim.tick_with(|| assert!(inc.try_call(i).is_some()));
        assert_eq!(c.borrow().hist, i as i64);
        assert_eq!(c.borrow().count, (i - 1) as u32, "commit lands next tick");
    }
    sim.tick();
    assert_eq!(c.borrow().count, 3);
    assert_eq!(c.borrow().hist, 3);
    sim.tick_reset();
    assert_eq!(c.borrow().hist, 0, "ghost resets to its default");
    assert_eq!(c.borrow().count, 0);
}
