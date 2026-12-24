//! `#[latency(N, pipelined|multicycle)]` units (spec latency):
//! pure compute + tick-boundary advance, ready/valid resp.

use ratchet::{bind_latency, cl_component, cl_impl, Caller, LatencyCaller, Next, Pending, Sim};

#[cl_component]
pub struct FpuCL {
    #[state(default = 0)]
    pub dummy: u64,
}

impl FpuCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl FpuCL {
    #[latency(3, pipelined)]
    pub fn div(&self, a: f64, b: f64) -> f64 {
        a / b
    }
    #[latency(4, multicycle)]
    pub fn sqrt(&self, a: f64) -> f64 {
        a.sqrt()
    }
}

#[cl_component]
pub struct ExeCL {
    #[pending(vis = pipe)]
    pub issue: Pending<(f64, f64)>,
    #[caller]
    pub div: LatencyCaller<(f64, f64), f64>,
    #[state(default = 0)]
    pub collected: u64,
    #[next]
    pub collected_next: Next<u64>,
    #[state(default = 0.0)]
    pub last: f64,
    #[next]
    pub last_next: Next<f64>,
}

impl ExeCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ExeCL {
    #[once]
    pub fn issue_div(&mut self) {
        if self.issue.valid() && self.div.rdy() {
            let args = self.issue.peek();
            self.div.call(args);
            self.issue.consume();
        }
    }
    #[once]
    pub fn collect(&mut self) {
        if self.div.resp_valid() {
            self.last_next.set(self.div.resp());
            self.collected_next.set(self.collected + 1);
        }
    }
}

#[test]
fn pipelined_div_latency_exact() {
    let mut sim = Sim::new();
    let fpu = sim.add_named("fpu", FpuCL::construct());
    let mut div = LatencyCaller::unbound();
    bind_latency(&mut div, &fpu, FpuCL::div_ref());
    sim.declare_external(&div.inner);
    sim.elaborate().expect("elaborate");
    // Accept cycle 0, resp_valid cycle 3.
    sim.tick_with(|| {
        assert!(div.rdy());
        div.call((10.0, 4.0));
        assert!(!div.resp_valid());
    });
    for _ in 0..2 {
        sim.tick_with(|| assert!(!div.resp_valid()));
    }
    sim.tick_with(|| {
        assert!(div.resp_valid());
        assert_eq!(div.resp(), 2.5);
        assert!(!div.resp_valid());
    });
}

#[test]
fn pipelined_throughput_and_backpressure() {
    let mut sim = Sim::new();
    let fpu = sim.add_named("fpu", FpuCL::construct());
    let mut div = LatencyCaller::unbound();
    bind_latency(&mut div, &fpu, FpuCL::div_ref());
    sim.declare_external(&div.inner);
    sim.elaborate().expect("elaborate");
    // Accept every cycle for 3 cycles; results in order from cycle 3.
    for i in 0..3 {
        sim.tick_with(|| {
            assert!(div.rdy(), "cycle {i} accept ready");
            div.call(((i + 1) as f64 * 10.0, 10.0));
        });
    }
    for expect in [1.0, 2.0, 3.0] {
        sim.tick_with(|| {
            assert!(div.resp_valid());
            assert_eq!(div.resp(), expect);
        });
    }
    // Backpressure: capacity N+1 = 4; fill without collecting.
    for _ in 0..4 {
        sim.tick_with(|| {
            assert!(div.rdy());
            div.call((1.0, 1.0));
        });
    }
    sim.tick_with(|| {
        assert!(!div.rdy(), "queue full: not ready");
        assert!(div.try_call((1.0, 1.0)).is_none());
        assert!(div.resp_valid());
        assert_eq!(div.resp(), 1.0);
    });
    sim.tick_with(|| assert!(div.rdy(), "room after collect"));
}

#[test]
fn multicycle_sqrt_busy_until_resp() {
    let mut sim = Sim::new();
    let fpu = sim.add_named("fpu", FpuCL::construct());
    let mut sqrt = LatencyCaller::unbound();
    bind_latency(&mut sqrt, &fpu, FpuCL::sqrt_ref());
    sim.declare_external(&sqrt.inner);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| {
        assert!(sqrt.rdy());
        sqrt.call(16.0);
        assert!(!sqrt.rdy(), "busy immediately after accept");
    });
    for _ in 0..3 {
        sim.tick_with(|| {
            assert!(!sqrt.rdy());
            assert!(!sqrt.resp_valid());
        });
    }
    sim.tick_with(|| {
        assert!(sqrt.resp_valid());
        assert!(!sqrt.rdy(), "busy until resp consumed");
        assert_eq!(sqrt.resp(), 4.0);
        assert!(sqrt.rdy(), "idle after resp");
    });
}

#[test]
fn hierarchy_issue_collect() {
    let mut sim = Sim::new();
    let fpu = sim.add_named("fpu", FpuCL::construct());
    let exe = sim.add_named("exe", ExeCL::construct());
    bind_latency(&mut exe.borrow_mut().div, &fpu, FpuCL::div_ref());
    let _ = Caller::<(), ()>::unbound();
    sim.elaborate().expect("elaborate");
    exe.borrow_mut().issue.set((9.0, 3.0));
    for _ in 0..6 {
        sim.tick();
    }
    assert_eq!(exe.borrow().collected, 1);
    assert_eq!(exe.borrow().last, 3.0);
}

#[test]
fn reset_clears_in_flight() {
    let mut sim = Sim::new();
    let fpu = sim.add_named("fpu", FpuCL::construct());
    let mut div = LatencyCaller::unbound();
    bind_latency(&mut div, &fpu, FpuCL::div_ref());
    sim.declare_external(&div.inner);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| div.call((1.0, 1.0)));
    sim.tick_reset();
    for _ in 0..4 {
        sim.tick_with(|| assert!(!div.resp_valid()));
    }
    sim.tick_with(|| assert!(div.rdy()));
}

#[test]
#[should_panic(expected = "resp() with resp_valid() == false")]
fn resp_not_valid_faults() {
    let mut sim = Sim::new();
    let fpu = sim.add_named("fpu", FpuCL::construct());
    let mut div = LatencyCaller::unbound();
    bind_latency(&mut div, &fpu, FpuCL::div_ref());
    sim.declare_external(&div.inner);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| {
        let _ = div.resp();
    });
}

#[test]
fn snapshot_carries_latency_contract() {
    let mut sim = Sim::new();
    let fpu = sim.add_named("fpu", FpuCL::construct());
    let mut div = LatencyCaller::unbound();
    bind_latency(&mut div, &fpu, FpuCL::div_ref());
    sim.declare_external(&div.inner);
    sim.elaborate().expect("elaborate");
    let snap = sim.design_snapshot();
    let m = snap.methods.iter().find(|m| m.name == "div").unwrap();
    let info = m.latency.expect("latency contract in snapshot");
    assert_eq!(info.cycles, 3);
    assert_eq!(info.kind, ratchet::LatencyKind::Pipelined);
}
