//! Clean latency unit: pure compute + LatencyCaller hierarchy.
use ratchet::{bind_latency, cl_component, cl_impl, LatencyCaller, Next, Pending, Sim};

#[cl_component]
pub struct Fpu {
    #[state(default = 0)]
    pub dummy: u64,
}
impl Fpu {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl Fpu {
    #[latency(3, pipelined)]
    pub fn mul(&self, a: u64, b: u64) -> u64 { a.wrapping_mul(b) }
}

#[cl_component]
pub struct Exe {
    #[pending(vis = pipe)]
    pub issue: Pending<(u64, u64)>,
    #[caller]
    pub mul: LatencyCaller<(u64, u64), u64>,
    #[state(default = 0)]
    pub last: u64,
    #[next]
    pub last_next: Next<u64>,
}
impl Exe {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl Exe {
    #[once]
    pub fn issue_mul(&mut self) {
        if self.issue.valid() && self.mul.rdy() {
            let args = self.issue.peek();
            self.mul.call(args);
            self.issue.consume();
        }
    }
    #[once]
    pub fn collect(&mut self) {
        if self.mul.resp_valid() {
            self.last_next.set(self.mul.resp());
        }
    }
}

pub fn build() -> Sim {
    let mut sim = Sim::new();
    let fpu = sim.add_named("fpu", Fpu::construct());
    let exe = sim.add_named("exe", Exe::construct());
    bind_latency(&mut exe.borrow_mut().mul, &fpu, Fpu::mul_ref());
    sim
}
