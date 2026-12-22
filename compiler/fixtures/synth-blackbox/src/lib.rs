//! Declared blackbox component (D8) held by a synth top: driver
//! must accept; blackbox ports are subset/layout checked, its CL
//! body is the simulation model.
use ratchet::{bind, cl_component, cl_impl, Bits, Caller, CompHandle, Pending, Sim};

#[cl_component(blackbox)]
pub struct FpUnit {
    #[pending(vis = bypass)]
    pub req: Pending<Bits<32>>,
    #[state(default = Bits::<32>::ZERO)]
    pub result: Bits<32>,
}
impl FpUnit {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl FpUnit {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: Bits<32>) {
        self.req.set(v);
    }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            self.result = self.req.consume();
        }
    }
}

#[cl_component(synth)]
pub struct Top {
    #[caller]
    pub send: Caller<Bits<32>, ()>,
    pub fp: CompHandle<FpUnit>,
}
impl Top {
    pub fn construct(sim: &mut Sim) -> CompHandle<Top> {
        let fp = sim.add(FpUnit::construct());
        let top = sim.add(Top::cl_new(fp.clone()));
        bind(&mut top.borrow_mut().send, &fp, FpUnit::recv_ref());
        top
    }
}
#[cl_impl]
impl Top {}
