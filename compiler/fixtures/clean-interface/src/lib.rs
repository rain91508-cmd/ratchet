//! Clean API/impl model (§3): interface contract, impl component,
//! contract-typed caller. Driver must accept.

use ratchet::{
    bind_contract, cl_component, cl_impl, cl_interface, CompHandle, ContractCaller, Next,
    Pending, Sim,
};

#[cl_interface]
pub trait PutIfc {
    #[callee(vis = bypass, sets = 1, calls = 0)]
    fn put(&mut self, v: u64);
}

#[cl_component(synth)]
pub struct SinkCL {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[state(default = 0)]
    pub last: u64,
}
impl SinkCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl(implements = PutIfc)]
impl SinkCL {
    #[callee(vis = bypass)]
    pub fn put(&mut self, v: u64) {
        self.req.set(v);
    }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            self.last = v;
        }
    }
}

#[cl_component(synth)]
pub struct ProdCL {
    #[caller]
    pub out: ContractCaller<PutIfcPut>,
    #[state(default = 0)]
    pub n: u64,
    #[next]
    pub n_next: Next<u64>,
}
impl ProdCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl ProdCL {
    #[once]
    pub fn up(&mut self) {
        if self.out.try_call(self.n).is_some() {
            self.n_next.set(self.n + 1);
        }
    }
}

#[cl_component(synth)]
pub struct TopCL {
    pub prod: CompHandle<ProdCL>,
    pub sink: CompHandle<SinkCL>,
}
impl TopCL {
    pub fn construct(sim: &mut Sim) -> CompHandle<TopCL> {
        let prod = sim.add_named("prod", ProdCL::construct());
        let sink = sim.add_named("sink", SinkCL::construct());
        bind_contract(&mut prod.borrow_mut().out, &sink, SinkCL::put_ref());
        sim.add_named("top", TopCL::cl_new(prod.clone(), sink.clone()))
    }
}
#[cl_impl]
impl TopCL {}
