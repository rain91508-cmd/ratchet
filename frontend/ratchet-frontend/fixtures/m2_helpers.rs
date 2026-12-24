// M2 test helpers: exercise Vec<Pending<T>> storage, while loops, and
// generic component instantiation through the stdlib delay pipe.

#[cl_component]
pub struct DelayTopCL {
    #[caller]
    pub enq: Caller<u64, ()>,
    #[caller]
    pub deq: Caller<(), u64>,
    pub pipe: CompHandle<DelayPipeDeqCL<u64, 3>>,
}

impl DelayTopCL {
    pub fn construct(sim: &mut Sim) -> CompHandle<DelayTopCL> {
        let pipe = sim.add_named("pipe", DelayPipeDeqCL::<u64, 3>::construct());
        let top = sim.add_named("top", DelayTopCL::cl_new(pipe.clone()));
        bind(&mut top.borrow_mut().enq, &pipe, DelayPipeDeqCL::enq_ref());
        bind(&mut top.borrow_mut().deq, &pipe, DelayPipeDeqCL::deq_ref());
        top
    }
}

#[cl_impl]
impl DelayTopCL {}

#[cl_component]
pub struct ArbTopCL {
    #[caller]
    pub recv0: Caller<u64, ()>,
    pub arb: CompHandle<ArbiterCL<u64, 4>>,
    pub sink: CompHandle<SinkCL>,
}

impl ArbTopCL {
    pub fn construct(sim: &mut Sim) -> CompHandle<ArbTopCL> {
        let arb = sim.add_named(
            "arb",
            ArbiterCL::<u64, 4>::construct(ArbPolicy::RoundRobin),
        );
        let sink = sim.add_named("sink", SinkCL::construct());
        bind(&mut arb.borrow_mut().send, &sink, SinkCL::recv_ref());
        let top = sim.add_named("top", ArbTopCL::cl_new(arb.clone(), sink.clone()));
        bind(&mut top.borrow_mut().recv0, &arb, ArbiterCL::recv_ref(0));
        top
    }
}

#[cl_impl]
impl ArbTopCL {}

#[cl_component]
pub struct FifoTopCL {
    #[caller]
    pub enq: Caller<u64, ()>,
    #[caller]
    pub deq: Caller<(), u64>,
    #[caller]
    pub peek: Caller<(), u64>,
    #[caller]
    pub flush: Caller<(), ()>,
    #[caller]
    pub clr: Caller<(), ()>,
    #[caller]
    pub usage: Caller<(), u32>,
    #[caller]
    pub full: Caller<(), bool>,
    #[caller]
    pub empty: Caller<(), bool>,
    pub fifo: CompHandle<CcFifoCL<u64, 4>>,
}

impl FifoTopCL {
    pub fn construct(sim: &mut Sim) -> CompHandle<FifoTopCL> {
        let fifo = sim.add_named("fifo", CcFifoCL::<u64, 4>::construct());
        let top = sim.add_named("top", FifoTopCL::cl_new(fifo.clone()));
        bind(&mut top.borrow_mut().enq, &fifo, CcFifoCL::enq_ref());
        bind(&mut top.borrow_mut().deq, &fifo, CcFifoCL::deq_ref());
        bind(&mut top.borrow_mut().peek, &fifo, CcFifoCL::peek_ref());
        bind(&mut top.borrow_mut().flush, &fifo, CcFifoCL::flush_ref());
        bind(&mut top.borrow_mut().clr, &fifo, CcFifoCL::clr_ref());
        bind(&mut top.borrow_mut().usage, &fifo, CcFifoCL::usage_ref());
        bind(&mut top.borrow_mut().full, &fifo, CcFifoCL::full_ref());
        bind(&mut top.borrow_mut().empty, &fifo, CcFifoCL::empty_ref());
        top
    }
}

#[cl_impl]
impl FifoTopCL {}
