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
