#[cl_component]
pub struct BitsFifoTopCL {
    #[caller]
    pub enq: Caller<Bits<8>, ()>,
    #[caller]
    pub deq: Caller<(), Bits<8>>,
    #[caller]
    pub peek: Caller<(), Bits<8>>,
    #[caller]
    pub rvalid: Caller<(), bool>,
    #[caller]
    pub rdata: Caller<(), Bits<8>>,
    #[caller]
    pub full: Caller<(), bool>,
    #[caller]
    pub depth: Caller<(), u32>,
    pub fifo: CompHandle<PrimFifoSyncCL<8, 4, false, false, false>>,
}

impl BitsFifoTopCL {
    pub fn construct(sim: &mut Sim) -> CompHandle<BitsFifoTopCL> {
        let fifo = sim.add_named(
            "fifo",
            PrimFifoSyncCL::<8, 4, false, false, false>::construct(),
        );
        let top = sim.add_named("top", BitsFifoTopCL::cl_new(fifo.clone()));
        bind(&mut top.borrow_mut().enq, &fifo, PrimFifoSyncCL::enq_ref());
        bind(&mut top.borrow_mut().deq, &fifo, PrimFifoSyncCL::deq_ref());
        bind(&mut top.borrow_mut().peek, &fifo, PrimFifoSyncCL::peek_ref());
        bind(&mut top.borrow_mut().rvalid, &fifo, PrimFifoSyncCL::rvalid_ref());
        bind(&mut top.borrow_mut().rdata, &fifo, PrimFifoSyncCL::rdata_ref());
        bind(&mut top.borrow_mut().full, &fifo, PrimFifoSyncCL::full_ref());
        bind(&mut top.borrow_mut().depth, &fifo, PrimFifoSyncCL::depth_ref());
        top
    }
}

#[cl_impl]
impl BitsFifoTopCL {}
