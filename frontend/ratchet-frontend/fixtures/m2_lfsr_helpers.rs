#[cl_component]
pub struct LfsrTopCL {
    #[caller]
    pub step: Caller<LfsrInputs<8, 8>, ()>,
    #[caller]
    pub state_out: Caller<(), Bits<8>>,
    pub lfsr: CompHandle<PrimLfsrCL<8, false, 8, 8, false>>,
}

impl LfsrTopCL {
    pub fn construct(sim: &mut Sim) -> CompHandle<LfsrTopCL> {
        let lfsr = sim.add_named(
            "lfsr",
            PrimLfsrCL::<8, false, 8, 8, false>::construct(),
        );
        let top = sim.add_named("top", LfsrTopCL::cl_new(lfsr.clone()));
        bind(&mut top.borrow_mut().step, &lfsr, PrimLfsrCL::step_ref());
        bind(&mut top.borrow_mut().state_out, &lfsr, PrimLfsrCL::state_out_ref());
        top
    }
}

#[cl_impl]
impl LfsrTopCL {}
