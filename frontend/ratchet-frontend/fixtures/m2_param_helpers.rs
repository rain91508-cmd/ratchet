#[cl_component]
pub struct ParamTopCL {
    #[caller]
    pub write8: Caller<(u64, Bits<8>), ()>,
    #[caller]
    pub read8: Caller<u64, Bits<8>>,
    pub rf8: CompHandle<ParamRegFileCL<8, 4>>,
    pub rf13: CompHandle<ParamRegFileCL<13, 4>>,
}

impl ParamTopCL {
    pub fn construct(sim: &mut Sim) -> CompHandle<ParamTopCL> {
        let rf8 = sim.add_named("rf8", ParamRegFileCL::<8, 4>::construct());
        let rf13 = sim.add_named("rf13", ParamRegFileCL::<13, 4>::construct());
        let top = sim.add_named("top", ParamTopCL::cl_new(rf8.clone(), rf13.clone()));
        bind(&mut top.borrow_mut().write8, &rf8, ParamRegFileCL::write_ref());
        bind(&mut top.borrow_mut().read8, &rf8, ParamRegFileCL::read_ref());
        top
    }
}

#[cl_impl]
impl ParamTopCL {}
