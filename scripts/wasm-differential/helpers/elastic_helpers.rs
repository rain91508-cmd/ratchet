// Differential instantiation vehicle: bypass (fall-through),
// stream, and spill elastic registers.
#[cl_component]
pub struct ElasticDiffTopCL {
    pub bypass: CompHandle<FallThroughRegisterCL<u64>>,
    pub stream: CompHandle<StreamRegisterCL<u64>>,
    pub spill: CompHandle<SpillRegisterCL<u64>>,
}

impl ElasticDiffTopCL {
    pub fn construct(sim: &mut Sim) -> CompHandle<ElasticDiffTopCL> {
        let bypass = sim.add_named("bypass", FallThroughRegisterCL::<u64>::construct());
        let stream = sim.add_named("stream", StreamRegisterCL::<u64>::construct());
        let spill = sim.add_named("spill", SpillRegisterCL::<u64>::construct());
        sim.add_named("top", ElasticDiffTopCL::cl_new(bypass, stream, spill))
    }
}

#[cl_impl]
impl ElasticDiffTopCL {}
