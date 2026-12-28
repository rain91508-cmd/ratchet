// Differential instantiation vehicle: stream arbiter (RR,
// Vec<Pending> req + Next state + Caller send) and fixed
// priority arbiter.
#[cl_component]
pub struct ArbDiffTopCL {
    pub arb: CompHandle<CcStreamArbiterCL<u64, 4>>,
    pub fixed: CompHandle<PrimArbiterFixedCL<u64, 4>>,
}

impl ArbDiffTopCL {
    pub fn construct(sim: &mut Sim) -> CompHandle<ArbDiffTopCL> {
        let arb = sim.add_named(
            "arb",
            CcStreamArbiterCL::<u64, 4>::construct(CcArbMode::RoundRobin),
        );
        let fixed = sim.add_named(
            "fixed",
            PrimArbiterFixedCL::<u64, 4>::construct(),
        );
        sim.add_named("top", ArbDiffTopCL::cl_new(arb, fixed))
    }
}

#[cl_impl]
impl ArbDiffTopCL {}
