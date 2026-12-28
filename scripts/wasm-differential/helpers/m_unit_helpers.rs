// Differential instantiation vehicle: CVA6 multiplier and
// serial divider (i128/overflow/div arithmetic coverage).
#[cl_component]
pub struct MUnitDiffTopCL {
    pub mul: CompHandle<MultiplierCL<64, 4>>,
    pub div: CompHandle<SerDivCL<64, 4>>,
}

impl MUnitDiffTopCL {
    pub fn construct(sim: &mut Sim) -> CompHandle<MUnitDiffTopCL> {
        let mul = sim.add_named("mul", MultiplierCL::<64, 4>::construct());
        let div = sim.add_named("div", SerDivCL::<64, 4>::construct());
        sim.add_named("top", MUnitDiffTopCL::cl_new(mul, div))
    }
}

#[cl_impl]
impl MUnitDiffTopCL {}
