use ratchet::{bind_latency, LatencyCaller, Sim};
use ratchet_stdlib::latency_fpu::FpuLatencyCL;

#[test]
fn fpu_latency_example() {
    let mut sim = Sim::new();
    let fpu = sim.add_named("fpu", FpuLatencyCL::construct());
    let mut div = LatencyCaller::unbound();
    bind_latency(&mut div, &fpu, FpuLatencyCL::div_ref());
    let mut sqrt = LatencyCaller::unbound();
    bind_latency(&mut sqrt, &fpu, FpuLatencyCL::sqrt_ref());
    sim.declare_external(&div.inner);
    sim.declare_external(&sqrt.inner);
    sim.elaborate().expect("elaborate");
    assert_eq!(div.info().unwrap().cycles, 10);
    assert_eq!(sqrt.info().unwrap().cycles, 20);
    sim.tick_with(|| {
        div.call((1.0, 4.0));
        sqrt.call(81.0);
        assert!(!sqrt.rdy());
    });
    for _ in 0..9 {
        sim.tick_with(|| assert!(!div.resp_valid()));
    }
    sim.tick_with(|| {
        assert!(div.resp_valid());
        assert_eq!(div.resp(), 0.25);
        assert!(!sqrt.resp_valid());
    });
    for _ in 0..9 {
        sim.tick_with(|| assert!(!sqrt.resp_valid()));
    }
    sim.tick_with(|| {
        assert!(sqrt.resp_valid());
        assert_eq!(sqrt.resp(), 9.0);
    });
}
