use ratchet::{bind, specialize, Bits, Caller, Sim};
use ratchet_stdlib::cfg_width::CfgRegFileCL;

#[test]
fn cfg_regfile_specializations() {
    for width in [8usize, 13] {
        let mut sim = Sim::new();
        let specs = specialize!(width in [8, 13] => WIDTH {
            let rf = sim.add_named("rf", CfgRegFileCL::<WIDTH, 4>::construct(width, 4));
            let mut wr = Caller::unbound();
            bind(&mut wr, &rf, CfgRegFileCL::<WIDTH, 4>::write_ref());
            sim.declare_external(&wr);
            sim.elaborate().expect("elaborate");
            sim.tick_with(|| {
                assert!(wr.try_call((2, Bits::<WIDTH>::from_u64(0x1ab))).is_some());
            });
            sim.tick();
            assert_eq!(rf.borrow().entries[2].to_u64(), 0x1ab & ((1u64 << WIDTH) - 1));
            sim.design_snapshot().components[0]
                .specializations
                .iter()
                .map(|s| format!("{}={}", s.param, s.value))
                .collect::<Vec<_>>()
        });
        assert_eq!(specs, vec![format!("WIDTH={width}"), "DEPTH=4".to_string()]);
    }
}
