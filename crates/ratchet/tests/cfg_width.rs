//! Cfg type-position lift (spec §1): `Bits<cfg.width>` /
//! `[T; cfg.depth]` lift plain config fields to const generic
//! parameters; construct asserts cfg == parameter; dispatch over
//! a declared set via `ratchet::specialize!`.

use ratchet::{bind, cl_component, cl_impl, specialize, Bits, Caller, Pending, Sim};

#[cl_component]
pub struct CfgReg {
    pub width: usize,
    pub depth: usize,
    #[pending(vis = bypass)]
    pub req: Pending<Bits<{cfg.width}>>,
    #[state(default = Bits::ZERO)]
    pub data: Bits<{cfg.width}>,
    #[state(default = [0u64; cfg.depth])]
    pub entries: [u64; cfg.depth],
}

impl<const WIDTH: usize, const DEPTH: usize> CfgReg<WIDTH, DEPTH> {
    pub fn construct(width: usize, depth: usize) -> Self {
        Self::cl_new(width, depth)
    }
}

#[cl_impl]
impl<const WIDTH: usize, const DEPTH: usize> CfgReg<WIDTH, DEPTH> {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: Bits<WIDTH>) {
        self.req.set(v);
    }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            self.data = v;
            // cfg accessor mints from the parameter.
            assert_eq!(self.cfg_width().get(), WIDTH);
            assert_eq!(self.cfg_depth().get(), DEPTH);
        }
    }
}

fn run(width: usize) -> (u64, Vec<String>) {
    let mut sim = Sim::new();
    // Dispatch block returns a width-independent type: the handle
    // type depends on WIDTH, so continuation lives inside.
    let specs = specialize!(width in [4, 8, 13] => WIDTH {
        let _reg = sim.add_named("reg", CfgReg::<WIDTH, 4>::construct(width, 4));
        let snap = sim.design_snapshot();
        snap.components[0]
            .specializations
            .iter()
            .map(|s| format!("{}=cfg.{}={}", s.param, s.cfg_field, s.value))
            .collect::<Vec<String>>()
    });
    sim.elaborate().expect("elaborate");
    (0, specs)
}

#[test]
fn dispatch_and_recording() {
    let (_, specs) = run(13);
    assert_eq!(specs, vec!["WIDTH=cfg.width=13", "DEPTH=cfg.depth=4"]);
}

#[test]
fn direct_specialization_round_trip() {
    let mut sim = Sim::new();
    let reg = sim.add_named("reg", CfgReg::<8, 4>::construct(8, 4));
    let mut prod = Caller::unbound();
    bind(&mut prod, &reg, CfgReg::<8, 4>::recv_ref());
    sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| {
        assert!(prod.try_call(Bits::<8>::from_u64(0xab)).is_some());
    });
    sim.tick();
    assert_eq!(reg.borrow().data.to_u64(), 0xab);
    let snap = sim.design_snapshot();
    let leaf = snap
        .trace_signals
        .iter()
        .find(|d| d.path.join(".").contains("data"))
        .expect("data leaf");
    assert_eq!(leaf.width, 8);
}

#[test]
#[should_panic(expected = "cfg specialization mismatch")]
fn cfg_param_mismatch_faults() {
    let _ = CfgReg::<8, 4>::construct(13, 4);
}

#[test]
#[should_panic(expected = "not in declared specialization set")]
fn dispatch_outside_set_faults() {
    let width = 7usize;
    let _ = specialize!(width in [4, 8, 13] => WIDTH { WIDTH });
}

