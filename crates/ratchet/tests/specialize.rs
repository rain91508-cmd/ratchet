//! `ratchet::specialize!` dispatch (spec §1): runtime value
//! to const generic parameter over a declared set; outside-set
//! faults by name. No cfg record (retired v0.22).

use ratchet::{bind, cl_component, cl_impl, specialize, Bits, Caller, Pending, Sim};

#[cl_component]
pub struct ParamReg<const WIDTH: usize, const DEPTH: usize> {
    #[pending(vis = bypass)]
    pub req: Pending<Bits<WIDTH>>,
    #[state(default = Bits::ZERO)]
    pub data: Bits<WIDTH>,
    #[state(default = [0u64; DEPTH])]
    pub entries: [u64; DEPTH],
}

impl<const WIDTH: usize, const DEPTH: usize> ParamReg<WIDTH, DEPTH> {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl<const WIDTH: usize, const DEPTH: usize> ParamReg<WIDTH, DEPTH> {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: Bits<WIDTH>) {
        self.req.set(v);
    }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            self.data = self.req.consume();
        }
    }
}

#[test]
fn dispatch_specialization_round_trip() {
    let width = 13usize;
    let mut sim = Sim::new();
    specialize!(width in [4, 8, 13] => WIDTH {
        let reg = sim.add_named("reg", ParamReg::<WIDTH, 4>::construct());
        let mut prod = Caller::unbound();
        bind(&mut prod, &reg, ParamReg::<WIDTH, 4>::recv_ref());
        sim.declare_external(&prod);
        sim.elaborate().expect("elaborate");
        sim.tick_with(|| {
            assert!(prod.try_call(Bits::<WIDTH>::from_u64(0x1ab)).is_some());
        });
        sim.tick();
        assert_eq!(reg.borrow().data.to_u64(), 0x1ab);
        let snap = sim.design_snapshot();
        let leaf = snap
            .trace_signals
            .iter()
            .find(|d| d.path.join(".").contains("data"))
            .expect("data leaf");
        assert_eq!(leaf.width, WIDTH as u32);
    });
}

#[test]
#[should_panic(expected = "not in declared specialization set")]
fn dispatch_outside_set_faults() {
    let width = 7usize;
    let _ = specialize!(width in [4, 8, 13] => WIDTH { WIDTH });
}
