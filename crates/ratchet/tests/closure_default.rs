//! Local closure calls and `Type::default()` in checked bodies
//! (spec §2): a `let f = |..| ..` binding may be called directly
//! (body purity-walked at definition, touches charged per call
//! site), and derived-Default plain-data construction is
//! constructor-like. Driver verifies the Default impl is
//! derived; SV/formal/frontend lower the same forms.

use ratchet::{bind, cl_component, cl_impl, cl_pure, Caller, Next, Pending, Sim};

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Mode {
    #[default]
    Idle,
    Run(u64),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Req {
    pub v: u64,
    pub mode: Mode,
    pub tags: [u64; 2],
}

#[cl_pure]
pub mod pure {
    use super::Req;

    pub fn bump(v: u64) -> u64 {
        let inc = |x: u64| x + 1;
        let req = Req::default();
        inc(v + req.v)
    }
}

#[cl_component(synth)]
pub struct Stage {
    #[state(default = 10)]
    pub base: u64,
    #[state(default = Req::default())]
    pub req: Req,
    #[state(default = 0)]
    pub total: u64,
    #[next]
    pub total_next: Next<u64>,
    #[pending(vis = bypass)]
    pub out: Pending<u64>,
}

impl Stage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Stage {
    #[callee(vis = bypass, rdy = !self.out.valid())]
    pub fn recv(&mut self, v: u64) {
        let add_base = |x: u64| x + self.base;
        let req = Req::default();
        self.out.set(add_base(v) + req.v + pure::bump(0));
    }

    #[once]
    pub fn process(&mut self) {
        let mut n = 0u64;
        let mut count = |x: u64| {
            n += x;
            n
        };
        let a = count(1);
        let b = count(2);
        let req = <Req as Default>::default();
        self.total_next.set(self.total + a + b + req.tags[0]);
    }
}

#[test]
fn closure_and_default_simulate() {
    let mut sim = Sim::new();
    let stage = sim.add(Stage::construct());
    let mut recv = Caller::unbound();
    bind(&mut recv, &stage, Stage::recv_ref());
    sim.declare_external(&recv);
    sim.elaborate().expect("elaborate");

    // recv(5): closure adds base 10, Req::default().v = 0,
    // pure::bump(0) = 1 (its own local closure + default).
    sim.tick_with(|| {
        assert!(recv.try_call(5).is_some());
    });
    assert_eq!(stage.borrow().out.peek(), 16);
    // process ran the FnMut counter closure: a=1, b=3,
    // total_next = 0 + 1 + 3 + 0 = 4, committed next tick.
    sim.tick();
    assert_eq!(stage.borrow().total, 4);
}
