//! SV P0 tests (docs/SV_EXPLORATION.md §7/§10, D1–D10): synth
//! marker, elaboration closure, packed layout facts, div/mod cost
//! report. Macro/driver negative fixtures live in ratchet-derive
//! unit tests and compiler/fixtures/synth-*.

use ratchet::sv::{DivModOp, LayoutDispatch, LayoutProbe, SynthClass};
use ratchet::{
    bind, cl_component, cl_impl, Bits, Caller, ClTrace, CompHandle, Next, Pending,
    PendingBatch, Sim, SvLayout,
};

#[derive(Clone, Copy, Debug, ClTrace)]
pub enum Msg {
    Nop,
    Data(u64),
    Pair(u32, bool),
}

#[derive(Clone, Copy, Debug, ClTrace)]
pub struct Pkt {
    pub addr: Bits<37>,
    pub msg: Msg,
    pub tag: Option<u8>,
}

#[cl_component(synth)]
pub struct Stage {
    #[state(default = 0)]
    pub acc: u64,
    #[next]
    pub acc_next: Next<u64>,
    #[state(default = 7)]
    pub divisor: u64,
    #[pending(vis = bypass)]
    pub req: Pending<Pkt>,
    #[pending]
    pub batch: PendingBatch<u32, 4>,
    #[state(default = [0u32; 4])]
    pub regs: [u32; 4],
    #[caller]
    pub send: Caller<u64, ()>,
}

impl Stage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Stage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, p: Pkt) {
        self.req.set(p);
    }

    #[once]
    pub fn up(&mut self) {
        if !self.req.valid() {
            return; // early return is allowed in synth actions (D7)
        }
        let p = self.req.consume();
        if let Msg::Data(v) = p.msg {
            // One const-divisor div, one variable-divisor mod: both
            // must appear in the mandatory cost report (D4).
            let q = v / 3;
            let r = v % self.divisor;
            self.acc_next.set(self.acc + q + r);
            let _ = self.send.try_call(q);
        }
    }
}

/// Declared blackbox (D8): CL body is the simulation model; P0
/// checks declaration + closure + ports only.
#[cl_component(blackbox)]
pub struct FpUnit {
    #[pending(vis = bypass)]
    pub req: Pending<Bits<32>>,
    #[state(default = Bits::<32>::ZERO)]
    pub result: Bits<32>,
}

impl FpUnit {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl FpUnit {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: Bits<32>) {
        self.req.set(v);
    }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            self.result = self.req.consume();
        }
    }
}

#[cl_component(synth)]
pub struct Top {
    #[caller]
    pub send: Caller<Pkt, ()>,
    pub stage: CompHandle<Stage>,
    pub fp: CompHandle<FpUnit>,
}

impl Top {
    pub fn construct(sim: &mut Sim) -> CompHandle<Top> {
        let stage = sim.add_named("stage", Stage::construct());
        let fp = sim.add_named("fp", FpUnit::construct());
        let top = sim.add_named("top", Top::cl_new(stage.clone(), fp));
        bind(&mut top.borrow_mut().send, &stage, Stage::recv_ref());
        top
    }
}

#[cl_impl]
impl Top {}

fn stage_sim() -> (Sim, CompHandle<Stage>, Caller<Pkt, ()>) {
    let mut sim = Sim::new();
    let stage = sim.add(Stage::construct());
    let mut send = Caller::unbound();
    bind(&mut send, &stage, Stage::recv_ref());
    // Stage.send (u64) binds to the synth Sink below.
    let sink = sim.add(Sink::construct());
    bind(&mut stage.borrow_mut().send, &sink, Sink::recv_ref());
    sim.declare_external(&send);
    sim.elaborate().expect("synth stage elaborates");
    (sim, stage, send)
}

#[cl_component(synth)]
pub struct Sink {
    #[pending]
    pub req: Pending<u64>,
}

impl Sink {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Sink {
    #[callee]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            let _ = self.req.consume();
        }
    }
}

#[test]
fn layout_facts_and_cost_report() {
    let (sim, _stage, _send) = stage_sim();

    // Payload layout: struct MSB-first, payload enum tag+max
    // payload, Option valid+value, Bits<N> direct.
    assert!(LayoutProbe::<Bits<37>>::new().__cl_layout().is_some(), "bits layout");
    assert!(LayoutProbe::<Msg>::new().__cl_layout().is_some(), "msg layout");
    assert!(LayoutProbe::<Option<u8>>::new().__cl_layout().is_some(), "option layout");
    let pkt = Pkt::sv_layout().expect("Pkt layout");
    // addr 37 + msg (tag 2 + max(64, 33)) + tag (1+8) = 37+66+9.
    assert_eq!(pkt.width, 112);
    assert_eq!(
        pkt.describe(),
        "struct Pkt<112>{addr:bits<37>@0,msg:enum Msg<2+64>\
         {Nop,Data(u64),Pair((u32,bool))}@37,tag:option<9>(u8)@103}"
    );
    assert_eq!(<Option<u64> as SvLayout>::sv_layout().unwrap().width, 65);
    assert_eq!(<[u32; 4] as SvLayout>::sv_layout().unwrap().describe(), "[u32;4]");
    assert_eq!(
        <PendingBatch<u32, 4> as SvLayout>::sv_layout().unwrap().describe(),
        "batch<131>(u32,4)" // count 3 bits + 4*32
    );
    // No layout for banned types (D2 / float exclusion).
    assert!(LayoutProbe::<usize>::new().__cl_layout().is_none());
    assert!(LayoutProbe::<f64>::new().__cl_layout().is_none());

    // Component layout facts recorded at registration.
    let layouts = sim.sv_layouts();
    let stage = layouts
        .iter()
        .find(|l| l.component == "Stage")
        .expect("Stage layout");
    assert_eq!(stage.class, SynthClass::Synth);
    let req = stage.fields.iter().find(|f| f.name == "req").unwrap();
    assert_eq!(req.layout.as_ref().unwrap().width, 113); // valid + Pkt
    let regs = stage.fields.iter().find(|f| f.name == "regs").unwrap();
    assert_eq!(regs.layout.as_ref().unwrap().width, 128);

    // Mandatory cost report: both sites, divisor constness known.
    let cost = sim.sv_cost_report();
    assert_eq!(cost.sites.len(), 2, "{cost}");
    assert!(cost
        .sites
        .iter()
        .any(|s| s.op == DivModOp::Div && s.divisor_const == Some(true)));
    assert!(cost
        .sites
        .iter()
        .any(|s| s.op == DivModOp::Mod && s.divisor_const == Some(false)));

    // Rendered report is present because synth is present.
    let report = sim.sv_report().expect("sv report");
    assert!(report.contains("component Stage [synth]"), "{report}");
    assert!(report.contains("div/mod cost report: 2 site(s)"), "{report}");
}

#[test]
fn synth_top_with_synth_and_blackbox_children_elaborates() {
    let mut sim = Sim::new();
    let stage = sim.add_named("stage", Stage::construct());
    let fp = sim.add_named("fp", FpUnit::construct());
    let sink = sim.add_named("sink", Sink::construct());
    bind(&mut stage.borrow_mut().send, &sink, Sink::recv_ref());
    let top = sim.add_named("top", Top::cl_new(stage.clone(), fp));
    bind(&mut top.borrow_mut().send, &stage, Stage::recv_ref());
    sim.elaborate().expect("closure: synth + blackbox children ok");
    let layouts = sim.sv_layouts();
    assert!(layouts
        .iter()
        .any(|l| l.component == "FpUnit" && l.class == SynthClass::Blackbox));
}

/// Unmarked testbench-shaped component: usize/float storage and `?`
/// stay legal CL (subset is opt-in, D1).
#[cl_component]
pub struct Tb {
    #[state(default = 0)]
    pub count: usize,
    #[state(default = 0.0)]
    pub ratio: f64,
    #[pending]
    pub req: Pending<u64>,
}

impl Tb {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Tb {
    #[callee]
    pub fn recv(&mut self, v: Option<u64>) -> Option<u64> {
        let x = v?;
        self.req.set(x);
        Some(x)
    }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            self.count += 1;
            self.ratio = v as f64;
        }
    }
}

#[cl_component(synth)]
pub struct BadTop {
    pub tb: CompHandle<Tb>,
}

impl BadTop {
    pub fn construct(tb: CompHandle<Tb>) -> Self {
        Self::cl_new(tb)
    }
}

#[cl_impl]
impl BadTop {}

#[test]
fn non_synth_child_breaks_closure_with_path() {
    let mut sim = Sim::new();
    let tb = sim.add(Tb::construct());
    let _top = sim.add(BadTop::construct(tb));
    let err = sim.elaborate().unwrap_err().to_string();
    assert!(err.contains("synth closure"), "{err}");
    assert!(err.contains("BadTop.tb -> Tb"), "{err}");
}

#[test]
fn unmarked_tb_unaffected_and_no_sv_report() {
    let mut sim = Sim::new();
    let tb = sim.add(Tb::construct());
    let mut recv = Caller::unbound();
    bind(&mut recv, &tb, Tb::recv_ref());
    sim.declare_external(&recv);
    sim.elaborate().expect("unmarked TB elaborates");
    assert!(sim.sv_report().is_none());
    assert!(sim.sv_layouts().is_empty());
    sim.tick_with(|| {
        assert_eq!(recv.call(Some(41)), Some(41));
    });
    sim.tick();
    assert_eq!(tb.borrow().count, 1);
}
