// Hierarchy fixture components for the SV P2 equivalence harness:
// caller-array/family fan-in, a blackbox child, and a mixed
// core+children component with a shared instance. This file is
// both compiled for the CL side (included by `hierarchy.rs`) and
// passed as source text to `emit_design`, so both sides lower the
// identical definition.

use ratchet::{
    bind, cl_component, cl_impl, Caller, CompHandle, Next, Pending, Sim,
};

// ---- producer stage: recv -> hold -> out, with a count query ----

#[cl_component(synth)]
pub struct ProdStage {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[state(default = 0)]
    pub sent: u64,
    #[next]
    pub sent_next: Next<u64>,
    #[caller]
    pub out: Caller<u64, ()>,
}

impl ProdStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ProdStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }

    #[callee]
    pub fn sent_count(&self) -> u64 {
        self.sent
    }

    #[once]
    pub fn up(&mut self) {
        if self.req.valid() && self.out.try_call(self.req.peek()).is_some() {
            self.req.consume();
            self.sent_next.set(self.sent + 1);
        }
    }
}

// ---- distributor: dynamic-index caller array ----

#[cl_component(synth)]
pub struct DistStage {
    #[state(default = 0)]
    pub cur: u32,
    #[next]
    pub cur_next: Next<u32>,
    #[caller]
    pub send: [Caller<u64, ()>; 3],
}

impl DistStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl DistStage {
    #[once]
    pub fn up(&mut self) {
        if self.send.len() == 3 {
            let i = self.cur;
            if self.send[i as usize].try_call(100 + i as u64).is_some() {
                self.cur_next.set((i + 1) % 3);
            }
        }
    }
}

// ---- arbiter: indexed callee family, fixed priority ----

#[cl_component(synth)]
pub struct ArbStage<const N: usize> {
    #[pending(vis = bypass)]
    pub req: Vec<Pending<u64>>,
    #[state(default = 0)]
    pub forwarded: u64,
    #[next]
    pub forwarded_next: Next<u64>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl<const N: usize> ArbStage<N> {
    pub fn construct() -> Self {
        let mut s = Self::cl_new();
        s.req = (0..N).map(|_| Pending::new()).collect();
        s
    }
}

#[cl_impl]
impl<const N: usize> ArbStage<N> {
    #[callee(family, vis = bypass)]
    pub fn recv(&mut self, idx: usize, v: u64) {
        self.req[idx].set(v);
    }

    #[callee]
    pub fn forwarded_count(&self) -> u64 {
        self.forwarded
    }

    #[once]
    pub fn arbitrate(&mut self) {
        let mut i = 0usize;
        while i < N {
            if self.req[i].valid() {
                if self.send.try_call(self.req[i].peek()).is_some() {
                    self.req[i].consume();
                    self.forwarded_next.set(self.forwarded + 1);
                }
                break;
            }
            i += 1;
        }
    }
}

// ---- fan top: dist -> prods[i] -> arb.recv[i], forwarded status ----

#[cl_component(synth)]
pub struct FanTop {
    #[caller]
    pub status: Caller<(), u64>,
    pub dist: CompHandle<DistStage>,
    pub prods: [CompHandle<ProdStage>; 3],
    pub arb: CompHandle<ArbStage<3>>,
}

impl FanTop {
    pub fn construct(sim: &mut Sim) -> CompHandle<FanTop> {
        let dist = sim.add_named("dist", DistStage::construct());
        let mut prods = Vec::new();
        for _i in 0..3 {
            prods.push(sim.add(ProdStage::construct()));
        }
        let arb = sim.add_named("arb", ArbStage::<3>::construct());
        for i in 0..3 {
            bind(
                &mut dist.borrow_mut().send[i],
                &prods[i],
                ProdStage::recv_ref(),
            );
            bind(&mut prods[i].borrow_mut().out, &arb, ArbStage::recv_ref(i));
        }
        let top = sim.add_named(
            "top",
            FanTop::cl_new(
                dist.clone(),
                [prods[0].clone(), prods[1].clone(), prods[2].clone()],
                arb.clone(),
            ),
        );
        bind(
            &mut top.borrow_mut().status,
            &arb,
            ArbStage::forwarded_count_ref(),
        );
        top
    }
}

#[cl_impl]
impl FanTop {}

// ---- blackbox child ----

#[cl_component(blackbox)]
pub struct ExtStage {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl ExtStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ExtStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }

    #[once]
    pub fn forward(&mut self) {
        if self.req.valid() && self.send.try_call(self.req.peek()).is_some() {
            self.req.consume();
        }
    }
}

#[cl_component(synth)]
pub struct BbTop {
    pub prod: CompHandle<ProdStage>,
    pub ext: CompHandle<ExtStage>,
}

impl BbTop {
    pub fn construct(sim: &mut Sim) -> CompHandle<BbTop> {
        let prod = sim.add_named("prod", ProdStage::construct());
        let ext = sim.add_named("ext", ExtStage::construct());
        bind(&mut prod.borrow_mut().out, &ext, ExtStage::recv_ref());
        sim.add_named("top", BbTop::cl_new(prod.clone(), ext.clone()))
    }
}

#[cl_impl]
impl BbTop {}

// ---- mixed core+children, shared instance, ancestor binds ----

#[cl_component(synth)]
pub struct ChildStage {
    #[state(default = 0)]
    pub n: u64,
    #[next]
    pub n_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
}

impl ChildStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ChildStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }

    #[callee]
    pub fn count(&self) -> u64 {
        self.n
    }

    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            self.n_next.set(v.wrapping_add(1));
        }
    }
}

#[cl_component(synth)]
pub struct ParentStage {
    #[caller]
    pub query: Caller<(), u64>,
    #[caller]
    pub send: [Caller<u64, ()>; 1],
    pub child: CompHandle<ChildStage>,
    #[state(default = 0)]
    pub seen: u64,
    #[next]
    pub seen_next: Next<u64>,
}

impl ParentStage {
    pub fn construct(child: CompHandle<ChildStage>) -> Self {
        Self::cl_new(child)
    }
}

#[cl_impl]
impl ParentStage {
    #[callee]
    pub fn seen_count(&self) -> u64 {
        self.seen
    }

    #[once]
    pub fn up(&mut self) {
        if self.send.len() == 1 {
            self.seen_next.set(self.query.call(()));
        }
    }
}

#[cl_component(synth)]
pub struct MixTop {
    #[caller]
    pub status: Caller<(), u64>,
    pub parent: CompHandle<ParentStage>,
    pub children: Vec<CompHandle<ChildStage>>,
}

impl MixTop {
    pub fn construct(sim: &mut Sim) -> CompHandle<MixTop> {
        let child = sim.add_named("child", ChildStage::construct());
        let parent = sim.add_named("parent", ParentStage::construct(child.clone()));
        bind(
            &mut parent.borrow_mut().query,
            &child,
            ChildStage::count_ref(),
        );
        bind(
            &mut parent.borrow_mut().send[0],
            &child,
            ChildStage::recv_ref(),
        );
        let top = sim.add_named(
            "top",
            MixTop::cl_new(parent.clone(), vec![child.clone()]),
        );
        bind(
            &mut top.borrow_mut().status,
            &parent,
            ParentStage::seen_count_ref(),
        );
        top
    }
}

#[cl_impl]
impl MixTop {}

// ---- blackbox child with per-site caller groups bound to a
// synth child and to the external boundary (P3). `send` has two
// sites (rdy, then call) so the shell carries send_s0 (ready
// only) and send_s1, chaining inside the sink's recv; `aux` is
// one try_call site left unbound (top caller group). ----

#[cl_component(synth)]
pub struct SinkStage2 {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[state(default = 0)]
    pub total: u64,
}

impl SinkStage2 {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl SinkStage2 {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) -> u64 {
        self.req.set(v);
        self.total
    }

    #[callee]
    pub fn total_count(&self) -> u64 {
        self.total
    }

    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            self.total = self.total.wrapping_add(v);
        }
    }
}

#[cl_component(blackbox)]
pub struct ExtStage2 {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[caller]
    pub send: Caller<u64, u64>,
    #[caller]
    pub aux: Caller<u64, ()>,
}

impl ExtStage2 {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ExtStage2 {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }

    #[once]
    pub fn forward(&mut self) {
        if self.req.valid() && self.send.rdy() {
            let v = self.req.peek();
            let _ret = self.send.call(v);
            self.req.consume();
            let _ = self.aux.try_call(v.wrapping_add(1000));
        }
    }
}

#[cl_component(synth)]
pub struct BbChainTop {
    pub prod: CompHandle<ProdStage>,
    pub ext: CompHandle<ExtStage2>,
    pub sink: CompHandle<SinkStage2>,
}

impl BbChainTop {
    pub fn construct(sim: &mut Sim) -> CompHandle<BbChainTop> {
        let prod = sim.add_named("prod", ProdStage::construct());
        let ext = sim.add_named("ext", ExtStage2::construct());
        let sink = sim.add_named("sink", SinkStage2::construct());
        bind(&mut prod.borrow_mut().out, &ext, ExtStage2::recv_ref());
        bind(&mut ext.borrow_mut().send, &sink, SinkStage2::recv_ref());
        sim.add_named(
            "top",
            BbChainTop::cl_new(prod.clone(), ext.clone(), sink.clone()),
        )
    }
}

#[cl_impl]
impl BbChainTop {}

// ---- blackbox parent holding a synth child: the shell carries
// the parent's own interfaces, the child is instantiated in the
// wrapper and the parent's caller binds to it. ----

#[cl_component(blackbox)]
pub struct BbParent {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[caller]
    pub send: Caller<u64, u64>,
    #[caller]
    pub aux: Caller<u64, ()>,
    pub sink: CompHandle<SinkStage2>,
}

impl BbParent {
    pub fn construct(sim: &mut Sim) -> CompHandle<BbParent> {
        let sink = sim.add_named("sink", SinkStage2::construct());
        let top = sim.add_named("top", BbParent::cl_new(sink.clone()));
        bind(&mut top.borrow_mut().send, &sink, SinkStage2::recv_ref());
        top
    }
}

#[cl_impl]
impl BbParent {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }

    #[once]
    pub fn forward(&mut self) {
        if self.req.valid() && self.send.rdy() {
            let v = self.req.peek();
            let _ret = self.send.call(v);
            self.req.consume();
            let _ = self.aux.try_call(v.wrapping_add(1000));
        }
    }
}
