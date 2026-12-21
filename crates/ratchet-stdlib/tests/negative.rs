//! Negative tests: every rejection the spec promises must actually
//! reject, with a comprehensible error naming the slot and the actions.

use ratchet::{bind, bind_declared, Caller, DeclaredSummary, Pending, Sim};
use ratchet::{cl_component, cl_impl};
use ratchet_stdlib::{BypassQueueCL, SinkCL};

// ---- ambiguous set-vs-read, no vis, no witness (§5) ----

#[cl_component]
pub struct AmbiguousStage {
    #[pending]
    pub req: Pending<u64>,
}

impl AmbiguousStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl AmbiguousStage {
    #[callee] // no vis class declared
    pub fn recv(&mut self, msg: u64) {
        self.req.set(msg);
    }

    #[once]
    pub fn up_read(&mut self) {
        if self.req.valid() {
            let _v = self.req.peek();
        }
    }
}

#[test]
fn ambiguous_set_vs_read_rejected() {
    let mut sim = Sim::new();
    let stage = sim.add(AmbiguousStage::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &stage, AmbiguousStage::recv_ref());
    sim.declare_external(&prod);
    let e = sim.elaborate().expect_err("must reject ambiguity");
    let msg = e.to_string();
    println!("{msg}");
    assert!(msg.contains("ambiguous ordering"), "{msg}");
    assert!(msg.contains("AmbiguousStage.req"), "{msg}");
    assert!(msg.contains("up_read"), "{msg}");
}

#[test]
fn ambiguous_set_vs_read_witnessed_ok() {
    // The same model with an order witness M(recv) < U(up_read) (§5)
    // elaborates: the assertion is the designer's stated choice.
    let mut sim = Sim::new();
    let stage = sim.add(AmbiguousStage::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &stage, AmbiguousStage::recv_ref());
    sim.declare_external(&prod);
    sim.order_before(stage.id(), "recv", stage.id(), "up_read");
    sim.elaborate().expect("witnessed model elaborates");
    sim.tick_with(|| assert!(prod.try_call(1).is_some()));
}

// ---- unwitnessed payload-write vs peek (§5) ----

#[cl_component]
pub struct PayloadStage {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
}

impl PayloadStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl PayloadStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, msg: u64) {
        self.req.set(msg);
    }

    #[once]
    pub fn up_mutate(&mut self) {
        if self.req.valid() {
            *self.req.peek_mut() += 1;
        }
    }

    #[once]
    pub fn up_read(&mut self) {
        if self.req.valid() {
            let _v = self.req.peek();
        }
    }
}

#[test]
fn unwitnessed_payload_write_vs_peek_rejected() {
    // vis = bypass sequences the setter before both blocks, but nothing
    // sequences the payload-write against the peek: does up_read see the
    // mutated value? Ambiguous — rejected.
    let mut sim = Sim::new();
    let stage = sim.add(PayloadStage::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &stage, PayloadStage::recv_ref());
    sim.declare_external(&prod);
    let e = sim.elaborate().expect_err("must reject");
    let msg = e.to_string();
    println!("{msg}");
    assert!(msg.contains("ambiguous ordering"), "{msg}");
    assert!(msg.contains("payload-write"), "{msg}");
    assert!(msg.contains("up_mutate") && msg.contains("up_read"), "{msg}");
}

// ---- two consume actions for one slot (§1) ----

#[cl_component]
pub struct DoubleConsumer {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
}

impl DoubleConsumer {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl DoubleConsumer {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, msg: u64) {
        self.req.set(msg);
    }

    #[once]
    pub fn up_a(&mut self) {
        if self.req.valid() {
            let _v = self.req.consume();
        }
    }

    #[once]
    pub fn up_b(&mut self) {
        if self.req.valid() {
            let _v = self.req.consume();
        }
    }
}

#[test]
fn two_consume_actions_rejected() {
    let mut sim = Sim::new();
    let c = sim.add(DoubleConsumer::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &c, DoubleConsumer::recv_ref());
    sim.declare_external(&prod);
    let e = sim.elaborate().expect_err("must reject");
    let msg = e.to_string();
    println!("{msg}");
    assert!(msg.contains("unique consumer"), "{msg}");
    assert!(msg.contains("up_a") && msg.contains("up_b"), "{msg}");
}

// ---- two #[next] writers (§1) ----

#[cl_component]
pub struct DoubleNextWriter {
    #[state(default = 0)]
    pub x: u64,
    #[next]
    pub x_next: ratchet::Next<u64>,
}

impl DoubleNextWriter {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl DoubleNextWriter {
    #[once]
    pub fn up_normal(&mut self) {
        self.x_next.set(1);
    }

    #[once]
    pub fn up_flush(&mut self) {
        self.x_next.set(2);
    }
}

#[test]
fn two_next_writers_rejected() {
    let mut sim = Sim::new();
    let _c = sim.add(DoubleNextWriter::construct());
    let e = sim.elaborate().expect_err("must reject");
    let msg = e.to_string();
    println!("{msg}");
    assert!(msg.contains("single-writer"), "{msg}");
    assert!(msg.contains("up_normal") && msg.contains("up_flush"), "{msg}");
}

// ---- unique call site violation (§3) ----

#[cl_component]
pub struct TwoCallers {
    #[caller]
    pub out: Caller<u64, ()>,
}

impl TwoCallers {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl TwoCallers {
    #[once]
    pub fn up_a(&mut self) {
        let _ = self.out.try_call(1);
    }

    #[once]
    pub fn up_b(&mut self) {
        let _ = self.out.try_call(2);
    }
}

#[test]
fn unique_call_site_violation_rejected() {
    let mut sim = Sim::new();
    let a = sim.add(TwoCallers::construct());
    let sink = sim.add(SinkCL::construct());
    bind(&mut a.borrow_mut().out, &sink, SinkCL::recv_ref());
    let e = sim.elaborate().expect_err("must reject");
    let msg = e.to_string();
    println!("{msg}");
    assert!(msg.contains("unique call site"), "{msg}");
    assert!(msg.contains("SinkCL.recv"), "{msg}");
    assert!(msg.contains("up_a") && msg.contains("up_b"), "{msg}");
}

// ---- schedule cycle (§5.3) ----

#[cl_component]
pub struct CycleNode {
    #[pending]
    pub s: Pending<u64>,
    #[caller]
    pub out: Caller<u64, ()>,
}

impl CycleNode {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl CycleNode {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, msg: u64) {
        self.s.set(msg);
    }

    #[once]
    pub fn step(&mut self) {
        if self.s.valid() {
            let v = self.s.peek();
            let _ = self.out.try_call(v + 1);
        }
    }
}

#[test]
fn schedule_cycle_rejected() {
    let mut sim = Sim::new();
    let a = sim.add(CycleNode::construct());
    let b = sim.add(CycleNode::construct());
    bind(&mut a.borrow_mut().out, &b, CycleNode::recv_ref());
    bind(&mut b.borrow_mut().out, &a, CycleNode::recv_ref());
    let e = sim.elaborate().expect_err("must reject");
    let msg = e.to_string();
    println!("{msg}");
    assert!(msg.contains("schedule cycle"), "{msg}");
}

// ---- bind declared ⊉ derived (§3) ----

#[test]
fn bind_declared_not_superset_rejected() {
    let mut sim = Sim::new();
    let q = sim.add(BypassQueueCL::<u64, 4>::construct());
    let mut enq = Caller::unbound();
    // Declared summary omits the push_req set-write enq actually does.
    bind_declared(
        &mut enq,
        &q,
        BypassQueueCL::enq_ref(),
        DeclaredSummary::new().set_writes(&[]),
    );
    let mut deq = Caller::unbound();
    let mut peek = Caller::unbound();
    bind(&mut deq, &q, BypassQueueCL::deq_ref());
    bind(&mut peek, &q, BypassQueueCL::peek_ref());
    sim.declare_external(&enq);
    sim.declare_external(&deq);
    sim.declare_external(&peek);
    let e = sim.elaborate().expect_err("must reject");
    let msg = e.to_string();
    println!("{msg}");
    assert!(msg.contains("bind check failed"), "{msg}");
    assert!(msg.contains("push_req"), "{msg}");
}

// ---- runtime faults ----

#[test]
#[should_panic(expected = "call() to `deq` with rdy() == false")]
fn call_with_false_rdy_faults() {
    let mut sim = Sim::new();
    let q = sim.add(BypassQueueCL::<u64, 4>::construct());
    let mut deq = Caller::unbound();
    bind(&mut deq, &q, BypassQueueCL::deq_ref());
    sim.declare_external(&deq);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| {
        let _ = deq.call(()); // empty queue: guard violation
    });
}

#[cl_component]
pub struct UnconditionalSetter {
    #[pending]
    pub req: Pending<u64>,
}

impl UnconditionalSetter {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl UnconditionalSetter {
    #[once]
    pub fn up_set(&mut self) {
        self.req.set(1); // nobody ever consumes
    }
}

#[test]
#[should_panic(expected = "set() on a valid unconsumed Pending slot")]
fn set_on_valid_unconsumed_faults() {
    let mut sim = Sim::new();
    let _c = sim.add(UnconditionalSetter::construct());
    sim.elaborate().expect("elaborate");
    sim.tick();
    sim.tick(); // second set overwrites an unconsumed request: hard error
}

// ---- phase violation: #[once] writes #[state] (§2) ----

#[cl_component]
pub struct PhaseViolator {
    #[state(default = 0)]
    pub x: u64,
}

impl PhaseViolator {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl PhaseViolator {
    #[once]
    pub fn up_bad(&mut self) {
        self.x = 1;
    }
}

#[test]
fn once_writes_state_rejected() {
    let mut sim = Sim::new();
    let _c = sim.add(PhaseViolator::construct());
    let e = sim.elaborate().expect_err("must reject");
    let msg = e.to_string();
    println!("{msg}");
    assert!(msg.contains("phase violation"), "{msg}");
}
