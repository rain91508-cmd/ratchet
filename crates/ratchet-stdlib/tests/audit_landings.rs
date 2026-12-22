//! Codon-restrictions audit landings: pinned plain-integer
//! overflow semantics, and registration identity (a component
//! absent from this Sim is an elaboration error, never a silent
//! absence from tick).

use ratchet::{bind, Caller, CompHandle, Next, Pending, Sim};
use ratchet::{cl_component, cl_impl};
use ratchet_stdlib::{IncrStage, SinkCL};

// ---- overflow pin: fault in every build profile ----

#[cl_component]
pub struct OverflowStage {
    #[state(default = 18446744073709551615)]
    pub n: u64,
    #[next]
    pub n_next: Next<u64>,
}

impl OverflowStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl OverflowStage {
    #[once]
    pub fn up(&mut self) {
        self.n_next.set(self.n + 1);
    }
}

#[cl_component]
pub struct ShiftStage {
    #[state(default = 64)]
    pub shift: u32,
    #[next]
    pub out_next: Next<u64>,
    #[state(default = 0)]
    pub out: u64,
}

impl ShiftStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ShiftStage {
    #[once]
    pub fn up(&mut self) {
        self.out_next.set(1u64 << self.shift);
    }
}

#[test]
#[should_panic(expected = "overflow")]
fn plain_integer_overflow_faults() {
    // Workspace profile pins overflow-checks = true for dev and
    // release: this panics identically under `cargo test` and
    // `cargo test --release`. Wrapping intent is spelled
    // wrapping_* or Bits<N>.
    let mut sim = Sim::new();
    let _stage = sim.add(OverflowStage::construct());
    sim.elaborate().unwrap();
    sim.tick();
}

#[test]
#[should_panic(expected = "overflow")]
fn shift_overflow_faults() {
    let mut sim = Sim::new();
    let _stage = sim.add(ShiftStage::construct());
    sim.elaborate().unwrap();
    sim.tick();
}

// ---- registration identity ----

#[test]
fn bound_target_from_another_sim_rejected() {
    // The foreign sink's id collides with a same-type component in
    // this Sim: without identity tokens this elaborated silently
    // and calls went to a component absent from this tick.
    let mut sim1 = Sim::new();
    let foreign_sink = sim1.add(SinkCL::construct());
    let mut sim2 = Sim::new();
    let _local_sink = sim2.add(SinkCL::construct());
    let stage = sim2.add(IncrStage::construct());
    bind(&mut stage.borrow_mut().send, &foreign_sink, SinkCL::recv_ref());
    let e = sim2.elaborate().expect_err("foreign target must reject");
    let msg = e.to_string();
    assert!(msg.contains("different Sim"), "{msg}");
    assert!(msg.contains("IncrStage.send"), "{msg}");
}

#[cl_component]
pub struct Child {
    #[state(default = 0)]
    pub n: u64,
    #[next]
    pub n_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
}

impl Child {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Child {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }
    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            self.n_next.set(v.wrapping_add(1));
        }
    }
    /// Query callee: the observability pattern (§3 interface-only
    /// access). A parent reads this counter only by calling here
    /// through a #[caller] field, never through the handle.
    #[callee]
    pub fn count(&self) -> u64 {
        self.n
    }
}

#[cl_component]
pub struct EmbeddingParent {
    pub child: Child,
    #[caller]
    pub out: Caller<u64, ()>,
}

impl EmbeddingParent {
    pub fn construct() -> Self {
        Self::cl_new(Child::construct())
    }
}

#[cl_impl]
impl EmbeddingParent {
    #[once]
    pub fn up(&mut self) {
        let _ = self.out.try_call(7);
    }
}

#[test]
fn embedded_component_rejected() {
    let mut sim = Sim::new();
    let parent = sim.add(EmbeddingParent::construct());
    let sink = sim.add(SinkCL::construct());
    bind(&mut parent.borrow_mut().out, &sink, SinkCL::recv_ref());
    let e = sim.elaborate().expect_err("embedded child must reject");
    let msg = e.to_string();
    assert!(msg.contains("embeds component"), "{msg}");
    assert!(msg.contains("EmbeddingParent.child"), "{msg}");
}

#[test]
fn constructed_bound_never_added_rejected() {
    let mut sim = Sim::new();
    let sink = sim.add(SinkCL::construct());
    let orphan = IncrStage::construct();
    let mut orphan_send = orphan.send.clone();
    bind(&mut orphan_send, &sink, SinkCL::recv_ref());
    let e = sim.elaborate().expect_err("orphan owner must reject");
    let msg = e.to_string();
    assert!(msg.contains("never added"), "{msg}");
    assert!(msg.contains("SinkCL.recv"), "{msg}");
}

#[cl_component]
pub struct HandleParent {
    pub child: CompHandle<Child>,
    #[state(default = 0)]
    pub seen: u64,
}

impl HandleParent {
    pub fn construct(child: CompHandle<Child>) -> Self {
        Self::cl_new(child)
    }
}

#[cl_impl]
impl HandleParent {
    #[once]
    pub fn up(&mut self) {}
}

#[test]
fn foreign_handle_field_rejected() {
    let mut sim1 = Sim::new();
    let foreign_child = sim1.add(Child::construct());
    let mut sim2 = Sim::new();
    let _parent = sim2.add(HandleParent::construct(foreign_child));
    let e = sim2.elaborate().expect_err("foreign handle must reject");
    let msg = e.to_string();
    assert!(msg.contains("different Sim"), "{msg}");
    assert!(msg.contains("HandleParent.child"), "{msg}");
}

#[test]
fn same_sim_handle_field_ok() {
    let mut sim = Sim::new();
    let child = sim.add(Child::construct());
    let _parent = sim.add(HandleParent::construct(child));
    sim.elaborate().unwrap();
    sim.tick();
}

// ---- interface-only subcomponent access (§3) ----

/// Parent holding the child handle for construct/bind naming, but
/// reading the child's counter only through a query caller.
#[cl_component]
pub struct QueryParent {
    #[caller]
    pub query: Caller<(), u64>,
    pub child: CompHandle<Child>,
    #[state(default = 0)]
    pub seen: u64,
    #[next]
    pub seen_next: Next<u64>,
}

impl QueryParent {
    pub fn construct(child: CompHandle<Child>) -> Self {
        Self::cl_new(child)
    }
}

#[cl_impl]
impl QueryParent {
    #[once]
    pub fn up(&mut self) {
        self.seen_next.set(self.query.call(()));
    }
}

#[test]
fn query_callee_observability_ok() {
    let mut sim = Sim::new();
    let child = sim.add_named("child", Child::construct());
    let parent = sim.add_named("parent", QueryParent::construct(child.clone()));
    bind(&mut parent.borrow_mut().query, &child, Child::count_ref());
    let mut drive = Caller::unbound();
    bind(&mut drive, &child, Child::recv_ref());
    sim.declare_external(&drive);
    sim.elaborate().unwrap();
    sim.tick_with(|| {
        assert!(drive.try_call(41).is_some());
    });
    for _ in 0..4 {
        sim.tick();
    }
    // The parent observed the child's counter through the query
    // interface; the testbench may still borrow() directly.
    assert_eq!(parent.borrow().seen, 42);
    assert_eq!(child.borrow().n, 42);
}

/// Alias-hidden handle field: the macro layer cannot classify
/// `ChildHandle`, so elaboration (registration probe) must reject
/// the action's direct read.
pub type ChildHandle = CompHandle<Child>;

#[cl_component]
pub struct AliasParent {
    pub child: ChildHandle,
    #[state(default = 0)]
    pub seen: u64,
    #[next]
    pub seen_next: Next<u64>,
}

impl AliasParent {
    pub fn construct(child: ChildHandle) -> Self {
        Self::cl_new(child)
    }
}

#[cl_impl]
impl AliasParent {
    #[once]
    pub fn up(&mut self) {
        let _h = self.child.clone();
        self.seen_next.set(1);
    }
}

#[test]
fn alias_handle_read_in_action_rejected_at_elaboration() {
    let mut sim = Sim::new();
    let child = sim.add(Child::construct());
    let _parent = sim.add(AliasParent::construct(child));
    let e = sim.elaborate().expect_err("alias handle read must reject");
    let msg = e.to_string();
    assert!(msg.contains("interface-only access"), "{msg}");
    assert!(msg.contains("AliasParent.up"), "{msg}");
    assert!(msg.contains("`child`"), "{msg}");
}

#[cl_component]
pub struct AliasArrayParent {
    pub children: [ChildHandle; 1],
    #[state(default = 0)]
    pub seen: u64,
    #[next]
    pub seen_next: Next<u64>,
}

impl AliasArrayParent {
    pub fn construct(child: ChildHandle) -> Self {
        Self::cl_new([child])
    }
}

#[cl_impl]
impl AliasArrayParent {
    #[once]
    pub fn up(&mut self) {
        self.seen_next.set(self.children.len() as u64);
    }
}

#[test]
fn alias_handle_array_shape_read_rejected_at_elaboration() {
    let mut sim = Sim::new();
    let child = sim.add(Child::construct());
    let _parent = sim.add(AliasArrayParent::construct(child));
    let e = sim
        .elaborate()
        .expect_err("handle array shape read must reject");
    let msg = e.to_string();
    assert!(msg.contains("interface-only access"), "{msg}");
    assert!(msg.contains("`children`"), "{msg}");
}

/// Caller-array shape reads stay legal (elaboration-time shape),
/// as do indexed caller calls.
#[cl_component]
pub struct CallerArrayParent {
    #[caller]
    pub send: [Caller<u64, ()>; 2],
}

impl CallerArrayParent {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl CallerArrayParent {
    #[once]
    pub fn up(&mut self) {
        if self.send.len() == 2 && self.send[0].rdy() {
            let _ = self.send[0].try_call(10);
            let _ = self.send[1].try_call(20);
        }
    }
}

#[test]
fn caller_array_shape_and_indexed_calls_ok() {
    let mut sim = Sim::new();
    let parent = sim.add(CallerArrayParent::construct());
    let sink0 = sim.add(SinkCL::construct());
    let sink1 = sim.add(SinkCL::construct());
    bind(&mut parent.borrow_mut().send[0], &sink0, SinkCL::recv_ref());
    bind(&mut parent.borrow_mut().send[1], &sink1, SinkCL::recv_ref());
    sim.elaborate().unwrap();
    sim.tick();
    sim.tick();
    assert_eq!(sink0.borrow().count, 1);
    assert_eq!(sink1.borrow().count, 1);
}
