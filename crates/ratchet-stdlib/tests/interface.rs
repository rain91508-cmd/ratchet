//! API/impl split (§3, ruled Q1/Q2/Q3): interface contract, two
//! impls, contract-typed caller, elaboration-time backend selection,
//! per-method summary-bound refinement failures.

use ratchet::{
    bind, bind_contract, cl_component, cl_impl, cl_interface, Caller, CompHandle,
    ContractCaller, Next, Pending, Sim,
};
use ratchet_stdlib::{queue_ifc, BypassQueueCL, PipeQueueCL, QueueBackend, QueueIfcEnq};

/// User component holding contract-typed caller fields (Q3 additive:
/// signature Caller fields elsewhere are unchanged).
#[cl_component]
pub struct QueueUserCL {
    #[caller]
    pub enq: ContractCaller<QueueIfcEnq<u64>>,
    #[caller]
    pub deq: ContractCaller<queue_ifc::Deq<u64>>,
    #[state(default = 0)]
    pub sent: u64,
    #[next]
    pub sent_next: Next<u64>,
    #[state(default = 0)]
    pub got: u64,
    #[next]
    pub got_next: Next<u64>,
    #[state(default = false)]
    pub done: bool,
    #[next]
    pub done_next: Next<bool>,
}

impl QueueUserCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl QueueUserCL {
    #[once]
    pub fn up(&mut self) {
        if self.sent < 3 {
            if self.enq.try_call(self.sent + 10).is_some() {
                self.sent_next.set(self.sent + 1);
            }
        } else if !self.done {
            if let Some(v) = self.deq.try_call(()) {
                self.got_next.set(v);
                self.done_next.set(true);
            }
        }
    }
}

fn run_backend(backend: QueueBackend) -> u64 {
    let mut sim = Sim::new();
    let user = sim.add_named("user", QueueUserCL::construct());
    // Elaboration-time selection (Q1): cfg picks the impl component;
    // only the chosen one exists in the design.
    match backend {
        QueueBackend::Bypass => {
            let q = sim.add_named("queue", BypassQueueCL::<u64, 4>::construct());
            bind_contract(&mut user.borrow_mut().enq, &q, BypassQueueCL::enq_ref());
            bind_contract(&mut user.borrow_mut().deq, &q, BypassQueueCL::deq_ref());
        }
        QueueBackend::Pipe => {
            let q = sim.add_named("queue", PipeQueueCL::<u64, 4>::construct());
            bind_contract(&mut user.borrow_mut().enq, &q, PipeQueueCL::enq_ref());
            bind_contract(&mut user.borrow_mut().deq, &q, PipeQueueCL::deq_ref());
        }
    }
    sim.elaborate().expect("elaborate");
    // Snapshot records the declared interface contracts.
    let snap = sim.design_snapshot();
    let q = snap.components.iter().find(|c| c.instance_name.as_deref() == Some("queue")).unwrap();
    assert_eq!(q.interfaces.len(), 3);
    assert!(q.interfaces.iter().all(|c| c.interface == "QueueIfc"));
    for _ in 0..20 {
        sim.tick();
        if user.borrow().done {
            break;
        }
    }
    assert!(user.borrow().done, "backend {backend:?} never delivered");
    let got = user.borrow().got;
    got
}

#[test]
fn both_impls_satisfy_contract_and_deliver() {
    assert_eq!(run_backend(QueueBackend::Bypass), 10);
    assert_eq!(run_backend(QueueBackend::Pipe), 10);
}

// ---- bound refinement failures ----

#[cl_interface]
pub trait NarrowIfc {
    #[callee(vis = pipe, sets = 1, calls = 0)]
    fn put(&mut self, msg: u64);
}

/// Impl exceeding the bound two ways: vis=bypass against pipe, and
/// two set-writes against sets = 1.
#[cl_component]
pub struct WideCL {
    #[pending]
    pub a: Pending<u64>,
    #[pending]
    pub b: Pending<u64>,
    #[state(default = 0)]
    pub n: u64,
}

impl WideCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl(implements = NarrowIfc)]
impl WideCL {
    #[callee(vis = bypass)]
    pub fn put(&mut self, msg: u64) {
        self.a.set(msg);
        self.b.set(msg);
    }
    #[commit]
    pub fn up(&mut self) {
        if self.a.valid() {
            self.a.consume();
            self.n += 1;
        }
        if self.b.valid() {
            self.b.consume();
        }
    }
}

#[test]
fn impl_exceeding_bound_is_elaboration_error() {
    let mut sim = Sim::new();
    let _w = sim.add(WideCL::construct());
    let err = sim.elaborate().unwrap_err().to_string();
    assert!(err.contains("exceeds NarrowIfc contract"), "{err}");
    assert!(err.contains("vis=bypass"), "{err}");
}

#[test]
#[should_panic(expected = "exceeds NarrowIfc contract")]
fn bind_contract_checks_bound_at_bind() {
    let mut sim = Sim::new();
    let w = sim.add(WideCL::construct());
    let mut caller: ContractCaller<NarrowIfcPut> = ContractCaller::unbound();
    bind_contract(&mut caller, &w, WideCL::put_ref());
}

/// Missing interface method: component-side implements records the
/// contract; elaboration names the missing callee. (Trait impl is
/// manual here because the component has no `put` callee for the
/// cl_impl shim to forward.)
#[cl_component(implements = NarrowIfc)]
pub struct MissingCL {
    #[state(default = 0)]
    pub n: u64,
}

impl MissingCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

impl NarrowIfc for MissingCL {
    fn put(&mut self, _msg: u64) {}
}

#[cl_impl]
impl MissingCL {
    #[once]
    pub fn up(&mut self) {
        self.n += 1;
    }
}

#[test]
fn missing_interface_method_is_elaboration_error() {
    let mut sim = Sim::new();
    let _m = sim.add(MissingCL::construct());
    let err = sim.elaborate().unwrap_err().to_string();
    assert!(err.contains("no #[callee] method `put`"), "{err}");
}

/// Signature Caller<A, R> unchanged (Q3 additive): bind a queue enq
/// through the old spelling.
#[cl_component]
pub struct SigUserCL {
    #[caller]
    pub enq: Caller<u64, ()>,
    #[state(default = false)]
    pub sent: bool,
    #[next]
    pub sent_next: Next<bool>,
}

impl SigUserCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl SigUserCL {
    #[once]
    pub fn up(&mut self) {
        if !self.sent && self.enq.try_call(7).is_some() {
            self.sent_next.set(true);
        }
    }
}

#[test]
fn signature_caller_still_works() {
    let mut sim = Sim::new();
    let user = sim.add(SigUserCL::construct());
    let q: CompHandle<PipeQueueCL<u64, 2>> = sim.add(PipeQueueCL::construct());
    bind(&mut user.borrow_mut().enq, &q, PipeQueueCL::enq_ref());
    sim.elaborate().expect("elaborate");
    sim.tick();
    sim.tick();
    assert!(user.borrow().sent);
}

// ---- bus / address-map contracts (§14 composition protocols) ----

use ratchet_stdlib::{address_map_ifc, AddressMapIfc, AddressMapIfcBase};

/// Decode-side component implementing AddressMapIfc alone (one
/// contract per component today).
#[cl_component]
pub struct DecoderCL {
    pub base_addr: u64,
    pub size: u64,
}

impl DecoderCL {
    pub fn construct(base_addr: u64, size: u64) -> Self {
        Self::cl_new(base_addr, size)
    }
}

#[cl_impl(implements = AddressMapIfc)]
impl DecoderCL {
    #[callee]
    pub fn base(&self) -> u64 {
        self.base_addr
    }
    #[callee]
    pub fn contains(&self, addr: u64) -> bool {
        addr >= self.base_addr && addr < self.base_addr + self.size
    }
}

#[cl_component]
pub struct DecodeUserCL {
    #[caller]
    pub base: ContractCaller<AddressMapIfcBase>,
    #[caller]
    pub contains: ContractCaller<address_map_ifc::Contains>,
    #[state(default = 0)]
    pub got_base: u64,
    #[next]
    pub got_base_next: Next<u64>,
    #[state(default = false)]
    pub hit: bool,
    #[next]
    pub hit_next: Next<bool>,
    #[state(default = false)]
    pub done: bool,
    #[next]
    pub done_next: Next<bool>,
}

impl DecodeUserCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl DecodeUserCL {
    #[once]
    pub fn up(&mut self) {
        if !self.done {
            if let Some(b) = self.base.try_call(()) {
                self.got_base_next.set(b);
            }
            if let Some(h) = self.contains.try_call(0x1000_0800) {
                self.hit_next.set(h);
                self.done_next.set(true);
            }
        }
    }
}

#[test]
fn address_map_contract_delivers() {
    let mut sim = Sim::new();
    let user = sim.add_named("user", DecodeUserCL::construct());
    let dec = sim.add_named("uart", DecoderCL::construct(0x1000_0000, 0x1000));
    bind_contract(&mut user.borrow_mut().base, &dec, DecoderCL::base_ref());
    bind_contract(&mut user.borrow_mut().contains, &dec, DecoderCL::contains_ref());
    sim.elaborate().expect("elaborate");
    let snap = sim.design_snapshot();
    let d = snap.components.iter().find(|c| c.instance_name.as_deref() == Some("uart")).unwrap();
    assert_eq!(d.interfaces.len(), 2);
    assert!(d.interfaces.iter().all(|c| c.interface == "AddressMapIfc"));
    for _ in 0..10 {
        sim.tick();
        if user.borrow().done {
            break;
        }
    }
    assert!(user.borrow().done);
    assert_eq!(user.borrow().got_base, 0x1000_0000);
    assert!(user.borrow().hit);
}
