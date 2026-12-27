//! Combinational loop across caller/callee interfaces:
//! A.once --caller1--> B.callee1 (vis=bypass, sets B.pending)
//! B.once reads B.pending --caller2--> A.callee2 (vis=bypass, sets A.pending)
//! A.once reads A.pending. Schedule must cycle A.once <-> B.once;
//! elaboration must reject naming the pair, not simulate.

use ratchet::{bind, cl_component, cl_impl, Caller, Pending, Sim};

#[cl_component]
pub struct LoopA {
    #[pending(vis = bypass)]
    pub slot: Pending<u64>,
    #[caller]
    pub to_b: Caller<u64, ()>,
}
impl LoopA { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl LoopA {
    #[callee(vis = bypass)]
    pub fn from_b(&mut self, v: u64) { self.slot.set(v); }
    #[once]
    pub fn step(&mut self) {
        if self.slot.valid() {
            let v = self.slot.consume();
            let _ = self.to_b.try_call(v + 1);
        }
    }
}

#[cl_component]
pub struct LoopB {
    #[pending(vis = bypass)]
    pub slot: Pending<u64>,
    #[caller]
    pub to_a: Caller<u64, ()>,
}
impl LoopB { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl LoopB {
    #[callee(vis = bypass)]
    pub fn from_a(&mut self, v: u64) { self.slot.set(v); }
    #[once]
    pub fn step(&mut self) {
        if self.slot.valid() {
            let v = self.slot.consume();
            let _ = self.to_a.try_call(v + 1);
        }
    }
}

#[test]
fn caller_callee_bypass_loop_rejected_at_elaboration() {
    let mut sim = Sim::new();
    let a = sim.add_named("a", LoopA::construct());
    let b = sim.add_named("b", LoopB::construct());
    bind(&mut a.borrow_mut().to_b, &b, LoopB::from_a_ref());
    bind(&mut b.borrow_mut().to_a, &a, LoopA::from_b_ref());
    match sim.elaborate() {
        Ok(()) => panic!("loop elaborated: cycle NOT detected"),
        Err(e) => {
            let msg = e.to_string();
            println!("elaborate error: {msg}");
            assert!(msg.contains("LoopA") || msg.contains("a."), "{msg}");
            assert!(msg.contains("LoopB") || msg.contains("b."), "{msg}");
        }
    }
}

// Control: same topology, B side vis=pipe (registered boundary) —
// elaborates and ping-pongs one hop per cycle, no loop.
#[cl_component]
pub struct PipeB {
    #[pending(vis = pipe)]
    pub slot: Pending<u64>,
    #[caller]
    pub to_a: Caller<u64, ()>,
}
impl PipeB { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl PipeB {
    #[callee(vis = pipe)]
    pub fn from_a(&mut self, v: u64) { self.slot.set(v); }
    #[once]
    pub fn step(&mut self) {
        if self.slot.valid() {
            let v = self.slot.consume();
            let _ = self.to_a.try_call(v + 1);
        }
    }
}

#[test]
fn pipe_boundary_breaks_loop() {
    let mut sim = Sim::new();
    let a = sim.add_named("a", LoopA::construct());
    let b = sim.add_named("b", PipeB::construct());
    bind(&mut a.borrow_mut().to_b, &b, PipeB::from_a_ref());
    bind(&mut b.borrow_mut().to_a, &a, LoopA::from_b_ref());
    sim.elaborate().expect("pipe boundary must elaborate");
}

// ---- comprehensive matrix ----
// Every bypass/combinational ring below must reject at elaboration
// naming a cycle; every register-boundary variant (pipe pending,
// #[next] commit, latency queue) must elaborate and tick. Diamond
// (reconvergence without a cycle) must elaborate.

use ratchet::{
    bind_contract, bind_latency, cl_interface, ContractCaller, LatencyCaller, Next,
    PendingBatch,
};

fn assert_cycle(sim: &mut Sim, names: &[&str]) {
    match sim.elaborate() {
        Ok(()) => panic!("loop elaborated: cycle NOT detected (expected {names:?})"),
        Err(e) => {
            let msg = e.to_string();
            assert!(
                msg.contains("cycle") || msg.contains("ambiguous"),
                "rejection must name cycle/ambiguity: {msg}"
            );
            for n in names {
                assert!(msg.contains(n), "cycle message missing {n}: {msg}");
            }
        }
    }
}

fn assert_ticks(sim: &mut Sim, n: usize) {
    sim.elaborate().expect("register-broken / acyclic must elaborate");
    for _ in 0..n {
        sim.tick();
    }
}

// Self-loop: one component, once reads its bypass slot and calls its
// own bypass callee which sets the same slot.
#[test]
fn self_loop_rejected_at_elaboration() {
    // Caller bound to its own component: callee would re-borrow the
    // component the calling once action already holds. Elaboration
    // rejects by name instead of a runtime RefCell panic.
    let mut sim = Sim::new();
    let a = sim.add_named("a", LoopA::construct());
    bind(&mut a.borrow_mut().to_b, &a, LoopA::from_b_ref());
    let msg = sim.elaborate().unwrap_err().to_string();
    assert!(msg.contains("self-call"), "{msg}");
    assert!(msg.contains("LoopA"), "{msg}");
}

// 3-node bypass ring A -> B -> C -> A.
#[test]
fn three_node_bypass_ring_rejected() {
    let mut sim = Sim::new();
    let a = sim.add_named("a", LoopA::construct());
    let b = sim.add_named("b", LoopA::construct());
    let c = sim.add_named("c", LoopA::construct());
    bind(&mut a.borrow_mut().to_b, &b, LoopA::from_b_ref());
    bind(&mut b.borrow_mut().to_b, &c, LoopA::from_b_ref());
    bind(&mut c.borrow_mut().to_b, &a, LoopA::from_b_ref());
    assert_cycle(&mut sim, &["LoopA"]);
}

// Peek (not consume) variant: payload read still closes the ring.
#[cl_component]
pub struct PeekNode {
    #[pending(vis = bypass)]
    pub slot: Pending<u64>,
    #[caller]
    pub to_peer: Caller<u64, ()>,
}
impl PeekNode { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl PeekNode {
    #[callee(vis = bypass)]
    pub fn put(&mut self, v: u64) { self.slot.set(v); }
    #[once]
    pub fn step(&mut self) {
        if self.slot.valid() {
            let v = self.slot.peek();
            let _ = self.to_peer.try_call(v + 1);
        }
    }
}

#[test]
fn peek_bypass_ring_rejected() {
    let mut sim = Sim::new();
    let a = sim.add_named("a", PeekNode::construct());
    let b = sim.add_named("b", PeekNode::construct());
    bind(&mut a.borrow_mut().to_peer, &b, PeekNode::put_ref());
    bind(&mut b.borrow_mut().to_peer, &a, PeekNode::put_ref());
    assert_cycle(&mut sim, &["PeekNode"]);
}

// State chain: phase discipline (§2) allows state writes only in
// #[commit] / via #[next], so a state link is always a COMMIT
// boundary — callee sets bypass slot, commit writes #[state],
// once reads state and calls peer. Ring elaborates, hops per cycle.
#[cl_component]
pub struct StateNode {
    #[pending(vis = bypass)]
    pub slot: Pending<u64>,
    #[state(default = 0)]
    pub val: u64,
    #[caller]
    pub to_peer: Caller<u64, ()>,
}
impl StateNode { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl StateNode {
    #[callee(vis = bypass)]
    pub fn put(&mut self, v: u64) { self.slot.set(v); }
    #[commit]
    pub fn transfer(&mut self) {
        if self.slot.valid() { self.val = self.slot.consume(); }
    }
    #[once]
    pub fn forward(&mut self) {
        if self.val > 0 && self.val < 10 {
            let _ = self.to_peer.try_call(self.val + 1);
        }
    }
}

#[test]
fn state_commit_boundary_breaks_ring() {
    let mut sim = Sim::new();
    let a = sim.add_named("a", StateNode::construct());
    let b = sim.add_named("b", StateNode::construct());
    bind(&mut a.borrow_mut().to_peer, &b, StateNode::put_ref());
    bind(&mut b.borrow_mut().to_peer, &a, StateNode::put_ref());
    a.borrow_mut().slot.set(1);
    assert_ticks(&mut sim, 14);
    assert!(a.borrow().val >= 9 || b.borrow().val >= 9,
        "a={} b={}", a.borrow().val, b.borrow().val);
}

// #[next] read same-tick via peek: stage once sets next from slot,
// forward once peeks next and calls peer. Same-tick next read closes
// a combinational ring and must reject.
#[cl_component]
pub struct NextPeekNode {
    #[pending(vis = bypass)]
    pub slot: Pending<u64>,
    #[state(default = 0)]
    pub val: u64,
    #[next]
    pub val_next: Next<u64>,
    #[caller]
    pub to_peer: Caller<u64, ()>,
}
impl NextPeekNode { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl NextPeekNode {
    #[callee(vis = bypass)]
    pub fn put(&mut self, v: u64) { self.slot.set(v); }
    #[once]
    pub fn stage(&mut self) {
        if self.slot.valid() { self.val_next.set(self.slot.consume()); }
    }
    #[once]
    pub fn forward(&mut self) {
        if self.val_next.valid() {
            let _ = self.to_peer.try_call(self.val_next.peek() + 1);
        }
    }
}

#[test]
fn next_peek_ring_rejected() {
    let mut sim = Sim::new();
    let a = sim.add_named("a", NextPeekNode::construct());
    let b = sim.add_named("b", NextPeekNode::construct());
    bind(&mut a.borrow_mut().to_peer, &b, NextPeekNode::put_ref());
    bind(&mut b.borrow_mut().to_peer, &a, NextPeekNode::put_ref());
    assert_cycle(&mut sim, &["NextPeekNode"]);
}

// #[next] commit-boundary control: stage once moves slot to next,
// forward once reads committed state only. Ring elaborates.
#[cl_component]
pub struct NextCommitNode {
    #[pending(vis = bypass)]
    pub slot: Pending<u64>,
    #[state(default = 0)]
    pub val: u64,
    #[next]
    pub val_next: Next<u64>,
    #[caller]
    pub to_peer: Caller<u64, ()>,
}
impl NextCommitNode { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl NextCommitNode {
    #[callee(vis = bypass)]
    pub fn put(&mut self, v: u64) { self.slot.set(v); }
    #[once]
    pub fn stage(&mut self) {
        if self.slot.valid() { self.val_next.set(self.slot.consume()); }
    }
    #[once]
    pub fn forward(&mut self) {
        if self.val > 0 && self.val < 10 {
            let _ = self.to_peer.try_call(self.val + 1);
        }
    }
}

#[test]
fn next_commit_boundary_breaks_ring() {
    let mut sim = Sim::new();
    let a = sim.add_named("a", NextCommitNode::construct());
    let b = sim.add_named("b", NextCommitNode::construct());
    bind(&mut a.borrow_mut().to_peer, &b, NextCommitNode::put_ref());
    bind(&mut b.borrow_mut().to_peer, &a, NextCommitNode::put_ref());
    a.borrow_mut().slot.set(1);
    assert_ticks(&mut sim, 14);
    assert!(a.borrow().val >= 9 || b.borrow().val >= 9,
        "value must hop across commit boundary: a={} b={}",
        a.borrow().val, b.borrow().val);
}

// PendingBatch bypass ring: callee pushes, once drains and calls peer.
#[cl_component]
pub struct BatchNode {
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 4>,
    #[caller]
    pub to_peer: Caller<u64, ()>,
}
impl BatchNode { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl BatchNode {
    #[callee(vis = bypass)]
    pub fn put(&mut self, v: u64) { self.batch.push(v); }
    #[once]
    pub fn step(&mut self) {
        for v in self.batch.drain() {
            let _ = self.to_peer.try_call(v + 1);
        }
    }
}

#[test]
fn batch_bypass_ring_rejected() {
    let mut sim = Sim::new();
    let a = sim.add_named("a", BatchNode::construct());
    let b = sim.add_named("b", BatchNode::construct());
    bind(&mut a.borrow_mut().to_peer, &b, BatchNode::put_ref());
    bind(&mut b.borrow_mut().to_peer, &a, BatchNode::put_ref());
    assert_cycle(&mut sim, &["BatchNode"]);
}

// Batch len()-only reader ring: once reads occupancy (guard-readable
// control state) and calls peer pusher.
#[cl_component]
pub struct BatchLenNode {
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 4>,
    #[caller]
    pub to_peer: Caller<u64, ()>,
}
impl BatchLenNode { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl BatchLenNode {
    #[callee(vis = bypass)]
    pub fn put(&mut self, v: u64) { self.batch.push(v); }
    #[once]
    pub fn step(&mut self) {
        if self.batch.len() > 0 {
            let _ = self.to_peer.try_call(self.batch.len() as u64);
        }
    }
}

#[test]
fn batch_len_reader_ring_rejected() {
    let mut sim = Sim::new();
    let a = sim.add_named("a", BatchLenNode::construct());
    let b = sim.add_named("b", BatchLenNode::construct());
    bind(&mut a.borrow_mut().to_peer, &b, BatchLenNode::put_ref());
    bind(&mut b.borrow_mut().to_peer, &a, BatchLenNode::put_ref());
    assert_cycle(&mut sim, &["BatchLenNode"]);
}

// Batch pipe control.
#[cl_component]
pub struct BatchPipeNode {
    #[pending(vis = pipe)]
    pub batch: PendingBatch<u64, 4>,
    #[caller]
    pub to_peer: Caller<u64, ()>,
}
impl BatchPipeNode { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl BatchPipeNode {
    #[callee(vis = pipe)]
    pub fn put(&mut self, v: u64) { self.batch.push(v); }
    #[once]
    pub fn step(&mut self) {
        for v in self.batch.drain() {
            if v < 10 {
                let _ = self.to_peer.try_call(v + 1);
            }
        }
    }
}

#[test]
fn batch_pipe_breaks_ring() {
    let mut sim = Sim::new();
    // One pipe side is the register boundary (both-pipe also cycles
    // in schedule order: readers-before-setters both ways).
    let a = sim.add_named("a", BatchNode::construct());
    let b = sim.add_named("b", BatchPipeNode::construct());
    bind(&mut a.borrow_mut().to_peer, &b, BatchPipeNode::put_ref());
    bind(&mut b.borrow_mut().to_peer, &a, BatchNode::put_ref());
    a.borrow_mut().batch.push(1);
    assert_ticks(&mut sim, 14);
}

// Guard-only ring: callee rdy guard reads own pending occupancy;
// peer once calls it; own once reads slot and calls peer. The guard
// is part of the combinational chain.
#[cl_component]
pub struct GuardNode {
    #[pending(vis = bypass)]
    pub slot: Pending<u64>,
    #[state(default = true)]
    pub open: bool,
    #[caller]
    pub to_peer: Caller<u64, ()>,
}
impl GuardNode { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl GuardNode {
    #[callee(vis = bypass, rdy = self.open && !self.slot.valid())]
    pub fn put(&mut self, v: u64) { self.slot.set(v); }
    #[once]
    pub fn step(&mut self) {
        if self.slot.valid() {
            let v = self.slot.consume();
            let _ = self.to_peer.try_call(v + 1);
        }
    }
}

#[test]
fn guard_occupancy_ring_rejected() {
    let mut sim = Sim::new();
    let a = sim.add_named("a", GuardNode::construct());
    let b = sim.add_named("b", GuardNode::construct());
    bind(&mut a.borrow_mut().to_peer, &b, GuardNode::put_ref());
    bind(&mut b.borrow_mut().to_peer, &a, GuardNode::put_ref());
    assert_cycle(&mut sim, &["GuardNode"]);
}

// rdy()-only ring: once never consumes payload, only checks peer
// ready (derived from peer slot occupancy) before calling.
#[cl_component]
pub struct RdyNode {
    #[pending(vis = bypass)]
    pub slot: Pending<u64>,
    #[caller]
    pub to_peer: Caller<u64, ()>,
}
impl RdyNode { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl RdyNode {
    #[callee(vis = bypass)]
    pub fn put(&mut self, v: u64) { self.slot.set(v); }
    #[once]
    pub fn step(&mut self) {
        if self.slot.valid() && self.to_peer.rdy() {
            let v = self.slot.consume();
            let _ = self.to_peer.try_call(v + 1);
        }
    }
}

#[test]
fn rdy_check_ring_rejected() {
    let mut sim = Sim::new();
    let a = sim.add_named("a", RdyNode::construct());
    let b = sim.add_named("b", RdyNode::construct());
    bind(&mut a.borrow_mut().to_peer, &b, RdyNode::put_ref());
    bind(&mut b.borrow_mut().to_peer, &a, RdyNode::put_ref());
    assert_cycle(&mut sim, &["RdyNode"]);
}

// Synchronous return-value ring: once calls peer get(), whose return
// depends on peer slot set by own put() from peer once.
#[cl_component]
pub struct RetNode {
    #[pending(vis = bypass)]
    pub slot: Pending<u64>,
    #[caller]
    pub put_peer: Caller<u64, ()>,
    #[caller]
    pub get_peer: Caller<(), u64>,
}
impl RetNode { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl RetNode {
    #[callee(vis = bypass)]
    pub fn put(&mut self, v: u64) { self.slot.set(v); }
    #[callee(vis = bypass)]
    pub fn get(&mut self) -> u64 {
        if self.slot.valid() { self.slot.consume() } else { 0 }
    }
    #[once]
    pub fn step(&mut self) {
        let v = self.get_peer.call(());
        if v > 0 {
            let _ = self.put_peer.try_call(v + 1);
        }
    }
}

#[test]
fn return_value_ring_program_order_elaborates() {
    let mut sim = Sim::new();
    let a = sim.add_named("a", RetNode::construct());
    let b = sim.add_named("b", RetNode::construct());
    bind(&mut a.borrow_mut().put_peer, &b, RetNode::put_ref());
    bind(&mut a.borrow_mut().get_peer, &b, RetNode::get_ref());
    bind(&mut b.borrow_mut().put_peer, &a, RetNode::put_ref());
    bind(&mut b.borrow_mut().get_peer, &a, RetNode::get_ref());
    // Callees make no calls, so a synchronous return cannot close a
    // combinational loop: each step reads the peer slot (old value)
    // before writing it, program order within the action. Slots are
    // the registers; both values advance once per tick.
    a.borrow_mut().slot.set(1);
    b.borrow_mut().slot.set(100);
    assert_ticks(&mut sim, 1);
    assert_eq!(a.borrow().slot.peek(), 2);
    assert_eq!(b.borrow().slot.peek(), 101);
}

// Two once actions, one component, bypass slots both ways.
#[cl_component]
pub struct TwoOnce {
    #[pending(vis = bypass)]
    pub x: Pending<u64>,
    #[pending(vis = bypass)]
    pub y: Pending<u64>,
}
impl TwoOnce { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl TwoOnce {
    #[once]
    pub fn x_to_y(&mut self) {
        if self.x.valid() {
            let v = self.x.consume();
            self.y.set(v + 1);
        }
    }
    #[once]
    pub fn y_to_x(&mut self) {
        if self.y.valid() {
            let v = self.y.consume();
            self.x.set(v + 1);
        }
    }
}

#[test]
fn two_once_bypass_cycle_rejected() {
    let mut sim = Sim::new();
    let _c = sim.add_named("c", TwoOnce::construct());
    assert_cycle(&mut sim, &["TwoOnce"]);
}

// Contract-caller ring: same bypass ring through #[cl_interface].
#[cl_interface]
pub trait PutIfc {
    #[callee(vis = bypass)]
    fn put(&mut self, v: u64);
}

#[cl_component]
pub struct ContractNode {
    #[pending(vis = bypass)]
    pub slot: Pending<u64>,
    #[caller]
    pub to_peer: ContractCaller<PutIfcPut>,
}
impl ContractNode { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl(implements = PutIfc)]
impl ContractNode {
    #[callee(vis = bypass)]
    pub fn put(&mut self, v: u64) { self.slot.set(v); }
    #[once]
    pub fn step(&mut self) {
        if self.slot.valid() {
            let v = self.slot.consume();
            let _ = self.to_peer.try_call(v + 1);
        }
    }
}

#[test]
fn contract_caller_bypass_ring_rejected() {
    let mut sim = Sim::new();
    let a = sim.add_named("a", ContractNode::construct());
    let b = sim.add_named("b", ContractNode::construct());
    bind_contract(&mut a.borrow_mut().to_peer, &b, ContractNode::put_ref());
    bind_contract(&mut b.borrow_mut().to_peer, &a, ContractNode::put_ref());
    assert_cycle(&mut sim, &["ContractNode"]);
}

// Latency boundary in a ring: resp -> once -> bypass callee -> once
// -> latency issue. Latency queue is the register; elaborates.
#[cl_component]
pub struct LatUnit {
    #[state(default = 0)]
    pub dummy: u64,
}
impl LatUnit { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl LatUnit {
    #[latency(2, pipelined)]
    pub fn inc(&self, v: u64) -> u64 { v + 1 }
}

#[cl_component]
pub struct LatNode {
    #[pending(vis = bypass)]
    pub slot: Pending<u64>,
    #[caller]
    pub lat: LatencyCaller<u64, u64>,
    #[state(default = 0)]
    pub seen: u64,
    #[next]
    pub seen_next: Next<u64>,
}
impl LatNode { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl LatNode {
    #[callee(vis = bypass)]
    pub fn put(&mut self, v: u64) { self.slot.set(v); }
    #[once]
    pub fn issue(&mut self) {
        if self.slot.valid() && self.lat.rdy() {
            let v = self.slot.consume();
            if v < 10 {
                self.lat.call(v);
            }
        }
    }
    #[once]
    pub fn collect(&mut self) {
        if self.lat.resp_valid() {
            let v = self.lat.resp();
            self.seen_next.set(v);
            self.slot.set(v);
        }
    }
}

#[test]
fn latency_boundary_breaks_ring() {
    let mut sim = Sim::new();
    let unit = sim.add_named("unit", LatUnit::construct());
    let node = sim.add_named("node", LatNode::construct());
    bind_latency(&mut node.borrow_mut().lat, &unit, LatUnit::inc_ref());
    node.borrow_mut().slot.set(1);
    assert_ticks(&mut sim, 30);
    assert!(node.borrow().seen >= 9, "seen={}", node.borrow().seen);
}

// Diamond reconvergence, no cycle: A -> B, A -> C, B -> D, C -> D.
// Bypass everywhere; must elaborate and deliver.
#[cl_component]
pub struct DiaSrc {
    #[pending(vis = bypass)]
    pub slot: Pending<u64>,
    #[caller]
    pub to_b: Caller<u64, ()>,
    #[caller]
    pub to_c: Caller<u64, ()>,
}
impl DiaSrc { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl DiaSrc {
    #[once]
    pub fn step(&mut self) {
        if self.slot.valid() {
            let v = self.slot.consume();
            let _ = self.to_b.try_call(v + 1);
            let _ = self.to_c.try_call(v + 2);
        }
    }
}

#[cl_component]
pub struct DiaMid {
    #[pending(vis = bypass)]
    pub slot: Pending<u64>,
    #[caller]
    pub to_d: Caller<u64, ()>,
}
impl DiaMid { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl DiaMid {
    #[callee(vis = bypass)]
    pub fn put(&mut self, v: u64) { self.slot.set(v); }
    #[once]
    pub fn step(&mut self) {
        if self.slot.valid() {
            let v = self.slot.consume();
            let _ = self.to_d.try_call(v * 10);
        }
    }
}

#[cl_component]
pub struct DiaSink {
    #[pending(vis = bypass)]
    pub in_b: Pending<u64>,
    #[pending(vis = bypass)]
    pub in_c: Pending<u64>,
    #[state(default = 0)]
    pub total: u64,
    #[next]
    pub total_next: Next<u64>,
}
impl DiaSink { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl DiaSink {
    #[callee(vis = bypass)]
    pub fn put_b(&mut self, v: u64) { self.in_b.set(v); }
    #[callee(vis = bypass)]
    pub fn put_c(&mut self, v: u64) { self.in_c.set(v); }
    #[once]
    pub fn step(&mut self) {
        if self.in_b.valid() && self.in_c.valid() {
            self.total_next.set(self.in_b.consume() + self.in_c.consume());
        }
    }
}

#[test]
fn diamond_bypass_no_loop_elaborates() {
    let mut sim = Sim::new();
    let a = sim.add_named("a", DiaSrc::construct());
    let b = sim.add_named("b", DiaMid::construct());
    let c = sim.add_named("c", DiaMid::construct());
    let d = sim.add_named("d", DiaSink::construct());
    bind(&mut a.borrow_mut().to_b, &b, DiaMid::put_ref());
    bind(&mut a.borrow_mut().to_c, &c, DiaMid::put_ref());
    bind(&mut b.borrow_mut().to_d, &d, DiaSink::put_b_ref());
    bind(&mut c.borrow_mut().to_d, &d, DiaSink::put_c_ref());
    a.borrow_mut().slot.set(1);
    assert_ticks(&mut sim, 4);
    assert_eq!(d.borrow().total, 50); // (1+1)*10 + (1+2)*10
}

// Mixed chain: bypass pending -> once -> next-peek -> caller ->
// batch push -> drain once -> caller back. Every link combinational.
#[cl_component]
pub struct MixA {
    #[pending(vis = bypass)]
    pub slot: Pending<u64>,
    #[state(default = 0)]
    pub val: u64,
    #[next]
    pub val_next: Next<u64>,
    #[caller]
    pub to_b: Caller<u64, ()>,
}
impl MixA { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl MixA {
    #[callee(vis = bypass)]
    pub fn put(&mut self, v: u64) { self.slot.set(v); }
    #[once]
    pub fn stage(&mut self) {
        if self.slot.valid() {
            self.val_next.set(self.slot.consume());
        }
    }
    #[once]
    pub fn forward(&mut self) {
        if self.val_next.valid() {
            let _ = self.to_b.try_call(self.val_next.peek() + 1);
        }
    }
}

#[test]
fn mixed_pending_next_batch_ring_rejected() {
    let mut sim = Sim::new();
    let a = sim.add_named("a", MixA::construct());
    let b = sim.add_named("b", BatchNode::construct());
    // BatchNode.to_peer -> MixA.put closes batch -> pending -> next
    // -> batch ring.
    bind(&mut a.borrow_mut().to_b, &b, BatchNode::put_ref());
    bind(&mut b.borrow_mut().to_peer, &a, MixA::put_ref());
    assert_cycle(&mut sim, &["MixA", "BatchNode"]);
}
