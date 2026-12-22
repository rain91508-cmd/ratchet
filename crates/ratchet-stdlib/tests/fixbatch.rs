//! Fix-batch tests (2026-12-21 rulings): array `Next` auto-commit
//! (§1), helper purity path shape (§2), per-interface testbench
//! pseudo-actions (§9). Compile-fail cases live as macro-error unit
//! tests in crates/ratchet-macros (the lightest mechanism that fits).

use ratchet::{bind, Caller, Next, Pending, Sim};
use ratchet_stdlib::{BypassQueueCL, IncrStage};

// ---- §1: array Next auto-commit ----

#[ratchet::cl_component]
pub struct RegFileStage {
    #[ratchet::state(default = [0; 4])]
    pub regs: [i64; 4],
    #[ratchet::next]
    pub regs_next: Next<[i64; 4]>,
    #[ratchet::pending(vis = bypass)]
    pub req: Pending<i64>,
}

impl RegFileStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[ratchet::cl_impl]
impl RegFileStage {
    #[callee(vis = bypass)]
    pub fn write(&mut self, v: i64) {
        self.req.set(v);
    }

    #[once]
    pub fn up_write(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            let mut nr = self.regs;
            nr[1] = v;
            nr[2] = v * 2;
            self.regs_next.set(nr);
        }
    }
}

#[test]
fn array_next_auto_commit_works() {
    let mut sim = Sim::new();
    let stage = sim.add(RegFileStage::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &stage, RegFileStage::write_ref());
    sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| assert!(prod.try_call(21).is_some()));
    // regs_next written in ONCE; auto-commit lands at next COMMIT.
    assert_eq!(stage.borrow().regs, [0, 0, 0, 0]);
    sim.tick();
    assert_eq!(stage.borrow().regs, [0, 21, 42, 0]);
}

// ---- §2: pure:: helper accepted and used by a model ----

#[ratchet::cl_pure]
pub mod pure {
    use ratchet::{Next, Pending};

    // Associated functions from a #[cl_pure]-checked impl (audit fix
    // A(a)), re-exported so CL bodies spell them `pure::Token::decode`.
    pub use super::Token;

    pub fn inc2(x: u64) -> u64 {
        double(x) + 2
    }
    fn double(x: u64) -> u64 {
        x * 2
    }

    /// §2 single-field form: exactly one `&mut` parameter; the set
    /// through it is derived from this checked body and charged to
    /// the calling action for the named field.
    pub fn accumulate(out: &mut Next<u64>, base: u64, v: u64) {
        out.set(base + v);
    }

    /// Payload-writes the slot through its `&mut` parameter.
    pub fn bump(slot: &mut Pending<u64>) {
        *slot.peek_mut() += 1;
    }
}

/// Message type whose impl is checked standalone with `#[cl_pure]`
/// (audit fix A(a): associated functions only from checked impls).
pub struct Token(pub u64);

#[ratchet::cl_pure]
impl Token {
    pub fn decode(x: u64) -> u64 {
        x * 2 + 1
    }
}

#[ratchet::cl_component]
pub struct PureStage {
    #[ratchet::state(default = 0)]
    pub val: u64,
    #[ratchet::next]
    pub val_next: Next<u64>,
    #[ratchet::pending(vis = bypass)]
    pub req: Pending<u64>,
}

impl PureStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[ratchet::cl_impl]
impl PureStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, msg: u64) {
        self.req.set(msg);
    }

    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            self.val_next.set(pure::inc2(v));
        }
    }
}

#[test]
fn pure_helper_accepted_and_used() {
    let mut sim = Sim::new();
    let stage = sim.add(PureStage::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &stage, PureStage::recv_ref());
    sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| assert!(prod.try_call(10).is_some()));
    sim.tick();
    assert_eq!(stage.borrow().val, 22);
}

// ---- §9: hierarchy driven at both ends in one tick ----
//
// Testbench sends into IncrStage and dequeues from the downstream
// BypassQueue in the same cycle. With the old union pseudo-action this
// cycled the DAG (testbench -> up_process -> up_send -> testbench) and
// was rejected; per-interface pseudo-actions order send-part ->
// up_process -> up_send -> deq-part and the incremented value is
// dequeued in the very cycle it was sent (bypass classes throughout).

#[test]
fn both_ends_driven_hierarchy_one_tick() {
    let mut sim = Sim::new();
    let stage = sim.add(IncrStage::construct());
    let queue = sim.add(BypassQueueCL::<u64, 4>::construct());
    bind(&mut stage.borrow_mut().send, &queue, BypassQueueCL::enq_ref());
    let mut prod = Caller::unbound();
    bind(&mut prod, &stage, IncrStage::recv_req_ref());
    let mut deq = Caller::unbound();
    bind(&mut deq, &queue, BypassQueueCL::deq_ref());
    let prod_id = sim.declare_external(&prod);
    let deq_id = sim.declare_external(&deq);
    sim.elaborate()
        .expect("both-ends hierarchy must elaborate (per-interface pseudo-actions)");
    println!("schedule:\n{}", sim.schedule_listing());

    let mut received: Vec<u64> = Vec::new();
    for v in [10u64, 20, 30] {
        let mut send = || assert!(prod.try_call(v).is_some(), "send {v} accepted");
        let mut recv = || {
            if let Some(x) = deq.try_call(()) {
                received.push(x);
            }
        };
        sim.tick_parts(&mut [(prod_id, &mut send), (deq_id, &mut recv)]);
    }
    assert_eq!(received, vec![11, 21, 31]);
}

// ---- §2 audit fix A(a): checked associated fn + &mut single-field ----

#[ratchet::cl_component]
pub struct AccumStage {
    #[ratchet::state(default = 0)]
    pub val: u64,
    #[ratchet::next]
    pub val_next: Next<u64>,
    #[ratchet::pending(vis = bypass)]
    pub req: Pending<u64>,
}

impl AccumStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[ratchet::cl_impl]
impl AccumStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, msg: u64) {
        self.req.set(msg);
    }

    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            let d = pure::Token::decode(v);
            pure::accumulate(&mut self.val_next, self.val, d);
        }
    }
}

#[test]
fn pure_assoc_decode_and_mut_helper_used() {
    let mut sim = Sim::new();
    let stage = sim.add(AccumStage::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &stage, AccumStage::recv_ref());
    sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    // decode(10) = 21; val_next = 0 + 21, auto-commits next COMMIT.
    sim.tick_with(|| assert!(prod.try_call(10).is_some()));
    sim.tick();
    assert_eq!(stage.borrow().val, 21);
    // decode(4) = 9; val = 21 + 9 = 30.
    sim.tick_with(|| assert!(prod.try_call(4).is_some()));
    sim.tick();
    assert_eq!(stage.borrow().val, 30);
}

// The charged helper summary is real: `pure::bump(&mut self.req)`
// payload-writes req, so against another block's peek of req with no
// witness the ordering is ambiguous and elaboration must reject it.
// If the helper's effect were invisible (the pre-A(a) hole), this
// model would elaborate silently.
#[ratchet::cl_component]
pub struct BumpStage {
    #[ratchet::state(default = 0)]
    pub val: u64,
    #[ratchet::next]
    pub val_next: Next<u64>,
    #[ratchet::pending(vis = bypass)]
    pub req: Pending<u64>,
}

impl BumpStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[ratchet::cl_impl]
impl BumpStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, msg: u64) {
        self.req.set(msg);
    }

    #[once]
    pub fn up_bump(&mut self) {
        if self.req.valid() {
            pure::bump(&mut self.req);
        }
    }

    #[once]
    pub fn up_read(&mut self) {
        if self.req.valid() {
            let v = self.req.peek();
            self.val_next.set(v);
        }
    }
}

#[test]
fn helper_payload_write_vs_peek_ambiguity_rejected() {
    let mut sim = Sim::new();
    let stage = sim.add(BumpStage::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &stage, BumpStage::recv_ref());
    sim.declare_external(&prod);
    let e = sim.elaborate().expect_err("must reject ambiguity");
    let msg = e.to_string();
    assert!(msg.contains("ambiguous ordering"), "{msg}");
    assert!(msg.contains("payload-write"), "{msg}");
    assert!(msg.contains("peek"), "{msg}");
}

#[test]
fn helper_payload_write_witnessed_orders_and_simulates() {
    // Same model with the designer's stated order: bump before read,
    // so the read sees the payload-written value.
    let mut sim = Sim::new();
    let stage = sim.add(BumpStage::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &stage, BumpStage::recv_ref());
    sim.declare_external(&prod);
    sim.order_before(stage.id(), "up_bump", stage.id(), "up_read");
    sim.elaborate().expect("witnessed model elaborates");
    sim.tick_with(|| assert!(prod.try_call(10).is_some()));
    sim.tick();
    assert_eq!(stage.borrow().val, 11);
}

// ---- fully-enforced purity: whitelisted methods + checked closures ----

#[ratchet::cl_component]
pub struct WhitelistStage {
    #[ratchet::state(default = 0)]
    pub val: u64,
    #[ratchet::next]
    pub val_next: Next<u64>,
    #[ratchet::pending(vis = bypass)]
    pub req: Pending<u64>,
}

impl WhitelistStage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[ratchet::cl_impl]
impl WhitelistStage {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, msg: u64) {
        self.req.set(msg);
    }

    #[once]
    pub fn up_compute(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            let a = v.wrapping_add(1).min(100).max(0);
            let b: u64 = (0..3).map(|i| i + a).fold(0u64, |acc, v| acc + v);
            let c = Some(b).unwrap_or(0);
            let mut local = [a, b, c, a];
            local.reverse();
            assert!(local.len() == 4);
            self.val_next.set(c + local.len() as u64);
        }
    }
}

#[test]
fn whitelisted_methods_and_checked_closure_usable() {
    let mut sim = Sim::new();
    let stage = sim.add(WhitelistStage::construct());
    let mut prod = Caller::unbound();
    bind(&mut prod, &stage, WhitelistStage::recv_ref());
    sim.declare_external(&prod);
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| assert!(prod.try_call(10).is_some()));
    sim.tick();
    // a = 11, b = 11+12+13 = 36, c = 36, + len 4 = 40.
    assert_eq!(stage.borrow().val, 40);
}
