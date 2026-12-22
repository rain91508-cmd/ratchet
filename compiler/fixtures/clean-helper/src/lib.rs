//! Clean checked-helper models for the driver: `&mut self.field`
//! helper calls from a callee (batch push, slot set), a `#[once]`
//! block (next set), and a `#[commit]` block (state bump). The
//! callee forms are the regression shape for a false rejection:
//! generated `__cl_rdy_*` code charges the helper descriptor into
//! a scratch `Summary` local, whose heap internals the temporaries
//! walk flagged as model temporaries. The once/commit forms
//! generate no rdy scratch and were always clean.
use ratchet::{cl_component, cl_impl, cl_pure, Next, Pending, PendingBatch};
#[cl_pure]
pub mod pure {
    use super::{Next, Pending, PendingBatch};
    pub fn push_one(batch: &mut PendingBatch<u64, 4>, v: u64) { batch.push(v); }
    pub fn set_one(slot: &mut Pending<u64>, v: u64) { slot.set(v); }
    pub fn set_next(n: &mut Next<u64>, v: u64) { n.set(v); }
    pub fn bump(s: &mut u64) { *s = s.wrapping_add(1); }
}
#[cl_component]
pub struct HelperBatch {
    #[pending(vis = bypass)]
    pub batch: PendingBatch<u64, 4>,
}
impl HelperBatch { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl HelperBatch {
    #[callee(vis = bypass)]
    pub fn push(&mut self, v: u64) { pure::push_one(&mut self.batch, v); }
    #[commit]
    pub fn apply(&mut self) { for _v in self.batch.drain() {} }
}
#[cl_component]
pub struct HelperSlot {
    #[pending(vis = bypass)]
    pub slot: Pending<u64>,
}
impl HelperSlot { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl HelperSlot {
    #[callee(vis = bypass)]
    pub fn put(&mut self, v: u64) { pure::set_one(&mut self.slot, v); }
    #[commit]
    pub fn apply(&mut self) { if self.slot.valid() { let _ = self.slot.consume(); } }
}
#[cl_component]
pub struct HelperNext {
    #[state(default = 0)]
    pub val: u64,
    #[next]
    pub val_next: Next<u64>,
}
impl HelperNext { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl HelperNext {
    #[once]
    pub fn up(&mut self) { pure::set_next(&mut self.val_next, 1); }
}
#[cl_component]
pub struct HelperState {
    #[state(default = 0)]
    pub val: u64,
}
impl HelperState { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl HelperState {
    #[commit]
    pub fn apply(&mut self) { pure::bump(&mut self.val); }
}
