//! Derived-`rdy` fixture (batch 5b): guard expression,
//! batch room check (two push sites), family lane check,
//! and a checked-helper set-write. The bench --verify gate
//! compares the frontend-compiled `__cl_RdyCL___cl_rdy_*`
//! functions against the derive-generated typed
//! `__cl_rdy_*` methods over slot/batch states.
use ratchet::{cl_component, cl_impl, cl_pure, Pending, PendingBatch};

#[cl_pure]
pub mod pure {
    use ratchet::Pending;

    pub fn set_slot(slot: &mut Pending<u32>, v: u32) {
        slot.set(v);
    }
}

#[cl_component]
pub struct RdyCL {
    #[pending]
    pub req: Pending<u32>,
    #[pending]
    pub lanes: [Pending<u32>; 3],
    #[pending]
    pub batch: PendingBatch<u32, 4>,
    #[pending]
    pub aux: Pending<u32>,
    #[state(default = 0)]
    pub count: u32,
}

#[cl_impl]
impl RdyCL {
    #[callee(rdy = self.count < 10, vis = bypass)]
    pub fn enq(&mut self, v: u32) {
        self.req.set(v);
    }

    #[callee]
    pub fn enq_batch(&mut self, v: u32) {
        self.batch.push(v);
        self.batch.push(v);
    }

    #[callee(family, vis = bypass)]
    pub fn enq_lane(&mut self, idx: usize, v: u32) {
        self.lanes[idx].set(v);
    }

    #[callee]
    pub fn enq_aux(&mut self, v: u32) {
        pure::set_slot(&mut self.aux, v);
    }

    #[once]
    pub fn drain(&mut self) {
        if self.req.valid() {
            let _ = self.req.consume();
        }
        if self.aux.valid() {
            let _ = self.aux.consume();
        }
    }
}
