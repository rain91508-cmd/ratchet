//! Clean Tier 2 ghost state: a synth component with a
//! `#[ghost]` history field updated only through
//! `ghost!(..)`. The driver must accept: ghost storage is
//! plain data, excluded from the synth subset walk, and the
//! update is ordinary checked code.
use ratchet::{cl_component, cl_impl, ghost, Pending};

#[cl_component(synth)]
pub struct Counter {
    #[state(default = 0)]
    pub count: u32,
    #[pending(vis = bypass)]
    pub req: Pending<u8>,
    #[ghost(default = 0)]
    pub hist: i64,
}

impl Counter {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Counter {
    #[callee]
    pub fn inc(&mut self, v: u8) {
        self.req.set(v);
        ghost!(self.hist += 1);
    }

    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            self.req.consume();
            self.count += 1;
        }
    }
}
