//! Tier 2 ghost state with alias-hidden wiring storage: the
//! syntactic layer sees a plain alias name; the driver must
//! reject the resolved Caller type in ghost storage
//! (ghost state is formal-only history data).
use ratchet::{cl_component, cl_impl, Caller, Pending};

pub type Link = Caller<u8, ()>;

#[cl_component(synth)]
pub struct Counter {
    #[state(default = 0)]
    pub count: u32,
    #[pending(vis = bypass)]
    pub req: Pending<u8>,
    #[ghost(default = Caller::unbound())]
    pub hist: Link,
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
    }
}
