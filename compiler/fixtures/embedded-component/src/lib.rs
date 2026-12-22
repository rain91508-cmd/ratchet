//! A component nested inside a plain struct field: elaboration
//! dispatch sees only the wrapper, so the driver storage walk must
//! reject it — the embedded instance would never tick.
use ratchet::{cl_component, cl_impl, Next, Pending};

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
}

pub struct Wrapper {
    pub child: Child,
}

#[cl_component]
pub struct Parent {
    pub wrap: Wrapper,
    #[state(default = 0)]
    pub seen: u64,
}
impl Parent {
    pub fn construct() -> Self {
        Self::cl_new(Wrapper { child: Child::construct() })
    }
}
#[cl_impl]
impl Parent {
    #[once]
    pub fn up(&mut self) {}
}
