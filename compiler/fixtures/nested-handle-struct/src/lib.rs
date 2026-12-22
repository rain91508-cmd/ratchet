//! Subcomponent handle nested inside a plain struct field, read by
//! path in an action: neither the macro class assertion (field type
//! spells no handle) nor the elaboration probe (plain struct) sees
//! it, so the driver resolved-type place walk must reject it
//! (interface-only access, spec §3).
use ratchet::{cl_component, cl_impl, CompHandle, Next, Pending};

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
    #[callee]
    pub fn count(&self) -> u64 {
        self.n
    }
    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            self.n_next.set(v.wrapping_add(1));
        }
    }
}

pub struct Wrap {
    pub child: CompHandle<Child>,
}

#[cl_component]
pub struct Parent {
    pub wrap: Wrap,
    #[state(default = 0)]
    pub seen: u64,
    #[next]
    pub seen_next: Next<u64>,
}
impl Parent {
    pub fn construct(child: CompHandle<Child>) -> Self {
        Self::cl_new(Wrap { child })
    }
}
#[cl_impl]
impl Parent {
    #[once]
    pub fn up(&mut self) {
        let _h = self.wrap.child.clone();
        self.seen_next.set(1);
    }
}
