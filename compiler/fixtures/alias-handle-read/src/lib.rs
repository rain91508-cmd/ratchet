//! Alias-hidden subcomponent handle read in an action: the macro
//! layer cannot classify `ChildHandle`, so the driver resolved-type
//! place walk must reject it (interface-only access, spec §3).
//! Elaboration also rejects this form via the registration probe.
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

pub type ChildHandle = CompHandle<Child>;

#[cl_component]
pub struct Parent {
    pub child: ChildHandle,
    #[state(default = 0)]
    pub seen: u64,
    #[next]
    pub seen_next: Next<u64>,
}
impl Parent {
    pub fn construct(child: ChildHandle) -> Self {
        Self::cl_new(child)
    }
}
#[cl_impl]
impl Parent {
    #[once]
    pub fn up(&mut self) {
        let _h = self.child.clone();
        self.seen_next.set(1);
    }
}
