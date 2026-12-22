//! Foreign-crate component (ratchet-stdlib SinkCL) nested inside a
//! plain struct field: its marker attribute is not in this crate's
//! HIR and the elaboration probe sees only the wrapper, so the
//! driver must detect it via its ClComponent impl and reject the
//! embedded instance (registration is explicit, spec §9), and the
//! action's direct read of its counter (interface-only, spec §3).
use ratchet::{cl_component, cl_impl, Next};
use ratchet_stdlib::SinkCL;

pub struct Wrap {
    pub child: SinkCL,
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
    pub fn construct() -> Self {
        Self::cl_new(Wrap { child: SinkCL::construct() })
    }
}
#[cl_impl]
impl Parent {
    #[once]
    pub fn up(&mut self) {
        self.seen_next.set(self.wrap.child.count);
    }
}
