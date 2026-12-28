//! Fault-code collision fixture: three actions with
//! distinct assert messages. Under
//! RATCHET_FRONTEND_FAULT_COLLISION_TEST=1 every unsalted
//! dynamic fault code is forced to 1_000_000; emit must
//! auto-salt the colliding entries (all but the first
//! fault identity) instead of failing, and each fault
//! must still panic with its exact message.
use ratchet::{cl_component, cl_impl, Pending};

#[cl_component]
pub struct FaultCL {
    #[pending]
    pub req: Pending<u32>,
    #[state(default = 0)]
    pub result: u32,
}

impl FaultCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl FaultCL {
    #[callee]
    pub fn alpha(&mut self, x: u32) -> u32 {
        assert!(x > 0, "fault alpha");
        x
    }

    #[callee]
    pub fn beta(&mut self, x: u32) -> u32 {
        assert!(x > 0, "fault beta");
        x
    }

    #[callee]
    pub fn gamma(&mut self, x: u32) -> u32 {
        assert!(x > 0, "fault gamma");
        x
    }
}
