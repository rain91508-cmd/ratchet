//! Negative control for cross-crate recognition: demo_program is
//! an ordinary foreign function with no #[cl_pure] descriptor
//! sibling. Reached through a macro-unchecked Clone impl (the
//! driver backstop path), it must reject as unmarked foreign.
use ratchet::{cl_component, cl_impl};
pub struct Cfg {
    pub v: u64,
}
impl Clone for Cfg {
    fn clone(&self) -> Self {
        let _prog = ratchet_stdlib::pipeline::demo_program();
        Cfg { v: self.v }
    }
}
#[cl_component]
pub struct ForeignUnmarked {
    #[state(default = 0)]
    pub acc: u64,
    pub cfg: Cfg,
}
impl ForeignUnmarked {
    pub fn construct() -> Self {
        Self::cl_new(Cfg { v: 1 })
    }
}
#[cl_impl]
impl ForeignUnmarked {
    #[callee]
    pub fn compute(&mut self) -> u64 {
        let c = self.cfg.clone();
        c.v.wrapping_add(self.acc)
    }
}
