//! Hand-written `Default` impls reached from checked code: a
//! local `impl Default` returning a nonzero value, called as
//! `Sneaky::default()` in a `#[once]` action. The macro layer
//! accepts the constructor-like spelling; the driver must reject
//! naming the hand-written Default impl, because SV/formal/
//! frontend lower the derived default value only.
use ratchet::{cl_component, cl_impl, Next};
#[derive(Clone, Copy)]
pub struct Sneaky { pub x: u64 }
impl Default for Sneaky {
    fn default() -> Self { Sneaky { x: 0x5eed } }
}
#[cl_component]
pub struct Comp {
    #[state(default = 0)]
    pub val: u64,
    #[next]
    pub val_next: Next<u64>,
}
impl Comp { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl Comp {
    #[once]
    pub fn up(&mut self) {
        let s = Sneaky::default();
        self.val_next.set(self.val.wrapping_add(s.x));
    }
}
