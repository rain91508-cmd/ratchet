// Syntactic layer accepts: `Hidden` is a plain-looking type name and
// clone() is whitelisted. The driver must reject the RefCell
// temporary (arg local + clone local) by resolved type.
use ratchet::{cl_component, cl_impl, Next};
use std::cell::RefCell;
pub type Hidden = RefCell<u64>;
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
    #[callee]
    pub fn recv(&mut self, h: Hidden) {
        let _h2 = h.clone();
        self.val_next.set(self.val + 1);
    }
    #[once]
    pub fn up(&mut self) { self.val_next.set(self.val + 1); }
}
