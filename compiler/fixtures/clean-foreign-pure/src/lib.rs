//! Cross-crate #[cl_pure] recognition: helpers defined in
//! ratchet-stdlib (a dependency crate, so their ratchet_cl::pure
//! tool attribute is not in this crate metadata) called from a
//! callee and a commit block. The driver recognizes them by the
//! macro-emitted sibling summary descriptor.
use ratchet::{cl_component, cl_impl, Bits, Pending};
use ratchet_stdlib::helpers::pure;
#[cl_component]
pub struct ForeignPure {
    #[state(default = 0)]
    pub acc: u64,
    #[pending(vis = bypass)]
    pub req: Pending<u32>,
}
impl ForeignPure { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl ForeignPure {
    #[callee]
    pub fn compute(&mut self, x: Bits<8>) -> u32 {
        let n = pure::pop_count(x);
        self.req.set(n);
        n
    }
    #[commit]
    pub fn apply(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            self.acc = self.acc.wrapping_add(v as u64);
        }
    }
}
