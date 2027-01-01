//! Clean local closure calls: a closure capturing a local derived
//! from state, a closure capturing `self` state directly, and a
//! closure calling another local closure. The macro layer expands
//! the bodies at the call sites for summary derivation; the driver
//! must resolve the MIR `Fn::call` to the local closure defs,
//! recurse their bodies, and accept. Must accept.
use ratchet::{cl_component, cl_impl, Next, Pending};
#[cl_component]
pub struct Comp {
    #[state(default = 0)]
    pub val: i64,
    #[next]
    pub val_next: Next<i64>,
    #[pending(vis = bypass)]
    pub req: Pending<i64>,
}
impl Comp { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl Comp {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: i64) { self.req.set(v); }
    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            let base = self.val;
            let f = |x: i64| x.wrapping_add(base);
            let h = |x: i64| x.wrapping_add(self.val);
            let g = |x: i64| f(x).wrapping_add(1);
            let out = g(v);
            let out = h(out);
            self.val_next.set(out);
        }
    }
}
