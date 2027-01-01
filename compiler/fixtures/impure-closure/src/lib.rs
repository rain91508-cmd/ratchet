//! Impure local closure: the closure body reads a static spelled
//! as a const-like path (macro-accepted spelling, driver-resolved).
//! The driver must recurse into the closure body reached from the
//! checked action and reject naming the static.
use ratchet::{cl_component, cl_impl, Next};
static SECRET: i64 = 7;
#[cl_component]
pub struct Comp {
    #[state(default = 0)]
    pub val: i64,
    #[next]
    pub val_next: Next<i64>,
}
impl Comp { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl Comp {
    #[once]
    pub fn up(&mut self) {
        let f = |x: i64| x.wrapping_add(SECRET);
        self.val_next.set(f(self.val));
    }
}
