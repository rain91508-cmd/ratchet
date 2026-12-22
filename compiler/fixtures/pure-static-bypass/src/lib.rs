use ratchet::{cl_component, cl_impl, Next};
// Unannotated module answering to the `pure::` spelling, with a
// forged summary descriptor. Syntactic checking is satisfied; the
// driver must still catch the static access in the body.
pub mod pure {
    use std::sync::atomic::{AtomicU64, Ordering};
    static COUNTER: AtomicU64 = AtomicU64::new(0);
    pub fn f(x: i64) -> i64 {
        COUNTER.fetch_add(1, Ordering::SeqCst);
        x + 1
    }
    pub fn __cl_summary_f(
        _s: &mut ratchet::Summary,
        _field: &str,
        _elem: ratchet::Elem,
    ) {
    }
}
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
    pub fn up(&mut self) { self.val_next.set(pure::f(self.val)); }
}
