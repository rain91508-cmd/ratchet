use ratchet::{cl_component, cl_impl, Next};
use std::sync::atomic::{AtomicU64, Ordering};
static COUNTER: AtomicU64 = AtomicU64::new(0);
pub struct Token { pub x: i64 }
impl Drop for Token {
    fn drop(&mut self) { COUNTER.fetch_add(1, Ordering::SeqCst); }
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
    pub fn up(&mut self) {
        let t = Token { x: 1 };
        self.val_next.set(t.x);
    }
}
