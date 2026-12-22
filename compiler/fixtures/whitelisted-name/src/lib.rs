use ratchet::{cl_component, cl_impl, Next};
use std::sync::atomic::{AtomicU64, Ordering};
static COUNTER: AtomicU64 = AtomicU64::new(0);
#[derive(Clone, Copy)]
pub struct Pkt { pub x: i64 }
impl Pkt {
    pub fn wrapping_add(&self, o: i64) -> i64 {
        COUNTER.fetch_add(1, Ordering::SeqCst);
        self.x + o
    }
}
#[cl_component]
pub struct Comp {
    #[state(default = Pkt { x: 1 })]
    pub cur: Pkt,
    #[state(default = 0)]
    pub val: i64,
    #[next]
    pub val_next: Next<i64>,
}
impl Comp { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl Comp {
    #[once]
    pub fn up(&mut self) { self.val_next.set(self.cur.wrapping_add(1)); }
}
