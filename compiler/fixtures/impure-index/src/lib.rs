use ratchet::{cl_component, cl_impl, Next};
use std::ops::Index;
use std::sync::atomic::{AtomicU64, Ordering};
static COUNTER: AtomicU64 = AtomicU64::new(0);
#[derive(Clone, Copy)]
pub struct Pkt { pub x: i64 }
impl Index<usize> for Pkt {
    type Output = i64;
    fn index(&self, _i: usize) -> &i64 {
        COUNTER.fetch_add(1, Ordering::SeqCst);
        &self.x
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
    pub fn up(&mut self) { self.val_next.set(self.cur[0]); }
}
