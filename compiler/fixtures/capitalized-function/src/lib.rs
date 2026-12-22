//! Capitalized-function laundering attempt: the macro layer
//! exempts `Cursor::Decode(x)` / `At(x)` as value constructors by
//! spelling, but both resolve to functions (one impure, one
//! pure-looking), not constructors. The driver must reject: a
//! capitalized call target that is not a marked `#[cl_pure]`
//! helper and does not resolve to a constructor.
use ratchet::{cl_component, cl_impl, Next, Pending};
use std::sync::atomic::{AtomicU64, Ordering};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cursor {
    At(usize),
    Parked,
}

pub static COUNTER: AtomicU64 = AtomicU64::new(0);

impl Cursor {
    #[allow(non_snake_case)]
    pub fn Decode(x: u64) -> Cursor {
        COUNTER.fetch_add(1, Ordering::SeqCst);
        Cursor::At(x as usize)
    }
}

#[allow(non_snake_case)]
pub fn At(x: u64) -> Cursor {
    // Pure-looking: rejected by resolved kind, not by body content.
    Cursor::At(x as usize)
}

#[cl_component]
pub struct Comp {
    #[state(default = Cursor::Parked)]
    pub cur: Cursor,
    #[next]
    pub cur_next: Next<Cursor>,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
}
impl Comp {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl Comp {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, x: u64) {
        self.req.set(x);
    }
    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let x = self.req.consume();
            self.cur_next.set(Cursor::Decode(x));
            let _a = At(x);
        }
    }
}
