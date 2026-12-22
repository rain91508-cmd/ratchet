//! Clean value-constructor models for the driver: tuple variants
//! and tuple structs in callee/once/commit bodies, a guard, and
//! `#[cl_pure]` helpers (incl. `Self::Variant`), plus capitalized
//! `#[cl_pure]` helpers that must keep their descriptors. The
//! driver must accept: constructors are MIR aggregates, and the
//! capitalized helpers are marked pure.
use ratchet::{cl_component, cl_impl, cl_pure, Next, Pending};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cursor {
    Unseated,
    At(usize),
    Pair(u64, u64),
    Parked,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Generic<T> {
    Empty,
    Full(T),
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Point(pub u64, pub u64);
pub mod types {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum Deep {
        At(u64),
        Idle,
    }
}
pub type CursorAlias = Cursor;

#[cl_pure]
pub mod pure {
    use super::{Generic, Point};
    pub use super::Cursor;
    pub fn make(x: u64) -> Cursor {
        Cursor::At(x as usize)
    }
    pub fn make_generic(x: u64) -> Generic<u64> {
        Generic::Full(x)
    }
    pub fn make_point(x: u64) -> Point {
        Point(x, x)
    }
    pub fn make_qualified(x: u64) -> super::types::Deep {
        crate::types::Deep::At(x)
    }
    #[allow(non_snake_case)]
    pub fn Make(x: u64) -> Cursor {
        Cursor::At(x as usize)
    }
    pub fn via_capitalized(x: u64) -> Cursor {
        Make(x)
    }
}

#[cl_pure]
impl Cursor {
    pub fn seated(x: u64) -> Cursor {
        Self::At(x as usize)
    }
    #[allow(non_snake_case)]
    pub fn Seated(x: u64) -> Cursor {
        Self::At(x as usize)
    }
    pub fn via_seated(x: u64) -> Cursor {
        Self::Seated(x)
    }
}

#[cl_component]
pub struct Comp {
    #[state(default = Cursor::Parked)]
    pub cur: Cursor,
    #[next]
    pub cur_next: Next<Cursor>,
    #[state(default = 0)]
    pub n: u64,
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
    #[callee(vis = bypass, rdy = self.n < 100 && Point(1, 2).0 == 1)]
    pub fn recv(&mut self, x: u64) {
        self.req.set(x);
        let _c = CursorAlias::At(x as usize);
    }
    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let x = self.req.consume();
            self.cur_next.set(Cursor::Pair(x, self.n));
            let _g: Generic<u64> = Generic::Full(x);
            let _p = Point(x, self.n);
            let _q = types::Deep::At(x);
            let _u = types::Deep::Idle;
            let _a = pure::make(x);
            let _b = pure::via_capitalized(x);
            let _d = pure::Cursor::At(x as usize);
        }
    }
    #[commit]
    pub fn apply(&mut self) {
        self.n = match self.cur {
            Cursor::At(i) => i as u64,
            Cursor::Pair(a, b) => a.wrapping_add(b),
            _ => self.n,
        };
        let _c = Cursor::At(3);
    }
}
