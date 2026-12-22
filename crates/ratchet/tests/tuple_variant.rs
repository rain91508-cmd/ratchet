//! Tuple-variant / tuple-struct construction in checked bodies
//! (spec §2): payload enums are usable in either spelling —
//! `Cursor::At(idx)` like `Cursor::At { idx }` — in callee/once/
//! commit bodies, guards, and `#[cl_pure]` helpers. Payload
//! expressions are checked like struct-literal fields.

use ratchet::{bind, cl_component, cl_impl, cl_pure, Caller, Next, Pending, Sim};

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

#[cl_pure]
pub mod pure {
    use super::{Generic, Point};
    pub use super::Cursor;

    pub fn make(x: u64) -> Cursor {
        Cursor::At(x as usize)
    }
    pub fn make_pair(x: u64) -> Cursor {
        Cursor::Pair(x, x.wrapping_add(1))
    }
    pub fn make_generic(x: u64) -> Generic<u64> {
        Generic::Full(x)
    }
    pub fn make_point(x: u64) -> Point {
        Point(x, x.wrapping_add(2))
    }
    pub fn make_qualified(x: u64) -> super::types::Deep {
        super::types::Deep::At(x)
    }
    pub fn make_crate_qualified(x: u64) -> crate::types::Deep {
        crate::types::Deep::At(x)
    }
    // Capitalized sibling helper: known to the pure walker, so it
    // keeps its summary descriptor instead of reading as a
    // constructor.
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
    // Capitalized associated helper calling another capitalized
    // associated helper: the impl method list decides helper vs
    // variant.
    #[allow(non_snake_case)]
    pub fn Seated(x: u64) -> Cursor {
        Self::At(x as usize)
    }
    pub fn via_seated(x: u64) -> Cursor {
        Self::Seated(x)
    }
}

#[cl_component]
pub struct CursorComp {
    #[state(default = Cursor::Parked)]
    pub cur: Cursor,
    #[next]
    pub cur_next: Next<Cursor>,
    #[state(default = 0)]
    pub n: u64,
    #[next]
    pub n_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
}

impl CursorComp {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl CursorComp {
    // Guard carries a tuple-struct construction; callee body a
    // tuple variant and a qualified unit variant.
    #[callee(vis = bypass, rdy = self.n < 100 && Point(1, 2).0 == 1)]
    pub fn recv(&mut self, x: u64) {
        self.req.set(x);
        let _c = Cursor::At(x as usize);
        let _u = types::Deep::Idle;
    }

    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let x = self.req.consume();
            // Payload reads own state: charged like a struct field.
            self.cur_next.set(Cursor::Pair(x, self.n));
            self.n_next.set(x.wrapping_add(1));
            let _g: Generic<u64> = Generic::Full(x);
            let _p = Point(x, self.n);
            let _q = types::Deep::At(x);
            let _u = Cursor::Unseated;
            let _s = pure::Cursor::seated(x);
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

#[test]
fn tuple_variant_construction_simulates() {
    let run = |seed: Option<u64>| -> (Cursor, u64) {
        let mut sim = Sim::new();
        if let Some(s) = seed {
            sim.set_sched_seed(s);
        }
        let comp = sim.add(CursorComp::construct());
        let mut recv = Caller::unbound();
        bind(&mut recv, &comp, CursorComp::recv_ref());
        sim.declare_external(&recv);
        sim.elaborate().expect("elaborate");
        sim.tick_with(|| {
            assert!(recv.try_call(10).is_some());
        });
        // ONCE set cur_next = Pair(10, n=0), n_next = 11; both
        // auto-commit at the next tick's COMMIT, where apply()
        // reads the new cur (Pair) and sets n = 10 + 0.
        sim.tick();
        assert_eq!(comp.borrow().cur, Cursor::Pair(10, 0));
        sim.tick();
        let out = (comp.borrow().cur, comp.borrow().n);
        out
    };
    assert_eq!(run(None), (Cursor::Pair(10, 0), 10));
    assert_eq!(run(Some(42)), (Cursor::Pair(10, 0), 10));
}

#[test]
fn pure_constructors_and_capitalized_helpers() {
    assert_eq!(pure::make(3), Cursor::At(3));
    assert_eq!(pure::make_pair(3), Cursor::Pair(3, 4));
    assert_eq!(pure::make_generic(3), Generic::Full(3));
    assert_eq!(pure::make_point(3), Point(3, 5));
    assert_eq!(pure::make_qualified(3), types::Deep::At(3));
    assert_eq!(pure::make_crate_qualified(3), types::Deep::At(3));
    assert_eq!(pure::via_capitalized(3), Cursor::At(3));
    assert_eq!(Cursor::seated(3), Cursor::At(3));
    assert_eq!(Cursor::via_seated(3), Cursor::At(3));
}
