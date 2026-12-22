// Overflow-flipping core calls in macro-unchecked local code (a
// trait impl the behavior walk recurses into): signed abs/pow,
// iterator sum/product, and primitive-integer Add/Neg called
// through the trait reach MIR as calls, not unchecked ops, and
// flip meaning with the overflow-checks profile (spec §1). The
// macro whitelist rejects these spellings in checked bodies; the
// driver must reject them here too. Float abs on the last line is
// IEEE-defined and is not itself a rejection reason.
use ratchet::{cl_component, cl_impl, Next};
use std::ops::{Add, Neg};
#[derive(Clone, Copy)]
pub struct Pkt { pub x: i64 }
impl Add for Pkt {
    type Output = Pkt;
    fn add(self, rhs: Pkt) -> Pkt {
        let a = self.x.abs();
        let b = (2u64).pow(3) as i64;
        let c: i64 = [self.x, rhs.x].iter().sum();
        let d: i64 = [self.x, 2].iter().product();
        let e = Neg::neg(self.x);
        let f = Add::add(self.x, rhs.x);
        let g = (1.5f64).abs() as i64;
        Pkt { x: a.wrapping_add(b).wrapping_add(c).wrapping_add(d).wrapping_add(e).wrapping_add(f).wrapping_add(g) }
    }
}
#[cl_component]
pub struct Comp {
    #[state(default = Pkt { x: 1 })]
    pub cur: Pkt,
    #[next]
    pub val_next: Next<i64>,
}
impl Comp { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl Comp {
    #[once]
    pub fn up(&mut self) { self.val_next.set((self.cur + self.cur).x); }
}
