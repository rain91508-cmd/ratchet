// Clean temporaries must be accepted: accumulators, temporary
// structs, iterator chain over a fixed array, reference
// temporaries, value-capturing closure, Option/range state.
use ratchet::{cl_component, cl_impl, cl_pure, Caller, Next, Pending};
#[cl_pure]
pub mod pure {
    pub fn inc2(x: i64) -> i64 { x.wrapping_add(2) }
}
#[derive(Clone, Copy)]
pub struct Pkt { pub x: i64, pub tag: u8 }
// Local trait impl (macro-unchecked, driver-recursed): float abs is
// IEEE-defined and unsigned_abs is overflow-free; both must pass.
impl std::ops::Add for Pkt {
    type Output = Pkt;
    fn add(self, rhs: Pkt) -> Pkt {
        let f = (self.x as f64).abs() as i64;
        let u = self.x.unsigned_abs() as i64;
        Pkt { x: f.wrapping_add(u).wrapping_add(rhs.x), tag: self.tag }
    }
}
#[cl_component]
pub struct Comp {
    #[state(default = 0)]
    pub val: i64,
    #[next]
    pub val_next: Next<i64>,
    #[pending(vis = bypass)]
    pub req: Pending<Pkt>,
    #[caller]
    pub send: Caller<Pkt, ()>,
}
impl Comp { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl Comp {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, p: Pkt) { self.req.set(p); }
    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let p = self.req.consume();
            let table = [p.x, p.x + 1, p.x + 2, p.x + 3];
            let r = &table;
            let mut acc: i64 = 0;
            for i in 0..4 {
                acc = acc.wrapping_add(r[i]);
            }
            let chained: i64 = table.iter().map(|v| v.wrapping_mul(2)).fold(0i64, |acc, v| acc.wrapping_add(v));
            let tmp = Pkt { x: pure::inc2(acc + chained), tag: p.tag };
            let tmp = tmp + tmp;
            let opt = Some(tmp);
            let out = opt.unwrap_or(Pkt { x: 0, tag: 0 });
            self.val_next.set(out.x);
        }
    }
}
