use ratchet::{cl_component, cl_impl, cl_pure, Bits, Caller, Next, Pending};
#[cl_pure]
pub mod pure {
    pub fn inc2(x: i64) -> i64 { x.wrapping_add(2) }
}
#[derive(Clone, Copy)]
pub struct Pkt { pub x: i64, pub addr: Bits<37> }
#[cl_component]
pub struct Comp {
    #[state(default = 0)]
    pub val: i64,
    #[next]
    pub val_next: Next<i64>,
    #[state(default = Bits::<37>::ZERO)]
    pub acc: Bits<37>,
    #[next]
    pub acc_next: Next<Bits<37>>,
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
            self.val_next.set(pure::inc2(p.x));
            let lo: Bits<20> = p.addr.slice::<20>(0);
            let hi: Bits<17> = p.addr.slice::<17>(20);
            let rejoined: Bits<37> = hi.concat(lo);
            let mut next_acc = self.acc + rejoined;
            next_acc.set(36, hi.get(16));
            self.acc_next.set(next_acc);
        }
    }
}
