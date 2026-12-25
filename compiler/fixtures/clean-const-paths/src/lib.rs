//! Clean const-path model: multi-segment and associated const
//! paths in checked bodies and a #[cl_pure] helper. The macro
//! layer accepts const-like paths; the driver resolves them and
//! purity-checks their initializers. Must accept.
use ratchet::{cl_component, cl_impl, cl_pure, Bits, Next, Pending};
pub mod foo {
    pub const BAR: u64 = 0xF0;
    pub const TABLE: [u64; 2] = [0x0F, 0xF0];
    pub struct Cfg { pub mask: u64 }
    pub const CFG: Cfg = Cfg { mask: 0xFF };
}
pub mod config { pub const MAX: u64 = 0xFF; }
pub struct Foo<const N: usize>;
impl<const N: usize> Foo<N> { pub const MASK: u64 = (1u64 << 4) - 1; }
pub trait Mask { const MASK: u64; }
impl<const N: usize> Mask for Foo<N> { const MASK: u64 = 0x0F; }
#[cl_pure]
pub mod pure {
    pub fn masked(x: u64) -> u64 {
        x & crate::foo::BAR & crate::Foo::<8>::MASK & crate::foo::TABLE[1]
    }
    pub fn pi() -> f64 { std::f64::consts::PI }
}
#[cl_component]
pub struct Comp<const N: usize> {
    #[state(default = 0)] pub val: u64,
    #[next] pub val_next: Next<u64>,
    #[pending(vis = bypass)] pub req: Pending<u64>,
    #[state(default = Bits::<64>::ZERO)] pub acc: Bits<64>,
    #[next] pub acc_next: Next<Bits<64>>,
}
impl<const N: usize> Comp<N> {
    pub const MAX: u64 = 0xFF;
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl<const N: usize> Comp<N> {
    #[callee(vis = bypass)] pub fn recv(&mut self, v: u64) { self.req.set(v); }
    #[once] pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            let _pi = pure::pi();
            self.acc_next.set(Bits::<64>::ZERO); let _z = Bits::<N>::ZERO;
            self.val_next.set(
                pure::masked(v) & Self::MAX & crate::foo::BAR
                    & Foo::<N>::MASK & <Foo<N> as Mask>::MASK
                    & config::MAX & crate::foo::CFG.mask,
            );
        }
    }
}
