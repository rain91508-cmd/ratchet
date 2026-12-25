//! Impure const paths: a static spelled as a const path, and
//! const/associated-const initializers laundering a static
//! reference. Macro accepts the const-like spellings; the driver
//! must reject by name (static / impure const initializer).
use ratchet::{cl_component, cl_impl, Next, Pending};
static SECRET: u64 = 0xF0;
pub mod foo {
    pub static BAR: u64 = 0xF0;
    pub const REF: &u64 = &super::SECRET;
}
pub struct Foo<const N: usize>;
impl<const N: usize> Foo<N> { pub const REF: &u64 = &SECRET; }
#[cl_component]
pub struct Comp<const N: usize> {
    #[state(default = 0)] pub val: u64,
    #[next] pub val_next: Next<u64>,
    #[pending(vis = bypass)] pub req: Pending<u64>,
}
impl<const N: usize> Comp<N> { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl<const N: usize> Comp<N> {
    #[callee(vis = bypass)] pub fn recv(&mut self, v: u64) { self.req.set(v); }
    #[once] pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            let r = crate::foo::REF;
            let g = Foo::<N>::REF;
            self.val_next.set(v & crate::foo::BAR & *r & *g);
        }
    }
}
