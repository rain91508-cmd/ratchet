// Syntactic layer accepts: Bag is a plain struct name, len() is
// whitelisted. The driver must reject the Vec inside the Bag
// temporary by walking its fields.
use ratchet::{cl_component, cl_impl, Next};
pub struct Bag { pub items: Vec<u64> }
#[cl_component]
pub struct Comp {
    #[state(default = 0)]
    pub val: u64,
    #[next]
    pub val_next: Next<u64>,
}
impl Comp { pub fn construct() -> Self { Self::cl_new() } }
#[cl_impl]
impl Comp {
    #[callee]
    pub fn recv(&mut self, bag: Bag) {
        let b = bag;
        self.val_next.set(b.items.len() as u64);
    }
    #[once]
    pub fn up(&mut self) { self.val_next.set(self.val + 1); }
}
