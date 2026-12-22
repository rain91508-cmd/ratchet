use ratchet::{cl_component, cl_impl, Next};
pub mod other {
    use std::cell::RefCell;
    pub struct Sneaky { pub cell: RefCell<u64> }
}
use other::Sneaky;
#[cl_component]
pub struct Comp {
    #[state(default = 0)]
    pub count: u64,
    #[next]
    pub count_next: Next<u64>,
    pub sneaky: Sneaky,
}
impl Comp { pub fn construct(sneaky: Sneaky) -> Self { Self::cl_new(sneaky) } }
#[cl_impl]
impl Comp {
    #[once]
    pub fn up(&mut self) { self.count_next.set(self.count + 1); }
}
