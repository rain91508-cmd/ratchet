use ratchet::{cl_component, cl_impl, Next};
use std::cell::RefCell;
pub type Hidden = RefCell<u64>;
#[cl_component]
pub struct Comp {
    #[state(default = 0)]
    pub count: u64,
    #[next]
    pub count_next: Next<u64>,
    pub hidden: Hidden,
}
impl Comp { pub fn construct(hidden: Hidden) -> Self { Self::cl_new(hidden) } }
#[cl_impl]
impl Comp {
    #[once]
    pub fn up(&mut self) { self.count_next.set(self.count + 1); }
}
