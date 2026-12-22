// vec! itself is macro-rejected; this Vec arrives via a checked
// helper's collect(), so only the driver's local-type walk can
// reject the heap temporary.
use ratchet::{cl_component, cl_impl, cl_pure, Next};
#[cl_pure]
pub mod pure {
    pub fn make() -> Vec<u64> { (0..3).collect() }
}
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
    #[once]
    pub fn up(&mut self) {
        let v = pure::make();
        self.val_next.set(v.len() as u64);
    }
}
