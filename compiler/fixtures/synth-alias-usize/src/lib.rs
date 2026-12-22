//! Alias-hidden usize storage in a synth component: macro scan
//! cannot see it, driver resolved-type walk must reject (D2).
use ratchet::{cl_component, cl_impl, Next};

pub type Width = usize;

#[cl_component(synth)]
pub struct Comp {
    #[state(default = 0)]
    pub ptr: Width,
    #[next]
    pub ptr_next: Next<Width>,
}
impl Comp {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl Comp {
    #[once]
    pub fn up(&mut self) {
        self.ptr_next.set(self.ptr + 1);
    }
}
