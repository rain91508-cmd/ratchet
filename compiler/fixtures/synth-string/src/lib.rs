//! String storage in a synth component: the driver storage
//! walk must reject the heap-owning type by name (spec §1/§2
//! fixed-size storage; SV P0 subset).
use ratchet::{cl_component, cl_impl, Next};

#[cl_component(synth)]
pub struct Comp {
    #[state(default = 0)]
    pub total: u64,
    #[next]
    pub total_next: Next<u64>,
    pub name: String,
}
impl Comp {
    pub fn construct(name: String) -> Self {
        Self::cl_new(name)
    }
}
#[cl_impl]
impl Comp {
    #[once]
    pub fn up(&mut self) {
        self.total_next.set(self.total.wrapping_add(self.name.len() as u64));
    }
}
