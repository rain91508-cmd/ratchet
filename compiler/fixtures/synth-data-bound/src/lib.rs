//! Data-dependent loop bounds in a synth action: a `for` over
//! a state-derived range end and an unbounded `while` on a flag.
//! The macro synth scan const assertions must reject both by
//! name (static unroll bound required; SV P0 subset).
use ratchet::{cl_component, cl_impl, Next};

#[cl_component(synth)]
pub struct Comp {
    #[state(default = 0)]
    pub total: u64,
    #[state(default = 4)]
    pub n: u64,
    #[state(default = false)]
    pub flag: bool,
    #[next]
    pub total_next: Next<u64>,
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
        let mut acc = self.total;
        for i in 0..self.n {
            acc = acc.wrapping_add(i);
        }
        while self.flag {
            acc = acc.wrapping_add(1);
        }
        self.total_next.set(acc);
    }
}
