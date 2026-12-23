//! Match guard in a synth action: the macro synth scan const
//! assertion must reject at compile time by name (rewrite as a
//! nested if; SV P0 subset).
use ratchet::{cl_component, cl_impl, Next};

#[cl_component(synth)]
pub struct Comp {
    #[state(default = 0)]
    pub total: u64,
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
        let y = match self.total {
            0 => 1,
            n if n > 3 => 2,
            _ => 3,
        };
        self.total_next.set(y);
    }
}
