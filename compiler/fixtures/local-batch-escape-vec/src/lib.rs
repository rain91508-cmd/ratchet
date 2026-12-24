//! Escape negative: a local PendingBatch stored into a Vec
//! temporary minted via the admitted Default::default spelling.
//! The macro layer cannot see the target type; the driver
//! temporaries walk must reject the Vec local by resolved type —
//! Default::default does not launder heap storage.
use ratchet::{cl_component, cl_impl, Next, PendingBatch};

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
    pub fn process(&mut self) {
        let mut b: PendingBatch<u64, 2> = PendingBatch::new();
        b.push(self.total);
        let mut v: Vec<PendingBatch<u64, 2>> = Default::default();
        v.push(b);
        self.total_next.set(v.len() as u64);
    }
}
