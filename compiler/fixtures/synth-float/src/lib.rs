//! Float hidden in a payload struct of a synth component: driver
//! resolved-type walk must reject (MVP float exclusion).
use ratchet::{cl_component, cl_impl, Pending};

#[derive(Clone, Copy)]
pub struct Pkt {
    pub x: u64,
    pub gain: f64,
}

#[cl_component(synth)]
pub struct Comp {
    #[pending]
    pub req: Pending<Pkt>,
}
impl Comp {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl Comp {
    #[callee]
    pub fn recv(&mut self, p: Pkt) {
        self.req.set(p);
    }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            let _ = self.req.consume();
        }
    }
}
