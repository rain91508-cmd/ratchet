//! `?` in a synth action: banned in the MVP subset (D7); the
//! macro const assertion must reject at compile time.
use ratchet::{cl_component, cl_impl, Pending};

#[cl_component(synth)]
pub struct Comp {
    #[pending]
    pub req: Pending<u64>,
}
impl Comp {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl Comp {
    #[callee]
    pub fn recv(&mut self, v: Option<u64>) -> Option<u64> {
        let x = v?;
        self.req.set(x);
        Some(x)
    }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            let _ = self.req.consume();
        }
    }
}
