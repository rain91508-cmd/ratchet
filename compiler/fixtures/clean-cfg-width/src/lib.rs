//! Clean cfg-width model for the driver (spec §1): plain config
//! fields lifted to const generic parameters from type position;
//! checked bodies read cfg only through the generated accessor.
use ratchet::{cl_component, cl_impl, Bits, Pending};

#[cl_component(synth)]
pub struct CfgReg {
    pub width: usize,
    pub depth: usize,
    #[pending(vis = bypass)]
    pub req: Pending<Bits<{ cfg.width }>>,
    #[state(default = Bits::ZERO)]
    pub data: Bits<{ cfg.width }>,
    #[state(default = [0u64; cfg.depth])]
    pub entries: [u64; cfg.depth],
}

impl<const WIDTH: usize, const DEPTH: usize> CfgReg<WIDTH, DEPTH> {
    pub fn construct(width: usize, depth: usize) -> Self {
        Self::cl_new(width, depth)
    }
}

#[cl_impl]
impl<const WIDTH: usize, const DEPTH: usize> CfgReg<WIDTH, DEPTH> {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: Bits<WIDTH>) {
        self.req.set(v);
    }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            if self.cfg_width().get() > 0 {
                self.data = v;
            }
        }
    }
}
