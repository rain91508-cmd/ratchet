//! Cfg-width specialization example (spec §1): a register file
//! whose entry width and depth are plain config fields used in
//! type position. The derive lifts `cfg.width`/`cfg.depth` to
//! const generic parameters `WIDTH`/`DEPTH`; each cfg pair is a
//! distinct monomorphized specialization, dispatched over a
//! declared set with `ratchet::specialize!` at construct.
//!
//! E-class (registered ready): write commits, read is a query
//! callee over committed state. Authored for Ratchet; dual
//! MIT OR Apache-2.0.

use ratchet::{cl_component, cl_impl, Bits, Pending};

#[cl_component(synth)]
pub struct CfgRegFileCL {
    /// Entry width in bits (1..=512), lifted to `WIDTH`.
    pub width: usize,
    /// Entry count, lifted to `DEPTH`.
    pub depth: usize,
    #[pending(vis = bypass)]
    pub wr: Pending<(u64, Bits<{ cfg.width }>)>,
    #[state(default = [Bits::ZERO; cfg.depth])]
    pub entries: [Bits<{ cfg.width }>; cfg.depth],
}

impl<const WIDTH: usize, const DEPTH: usize> CfgRegFileCL<WIDTH, DEPTH> {
    pub fn construct(width: usize, depth: usize) -> Self {
        Self::cl_new(width, depth)
    }
}

#[cl_impl]
impl<const WIDTH: usize, const DEPTH: usize> CfgRegFileCL<WIDTH, DEPTH> {
    #[callee(vis = bypass)]
    pub fn write(&mut self, idx: u64, v: Bits<WIDTH>) {
        self.wr.set((idx, v));
    }

    #[callee(vis = bypass)]
    pub fn read(&mut self, idx: u64) -> Bits<WIDTH> {
        self.entries[(idx as usize) % DEPTH]
    }

    #[commit]
    pub fn up(&mut self) {
        if self.wr.valid() {
            let (idx, v) = self.wr.consume();
            self.entries[(idx as usize) % DEPTH] = v;
        }
    }
}
