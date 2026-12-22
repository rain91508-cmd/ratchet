//! Clean synth component (SV P0): sized storage, Bits payload,
//! bounded loop, early return, div/mod sites for the cost report.
//! Driver must accept and print the ratchet-sv report.
use ratchet::{cl_component, cl_impl, Bits, Caller, Next, Pending};

#[derive(Clone, Copy)]
pub struct Pkt {
    pub addr: Bits<37>,
    pub data: u64,
}

#[cl_component(synth)]
pub struct Comp {
    #[state(default = 0)]
    pub val: u64,
    #[next]
    pub val_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<Pkt>,
    #[caller]
    pub send: Caller<u64, ()>,
}
impl Comp {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl Comp {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, p: Pkt) {
        self.req.set(p);
    }
    #[once]
    pub fn up(&mut self) {
        if !self.req.valid() {
            return;
        }
        let p = self.req.consume();
        let mut acc = self.val;
        let mut k = 0u32;
        while k < 4 {
            acc += p.data % 5;
            k += 1;
        }
        self.val_next.set(acc / 3);
        let _ = self.send.try_call(acc);
    }
}
