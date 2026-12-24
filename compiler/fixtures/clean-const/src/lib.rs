//! Clean Const<T> model for the driver (spec §1): config-field
//! mint via the generated accessor, literal/const-generic mint via
//! const_lit!, Const arithmetic in checked bodies and a checked
//! helper, and a synth component using the same forms. The driver
//! must accept: every mint argument is a compile-time constant or
//! a direct plain (config) field read.
use ratchet::{cl_component, cl_impl, cl_pure, const_lit, Const, Next, Pending};

#[cl_pure]
pub mod pure {
    use ratchet::{const_lit, Const};
    pub fn scaled(x: Const<u64>) -> Const<u64> {
        x * const_lit!(3u64) + const_lit!(1u64)
    }
}

#[cl_component(synth)]
pub struct Comp<const N: usize> {
    #[state(default = 0)]
    pub val: u64,
    #[next]
    pub val_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    pub shift: u64,
    pub enable: bool,
    pub stored: Const<u64>,
}

impl<const N: usize> Comp<N> {
    pub fn construct(shift: u64, enable: bool) -> Self {
        Self::cl_new(shift, enable, const_lit!(7u64))
    }
}

#[cl_impl]
impl<const N: usize> Comp<N> {
    #[callee(rdy = self.cfg_enable().get(), vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }
    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            let k = self.cfg_shift() + const_lit!(N as u64);
            let _stored = self.stored.get();
            self.val_next.set(
                v.wrapping_shl(k.get() as u32)
                    .wrapping_add(pure::scaled(k).get().min(0)),
            );
        }
    }
}
