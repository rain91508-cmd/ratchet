//! Clean Tier 2 totality + axiom surface: a synth
//! component whose callee is `#[total]`, whose once action
//! is `#[never_panics]`, and whose blackbox-shaped callee
//! carries an `#[axiom]` contract. The driver must accept:
//! the markers are contract surface stripped by
//! `#[cl_impl]`, and every body is ordinary checked code.
//! (Discharge and axiom listing are formal-crate gates;
//! this fixture pins driver acceptance only.)
use ratchet::{cl_component, cl_impl, Pending};

#[cl_component(synth)]
pub struct Queue {
    #[state(default = 0)]
    pub count: u32,
    #[pending(vis = bypass)]
    pub req: Pending<u8>,
    #[pending]
    pub ffi_req: Pending<u8>,
}

impl Queue {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Queue {
    #[callee]
    #[total]
    #[requires(self.count < 4)]
    #[ensures(ok)]
    pub fn enq(&mut self, v: u8) {
        self.req.set(v);
        self.count += 1;
    }

    #[callee]
    #[axiom(name = "fixture_ffi_echo")]
    #[never_panics]
    #[requires(v < 100)]
    #[ensures(ok && ret == v)]
    pub fn ffi_echo(&mut self, v: u8) -> u8 {
        self.ffi_req.set(v);
        0
    }

    #[once]
    #[never_panics]
    pub fn drain(&mut self) {
        if self.req.valid() {
            self.req.consume();
        }
    }

    #[commit]
    #[total]
    pub fn up(&mut self) {
        if self.ffi_req.valid() {
            self.ffi_req.consume();
        }
    }
}
