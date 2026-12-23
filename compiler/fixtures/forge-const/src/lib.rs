//! Forge attempt for the driver (spec §1 Const<T>): minting a
//! Const<T> from a runtime value inside a macro-unchecked Clone
//! impl, reached from a checked body through the whitelisted
//! `.clone()` spelling. The macro layer cannot see the impl body;
//! the driver recurses into it and must reject the mint by name:
//! its argument is neither a compile-time constant nor a direct
//! plain (config) field read.
use ratchet::{cl_component, cl_impl, Const, Next};

#[derive(Copy)]
pub struct Pkt {
    pub x: u64,
}

impl Clone for Pkt {
    fn clone(&self) -> Pkt {
        // Forge: a runtime payload value dressed as an
        // elaboration constant.
        let forged: Const<u64> = Const::__cl_mint(self.x);
        Pkt { x: forged.get() }
    }
}

#[cl_component]
pub struct Comp {
    #[state(default = Pkt { x: 1 })]
    pub cur: Pkt,
    #[state(default = 0)]
    pub val: u64,
    #[next]
    pub val_next: Next<u64>,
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
        self.val_next.set(self.cur.clone().x);
    }
}
