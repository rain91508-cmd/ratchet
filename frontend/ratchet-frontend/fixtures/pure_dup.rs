//! Pure-helper duplicate-name fixture: two modules define
//! `Req` (Nova `cl::types::TranslateReq` vs
//! `cl::dtlb_probe::TranslateReq`), and a `#[cl_pure]`
//! module imports one of them. Helper signatures must
//! resolve in the pure module's name map (parent overlaid
//! with its own imports, as codegen bodies already did);
//! without it `Req` resolved to an opaque type and every
//! field access in `eff`/`build` fell back
//! ("field access on non-struct op_Req"). Helper objects
//! must exist (compiled, not fallback bodies).
use ratchet::{cl_component, cl_impl};

pub mod a {
    use ratchet::ClTrace;

    #[derive(Clone, Copy, ClTrace)]
    pub struct Req {
        pub tag: usize,
        pub cur_priv: u8,
        pub mprv: bool,
        pub mpp: u8,
    }

    pub const REQ_EMPTY: Req = Req {
        tag: 0,
        cur_priv: 1,
        mprv: false,
        mpp: 0,
    };
}

pub mod b {
    use ratchet::ClTrace;

    #[derive(Clone, Copy, ClTrace)]
    pub struct Req {
        pub other: u64,
        pub wide: u64,
    }
}

#[ratchet::cl_pure]
pub mod pure {
    use super::a::{Req, REQ_EMPTY};

    pub fn eff(req: &Req) -> u8 {
        if req.cur_priv == 3 && req.mprv && req.mpp != 3 {
            req.mpp
        } else {
            req.cur_priv
        }
    }

    pub fn build(tag: usize, cur_priv: u8) -> Req {
        let mut r = REQ_EMPTY;
        r.tag = tag;
        r.cur_priv = cur_priv;
        r.mprv = true;
        r.mpp = 0;
        r
    }
}

#[cl_component]
pub struct ProbeCL {
    #[state(default = 0)]
    pub total: u64,
}

impl ProbeCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ProbeCL {
    #[callee(vis = bypass)]
    pub fn probe(&mut self, tag: usize) -> u64 {
        let r = pure::build(tag, 3);
        let e = pure::eff(&r) as u64;
        self.total = self.total.wrapping_add(r.tag as u64 + e);
        self.total
    }

    #[once]
    pub fn up(&mut self) {}
}
