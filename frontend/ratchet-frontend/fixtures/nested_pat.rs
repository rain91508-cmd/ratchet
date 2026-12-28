//! Nested-pattern fixture: a testing subpattern inside an
//! enum-variant pattern (`Instr::Vm { op: LsOp::Load, .. }`)
//! must only be evaluated when the outer variant matches.
//! The field-extraction shim returns null for a non-matching
//! variant, so an unguarded nested test dereferences null
//! (Nova `snapshot_word`: `VMTYPE { f2: Vmlsop::VLM }` reached
//! for every non-vector instruction). Covers struct-variant,
//! tuple-variant, literal subpattern, and `Some(..)` payload
//! subpatterns, each reached with a non-matching scrutinee.
use ratchet::{cl_component, cl_impl, cl_pure, Pending};

// Scalar const whose initializer the frontend const
// evaluator cannot resolve (const-fn call): compiled code
// must read the real value through the stub shim, not the
// evaluator's 0 placeholder (Nova
// `xenvcfg_csrs_are_defined` read as false, making menvcfg
// accesses illegal).
pub const fn version_ge(a: u32, b: u32) -> bool {
    a >= b
}
pub const ENVCFG_DEFINED: bool = version_ge(2, 1);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LsOp {
    Load,
    Store,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Instr {
    Alu { rd: u32, imm: u32 },
    Vm { rs1: u32, vd: u32, op: LsOp },
    Pair(u32, LsOp),
    Illegal { value: u32 },
}

#[cl_component]
pub struct NestedPatCL {
    #[pending]
    pub req: Pending<u32>,
    #[state(default = 0)]
    pub result: u32,
}

impl NestedPatCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl NestedPatCL {
    #[callee]
    pub fn recv(&mut self, v: u32) {
        self.req.set(v);
    }

    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            let x = self.req.consume();
            self.result = pure::classify_instr(x);
        }
    }

    #[callee]
    pub fn classify(&mut self, x: u32) -> u32 {
        pure::classify_instr(x)
    }
}

#[cl_pure]
pub mod pure {
    use super::{Instr, LsOp};

    pub fn classify_instr(x: u32) -> u32 {
        let instr = match x {
            0 => Instr::Alu { rd: 1, imm: 2 },
            1 => Instr::Vm { rs1: 3, vd: 4, op: LsOp::Load },
            2 => Instr::Vm { rs1: 3, vd: 4, op: LsOp::Store },
            3 => Instr::Pair(9, LsOp::Load),
            4 => Instr::Pair(9, LsOp::Store),
            5 => Instr::Pair(7, LsOp::Load),
            _ => Instr::Illegal { value: x },
        };
        // The nested-pattern arms come after arms that do not
        // match most scrutinees above; reaching them with a
        // non-Vm / non-Pair scrutinee must not dereference the
        // null field address.
        let base = match instr {
            Instr::Alu { rd, imm } => rd.wrapping_add(imm),
            Instr::Vm { rs1, vd, op: LsOp::Load } => 100u32.wrapping_add(rs1).wrapping_add(vd),
            Instr::Vm { op: LsOp::Store, .. } => 200,
            Instr::Pair(9, LsOp::Load) => 300,
            Instr::Pair(_, LsOp::Store) => 400,
            Instr::Pair(n, _) => 500u32.wrapping_add(n),
            Instr::Illegal { value } => 600u32.wrapping_add(value),
        };
        let opt: Option<LsOp> = match x {
            1 => Some(LsOp::Load),
            2 => Some(LsOp::Store),
            _ => None,
        };
        let extra = match opt {
            Some(LsOp::Load) => 1,
            Some(LsOp::Store) => 2,
            None => 3,
        };
        base.wrapping_add(extra)
            .wrapping_add(if super::ENVCFG_DEFINED { 0 } else { 100 })
    }
}
