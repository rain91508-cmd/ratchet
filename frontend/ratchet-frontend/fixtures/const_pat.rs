//! Lowercase const-pattern fixture: match patterns naming
//! lowercase consts must match against the const value, not
//! bind (a binding arm would match every scrutinee). Covers
//! module-local, imported (relative `use`), duplicate-name
//! module-qualified, pure-submodule, bool,
//! range-bound, nested-tuple, or-pattern, guard, `if let`,
//! let-else, and associated const patterns, plus a binding
//! that shadows a same-name const in another module (no
//! import: still a binding).
use ratchet::{cl_component, cl_impl, cl_pure, Pending};

#[allow(non_upper_case_globals)]
pub const magic_op: u32 = 7;
#[allow(non_upper_case_globals)]
pub const flag_on: bool = true;
#[allow(non_upper_case_globals)]
pub const lo_op: u32 = 20;
#[allow(non_upper_case_globals)]
pub const hi_op: u32 = 29;
#[allow(non_upper_case_globals)]
pub const neg_op: i32 = -5;

pub mod codes {
    #[allow(non_upper_case_globals)]
    pub const other_op: u32 = 9;
    #[allow(non_upper_case_globals)]
    pub const dup_op: u32 = 2;
}

pub mod alt {
    #[allow(non_upper_case_globals)]
    pub const dup_op: u32 = 1;
}

use alt::dup_op;
use codes::other_op;

#[cl_pure]
pub mod pure {
    #[allow(non_upper_case_globals)]
    pub const local_pure_op: u32 = 11;

    pub fn classify_pure(x: u32) -> u32 {
        match x {
            local_pure_op => 110,
            _ => 1,
        }
    }

    #[allow(non_upper_case_globals)]
    pub const local_block_op: u32 = 33;

    pub fn block_const(x: u32) -> u32 {
        match x {
            local_block_op => 60,
            _ => 0,
        }
    }
}

pub mod shadow {
    #[cl_pure]
    pub mod pure {
        // No import of the root `magic_op`: the pattern ident
        // is a binding here and matches every scrutinee.
        pub fn bump(x: u32) -> u32 {
            match x {
                magic_op => magic_op.wrapping_add(1),
            }
        }
    }
}

#[cl_component]
pub struct ConstPatCL {
    #[pending]
    pub req: Pending<u32>,
    #[state(default = 0)]
    pub result: u32,
}

impl ConstPatCL {
    #[allow(non_upper_case_globals)]
    pub const assoc_op: u32 = 44;

    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ConstPatCL {
    #[callee]
    pub fn recv(&mut self, v: u32) {
        self.req.set(v);
    }

    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            let x = self.req.consume();
            self.result = match x {
                magic_op => 100,
                other_op => 90,
                dup_op => 10,
                codes::dup_op => 20,
                _ => 1,
            };
        }
    }

    #[callee]
    pub fn classify(&mut self, x: u32) -> u32 {
        match x {
            magic_op if x > 0 => 100,
            magic_op => 101,
            // Body sees the const `magic_op` (7), not the
            // scrutinee, on either alternative.
            other_op | dup_op => magic_op,
            _ => pure::classify_pure(x),
        }
    }

    #[callee]
    pub fn classify2(&mut self, x: u32) -> u32 {
        let tuple_hit = match (x, 1u32) {
            (magic_op, w) => 100u32.wrapping_add(w),
            _ => 0,
        };
        if tuple_hit != 0 {
            return tuple_hit;
        }
        let ranged = match x {
            lo_op..=hi_op => 50,
            _ => 0,
        };
        if ranged != 0 {
            return ranged;
        }
        let block_hit = pure::block_const(x);
        if block_hit != 0 {
            return block_hit;
        }
        if let magic_op = x {
            return 100;
        }
        match x {
            Self::assoc_op => 70,
            _ => shadow::pure::bump(x),
        }
    }

    #[callee]
    pub fn classify3(&mut self, x: u32, b: bool, y: i32) -> u32 {
        let flag_hit = match b {
            flag_on => 1,
            _ => 0,
        };
        let neg_hit = match y {
            neg_op..=0 => 10,
            _ => 0,
        };
        let else_hit = {
            let magic_op = x else {
                return flag_hit.wrapping_add(neg_hit);
            };
            100
        };
        flag_hit.wrapping_add(neg_hit).wrapping_add(else_hit)
    }
}
