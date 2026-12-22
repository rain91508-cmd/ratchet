//! Formal layer for Ratchet (hybrid path, spike): C0 transition
//! semantics encoding for single-slot components, SMT discharge
//! via SMT-LIB subprocesses (two-solver agreement), and an
//! SVA-style assertion surface with concrete evaluator and
//! monitor compilation. See docs/FORMAL_SPIKE.md.

pub mod corpus;
pub mod encode;
pub mod prop;
pub mod smt;
pub mod ts;

pub use encode::{encode, EncodeConfig, Encoded};
pub use prop::Prop;
pub use smt::{Expr, Query, Solver, Sort, Verdict};
pub use ts::TransitionSystem;
