//! Formal layer for Ratchet (hybrid path, C1): transition
//! semantics encoding for the stdlib subset, SMT discharge
//! via SMT-LIB subprocesses (two-solver agreement), and an
//! SVA-style assertion surface with concrete evaluator and
//! monitor compilation. See docs/FORMAL_C1.md and docs/FORMAL_C1_LEDGER.md.

pub mod corpus;
pub mod coverage;
pub mod crg;
pub mod encode;
pub mod prop;
pub mod solver;
pub mod smt;
pub mod ts;

pub use encode::{encode, EncodeConfig, Encoded};
pub use prop::Prop;
pub use smt::{solver_gate, solvers_available, Expr, Query, Solver, SolverResult, Sort, Verdict};
pub use solver::{
    AgreementPolicy, EngineCapabilities, EngineConfig, EngineKind, QueryNeeds, SolverConfig,
};
pub use ts::TransitionSystem;
