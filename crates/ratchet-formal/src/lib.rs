//! Formal layer for Ratchet (hybrid path, C1): transition
//! semantics encoding for the stdlib subset, SMT discharge
//! via SMT-LIB subprocesses (two-solver agreement), and an
//! SVA-style assertion surface with concrete evaluator and
//! monitor compilation. See docs/FORMAL_C1.md and docs/FORMAL_C1_LEDGER.md.

pub mod cex;
pub mod compose_gate;
pub mod contract;
pub mod corpus;
pub mod coverage;
pub mod crg;
pub mod encode;
pub mod leanspec;
pub mod ltl;
pub mod prop;
pub mod solver;
pub mod spec;
pub mod refine;
pub mod schedule;
pub mod sv;
pub mod smt;
pub mod ts;
pub mod lean_corpus;
pub mod lean_scanner;
pub mod syn_parse;
pub mod vcgen;

pub use contract::Contract;
pub use encode::{
    encode, ActionFaults, ActionProgram, CallerSite, EncodeConfig, Encoded, ProbeLayer, MethodSummary,
    ScheduleAction, ScheduleDag, CensusField, ScanAction, ScanExprAst, ScanHelper,
    ScanMethod, ScanStmtAst, ScanSummary, ScanTouch, ScannerDerivation, RawAttr, RawExpr, RawFieldDecl,
    RawGenericArg, RawHelperBody, RawMethodBody, RawToken, RawType, TyRes,
    RawStructDef, RawEnumDef, RawInterfaceDef, RawHierarchy, RawConstructStmt,
    RawRename, BodyInfer, BodyTySite, HelperArg, HelperTySite,
    RawHelperSig, RawHelperInput, ValueTyDeriv, RawPat, LocalOrigin, LocalEvent,
    transcription_details,
};
pub use prop::Prop;
pub use smt::{
    solver_gate, solvers_available, Expr, FunDef, Query, Solver, SolverResult, Sort,
    Verdict,
};
pub use solver::{
    AgreementPolicy, EngineCapabilities, EngineConfig, EngineKind, QueryNeeds, SolverConfig,
};
pub use schedule::{
    check_miter, check_pair_commutativity, check_schedule_invariance,
    check_two_orders, incomparable_pairs, legal_extension, replay_divergence,
    ScheduleInvarianceReport, ScheduleMiterResult, ScheduleReplay,
    ScheduleVerdict,
};
pub use cex::{CexFstQuery, CexSignal, CexTrace};
pub use ts::{SlicedProof, TransitionSystem};
