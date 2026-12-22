//! UVM-inspired verification layer for Ratchet (MVP spec:
//! `ratchet-verify-mvp-spec-2026-12-22.md`, grill G1–G6).
//!
//! Testbench-side only: unrestricted plain Rust driving a
//! [`ratchet::Sim`] through external interfaces and monitor taps.
//! CL components, the synth subset, and schedule derivation are
//! untouched. Deliberately not a literal UVM port: no factory, no
//! `config_db`, no RAL (deferred), no declarative constraints
//! (deferred to the formal support) — typed builders, `dyn`
//! variation slots, named knobs, constructive stimulus.
//!
//! Shape of a test:
//!
//! ```ignore
//! let mut sim = Sim::new();
//! // ... build DUT, bind, declare_external, elaborate ...
//! let result = run_test("my_test", &mut sim, MyEnv::new(/* handles */),
//!                       RunConfig { seed: 42, ..Default::default() });
//! assert!(result.passed, "{}", result.report);
//! ```
//!
//! The arbiter→queue worked example (feature `example`) is the
//! template: `ratchet_verify::example::run_arbiter_queue`.

pub mod agent;
pub mod coverage;
pub mod executor;
pub mod report;
pub mod scoreboard;
pub mod seqlib;
pub mod stimulus;
pub mod temporal;
pub mod tlm;
pub mod trlog;

#[cfg(feature = "example")]
pub mod example;

pub use agent::{spawn_ready_valid_driver, spawn_tap_monitor, AgentMode};
pub use coverage::{CoverageDriven, Coverpoint, Cross};
pub use executor::{
    run_test, Children, Component, Ctx, NextCycle, ObjectionGuard, RunConfig, TestResult,
};
pub use report::{KnobValue, Knobs, Report, Severity};
pub use scoreboard::{ActualSubscriber, ExpectedSubscriber, Scoreboard, TaggedScoreboard};
pub use seqlib::{choice_seq, gen_seq, items_seq, repeat_seq, ChoiceSeq, RepeatSeq};
pub use stimulus::{
    gen_where, FilterGen, Generator, GeneratorExt, MapGen, PairGen, Randc, Rng, VecGen,
};
pub use temporal::{assert_always, assert_eventually_within, assert_implies_within};
pub use tlm::{
    seq_fn, AnalysisPort, FnSequence, Item, SeqCtx, SeqItemPort, Sequence, Sequencer, Subscriber,
    TlmFifo,
};
pub use trlog::TrLog;

/// Everything a testbench file usually wants in scope.
pub mod prelude {
    pub use crate::agent::{spawn_ready_valid_driver, spawn_tap_monitor, AgentMode};
    pub use crate::coverage::{CoverageDriven, Coverpoint, Cross};
    pub use crate::executor::{
        run_test, Children, Component, Ctx, ObjectionGuard, RunConfig, TestResult,
    };
    pub use crate::report::Knobs;
    pub use crate::scoreboard::{Scoreboard, TaggedScoreboard};
    pub use crate::seqlib::{choice_seq, gen_seq, items_seq, repeat_seq};
    pub use crate::stimulus::{gen_where, Generator, GeneratorExt, Randc, Rng};
    pub use crate::temporal::{assert_always, assert_eventually_within, assert_implies_within};
    pub use crate::tlm::{
        seq_fn, AnalysisPort, SeqCtx, SeqItemPort, Sequence, Sequencer, Subscriber, TlmFifo,
    };
    pub use crate::trlog::TrLog;
}
