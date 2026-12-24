//! Original-vs-transformed equivalence harness (Phase 0).
//!
//! Reusable for later phases: drive the original (non-synth)
//! model and the transformed (synth) model with the same
//! stimulus — directed cases plus deterministic random cases —
//! and compare observable outputs *and fault class* per input
//! or per cycle. A fault on one side and a value on the other
//! is a mismatch; two faults match only if their normalized
//! panic messages match, so a bound-exceed fault cannot hide
//! behind an unrelated panic.
//!
//! The harness is deliberately model-agnostic: pure functions
//! via [`run_differential`], stateful/cycle models via
//! [`run_stateful_differential`] (one stimulus per cycle, the
//! step closure ticks the sim and returns that cycle's
//! observables). Transformed-vs-SV equivalence already exists
//! downstream; original-vs-transformed here plus that harness
//! gives transitivity.

use std::fmt::Debug;
use std::panic::{catch_unwind, AssertUnwindSafe};

/// Deterministic stimulus RNG (xorshift64*). Same seed, same
/// stimulus, every profile and every run.
#[derive(Clone, Debug)]
pub struct StimulusRng {
    state: u64,
}

impl StimulusRng {
    pub fn new(seed: u64) -> Self {
        Self { state: if seed == 0 { 0x9E37_79B9_7F4A_7C15 } else { seed } }
    }
    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.state = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    /// Uniform-ish value in `lo..hi` (hi exclusive, hi > lo).
    pub fn range(&mut self, lo: u64, hi: u64) -> u64 {
        debug_assert!(hi > lo);
        lo + self.next_u64() % (hi - lo)
    }
    pub fn bool(&mut self) -> bool {
        self.next_u64() & 1 == 1
    }
    /// `n` values in `lo..hi`.
    pub fn vec_range(&mut self, n: usize, lo: u64, hi: u64) -> Vec<u64> {
        (0..n).map(|_| self.range(lo, hi)).collect()
    }
}

/// One observed divergence.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mismatch {
    /// Index into the stimulus (cycle number for stateful).
    pub index: usize,
    pub input: String,
    pub original: String,
    pub transformed: String,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DifferentialReport {
    pub name: String,
    pub cases: usize,
    pub faults: usize,
    pub mismatches: Vec<Mismatch>,
}

impl DifferentialReport {
    pub fn is_equivalent(&self) -> bool {
        self.mismatches.is_empty()
    }
    /// Panic with the first mismatches spelled out. The test
    /// assertion form of the harness.
    pub fn assert_equivalent(&self) {
        assert!(
            self.is_equivalent(),
            "differential `{}`: {} mismatch(es) over {} cases; first: {:?}",
            self.name,
            self.mismatches.len(),
            self.cases,
            self.mismatches.first()
        );
    }
    pub fn summary(&self) -> String {
        format!(
            "{}: {} cases, {} matched faults, {} mismatches",
            self.name,
            self.cases,
            self.faults,
            self.mismatches.len()
        )
    }
}

fn fault_class(payload: &(dyn std::any::Any + Send)) -> String {
    let msg = if let Some(s) = payload.downcast_ref::<&str>() {
        s.to_string()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "<non-string panic>".to_string()
    };
    // Normalize: first line, trimmed. Fault *class*, not the
    // exact site text.
    msg.lines().next().unwrap_or("").trim().to_string()
}

enum Outcome<O> {
    Value(O),
    Fault(String),
}

fn run_one<O>(f: impl FnOnce() -> O) -> Outcome<O> {
    // Silence the default panic hook noise for expected faults
    // is the caller's choice; catch_unwind still reports.
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(v) => Outcome::Value(v),
        Err(p) => Outcome::Fault(fault_class(&*p)),
    }
}

/// Compare two pure functions over the same inputs.
pub fn run_differential<I, O>(
    name: &str,
    inputs: &[I],
    mut original: impl FnMut(&I) -> O,
    mut transformed: impl FnMut(&I) -> O,
) -> DifferentialReport
where
    I: Debug,
    O: Debug + PartialEq,
{
    let mut report = DifferentialReport {
        name: name.to_string(),
        cases: inputs.len(),
        ..Default::default()
    };
    for (index, input) in inputs.iter().enumerate() {
        let a = run_one(|| original(input));
        let b = run_one(|| transformed(input));
        match (&a, &b) {
            (Outcome::Value(x), Outcome::Value(y)) if x == y => {}
            (Outcome::Fault(x), Outcome::Fault(y)) if x == y => report.faults += 1,
            _ => report.mismatches.push(Mismatch {
                index,
                input: format!("{input:?}"),
                original: match &a {
                    Outcome::Value(v) => format!("{v:?}"),
                    Outcome::Fault(m) => format!("FAULT: {m}"),
                },
                transformed: match &b {
                    Outcome::Value(v) => format!("{v:?}"),
                    Outcome::Fault(m) => format!("FAULT: {m}"),
                },
            }),
        }
    }
    report
}

/// Compare two stateful models cycle by cycle: `make_*`
/// constructs a fresh model, `step_*` applies one cycle of
/// stimulus and returns that cycle's observables. State
/// carries across steps, so cycle-exactness (not just final
/// values) is what is compared. After a matched fault both
/// models are rebuilt fresh, since post-fault state is not
/// part of the equivalence claim.
#[allow(clippy::too_many_arguments)]
pub fn run_stateful_differential<S, T, I, O>(
    name: &str,
    inputs: &[I],
    make_original: impl Fn() -> S,
    mut step_original: impl FnMut(&mut S, &I) -> O,
    make_transformed: impl Fn() -> T,
    mut step_transformed: impl FnMut(&mut T, &I) -> O,
) -> DifferentialReport
where
    I: Debug,
    O: Debug + PartialEq,
{
    let mut report = DifferentialReport {
        name: name.to_string(),
        cases: inputs.len(),
        ..Default::default()
    };
    let mut orig = make_original();
    let mut trans = make_transformed();
    for (index, input) in inputs.iter().enumerate() {
        let a = run_one(|| step_original(&mut orig, input));
        let b = run_one(|| step_transformed(&mut trans, input));
        match (&a, &b) {
            (Outcome::Value(x), Outcome::Value(y)) if x == y => {}
            (Outcome::Fault(x), Outcome::Fault(y)) if x == y => {
                report.faults += 1;
                orig = make_original();
                trans = make_transformed();
            }
            _ => {
                report.mismatches.push(Mismatch {
                    index,
                    input: format!("{input:?}"),
                    original: match &a {
                        Outcome::Value(v) => format!("{v:?}"),
                        Outcome::Fault(m) => format!("FAULT: {m}"),
                    },
                    transformed: match &b {
                        Outcome::Value(v) => format!("{v:?}"),
                        Outcome::Fault(m) => format!("FAULT: {m}"),
                    },
                });
                orig = make_original();
                trans = make_transformed();
            }
        }
    }
    report
}
