//! Ratchet auto-synth, Phase 0 + Phase 1 (SPEC §13).
//!
//! Scope, by ruling: **tier-3 only** — CL-legal, synth-illegal code
//! (the `usize`/`isize` domain, `char`, float, match guards, `?`,
//! pattern forms, recursion, data-dependent bounds) translated to
//! synth CL. Dynamic-size structures (`Vec`/`HashMap`/`String`
//! storage) and general Rust are out of scope and are named
//! rejections, never silent skips. Translation is combinational
//! and cycle-exact except at `#[latency]`-annotated sites, which
//! the transformer leaves untouched. Bound-exceed faults by
//! default, with the check emitted *before* any narrowing.
//!
//! Phase 0 is the census ([`census`]) plus the
//! original-vs-transformed equivalence harness ([`equiv`]).
//! Phase 1 is the source-to-source transformer ([`transform`]:
//! match-guard decision trees, `?`, let-else, or/`@`/nested/
//! range/slice patterns, `usize`/`isize` exact-width carriers,
//! `char` carrier + validity obligation) and the stdlib
//! substitution registry ([`registry`], keyed by
//! `(op, types, latency, throughput)`).
//!
//! The float phase (SPEC v0.25) rewrites `f32`/`f64` to
//! `Bits<32>`/`Bits<64>` IEEE patterns with syntactic type
//! tracking (fields/args/returns/locals): arithmetic,
//! comparisons, casts (Rust saturating float->int), and
//! `sqrt`/`abs`/`min`/`max`/`is_nan`/`is_infinite`/
//! `is_finite`/`to_bits`/`from_bits` become registry-resolved
//! stdlib helper calls at RNE (`rm = 0`), NaN
//! canonicalization ledgered per site. `#[latency]` bodies
//! rewrite combinationally (sim exact) and their arithmetic
//! ops resolve at the annotated contract — exact
//! `FpDivSqrtCL` entries (F 28 / D 57 multicycle) or the
//! opt-in comb+delay fallback, else a named no-match.
//!
//! Every transform site is ledgered in [`AutoReport`]: sites,
//! obligations (bound/validity facts that must be discharged or
//! fault), warnings, and the semantic-delta ledger. An unledgered
//! delta is a bug class; unsupported constructs are named errors.

pub mod census;
pub mod equiv;
pub(crate) mod float;
pub mod registry;
pub mod transform;

pub use census::{census_dir, census_paths, census_sources, CensusClass, CensusReport, CensusSite};
pub use equiv::{
    run_differential, run_stateful_differential, DifferentialReport, Mismatch, StimulusRng,
};
pub use registry::{
    Latency, Registry, RegistryEntry, RegistryKey, Resolution, SubstitutionRequest, Throughput,
};
pub use transform::{pre_narrow_check, transform_source, TransformOutput};

use std::fmt;

/// Where a site was found, `file:line:col` when known.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Location {
    pub file: String,
    pub line: usize,
    pub col: usize,
}

impl Location {
    pub fn new(file: impl Into<String>, line: usize, col: usize) -> Self {
        Self {
            file: file.into(),
            line,
            col,
        }
    }
    pub fn from_span(file: &str, span: proc_macro2::Span) -> Self {
        let s = span.start();
        Self::new(file, s.line, s.column + 1)
    }
}

impl fmt::Display for Location {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.file.is_empty() {
            write!(f, "<input>:{}:{}", self.line, self.col)
        } else {
            write!(f, "{}:{}:{}", self.file, self.line, self.col)
        }
    }
}

/// One ledgered transform site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SiteRecord {
    /// Transform kind, e.g. `match-guard`, `try-operator`,
    /// `usize-carrier`, `char-carrier`, `or-pattern`.
    pub kind: String,
    pub location: Location,
    pub detail: String,
}

/// Provenance of a range/bound fact carried into an obligation.
/// Contract carry-over: `requires`/`ensures` range facts in
/// summaries become narrowing obligations, not assumptions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoundSource {
    Requires,
    Ensures,
    Assert,
    Config,
}

impl BoundSource {
    pub fn name(&self) -> &'static str {
        match self {
            BoundSource::Requires => "requires",
            BoundSource::Ensures => "ensures",
            BoundSource::Assert => "assert",
            BoundSource::Config => "config",
        }
    }
}

/// A range fact supplied by config or harvested from a
/// `#[requires]`/`#[ensures]` contract, for later narrowing.
/// Phase 1 carries it into the report as an obligation and can
/// emit its pre-narrow fault check ([`pre_narrow_check`]); it
/// does not narrow any datapath yet (exact carriers only).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundFact {
    /// Value the fact constrains, as written (e.g. `head`).
    pub target: String,
    /// Bound predicate as written (e.g. `head < DEPTH`).
    pub predicate: String,
    pub source: BoundSource,
    /// Intended narrowed width, when known.
    pub width: Option<u32>,
}

/// An obligation the transformed code/report carries: a fact
/// that must hold, faulting on exceed, until discharged
/// (by construction, formally, or by the emitted assert).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Obligation {
    pub kind: String,
    pub location: Location,
    pub detail: String,
    pub source: Option<BoundSource>,
}

/// The obligations/delta report emitted beside transformed
/// source. Inspectable and diffable, like the source itself.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AutoReport {
    pub sites: Vec<SiteRecord>,
    pub obligations: Vec<Obligation>,
    pub warnings: Vec<String>,
    /// Semantic-delta ledger: every place transformed semantics
    /// can differ from the original, stated explicitly.
    pub deltas: Vec<String>,
}

impl AutoReport {
    pub fn site(&mut self, kind: &str, location: Location, detail: impl Into<String>) {
        self.sites.push(SiteRecord {
            kind: kind.to_string(),
            location,
            detail: detail.into(),
        });
    }
    pub fn obligation(
        &mut self,
        kind: &str,
        location: Location,
        detail: impl Into<String>,
        source: Option<BoundSource>,
    ) {
        self.obligations.push(Obligation {
            kind: kind.to_string(),
            location,
            detail: detail.into(),
            source,
        });
    }
    pub fn warn(&mut self, warning: impl Into<String>) {
        self.warnings.push(warning.into());
    }
    pub fn delta(&mut self, delta: impl Into<String>) {
        self.deltas.push(delta.into());
    }
    pub fn count_kind(&self, kind: &str) -> usize {
        self.sites.iter().filter(|s| s.kind == kind).count()
    }

    pub fn render_markdown(&self) -> String {
        let mut out = String::from("# Auto-synth report\n\n## Transform sites\n\n");
        if self.sites.is_empty() {
            out.push_str("(none)\n");
        }
        for s in &self.sites {
            out.push_str(&format!("- `{}` {} — {}\n", s.kind, s.location, s.detail));
        }
        out.push_str("\n## Obligations\n\n");
        if self.obligations.is_empty() {
            out.push_str("(none)\n");
        }
        for o in &self.obligations {
            let src = o
                .source
                .map(|s| format!(" [{}]", s.name()))
                .unwrap_or_default();
            out.push_str(&format!(
                "- `{}`{} {} — {}\n",
                o.kind, src, o.location, o.detail
            ));
        }
        out.push_str("\n## Warnings\n\n");
        if self.warnings.is_empty() {
            out.push_str("(none)\n");
        }
        for w in &self.warnings {
            out.push_str(&format!("- {w}\n"));
        }
        out.push_str("\n## Semantic-delta ledger\n\n");
        if self.deltas.is_empty() {
            out.push_str("(none)\n");
        }
        for d in &self.deltas {
            out.push_str(&format!("- {d}\n"));
        }
        out
    }
}

/// Named auto-synth error. Unsupported constructs fail by name
/// with the remedy, never by silent skip or truncation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AutoError {
    pub name: String,
    pub message: String,
    pub location: Location,
}

impl AutoError {
    pub fn new(name: &str, message: impl Into<String>, location: Location) -> Self {
        Self {
            name: name.to_string(),
            message: message.into(),
            location,
        }
    }
}

impl fmt::Display for AutoError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "autosynth[{}] {}: {}",
            self.name, self.location, self.message
        )
    }
}

impl std::error::Error for AutoError {}

/// Exact carrier for the `usize` domain. `U64` (default)
/// preserves width truth and the overflow pin (plain-integer
/// arithmetic faults in every profile). `Bits64` is the
/// hardware-shaped carrier; its arithmetic wraps, so every
/// arithmetic site becomes a bound obligation — ledgered as a
/// delta, not silently accepted.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum UsizeCarrier {
    #[default]
    U64,
    Bits64,
}

/// Exact carrier for `char` (a Unicode scalar value, 21 bits
/// used of 32). Validity is an obligation either way.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum CharCarrier {
    #[default]
    U32,
    Bits32,
}

/// Transformer configuration. Per-instance bounds/widths ride
/// here, mirroring `EmitConfig` specialization.
#[derive(Clone, Debug)]
pub struct AutoConfig {
    pub usize_carrier: UsizeCarrier,
    pub char_carrier: CharCarrier,
    /// The exact `usize -> u64` carrier assumes a 64-bit target
    /// `usize`. Set false to make any `usize` site a named
    /// error instead of an assumption.
    pub assume_usize_64: bool,
    /// Opt-in: when the registry has no entry at the requested
    /// latency but has a combinational entry for the same
    /// `(op, types)`, substitute combinational + delay. Every
    /// such fallback emits a warning into the delta report.
    pub allow_comb_delay_fallback: bool,
    pub registry: Registry,
    /// Substitution requests to resolve through the registry
    /// during transformation, in addition to the float sites
    /// the transformer resolves itself. No-match is a named
    /// error.
    pub substitution_requests: Vec<SubstitutionRequest>,
    /// Range facts for narrowing carry-over (see [`BoundFact`]).
    pub bound_facts: Vec<BoundFact>,
}

impl Default for AutoConfig {
    fn default() -> Self {
        Self {
            usize_carrier: UsizeCarrier::U64,
            char_carrier: CharCarrier::U32,
            assume_usize_64: true,
            allow_comb_delay_fallback: false,
            registry: Registry::stdlib_skeleton(),
            substitution_requests: Vec::new(),
            bound_facts: Vec::new(),
        }
    }
}
