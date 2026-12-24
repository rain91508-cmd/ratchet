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
//! The bounded-unroll phase (SPEC v0.27, [`unroll`]) is
//! opt-in via `AutoConfig::unroll`: recursion (direct and
//! mutual, by clone chain) and data-dependent loops
//! (`while`/`loop`/runtime-range `for`) unroll to an
//! acyclic clone chain / bounded `for` under a bound from
//! config/annotation, construction (fixed-array length),
//! or contract carry-over (`requires`/`invariant`/assert/
//! `ensures`/bound facts, in that priority). Exceeding the
//! bound faults by name at the exceed point (for-range
//! pre-checks the count on the original values); saturate
//! is opt-in per site and ledgered, formal discharge is a
//! named external obligation. Unbounded sites, bounds over
//! the code-size cap, and recursion through
//! latency/trait/caller/state effects are named errors.
//!
//! The auto-narrow phase (SPEC v0.26, [`narrow`]) is opt-in
//! via `AutoConfig::narrow`: interval + known-bits range
//! analysis over assignments, const-generic/config
//! relations, and requires/ensures/invariant carry-over
//! narrows plain storage fields and annotated locals to
//! `Bits<W>` under the obligation ladder construction ->
//! formal -> runtime assert -> keep wide, with the
//! pre-narrow check on the wide value (bound-exceed
//! faults; saturate opt-in ledgered) and arithmetic kept
//! wide so `Bits<W>` wrap can never diverge silently from
//! the plain-integer overflow pin.
//!
//! Every transform site is ledgered in [`AutoReport`]: sites,
//! obligations (bound/validity facts that must be discharged or
//! fault), warnings, and the semantic-delta ledger. An unledgered
//! delta is a bug class; unsupported constructs are named errors.

pub mod census;
pub mod equiv;
pub(crate) mod float;
pub mod narrow;
pub mod registry;
pub mod transform;
pub mod unroll;

pub use census::{census_dir, census_paths, census_sources, CensusClass, CensusReport, CensusSite};
pub use equiv::{
    run_differential, run_stateful_differential, DifferentialReport, Mismatch, StimulusRng,
};
pub use narrow::{
    analyze_source, bits_for_hi, clog2_i128, width_for_hi, BoundExpr, FnSummary, Interval,
    NarrowAnalysis, NarrowSite, Rung, SiteKind, WidthExpr,
};
pub use registry::{
    Latency, Registry, RegistryEntry, RegistryKey, Resolution, SubstitutionRequest, Throughput,
};
pub use transform::{pre_narrow_check, transform_source, TransformOutput};
pub use unroll::{UnrollKind, UnrollSite};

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
    Invariant,
    Assert,
    Config,
    /// Index-into-storage obligation: the original faults
    /// out of range, so the bound is a fault-matching
    /// obligation, not an assumption.
    Index,
    /// `#[autosynth_unroll(bound = ...)]` annotation on the
    /// function (transformer input annotation, stripped
    /// from the output).
    Annotation,
    /// Proven by construction (e.g. fixed-array length).
    Construction,
}

impl BoundSource {
    pub fn name(&self) -> &'static str {
        match self {
            BoundSource::Requires => "requires",
            BoundSource::Ensures => "ensures",
            BoundSource::Invariant => "invariant",
            BoundSource::Assert => "assert",
            BoundSource::Config => "config",
            BoundSource::Index => "index",
            BoundSource::Annotation => "annotation",
            BoundSource::Construction => "construction",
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
    /// Auto-narrow sites with obligation + discharge rung
    /// (empty unless narrowing is enabled).
    pub narrowing: Vec<crate::narrow::NarrowSite>,
    /// Bounded-unroll sites with bound source, obligation
    /// rung, and code-size blowup (empty unless unroll is
    /// enabled).
    pub unrolling: Vec<crate::unroll::UnrollSite>,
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
        if !self.narrowing.is_empty() {
            out.push_str("\n## Auto-narrow sites\n\n");
            for s in &self.narrowing {
                out.push_str(&format!(
                    "- `{}` {} proven {} obligated {} width {} rung {} rewritten {} — {}{}\n",
                    s.name,
                    s.kind.name(),
                    s.proven,
                    s.obligated,
                    s.width
                        .as_ref()
                        .map(|w| format!("Bits<{w}>"))
                        .unwrap_or_else(|| "-".into()),
                    s.rung.name(),
                    s.rewritten,
                    s.reason,
                    s.rewrite_reason
                        .as_ref()
                        .map(|r| format!("; rewrite: {r}"))
                        .unwrap_or_default(),
                ));
            }
        }
        if !self.unrolling.is_empty() {
            out.push_str("\n## Bounded-unroll sites\n\n");
            for s in &self.unrolling {
                out.push_str(&format!(
                    "- `{}` {} {} bound {} ({}) rung {} blowup {} — {}\n",
                    s.name,
                    s.kind.name(),
                    s.location,
                    s.bound_expr,
                    s.bound_source.name(),
                    s.rung.name(),
                    s.blowup,
                    s.obligation,
                ));
            }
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

/// Auto-narrow configuration (SPEC §13 v0.26). Opt-in:
/// `enabled = false` (default) leaves transformer behavior
/// exactly as before. When enabled, range analysis over
/// assignments + const-generic/config relations + contract
/// carry-over narrows plain storage fields and annotated
/// locals to `Bits<W>` under the obligation ladder
/// construction -> formal -> runtime assert -> keep wide.
/// Bound-exceed faults by default (pre-narrow check on the
/// wide value); saturate is opt-in per site, ledgered.
#[derive(Clone, Debug)]
pub struct NarrowConfig {
    pub enabled: bool,
    /// Known parameter values (e.g. `DEPTH = 64`): symbolic
    /// widths over these become literal widths.
    pub param_values: Vec<(String, u64)>,
    /// Sites (display name or bare field/local name) whose
    /// writes saturate instead of faulting. Ledgered delta.
    pub saturate_sites: Vec<String>,
    /// Sites named as discharged by an external formal run.
    /// The property is ledgered; discharge is not re-proven.
    pub formal_sites: Vec<String>,
    /// Additional bound facts for the analysis (contract
    /// carry-over supplied by the caller).
    pub bound_facts: Vec<BoundFact>,
    /// Widest literal width to narrow to (default 63: any
    /// saving over the 64-bit carrier).
    pub max_width: u32,
}

impl Default for NarrowConfig {
    fn default() -> Self {
        Self {
            enabled: false,
            param_values: Vec::new(),
            saturate_sites: Vec::new(),
            formal_sites: Vec::new(),
            bound_facts: Vec::new(),
            max_width: 63,
        }
    }
}

/// One explicit unroll bound supplied by config: `target`
/// is a site name (`Owner::method#loop0`), a qualified or
/// bare function name (recursion SCC / loops in that
/// function), and `bound` is a const expression text
/// (`8`, `DEPTH`, `DEPTH - 1`, a plain-config field name
/// resolved through `UnrollConfig::param_values`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnrollBound {
    pub target: String,
    pub bound: String,
    pub source: BoundSource,
}

impl UnrollBound {
    pub fn new(target: impl Into<String>, bound: impl Into<String>) -> Self {
        Self {
            target: target.into(),
            bound: bound.into(),
            source: BoundSource::Config,
        }
    }
}

/// Bounded-unroll configuration (SPEC §13 v0.27). Opt-in:
/// `enabled = false` (default) leaves transformer behavior
/// exactly as before (recursion / data-dependent loops are
/// the named later-phase errors). When enabled, recursion
/// and data-dependent loops unroll under a bound resolved
/// in priority order: config bound, `#[autosynth_unroll]`
/// annotation, construction (fixed-array length),
/// `requires`, `invariant`, in-body `assert!`, `ensures`,
/// bound facts. Bound-exceed faults by name (never silent
/// truncation); saturate is opt-in per site, ledgered.
#[derive(Clone, Debug)]
pub struct UnrollConfig {
    pub enabled: bool,
    /// Explicit per-site / per-function bounds.
    pub bounds: Vec<UnrollBound>,
    /// Known const-generic / plain-config values
    /// (e.g. `DEPTH = 64`, `capacity = 16`): symbolic
    /// bounds over these become literal bounds. Recursion
    /// clone counts need a literal bound, so a symbolic
    /// recursion bound without a value here is a named
    /// error; loop bounds may stay symbolic (const range).
    pub param_values: Vec<(String, u64)>,
    /// Sites named as discharged by an external formal run
    /// (the property is ledgered; the loop fault assert is
    /// omitted, the recursion fault stub stays as an
    /// unreachable guard).
    pub formal_sites: Vec<String>,
    /// Sites whose exceed truncates instead of faulting
    /// (loops; unit-return recursion). Ledgered delta.
    pub saturate_sites: Vec<String>,
    /// Code-size cap: largest bound (iterations / recursion
    /// re-entries) a site may unroll to. A symbolic loop
    /// bound emits a cap assert; a known bound over the
    /// cap is a named error.
    pub max_unroll: u64,
    /// Cap on total generated recursion clones + stubs.
    pub max_total_clones: usize,
}

impl Default for UnrollConfig {
    fn default() -> Self {
        Self {
            enabled: false,
            bounds: Vec::new(),
            param_values: Vec::new(),
            formal_sites: Vec::new(),
            saturate_sites: Vec::new(),
            max_unroll: 256,
            max_total_clones: 1024,
        }
    }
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
    /// Auto-narrow phase configuration (opt-in).
    pub narrow: NarrowConfig,
    /// Bounded-unroll phase configuration (opt-in).
    pub unroll: UnrollConfig,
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
            narrow: NarrowConfig::default(),
            unroll: UnrollConfig::default(),
        }
    }
}
