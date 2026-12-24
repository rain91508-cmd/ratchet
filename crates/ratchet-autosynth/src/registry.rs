//! Stdlib substitution registry skeleton.
//!
//! Keyed by `(op, types, latency, throughput)` by ruling: the
//! same operation at a different latency or throughput is a
//! different substitution (a combinational `f64` divider, a
//! `#[latency(20, multicycle)]` unit, and a pipelined unit are
//! three designs). No-match is a named error listing the
//! nearest entries. The combinational+delay fallback (use the
//! combinational entry, delay the result to the requested
//! latency) is opt-in and ledgered with a warning, because it
//! changes area and the ready contract even when it preserves
//! the response cycle.
//!
//! Phase 1 is the mechanism only: entries name the stdlib
//! substitution, resolution is ledgered, but no float (or
//! other) datapath rewriting happens yet.

use crate::{AutoError, AutoReport, Location};
use std::fmt;

/// Response latency of a substitution. `Combinational` is the
/// cycle-exact default; `Cycles(n)` is only reachable at a
/// `#[latency]`-annotated site.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Latency {
    Combinational,
    Cycles(u32),
}

impl Latency {
    pub fn cycles(&self) -> u32 {
        match self {
            Latency::Combinational => 0,
            Latency::Cycles(n) => *n,
        }
    }
}

impl fmt::Display for Latency {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Latency::Combinational => write!(f, "combinational"),
            Latency::Cycles(n) => write!(f, "latency({n})"),
        }
    }
}

/// Initiation interval of a substitution, mirroring the
/// `#[latency(N, pipelined|multicycle)]` contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Throughput {
    /// Accept every cycle (combinational helpers included).
    Pipelined,
    /// One operation at a time; busy for the full latency.
    Multicycle,
    /// Accept every `n` cycles.
    Every(u32),
}

impl fmt::Display for Throughput {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Throughput::Pipelined => write!(f, "pipelined"),
            Throughput::Multicycle => write!(f, "multicycle"),
            Throughput::Every(n) => write!(f, "every({n})"),
        }
    }
}

/// Registry key: `(op, types, latency, throughput)`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RegistryKey {
    /// Operation name, e.g. `f64_div`, `f32_sqrt`, `u64_div`.
    pub op: String,
    /// Operand/result types as written, e.g. `["f64", "f64"]`.
    pub types: Vec<String>,
    pub latency: Latency,
    pub throughput: Throughput,
}

impl RegistryKey {
    pub fn new(
        op: impl Into<String>,
        types: &[&str],
        latency: Latency,
        throughput: Throughput,
    ) -> Self {
        Self {
            op: op.into(),
            types: types.iter().map(|t| t.to_string()).collect(),
            latency,
            throughput,
        }
    }
    pub fn combinational(op: impl Into<String>, types: &[&str]) -> Self {
        Self::new(op, types, Latency::Combinational, Throughput::Pipelined)
    }
}

impl fmt::Display for RegistryKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "({}, [{}], {}, {})",
            self.op,
            self.types.join(", "),
            self.latency,
            self.throughput
        )
    }
}

/// One registered substitution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegistryEntry {
    pub key: RegistryKey,
    /// Stdlib substitution the transformer will emit, e.g.
    /// `ratchet_stdlib::latency_fpu::F64DivCL` or a pure helper.
    pub implementation: String,
    /// Known semantic delta of this substitution, ledgered at
    /// every use (e.g. NaN-payload canonicalization).
    pub delta: Option<String>,
}

/// A request to resolve one substitution during transformation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubstitutionRequest {
    pub key: RegistryKey,
    /// Site description for the report/error.
    pub site: String,
}

/// Outcome of a successful resolution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Resolution {
    /// Exact key match.
    Substituted(RegistryEntry),
    /// Opt-in fallback: combinational entry plus a result
    /// delay of `delay_cycles`. Always warned + ledgered.
    CombPlusDelay { entry: RegistryEntry, delay_cycles: u32 },
}

impl Resolution {
    pub fn entry(&self) -> &RegistryEntry {
        match self {
            Resolution::Substituted(e) => e,
            Resolution::CombPlusDelay { entry, .. } => entry,
        }
    }
    pub fn is_fallback(&self) -> bool {
        matches!(self, Resolution::CombPlusDelay { .. })
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Registry {
    entries: Vec<RegistryEntry>,
}

impl Registry {
    pub fn new() -> Self {
        Self::default()
    }

    /// Skeleton entries naming the stdlib shapes that exist
    /// today (combinational FP add/mul helpers, latency FP
    /// div/sqrt units). This is a registry of *names and
    /// contracts*; wiring float rewriting to it is the float
    /// phase, not Phase 1.
    pub fn stdlib_skeleton() -> Self {
        let mut r = Self::new();
        for (op, ty, imp) in [
            ("f32_add", "f32", "ratchet_stdlib::fp_addmul::f32_add"),
            ("f32_mul", "f32", "ratchet_stdlib::fp_addmul::f32_mul"),
            ("f64_add", "f64", "ratchet_stdlib::fp_addmul::f64_add"),
            ("f64_mul", "f64", "ratchet_stdlib::fp_addmul::f64_mul"),
        ] {
            r.register(RegistryEntry {
                key: RegistryKey::combinational(op, &[ty, ty]),
                implementation: imp.to_string(),
                delta: Some(
                    "stdlib helper is Bits-typed with rounding-mode + flags; Rust-semantics wrapper required (RNE, NaN payload canonicalized); \
                     exception flags unobservable in Rust, discarded"
                        .to_string(),
                ),
            });
        }
        // Full float including combinational div/sqrt is ruled
        // in for the float phase; today div/sqrt exist as the
        // latency_fpu unit (f64 div 10 pipelined, f64 sqrt 20
        // multicycle), so only those keys resolve.
        for (op, imp, cycles, tp) in [
            ("f64_div", "ratchet_stdlib::latency_fpu::FpuLatencyCL::div", 10, Throughput::Pipelined),
            ("f64_sqrt", "ratchet_stdlib::latency_fpu::FpuLatencyCL::sqrt", 20, Throughput::Multicycle),
        ] {
            r.register(RegistryEntry {
                key: RegistryKey::new(op, &["f64", "f64"], Latency::Cycles(cycles), tp),
                implementation: imp.to_string(),
                delta: Some(
                    "latency-changing: only at a #[latency]-annotated site;                      NaN payload canonicalized"
                        .to_string(),
                ),
            });
        }
        r
    }

    pub fn register(&mut self, entry: RegistryEntry) {
        if let Some(slot) = self.entries.iter_mut().find(|e| e.key == entry.key) {
            *slot = entry;
        } else {
            self.entries.push(entry);
        }
    }

    pub fn entries(&self) -> &[RegistryEntry] {
        &self.entries
    }

    /// Exact lookup. No-match is a named error listing the
    /// nearest entries (same op first, then same types).
    pub fn lookup(&self, key: &RegistryKey) -> Result<&RegistryEntry, AutoError> {
        if let Some(e) = self.entries.iter().find(|e| &e.key == key) {
            return Ok(e);
        }
        Err(self.no_match(key))
    }

    fn nearest(&self, key: &RegistryKey) -> Vec<&RegistryEntry> {
        let mut scored: Vec<(u32, &RegistryEntry)> = self
            .entries
            .iter()
            .map(|e| {
                let mut score = 0;
                if e.key.op == key.op {
                    score += 4;
                }
                if e.key.types == key.types {
                    score += 2;
                }
                if e.key.latency == key.latency {
                    score += 1;
                }
                if e.key.throughput == key.throughput {
                    score += 1;
                }
                (score, e)
            })
            .filter(|(s, _)| *s > 0)
            .collect();
        scored.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.key.op.cmp(&b.1.key.op)));
        scored.into_iter().take(4).map(|(_, e)| e).collect()
    }

    fn no_match(&self, key: &RegistryKey) -> AutoError {
        let near = self.nearest(key);
        let listing = if near.is_empty() {
            "registry is empty for this op family".to_string()
        } else {
            near.iter()
                .map(|e| format!("{} -> {}", e.key, e.implementation))
                .collect::<Vec<_>>()
                .join("; ")
        };
        AutoError::new(
            "RegistryNoMatch",
            format!(
                "no stdlib substitution registered for {key}; nearest: {listing}. \
                 Register an entry at this (op, types, latency, throughput) \
                 or change the requested latency/throughput; auto-synth \
                 never substitutes a different latency silently"
            ),
            Location::default(),
        )
    }

    /// Resolve, optionally via the combinational+delay
    /// fallback. The fallback applies only when a
    /// combinational entry exists for the same `(op, types)`
    /// and the request asks for a positive latency: the
    /// combinational result is delayed to the requested
    /// response cycle. It never applies in reverse (a latency
    /// unit cannot serve a combinational request).
    pub fn resolve(
        &self,
        key: &RegistryKey,
        allow_comb_delay_fallback: bool,
    ) -> Result<Resolution, AutoError> {
        if let Ok(e) = self.lookup(key) {
            return Ok(Resolution::Substituted(e.clone()));
        }
        if allow_comb_delay_fallback && key.latency.cycles() > 0 {
            let comb_key = RegistryKey {
                op: key.op.clone(),
                types: key.types.clone(),
                latency: Latency::Combinational,
                throughput: Throughput::Pipelined,
            };
            if let Ok(e) = self.lookup(&comb_key) {
                return Ok(Resolution::CombPlusDelay {
                    entry: e.clone(),
                    delay_cycles: key.latency.cycles(),
                });
            }
        }
        Err(self.no_match(key))
    }

    /// Resolve and ledger the outcome into `report`: a site
    /// record always, a warning + delta entry for the
    /// fallback, and the entry's own delta when it has one.
    pub fn resolve_into(
        &self,
        request: &SubstitutionRequest,
        allow_comb_delay_fallback: bool,
        location: Location,
        report: &mut AutoReport,
    ) -> Result<Resolution, AutoError> {
        let resolution = self.resolve(&request.key, allow_comb_delay_fallback).map_err(|mut e| {
            e.location = location.clone();
            e.message = format!("{} (site: {})", e.message, request.site);
            e
        })?;
        match &resolution {
            Resolution::Substituted(entry) => {
                report.site(
                    "registry-substitution",
                    location,
                    format!(
                        "{} -> {} for {}",
                        request.key, entry.implementation, request.site
                    ),
                );
            }
            Resolution::CombPlusDelay { entry, delay_cycles } => {
                report.site(
                    "registry-comb-delay-fallback",
                    location.clone(),
                    format!(
                        "{} -> {} + {delay_cycles}-cycle delay for {}",
                        request.key, entry.implementation, request.site
                    ),
                );
                report.warn(format!(
                    "comb+delay fallback at {} ({}): no entry at {}; using \
                     combinational {} delayed {delay_cycles} cycle(s). \
                     Opt-in only; area and ready contract differ from a \
                     true latency unit",
                    location, request.site, request.key, entry.implementation
                ));
                report.delta(format!(
                    "comb+delay fallback for {} at {}: response cycle \
                     preserved, initiation interval is the combinational \
                     entry's (pipelined), not the requested {}",
                    request.key, request.site, request.key.throughput
                ));
            }
        }
        if let Some(delta) = &resolution.entry().delta {
            report.delta(format!("{} at {}: {delta}", request.key, request.site));
        }
        Ok(resolution)
    }
}
