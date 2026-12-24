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
//! Phase 1 was the mechanism only. The float phase (SPEC
//! v0.25) registers the real stdlib float substitutions —
//! every combinational float op the transformer rewrites,
//! plus the iterative `FpDivSqrtCL` latency contracts — and
//! the transformer resolves each rewritten site through this
//! registry, emitting the registered implementation path.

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
    CombPlusDelay {
        entry: RegistryEntry,
        delay_cycles: u32,
    },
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

    /// Combinational implementations are spelled with the
    /// `pure::` segment (`ratchet_stdlib::fp_addmul::pure::
    /// f64_add`) because that is the purity-legal spelling
    /// inside a CL body; they are the same helpers re-exported
    /// at module level.
    ///
    /// The real stdlib float registry (float phase, SPEC
    /// v0.25): a combinational entry for every float op the
    /// transformer rewrites, plus the iterative
    /// `FpDivSqrtCL` latency contracts (F: 28 cycles, D: 57
    /// cycles, both multicycle). There is deliberately no
    /// entry at the `FpuLatencyCL` example contracts (div 10
    /// pipelined / sqrt 20 multicycle): no stdlib unit meets
    /// them exactly, so those requests are named no-matches
    /// unless the comb+delay fallback is opted into.
    ///
    /// Kept under its Phase 1 name; [`Registry::stdlib`] is
    /// the same registry.
    pub fn stdlib_skeleton() -> Self {
        Self::stdlib()
    }

    /// See [`Registry::stdlib_skeleton`].
    pub fn stdlib() -> Self {
        let mut r = Self::new();
        let nan_delta = "NaN result canonicalized to the RISC-V canonical NaN \
                         (payload/sign of an input NaN not preserved); rounding \
                         RNE (rm=0, the Rust default); exception flags \
                         unobservable in Rust, discarded";
        let bit_delta = "bit operation: NaN payload preserved exactly, no \
                         canonicalization, no flags";
        for ty in ["f32", "f64"] {
            // Combinational arithmetic: fp_addmul (add/sub/mul)
            // and fp_divsqrt (div/sqrt), (a, b, rm) / (a, rm)
            // -> (Bits, fflags).
            for (op, module) in [
                ("add", "fp_addmul"),
                ("sub", "fp_addmul"),
                ("mul", "fp_addmul"),
                ("div", "fp_divsqrt"),
            ] {
                r.register(RegistryEntry {
                    key: RegistryKey::combinational(format!("{ty}_{op}"), &[ty, ty]),
                    implementation: format!("ratchet_stdlib::{module}::pure::{ty}_{op}"),
                    delta: Some(nan_delta.to_string()),
                });
            }
            r.register(RegistryEntry {
                key: RegistryKey::combinational(format!("{ty}_sqrt"), &[ty]),
                implementation: format!("ratchet_stdlib::fp_divsqrt::pure::{ty}_sqrt"),
                delta: Some(nan_delta.to_string()),
            });
            // Sign operations via fp_foundation sgnj family:
            // neg = sgnjn(a, a), abs = sgnj(a, +0).
            r.register(RegistryEntry {
                key: RegistryKey::combinational(format!("{ty}_neg"), &[ty]),
                implementation: format!("ratchet_stdlib::fp_foundation::pure::{ty}_sgnjn"),
                delta: Some(bit_delta.to_string()),
            });
            r.register(RegistryEntry {
                key: RegistryKey::combinational(format!("{ty}_abs"), &[ty]),
                implementation: format!("ratchet_stdlib::fp_foundation::pure::{ty}_sgnj"),
                delta: Some(bit_delta.to_string()),
            });
            // min/max: RISC-V fmin/fmax matches Rust
            // f32/f64::min/max (one NaN -> the other operand,
            // min(-0,+0)=-0, max(-0,+0)=+0); two NaNs give the
            // canonical NaN where Rust also returns a NaN
            // (payload unspecified).
            for op in ["min", "max"] {
                r.register(RegistryEntry {
                    key: RegistryKey::combinational(format!("{ty}_{op}"), &[ty, ty]),
                    implementation: format!("ratchet_stdlib::fp_foundation::pure::{ty}_{op}"),
                    delta: Some(
                        "one NaN operand returns the other (Rust min/max); \
                         two NaNs canonicalized; zero-sign follows \
                         RISC-V fmin/fmax (min(-0,+0)=-0, max(-0,+0)=+0) \
                         where Rust leaves it unspecified; flags discarded"
                            .to_string(),
                    ),
                });
            }
            // Comparisons: eq/lt/le helpers; gt/ge swap
            // operands, ne negates eq (transformer-side).
            for op in ["cmp_eq", "cmp_lt", "cmp_le"] {
                r.register(RegistryEntry {
                    key: RegistryKey::combinational(format!("{ty}_{op}"), &[ty, ty]),
                    implementation: format!("ratchet_stdlib::fp_foundation::pure::{ty}_{op}"),
                    delta: Some(
                        "any NaN compares false (ne: true), matching Rust; \
                         signaling-NaN NV flag unobservable, discarded; \
                         no NaN result to canonicalize"
                            .to_string(),
                    ),
                });
            }
            // Bit moves (FMV): to_bits/from_bits.
            for (op, imp) in [
                ("to_bits", if ty == "f32" { "fmv_x_w" } else { "fmv_x_d" }),
                ("from_bits", if ty == "f32" { "fmv_w_x" } else { "fmv_d_x" }),
            ] {
                r.register(RegistryEntry {
                    key: RegistryKey::combinational(format!("{ty}_{op}"), &[ty]),
                    implementation: format!("ratchet_stdlib::fp_foundation::pure::{imp}"),
                    delta: Some(bit_delta.to_string()),
                });
            }
            // Classify backs is_nan/is_infinite/is_finite.
            for op in ["classify", "is_nan", "is_infinite", "is_finite"] {
                r.register(RegistryEntry {
                    key: RegistryKey::combinational(format!("{ty}_{op}"), &[ty]),
                    implementation: format!("ratchet_stdlib::fp_foundation::pure::{ty}_classify"),
                    delta: Some(bit_delta.to_string()),
                });
            }
        }
        // Conversions (fp_foundation fcvt family). Float ->
        // int is registered at the 32/64-bit helper widths;
        // narrower Rust targets clamp after the helper, and
        // the transformer wraps NaN -> 0 for Rust saturating
        // semantics (RISC-V fcvt gives the largest positive).
        let cvt_delta = "conversion rounds RNE (rm=0) except float->int, \
                         which truncates (rm=1 RTZ, Rust `as` semantics); \
                         NaN canonicalized on float results; flags discarded";
        for (op, types, imp) in [
            (
                "f32_to_f64",
                &["f32"][..],
                "ratchet_stdlib::fp_foundation::pure::fcvt_d_s",
            ),
            (
                "f64_to_f32",
                &["f64"][..],
                "ratchet_stdlib::fp_foundation::pure::fcvt_s_d",
            ),
            (
                "i32_to_f32",
                &["i32"][..],
                "ratchet_stdlib::fp_foundation::pure::fcvt_s_w",
            ),
            (
                "u32_to_f32",
                &["u32"][..],
                "ratchet_stdlib::fp_foundation::pure::fcvt_s_wu",
            ),
            (
                "i64_to_f32",
                &["i64"][..],
                "ratchet_stdlib::fp_foundation::pure::fcvt_s_l",
            ),
            (
                "u64_to_f32",
                &["u64"][..],
                "ratchet_stdlib::fp_foundation::pure::fcvt_s_lu",
            ),
            (
                "i32_to_f64",
                &["i32"][..],
                "ratchet_stdlib::fp_foundation::pure::fcvt_d_w",
            ),
            (
                "u32_to_f64",
                &["u32"][..],
                "ratchet_stdlib::fp_foundation::pure::fcvt_d_wu",
            ),
            (
                "i64_to_f64",
                &["i64"][..],
                "ratchet_stdlib::fp_foundation::pure::fcvt_d_l",
            ),
            (
                "u64_to_f64",
                &["u64"][..],
                "ratchet_stdlib::fp_foundation::pure::fcvt_d_lu",
            ),
            (
                "f32_to_i32",
                &["f32"][..],
                "ratchet_stdlib::fp_foundation::pure::fcvt_w_s",
            ),
            (
                "f32_to_u32",
                &["f32"][..],
                "ratchet_stdlib::fp_foundation::pure::fcvt_wu_s",
            ),
            (
                "f32_to_i64",
                &["f32"][..],
                "ratchet_stdlib::fp_foundation::pure::fcvt_l_s",
            ),
            (
                "f32_to_u64",
                &["f32"][..],
                "ratchet_stdlib::fp_foundation::pure::fcvt_lu_s",
            ),
            (
                "f64_to_i32",
                &["f64"][..],
                "ratchet_stdlib::fp_foundation::pure::fcvt_w_d",
            ),
            (
                "f64_to_u32",
                &["f64"][..],
                "ratchet_stdlib::fp_foundation::pure::fcvt_wu_d",
            ),
            (
                "f64_to_i64",
                &["f64"][..],
                "ratchet_stdlib::fp_foundation::pure::fcvt_l_d",
            ),
            (
                "f64_to_u64",
                &["f64"][..],
                "ratchet_stdlib::fp_foundation::pure::fcvt_lu_d",
            ),
        ] {
            r.register(RegistryEntry {
                key: RegistryKey::combinational(op, types),
                implementation: imp.to_string(),
                delta: Some(cvt_delta.to_string()),
            });
        }
        // Iterative div/sqrt latency contracts: FpDivSqrtCL
        // (F 28 / D 57 cycles, multicycle, req/deq). These are
        // the only latency entries; e.g. div at 10 pipelined
        // or sqrt at 20 multicycle (the FpuLatencyCL example
        // contracts) have no exact unit match.
        for (ty, cycles, unit) in [
            ("f32", 28, "ratchet_stdlib::fp_divsqrt::FpDivSqrt32CL"),
            ("f64", 57, "ratchet_stdlib::fp_divsqrt::FpDivSqrt64CL"),
        ] {
            for (op, types) in [("div", vec![ty, ty]), ("sqrt", vec![ty])] {
                r.register(RegistryEntry {
                    key: RegistryKey::new(
                        format!("{ty}_{op}"),
                        &types,
                        Latency::Cycles(cycles),
                        Throughput::Multicycle,
                    ),
                    implementation: unit.to_string(),
                    delta: Some(format!(
                        "latency unit {unit}: iterative, {cycles} cycles \
                         multicycle, req/deq handshake, rm + fflags at the \
                         boundary; NaN result canonicalized; the \
                         #[latency] body still simulates combinationally \
                         (cycle-exact response, sim-exact value)"
                    )),
                });
            }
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
        let resolution = self
            .resolve(&request.key, allow_comb_delay_fallback)
            .map_err(|mut e| {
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
            Resolution::CombPlusDelay {
                entry,
                delay_cycles,
            } => {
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
