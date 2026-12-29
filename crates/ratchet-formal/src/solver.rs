//! Solver-selection configuration (C2 Gate S): which SMT-LIB
//! subprocess engines discharge a query, with what per-query
//! timeout, and under what agreement policy.
//!
//! Default discipline is unchanged from the spike/C1: the
//! z3 + cvc5 pair, agreement required on every definite
//! verdict, a timeout is `Unknown` (tabled, never green), an
//! Engine-pair ruling (2026-12-25): pair-required means any
//! two independent engines agreeing on a definite verdict,
//! not specifically z3+cvc5 -- the default pair is unchanged,
//! but a counted verdict may rest on any two distinct engine
//! kinds (e.g. bitwuzla+yices in C3 refinement, where the
//! z3/cvc5 legs are Unknown at cap). A single engine's PASS
//! still never counts proven, definite disagreement between
//! any two engines is still a hard failure, and an Unknown
//! leg neither counts nor vetoes two agreeing definite legs
//! ([`SolverConfig::agreed_verdict`]).
//! absent solver is an explicit skip (or a failure under
//! `RATCHET_FORMAL_REQUIRE_SOLVERS=1`). Configuration only
//! changes verdict policy when the user explicitly asks:
//!
//! - engines: `RATCHET_FORMAL_SOLVERS=z3,cvc5` (comma list;
//!   supported engines `z3`, `cvc5`, `bitwuzla`, `yices`), or
//!   the programmatic [`SolverConfig`] builder;
//! - program paths: `RATCHET_FORMAL_Z3`, `RATCHET_FORMAL_CVC5`,
//!   `RATCHET_FORMAL_BITWUZLA`, `RATCHET_FORMAL_YICES`
//!   (path overrides, as before —
//!   setting a path alone does not select the engine);
//! - timeout: `RATCHET_FORMAL_SOLVER_TIMEOUT_SECS` (as before);
//! - agreement: `RATCHET_FORMAL_AGREEMENT=pair|single`
//!   (default `pair`);
//! - proof cache: `RATCHET_FORMAL_PROOF_CACHE=<dir>|memory|off`
//!   (default off; see [`crate::proof_cache`]). Definite
//!   per-engine verdicts are reused for the exact query
//!   text; Unknown is never cached and pair-required
//!   counting is unchanged.
//!
//! Capability discipline: before discharge, each configured
//! engine is probed on representative queries for the logics
//! the query needs (QF_LIA for Int-sorted count state, QF_BV
//! for bitvector state, the mixed logic when both occur). An
//! engine that cannot answer a needed logic — bitwuzla is
//! BV-only and refuses QF_LIA — fails loudly by name at
//! startup ([`SolverConfig::validate`]) or at the first
//! discharge needing it, never as a silent `Unknown`
//! mid-proof. Bitwuzla is therefore usable for BV-only query
//! sets (single-engine, or paired with another BV engine);
//! pairing it for Int-sorted discharge is a named
//! configuration error, ledgered in docs/FORMAL_C2.md.

use crate::proof_cache::ProofCache;
use crate::smt::{Expr, Query, Solver, SolverResult, Sort, Verdict};
use std::time::Duration;

/// A supported SMT-LIB subprocess engine.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EngineKind {
    Z3,
    Cvc5,
    Bitwuzla,
    Yices,
}

impl EngineKind {
    pub fn name(self) -> &'static str {
        match self {
            EngineKind::Z3 => "z3",
            EngineKind::Cvc5 => "cvc5",
            EngineKind::Bitwuzla => "bitwuzla",
            EngineKind::Yices => "yices",
        }
    }
    /// Default program name on PATH. Yices' SMT-LIB front
    /// end is `yices-smt2` (the `yices` binary speaks the
    /// native Yices language, not SMT-LIB).
    pub fn default_program(self) -> &'static str {
        match self {
            EngineKind::Yices => "yices-smt2",
            other => other.name(),
        }
    }
    /// Environment variable carrying a program-path override.
    pub fn path_env(self) -> &'static str {
        match self {
            EngineKind::Z3 => "RATCHET_FORMAL_Z3",
            EngineKind::Cvc5 => "RATCHET_FORMAL_CVC5",
            EngineKind::Bitwuzla => "RATCHET_FORMAL_BITWUZLA",
            EngineKind::Yices => "RATCHET_FORMAL_YICES",
        }
    }
    pub fn parse(s: &str) -> Result<EngineKind, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "z3" => Ok(EngineKind::Z3),
            "cvc5" => Ok(EngineKind::Cvc5),
            "bitwuzla" => Ok(EngineKind::Bitwuzla),
            "yices" => Ok(EngineKind::Yices),
            other => Err(format!(
                "unknown solver engine `{other}` (supported: z3, cvc5, bitwuzla, yices; named refusal)"
            )),
        }
    }
    /// Default argv for SMT-LIB on stdin with model output.
    pub fn default_args(self) -> Vec<String> {
        match self {
            EngineKind::Z3 => vec!["-in".into(), "-smt2".into()],
            EngineKind::Cvc5 => {
                vec!["--lang=smt2".into(), "--produce-models".into()]
            }
            EngineKind::Bitwuzla => vec!["--produce-models".into()],
            // yices-smt2 reads SMT-LIB on stdin as-is;
            // (get-model) in the query drives model output.
            EngineKind::Yices => vec![],
        }
    }
}

/// One configured engine: kind + program path (+ argv override).
#[derive(Clone, Debug)]
pub struct EngineConfig {
    pub kind: EngineKind,
    pub program: String,
    pub args: Vec<String>,
}

impl EngineConfig {
    /// Engine at its default program name, with the path-env
    /// override applied when set.
    pub fn new(kind: EngineKind) -> EngineConfig {
        let program =
            std::env::var(kind.path_env()).unwrap_or_else(|_| kind.default_program().to_string());
        EngineConfig {
            kind,
            program,
            args: kind.default_args(),
        }
    }
    pub fn with_program(kind: EngineKind, program: impl Into<String>) -> EngineConfig {
        EngineConfig {
            kind,
            program: program.into(),
            args: kind.default_args(),
        }
    }
    pub fn solver(&self, timeout: Duration) -> Solver {
        Solver {
            name: self.kind.name().to_string(),
            program: self.program.clone(),
            args: self.args.clone(),
            kind: Some(self.kind),
            timeout: Some(timeout),
        }
    }
}

/// How many engines must agree on a definite verdict.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AgreementPolicy {
    /// Standing ruling (default; engine-pair re-ruling
    /// 2026-12-25): any two independent engines agreeing on
    /// a definite verdict -- distinct engine kinds, not a
    /// named pair -- and definite disagreement between any
    /// two is a hard failure.
    PairRequired,
    /// Explicit user configuration: exactly one engine; its
    /// definite verdict stands alone. Named in every result
    /// summary so a single-engine verdict is never mistaken
    /// for a pair verdict.
    SingleEngine,
}

impl AgreementPolicy {
    pub fn name(self) -> &'static str {
        match self {
            AgreementPolicy::PairRequired => "pair",
            AgreementPolicy::SingleEngine => "single",
        }
    }
    pub fn parse(s: &str) -> Result<AgreementPolicy, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "pair" | "pair-required" => Ok(AgreementPolicy::PairRequired),
            "single" | "single-engine" => Ok(AgreementPolicy::SingleEngine),
            other => Err(format!(
                "unknown agreement policy `{other}` (expected pair|single; named refusal)"
            )),
        }
    }
}

/// Logics a query needs, from its free-variable sorts. This is
/// exactly the logic selection `Query::to_smtlib` performs.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct QueryNeeds {
    pub lia: bool,
    pub bv: bool,
    /// Unbounded quantifiers or recursive definitions:
    /// non-QF logic (ALL), capability-probed per engine.
    pub quantified: bool,
    /// Mutually recursive definitions (`define-funs-rec`):
    /// some engines accept define-fun-rec but refuse the
    /// mutual form, so this is probed separately.
    pub mutual_rec: bool,
    /// Inductive datatypes (`declare-datatypes`): probed
    /// separately; some engines refuse datatype sorts.
    pub datatypes: bool,
    /// Floating-point theory (`QF_FP`, or `QF_BVFP` when
    /// `bv` also holds): probed separately; yices has no
    /// FP theory and refuses the logic by name.
    pub fp: bool,
}

impl QueryNeeds {
    pub fn of_query(q: &Query) -> QueryNeeds {
        let mut vars = std::collections::BTreeMap::new();
        for a in &q.asserts {
            a.free_vars(&mut vars);
        }
        QueryNeeds {
            lia: vars.values().any(|s| *s == Sort::Int),
            bv: vars.values().any(|s| matches!(s, Sort::Bv(_))),
            quantified: q.asserts.iter().any(|a| a.has_quantifier())
                || q.defs
                    .iter()
                    .any(|d| d.recursive || d.body.has_quantifier()),
            mutual_rec: q.has_mutual_recursion(),
            datatypes: !q.datatypes.is_empty(),
            fp: false,
        }
    }
    /// Needs for an SMT-LIB logic name (translator queries
    /// carry their own `(set-logic ...)`; the capability gate
    /// still needs the classification). Unknown logics are a
    /// named refusal, never a guess.
    pub fn from_logic_name(logic: &str) -> Result<QueryNeeds, String> {
        match logic {
            "QF_BV" => Ok(QueryNeeds {
                lia: false,
                bv: true,
                quantified: false,
                mutual_rec: false,
                datatypes: false,
                fp: false,
            }),
            "QF_LIA" | "QF_NIA" => Ok(QueryNeeds {
                lia: true,
                bv: false,
                quantified: false,
                mutual_rec: false,
                datatypes: false,
                fp: false,
            }),
            "QF_AUFBVLIA" | "QF_AUFBVNIA" => Ok(QueryNeeds {
                lia: true,
                bv: true,
                quantified: false,
                mutual_rec: false,
                datatypes: false,
                fp: false,
            }),
            "ALL" => Ok(QueryNeeds {
                lia: true,
                bv: true,
                quantified: true,
                mutual_rec: false,
                datatypes: false,
                fp: false,
            }),
            "QF_FP" => Ok(QueryNeeds {
                lia: false,
                bv: false,
                quantified: false,
                mutual_rec: false,
                datatypes: false,
                fp: true,
            }),
            "QF_BVFP" => Ok(QueryNeeds {
                lia: false,
                bv: true,
                quantified: false,
                mutual_rec: false,
                datatypes: false,
                fp: true,
            }),
            other => Err(format!("unknown SMT logic `{other}` (named refusal)")),
        }
    }

    pub fn logic_name(self) -> &'static str {
        if self.fp {
            return if self.bv { "QF_BVFP" } else { "QF_FP" };
        }
        if self.datatypes || self.quantified {
            return "ALL";
        }
        match (self.lia, self.bv) {
            (true, true) => "QF_AUFBVLIA",
            (true, false) => "QF_LIA",
            _ => "QF_BV",
        }
    }
    fn describe(self) -> String {
        if self.fp {
            return if self.bv {
                "floating-point + bitvector (QF_BVFP)".into()
            } else {
                "floating-point (QF_FP)".into()
            };
        }
        if self.datatypes {
            return "inductive datatype (declare-datatypes, ALL)".into();
        }
        if self.mutual_rec {
            return "mutually recursive (define-funs-rec, ALL)".into();
        }
        if self.quantified {
            return "quantified/recursive (ALL)".into();
        }
        match (self.lia, self.bv) {
            (true, true) => "Int-sorted + bitvector (QF_AUFBVLIA)".into(),
            (true, false) => "Int-sorted (QF_LIA)".into(),
            _ => "bitvector (QF_BV)".into(),
        }
    }
}

/// Probed capability of one engine. `detail` carries the
/// engine's own refusal text when a logic is unsupported, so
/// the ledger can name the reason, not just the outcome.
#[derive(Clone, Debug)]
pub struct EngineCapabilities {
    pub kind: EngineKind,
    pub program: String,
    pub available: bool,
    pub qf_bv: bool,
    pub qf_lia: bool,
    pub mixed: bool,
    pub quantified: bool,
    pub mutual_rec: bool,
    pub datatypes: bool,
    pub fp: bool,
    pub detail: String,
}

impl EngineCapabilities {
    pub fn supports(&self, needs: QueryNeeds) -> bool {
        if needs.fp {
            return self.fp;
        }
        if needs.datatypes {
            return self.datatypes;
        }
        if needs.mutual_rec {
            return self.mutual_rec;
        }
        if needs.quantified {
            return self.quantified;
        }
        match (needs.lia, needs.bv) {
            (true, true) => self.mixed,
            (true, false) => self.qf_lia,
            _ => self.qf_bv,
        }
    }
}

/// Solver selection: engines, per-query timeout, agreement
/// policy. The public configuration surface; the legacy
/// `check_both` / `solver_gate` entry points are this config
/// read from the environment.
#[derive(Clone, Debug)]
pub struct SolverConfig {
    pub engines: Vec<EngineConfig>,
    pub timeout: Duration,
    pub policy: AgreementPolicy,
    /// Opt-in proof cache (default `None` = uncached).
    /// Clones share the cache and its counters.
    pub proof_cache: Option<ProofCache>,
}

impl Default for SolverConfig {
    fn default() -> Self {
        SolverConfig::default_pair()
    }
}

impl SolverConfig {
    /// Standing default: z3 + cvc5, pair-required, 120 s.
    /// Path-env overrides apply; selection does not change.
    pub fn default_pair() -> SolverConfig {
        SolverConfig {
            engines: vec![
                EngineConfig::new(EngineKind::Z3),
                EngineConfig::new(EngineKind::Cvc5),
            ],
            timeout: Duration::from_secs(120),
            policy: AgreementPolicy::PairRequired,
            proof_cache: None,
        }
    }

    pub fn single(kind: EngineKind) -> SolverConfig {
        SolverConfig {
            engines: vec![EngineConfig::new(kind)],
            timeout: Duration::from_secs(120),
            policy: AgreementPolicy::SingleEngine,
            proof_cache: None,
        }
    }

    pub fn with_timeout(mut self, timeout: Duration) -> SolverConfig {
        self.timeout = timeout;
        self
    }

    /// Enable the proof cache for discharges under this
    /// config (see [`crate::proof_cache`]).
    pub fn with_proof_cache(mut self, cache: ProofCache) -> SolverConfig {
        self.proof_cache = Some(cache);
        self
    }

    /// Read configuration from the process environment.
    /// Unset selection variables reproduce the standing
    /// default exactly; a malformed selection is a named
    /// error, never a silent fallback.
    pub fn from_env() -> Result<SolverConfig, String> {
        Self::from_env_map(&|k| std::env::var(k).ok())
    }

    /// [`SolverConfig::from_env`] over an explicit lookup, so
    /// config parsing is testable without mutating the
    /// process environment.
    pub fn from_env_map(get: &dyn Fn(&str) -> Option<String>) -> Result<SolverConfig, String> {
        let mut cfg = SolverConfig::default_pair();
        // Path overrides first (compat: these alone never
        // change selection or policy).
        for e in &mut cfg.engines {
            if let Some(p) = get(e.kind.path_env()) {
                e.program = p;
            }
        }
        if let Some(sel) = get("RATCHET_FORMAL_SOLVERS") {
            let mut engines = Vec::new();
            for part in sel.split(',') {
                if part.trim().is_empty() {
                    continue;
                }
                let kind = EngineKind::parse(part)?;
                if engines.iter().any(|e: &EngineConfig| e.kind == kind) {
                    return Err(format!(
                        "RATCHET_FORMAL_SOLVERS lists {} twice (named refusal)",
                        kind.name()
                    ));
                }
                let mut e = EngineConfig::new(kind);
                if let Some(p) = get(kind.path_env()) {
                    e.program = p;
                }
                engines.push(e);
            }
            if engines.is_empty() {
                return Err("RATCHET_FORMAL_SOLVERS is empty (named refusal)".into());
            }
            cfg.engines = engines;
            // Selecting exactly one engine without naming a
            // policy is still pair-required by default: the
            // policy check below then refuses by name rather
            // than silently weakening to single-engine.
        }
        if let Some(p) = get("RATCHET_FORMAL_AGREEMENT") {
            cfg.policy = AgreementPolicy::parse(&p)?;
        }
        if let Some(c) = get("RATCHET_FORMAL_PROOF_CACHE") {
            cfg.proof_cache = match c.trim() {
                "off" => None,
                "memory" => Some(ProofCache::memory_only()),
                "" => {
                    return Err(
                        "RATCHET_FORMAL_PROOF_CACHE is empty (expected a directory, `memory`, or `off`; named refusal)"
                            .into(),
                    )
                }
                dir => Some(ProofCache::new(dir)),
            };
        }
        if let Some(t) = get("RATCHET_FORMAL_SOLVER_TIMEOUT_SECS") {
            let secs: u64 = t.trim().parse().map_err(|_| {
                format!(
                    "RATCHET_FORMAL_SOLVER_TIMEOUT_SECS=`{t}` is not a number of seconds (named refusal)"
                )
            })?;
            cfg.timeout = Duration::from_secs(secs);
        }
        cfg.check_shape()?;
        Ok(cfg)
    }

    /// Structural validity: engine count vs policy. Checked at
    /// construction-from-env and again at discharge, so a
    /// hand-built config cannot smuggle a policy violation.
    pub fn check_shape(&self) -> Result<(), String> {
        // Independence: the same engine kind twice is one
        // engine, however it is configured -- it cannot
        // satisfy pair-required by agreeing with itself.
        for (i, e) in self.engines.iter().enumerate() {
            if self.engines[..i].iter().any(|o| o.kind == e.kind) {
                return Err(format!(
                    "solver engine {} configured twice: pair-required needs two independent engines (named refusal)",
                    e.kind.name()
                ));
            }
        }
        match self.policy {
            AgreementPolicy::PairRequired if self.engines.len() < 2 => Err(
                format!(
                    "agreement policy pair-required needs at least two engines, configured: [{}] (set RATCHET_FORMAL_AGREEMENT=single to run one engine explicitly; named refusal)",
                    self.engine_names()
                ),
            ),
            AgreementPolicy::SingleEngine if self.engines.len() != 1 => Err(
                format!(
                    "agreement policy single-engine needs exactly one engine, configured: [{}] (named refusal)",
                    self.engine_names()
                ),
            ),
            _ => Ok(()),
        }
    }

    pub fn engine_names(&self) -> String {
        self.engines
            .iter()
            .map(|e| e.kind.name())
            .collect::<Vec<_>>()
            .join(", ")
    }

    /// One-line summary naming engines + policy, for verdict
    /// tables (a single-engine verdict must read as one).
    pub fn describe(&self) -> String {
        let cache = match &self.proof_cache {
            Some(c) => format!(", {}", c.describe()),
            None => String::new(),
        };
        format!(
            "solvers [{}], agreement {}, timeout {}s{cache}",
            self.engine_names(),
            self.policy.name(),
            self.timeout.as_secs()
        )
    }

    /// The counted pair-required verdict over discharge
    /// results, per the 2026-12-25 engine-pair ruling:
    /// `Some(true)` (SAT) / `Some(false)` (UNSAT) when at
    /// least two independent engines return that definite
    /// verdict and no engine returns the opposite definite
    /// verdict. Unknown legs neither count nor veto. One
    /// definite leg alone is `None` -- never proven.
    /// (Definite disagreement is already a hard `Err` in
    /// discharge; this also returns `None` for it so a
    /// caller inspecting raw results cannot count it.)
    pub fn agreed_verdict(results: &[SolverResult]) -> Option<bool> {
        let mut sat = 0usize;
        let mut unsat = 0usize;
        for r in results {
            if r.is_sat() {
                sat += 1;
            } else if r.is_unsat() {
                unsat += 1;
            }
        }
        match (sat, unsat) {
            (n, 0) if n >= 2 => Some(true),
            (0, n) if n >= 2 => Some(false),
            _ => None,
        }
    }

    /// Probe every configured engine on representative
    /// SAT + UNSAT queries per logic. Probing runs the real
    /// subprocess dialect (the same SMT-LIB emission as
    /// discharge), so a pass means the engine answers this
    /// crate's queries, not just that the binary exists.
    pub fn probe(&self) -> Vec<EngineCapabilities> {
        self.engines.iter().map(|e| self.probe_engine(e)).collect()
    }

    fn probe_engine(&self, e: &EngineConfig) -> EngineCapabilities {
        // Capability is a property of the engine binary +
        // argv, not of the query: cache per process so the
        // per-discharge gate costs no subprocesses after the
        // first probe of each configured engine.
        use std::sync::{Mutex, OnceLock};
        static CACHE: OnceLock<Mutex<Vec<EngineCapabilities>>> = OnceLock::new();
        let cache = CACHE.get_or_init(|| Mutex::new(Vec::new()));
        if let Ok(guard) = cache.lock() {
            if let Some(c) = guard
                .iter()
                .find(|c| c.kind == e.kind && c.program == e.program)
            {
                return c.clone();
            }
        }
        let caps = self.probe_engine_uncached(e);
        if let Ok(mut guard) = cache.lock() {
            guard.push(caps.clone());
        }
        caps
    }

    fn probe_engine_uncached(&self, e: &EngineConfig) -> EngineCapabilities {
        let solver = e.solver(self.timeout.min(Duration::from_secs(30)));
        if !solver.available() {
            return EngineCapabilities {
                kind: e.kind,
                program: e.program.clone(),
                available: false,
                qf_bv: false,
                qf_lia: false,
                mixed: false,
                quantified: false,
                mutual_rec: false,
                datatypes: false,
                fp: false,
                detail: format!(
                    "{} not found (set {} or PATH)",
                    e.kind.name(),
                    e.kind.path_env()
                ),
            };
        }
        let mut detail = String::new();
        let mut run = |needs: QueryNeeds| -> bool {
            for (q, want_sat) in representative_queries(needs) {
                match solver.check(&q) {
                    Ok(r) if want_sat && r.is_sat() => {}
                    Ok(r) if !want_sat && r.is_unsat() => {}
                    Ok(r) => {
                        detail = format!(
                            "{} {} probe: expected {}, got {:?}",
                            e.kind.name(),
                            needs.logic_name(),
                            if want_sat { "sat" } else { "unsat" },
                            r.verdict
                        );
                        return false;
                    }
                    Err(msg) => {
                        detail = format!(
                            "{} {} probe refused: {msg}",
                            e.kind.name(),
                            needs.logic_name()
                        );
                        return false;
                    }
                }
            }
            true
        };
        let qf_bv = run(QueryNeeds {
            lia: false,
            bv: true,
            quantified: false,
            mutual_rec: false,
            datatypes: false,
            fp: false,
        });
        let qf_lia = run(QueryNeeds {
            lia: true,
            bv: false,
            quantified: false,
            mutual_rec: false,
            datatypes: false,
            fp: false,
        });
        let mixed = run(QueryNeeds {
            lia: true,
            bv: true,
            quantified: false,
            mutual_rec: false,
            datatypes: false,
            fp: false,
        });
        let quantified = run(QueryNeeds {
            lia: false,
            bv: false,
            quantified: true,
            mutual_rec: false,
            datatypes: false,
            fp: false,
        });
        let mutual_rec = run(QueryNeeds {
            lia: false,
            bv: false,
            quantified: true,
            mutual_rec: true,
            datatypes: false,
            fp: false,
        });
        let datatypes = run(QueryNeeds {
            lia: false,
            bv: false,
            quantified: true,
            mutual_rec: false,
            datatypes: true,
            fp: false,
        });
        // FP probe: raw SMT-LIB text (the Query AST has no
        // FP sort; crate::float emits its own text). The
        // representative pair covers QF_BVFP -- FP arithmetic
        // plus a BV reinterpret conversion -- so a pass
        // covers both QF_FP and the mixed logic. SAT leg:
        // commutativity instance; UNSAT leg: +0/-0 are
        // SMT-distinct, so asserting their SMT equality is
        // unsatisfiable in a correct FP theory.
        let fp = {
            let sat_text = "(set-logic QF_BVFP)\n\
                (declare-const probe_fx (_ FloatingPoint 8 24))\n\
                (declare-const probe_fb (_ BitVec 32))\n\
                (assert (fp.eq (fp.add RNE probe_fx ((_ to_fp 8 24) probe_fb)) \
                                 (fp.add RNE ((_ to_fp 8 24) probe_fb) probe_fx)))\n\
                (check-sat)\n(get-model)\n";
            let unsat_text = "(set-logic QF_FP)\n\
                (declare-const probe_fx (_ FloatingPoint 8 24))\n\
                (assert (= probe_fx probe_fx))\n\
                (assert (= (_ +zero 8 24) (_ -zero 8 24)))\n\
                (check-sat)\n(get-model)\n";
            let mut ok = true;
            for (text, want_sat) in [(sat_text, true), (unsat_text, false)] {
                match solver.check_smtlib(text) {
                    Ok(r) if want_sat && r.is_sat() => {}
                    Ok(r) if !want_sat && r.is_unsat() => {}
                    Ok(r) => {
                        detail = format!(
                            "{} QF_BVFP probe: expected {}, got {:?}",
                            e.kind.name(),
                            if want_sat { "sat" } else { "unsat" },
                            r.verdict
                        );
                        ok = false;
                        break;
                    }
                    Err(msg) => {
                        detail = format!(
                            "{} QF_BVFP probe refused: {msg}",
                            e.kind.name()
                        );
                        ok = false;
                        break;
                    }
                }
            }
            ok
        };
        EngineCapabilities {
            kind: e.kind,
            program: e.program.clone(),
            available: true,
            qf_bv,
            qf_lia,
            mixed,
            quantified,
            mutual_rec,
            datatypes,
            fp,
            detail,
        }
    }

    /// Startup capability gate: every configured engine must
    /// be present and support `needs`. Failure names the
    /// engine, the logic, and the engine's own refusal.
    pub fn validate(&self, needs: QueryNeeds) -> Result<Vec<EngineCapabilities>, String> {
        self.check_shape()?;
        let caps = self.probe();
        for c in &caps {
            if !c.available {
                return Err(format!(
                    "solver {} unavailable: {} (named failure at startup)",
                    c.kind.name(),
                    c.detail
                ));
            }
            if !c.supports(needs) {
                return Err(format!(
                    "solver {} does not support {} queries needed by this discharge: {} (configure a {}-capable engine or restrict the query set; named failure at startup, not mid-discharge)",
                    c.kind.name(),
                    needs.describe(),
                    c.detail,
                    needs.logic_name()
                ));
            }
        }
        Ok(caps)
    }

    /// Discharge one query under this configuration.
    ///
    /// Capability is checked first (probe per engine for the
    /// query's logics): an incapable engine is a named
    /// `Err`, never an `Unknown` verdict. Absent engines
    /// yield `Unknown` results (skip discipline; callers
    /// gate on availability / `RATCHET_FORMAL_REQUIRE_SOLVERS`
    /// as before). Definite disagreement under pair-required
    /// is a named `Err` carrying both verdicts.
    pub fn check(&self, q: &Query) -> Result<Vec<SolverResult>, String> {
        self.discharge(QueryNeeds::of_query(q), &q.to_smtlib())
    }

    /// Discharge a pre-emitted SMT-LIB query text under this
    /// configuration (Tier 3 step 5 translator queries).
    /// `needs` names the logics the text uses, for the same
    /// capability gate `check` applies; pair-required
    /// agreement and absent-solver skip discipline are
    /// identical. The verdict class is the caller's to name
    /// (translator queries are `lean+smt`: Lean-stated spec,
    /// SMT-trusted discharge, no reconstruction claimed).
    pub fn check_smtlib(&self, text: &str, needs: QueryNeeds) -> Result<Vec<SolverResult>, String> {
        self.discharge(needs, text)
    }

    fn discharge(
        &self,
        needs: QueryNeeds,
        text: &str,
    ) -> Result<Vec<SolverResult>, String> {
        self.check_shape()?;
        // Phase 1: proof-cache lookup per leg. A hit is a
        // definite verdict for this exact query text from
        // this engine kind + argv (+ version, when the
        // present engine reports one). It discharges even
        // if the engine is now absent, named `cached` on
        // the result; pair counting below is unchanged.
        let mut slots: Vec<Option<SolverResult>> = Vec::new();
        for e in &self.engines {
            let hit = self.proof_cache.as_ref().and_then(|cache| {
                let version = engine_version(e);
                cache.lookup(e, version.as_deref(), text)
            });
            slots.push(hit.map(|verdict| SolverResult {
                solver: e.kind.name().to_string(),
                verdict,
                elapsed: Duration::ZERO,
                cached: true,
            }));
        }
        // Phase 2: capability gate for present engines that
        // missed, before any fresh discharge (absent engines
        // keep the skip discipline; present-but-incapable
        // is the loud failure).
        for (e, slot) in self.engines.iter().zip(slots.iter()) {
            if slot.is_some() {
                continue;
            }
            let solver = e.solver(self.timeout);
            if solver.available() {
                let caps = self.probe_engine(e);
                if !caps.supports(needs) {
                    return Err(format!(
                        "solver {} does not support {} queries: {} (named failure before discharge)",
                        e.kind.name(),
                        needs.describe(),
                        caps.detail
                    ));
                }
            }
        }
        // Phase 3: fresh discharge of misses; store
        // definite legs only (the cache refuses Unknown
        // itself; a store failure is named, the cache was
        // explicitly enabled).
        let mut results = Vec::new();
        for (e, slot) in self.engines.iter().zip(slots) {
            if let Some(r) = slot {
                results.push(r);
                continue;
            }
            let solver = e.solver(self.timeout);
            let r = if solver.available() {
                solver
                    .check_smtlib(text)
                    .unwrap_or_else(|msg| SolverResult {
                        solver: e.kind.name().to_string(),
                        verdict: Verdict::Unknown(msg),
                        elapsed: Duration::ZERO,
                        cached: false,
                    })
            } else {
                SolverResult {
                    solver: e.kind.name().to_string(),
                    verdict: Verdict::Unknown(format!(
                        "solver absent: {} (SKIP, not a verdict)",
                        e.program
                    )),
                    elapsed: Duration::ZERO,
                    cached: false,
                }
            };
            if let Some(cache) = &self.proof_cache {
                if r.is_sat() || r.is_unsat() {
                    let version = engine_version(e).unwrap_or_default();
                    cache.store(e, &version, text, &r.verdict)?;
                }
            }
            results.push(r);
        }
        if self.policy == AgreementPolicy::PairRequired {
            let definite: Vec<&SolverResult> = results
                .iter()
                .filter(|r| r.is_sat() || r.is_unsat())
                .collect();
            if let Some(first) = definite.first() {
                for other in &definite[1..] {
                    if other.is_sat() != first.is_sat() {
                        return Err(format!(
                            "solver disagreement: {}={:?} {}={:?} (definite disagreement is a hard failure)",
                            first.solver, first.verdict, other.solver, other.verdict
                        ));
                    }
                }
            }
        }
        Ok(results)
    }

    /// Are all configured engines present? Prints the
    /// explicit SKIP line per absent engine (never silent).
    pub fn available(&self) -> bool {
        let mut all = true;
        for e in &self.engines {
            if !e.solver(self.timeout).available() {
                eprintln!(
                    "SKIP: {} not found (set {} or PATH); formal discharge not run",
                    e.kind.name(),
                    e.kind.path_env()
                );
                all = false;
            }
        }
        all
    }
}

/// Present engine's version string (`<program> --version`,
/// stdout+stderr trimmed), memoized per program file
/// (path + mtime + size, so a binary replaced mid-process
/// is re-probed and its cached legs stale out). `None`
/// when the program cannot be run or
/// reports nothing: the proof cache then accepts the
/// recorded version (absent-engine restore), and a fresh
/// definite leg is stored under the empty version, which
/// any later present engine's version stales out.
fn engine_version(e: &EngineConfig) -> Option<String> {
    use std::sync::{Mutex, OnceLock};
    static CACHE: OnceLock<Mutex<Vec<(String, Option<String>)>>> = OnceLock::new();
    let cache = CACHE.get_or_init(|| Mutex::new(Vec::new()));
    let stamp = std::fs::metadata(&e.program)
        .map(|m| {
            let mtime = m
                .modified()
                .ok()
                .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                .map(|d| d.as_nanos())
                .unwrap_or(0);
            format!("{}@{mtime}/{}", e.program, m.len())
        })
        .unwrap_or_else(|_| e.program.clone());
    if let Ok(guard) = cache.lock() {
        if let Some((_, v)) = guard.iter().find(|(p, _)| p == &stamp) {
            return v.clone();
        }
    }
    let version = std::process::Command::new(&e.program)
        .arg("--version")
        .output()
        .ok()
        .and_then(|out| {
            let mut s = String::from_utf8_lossy(&out.stdout).trim().to_string();
            if s.is_empty() {
                s = String::from_utf8_lossy(&out.stderr).trim().to_string();
            }
            if s.is_empty() {
                None
            } else {
                Some(s)
            }
        });
    if let Ok(mut guard) = cache.lock() {
        guard.push((stamp, version.clone()));
    }
    version
}

/// Representative SAT + UNSAT queries per logic, emitted
/// through the same `Query` path as real discharge.
fn representative_queries(needs: QueryNeeds) -> Vec<(Query, bool)> {
    let mut sat = Query::new();
    let mut unsat = Query::new();
    if needs.bv {
        let x = Expr::bv_var("probe_x", 8);
        sat.assert(Expr::eq(x.clone(), Expr::bv(3, 8)));
        unsat.assert(Expr::eq(x.clone(), Expr::bv(3, 8)));
        unsat.assert(Expr::eq(x, Expr::bv(4, 8)));
    }
    if needs.lia {
        let y = Expr::int_var("probe_y");
        sat.assert(Expr::ugt(y.clone(), Expr::int(3)));
        unsat.assert(Expr::ugt(y.clone(), Expr::int(3)));
        unsat.assert(Expr::ult(y, Expr::int(2)));
    }
    if needs.mutual_rec {
        // define-funs-rec probe: mutually recursive
        // even/odd over BV8, through the same Query emission
        // as real discharge. Both legs are UNSAT-form: cvc5
        // proves UNSAT through recursive definitions but
        // returns Unknown on SAT (no model search through
        // define-funs-rec), and contract discharge asserts
        // the negation, so UNSAT legs are the capability
        // that matters.
        let n = Expr::bv_var("n", 8);
        let dec = Expr::sub(n.clone(), Expr::bv(1, 8));
        let is_zero = Expr::eq(n.clone(), Expr::bv(0, 8));
        let even = crate::smt::FunDef {
            name: "probe_is_even".into(),
            params: vec![("n".into(), Sort::Bv(8))],
            body: Expr::ite(
                is_zero.clone(),
                Expr::Bool(true),
                Expr::App("probe_is_odd".into(), vec![dec.clone()], Sort::Bool),
            ),
            recursive: true,
            datatypes: Vec::new(),
        };
        let odd = crate::smt::FunDef {
            name: "probe_is_odd".into(),
            params: vec![("n".into(), Sort::Bv(8))],
            body: Expr::ite(
                is_zero,
                Expr::Bool(false),
                Expr::App("probe_is_even".into(), vec![dec], Sort::Bool),
            ),
            recursive: true,
            datatypes: Vec::new(),
        };
        sat.define(even.clone());
        sat.define(odd.clone());
        sat.assert(Expr::App(
            "probe_is_odd".into(),
            vec![Expr::bv(4, 8)],
            Sort::Bool,
        ));
        unsat.define(even);
        unsat.define(odd);
        unsat.assert(Expr::App("probe_is_even".into(), vec![Expr::bv(4, 8)], Sort::Bool).not());
        return vec![(sat, false), (unsat, false)];
    }
    if needs.datatypes {
        // Datatype probe: recursive list, constructor
        // distinctness + selector projection. UNSAT-form
        // legs (discharge asserts negations).
        let dt = crate::smt::DataTypeDef::new(
            "ProbeList",
            vec![
                ("ProbeList_Nil".into(), Vec::new()),
                (
                    "ProbeList_Cons".into(),
                    vec![
                        ("ProbeList_Cons_0".into(), Sort::Bv(8)),
                        ("ProbeList_Cons_1".into(), Sort::Data("ProbeList")),
                    ],
                ),
            ],
        )
        .expect("probe datatype");
        let nil = dt.construct("ProbeList_Nil", Vec::new()).unwrap();
        let cons = dt
            .construct("ProbeList_Cons", vec![Expr::bv(7, 8), nil.clone()])
            .unwrap();
        sat.define_datatype(dt.clone());
        sat.assert(Expr::eq(cons.clone(), nil.clone()).not());
        unsat.define_datatype(dt.clone());
        unsat.assert(Expr::eq(
            dt.select("ProbeList_Cons", 0, cons).unwrap(),
            Expr::bv(8, 8),
        ));
        return vec![(sat, true), (unsat, false)];
    }
    if needs.quantified {
        let j = Expr::int_var("probe_j");
        sat.assert(Expr::forall(
            vec![("probe_j".into(), Sort::Int)],
            Expr::implies(
                Expr::uge(j.clone(), Expr::int(0)),
                Expr::uge(Expr::add(j.clone(), j.clone()), j),
            ),
        ));
        let i = Expr::int_var("probe_i");
        unsat.assert(Expr::forall(
            vec![("probe_i".into(), Sort::Int)],
            Expr::uge(Expr::add(i.clone(), i.clone()), i),
        ));
    }
    vec![(sat, true), (unsat, false)]
}
