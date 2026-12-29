//! Proof certificates: independently checkable evidence for
//! an SMT discharge, instead of trusting the pair of engines
//! that produced the verdict.
//!
//! A certificate (`ratchet.proof-cert/1` JSON) binds, by
//! SHA-256, the exact SMT-LIB query text, the counted
//! verdict, every engine leg (kind, program, argv, version,
//! verdict, proof-cache provenance), and the evidence each
//! leg carries:
//!
//! - SAT: the model. Checked by concrete replay against
//!   the query's assertions ([`check_certificate`] with the
//!   [`Query`]); a model that does not satisfy every assert
//!   is a named failure, never a verdict.
//! - UNSAT: the engine's proof text, captured at discharge
//!   (cvc5 Alethe, z3 native). The in-tree Alethe checker
//!   verifies the propositional/equality fragment step by
//!   step: assumptions must be query asserts (consumed
//!   once each), resolution is chain-checked pivot by
//!   pivot, reordering/contraction are set-checked,
//!   `symm`/`not_symm`/`trans`/`refl` are shape-checked,
//!   and the boolean tautology rules (`and_pos`, `or_pos`,
//!   `equiv_pos1`, ...) are brute-force checked over the
//!   clause's atoms. The final step must derive the empty
//!   clause. Any `trust`/`undefined`/unknown/theory step
//!   makes the leg **unchecked, named by rule and count** --
//!   the pinned cvc5 emits `undefined` steps for BV theory
//!   lemmas (and crashes on some LIA proof production), so
//!   a general BV/LIA proof is recorded, not claimed
//!   checked. Z3 native proofs have no in-tree checker and
//!   are likewise recorded-unchecked, named.
//! - UNSAT, Int/Bool fragment: a Lean export of the query
//!   (theorem `False` from the asserts, `omega` / Bool
//!   case split), kernel-checked by running Lean and
//!   gating `#print axioms` to
//!   {propext, Classical.choice, Quot.sound}
//!   ([`check_certificate_with_lean`]). BV sorts refuse the
//!   Lean export by name: `bv_decide` rests on a native
//!   axiom outside that gate, so it is not a kernel
//!   certificate here.
//!
//! Status discipline mirrors the rest of the formal layer:
//! `Checked` only when an evidence route fully verifies
//! (model replay, fully-verified Alethe, or Lean kernel);
//! `Unchecked` when the verdict stands on the engine pair
//! with the unchecked reason named; `Failed` on any
//! binding/agreement/replay/step violation. Unknown
//! verdicts refuse certification by name -- a timeout is a
//! fact about a budget, not a certificate. Pair-required
//! counting is unchanged: a certificate never upgrades a
//! single definite leg under pair policy, and definite
//! disagreement is a hard failure at capture and at check.

use crate::smt::{Expr, Query, Sort, Verdict};
use crate::solver::{AgreementPolicy, EngineKind, QueryNeeds, SolverConfig};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// Counted verdict a certificate carries. Definite only:
/// Unknown refuses certification by name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CertVerdict {
    Sat,
    Unsat,
}

impl CertVerdict {
    pub fn name(self) -> &'static str {
        match self {
            CertVerdict::Sat => "sat",
            CertVerdict::Unsat => "unsat",
        }
    }
    fn parse(s: &str) -> Result<CertVerdict, String> {
        match s {
            "sat" => Ok(CertVerdict::Sat),
            "unsat" => Ok(CertVerdict::Unsat),
            other => Err(format!(
                "proof certificate verdict `{other}` is not sat|unsat (named refusal)"
            )),
        }
    }
}

/// One engine leg of a certificate, with its evidence.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertLeg {
    pub engine: String,
    pub program: String,
    pub args: Vec<String>,
    pub version: String,
    /// `sat` | `unsat` | `unknown`.
    pub verdict: String,
    pub cached: bool,
    pub elapsed_ms: u64,
    /// SAT model (name -> value, booleans 0/1, Int values
    /// as two's-complement u128 exactly as `Verdict::Sat`
    /// carries them). Empty on UNSAT/Unknown legs.
    pub model: BTreeMap<String, u128>,
    /// `alethe` | `z3-native` when a proof was captured.
    pub proof_format: Option<String>,
    pub proof_text: Option<String>,
    pub proof_sha256: Option<String>,
    /// Why this leg carries no (checked) proof, when so.
    pub note: String,
}

impl CertLeg {
    pub fn is_sat(&self) -> bool {
        self.verdict == "sat"
    }
    pub fn is_unsat(&self) -> bool {
        self.verdict == "unsat"
    }
    pub fn is_definite(&self) -> bool {
        self.is_sat() || self.is_unsat()
    }
}

/// A proof certificate: query + counted verdict + legs +
/// evidence, hash-bound. JSON schema `ratchet.proof-cert/1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofCertificate {
    pub name: String,
    pub query_smtlib: String,
    pub query_sha256: String,
    pub verdict: CertVerdict,
    /// `pair` | `single`, as discharged.
    pub policy: String,
    pub legs: Vec<CertLeg>,
    /// Lean export of the query (Int/Bool fragment only),
    /// attached at capture when the fragment allows.
    pub lean_text: Option<String>,
    pub lean_sha256: Option<String>,
    pub notes: Vec<String>,
}

impl ProofCertificate {
    pub fn summary(&self) -> String {
        let legs: Vec<String> = self
            .legs
            .iter()
            .map(|l| {
                let proof = match &l.proof_format {
                    Some(f) => format!(", proof {f}"),
                    None => String::new(),
                };
                format!("{}={}{proof}", l.engine, l.verdict)
            })
            .collect();
        format!(
            "certificate `{}` {} ({} policy, legs [{}], query sha256 {}…)",
            self.name,
            self.verdict.name(),
            self.policy,
            legs.join(", "),
            &self.query_sha256[..self.query_sha256.len().min(12)]
        )
    }

    /// Structural validity: hashes bind, legs are distinct
    /// engines, definite legs agree with the counted
    /// verdict, and the counted verdict is earned under
    /// the named policy. Evidence checking is
    /// [`check_certificate`]; this is the shape gate both
    /// capture and import run.
    pub fn validate_shape(&self) -> Result<(), String> {
        if self.name.trim().is_empty() {
            return Err("proof certificate name is empty (named refusal)".into());
        }
        if self.query_smtlib.trim().is_empty() {
            return Err(format!(
                "proof certificate `{}` carries no query text (named refusal)",
                self.name
            ));
        }
        if sha256_hex(self.query_smtlib.as_bytes()) != self.query_sha256 {
            return Err(format!(
                "proof certificate `{}` query hash mismatch: text does not match recorded sha256 (tampered or corrupt; named failure)",
                self.name
            ));
        }
        if self.policy != "pair" && self.policy != "single" {
            return Err(format!(
                "proof certificate `{}` policy `{}` is not pair|single (named refusal)",
                self.name, self.policy
            ));
        }
        if self.legs.is_empty() {
            return Err(format!(
                "proof certificate `{}` has no engine legs (named refusal)",
                self.name
            ));
        }
        let mut engines = BTreeSet::new();
        let mut agreeing = 0usize;
        for leg in &self.legs {
            if !engines.insert(leg.engine.clone()) {
                return Err(format!(
                    "proof certificate `{}` lists engine {} twice: one engine cannot satisfy pair-required by agreeing with itself (named refusal)",
                    self.name, leg.engine
                ));
            }
            match leg.verdict.as_str() {
                "sat" | "unsat" => {
                    if leg.verdict != self.verdict.name() {
                        return Err(format!(
                            "proof certificate `{}` leg {}={} disagrees with counted verdict {} (definite disagreement is a hard failure)",
                            self.name,
                            leg.engine,
                            leg.verdict,
                            self.verdict.name()
                        ));
                    }
                    agreeing += 1;
                }
                "unknown" => {}
                other => {
                    return Err(format!(
                        "proof certificate `{}` leg {} verdict `{other}` is not sat|unsat|unknown (named refusal)",
                        self.name, leg.engine
                    ))
                }
            }
            if let (Some(text), Some(hash)) = (&leg.proof_text, &leg.proof_sha256) {
                if sha256_hex(text.as_bytes()) != *hash {
                    return Err(format!(
                        "proof certificate `{}` leg {} proof hash mismatch (tampered or corrupt; named failure)",
                        self.name, leg.engine
                    ));
                }
            }
            if leg.proof_text.is_some() != leg.proof_sha256.is_some()
                || leg.proof_text.is_some() != leg.proof_format.is_some()
            {
                return Err(format!(
                    "proof certificate `{}` leg {} proof format/text/hash are not all present or all absent (named refusal)",
                    self.name, leg.engine
                ));
            }
            if leg.is_sat() && self.verdict == CertVerdict::Unsat {
                return Err(format!(
                    "proof certificate `{}` leg {} is sat under an unsat certificate (hard failure)",
                    self.name, leg.engine
                ));
            }
        }
        let needed = if self.policy == "pair" { 2 } else { 1 };
        if agreeing < needed {
            return Err(format!(
                "proof certificate `{}` counted verdict {} rests on {agreeing} definite leg(s) under {} policy, needs {needed} (a single leg never counts under pair-required; named refusal)",
                self.name,
                self.verdict.name(),
                self.policy
            ));
        }
        if let (Some(text), Some(hash)) = (&self.lean_text, &self.lean_sha256) {
            if sha256_hex(text.as_bytes()) != *hash {
                return Err(format!(
                    "proof certificate `{}` Lean export hash mismatch (tampered or corrupt; named failure)",
                    self.name
                ));
            }
        }
        if self.lean_text.is_some() != self.lean_sha256.is_some() {
            return Err(format!(
                "proof certificate `{}` Lean text/hash are not both present or both absent (named refusal)",
                self.name
            ));
        }
        Ok(())
    }
}

/// Outcome of independently checking a certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CertCheckStatus {
    /// An evidence route fully verified.
    Checked,
    /// Verdict stands on the engine pair; the unchecked
    /// reason is named, never folded into Checked.
    Unchecked,
    /// Binding, agreement, replay, or proof-step violation.
    Failed,
}

impl CertCheckStatus {
    pub fn name(self) -> &'static str {
        match self {
            CertCheckStatus::Checked => "checked",
            CertCheckStatus::Unchecked => "unchecked",
            CertCheckStatus::Failed => "failed",
        }
    }
}

/// Independent-check report for one certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertCheckReport {
    pub status: CertCheckStatus,
    pub verdict: CertVerdict,
    pub policy: String,
    /// Legs whose evidence fully verified.
    pub checked_legs: Vec<String>,
    pub unchecked_reasons: Vec<String>,
    pub failures: Vec<String>,
    /// Alethe rule census over every captured Alethe proof.
    pub rule_census: BTreeMap<String, usize>,
    /// `trust`/`undefined` steps across captured proofs.
    pub trust_steps: usize,
    /// Total Alethe steps examined.
    pub steps: usize,
    pub model_replayed: bool,
    pub lean_checked: bool,
    pub lean_axioms: Vec<String>,
}

impl CertCheckReport {
    pub fn checked(&self) -> bool {
        self.status == CertCheckStatus::Checked
    }
    pub fn summary(&self) -> String {
        let mut parts = vec![format!(
            "{} {} ({} policy)",
            self.status.name(),
            self.verdict.name(),
            self.policy
        )];
        if !self.checked_legs.is_empty() {
            parts.push(format!("checked legs [{}]", self.checked_legs.join(", ")));
        }
        if self.model_replayed {
            parts.push("model replayed".into());
        }
        if self.lean_checked {
            parts.push(format!(
                "lean kernel, axioms [{}]",
                self.lean_axioms.join(", ")
            ));
        }
        if self.steps > 0 {
            parts.push(format!(
                "alethe {} steps, {} trust/undefined",
                self.steps, self.trust_steps
            ));
        }
        for r in &self.unchecked_reasons {
            parts.push(format!("unchecked: {r}"));
        }
        for f in &self.failures {
            parts.push(format!("failed: {f}"));
        }
        parts.join("; ")
    }
}

/// Discharge `query` under `cfg` and capture a certificate:
/// pair-required counting unchanged, proof text captured
/// per UNSAT leg where the engine produces one, Lean
/// export attached for the Int/Bool fragment. A discharge
/// with no counted definite verdict refuses by name.
pub fn certify_query(
    cfg: &SolverConfig,
    name: &str,
    query: &Query,
) -> Result<ProofCertificate, String> {
    let text = query.to_smtlib();
    let mut cert = certify_text(cfg, name, &text, QueryNeeds::of_query(query))?;
    if cert.verdict == CertVerdict::Unsat {
        match lean_export_query(name, query) {
            Ok(lean) => {
                cert.lean_sha256 = Some(sha256_hex(lean.as_bytes()));
                cert.lean_text = Some(lean);
            }
            Err(reason) => cert.notes.push(format!("no Lean export: {reason}")),
        }
    }
    cert.validate_shape()?;
    Ok(cert)
}

/// [`certify_query`] over pre-emitted SMT-LIB text. No
/// [`Query`] rides along, so a SAT model cannot be
/// replay-checked from the certificate alone and no Lean
/// export is generated; both are named at check time.
pub fn certify_smtlib(
    cfg: &SolverConfig,
    name: &str,
    text: &str,
    needs: QueryNeeds,
) -> Result<ProofCertificate, String> {
    certify_text(cfg, name, text, needs)
}

fn certify_text(
    cfg: &SolverConfig,
    name: &str,
    text: &str,
    needs: QueryNeeds,
) -> Result<ProofCertificate, String> {
    if name.trim().is_empty() {
        return Err("proof certificate name is empty (named refusal)".into());
    }
    let results = cfg.check_smtlib(text, needs)?;
    let verdict = counted_verdict(cfg, &results).ok_or_else(|| {
        let legs: Vec<String> = results
            .iter()
            .map(|r| format!("{}={:?}", r.solver, r.verdict))
            .collect();
        format!(
            "certificate `{name}` refused: no counted definite verdict under {} policy (legs [{}]); Unknown is a fact about a budget, not a certificate (named refusal)",
            cfg.policy.name(),
            legs.join(", ")
        )
    })?;
    let mut legs = Vec::new();
    for (engine, result) in cfg.engines.iter().zip(results.iter()) {
        let (verdict_name, model) = match &result.verdict {
            Verdict::Sat(m) => ("sat", m.clone()),
            Verdict::Unsat => ("unsat", BTreeMap::new()),
            Verdict::Unknown(_) => ("unknown", BTreeMap::new()),
        };
        let mut leg = CertLeg {
            engine: engine.kind.name().to_string(),
            program: engine.program.clone(),
            args: engine.args.clone(),
            version: engine_version(&engine.program).unwrap_or_default(),
            verdict: verdict_name.to_string(),
            cached: result.cached,
            elapsed_ms: result.elapsed.as_millis() as u64,
            model,
            proof_format: None,
            proof_text: None,
            proof_sha256: None,
            note: String::new(),
        };
        if verdict == CertVerdict::Unsat && leg.is_unsat() {
            capture_proof(
                cfg,
                engine.kind,
                &engine.program,
                &engine.args,
                text,
                &mut leg,
            )?;
        }
        legs.push(leg);
    }
    let cert = ProofCertificate {
        name: name.to_string(),
        query_sha256: sha256_hex(text.as_bytes()),
        query_smtlib: text.to_string(),
        verdict,
        policy: cfg.policy.name().to_string(),
        legs,
        lean_text: None,
        lean_sha256: None,
        notes: Vec::new(),
    };
    cert.validate_shape()?;
    Ok(cert)
}

fn counted_verdict(
    cfg: &SolverConfig,
    results: &[crate::smt::SolverResult],
) -> Option<CertVerdict> {
    match cfg.policy {
        AgreementPolicy::PairRequired => SolverConfig::agreed_verdict(results).map(|sat| {
            if sat {
                CertVerdict::Sat
            } else {
                CertVerdict::Unsat
            }
        }),
        AgreementPolicy::SingleEngine => results.first().and_then(|r| {
            if r.is_sat() {
                Some(CertVerdict::Sat)
            } else if r.is_unsat() {
                Some(CertVerdict::Unsat)
            } else {
                None
            }
        }),
    }
}

/// Capture one UNSAT leg's proof text by re-discharging
/// with proof production. Capture failure is a named note
/// on the leg (the verdict already counted); a capture
/// that disagrees with the counted verdict is a hard
/// failure, exactly like discharge disagreement.
fn capture_proof(
    cfg: &SolverConfig,
    kind: EngineKind,
    program: &str,
    args: &[String],
    text: &str,
    leg: &mut CertLeg,
) -> Result<(), String> {
    let (format, mut argv, input) = match kind {
        EngineKind::Cvc5 => {
            let mut argv = args.to_vec();
            argv.push("--produce-proofs".into());
            argv.push("--proof-format-mode=alethe".into());
            ("alethe", argv, proof_query_text(text))
        }
        EngineKind::Z3 => (
            "z3-native",
            args.to_vec(),
            format!(
                "(set-option :produce-proofs true)\n{}",
                proof_query_text(text)
            ),
        ),
        other => {
            leg.note = format!(
                "{} produces no proof text this layer captures (named boundary; verdict rests on the engine pair)",
                other.name()
            );
            return Ok(());
        }
    };
    let _ = &mut argv;
    match run_solver(program, &argv, &input, cfg.timeout) {
        Ok(stdout) => {
            let mut lines = stdout.lines();
            match lines.next().map(str::trim) {
                Some("unsat") => {
                    let proof: String = lines.collect::<Vec<_>>().join("\n");
                    let proof = proof.trim().to_string();
                    if proof.is_empty() {
                        leg.note = format!(
                            "{} proof capture returned no proof text (named boundary)",
                            kind.name()
                        );
                    } else {
                        leg.proof_sha256 = Some(sha256_hex(proof.as_bytes()));
                        leg.proof_text = Some(proof);
                        leg.proof_format = Some(format.to_string());
                    }
                    Ok(())
                }
                Some(other) => Err(format!(
                    "proof capture disagreement: {} counted unsat but proof discharge answered `{other}` (definite disagreement is a hard failure)",
                    kind.name()
                )),
                None => {
                    leg.note = format!(
                        "{} proof capture returned no verdict (named boundary)",
                        kind.name()
                    );
                    Ok(())
                }
            }
        }
        Err(reason) => {
            leg.note = format!(
                "{} proof capture failed: {reason} (named boundary; verdict rests on the engine pair)",
                kind.name()
            );
            Ok(())
        }
    }
}

/// Query text with `(get-model)` replaced by `(get-proof)`.
fn proof_query_text(text: &str) -> String {
    let mut out = text.trim_end().to_string();
    if let Some(stripped) = out.strip_suffix("(get-model)") {
        out = stripped.trim_end().to_string();
    }
    out.push_str("\n(get-proof)\n");
    out
}

fn run_solver(
    program: &str,
    args: &[String],
    input: &str,
    timeout: Duration,
) -> Result<String, String> {
    let mut child = Command::new(program)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("spawn {program}: {e}"))?;
    child
        .stdin
        .as_mut()
        .expect("stdin piped")
        .write_all(input.as_bytes())
        .map_err(|e| format!("write stdin: {e}"))?;
    drop(child.stdin.take());
    let deadline = Instant::now() + timeout.max(Duration::from_secs(1));
    loop {
        match child.try_wait() {
            Ok(Some(_)) => break,
            Ok(None) => {
                if Instant::now() > deadline {
                    let _ = child.kill();
                    return Err(format!("timeout after {}s", timeout.as_secs()));
                }
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(e) => return Err(format!("wait: {e}")),
        }
    }
    let out = child.wait_with_output().map_err(|e| format!("wait: {e}"))?;
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    if stdout.trim().is_empty() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        let first = stderr.lines().next().unwrap_or("no output");
        return Err(format!("{program} produced no verdict: {first}"));
    }
    Ok(stdout)
}

fn engine_version(program: &str) -> Option<String> {
    let out = Command::new(program).arg("--version").output().ok()?;
    let mut s = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if s.is_empty() {
        s = String::from_utf8_lossy(&out.stderr).trim().to_string();
    }
    if s.is_empty() {
        None
    } else {
        Some(s.lines().next().unwrap_or_default().to_string())
    }
}

/// Independently check a certificate. `query` enables SAT
/// model replay (and must be the query the certificate
/// binds, by exact SMT-LIB text). Lean evidence is not run
/// here; see [`check_certificate_with_lean`].
pub fn check_certificate(cert: &ProofCertificate, query: Option<&Query>) -> CertCheckReport {
    check_inner(cert, query, None)
}

/// [`check_certificate`] plus Lean kernel checking of the
/// attached export when present. `lean_program` defaults
/// to `lean` on PATH (or `$RATCHET_FORMAL_LEAN`); an
/// absent Lean is a named unchecked reason, never a pass.
pub fn check_certificate_with_lean(
    cert: &ProofCertificate,
    query: Option<&Query>,
    lean_program: Option<&str>,
) -> CertCheckReport {
    let program = lean_program
        .map(str::to_string)
        .or_else(|| std::env::var("RATCHET_FORMAL_LEAN").ok())
        .unwrap_or_else(|| "lean".to_string());
    check_inner(cert, query, Some(&program))
}

fn check_inner(
    cert: &ProofCertificate,
    query: Option<&Query>,
    lean_program: Option<&str>,
) -> CertCheckReport {
    let mut report = CertCheckReport {
        status: CertCheckStatus::Unchecked,
        verdict: cert.verdict,
        policy: cert.policy.clone(),
        checked_legs: Vec::new(),
        unchecked_reasons: Vec::new(),
        failures: Vec::new(),
        rule_census: BTreeMap::new(),
        trust_steps: 0,
        steps: 0,
        model_replayed: false,
        lean_checked: false,
        lean_axioms: Vec::new(),
    };
    if let Err(e) = cert.validate_shape() {
        report.failures.push(e);
        report.status = CertCheckStatus::Failed;
        return report;
    }
    if let Some(q) = query {
        if q.to_smtlib() != cert.query_smtlib {
            report.failures.push(format!(
                "certificate `{}` binds a different query text than the one supplied for replay (named failure)",
                cert.name
            ));
            report.status = CertCheckStatus::Failed;
            return report;
        }
    }
    match cert.verdict {
        CertVerdict::Sat => check_sat(cert, query, &mut report),
        CertVerdict::Unsat => check_unsat(cert, &mut report),
    }
    if let (Some(lean_text), Some(program)) = (&cert.lean_text, lean_program) {
        match check_lean_text(lean_text, program) {
            Ok(axioms) => {
                report.lean_checked = true;
                report.lean_axioms = axioms;
            }
            Err(reason) => {
                if reason.starts_with("lean absent") {
                    report.unchecked_reasons.push(reason);
                } else {
                    report.failures.push(reason);
                }
            }
        }
    } else if cert.lean_text.is_some() && report.checked_legs.is_empty() && !report.model_replayed {
        report.unchecked_reasons.push(
            "Lean export attached but not kernel-checked in this call (use check_certificate_with_lean; named boundary)"
                .into(),
        );
    }
    report.status = if !report.failures.is_empty() {
        CertCheckStatus::Failed
    } else if !report.checked_legs.is_empty() || report.model_replayed || report.lean_checked {
        CertCheckStatus::Checked
    } else {
        CertCheckStatus::Unchecked
    };
    report
}

fn check_sat(cert: &ProofCertificate, query: Option<&Query>, report: &mut CertCheckReport) {
    let Some(query) = query else {
        report.unchecked_reasons.push(
            "SAT model not replayed: no Query supplied to check against (certificate alone binds the model to the query hash; named boundary)"
                .into(),
        );
        return;
    };
    // Expand spec applications so concrete evaluation sees
    // the definition bodies; recursive/quantified/datatype
    // asserts refuse replay by name, never approximate.
    let defs: BTreeMap<String, crate::smt::FunDef> = query
        .defs
        .iter()
        .map(|d| (d.name.clone(), d.clone()))
        .collect();
    for leg in cert.legs.iter().filter(|l| l.is_sat()) {
        match replay_model(query, &defs, &leg.model) {
            Ok(()) => {
                report.model_replayed = true;
                report.checked_legs.push(leg.engine.clone());
            }
            Err(reason) => {
                if reason.starts_with("replay refused") {
                    report
                        .unchecked_reasons
                        .push(format!("{}: {reason}", leg.engine));
                } else {
                    report
                        .failures
                        .push(format!("{} model replay: {reason}", leg.engine));
                }
            }
        }
    }
    if report.checked_legs.is_empty()
        && report.failures.is_empty()
        && report.unchecked_reasons.is_empty()
    {
        report
            .unchecked_reasons
            .push("no SAT leg carries a model to replay (named boundary)".into());
    }
}

fn replay_model(
    query: &Query,
    defs: &BTreeMap<String, crate::smt::FunDef>,
    model: &BTreeMap<String, u128>,
) -> Result<(), String> {
    if !query.datatypes.is_empty() {
        return Err(
            "replay refused: datatype query has no scalar model replay (named refusal)".into(),
        );
    }
    for (i, assert) in query.asserts.iter().enumerate() {
        if assert.has_quantifier() || assert.has_data_app() {
            return Err(format!(
                "replay refused: assert {i} is quantified/datatype, not concretely evaluable (named refusal)"
            ));
        }
        let expanded =
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| assert.expand_apps(defs)))
                .map_err(|_| {
                    format!(
                "replay refused: assert {i} spec expansion refused (recursive spec; named refusal)"
            )
                })?;
        let mut vars = BTreeMap::new();
        expanded.free_vars(&mut vars);
        for name in vars.keys() {
            if !model.contains_key(name) {
                return Err(format!(
                    "model has no value for variable `{name}` needed by assert {i} (named failure)"
                ));
            }
        }
        let value = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| expanded.eval(model)))
            .map_err(|_| format!("assert {i} evaluation refused (named failure)"))?;
        if value == 0 {
            return Err(format!(
                "assert {i} evaluates false under the model (named failure)"
            ));
        }
    }
    Ok(())
}

fn check_unsat(cert: &ProofCertificate, report: &mut CertCheckReport) {
    let asserts = query_asserts(&cert.query_smtlib);
    let mut any_proof = false;
    for leg in cert.legs.iter().filter(|l| l.is_unsat()) {
        match (&leg.proof_format, &leg.proof_text) {
            (Some(format), Some(text)) if format == "alethe" => {
                any_proof = true;
                match check_alethe(text, &asserts, report) {
                    Ok(()) => report.checked_legs.push(leg.engine.clone()),
                    Err(AletheOutcome::Unchecked(reason)) => {
                        report
                            .unchecked_reasons
                            .push(format!("{}: {reason}", leg.engine));
                    }
                    Err(AletheOutcome::Failed(reason)) => {
                        report
                            .failures
                            .push(format!("{} alethe proof: {reason}", leg.engine));
                    }
                }
            }
            (Some(format), Some(_)) => {
                any_proof = true;
                report.unchecked_reasons.push(format!(
                    "{}: {format} proof recorded, no in-tree checker for this format (named boundary)",
                    leg.engine
                ));
            }
            _ => {
                let note = if leg.note.is_empty() {
                    "no proof text captured".to_string()
                } else {
                    leg.note.clone()
                };
                report
                    .unchecked_reasons
                    .push(format!("{}: {note}", leg.engine));
            }
        }
    }
    if !any_proof && cert.lean_text.is_none() {
        report.unchecked_reasons.push(
            "no leg carries proof evidence and no Lean export is attached; verdict rests on the engine pair (named boundary)"
                .into(),
        );
    }
}

// ---------- Alethe checker (propositional/equality fragment) ----------

enum AletheOutcome {
    Unchecked(String),
    Failed(String),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Sexpr {
    Atom(String),
    List(Vec<Sexpr>),
}

impl Sexpr {
    fn print(&self) -> String {
        match self {
            Sexpr::Atom(a) => a.clone(),
            Sexpr::List(items) => {
                let inner: Vec<String> = items.iter().map(|i| i.print()).collect();
                format!("({})", inner.join(" "))
            }
        }
    }
    fn head(&self) -> Option<&str> {
        match self {
            Sexpr::List(items) => match items.first() {
                Some(Sexpr::Atom(a)) => Some(a),
                _ => None,
            },
            Sexpr::Atom(_) => None,
        }
    }
    fn is_atom(&self, s: &str) -> bool {
        matches!(self, Sexpr::Atom(a) if a == s)
    }
}

fn parse_sexprs(text: &str) -> Result<Vec<Sexpr>, String> {
    let mut toks: Vec<String> = Vec::new();
    let mut cur = String::new();
    let mut chars = text.chars().peekable();
    while let Some(ch) = chars.next() {
        match ch {
            ';' => {
                for c in chars.by_ref() {
                    if c == '\n' {
                        break;
                    }
                }
            }
            '(' | ')' => {
                if !cur.is_empty() {
                    toks.push(std::mem::take(&mut cur));
                }
                toks.push(ch.to_string());
            }
            '|' => {
                cur.push(ch);
                for c in chars.by_ref() {
                    cur.push(c);
                    if c == '|' {
                        break;
                    }
                }
            }
            c if c.is_whitespace() => {
                if !cur.is_empty() {
                    toks.push(std::mem::take(&mut cur));
                }
            }
            c => cur.push(c),
        }
    }
    if !cur.is_empty() {
        toks.push(cur);
    }
    fn parse_one(toks: &[String], pos: &mut usize) -> Result<Sexpr, String> {
        let tok = toks
            .get(*pos)
            .ok_or_else(|| "unexpected end of s-expression".to_string())?;
        *pos += 1;
        if tok == "(" {
            let mut items = Vec::new();
            loop {
                match toks.get(*pos).map(String::as_str) {
                    Some(")") => {
                        *pos += 1;
                        return Ok(Sexpr::List(items));
                    }
                    Some(_) => items.push(parse_one(toks, pos)?),
                    None => return Err("unbalanced '(' in s-expression".into()),
                }
            }
        } else if tok == ")" {
            Err("unbalanced ')' in s-expression".into())
        } else {
            Ok(Sexpr::Atom(tok.clone()))
        }
    }
    let mut out = Vec::new();
    let mut pos = 0;
    while pos < toks.len() {
        out.push(parse_one(&toks, &mut pos)?);
    }
    Ok(out)
}

/// Normalize for assume/assert matching: expand `let`,
/// spell `(_ bvN W)` as `#b...` (cvc5's proof spelling),
/// drop redundant `not (not x)`.
fn normalize(e: &Sexpr) -> Sexpr {
    match e {
        Sexpr::Atom(a) => Sexpr::Atom(a.clone()),
        Sexpr::List(items) => {
            if e.head() == Some("let") && items.len() == 3 {
                if let Sexpr::List(bindings) = &items[1] {
                    let mut body = items[2].clone();
                    for binding in bindings {
                        if let Sexpr::List(pair) = binding {
                            if pair.len() == 2 {
                                if let Sexpr::Atom(name) = &pair[0] {
                                    body = subst_atom(&body, name, &pair[1]);
                                }
                            }
                        }
                    }
                    return normalize(&body);
                }
            }
            if e.head() == Some("_") && items.len() == 3 {
                if let (Sexpr::Atom(bv), Sexpr::Atom(w)) = (&items[1], &items[2]) {
                    if let (Some(n), Ok(width)) = (bv.strip_prefix("bv"), w.parse::<usize>()) {
                        if let Ok(value) = n.parse::<u128>() {
                            return Sexpr::Atom(format!("#b{value:0width$b}"));
                        }
                    }
                }
            }
            let items: Vec<Sexpr> = items.iter().map(normalize).collect();
            if items.len() == 2 && items[0].is_atom("not") {
                if let Sexpr::List(inner) = &items[1] {
                    if inner.len() == 2 && inner[0].is_atom("not") {
                        return inner[1].clone();
                    }
                }
            }
            Sexpr::List(items)
        }
    }
}

fn subst_atom(e: &Sexpr, name: &str, value: &Sexpr) -> Sexpr {
    match e {
        Sexpr::Atom(a) if a == name => value.clone(),
        Sexpr::Atom(_) => e.clone(),
        Sexpr::List(items) => {
            // Do not substitute under a shadowing let binder
            // of the same name in the body.
            if e.head() == Some("let") && items.len() == 3 {
                if let Sexpr::List(bindings) = &items[1] {
                    let shadowed = bindings.iter().any(|b| {
                        matches!(b, Sexpr::List(pair) if pair.len() == 2 && pair[0].is_atom(name))
                    });
                    if shadowed {
                        return e.clone();
                    }
                }
            }
            Sexpr::List(items.iter().map(|i| subst_atom(i, name, value)).collect())
        }
    }
}

/// Assert bodies of a query text, normalized, as a multiset
/// (printed form -> remaining count).
fn query_asserts(text: &str) -> BTreeMap<String, usize> {
    let mut out = BTreeMap::new();
    if let Ok(forms) = parse_sexprs(text) {
        for form in &forms {
            if form.head() == Some("assert") {
                if let Sexpr::List(items) = form {
                    if items.len() == 2 {
                        *out.entry(normalize(&items[1]).print()).or_insert(0) += 1;
                    }
                }
            }
        }
    }
    out
}

fn complement(lit: &Sexpr) -> Sexpr {
    match lit {
        Sexpr::List(items) if items.len() == 2 && items[0].is_atom("not") => items[1].clone(),
        other => Sexpr::List(vec![Sexpr::Atom("not".into()), other.clone()]),
    }
}

fn clause_set(lits: &[Sexpr]) -> BTreeSet<String> {
    lits.iter().map(|l| l.print()).collect()
}

/// Chain resolution: fold premises left to right, each
/// step resolving on exactly one pivot (backtracking over
/// pivot choice, bounded). Returns true iff some chain
/// derives exactly `conclusion` as a set.
fn resolution_derives(premises: &[Vec<Sexpr>], conclusion: &[Sexpr]) -> bool {
    fn fold(
        current: Vec<Sexpr>,
        rest: &[Vec<Sexpr>],
        conclusion: &BTreeSet<String>,
        budget: &mut usize,
    ) -> bool {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        if rest.is_empty() {
            return clause_set(&current) == *conclusion;
        }
        let next = &rest[0];
        // Candidate pivots: literal in current whose
        // complement is in next, or vice versa.
        let mut tried: BTreeSet<String> = BTreeSet::new();
        for lit in &current {
            let comp = complement(lit);
            if next.contains(&comp) && tried.insert(lit.print()) {
                let mut resolvent: Vec<Sexpr> =
                    current.iter().filter(|l| *l != lit).cloned().collect();
                for l in next {
                    if *l != comp && !resolvent.contains(l) {
                        resolvent.push(l.clone());
                    }
                }
                if fold(resolvent, &rest[1..], conclusion, budget) {
                    return true;
                }
            }
        }
        false
    }
    if premises.is_empty() {
        return false;
    }
    // Alethe resolution drops  literals implicitly:
    // a false literal never satisfies a clause, so it is
    // inert in every premise and in the conclusion.
    let strip_false = |clause: &[Sexpr]| -> Vec<Sexpr> {
        clause
            .iter()
            .filter(|l| !l.is_atom("false"))
            .cloned()
            .collect()
    };
    let premises: Vec<Vec<Sexpr>> = premises.iter().map(|c| strip_false(c)).collect();
    let conclusion = strip_false(conclusion);
    let conclusion_set = clause_set(&conclusion);
    let mut budget = 4096usize;
    fold(
        premises[0].clone(),
        &premises[1..],
        &conclusion_set,
        &mut budget,
    )
}

/// Propositional tautology check over the clause's atoms
/// (non-boolean subterms are atoms; `=` between boolean
/// formulas is iff). Atom cap keeps brute force bounded;
/// over-cap is unchecked, never assumed.
fn clause_is_tautology(lits: &[Sexpr]) -> Result<bool, String> {
    fn is_bool_formula(e: &Sexpr, standalone: &BTreeSet<String>) -> bool {
        match e {
            Sexpr::Atom(a) => a == "true" || a == "false" || standalone.contains(&e.print()),
            Sexpr::List(_) => matches!(e.head(), Some("and" | "or" | "not" | "=>" | "ite" | "=")),
        }
    }
    fn collect_atoms(e: &Sexpr, standalone: &BTreeSet<String>, atoms: &mut BTreeSet<String>) {
        match e {
            Sexpr::Atom(a) => {
                if a != "true" && a != "false" {
                    atoms.insert(e.print());
                }
            }
            Sexpr::List(items) => match e.head() {
                Some("and" | "or") => {
                    for i in &items[1..] {
                        collect_atoms(i, standalone, atoms);
                    }
                }
                Some("not") if items.len() == 2 => collect_atoms(&items[1], standalone, atoms),
                Some("=>") if items.len() == 3 => {
                    collect_atoms(&items[1], standalone, atoms);
                    collect_atoms(&items[2], standalone, atoms);
                }
                Some("ite") if items.len() == 4 => {
                    for i in &items[1..] {
                        collect_atoms(i, standalone, atoms);
                    }
                }
                Some("=")
                    if items.len() == 3
                        && is_bool_formula(&items[1], standalone)
                        && is_bool_formula(&items[2], standalone) =>
                {
                    collect_atoms(&items[1], standalone, atoms);
                    collect_atoms(&items[2], standalone, atoms);
                }
                _ => {
                    atoms.insert(e.print());
                }
            },
        }
    }
    fn eval(e: &Sexpr, standalone: &BTreeSet<String>, env: &BTreeMap<String, bool>) -> bool {
        match e {
            Sexpr::Atom(a) => match a.as_str() {
                "true" => true,
                "false" => false,
                _ => env.get(&e.print()).copied().unwrap_or(false),
            },
            Sexpr::List(items) => match e.head() {
                Some("and") => items[1..].iter().all(|i| eval(i, standalone, env)),
                Some("or") => items[1..].iter().any(|i| eval(i, standalone, env)),
                Some("not") if items.len() == 2 => !eval(&items[1], standalone, env),
                Some("=>") if items.len() == 3 => {
                    !eval(&items[1], standalone, env) || eval(&items[2], standalone, env)
                }
                Some("ite") if items.len() == 4 => {
                    if eval(&items[1], standalone, env) {
                        eval(&items[2], standalone, env)
                    } else {
                        eval(&items[3], standalone, env)
                    }
                }
                Some("=")
                    if items.len() == 3
                        && is_bool_formula(&items[1], standalone)
                        && is_bool_formula(&items[2], standalone) =>
                {
                    eval(&items[1], standalone, env) == eval(&items[2], standalone, env)
                }
                _ => env.get(&e.print()).copied().unwrap_or(false),
            },
        }
    }
    let standalone: BTreeSet<String> = lits
        .iter()
        .flat_map(|l| {
            let mut v = vec![l.print()];
            if let Sexpr::List(items) = l {
                if items.len() == 2 && items[0].is_atom("not") {
                    v.push(items[1].print());
                }
            }
            v
        })
        .collect();
    let mut atoms = BTreeSet::new();
    for lit in lits {
        collect_atoms(lit, &standalone, &mut atoms);
    }
    if atoms.len() > 20 {
        return Err(format!(
            "clause has {} atoms, over the 20-atom tautology-check cap (named boundary)",
            atoms.len()
        ));
    }
    let atoms: Vec<String> = atoms.into_iter().collect();
    for mask in 0..(1usize << atoms.len()) {
        let env: BTreeMap<String, bool> = atoms
            .iter()
            .enumerate()
            .map(|(i, a)| (a.clone(), (mask >> i) & 1 == 1))
            .collect();
        if !lits.iter().any(|l| eval(l, &standalone, &env)) {
            return Ok(false);
        }
    }
    Ok(true)
}

const TAUTOLOGY_RULES: &[&str] = &[
    "and_pos",
    "and_neg",
    "or_pos",
    "or_neg",
    "equiv_pos1",
    "equiv_pos2",
    "equiv_neg1",
    "equiv_neg2",
    "not_pos",
    "not_neg",
    "implies_pos",
    "implies_neg",
    "ite_pos1",
    "ite_pos2",
    "ite_neg1",
    "ite_neg2",
    "true",
    "false",
];

fn check_alethe(
    text: &str,
    asserts: &BTreeMap<String, usize>,
    report: &mut CertCheckReport,
) -> Result<(), AletheOutcome> {
    let forms =
        parse_sexprs(text).map_err(|e| AletheOutcome::Failed(format!("unparseable proof: {e}")))?;
    if forms.is_empty() {
        return Err(AletheOutcome::Unchecked(
            "empty Alethe proof text (named boundary)".into(),
        ));
    }
    let mut remaining_asserts = asserts.clone();
    // step id -> clause literals
    let mut clauses: BTreeMap<String, Vec<Sexpr>> = BTreeMap::new();
    let mut unchecked: Vec<String> = Vec::new();
    let mut last_clause: Option<Vec<Sexpr>> = None;
    for form in &forms {
        let Sexpr::List(items) = form else {
            return Err(AletheOutcome::Failed(format!(
                "proof form `{}` is not a list",
                form.print()
            )));
        };
        match form.head() {
            Some("assume") => {
                if items.len() != 3 {
                    return Err(AletheOutcome::Failed(format!(
                        "malformed assume `{}`",
                        form.print()
                    )));
                }
                let Sexpr::Atom(id) = &items[1] else {
                    return Err(AletheOutcome::Failed("assume id is not an atom".into()));
                };
                let body = normalize(&items[2]);
                let key = body.print();
                match remaining_asserts.get_mut(&key) {
                    Some(n) if *n > 0 => *n -= 1,
                    _ => {
                        return Err(AletheOutcome::Failed(format!(
                            "assume {id} `{key}` is not a query assert (or is assumed more times than asserted; named failure)"
                        )));
                    }
                }
                if clauses.insert(id.clone(), vec![body]).is_some() {
                    return Err(AletheOutcome::Failed(format!(
                        "duplicate proof step id {id}"
                    )));
                }
                last_clause = clauses.get(id).cloned();
            }
            Some("step") => {
                report.steps += 1;
                if items.len() < 3 {
                    return Err(AletheOutcome::Failed(format!(
                        "malformed step `{}`",
                        form.print()
                    )));
                }
                let Sexpr::Atom(id) = &items[1] else {
                    return Err(AletheOutcome::Failed("step id is not an atom".into()));
                };
                let clause_form = normalize(&items[2]);
                let Sexpr::List(clause_items) = &clause_form else {
                    return Err(AletheOutcome::Failed(format!(
                        "step {id} conclusion is not a clause"
                    )));
                };
                if clause_items.first().map(|i| i.is_atom("cl")) != Some(true) {
                    return Err(AletheOutcome::Failed(format!(
                        "step {id} conclusion `{}` does not start with cl",
                        clause_form.print()
                    )));
                }
                let conclusion: Vec<Sexpr> = clause_items[1..].to_vec();
                let mut rule = String::new();
                let mut premises: Vec<String> = Vec::new();
                let mut i = 3;
                while i < items.len() {
                    match &items[i] {
                        Sexpr::Atom(a) if a == ":rule" => {
                            if let Some(Sexpr::Atom(r)) = items.get(i + 1) {
                                rule = r.clone();
                            }
                            i += 2;
                        }
                        Sexpr::Atom(a) if a == ":premises" => {
                            if let Some(Sexpr::List(ps)) = items.get(i + 1) {
                                for p in ps {
                                    if let Sexpr::Atom(name) = p {
                                        premises.push(name.clone());
                                    }
                                }
                            }
                            i += 2;
                        }
                        Sexpr::Atom(a) if a == ":args" => {
                            i += 2;
                        }
                        _ => i += 1,
                    }
                }
                if rule.is_empty() {
                    return Err(AletheOutcome::Failed(format!("step {id} names no rule")));
                }
                *report.rule_census.entry(rule.clone()).or_insert(0) += 1;
                let mut premise_clauses: Vec<Vec<Sexpr>> = Vec::new();
                for p in &premises {
                    match clauses.get(p) {
                        Some(c) => premise_clauses.push(c.clone()),
                        None => {
                            return Err(AletheOutcome::Failed(format!(
                                "step {id} premise {p} is unknown or forward-referenced (named failure)"
                            )));
                        }
                    }
                }
                check_alethe_step(
                    id,
                    &rule,
                    &conclusion,
                    &premise_clauses,
                    report,
                    &mut unchecked,
                )?;
                if clauses.insert(id.clone(), conclusion.clone()).is_some() {
                    return Err(AletheOutcome::Failed(format!(
                        "duplicate proof step id {id}"
                    )));
                }
                last_clause = Some(conclusion);
            }
            Some(other) => {
                unchecked.push(format!(
                    "proof form `{other}` is outside the checked Alethe fragment (named boundary)"
                ));
            }
            None => {
                return Err(AletheOutcome::Failed(format!(
                    "proof form `{}` has no head",
                    form.print()
                )));
            }
        }
    }
    match last_clause {
        Some(clause) if clause.is_empty() => {}
        Some(clause) => {
            return Err(AletheOutcome::Failed(format!(
                "proof does not derive the empty clause (last clause has {} literal(s); named failure)",
                clause.len()
            )));
        }
        None => {
            return Err(AletheOutcome::Failed(
                "proof has no steps (named failure)".into(),
            ));
        }
    }
    if unchecked.is_empty() {
        Ok(())
    } else {
        // Dedupe, keep first-seen order.
        let mut seen = BTreeSet::new();
        unchecked.retain(|r| seen.insert(r.clone()));
        Err(AletheOutcome::Unchecked(unchecked.join("; ")))
    }
}

fn check_alethe_step(
    id: &str,
    rule: &str,
    conclusion: &[Sexpr],
    premises: &[Vec<Sexpr>],
    report: &mut CertCheckReport,
    unchecked: &mut Vec<String>,
) -> Result<(), AletheOutcome> {
    let failed = |msg: String| AletheOutcome::Failed(format!("step {id} rule {rule}: {msg}"));
    match rule {
        "resolution" => {
            if premises.is_empty() {
                return Err(failed("resolution with no premises".into()));
            }
            if !resolution_derives(premises, conclusion) {
                return Err(failed(format!(
                    "conclusion `{}` is not a chain resolvent of its premises (named failure)",
                    clause_set(conclusion)
                        .into_iter()
                        .collect::<Vec<_>>()
                        .join(" ")
                )));
            }
            Ok(())
        }
        "reordering" | "contraction" => {
            if premises.len() != 1 {
                return Err(failed(format!(
                    "expected one premise, got {}",
                    premises.len()
                )));
            }
            if clause_set(&premises[0]) != clause_set(conclusion) {
                return Err(failed(
                    "conclusion is not the premise clause as a set (named failure)".into(),
                ));
            }
            Ok(())
        }
        "symm" | "not_symm" => {
            if premises.len() != 1 || premises[0].len() != 1 || conclusion.len() != 1 {
                return Err(failed(
                    "expected one premise literal and one conclusion literal".into(),
                ));
            }
            let flip = |e: &Sexpr| -> Option<Sexpr> {
                let Sexpr::List(items) = e else { return None };
                if items.len() == 3 && items[0].is_atom("=") {
                    Some(Sexpr::List(vec![
                        items[0].clone(),
                        items[2].clone(),
                        items[1].clone(),
                    ]))
                } else {
                    None
                }
            };
            let (premise, concl) = if rule == "symm" {
                (premises[0][0].clone(), conclusion[0].clone())
            } else {
                (complement(&premises[0][0]), complement(&conclusion[0]))
            };
            match flip(&premise) {
                Some(flipped) if flipped == concl => Ok(()),
                _ => Err(failed(format!(
                    "conclusion `{}` is not the symmetric flip of premise `{}` (named failure)",
                    conclusion[0].print(),
                    premises[0][0].print()
                ))),
            }
        }
        "trans" => {
            if premises.len() != 2 || conclusion.len() != 1 {
                return Err(failed(
                    "expected two premises and one conclusion literal".into(),
                ));
            }
            let eq_parts = |e: &Sexpr| -> Option<(Sexpr, Sexpr)> {
                let Sexpr::List(items) = e else { return None };
                if items.len() == 3 && items[0].is_atom("=") {
                    Some((items[1].clone(), items[2].clone()))
                } else {
                    None
                }
            };
            let ok = (|| {
                let (a, b) = eq_parts(premises[0].first()?)?;
                let (b2, c) = eq_parts(premises[1].first()?)?;
                let (a2, c2) = eq_parts(&conclusion[0])?;
                Some(b == b2 && a == a2 && c == c2)
            })()
            .unwrap_or(false);
            if ok {
                Ok(())
            } else {
                Err(failed(
                    "conclusion is not the transitivity of its premises (named failure)".into(),
                ))
            }
        }
        "refl" | "eq_reflexive" => {
            if conclusion.len() != 1 {
                return Err(failed("expected one conclusion literal".into()));
            }
            let ok = matches!(&conclusion[0], Sexpr::List(items)
                if items.len() == 3 && items[0].is_atom("=") && items[1] == items[2]);
            if ok {
                Ok(())
            } else {
                Err(failed(
                    "conclusion is not a reflexive equality (named failure)".into(),
                ))
            }
        }
        "trust" | "undefined" => {
            report.trust_steps += 1;
            unchecked.push(format!(
                "step {id} uses `{rule}` (solver-trusted theory step, not independently checked; named boundary)"
            ));
            Ok(())
        }
        other if TAUTOLOGY_RULES.contains(&other) => match clause_is_tautology(conclusion) {
            Ok(true) => Ok(()),
            Ok(false) => Err(failed(format!(
                "conclusion clause is not a propositional tautology (named failure)"
            ))),
            Err(reason) => {
                unchecked.push(format!("step {id} rule {rule}: {reason}"));
                Ok(())
            }
        },
        other => {
            unchecked.push(format!(
                "step {id} rule `{other}` is outside the checked Alethe fragment (named boundary)"
            ));
            Ok(())
        }
    }
}

// ---------- Lean export (Int/Bool fragment) ----------

/// Export a query as a Lean theorem: `False` from the
/// asserts as hypotheses, proved by `omega` (Int present)
/// or Bool case split + `simp_all`. Only the Int/Bool
/// fragment exports; BV/datatype/quantifier/spec/div-mod
/// refuse by name. The export is evidence only once
/// [`check_certificate_with_lean`] kernel-checks it and
/// gates the axiom list.
pub fn lean_export_query(name: &str, query: &Query) -> Result<String, String> {
    if !query.datatypes.is_empty() || !query.defs.is_empty() {
        return Err(
            "datatype/spec definitions are outside the Lean certificate fragment (named refusal)"
                .into(),
        );
    }
    let mut vars: BTreeMap<String, Sort> = BTreeMap::new();
    for assert in &query.asserts {
        assert.free_vars(&mut vars);
    }
    for (var, sort) in &vars {
        match sort {
            Sort::Bool | Sort::Int => {}
            Sort::Bv(w) => {
                return Err(format!(
                    "variable `{var}` is BitVec {w}: BV is outside the Lean certificate fragment (bv_decide rests on a native axiom outside the kernel gate; named refusal)"
                ));
            }
            Sort::Data(d) => {
                return Err(format!(
                    "variable `{var}` is datatype {d}: outside the Lean certificate fragment (named refusal)"
                ));
            }
        }
    }
    let theorem = format!("cert_{}", sanitize_ident(name));
    let mut binders = String::new();
    for (var, sort) in &vars {
        let ty = match sort {
            Sort::Bool => "Bool",
            Sort::Int => "Int",
            _ => unreachable!("checked above"),
        };
        binders.push_str(&format!(" ({} : {ty})", lean_ident(var)));
    }
    let mut hyps = String::new();
    for (i, assert) in query.asserts.iter().enumerate() {
        hyps.push_str(&format!(" (h{i} : {})", lean_prop(assert)?));
    }
    let has_int = vars.values().any(|s| *s == Sort::Int);
    let bool_vars: Vec<&String> = vars
        .iter()
        .filter(|(_, s)| **s == Sort::Bool)
        .map(|(n, _)| n)
        .collect();
    let tactic = if has_int {
        if bool_vars.is_empty() {
            "omega".to_string()
        } else if bool_vars.len() <= 8 {
            let cases: Vec<String> = bool_vars
                .iter()
                .map(|v| format!("cases {}", lean_ident(v)))
                .collect();
            format!("{} <;> simp_all <;> omega", cases.join(" <;> "))
        } else {
            "simp_all <;> omega".to_string()
        }
    } else if bool_vars.len() <= 16 {
        let cases: Vec<String> = bool_vars
            .iter()
            .map(|v| format!("cases {}", lean_ident(v)))
            .collect();
        if cases.is_empty() {
            "simp_all".to_string()
        } else {
            format!("{} <;> simp_all", cases.join(" <;> "))
        }
    } else {
        return Err(format!(
            "{} Bool variables exceed the 16-variable Lean case-split cap (named refusal)",
            bool_vars.len()
        ));
    };
    Ok(format!(
        "-- ratchet proof certificate Lean export: {name}\n\
         -- query sha256 {}\n\
         theorem {theorem}{binders}{hyps} : False := by\n  {tactic}\n\
         #print axioms {theorem}\n",
        sha256_hex(query.to_smtlib().as_bytes())
    ))
}

fn sanitize_ident(name: &str) -> String {
    let mut out: String = name
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        out.insert(0, 'x');
    }
    out
}

fn lean_ident(name: &str) -> String {
    // Quote anything that is not a plain Lean identifier so
    // encoder names (dots, primes) survive verbatim.
    let plain = !name.is_empty()
        && name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
        && !name.chars().next().is_some_and(|c| c.is_ascii_digit());
    if plain {
        name.to_string()
    } else {
        format!("«{name}»")
    }
}

fn lean_prop(e: &Expr) -> Result<String, String> {
    Ok(match e {
        Expr::Bool(true) => "True".into(),
        Expr::Bool(false) => "False".into(),
        Expr::Var(name, Sort::Bool) => format!("({} = true)", lean_ident(name)),
        Expr::Not(a) => format!("(¬ {})", lean_prop(a)?),
        Expr::And(items) => {
            if items.is_empty() {
                "True".into()
            } else {
                let parts: Vec<String> = items.iter().map(lean_prop).collect::<Result<_, _>>()?;
                format!("({})", parts.join(" ∧ "))
            }
        }
        Expr::Or(items) => {
            if items.is_empty() {
                "False".into()
            } else {
                let parts: Vec<String> = items.iter().map(lean_prop).collect::<Result<_, _>>()?;
                format!("({})", parts.join(" ∨ "))
            }
        }
        Expr::Implies(a, b) => format!("({} → {})", lean_prop(a)?, lean_prop(b)?),
        Expr::Eq(a, b) => match a.sort() {
            Sort::Int => format!("({} = {})", lean_int(a)?, lean_int(b)?),
            Sort::Bool => format!("({} = {})", lean_bool(a)?, lean_bool(b)?),
            other => {
                return Err(format!(
                "equality over {other:?} is outside the Lean certificate fragment (named refusal)"
            ))
            }
        },
        Expr::Ite(c, a, b) if e.sort() == Sort::Bool => format!(
            "(if {} then {} else {})",
            lean_prop(c)?,
            lean_prop(a)?,
            lean_prop(b)?
        ),
        Expr::BvCmp(op, a, b) if a.sort() == Sort::Int => {
            let op = match *op {
                "<" | "bvult" | "bvslt" => "<",
                "<=" | "bvule" | "bvsle" => "≤",
                ">" | "bvugt" | "bvsgt" => ">",
                ">=" | "bvuge" | "bvsge" => "≥",
                other => {
                    return Err(format!(
                        "Int comparison `{other}` is outside the Lean certificate fragment (named refusal)"
                    ))
                }
            };
            format!("({} {op} {})", lean_int(a)?, lean_int(b)?)
        }
        other => {
            return Err(format!(
                "expression {other:?} is outside the Lean certificate fragment (named refusal)"
            ))
        }
    })
}

fn lean_bool(e: &Expr) -> Result<String, String> {
    Ok(match e {
        Expr::Bool(b) => b.to_string(),
        Expr::Var(name, Sort::Bool) => lean_ident(name),
        Expr::Not(a) => format!("(!{})", lean_bool(a)?),
        Expr::And(items) => {
            let parts: Vec<String> = items.iter().map(lean_bool).collect::<Result<_, _>>()?;
            if parts.is_empty() {
                "true".into()
            } else {
                format!("({})", parts.join(" && "))
            }
        }
        Expr::Or(items) => {
            let parts: Vec<String> = items.iter().map(lean_bool).collect::<Result<_, _>>()?;
            if parts.is_empty() {
                "false".into()
            } else {
                format!("({})", parts.join(" || "))
            }
        }
        Expr::Ite(c, a, b) => format!(
            "(if {} then {} else {})",
            lean_prop(c)?,
            lean_bool(a)?,
            lean_bool(b)?
        ),
        other => {
            return Err(format!(
                "Bool expression {other:?} is outside the Lean certificate fragment (named refusal)"
            ))
        }
    })
}

fn lean_int(e: &Expr) -> Result<String, String> {
    Ok(match e {
        Expr::Bv(v, 0) => {
            let v = *v as i128;
            if v < 0 {
                format!("(-{})", -v)
            } else {
                v.to_string()
            }
        }
        Expr::Var(name, Sort::Int) => lean_ident(name),
        Expr::BvBin(op, a, b) if a.sort() == Sort::Int => {
            let op = match *op {
                "+" => "+",
                "-" => "-",
                "*" => "*",
                other => {
                    return Err(format!(
                        "Int operation `{other}` is outside the Lean certificate fragment (div/mod totalization differs; named refusal)"
                    ))
                }
            };
            format!("({} {op} {})", lean_int(a)?, lean_int(b)?)
        }
        Expr::BvNeg(a) if a.sort() == Sort::Int => format!("(-{})", lean_int(a)?),
        Expr::Ite(c, a, b) => format!(
            "(if {} then {} else {})",
            lean_prop(c)?,
            lean_int(a)?,
            lean_int(b)?
        ),
        other => {
            return Err(format!(
                "Int expression {other:?} is outside the Lean certificate fragment (named refusal)"
            ))
        }
    })
}

/// Kernel-check a Lean export: run Lean on the text and
/// gate `#print axioms` to the standing allowed set.
/// Returns the axiom list. Absent Lean is a named
/// `lean absent` error (unchecked), a Lean failure or an
/// out-of-gate axiom is a named failure.
pub fn check_lean_text(text: &str, lean_program: &str) -> Result<Vec<String>, String> {
    let dir = std::env::temp_dir().join(format!(
        "ratchet-cert-lean-{}-{}",
        std::process::id(),
        &sha256_hex(text.as_bytes())[..16]
    ));
    std::fs::create_dir_all(&dir).map_err(|e| format!("lean check temp dir: {e}"))?;
    let path = dir.join("Cert.lean");
    std::fs::write(&path, text).map_err(|e| format!("lean check write: {e}"))?;
    let out = Command::new(lean_program).arg(&path).output();
    let _ = std::fs::remove_dir_all(&dir);
    let out = match out {
        Ok(out) => out,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return Err(format!(
                "lean absent: `{lean_program}` not found, Lean export not kernel-checked (named boundary)"
            ));
        }
        Err(e) => return Err(format!("lean check spawn {lean_program}: {e}")),
    };
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let stderr = String::from_utf8_lossy(&out.stderr).to_string();
    if !out.status.success() {
        let first = stderr
            .lines()
            .chain(stdout.lines())
            .find(|l| !l.trim().is_empty())
            .unwrap_or("no output");
        return Err(format!("lean kernel check failed: {first} (named failure)"));
    }
    // Parse `'thm' depends on axioms: [a, b]` (or the
    // no-axioms spelling).
    let mut axioms: Vec<String> = Vec::new();
    let mut saw_axioms = false;
    for line in stdout.lines() {
        if line.contains("does not depend on any axioms") {
            saw_axioms = true;
        } else if let Some(rest) = line.split("depends on axioms:").nth(1) {
            saw_axioms = true;
            let rest = rest.trim().trim_start_matches('[').trim_end_matches(']');
            if !rest.is_empty() {
                axioms = rest.split(',').map(|a| a.trim().to_string()).collect();
            }
        }
    }
    if !saw_axioms {
        return Err("lean kernel check produced no #print axioms line (named failure)".into());
    }
    const ALLOWED: &[&str] = &["propext", "Classical.choice", "Quot.sound"];
    for axiom in &axioms {
        if !ALLOWED.contains(&axiom.as_str()) {
            return Err(format!(
                "lean certificate depends on axiom `{axiom}` outside the gate {{propext, Classical.choice, Quot.sound}} (named failure)"
            ));
        }
    }
    Ok(axioms)
}

// ---------- JSON (ratchet.proof-cert/1, hand-rolled) ----------

impl ProofCertificate {
    pub fn to_json(&self) -> String {
        let mut out = String::from("{\n");
        let field = |out: &mut String, first: bool, key: &str, value: &str| {
            if !first {
                out.push_str(",\n");
            }
            out.push_str("  ");
            json_escape(key, out);
            out.push_str(": ");
            out.push_str(value);
        };
        let quoted = |s: &str| {
            let mut v = String::new();
            json_escape(s, &mut v);
            v
        };
        field(&mut out, true, "schema", &quoted("ratchet.proof-cert/1"));
        field(&mut out, false, "name", &quoted(&self.name));
        field(&mut out, false, "verdict", &quoted(self.verdict.name()));
        field(&mut out, false, "policy", &quoted(&self.policy));
        field(&mut out, false, "query_sha256", &quoted(&self.query_sha256));
        field(&mut out, false, "query_smtlib", &quoted(&self.query_smtlib));
        // legs
        let mut legs = String::from("[\n");
        for (i, leg) in self.legs.iter().enumerate() {
            if i > 0 {
                legs.push_str(",\n");
            }
            legs.push_str("    {\n");
            let lf = |legs: &mut String, first: bool, key: &str, value: &str| {
                if !first {
                    legs.push_str(",\n");
                }
                legs.push_str("      ");
                json_escape(key, legs);
                legs.push_str(": ");
                legs.push_str(value);
            };
            lf(&mut legs, true, "engine", &quoted(&leg.engine));
            lf(&mut legs, false, "program", &quoted(&leg.program));
            let args: Vec<String> = leg.args.iter().map(|a| quoted(a)).collect();
            lf(&mut legs, false, "args", &format!("[{}]", args.join(", ")));
            lf(&mut legs, false, "version", &quoted(&leg.version));
            lf(&mut legs, false, "verdict", &quoted(&leg.verdict));
            lf(
                &mut legs,
                false,
                "cached",
                if leg.cached { "true" } else { "false" },
            );
            lf(&mut legs, false, "elapsed_ms", &leg.elapsed_ms.to_string());
            let model: Vec<String> = leg
                .model
                .iter()
                .map(|(k, v)| format!("{}: {}", quoted(k), quoted(&v.to_string())))
                .collect();
            lf(
                &mut legs,
                false,
                "model",
                &format!("{{{}}}", model.join(", ")),
            );
            lf(
                &mut legs,
                false,
                "proof_format",
                &leg.proof_format
                    .as_deref()
                    .map(&quoted)
                    .unwrap_or_else(|| "null".into()),
            );
            lf(
                &mut legs,
                false,
                "proof_sha256",
                &leg.proof_sha256
                    .as_deref()
                    .map(&quoted)
                    .unwrap_or_else(|| "null".into()),
            );
            lf(
                &mut legs,
                false,
                "proof_text",
                &leg.proof_text
                    .as_deref()
                    .map(&quoted)
                    .unwrap_or_else(|| "null".into()),
            );
            lf(&mut legs, false, "note", &quoted(&leg.note));
            legs.push_str("\n    }");
        }
        legs.push_str("\n  ]");
        field(&mut out, false, "legs", &legs);
        field(
            &mut out,
            false,
            "lean_sha256",
            &self
                .lean_sha256
                .as_deref()
                .map(&quoted)
                .unwrap_or_else(|| "null".into()),
        );
        field(
            &mut out,
            false,
            "lean_text",
            &self
                .lean_text
                .as_deref()
                .map(&quoted)
                .unwrap_or_else(|| "null".into()),
        );
        let notes: Vec<String> = self.notes.iter().map(|n| quoted(n)).collect();
        field(&mut out, false, "notes", &format!("[{}]", notes.join(", ")));
        out.push_str("\n}\n");
        out
    }

    pub fn export_json_to(&self, path: impl AsRef<std::path::Path>) -> Result<(), String> {
        std::fs::write(path.as_ref(), self.to_json())
            .map_err(|e| format!("write certificate {}: {e}", path.as_ref().display()))
    }

    /// Parse a `ratchet.proof-cert/1` document. Wrong
    /// schema, unknown/missing fields, and hash mismatches
    /// refuse by name; a parsed certificate still needs
    /// [`check_certificate`] for evidence.
    pub fn from_json(text: &str) -> Result<ProofCertificate, String> {
        let root = parse_json(text)?;
        let obj = root.as_obj().ok_or_else(|| {
            "proof certificate JSON root is not an object (named refusal)".to_string()
        })?;
        const FIELDS: &[&str] = &[
            "schema",
            "name",
            "verdict",
            "policy",
            "query_sha256",
            "query_smtlib",
            "legs",
            "lean_sha256",
            "lean_text",
            "notes",
        ];
        for key in obj.keys() {
            if !FIELDS.contains(&key.as_str()) {
                return Err(format!(
                    "proof certificate JSON field `{key}` is unknown (named refusal)"
                ));
            }
        }
        let get_str = |key: &str| -> Result<String, String> {
            obj.get(key)
                .and_then(Json::as_str)
                .map(str::to_string)
                .ok_or_else(|| {
                    format!("proof certificate JSON field `{key}` missing or not a string (named refusal)")
                })
        };
        let get_opt_str = |key: &str| -> Result<Option<String>, String> {
            match obj.get(key) {
                Some(Json::Null) => Ok(None),
                Some(Json::Str(s)) => Ok(Some(s.clone())),
                _ => Err(format!(
                    "proof certificate JSON field `{key}` missing or not a string/null (named refusal)"
                )),
            }
        };
        let schema = get_str("schema")?;
        if schema != "ratchet.proof-cert/1" {
            return Err(format!(
                "proof certificate schema `{schema}` is not ratchet.proof-cert/1 (named refusal)"
            ));
        }
        let legs_json = obj.get("legs").and_then(Json::as_arr).ok_or_else(|| {
            "proof certificate JSON field `legs` missing or not an array (named refusal)"
                .to_string()
        })?;
        let mut legs = Vec::new();
        for leg_json in legs_json {
            legs.push(parse_leg_json(leg_json)?);
        }
        let notes =
            match obj.get("notes").and_then(Json::as_arr) {
                Some(items) => items
                    .iter()
                    .map(|i| {
                        i.as_str().map(str::to_string).ok_or_else(|| {
                            "proof certificate JSON notes entry is not a string (named refusal)"
                                .to_string()
                        })
                    })
                    .collect::<Result<Vec<_>, _>>()?,
                None => return Err(
                    "proof certificate JSON field `notes` missing or not an array (named refusal)"
                        .into(),
                ),
            };
        let cert = ProofCertificate {
            name: get_str("name")?,
            verdict: CertVerdict::parse(&get_str("verdict")?)?,
            policy: get_str("policy")?,
            query_sha256: get_str("query_sha256")?,
            query_smtlib: get_str("query_smtlib")?,
            legs,
            lean_sha256: get_opt_str("lean_sha256")?,
            lean_text: get_opt_str("lean_text")?,
            notes,
        };
        cert.validate_shape()?;
        Ok(cert)
    }
}

fn parse_leg_json(value: &Json) -> Result<CertLeg, String> {
    let obj = value
        .as_obj()
        .ok_or_else(|| "proof certificate leg is not an object (named refusal)".to_string())?;
    const FIELDS: &[&str] = &[
        "engine",
        "program",
        "args",
        "version",
        "verdict",
        "cached",
        "elapsed_ms",
        "model",
        "proof_format",
        "proof_sha256",
        "proof_text",
        "note",
    ];
    for key in obj.keys() {
        if !FIELDS.contains(&key.as_str()) {
            return Err(format!(
                "proof certificate leg field `{key}` is unknown (named refusal)"
            ));
        }
    }
    let get_str = |key: &str| -> Result<String, String> {
        obj.get(key)
            .and_then(Json::as_str)
            .map(str::to_string)
            .ok_or_else(|| {
                format!(
                    "proof certificate leg field `{key}` missing or not a string (named refusal)"
                )
            })
    };
    let get_opt_str = |key: &str| -> Result<Option<String>, String> {
        match obj.get(key) {
            Some(Json::Null) => Ok(None),
            Some(Json::Str(s)) => Ok(Some(s.clone())),
            _ => Err(format!(
                "proof certificate leg field `{key}` missing or not a string/null (named refusal)"
            )),
        }
    };
    let args = match obj.get("args").and_then(Json::as_arr) {
        Some(items) => items
            .iter()
            .map(|i| {
                i.as_str().map(str::to_string).ok_or_else(|| {
                    "proof certificate leg args entry is not a string (named refusal)".to_string()
                })
            })
            .collect::<Result<Vec<_>, _>>()?,
        None => {
            return Err(
                "proof certificate leg field `args` missing or not an array (named refusal)".into(),
            )
        }
    };
    let cached = match obj.get("cached") {
        Some(Json::Bool(b)) => *b,
        _ => {
            return Err(
                "proof certificate leg field `cached` missing or not a bool (named refusal)".into(),
            )
        }
    };
    let elapsed_ms = match obj.get("elapsed_ms") {
        Some(Json::Num(n)) if *n >= 0.0 && n.fract() == 0.0 => *n as u64,
        _ => {
            return Err(
                "proof certificate leg field `elapsed_ms` missing or not a nonnegative integer (named refusal)"
                    .into(),
            )
        }
    };
    let model = match obj.get("model").and_then(Json::as_obj) {
        Some(entries) => {
            let mut model = BTreeMap::new();
            for (k, v) in entries {
                let value: u128 = v
                    .as_str()
                    .and_then(|s| s.parse().ok())
                    .ok_or_else(|| {
                        format!(
                            "proof certificate leg model value for `{k}` is not a decimal string (named refusal)"
                        )
                    })?;
                model.insert(k.clone(), value);
            }
            model
        }
        None => {
            return Err(
                "proof certificate leg field `model` missing or not an object (named refusal)"
                    .into(),
            )
        }
    };
    Ok(CertLeg {
        engine: get_str("engine")?,
        program: get_str("program")?,
        args,
        version: get_str("version")?,
        verdict: get_str("verdict")?,
        cached,
        elapsed_ms,
        model,
        proof_format: get_opt_str("proof_format")?,
        proof_sha256: get_opt_str("proof_sha256")?,
        proof_text: get_opt_str("proof_text")?,
        note: get_str("note")?,
    })
}

fn json_escape(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

#[derive(Clone, Debug)]
enum Json {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vec<Json>),
    Obj(BTreeMap<String, Json>),
}

impl Json {
    fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }
    fn as_arr(&self) -> Option<&[Json]> {
        match self {
            Json::Arr(a) => Some(a),
            _ => None,
        }
    }
    fn as_obj(&self) -> Option<&BTreeMap<String, Json>> {
        match self {
            Json::Obj(o) => Some(o),
            _ => None,
        }
    }
}

fn parse_json(text: &str) -> Result<Json, String> {
    struct Parser<'a> {
        bytes: &'a [u8],
        pos: usize,
    }
    impl Parser<'_> {
        fn ws(&mut self) {
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
                self.pos += 1;
            }
        }
        fn peek(&mut self) -> Result<u8, String> {
            self.ws();
            self.bytes.get(self.pos).copied().ok_or_else(|| {
                "proof certificate JSON ends unexpectedly (named refusal)".to_string()
            })
        }
        fn expect(&mut self, byte: u8) -> Result<(), String> {
            if self.peek()? == byte {
                self.pos += 1;
                Ok(())
            } else {
                Err(format!(
                    "proof certificate JSON expected `{}` at byte {} (named refusal)",
                    byte as char, self.pos
                ))
            }
        }
        fn value(&mut self) -> Result<Json, String> {
            match self.peek()? {
                b'{' => {
                    self.pos += 1;
                    let mut obj = BTreeMap::new();
                    if self.peek()? == b'}' {
                        self.pos += 1;
                        return Ok(Json::Obj(obj));
                    }
                    loop {
                        let key = match self.value()? {
                            Json::Str(s) => s,
                            _ => return Err(
                                "proof certificate JSON object key is not a string (named refusal)"
                                    .into(),
                            ),
                        };
                        self.expect(b':')?;
                        let value = self.value()?;
                        if obj.insert(key.clone(), value).is_some() {
                            return Err(format!(
                                "proof certificate JSON duplicate key `{key}` (named refusal)"
                            ));
                        }
                        match self.peek()? {
                            b',' => self.pos += 1,
                            b'}' => {
                                self.pos += 1;
                                return Ok(Json::Obj(obj));
                            }
                            other => {
                                return Err(format!(
                                "proof certificate JSON expected , or }} got `{}` (named refusal)",
                                other as char
                            ))
                            }
                        }
                    }
                }
                b'[' => {
                    self.pos += 1;
                    let mut arr = Vec::new();
                    if self.peek()? == b']' {
                        self.pos += 1;
                        return Ok(Json::Arr(arr));
                    }
                    loop {
                        arr.push(self.value()?);
                        match self.peek()? {
                            b',' => self.pos += 1,
                            b']' => {
                                self.pos += 1;
                                return Ok(Json::Arr(arr));
                            }
                            other => {
                                return Err(format!(
                                "proof certificate JSON expected , or ] got `{}` (named refusal)",
                                other as char
                            ))
                            }
                        }
                    }
                }
                b'"' => Ok(Json::Str(self.string()?)),
                b't' => self.literal("true", Json::Bool(true)),
                b'f' => self.literal("false", Json::Bool(false)),
                b'n' => self.literal("null", Json::Null),
                b'-' | b'0'..=b'9' => self.number(),
                other => Err(format!(
                    "proof certificate JSON unexpected `{}` at byte {} (named refusal)",
                    other as char, self.pos
                )),
            }
        }
        fn literal(&mut self, word: &str, value: Json) -> Result<Json, String> {
            if self.bytes[self.pos..].starts_with(word.as_bytes()) {
                self.pos += word.len();
                Ok(value)
            } else {
                Err(format!(
                    "proof certificate JSON bad literal at byte {} (named refusal)",
                    self.pos
                ))
            }
        }
        fn number(&mut self) -> Result<Json, String> {
            let start = self.pos;
            while self.pos < self.bytes.len()
                && matches!(
                    self.bytes[self.pos],
                    b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9'
                )
            {
                self.pos += 1;
            }
            let text = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|_| {
                "proof certificate JSON number is not UTF-8 (named refusal)".to_string()
            })?;
            text.parse::<f64>()
                .map(Json::Num)
                .map_err(|_| format!("proof certificate JSON bad number `{text}` (named refusal)"))
        }
        fn string(&mut self) -> Result<String, String> {
            self.expect(b'"')?;
            let mut out = String::new();
            loop {
                let byte = *self.bytes.get(self.pos).ok_or_else(|| {
                    "proof certificate JSON unterminated string (named refusal)".to_string()
                })?;
                self.pos += 1;
                match byte {
                    b'"' => return Ok(out),
                    b'\\' => {
                        let esc = *self.bytes.get(self.pos).ok_or_else(|| {
                            "proof certificate JSON unterminated escape (named refusal)".to_string()
                        })?;
                        self.pos += 1;
                        match esc {
                            b'"' => out.push('"'),
                            b'\\' => out.push('\\'),
                            b'/' => out.push('/'),
                            b'b' => out.push('\u{0008}'),
                            b'f' => out.push('\u{000c}'),
                            b'n' => out.push('\n'),
                            b'r' => out.push('\r'),
                            b't' => out.push('\t'),
                            b'u' => {
                                let hex =
                                    self.bytes.get(self.pos..self.pos + 4).ok_or_else(|| {
                                        "proof certificate JSON short \\u escape (named refusal)"
                                            .to_string()
                                    })?;
                                let hex = std::str::from_utf8(hex).map_err(|_| {
                                    "proof certificate JSON bad \\u escape (named refusal)"
                                        .to_string()
                                })?;
                                let mut code = u32::from_str_radix(hex, 16).map_err(|_| {
                                    "proof certificate JSON bad \\u escape (named refusal)"
                                        .to_string()
                                })?;
                                self.pos += 4;
                                // Surrogate pair.
                                if (0xd800..0xdc00).contains(&code)
                                    && self.bytes.get(self.pos..self.pos + 2) == Some(b"\\u")
                                {
                                    let hex2 = std::str::from_utf8(
                                        &self.bytes[self.pos + 2..self.pos + 6],
                                    )
                                    .unwrap_or("");
                                    if let Ok(low) = u32::from_str_radix(hex2, 16) {
                                        if (0xdc00..0xe000).contains(&low) {
                                            code =
                                                0x10000 + ((code - 0xd800) << 10) + (low - 0xdc00);
                                            self.pos += 6;
                                        }
                                    }
                                }
                                out.push(char::from_u32(code).ok_or_else(|| {
                                    "proof certificate JSON \\u escape is not a scalar (named refusal)"
                                        .to_string()
                                })?);
                            }
                            other => {
                                return Err(format!(
                                    "proof certificate JSON bad escape `\\{}` (named refusal)",
                                    other as char
                                ))
                            }
                        }
                    }
                    _ => {
                        // Reassemble one UTF-8 scalar.
                        let start = self.pos - 1;
                        let mut end = self.pos;
                        while end < self.bytes.len() && (self.bytes[end] & 0xc0) == 0x80 {
                            end += 1;
                        }
                        let s = std::str::from_utf8(&self.bytes[start..end]).map_err(|_| {
                            "proof certificate JSON string is not UTF-8 (named refusal)".to_string()
                        })?;
                        out.push_str(s);
                        self.pos = end;
                    }
                }
            }
        }
    }
    let mut parser = Parser {
        bytes: text.as_bytes(),
        pos: 0,
    };
    let value = parser.value()?;
    parser.ws();
    if parser.pos != text.len() {
        return Err("proof certificate JSON has trailing content (named refusal)".into());
    }
    Ok(value)
}

// ---------- SHA-256 (no new dependencies) ----------

/// SHA-256 hex digest. Hand-rolled (zero-new-dependencies
/// discipline); pinned by the standard test vectors in
/// `tests/proof_cert.rs`.
pub fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = data.to_vec();
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[i * 4],
                chunk[i * 4 + 1],
                chunk[i * 4 + 2],
                chunk[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let (mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh) =
            (h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]);
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ (!e & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (slot, value) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *slot = slot.wrapping_add(value);
        }
    }
    h.iter().map(|v| format!("{v:08x}")).collect()
}
