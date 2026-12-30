//! Impact auto-dependency extraction: the graph is
//! derived from encoded designs, solver config, queries,
//! certificates, signoff bundles and Rust file closures
//! instead of hand-wired. Differential: changing exactly
//! one extracted input stales exactly its obligations;
//! mutations (mislabelled source, tampered certificate,
//! missing module, conflicting merge) refuse by name.

use ratchet_formal::cert::{sha256_hex, CertLeg, CertVerdict, ProofCertificate};
use ratchet_formal::impact::RegressionManifest;
use ratchet_formal::impact_auto::{
    extract_certificate_impact, extract_encoded_impact, extract_query_impact,
    extract_rust_file_impact, extract_signoff_impact, extract_solver_config_impact,
};
use ratchet_formal::signoff::{
    SignoffBundle, SignoffLedgerEntry, SignoffLedgerKind, SignoffLedgerStatus,
    SignoffObligation, SignoffObligationStatus,
};
use ratchet_formal::smt::{Expr, Query};
use ratchet_formal::{
    encode, AgreementPolicy, EncodeConfig, EngineConfig, EngineKind, SolverConfig,
};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = COUNTER.fetch_add(1, Ordering::SeqCst);
    let dir = std::env::temp_dir().join(format!(
        "ratchet-impact-auto-{tag}-{}-{n}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn write(path: &PathBuf, text: &str) {
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, text).unwrap();
}

const SRC: &str = r#"use ratchet::{cl_component, cl_impl, Next};

#[cl_component]
pub struct AutoCL {
    #[state(default = 0)]
    pub count: u64,
    #[next]
    pub count_next: Next<u64>,
}
impl AutoCL {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl AutoCL {
    #[once]
    pub fn step(&mut self) {
        self.count_next.set(self.count + 1);
    }
}
"#;

fn encode_src(src: &str, extra: &str) -> ratchet_formal::Encoded {
    let cfg = EncodeConfig::new("AutoCL")
        .source_names(vec!["auto.rs".to_string(), "notes.rs".to_string()]);
    encode(&[src, extra], &cfg).expect("AutoCL encodes")
}

#[test]
fn encoded_extraction_stales_on_source_and_artifact_change() {
    let enc = encode_src(SRC, "// notes v1\n");
    let extracted = extract_encoded_impact(
        "auto-safety",
        "ic3",
        &enc,
        &[("auto.rs", SRC.as_bytes()), ("notes.rs", b"// notes v1\n")],
        None,
    )
    .unwrap();
    // Every encoder source is wired, spanned or not, plus
    // the artifact digest.
    assert_eq!(
        extracted.obligations[0].inputs,
        vec!["auto.rs", "encoded:AutoCL", "notes.rs"]
    );
    assert!(
        extracted.notes.iter().any(|n| n.contains("notes.rs")),
        "{:?}",
        extracted.notes
    );
    let mut manifest = extracted.clone().into_manifest("nightly").unwrap();
    manifest.record_verdict("auto-safety", "proven").unwrap();
    // Identical re-extraction carries forward.
    let sel = manifest.select(&extracted.inputs).unwrap();
    assert!(sel.all_carry_forward(), "{}", sel.render());
    // The unspanned source changes: still stales (the
    // encoder consumed it) — the hand-wired graph's
    // silent-miss case.
    let enc2 = encode_src(SRC, "// notes v2\n");
    let extracted2 = extract_encoded_impact(
        "auto-safety",
        "ic3",
        &enc2,
        &[("auto.rs", SRC.as_bytes()), ("notes.rs", b"// notes v2\n")],
        None,
    )
    .unwrap();
    let sel = manifest.select(&extracted2.inputs).unwrap();
    assert_eq!(sel.affected_names(), vec!["auto-safety"]);
    assert_eq!(sel.changed_inputs, vec!["notes.rs"]);
    // Artifact-only change (same sources, different
    // lowering): the encoded digest moves.
    let changed_src = SRC.replace("count + 1", "count + 2");
    let enc3 = encode_src(&changed_src, "// notes v1\n");
    let extracted3 = extract_encoded_impact(
        "auto-safety",
        "ic3",
        &enc3,
        // Deliberately the original source bytes: only the
        // artifact input may differ.
        &[("auto.rs", SRC.as_bytes()), ("notes.rs", b"// notes v1\n")],
        None,
    )
    .unwrap();
    let sel = manifest.select(&extracted3.inputs).unwrap();
    assert_eq!(sel.changed_inputs, vec!["encoded:AutoCL"]);
    assert_eq!(sel.affected_names(), vec!["auto-safety"]);

    // Mutations refuse by name: mislabelled source,
    // wrong source count.
    let err = extract_encoded_impact(
        "auto-safety",
        "ic3",
        &enc,
        &[("fifo.rs", SRC.as_bytes()), ("notes.rs", b"x")],
        None,
    )
    .unwrap_err();
    assert!(err.contains("fifo.rs") && err.contains("auto.rs"), "{err}");
    let err = extract_encoded_impact(
        "auto-safety",
        "ic3",
        &enc,
        &[("auto.rs", SRC.as_bytes())],
        None,
    )
    .unwrap_err();
    assert!(err.contains("parallel"), "{err}");
}

#[test]
fn solver_config_and_query_extraction_bind_binary_and_text() {
    let dir = temp_dir("solver");
    let fake_z3 = dir.join("z3");
    write(&fake_z3, "fake z3 v1");
    let config = SolverConfig {
        engines: vec![
            EngineConfig::with_program(EngineKind::Z3, fake_z3.to_string_lossy()),
            EngineConfig::with_program(EngineKind::Cvc5, "no-such-cvc5-binary-xyz"),
        ],
        timeout: Duration::from_secs(60),
        policy: AgreementPolicy::PairRequired,
        proof_cache: None,
        portfolio_workers: 1,
    };
    let extracted = extract_solver_config_impact(&config).unwrap();
    assert_eq!(
        extracted.input_names(),
        vec!["solver:z3", "solver:cvc5", "solver-config"]
    );
    // Unresolved program is a named note, not silence.
    assert!(
        extracted
            .notes
            .iter()
            .any(|n| n.contains("no-such-cvc5-binary-xyz")),
        "{:?}",
        extracted.notes
    );
    // Solver binary upgrade under the same path moves
    // the engine digest and the config digest.
    write(&fake_z3, "fake z3 v2");
    let upgraded = extract_solver_config_impact(&config).unwrap();
    assert_ne!(extracted.inputs[0].digest, upgraded.inputs[0].digest);
    assert_ne!(extracted.inputs[2].digest, upgraded.inputs[2].digest);
    assert_eq!(extracted.inputs[1].digest, upgraded.inputs[1].digest);
    // Timeout is part of the config identity.
    let mut slower = config.clone();
    slower.timeout = Duration::from_secs(120);
    let slower = extract_solver_config_impact(&slower).unwrap();
    assert_ne!(upgraded.inputs[2].digest, slower.inputs[2].digest);

    // Query text identity: one assert changed, digest moves.
    let mut q = Query::new();
    q.assert(Expr::bool_var("a"));
    let one = extract_query_impact("q1", "smt", &q, Some(&config)).unwrap();
    assert!(one.obligations[0]
        .inputs
        .contains(&"query:q1".to_string()));
    assert!(one.obligations[0]
        .inputs
        .contains(&"solver-config".to_string()));
    q.assert(Expr::bool_var("a").not());
    let two = extract_query_impact("q1", "smt", &q, Some(&config)).unwrap();
    let digest = |e: &ratchet_formal::impact_auto::ExtractedImpact| {
        e.inputs
            .iter()
            .find(|i| i.name == "query:q1")
            .unwrap()
            .digest
            .clone()
    };
    assert_ne!(digest(&one), digest(&two));
    let _ = std::fs::remove_dir_all(&dir);
}

fn certificate(version: &str) -> ProofCertificate {
    let query = "(assert false)\n";
    let leg = |engine: &str| CertLeg {
        engine: engine.to_string(),
        program: engine.to_string(),
        args: vec!["-smt2".to_string()],
        version: version.to_string(),
        verdict: "unsat".to_string(),
        cached: false,
        elapsed_ms: 3,
        model: BTreeMap::new(),
        proof_format: None,
        proof_text: None,
        proof_sha256: None,
        note: String::new(),
    };
    ProofCertificate {
        name: "bool-unsat".to_string(),
        query_smtlib: query.to_string(),
        query_sha256: sha256_hex(query.as_bytes()),
        verdict: CertVerdict::Unsat,
        policy: "pair".to_string(),
        legs: vec![leg("z3"), leg("cvc5")],
        lean_text: None,
        lean_sha256: None,
        notes: Vec::new(),
    }
}

#[test]
fn certificate_and_signoff_extraction() {
    let cert = certificate("z3 4.15");
    let extracted = extract_certificate_impact(&cert).unwrap();
    assert_eq!(extracted.obligations[0].class, "proof-certificate");
    for input in [
        "certificate-query:bool-unsat",
        "certificate:bool-unsat",
        "solver-leg:z3",
        "solver-leg:cvc5",
    ] {
        assert!(
            extracted.obligations[0].inputs.contains(&input.to_string()),
            "{input} in {:?}",
            extracted.obligations[0].inputs
        );
    }
    // Engine version change moves exactly the leg inputs.
    let newer = extract_certificate_impact(&certificate("z3 4.16")).unwrap();
    let changed: Vec<&str> = extracted
        .inputs
        .iter()
        .zip(newer.inputs.iter())
        .filter(|(a, b)| a.digest != b.digest)
        .map(|(a, _)| a.name.as_str())
        .collect();
    assert_eq!(changed, vec!["solver-leg:z3", "solver-leg:cvc5"]);
    // Elapsed/cache provenance does not move identity.
    let mut rerun = certificate("z3 4.15");
    rerun.legs[0].elapsed_ms = 999;
    rerun.legs[0].cached = true;
    assert_eq!(
        extract_certificate_impact(&rerun).unwrap().inputs,
        extracted.inputs
    );
    // Tampered query refuses (shape gate runs first).
    let mut tampered = certificate("z3 4.15");
    tampered.query_smtlib = "(assert true)\n".to_string();
    assert!(extract_certificate_impact(&tampered)
        .unwrap_err()
        .contains("hash mismatch"));

    // Signoff: ledger entries wire to the obligations
    // naming them; engine legs become inputs.
    let mut bundle = SignoffBundle::new("release");
    let mut obligation = SignoffObligation::new(
        "counter-safety",
        "ic3",
        SignoffObligationStatus::Proven,
        "pair-required",
    );
    obligation.engines = vec!["z3".to_string(), "cvc5".to_string()];
    bundle.add_obligation(obligation);
    bundle.add_obligation(SignoffObligation::new(
        "fifo-safety",
        "ic3",
        SignoffObligationStatus::Proven,
        "pair-required",
    ));
    bundle.add_ledger(SignoffLedgerEntry {
        name: "fairness-en".to_string(),
        kind: SignoffLedgerKind::Fairness,
        owner: "counter".to_string(),
        status: SignoffLedgerStatus::Assumed,
        detail: "always eventually en".to_string(),
        obligations: vec!["counter-safety".to_string()],
    });
    let extracted = extract_signoff_impact(&bundle).unwrap();
    let counter = &extracted.obligations[0];
    assert!(counter
        .inputs
        .contains(&"ledger:fairness:counter:fairness-en".to_string()));
    assert!(counter.inputs.contains(&"solver-engine:z3".to_string()));
    // fifo-safety has no ledger/engine wiring: no inputs,
    // and that is visible in the extraction, not hidden.
    assert!(extracted.obligations[1].inputs.is_empty());
    // Ledger detail change moves the ledger digest.
    let mut bundle2 = bundle.clone();
    bundle2.ledger[0].detail = "always eventually en and grant".to_string();
    let extracted2 = extract_signoff_impact(&bundle2).unwrap();
    assert_ne!(extracted.inputs[0].digest, extracted2.inputs[0].digest);
    // Ledger naming a ghost obligation refuses by name.
    let mut bundle3 = bundle.clone();
    bundle3.ledger[0].obligations = vec!["ghost".to_string()];
    assert!(extract_signoff_impact(&bundle3)
        .unwrap_err()
        .contains("ghost"));
}

#[test]
fn rust_file_closure_extracts_transitive_files() {
    let dir = temp_dir("closure");
    write(
        &dir.join("Cargo.toml"),
        "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n\
         [dependencies]\nhelper = { path = \"helper\" }\n",
    );
    write(&dir.join("helper/Cargo.toml"), "[package]\nname = \"helper\"\n");
    write(&dir.join("helper/src/lib.rs"), "pub fn h() {}\n");
    write(
        &dir.join("src/lib.rs"),
        "pub mod counter;\npub mod nested;\n\
         #[path = \"renamed.rs\"]\npub mod alias;\n\
         use crate::counter::Counter;\n\
         use std::collections::BTreeMap;\n\
         pub const SPEC: &str = include_str!(\"spec.md\");\n\
         #[cfg(feature = \"nope\")]\npub mod absent;\n",
    );
    write(&dir.join("src/spec.md"), "spec v1\n");
    write(
        &dir.join("src/counter.rs"),
        "pub struct Counter;\nmod inner;\nuse self::inner::x;\n",
    );
    write(&dir.join("src/counter/inner.rs"), "pub fn x() {}\n");
    write(&dir.join("src/nested/mod.rs"), "pub mod leaf;\n");
    write(&dir.join("src/nested/leaf.rs"), "use super::super::counter::Counter;\n");
    write(&dir.join("src/renamed.rs"), "pub fn a() {}\n");
    write(&dir.join("src/unused.rs"), "pub fn unused() {}\n");

    let extracted =
        extract_rust_file_impact("demo-safety", "ic3", &dir, &["src/lib.rs"]).unwrap();
    let inputs: Vec<&str> = extracted.input_names();
    for expected in [
        "Cargo.toml",
        "helper/Cargo.toml",
        "helper/src/lib.rs",
        "src/alias.rs",
        "src/counter.rs",
        "src/counter/inner.rs",
        "src/lib.rs",
        "src/nested/leaf.rs",
        "src/nested/mod.rs",
        "src/renamed.rs",
        "src/spec.md",
    ] {
        // #[path] file is renamed.rs; alias.rs must NOT appear.
        if expected == "src/alias.rs" {
            assert!(!inputs.contains(&expected), "{inputs:?}");
        } else {
            assert!(inputs.contains(&expected), "{expected} in {inputs:?}");
        }
    }
    assert!(!inputs.contains(&"src/unused.rs"), "{inputs:?}");
    // Boundaries are notes: external root + cfg-gated mod.
    assert!(
        extracted.notes.iter().any(|n| n.contains("std")),
        "{:?}",
        extracted.notes
    );
    assert!(
        extracted.notes.iter().any(|n| n.contains("absent")),
        "{:?}",
        extracted.notes
    );

    // Differential: changing one transitive file stales
    // the obligation; changing an unreferenced file does
    // not even appear as an input.
    let mut manifest = extracted.clone().into_manifest("nightly").unwrap();
    manifest.record_verdict("demo-safety", "proven").unwrap();
    write(&dir.join("src/counter/inner.rs"), "pub fn x() { /* v2 */ }\n");
    let current =
        extract_rust_file_impact("demo-safety", "ic3", &dir, &["src/lib.rs"]).unwrap();
    let sel = manifest.select(&current.inputs).unwrap();
    assert_eq!(sel.changed_inputs, vec!["src/counter/inner.rs"]);
    assert_eq!(sel.affected_names(), vec!["demo-safety"]);
    write(&dir.join("src/unused.rs"), "pub fn unused() { /* v2 */ }\n");
    let current2 =
        extract_rust_file_impact("demo-safety", "ic3", &dir, &["src/lib.rs"]).unwrap();
    assert_eq!(current.inputs, current2.inputs);

    // Mutations refuse by name: missing module, ambiguous
    // module, escaping entry, non-literal include.
    write(&dir.join("src/lib.rs"), "pub mod missing;\n");
    assert!(extract_rust_file_impact("o", "ic3", &dir, &["src/lib.rs"])
        .unwrap_err()
        .contains("missing"));
    write(&dir.join("src/lib.rs"), "pub mod dup;\n");
    write(&dir.join("src/dup.rs"), "");
    write(&dir.join("src/dup/mod.rs"), "");
    assert!(extract_rust_file_impact("o", "ic3", &dir, &["src/lib.rs"])
        .unwrap_err()
        .contains("ambiguous"));
    assert!(extract_rust_file_impact("o", "ic3", &dir, &["../outside.rs"])
        .unwrap_err()
        .contains("escapes"));
    write(
        &dir.join("src/lib.rs"),
        "pub const S: &str = include_str!(concat!(\"a\", \"b\"));\n",
    );
    assert!(extract_rust_file_impact("o", "ic3", &dir, &["src/lib.rs"])
        .unwrap_err()
        .contains("non-literal"));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn merge_refuses_conflicts_and_is_all_or_nothing() {
    let enc = encode_src(SRC, "// notes\n");
    let extracted = extract_encoded_impact(
        "auto-safety",
        "ic3",
        &enc,
        &[("auto.rs", SRC.as_bytes()), ("notes.rs", b"// notes\n")],
        None,
    )
    .unwrap();
    let mut manifest = RegressionManifest::new("nightly");
    extracted.merge_into(&mut manifest).unwrap();
    // Idempotent re-merge.
    extracted.merge_into(&mut manifest).unwrap();
    assert_eq!(manifest.obligations.len(), 1);
    // Same input name, different digest: refuse, and the
    // manifest is untouched.
    let before = manifest.to_json();
    let enc2 = encode_src(SRC, "// changed\n");
    let conflicting = extract_encoded_impact(
        "auto-safety",
        "ic3",
        &enc2,
        &[("auto.rs", SRC.as_bytes()), ("notes.rs", b"// changed\n")],
        None,
    )
    .unwrap();
    let err = conflicting.merge_into(&mut manifest).unwrap_err();
    assert!(err.contains("notes.rs"), "{err}");
    assert_eq!(manifest.to_json(), before);
    // Union + wiring composition.
    let mut q = Query::new();
    q.assert(Expr::bool_var("a"));
    let query = extract_query_impact("auto-query", "smt", &q, None).unwrap();
    let mut both = extracted.union(query).unwrap();
    both.add_obligation_inputs("auto-safety", &["query:auto-query"])
        .unwrap();
    assert!(both.obligations[0]
        .inputs
        .contains(&"query:auto-query".to_string()));
    assert!(both
        .add_obligation_inputs("auto-safety", &["query:ghost"])
        .unwrap_err()
        .contains("ghost"));
}
