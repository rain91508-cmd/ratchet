//! Signoff / impact / requirements dogfood
//! (2026-12-30): the crate signs off its own encoded
//! PipeValidCL in CI. Differential: a regenerated
//! baseline carry-forwards exactly on the next run;
//! mutations stale exactly the obligations they touch
//! (requirement-text edit -> its linked obligation
//! only, source-digest tamper -> both obligations over
//! that source, dangling evidence link -> named
//! refusal). The committed requirement set must equal
//! the canonical set byte for byte. Tool/solver
//! absence is skip-with-lines (failure under the
//! REQUIRE gates).

use ratchet_formal::dogfood::{
    dogfood_requirement_set, run_dogfood_signoff, DogfoodOptions, DOGFOOD_CONNECTIVITY_OBLIGATION,
    DOGFOOD_IC3_OBLIGATION, DOGFOOD_MANIFEST_NAME,
};
use ratchet_formal::impact::RegressionManifest;
use ratchet_formal::requirements::{EvidenceLink, RequirementSet};
use ratchet_formal::signoff::SignoffStatus;
use ratchet_formal::{solver_gate, SolverConfig};
use std::path::PathBuf;

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("ratchet-dogfood-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    dir
}

fn options(dir: &PathBuf, update_baseline: bool) -> DogfoodOptions {
    DogfoodOptions {
        requirements: dir.join("requirements.json"),
        baseline: dir.join("manifest.json"),
        out_dir: dir.join("out"),
        update_baseline,
        solver: SolverConfig::from_env().expect("solver config"),
    }
}

fn write_requirements(dir: &PathBuf, set: &RequirementSet) {
    std::fs::write(dir.join("requirements.json"), set.to_json()).expect("write requirements");
}

#[test]
fn dogfood_committed_artifacts_match_canonical() {
    // No solver needed: the committed requirement set
    // is the canonical set, and the committed baseline
    // parses under the dogfood manifest name with both
    // obligations recorded proven. A stale baseline
    // (inputs moved) is the CI dogfood step's gate,
    // not this test's — it needs the discharge.
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let requirements = std::fs::read_to_string(root.join("formal-signoff/requirements.json"))
        .expect("committed formal-signoff/requirements.json");
    assert_eq!(
        requirements.trim(),
        dogfood_requirement_set().to_json(),
        "committed requirements drifted from canonical; \
         regenerate with ratchet-formal-signoff --print-requirements"
    );
    let baseline = std::fs::read_to_string(root.join("formal-signoff/manifest.json"))
        .expect("committed formal-signoff/manifest.json");
    let manifest = RegressionManifest::from_json(&baseline).expect("baseline parses");
    assert_eq!(manifest.name, DOGFOOD_MANIFEST_NAME);
    for obligation in [DOGFOOD_IC3_OBLIGATION, DOGFOOD_CONNECTIVITY_OBLIGATION] {
        let verdict = manifest
            .verdicts
            .iter()
            .find(|v| v.obligation == obligation)
            .unwrap_or_else(|| panic!("baseline records no verdict for {obligation}"));
        assert_eq!(verdict.status, "proven", "{obligation}");
    }
}

#[test]
fn dogfood_baseline_roundtrip_and_mutations() {
    if !solver_gate("dogfood_baseline_roundtrip_and_mutations") {
        return;
    }
    let dir = temp_dir("roundtrip");
    write_requirements(&dir, &dogfood_requirement_set());

    // No baseline, no update: not ready, named, and
    // the discharge still happened (artifacts written).
    let report = run_dogfood_signoff(&options(&dir, false)).expect("run without baseline");
    assert!(!report.ready, "{}", report.summary());
    assert!(
        report.failures.iter().any(|f| f.contains("no baseline")),
        "{}",
        report.summary()
    );
    assert!(dir.join("out/signoff.json").exists());

    // Regenerate: ready, bundle Conditional (corpus-
    // scope exclusion plus the encoder assumptions the
    // adapters ledger), trace Conditional modulo those
    // named assumptions — proven evidence, honestly not
    // Verified — baseline written.
    let report = run_dogfood_signoff(&options(&dir, true)).expect("update baseline");
    assert!(report.ready, "{}", report.summary());
    assert!(report.baseline_updated);
    assert_eq!(report.bundle.status(), SignoffStatus::Conditional);
    assert!(report.trace.signoff_ready(), "{}", report.trace.summary());
    assert_eq!(report.trace.census().conditional, 3);
    assert_eq!(report.trace.census().verified, 0);
    assert!(dir.join("manifest.json").exists());

    // Check against the fresh baseline: exact
    // carry-forward, ready.
    let report = run_dogfood_signoff(&options(&dir, false)).expect("check baseline");
    assert!(report.ready, "{}", report.summary());
    let selection = report.selection.expect("selection computed");
    assert!(selection.all_carry_forward(), "{}", selection.render());
    assert_eq!(selection.carry_forward.len(), 2);
    assert!(report.definition_drift.is_empty());

    // Mutation 1: requirement-text edit stales exactly
    // its linked obligation.
    let mut mutated = dogfood_requirement_set();
    for req in &mut mutated.requirements {
        if req.id == "REQ-PIPE-1" {
            req.text.push_str(" (mutated)");
        }
    }
    write_requirements(&dir, &mutated);
    let report = run_dogfood_signoff(&options(&dir, false)).expect("mutated requirement");
    assert!(!report.ready, "{}", report.summary());
    let selection = report.selection.expect("selection computed");
    assert_eq!(
        selection.affected_names(),
        vec![DOGFOOD_IC3_OBLIGATION],
        "{}",
        selection.render()
    );
    assert_eq!(
        selection.carry_forward,
        vec![DOGFOOD_CONNECTIVITY_OBLIGATION.to_string()]
    );
    write_requirements(&dir, &dogfood_requirement_set());

    // Mutation 2: tampered source digest in the
    // baseline stales both obligations over that
    // source, and the baseline is not rewritten by a
    // check run.
    let baseline_path = dir.join("manifest.json");
    let mut manifest =
        RegressionManifest::from_json(&std::fs::read_to_string(&baseline_path).unwrap())
            .expect("baseline parses");
    for input in &mut manifest.inputs {
        if input.name == "elastic.rs" {
            input.digest = "0".repeat(64);
        }
    }
    std::fs::write(&baseline_path, manifest.to_json()).unwrap();
    let report = run_dogfood_signoff(&options(&dir, false)).expect("tampered baseline");
    assert!(!report.ready, "{}", report.summary());
    let selection = report.selection.expect("selection computed");
    assert_eq!(selection.affected.len(), 2, "{}", selection.render());
    assert!(selection.carry_forward.is_empty());

    // Mutation 3: dangling evidence link refuses by
    // name before any signoff is claimed.
    let mut dangling = dogfood_requirement_set();
    dangling.requirements[1].evidence = vec![EvidenceLink::verifies("no-such-obligation")];
    write_requirements(&dir, &dangling);
    let err = run_dogfood_signoff(&options(&dir, false)).expect_err("dangling link refuses");
    assert!(err.contains("no-such-obligation"), "{err}");

    let _ = std::fs::remove_dir_all(&dir);
}
