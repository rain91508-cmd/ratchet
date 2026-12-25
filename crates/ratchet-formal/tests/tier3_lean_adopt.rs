//! lean-smt adoption gate (opt-in package
//! `formal-lean-adopt/`).
//!
//! The package discharges generated-VC leaf-abstracted
//! conjuncts by lean-smt reconstruction (kernel-checked,
//! axiom-gated). Its dependency weight (602 jobs,
//! ~811 MB `.lake`, measured in the probe) keeps it out
//! of the default build and CI: this test checks the
//! package shape and pinned revisions always, and runs
//! `formal-lean-adopt/check.sh` only when
//! `RATCHET_FORMAL_LEAN_ADOPT=1` is set explicitly.
//! Skip is with lines, never assert-after-skip.

use std::path::PathBuf;
use std::process::Command;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

#[test]
fn tier3_lean_adopt_package_shape() {
    let root = repo_root().join("formal-lean-adopt");
    for f in [
        "lakefile.lean",
        "lake-manifest.json",
        "lean-toolchain",
        "check.sh",
        "Adopt/Fragment.lean",
        "Adopt/Conjuncts.lean",
        "Adopt/AxiomGate.lean",
        "refuse/bv_comm.lean",
        "refuse/vc_state.lean",
        "refuse/option_binder.lean",
        "refuse/mod_goal.lean",
        "refuse/function_binder.lean",
    ] {
        assert!(root.join(f).exists(), "missing formal-lean-adopt/{f}");
    }
    // Same pinned lean-smt revision as the probe verdict.
    let manifest =
        std::fs::read_to_string(root.join("lake-manifest.json")).unwrap();
    assert!(
        manifest.contains("0f959736c07c7f0b49812b84bf4ef8b3534a6c3b"),
        "lean-smt rev pin drifted from probe"
    );
    let toolchain =
        std::fs::read_to_string(root.join("lean-toolchain")).unwrap();
    assert_eq!(toolchain.trim(), "leanprover/lean4:v4.37.1");
}

#[test]
fn tier3_lean_adopt_check_opt_in() {
    if std::env::var("RATCHET_FORMAL_LEAN_ADOPT").is_err() {
        println!(
            "SKIP tier3_lean_adopt_check_opt_in \
             (set RATCHET_FORMAL_LEAN_ADOPT=1; opt-in package, \
             602-job dependency weight)"
        );
        return;
    }
    let out = Command::new("sh")
        .arg(repo_root().join("formal-lean-adopt/check.sh"))
        .output()
        .expect("run formal-lean-adopt/check.sh");
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let stderr = String::from_utf8_lossy(&out.stderr).to_string();
    eprint!("{stdout}{stderr}");
    assert!(out.status.success(), "formal-lean-adopt/check.sh failed");
    assert!(
        stdout.contains("OK axiom gate"),
        "axiom gate line missing: {stdout}"
    );
    assert_eq!(
        stdout.matches("OK refuse/").count(),
        5,
        "refusal gates: {stdout}"
    );
}
