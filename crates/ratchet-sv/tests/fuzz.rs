//! Model-fuzzer smoke test (SV P1 gate): CI-fast fixed seed set
//! by default; campaign size via RATCHET_SV_FUZZ_MODELS /
//! RATCHET_SV_FUZZ_CYCLES / RATCHET_SV_FUZZ_SEED_START. Absent
//! tools print an explicit SKIP line (never a silent pass);
//! RATCHET_SV_REQUIRE_TOOLS=1 makes absence a failure. Emission
//! of every generated model always runs, tools or not.

use ratchet_sv::fuzz::{run_campaign, FuzzConfig};

fn env_usize(name: &str, default: usize) -> usize {
    std::env::var(name)
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(default)
}

#[test]
fn fuzz_models_cl_vs_sv() {
    let cfg = FuzzConfig {
        seed_start: env_usize("RATCHET_SV_FUZZ_SEED_START", 1) as u64,
        models: env_usize("RATCHET_SV_FUZZ_MODELS", 6),
        cycles: env_usize("RATCHET_SV_FUZZ_CYCLES", 90),
        jobs: env_usize("RATCHET_SV_FUZZ_JOBS", 6),
        icarus_every: env_usize("RATCHET_SV_FUZZ_ICARUS_EVERY", 3),
    };
    let report = run_campaign(&cfg).expect("fuzz campaign");
    eprintln!(
        "fuzz: compared {}/{} models, {} cycles, shapes={}, rejected={}, failures={}",
        report.compared,
        report.models,
        report.cycles_compared,
        report.shapes.len(),
        report.rejected.len(),
        report.failures.len()
    );
    assert!(
        report.rejected.is_empty(),
        "generated models rejected: {:?}",
        report.rejected
    );
    assert!(
        report.failures.is_empty(),
        "fuzz failures: {:?}",
        report.failures
    );
    if report.skipped.is_none() {
        assert_eq!(report.compared, report.models);
        assert!(
            report.shapes.len() >= 40,
            "shape coverage: {:?}",
            report.shapes
        );
    }
}
