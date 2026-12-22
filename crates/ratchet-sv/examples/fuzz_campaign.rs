//! Model-fuzzer campaign CLI (SV P1 gate).
//!
//! Usage: cargo run -p ratchet-sv --example fuzz_campaign --
//!   [--seed-start N] [--models N] [--cycles N] [--jobs N]
//!   [--icarus-every N]
//! Env equivalents: RATCHET_SV_FUZZ_SEED_START / _MODELS /
//! _CYCLES / _JOBS / _ICARUS_EVERY. Tool discovery and failure
//! artifacts follow `ratchet_sv::fuzz` module docs. Exit status
//! is nonzero on any failure or rejection.

use ratchet_sv::fuzz::{run_campaign, FuzzConfig};

fn arg(name: &str, env: &str, default: u64) -> u64 {
    let args: Vec<String> = std::env::args().collect();
    for w in args.windows(2) {
        if w[0] == name {
            return w[1].parse().unwrap_or(default);
        }
    }
    std::env::var(env)
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(default)
}

fn main() {
    let cfg = FuzzConfig {
        seed_start: arg("--seed-start", "RATCHET_SV_FUZZ_SEED_START", 1),
        models: arg("--models", "RATCHET_SV_FUZZ_MODELS", 240) as usize,
        cycles: arg("--cycles", "RATCHET_SV_FUZZ_CYCLES", 220) as usize,
        jobs: arg("--jobs", "RATCHET_SV_FUZZ_JOBS", 8) as usize,
        icarus_every: arg("--icarus-every", "RATCHET_SV_FUZZ_ICARUS_EVERY", 4) as usize,
    };
    println!(
        "fuzz campaign: seeds {}..{} models={} cycles={} jobs={} icarus_every={}",
        cfg.seed_start,
        cfg.seed_start + cfg.models as u64,
        cfg.models,
        cfg.cycles,
        cfg.jobs,
        cfg.icarus_every
    );
    match run_campaign(&cfg) {
        Ok(report) => {
            println!(
                "compared {}/{} models, {} cycles (verilator {} models, icarus {} models)",
                report.compared,
                report.models,
                report.cycles_compared,
                report.verilator_models,
                report.icarus_models
            );
            println!(
                "shapes exercised ({}): {:?}",
                report.shapes.len(),
                report.shapes
            );
            println!("feature counts: {:?}", report.feature_counts);
            for (seed, reason) in &report.rejected {
                println!("REJECT seed {seed}: {reason}");
            }
            for f in &report.failures {
                println!(
                    "FAILURE seed {} kind={} detail={} artifact={}",
                    f.seed,
                    f.kind,
                    f.detail,
                    f.artifact.display()
                );
            }
            if let Some(skip) = &report.skipped {
                println!("SKIPPED: {skip}");
            }
            if !report.failures.is_empty() || !report.rejected.is_empty() {
                std::process::exit(1);
            }
        }
        Err(e) => {
            eprintln!("fuzz campaign error: {e}");
            std::process::exit(2);
        }
    }
}
