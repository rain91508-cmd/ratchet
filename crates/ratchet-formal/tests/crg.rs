//! CRG + functional coverage gates (docs/FORMAL_CRG.md).
//! Solver paths via RATCHET_FORMAL_Z3 / RATCHET_FORMAL_CVC5.

use ratchet_formal::corpus::*;
use ratchet_formal::crg::*;
use ratchet_formal::smt::{Expr, Solver};
use ratchet_formal::solver_gate;
use std::collections::BTreeMap;
use std::time::Instant;

fn corpus_ts(name: &str) -> ratchet_formal::TransitionSystem {
    let entry = STDLIB_CORPUS.iter().find(|e| e.name == name).unwrap();
    encode_corpus_entry(entry).expect("encode corpus entry").ts
}

fn percentile(sorted: &[f64], q: f64) -> f64 {
    if sorted.is_empty() {
        return 0.0;
    }
    let idx = ((sorted.len() as f64 * q) as usize).min(sorted.len() - 1);
    sorted[idx]
}

/// G1 latency/bias spike: state-aware per-cycle sampling over
/// corpus constraints, incremental session vs fresh solver
/// subprocess per sample. Kill criterion: >~50 ms/sample
/// incremental on corpus constraints. Sample count via
/// CRG_SPIKE_SAMPLES (default small for CI; evidence run 1000).
#[test]
fn g1_latency_bias_spike() {
    if !solver_gate("g1_latency_bias_spike") {
        return;
    }
    let n: usize = std::env::var("CRG_SPIKE_SAMPLES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(60);
    let components: Vec<(&str, ratchet_formal::TransitionSystem)> = vec![
        ("BypassQueueCL", corpus_ts("BypassQueueCL")),
        ("StorageManagerProjection", storage_manager_projection()),
        ("ArbiterCL", corpus_ts("ArbiterCL")),
    ];
    let engines: Vec<Solver> = vec![Solver::z3(), Solver::cvc5(), bitwuzla_solver()];
    for (name, ts) in &components {
        println!(
            "{name}: state {} inputs {:?} step {} constraints {}",
            ts.state.len(),
            ts.inputs
                .iter()
                .map(|v| format!("{}:{:?}", v.name, v.sort))
                .collect::<Vec<_>>(),
            ts.step.len(),
            ts.constraints.len()
        );
        for engine in &engines {
            if !engine.available() {
                println!(
                    "G1 {name} {}: SKIP engine absent ({})",
                    engine.name, engine.program
                );
                continue;
            }
            for fresh in [false, true] {
                let mut campaign =
                    Campaign::new(ts.clone(), 0xc0ffee, Vec::new(), &BTreeMap::new())
                        .expect("campaign");
                campaign.randomizer.fresh_session_per_sample = fresh;
                campaign.randomizer.engine = Some(engine.clone());
                let mut times_ms: Vec<f64> = Vec::new();
                let mut input_sums: BTreeMap<String, f64> = BTreeMap::new();
                let mut input_lo: BTreeMap<String, usize> = BTreeMap::new();
                let t0 = Instant::now();
                let mut failure: Option<String> = None;
                for _ in 0..n {
                    let s = Instant::now();
                    match campaign.step() {
                        Ok(rec) => {
                            times_ms.push(s.elapsed().as_secs_f64() * 1000.0);
                            for (k, v) in &rec.inputs {
                                *input_sums.entry(k.clone()).or_insert(0.0) += *v as f64;
                                if *v < (1u128 << 63) {
                                    *input_lo.entry(k.clone()).or_insert(0) += 1;
                                }
                            }
                        }
                        Err(e) => {
                            failure = Some(e.to_string());
                            break;
                        }
                    }
                }
                if let Some(e) = failure {
                    println!(
                        "G1 {name} {} {}: UNSUPPORTED/FAILED after {} samples: {e}",
                        engine.name,
                        if fresh {
                            "subprocess-per-sample"
                        } else {
                            "incremental"
                        },
                        times_ms.len()
                    );
                    continue;
                }
                let wall = t0.elapsed().as_secs_f64() * 1000.0;
                times_ms.sort_by(|a, b| a.partial_cmp(b).unwrap());
                let stats = &campaign.randomizer.stats;
                println!(
                    "G1 {name} {} {}: n={n} wall {wall:.1}ms mean {:.3}ms median {:.3}ms p95 {:.3}ms max {:.3}ms solves/sample {:.2} pins-dropped/sample {:.2}",
                    engine.name,
                    if fresh { "subprocess-per-sample" } else { "incremental" },
                    wall / n as f64,
                    percentile(&times_ms, 0.5),
                    percentile(&times_ms, 0.95),
                    times_ms.last().copied().unwrap_or(0.0),
                    stats.solves as f64 / n as f64,
                    stats.pins_dropped as f64 / n as f64,
                );
                if !fresh {
                    for (k, sum) in &input_sums {
                        println!(
                            "G1 {name} {} bias {k}: mean {:.3} frac<2^63 {:.3}",
                            engine.name,
                            sum / n as f64,
                            input_lo[k] as f64 / n as f64
                        );
                    }
                    if engine.name == "z3" {
                        assert!(
                            wall / n as f64 <= 50.0,
                            "G1 kill criterion: incremental mean {:.3}ms/sample > 50ms on {name}",
                            wall / n as f64
                        );
                    }
                }
            }
        }
    }
}

/// Basic randomize(): hard constraints hold on every sample,
/// same seed replays bit-exact.
#[test]
fn g1_randomize_seed_reproducible() {
    if !solver_gate("g1_randomize_seed_reproducible") {
        return;
    }
    let build = |seed: u64| {
        let mut r = Randomizer::new(seed);
        let a = RandVar::bv_range("a", 8, 0, 15);
        let b = RandVar::bv_range("b", 8, 0, 15);
        r.add_var(a.clone());
        r.add_var(b.clone());
        // a + b <= 20, a -> b >= 4 (implication)
        r.add_hard(
            "sum",
            Expr::ule(
                Expr::add(Expr::bv_var("a", 8), Expr::bv_var("b", 8)),
                Expr::bv(20, 8),
            ),
        );
        r.add_hard("impl", implies(cmp(&a, ">=", 10), cmp(&b, ">=", 4)));
        r
    };
    let mut r1 = build(42);
    let mut r2 = build(42);
    for _ in 0..50 {
        let s1 = r1.randomize().expect("randomize");
        let s2 = r2.randomize().expect("randomize replay");
        assert_eq!(s1, s2, "same seed must replay bit-exact");
        assert!(s1["a"] + s1["b"] <= 20);
        if s1["a"] >= 10 {
            assert!(s1["b"] >= 4);
        }
    }
}

