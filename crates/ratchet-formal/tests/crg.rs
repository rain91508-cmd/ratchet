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

// ---------- G2: core sampler / campaign ----------

#[test]
fn g2_campaign_simulator_differential() {
    if !solver_gate("g2_campaign_simulator_differential") {
        return;
    }
    use ratchet::{bind, Caller, Sim};
    use ratchet_stdlib::BypassQueueCL;
    let src = include_str!("../../ratchet-stdlib/src/lib.rs");
    let enc = ratchet_formal::encode(
        &[src],
        &ratchet_formal::EncodeConfig::new("BypassQueueCL")
            .type_param("T", "u64")
            .const_param("N", 2),
    )
    .expect("encode BypassQueueCL");
    // Assume: never enq and deq in the same cycle.
    let assume = ratchet_formal::prop::Prop::Overlap(
        Box::new(ratchet_formal::prop::Prop::leaf("enq_called")),
        Box::new(ratchet_formal::prop::Prop::Not(Box::new(
            ratchet_formal::prop::Prop::leaf("deq_called"),
        ))),
    );
    let mut campaign =
        Campaign::new(enc.ts.clone(), 0xbeef, vec![assume], &BTreeMap::new()).expect("campaign");

    let mut sim = Sim::new();
    let q = sim.add(BypassQueueCL::<u64, 2>::construct());
    let mut enq = Caller::unbound();
    let mut deq = Caller::unbound();
    let mut peek = Caller::unbound();
    bind(&mut enq, &q, BypassQueueCL::enq_ref());
    bind(&mut deq, &q, BypassQueueCL::deq_ref());
    bind(&mut peek, &q, BypassQueueCL::peek_ref());
    sim.declare_external(&enq);
    sim.declare_external(&deq);
    sim.declare_external(&peek);
    sim.elaborate().expect("elaborate");

    for cycle in 0..300 {
        let rec = campaign.step().expect("campaign step");
        assert!(
            !(rec.inputs["enq_called"] == 1 && rec.inputs["deq_called"] == 1),
            "assume violated at cycle {cycle}"
        );
        let mut got = (false, None, None);
        sim.tick_with(|| {
            if rec.inputs["enq_called"] == 1 {
                got.0 = enq.try_call(rec.inputs["enq_arg0"] as u64).is_some();
            }
            if rec.inputs["deq_called"] == 1 {
                got.1 = deq.try_call(());
            }
            if rec.inputs["peek_called"] == 1 {
                got.2 = peek.try_call(());
            }
        });
        // Simulator acceptance must match the sampled calls:
        // sampled stimulus is legal by construction.
        assert_eq!(
            got.0,
            rec.inputs["enq_called"] == 1,
            "enq acceptance cycle {cycle}"
        );
        assert_eq!(
            got.1.is_some(),
            rec.inputs["deq_called"] == 1,
            "deq acceptance cycle {cycle}"
        );
        assert_eq!(
            got.2.is_some(),
            rec.inputs["peek_called"] == 1,
            "peek acceptance cycle {cycle}"
        );
        if let Some(v) = got.1 {
            assert_eq!(rec.outputs["deq_ret"], v as u128, "deq_ret cycle {cycle}");
        }
        let b = q.borrow();
        assert_eq!(
            rec.state_after["count"], b.count as u128,
            "count cycle {cycle}"
        );
        assert_eq!(
            rec.state_after["head"], b.head as u128,
            "head cycle {cycle}"
        );
        assert_eq!(
            rec.state_after["tail"], b.tail as u128,
            "tail cycle {cycle}"
        );
        assert_eq!(
            rec.state_after["push_req.valid"],
            b.push_req.valid() as u128
        );
        assert_eq!(rec.state_after["pop_req.valid"], b.pop_req.valid() as u128);
        assert_eq!(
            rec.state_after["bypassed.valid"],
            b.bypassed.valid() as u128
        );
        drop(b);
        assert!(
            rec.obligation_violations.is_empty(),
            "obligation violations cycle {cycle}: {:?}",
            rec.obligation_violations
        );
    }
    println!(
        "G2 campaign differential: 300 cycles agree, mean {:.3}ms/sample",
        campaign.randomizer.stats.mean_ms()
    );
}

#[test]
fn g2_campaign_seed_reproducible() {
    if !solver_gate("g2_campaign_seed_reproducible") {
        return;
    }
    let ts = storage_manager_projection();
    let run = |seed: u64| {
        let mut c =
            Campaign::new(ts.clone(), seed, Vec::new(), &BTreeMap::new()).expect("campaign");
        c.run(120).expect("run");
        c.history
            .iter()
            .map(|r| r.inputs.clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(run(7), run(7), "same seed, same campaign bit-exact");
    assert_ne!(run(7), run(8), "different seed, different campaign");
}

#[test]
fn g2_contradictory_constraints_named_unsat() {
    if !solver_gate("g2_contradictory_constraints_named_unsat") {
        return;
    }
    let mut r = Randomizer::new(1);
    let a = RandVar::bv_range("a", 8, 0, 15);
    r.add_var(a.clone());
    r.add_hard("small", cmp(&a, "<", 2));
    r.add_hard("big", cmp(&a, ">", 5));
    match r.randomize() {
        Err(CrgError::Unsat(msg)) => {
            assert!(msg.contains("small") && msg.contains("big"), "named: {msg}");
            println!("G2 contradictory constraints: {msg}");
        }
        other => panic!("expected named UNSAT, got {other:?}"),
    }
    // Inline (randomize-with) contradiction likewise.
    let mut r = Randomizer::new(1);
    r.add_var(a.clone());
    r.add_hard("small", cmp(&a, "<", 2));
    let inline = vec![("inline_big".to_string(), cmp(&a, ">", 5))];
    match r.randomize_with(&inline) {
        Err(CrgError::Unsat(msg)) => assert!(msg.contains("inline_big"), "named: {msg}"),
        other => panic!("expected named UNSAT, got {other:?}"),
    }
}

#[test]
fn g2_planted_illegal_caught_by_self_check() {
    // No solver needed: the concrete self-check gate itself.
    let a = RandVar::bv_range("a", 8, 0, 15);
    let hard = cmp(&a, "<", 2);
    let mut env = BTreeMap::new();
    env.insert("a".to_string(), 9u128);
    match check_sample(&env, std::slice::from_ref(&hard), "small") {
        Err(CrgError::Illegal(msg)) => {
            assert!(msg.contains("small"), "named: {msg}");
            println!("G2 planted illegal caught: {msg}");
        }
        other => panic!("expected Illegal, got {other:?}"),
    }
    env.insert("a".to_string(), 1u128);
    check_sample(&env, std::slice::from_ref(&hard), "small").expect("legal passes");
}

#[test]
fn g2_solver_absent_named_error() {
    let mut r = Randomizer::new(1);
    r.add_var(RandVar::bool("x"));
    r.engine = Some(Solver {
        name: "z3".into(),
        program: "/nonexistent/solver-binary".into(),
        args: vec!["-in".into(), "-smt2".into()],
    });
    match r.randomize() {
        Err(CrgError::Solver(msg)) => println!("G2 solver absent: {msg}"),
        other => panic!("expected named solver error, got {other:?}"),
    }
}

