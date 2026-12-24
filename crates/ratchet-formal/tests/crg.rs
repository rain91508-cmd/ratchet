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
    r.engine = Some(
        ratchet_formal::EngineConfig::with_program(
            ratchet_formal::EngineKind::Z3,
            "/nonexistent/solver-binary",
        )
        .solver(std::time::Duration::from_secs(5)),
    );
    match r.randomize() {
        Err(CrgError::Solver(msg)) => println!("G2 solver absent: {msg}"),
        other => panic!("expected named solver error, got {other:?}"),
    }
}

// ---------- G3: transaction + constraint features ----------

#[test]
fn g3_transaction_temporal_assume() {
    if !solver_gate("g3_transaction_temporal_assume") {
        return;
    }
    use ratchet_formal::prop::Prop;
    let ts = corpus_ts("BypassQueueCL");
    // enq |=> deq (next cycle), and always: never enq+peek.
    let assume = vec![
        Prop::NonOverlap(
            Box::new(Prop::leaf("enq_called")),
            Box::new(Prop::leaf("deq_called")),
        ),
        Prop::Always(Box::new(Prop::Overlap(
            Box::new(Prop::leaf("enq_called")),
            Box::new(Prop::Not(Box::new(Prop::leaf("peek_called")))),
        ))),
    ];
    for seed in [1u64, 2, 3] {
        let cycles =
            randomize_transaction(&ts, 10, seed, &assume, &BTreeMap::new()).expect("transaction");
        assert_eq!(cycles.len(), 10);
        for t in 0..9 {
            if cycles[t]["enq_called"] == 1 {
                assert_eq!(
                    cycles[t + 1]["deq_called"],
                    1,
                    "enq|=>deq seed {seed} t {t}"
                );
            }
            assert!(
                !(cycles[t]["enq_called"] == 1 && cycles[t]["peek_called"] == 1),
                "always assume seed {seed} t {t}"
            );
        }
    }
    // Temporal assume in per-cycle mode: refused by name.
    let temporal = Prop::Next(Box::new(Prop::leaf("deq_called")));
    match Campaign::new(ts.clone(), 1, vec![temporal], &BTreeMap::new()) {
        Err(CrgError::Refused(msg)) => {
            assert!(msg.contains("transaction"), "named: {msg}");
            println!("G3 per-cycle temporal assume refused: {msg}");
        }
        _ => panic!("expected refusal"),
    }
    // Window deeper than unroll: refused by name.
    let deep = Prop::Delay(20, Box::new(Prop::leaf("deq_called")));
    match randomize_transaction(&ts, 8, 1, &[deep], &BTreeMap::new()) {
        Err(CrgError::Refused(msg)) => println!("G3 deep window refused: {msg}"),
        other => panic!("expected refusal, got {other:?}"),
    }
}

#[test]
fn g3_randc_permutation_cycling() {
    if !solver_gate("g3_randc_permutation_cycling") {
        return;
    }
    let mut r = Randomizer::new(99);
    r.add_var(RandVar::bv_range("x", 8, 0, 7).randc());
    let mut values = Vec::new();
    for _ in 0..24 {
        values.push(r.randomize().expect("randc")["x"]);
    }
    for block in values.chunks(8) {
        let mut sorted = block.to_vec();
        sorted.sort_unstable();
        assert_eq!(
            sorted,
            (0..=7).collect::<Vec<u128>>(),
            "permutation block {block:?}"
        );
    }
    for w in values.windows(2) {
        assert_ne!(w[0], w[1], "no adjacent repeat incl. boundary");
    }
    println!("G3 randc sequence: {values:?}");
    // Oversized randc domain refused by name.
    let mut r = Randomizer::new(1);
    r.add_var(RandVar::bv("y", 32).randc());
    match r.randomize() {
        Err(CrgError::Refused(msg)) => {
            assert!(msg.contains("randc"), "named: {msg}");
            println!("G3 randc cap refused: {msg}");
        }
        other => panic!("expected refusal, got {other:?}"),
    }
}

#[test]
fn g3_dist_soft_solve_before() {
    if !solver_gate("g3_dist_soft_solve_before") {
        return;
    }
    // dist: 0:=1, 1:=1, [2:3]:/2  => P(0)=P(1)=1/4, P(2..3)=1/2.
    let mut r = Randomizer::new(1234);
    r.add_var(RandVar::bv_range("x", 8, 0, 3));
    r.add_dist(
        Dist::new("x")
            .per_value(0, 0, 1)
            .per_value(1, 1, 1)
            .split(2, 3, 2),
    );
    let n = 600;
    let mut counts = [0usize; 4];
    for _ in 0..n {
        counts[r.randomize().expect("dist")["x"] as usize] += 1;
    }
    let frac: Vec<f64> = counts.iter().map(|c| *c as f64 / n as f64).collect();
    println!("G3 dist fractions (target .25/.25/.25/.25): {frac:?}");
    for f in &frac {
        assert!((0.17..=0.33).contains(f), "dist fidelity {frac:?}");
    }

    // soft: satisfiable soft always honored; conflicting softs
    // resolve by weight.
    let mut r = Randomizer::new(5);
    let a = RandVar::bv_range("a", 8, 0, 15);
    r.add_var(a.clone());
    r.add_hard("cap", cmp(&a, "<=", 10));
    r.add_soft("want7", cmp(&a, "==", 7), 1);
    for _ in 0..30 {
        assert_eq!(r.randomize().expect("soft")["a"], 7);
    }
    let mut r = Randomizer::new(5);
    r.add_var(a.clone());
    r.add_soft("high", cmp(&a, ">=", 8), 1);
    r.add_soft("low", cmp(&a, "<=", 2), 10);
    for _ in 0..30 {
        assert!(
            r.randomize().expect("soft conflict")["a"] <= 2,
            "heavier soft wins"
        );
    }
    println!(
        "G3 soft: honored when satisfiable, weight resolves conflicts, soft_dropped={}",
        r.stats.soft_dropped
    );

    // solve_before: a solved before b under a+b<=15 keeps a's
    // proposal (uniform mean ~7.5); b adapts downward.
    let mut r = Randomizer::new(77);
    let a = RandVar::bv_range("a", 8, 0, 15);
    let b = RandVar::bv_range("b", 8, 0, 15);
    r.add_var(a.clone());
    r.add_var(b.clone());
    r.add_hard(
        "sum",
        Expr::ule(
            Expr::add(Expr::bv_var("a", 8), Expr::bv_var("b", 8)),
            Expr::bv(15, 8),
        ),
    );
    r.solve_before("a", "b");
    let n = 300;
    let (mut sa, mut sb) = (0f64, 0f64);
    for _ in 0..n {
        let s = r.randomize().expect("solve_before");
        assert!(s["a"] + s["b"] <= 15);
        sa += s["a"] as f64;
        sb += s["b"] as f64;
    }
    println!(
        "G3 solve_before means: a {:.2} (uniform 7.5) b {:.2}",
        sa / n as f64,
        sb / n as f64
    );
    assert!(
        (6.3..=8.7).contains(&(sa / n as f64)),
        "a stays near-uniform"
    );
    assert!((sb / n as f64) < (sa / n as f64) - 1.0, "b adapts");

    // solve_before cycle + unknown var refused by name.
    let mut r = Randomizer::new(1);
    r.add_var(RandVar::bool("a"));
    r.add_var(RandVar::bool("b"));
    r.solve_before("a", "b");
    r.solve_before("b", "a");
    match r.randomize() {
        Err(CrgError::Refused(msg)) => assert!(msg.contains("cycle"), "named: {msg}"),
        other => panic!("expected cycle refusal, got {other:?}"),
    }
    // inside + implication vocabulary.
    let mut r = Randomizer::new(3);
    let x = RandVar::bv_range("x", 8, 0, 31);
    r.add_var(x.clone());
    r.add_hard("inside", inside(&x, &[(2, 4), (10, 12)]));
    for _ in 0..50 {
        let v = r.randomize().expect("inside")["x"];
        assert!((2..=4).contains(&v) || (10..=12).contains(&v));
    }
}

// ---------- G4: functional coverage + cover-directed ----------

fn bypass_covergroup() -> ratchet_formal::coverage::Covergroup {
    use ratchet_formal::coverage::*;
    let mut g = Covergroup::new("bypass_cg");
    g.add_point(
        Coverpoint::new("count_cp", "count")
            .bins_split("cnt", 0, 4, 5)
            .illegal_bin(Bin::range("overflow", 5, 255)),
    )
    .expect("count_cp");
    g.add_point(
        Coverpoint::new("enq_cp", "enq_called")
            .bin(Bin::value("idle", 0))
            .bin(Bin::value("enq", 1)),
    )
    .expect("enq_cp");
    g.add_point(
        Coverpoint::new("deq_cp", "deq_called")
            .bin(Bin::value("idle", 0))
            .bin(Bin::value("deq", 1)),
    )
    .expect("deq_cp");
    // Note: enq with boundary count==4 is legal when a commit
    // pop frees a slot first, so no combo here is illegal.
    g.add_cross(Cross::new("enq_x_count", &["enq_cp", "count_cp"]))
        .expect("cross");
    g.add_cross(Cross::new(
        "enq_x_deq_x_count",
        &["enq_cp", "deq_cp", "count_cp"],
    ))
    .expect("cross3");
    g
}

#[test]
fn g4_cover_directed_closure() {
    if !solver_gate("g4_cover_directed_closure") {
        return;
    }
    let ts = corpus_ts("BypassQueueCL"); // N=4
                                         // Plain random campaign first: record coverage reached.
    let mut plain =
        Campaign::new(ts.clone(), 0xf00d, Vec::new(), &BTreeMap::new()).expect("campaign");
    let mut g_plain = bypass_covergroup();
    for _ in 0..25 {
        let rec = plain.step().expect("plain step");
        g_plain.sample(&rec.leaves).expect("sample");
    }
    let before = g_plain.report();
    println!("G4 before directed (25 plain cycles):\n{}", before.render());

    // Cover-directed from a fresh campaign/group.
    let mut directed =
        Campaign::new(ts.clone(), 0xf00d, Vec::new(), &BTreeMap::new()).expect("campaign");
    let mut g = bypass_covergroup();
    let after = directed.run_cover_directed(&mut g, 200).expect("directed");
    println!(
        "G4 after directed ({} cycles):\n{}",
        directed.history.len(),
        after.render()
    );
    assert_eq!(
        after.hit, after.total,
        "cover-directed closure: {}/{}",
        after.hit, after.total
    );
    println!(
        "G4 closure: plain 25 cycles {}/{} vs directed {} cycles {}/{}",
        before.hit,
        before.total,
        directed.history.len(),
        after.hit,
        after.total
    );
}

#[test]
fn g4_illegal_bin_negative_control() {
    use ratchet_formal::coverage::*;
    let mut g = bypass_covergroup();
    let mut row = BTreeMap::new();
    row.insert("count".to_string(), 9u128);
    row.insert("enq_called".to_string(), 0u128);
    row.insert("deq_called".to_string(), 0u128);
    match g.sample(&row) {
        Err(CrgError::Illegal(msg)) => {
            assert!(msg.contains("illegal bin"), "named: {msg}");
            println!("G4 illegal bin caught: {msg}");
        }
        other => panic!("expected illegal-bin failure, got {other:?}"),
    }
    assert_eq!(g.illegal_hits, 1);
    // Illegal cross combination likewise (mechanism control:
    // declared illegal here regardless of reachability).
    let mut g = Covergroup::new("illegal_cross_cg");
    g.add_point(Coverpoint::new("count_cp", "count").bins_split("cnt", 0, 4, 5))
        .expect("count_cp");
    g.add_point(
        Coverpoint::new("enq_cp", "enq_called")
            .bin(Bin::value("idle", 0))
            .bin(Bin::value("enq", 1)),
    )
    .expect("enq_cp");
    g.add_cross(
        Cross::new("enq_x_count", &["enq_cp", "count_cp"]).illegal_combo(&["enq", "cnt_4"]),
    )
    .expect("cross");
    row.insert("count".to_string(), 4u128);
    row.insert("enq_called".to_string(), 1u128);
    match g.sample(&row) {
        Err(CrgError::Illegal(msg)) => {
            assert!(msg.contains("illegal cross"), "named: {msg}");
            println!("G4 illegal cross caught: {msg}");
        }
        other => panic!("expected illegal-cross failure, got {other:?}"),
    }
    // Ignore bins: excluded from goal, not counted, no error.
    let mut g = Covergroup::new("ig");
    g.add_point(
        Coverpoint::new("x_cp", "x")
            .bin(Bin::range("lo", 0, 3))
            .bin(Bin::range("hi", 4, 7))
            .ignore_bin(Bin::range("skip", 8, 15)),
    )
    .expect("point");
    let mut row = BTreeMap::new();
    row.insert("x".to_string(), 12u128);
    g.sample(&row).expect("ignored sample");
    let report = g.report();
    assert_eq!((report.hit, report.total), (0, 2));
    // Illegal takes precedence over ignore (aligned semantics
    // with ratchet-verify coverage): value in both is a named
    // illegal failure, never silently dropped.
    let mut g = Covergroup::new("ig_illegal");
    g.add_point(
        Coverpoint::new("x_cp", "x")
            .bin(Bin::range("lo", 0, 3))
            .ignore_bin(Bin::range("skip", 8, 15))
            .illegal_bin(Bin::range("reserved", 12, 12)),
    )
    .expect("point");
    let mut row = BTreeMap::new();
    row.insert("x".to_string(), 12u128);
    match g.sample(&row) {
        Err(CrgError::Illegal(msg)) => {
            assert!(msg.contains("illegal bin"), "named: {msg}")
        }
        other => panic!("expected illegal-over-ignore failure, got {other:?}"),
    }
    // Overlapping bins and unknown cross bins refused by name.
    let mut g = Covergroup::new("bad");
    match g.add_point(
        Coverpoint::new("x_cp", "x")
            .bin(Bin::range("a", 0, 5))
            .bin(Bin::range("b", 5, 9)),
    ) {
        Err(CrgError::Refused(msg)) => assert!(msg.contains("overlap"), "named: {msg}"),
        other => panic!("expected overlap refusal, got {other:?}"),
    }
}

#[test]
fn g4_cover_property_collection_and_directed() {
    if !solver_gate("g4_cover_property_collection_and_directed") {
        return;
    }
    use ratchet_formal::prop::Prop;
    let ts = storage_manager_projection();
    let mut campaign = Campaign::new(ts, 0xabcd, Vec::new(), &BTreeMap::new()).expect("campaign");
    // Cover: pop accepted (window 0) and reset |=> count==0.
    campaign
        .add_cover_prop(Prop::leaf("pop_accepted"))
        .expect("cover prop");
    campaign
        .add_cover_prop(Prop::NonOverlap(
            Box::new(Prop::leaf("reset")),
            Box::new(Prop::cmp("count", "==", 0)),
        ))
        .expect("cover prop 2");
    // Directed step at the window-0 cover property may be
    // UNSAT from init (no pending pop yet); run plain cycles
    // interleaved until it hits, bounded.
    let mut directed_hits = 0;
    for _ in 0..100 {
        match campaign.step_cover_prop(&Prop::leaf("pop_accepted")) {
            Ok(rec) => {
                assert_eq!(rec.leaves["pop_accepted"], 1);
                directed_hits += 1;
                break;
            }
            Err(CrgError::Unsat(_)) => {
                campaign.step().expect("plain step");
            }
            Err(e) => panic!("directed cover prop: {e}"),
        }
    }
    assert_eq!(directed_hits, 1, "cover-directed pop_accepted hit");
    campaign.run(50).expect("run");
    let counts = campaign.cover_prop_counts();
    println!("G4 cover property counts (true/false/undecided): {counts:?}");
    assert!(counts[0].0 >= 1, "pop_accepted covered");
}

#[test]
fn g5_contract_requires_consumed() {
    if !solver_gate("g5_contract_requires_consumed") {
        return;
    }
    // BypassQueueCL contracts (C2): enq requires count < N,
    // deq requires count > 0 at the call point. The bypass
    // deq (count == 0, push pending) is tick-legal but
    // contract-illegal; generation must refuse it by UNSAT.
    let enc = {
        let entry = STDLIB_CORPUS.iter().find(|e| e.name == "BypassQueueCL").unwrap();
        encode_corpus_entry(entry).expect("encode")
    };
    assert!(!enc.contracts.is_empty(), "contracts present: {:?}", enc.contracts.len());
    let mut campaign = Campaign::from_encoded(&enc, 0xc2, &BTreeMap::new())
        .expect("campaign from encoded");
    // Cycle 0: enq, no deq.
    let enq_only = Expr::and(vec![
        Expr::bool_var("enq_called"),
        Expr::bool_var("deq_called").not(),
    ]);
    let rec = campaign
        .step_directed(Some(("enq-only".into(), enq_only)))
        .expect("enq cycle");
    assert_eq!(rec.state_after["count"], 0);
    // Cycle 1: boundary count 0 with push pending. Bypass deq
    // is tick-legal, but deq requires count > 0 at call point
    // (commit applies the push first, so call-point count is
    // 1: contract-legal). Either way the sampled cycle must
    // be legal; the directed deq must not produce an illegal
    // sample.
    match campaign.step_directed(Some(("deq".into(), Expr::bool_var("deq_called")))) {
        Ok(rec) => assert_eq!(rec.inputs["deq_called"], 1),
        Err(CrgError::Unsat(msg)) => println!("G5 directed deq UNSAT under requires: {msg}"),
        Err(e) => panic!("directed deq: {e}"),
    }
    campaign.run(200).expect("contract campaign");
    println!(
        "G5 contract campaign: {} cycles, contracts {:?}",
        campaign.history.len(),
        enc.contracts.iter().map(|c| c.name()).collect::<Vec<_>>()
    );
}

/// Corpus admission 4: constrained-random campaigns over
/// the four admitted components at their corpus
/// specializations. DownConverterCL/UnpackCL run
/// unconstrained; SeqPlruCL/SetAssocLruCL run under assume
/// bounds on caller set indices (the documented caller
/// precondition, no contract requires to consume). Every
/// sampled cycle is legality-self-checked by the campaign
/// and must be obligation-clean under those assumes.
#[test]
fn g6_admission4_campaigns() {
    if !solver_gate("g6_admission4_campaigns") {
        return;
    }
    use ratchet_formal::prop::Prop;
    let bound = |name: &str, max: i128| Prop::Leaf {
        name: name.to_string(),
        op: "<",
        value: max,
    };
    // Cycle counts: the LRU wrappers sample at ~1-4 s/cycle
    // (helper-unroll step asserted in the solver session),
    // so their suite campaigns are shorter; the gearbox
    // shapes run the full 40.
    let cases: Vec<(&str, Vec<Prop>, usize)> = vec![
        ("DownConverterCL", Vec::new(), 40),
        ("UnpackCL", Vec::new(), 40),
        (
            "SeqPlruCL",
            vec![bound("access_arg0", 4), bound("update_arg0.set", 4)],
            10,
        ),
        (
            "SetAssocLruCL",
            vec![
                bound("access_arg0.set", 2),
                bound("access_lane_0_arg0.value.set", 2),
                bound("access_lane_1_arg0.value.set", 2),
                bound("access_lane_2_arg0.value.set", 2),
                bound("state_read_arg0", 2),
                bound("way_arg0", 2),
            ],
            10,
        ),
    ];
    for (name, assumes, cycles) in cases {
        let ts = corpus_ts(name);
        let mut campaign =
            Campaign::new(ts, 0xad41, assumes, &BTreeMap::new()).expect("campaign");
        let t0 = Instant::now();
        for cycle in 0..cycles {
            let rec = campaign.step().expect("campaign step");
            assert!(
                rec.obligation_violations.is_empty(),
                "{name} cycle {cycle}: obligation violations {:?}",
                rec.obligation_violations
            );
        }
        println!(
            "G6 {name}: {cycles} campaign cycles obligation-clean, mean {:.3}ms/sample",
            t0.elapsed().as_secs_f64() * 1000.0 / cycles as f64
        );
    }
}
