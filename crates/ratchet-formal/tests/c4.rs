//! C4 gates: per-design schedule-invariance checking
//! (pair commutativity primary, two-order cross-check).
//! Solver paths via RATCHET_FORMAL_Z3 / RATCHET_FORMAL_CVC5;
//! absence is explicit skip, or failure under
//! RATCHET_FORMAL_REQUIRE_SOLVERS=1.

use ratchet::{bind, Caller, Sim};
use ratchet_formal::corpus::*;
use ratchet_formal::solver::SolverConfig;
use ratchet_formal::{
    check_miter, check_schedule_invariance, encode, incomparable_pairs,
    legal_extension, replay_divergence, solver_gate, EncodeConfig,
    ScheduleVerdict,
};
use std::time::Duration;

fn solver() -> SolverConfig {
    let secs: u64 = std::env::var("RATCHET_FORMAL_C4_TIMEOUT_SECS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(30);
    SolverConfig::from_env()
        .expect("solver config")
        .with_timeout(Duration::from_secs(secs))
}

fn action_index(enc: &ratchet_formal::Encoded, name: &str) -> usize {
    enc.schedule_dag
        .actions
        .iter()
        .find(|a| a.name == name)
        .unwrap_or_else(|| panic!("action {name}"))
        .index
}

// ---------- G1: formulation + single-component proof ----------

#[test]
fn c4_g1_bypass_queue_schedule_invariance() {
    if !solver_gate("c4_g1_bypass_queue_schedule_invariance") {
        return;
    }
    let entry = STDLIB_CORPUS
        .iter()
        .find(|e| e.name == "BypassQueueCL")
        .unwrap();
    let sources = stdlib_sources(entry.file);
    let cfg = corpus_config(entry.name);
    let base = encode(&sources, &cfg).expect("encode BypassQueueCL");
    let dag = &base.schedule_dag;
    println!(
        "BypassQueueCL actions={:?} edges={:?} order={:?}",
        dag.actions
            .iter()
            .map(|a| a.display.as_str())
            .collect::<Vec<_>>(),
        dag.edges,
        dag.order
    );
    // enq before deq/peek by the push_req bypass vis class;
    // deq before peek by the bypassed-marker vis class: the
    // DAG is a total order, invariance vacuous, and the
    // reversed tie-break extension is the same order.
    let enq = action_index(&base, "enq");
    let deq = action_index(&base, "deq");
    let peek = action_index(&base, "peek");
    assert!(dag.edges.contains(&(enq, deq)), "vis edge enq->deq");
    assert!(dag.edges.contains(&(enq, peek)), "vis edge enq->peek");
    assert!(dag.edges.contains(&(deq, peek)), "vis edge deq->peek");
    assert!(incomparable_pairs(dag).is_empty(), "total order");
    assert_eq!(legal_extension(dag, true), dag.order);
    let report =
        check_schedule_invariance(&sources, &cfg, &solver(), true)
            .expect("schedule invariance check");
    assert!(report.pairs.is_empty() && report.reverse.is_none());
    assert!(report.verdict().is_proven(), "vacuously proven");
}

/// G1 pair-commutativity proof on a component with genuine
/// incomparable pairs: ArbiterCL family recv actions set
/// disjoint request slots and are unordered against each
/// other (each is sequenced before send_once by vis).
#[test]
fn c4_g1_arbiter_pair_commutativity() {
    if !solver_gate("c4_g1_arbiter_pair_commutativity") {
        return;
    }
    let entry = STDLIB_CORPUS
        .iter()
        .find(|e| e.name == "ArbiterCL")
        .unwrap();
    let sources = stdlib_sources(entry.file);
    let cfg = corpus_config(entry.name);
    let base = encode(&sources, &cfg).expect("encode ArbiterCL");
    let dag = &base.schedule_dag;
    println!(
        "ArbiterCL actions={:?} edges={:?} order={:?} pairs={:?}",
        dag.actions
            .iter()
            .map(|a| a.display.as_str())
            .collect::<Vec<_>>(),
        dag.edges,
        dag.order,
        incomparable_pairs(dag)
    );
    assert!(
        !incomparable_pairs(dag).is_empty(),
        "ArbiterCL has incomparable pairs"
    );
    assert_ne!(legal_extension(dag, true), dag.order);
    let report =
        check_schedule_invariance(&sources, &cfg, &solver(), true)
            .expect("schedule invariance check");
    for (pair, r) in &report.pairs {
        println!(
            "pair {:?} ({} / {}) {} ({})",
            pair,
            dag.actions[pair.0].display,
            dag.actions[pair.1].display,
            r.verdict.name(),
            r.times()
        );
        assert!(r.verdict.is_proven(), "pair {pair:?} must commute");
    }
    let rev = report.reverse.as_ref().expect("reverse cross-check");
    println!("reverse two-order {} ({})", rev.verdict.name(), rev.times());
    assert!(rev.verdict.is_proven(), "reverse extension must agree");
    assert!(report.verdict().is_proven());
}

#[test]
fn c4_g1_schedule_order_refusals() {
    let entry = STDLIB_CORPUS
        .iter()
        .find(|e| e.name == "BypassQueueCL")
        .unwrap();
    let sources = stdlib_sources(entry.file);
    let cfg = corpus_config(entry.name);
    let base = encode(&sources, &cfg).expect("encode BypassQueueCL");
    let enq = action_index(&base, "enq");
    let deq = action_index(&base, "deq");
    let peek = action_index(&base, "peek");
    // Illegal extension: deq before enq violates the vis edge.
    let err = encode(
        &sources,
        &cfg.clone().schedule_order(vec![deq, peek, enq]),
    )
    .err()
    .expect("illegal order refused");
    assert!(err.contains("violates derived edge"), "{err}");
    // Duplicate / non-permutation / empty subset refuse by name.
    for bad in [
        cfg.clone().schedule_order(vec![enq, enq, deq]),
        cfg.clone().schedule_order(vec![enq, deq]),
        cfg.clone().schedule_subset(vec![]),
        cfg.clone().schedule_drop_edge(deq, enq),
    ] {
        assert!(encode(&sources, &bad).is_err(), "refused: {bad:?}");
    }
}

/// Negative control: no order-dependent component could be
/// constructed inside the grammar (observable unordered
/// pairs are elaboration/encoder refusals; state is
/// COMMIT-written and ONCE-read-only), so the control is an
/// encoder-level mutation, named as such: drop the bypass
/// vis edges enq->deq and enq->peek, then encode deq/peek
/// before enq. The miter must be SAT on both solvers, the
/// witness must replay divergently in the encoded systems,
/// and the same operation order replayed manually in the
/// simulator (not a legal linear extension — the elaborator
/// DAG forbids it) must diverge observably.
#[test]
fn c4_g1_negative_control_dropped_vis_edge() {
    if !solver_gate("c4_g1_negative_control_dropped_vis_edge") {
        return;
    }
    let entry = STDLIB_CORPUS
        .iter()
        .find(|e| e.name == "BypassQueueCL")
        .unwrap();
    let sources = stdlib_sources(entry.file);
    let cfg = corpus_config(entry.name);
    let base = encode(&sources, &cfg).expect("encode BypassQueueCL");
    let enq = action_index(&base, "enq");
    let deq = action_index(&base, "deq");
    let peek = action_index(&base, "peek");
    let mutant = encode(
        &sources,
        &cfg.clone()
            .schedule_drop_edge(enq, deq)
            .schedule_drop_edge(enq, peek)
            .schedule_order(vec![deq, peek, enq]),
    )
    .expect("mutant encode");
    assert!(
        mutant
            .ts
            .assumptions
            .iter()
            .any(|a| a.contains("schedule mutation")),
        "mutation recorded in assumptions: {:?}",
        mutant.ts.assumptions
    );
    let r = check_miter(&base, &mutant, &solver()).expect("miter");
    println!(
        "mutant miter {} ({})",
        r.verdict.name(),
        r.times()
    );
    let (model, divergences) = match &r.verdict {
        ScheduleVerdict::Divergent { model, divergences } => {
            (model.clone(), divergences.clone())
        }
        other => panic!("mutant must diverge, got {}", other.name()),
    };
    assert!(
        r.results.iter().all(|x| x.is_sat()),
        "both solvers SAT: {:?}",
        r.results
    );
    assert!(!divergences.is_empty(), "named divergences");
    println!("divergences: {divergences:?}");
    let replay = replay_divergence(&base, &mutant, &model).expect("replay");
    assert!(replay.legal_a && replay.legal_b, "witness legal both orders");
    assert!(
        replay.violated_a.is_empty() && replay.violated_b.is_empty(),
        "witness fault-free both orders"
    );
    assert!(
        replay.next_a != replay.next_b
            || replay.outputs_a != replay.outputs_b
            || replay.rdy_a != replay.rdy_b,
        "encoded replay diverges: next {:?} vs {:?}, outputs {:?} vs {:?}, rdy {:?} vs {:?}",
        replay.next_a,
        replay.next_b,
        replay.outputs_a,
        replay.outputs_b,
        replay.rdy_a,
        replay.rdy_b
    );

    // Simulator operation-order replay (manual sequencing
    // inside one external closure; NOT a legal extension).
    use ratchet_stdlib::BypassQueueCL;
    let run = |deq_first: bool| -> (Option<u64>, u32) {
        let mut sim = Sim::new();
        let q = sim.add(BypassQueueCL::<u64, 4>::construct());
        let mut enq_c = Caller::unbound();
        let mut deq_c = Caller::unbound();
        let mut peek_c = Caller::unbound();
        bind(&mut enq_c, &q, BypassQueueCL::enq_ref());
        bind(&mut deq_c, &q, BypassQueueCL::deq_ref());
        bind(&mut peek_c, &q, BypassQueueCL::peek_ref());
        let enq_id = sim.declare_external(&enq_c);
        let deq_id = sim.declare_external(&deq_c);
        let peek_id = sim.declare_external(&peek_c);
        sim.elaborate().expect("elaborate");
        let got = std::rc::Rc::new(std::cell::RefCell::new(None));
        {
            let got_e = got.clone();
            let mut enq_part = || {
                if deq_first {
                    *got_e.borrow_mut() = deq_c.try_call(());
                    let _ = enq_c.try_call(42);
                } else {
                    let _ = enq_c.try_call(42);
                }
            };
            let got_d = got.clone();
            let mut deq_part = || {
                if !deq_first {
                    *got_d.borrow_mut() = deq_c.try_call(());
                }
            };
            let mut peek_part = || {};
            sim.tick_parts(&mut [
                (enq_id, &mut enq_part),
                (deq_id, &mut deq_part),
                (peek_id, &mut peek_part),
            ]);
        }
        // One idle tick: COMMIT applies the pending push.
        {
            let mut enq_part = || {};
            let mut deq_part = || {};
            let mut peek_part = || {};
            sim.tick_parts(&mut [
                (enq_id, &mut enq_part),
                (deq_id, &mut deq_part),
                (peek_id, &mut peek_part),
            ]);
        }
        let count = q.borrow().count;
        let got_v = *got.borrow();
        (got_v, count)
    };
    let legal = run(false);
    let mutant_order = run(true);
    println!("sim legal order {legal:?}, manual deq-first {mutant_order:?}");
    assert_eq!(legal, (Some(42), 0), "bypass deq returns enqueued value");
    assert_eq!(
        mutant_order,
        (None, 1),
        "deq-first misses bypass, value lands in queue"
    );
    let _ = EncodeConfig::new("unused");
}

/// Differential gate for the order machinery itself:
/// encoding with the explicit default order reproduces the
/// base encoding assignment-for-assignment, and concrete
/// subset evaluation of an incomparable pair in both orders
/// agrees on next state and outputs from the initial state.
#[test]
fn c4_g1_explicit_order_differential() {
    let entry = STDLIB_CORPUS
        .iter()
        .find(|e| e.name == "ArbiterCL")
        .unwrap();
    let sources = stdlib_sources(entry.file);
    let cfg = corpus_config(entry.name);
    let base = encode(&sources, &cfg).expect("encode ArbiterCL");
    let explicit = encode(
        &sources,
        &cfg.clone().schedule_order(base.schedule_dag.order.clone()),
    )
    .expect("explicit default order");
    let step = |e: &ratchet_formal::Encoded| {
        e.ts.step
            .iter()
            .map(|a| format!("{} := {}", a.target, a.expr))
            .collect::<Vec<_>>()
    };
    assert_eq!(step(&base), step(&explicit), "explicit default = base");
    assert_eq!(
        base.caller_sites.len(),
        explicit.caller_sites.len(),
        "caller sites preserved"
    );
    // Concrete pair subset, both orders, initial state.
    let ab = encode(&sources, &cfg.clone().schedule_subset(vec![0, 1]))
        .expect("subset ab");
    let ba = encode(&sources, &cfg.clone().schedule_subset(vec![1, 0]))
        .expect("subset ba");
    let state = ab.ts.initial_state();
    let inputs: std::collections::BTreeMap<String, u128> = ab
        .ts
        .inputs
        .iter()
        .map(|v| {
            let val = if v.name.contains("called") {
                1
            } else if v.name.contains("[0]") || v.name.ends_with("0") {
                11
            } else {
                22
            };
            (v.name.clone(), val)
        })
        .collect();
    let (_, next_ab, out_ab, legal_ab, _) = ab.ts.eval_tick(&state, &inputs);
    let (_, next_ba, out_ba, legal_ba, _) = ba.ts.eval_tick(&state, &inputs);
    assert!(legal_ab && legal_ba, "concrete pair inputs legal");
    assert_eq!(next_ab, next_ba, "pair subset next agrees");
    assert_eq!(out_ab, out_ba, "pair subset outputs agree");
}

/// G2 corpus sweep: per-component schedule-invariance
/// verdict over the stdlib corpus (pair commutativity for
/// every incomparable pair + reversed-extension two-order
/// cross-check). Unknown is tabled by name, never green;
/// Divergent fails the sweep (it would be a genuine
/// schedule-dependence finding). Timeout per query via
/// RATCHET_FORMAL_C4_TIMEOUT_SECS (default 30).
#[test]
fn c4_g2_corpus_sweep() {
    if !solver_gate("c4_g2_corpus_sweep") {
        return;
    }
    let solver = solver();
    let (mut proven, mut unknown, mut refused) = (0usize, 0usize, 0usize);
    let mut unknown_names: Vec<String> = Vec::new();
    let mut refused_names: Vec<String> = Vec::new();
    let mut total_pairs = 0usize;
    let only = std::env::var("RATCHET_FORMAL_C4_ONLY").unwrap_or_default();
    for entry in STDLIB_CORPUS {
        if !only.is_empty() && !entry.name.contains(&only) {
            continue;
        }
        let sources = stdlib_sources(entry.file);
        let cfg = corpus_config(entry.name);
        let base = match encode(&sources, &cfg) {
            Ok(b) => b,
            Err(e) => {
                refused += 1;
                refused_names.push(entry.name.to_string());
                println!("C4 {} REFUSED {}", entry.name, e);
                continue;
            }
        };
        let dag = base.schedule_dag.clone();
        let report = match check_schedule_invariance(&sources, &cfg, &solver, true)
        {
            Ok(r) => r,
            Err(e) => {
                refused += 1;
                refused_names.push(entry.name.to_string());
                println!("C4 {} REFUSED {}", entry.name, e);
                continue;
            }
        };
        total_pairs += report.pairs.len();
        let verdict = report.verdict();
        let worst_pair = report
            .pairs
            .iter()
            .map(|(pair, r)| {
                format!(
                    "{}~{} {} ({})",
                    dag.actions[pair.0].display,
                    dag.actions[pair.1].display,
                    r.verdict.name(),
                    r.times()
                )
            })
            .collect::<Vec<_>>()
            .join("; ");
        let preservation = report
            .preservation
            .iter()
            .map(|(i, r)| {
                format!(
                    "{} {} ({})",
                    dag.actions[*i].display,
                    r.verdict.name(),
                    r.times()
                )
            })
            .collect::<Vec<_>>()
            .join("; ");
        let reverse = report
            .reverse
            .as_ref()
            .map(|r| format!("{} ({})", r.verdict.name(), r.times()))
            .unwrap_or_else(|| "same-order".to_string());
        println!(
            "C4 {} {} actions={} edges={} pairs={} [{}] preservation=[{}] reverse={}",
            entry.name,
            verdict.name(),
            dag.actions.len(),
            dag.edges.len(),
            report.pairs.len(),
            worst_pair,
            preservation,
            reverse
        );
        match &verdict {
            ScheduleVerdict::Proven => proven += 1,
            ScheduleVerdict::Unknown => {
                unknown += 1;
                unknown_names.push(entry.name.to_string());
            }
            ScheduleVerdict::Divergent { divergences, .. } => {
                panic!(
                    "{} DIVERGENT under legal reordering: {divergences:?}",
                    entry.name
                );
            }
        }
    }
    println!(
        "C4 sweep: proven={proven} unknown={unknown} {unknown_names:?} refused={refused} {refused_names:?} total_pairs={total_pairs} corpus={}",
        STDLIB_CORPUS.len()
    );
    if only.is_empty() {
        assert_eq!(proven + unknown + refused, STDLIB_CORPUS.len());
        assert_eq!(refused_names, Vec::<String>::new());
    }
}

/// Diagnostic probe (env-gated): print DAG and per-pair
/// syntactic next/output term differences for one corpus
/// entry named by RATCHET_FORMAL_C4_ONLY.
#[test]
fn c4_probe_dag() {
    let only = std::env::var("RATCHET_FORMAL_C4_ONLY").unwrap_or_default();
    if only.is_empty() {
        println!("skip: RATCHET_FORMAL_C4_ONLY unset");
        return;
    }
    for entry in STDLIB_CORPUS {
        if !entry.name.contains(&only) {
            continue;
        }
        let sources = stdlib_sources(entry.file);
        let cfg = corpus_config(entry.name);
        let base = encode(&sources, &cfg).expect("encode");
        let dag = &base.schedule_dag;
        println!(
            "{} actions={:?} edges={:?} order={:?} state={} step={} oblig={:?}",
            entry.name,
            dag.actions
                .iter()
                .map(|a| a.display.as_str())
                .collect::<Vec<_>>(),
            dag.edges,
            dag.order,
            base.ts.state.len(),
            base.ts.step.len(),
            base.ts.obligation_classes()
        );
        for pair in incomparable_pairs(dag) {
            let a = encode(&sources, &cfg.clone().schedule_subset(vec![pair.0, pair.1]))
                .expect("subset a");
            let b = encode(&sources, &cfg.clone().schedule_subset(vec![pair.1, pair.0]))
                .expect("subset b");
            let diff_next: Vec<&str> = a
                .ts
                .next_state
                .iter()
                .zip(&b.ts.next_state)
                .filter(|((_, ea), (_, eb))| format!("{ea}") != format!("{eb}"))
                .map(|((n, _), _)| n.as_str())
                .collect();
            let diff_out: Vec<&str> = a
                .ts
                .outputs
                .iter()
                .zip(&b.ts.outputs)
                .filter(|((_, ea), (_, eb))| format!("{ea}") != format!("{eb}"))
                .map(|((n, _), _)| n.as_str())
                .collect();
            println!(
                "pair {} ~ {} step={}/{} diff_next={:?} diff_out={:?}",
                dag.actions[pair.0].display,
                dag.actions[pair.1].display,
                a.ts.step.len(),
                b.ts.step.len(),
                diff_next,
                diff_out
            );
        }
    }
}

/// Regression: caller calls inside assert!(...) carry
/// schedule touches. TopPipelineCL execute sets fetch's
/// redirect slot (vis=bypass) from inside assert!; the
/// derived DAG must sequence execute before fetch, as the
/// elaborator's does. (Encoder summary scan previously
/// skipped macro statements and comma-list macro bodies,
/// dropping the edge and leaving a genuinely
/// order-dependent pair incomparable.)
#[test]
fn c4_g2_top_pipeline_redirect_edge() {
    let entry = STDLIB_CORPUS
        .iter()
        .find(|e| e.name == "TopPipelineCL")
        .unwrap();
    let sources = stdlib_sources(entry.file);
    let cfg = corpus_config(entry.name);
    let base = encode(&sources, &cfg).expect("encode TopPipelineCL");
    let dag = &base.schedule_dag;
    let fetch = dag
        .actions
        .iter()
        .position(|a| a.display == "fetch.up_fetch")
        .unwrap();
    let execute = dag
        .actions
        .iter()
        .position(|a| a.display == "execute.up_exec")
        .unwrap();
    assert!(
        dag.edges.contains(&(execute, fetch)),
        "vis bypass edge execute -> fetch in {:?}",
        dag.edges
    );
    assert!(
        !incomparable_pairs(dag).contains(&(fetch.min(execute), fetch.max(execute))),
        "fetch/execute must be comparable"
    );
}

/// Diagnostic probe (env-gated): preservation solver
/// verdicts in detail for RATCHET_FORMAL_C4_ONLY entry.
#[test]
fn c4_probe_preservation() {
    let only = std::env::var("RATCHET_FORMAL_C4_ONLY").unwrap_or_default();
    if only.is_empty() || !solver_gate("c4_probe_preservation") {
        println!("skip");
        return;
    }
    for entry in STDLIB_CORPUS {
        if !entry.name.contains(&only) {
            continue;
        }
        let sources = stdlib_sources(entry.file);
        let cfg = corpus_config(entry.name);
        let report = check_schedule_invariance(&sources, &cfg, &solver(), true)
            .expect("report");
        for (i, r) in &report.preservation {
            println!(
                "preservation action {i} {} results={:?}",
                r.verdict.name(),
                r.results
                    .iter()
                    .map(|x| format!("{} {:?}", x.solver, x.verdict))
                    .collect::<Vec<_>>()
            );
        }
    }
}
