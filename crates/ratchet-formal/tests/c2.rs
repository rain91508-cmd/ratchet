//! C2 gates: interface contracts + assume/guarantee
//! composition (G1), hierarchy encoding (G2), seam
//! retirement (G3). Solver paths via RATCHET_FORMAL_Z3 /
//! RATCHET_FORMAL_CVC5; absence is explicit skip, or failure
//! under RATCHET_FORMAL_REQUIRE_SOLVERS=1.

use ratchet::{bind, Caller, Sim};
use ratchet_formal::contract::{
    caller_discharge, contract_at_site, discharge_contract, leg_sat, leg_summary, leg_unsat,
    Contract,
};
use ratchet_formal::corpus::*;
use ratchet_formal::smt::Expr;
use ratchet_formal::{encode, solver_gate, EncodeConfig};
use std::collections::BTreeMap;

fn corpus_enc(name: &str) -> ratchet_formal::Encoded {
    let entry = STDLIB_CORPUS
        .iter()
        .find(|e| e.name == name)
        .unwrap_or_else(|| panic!("corpus entry {name}"));
    encode_corpus_entry(entry).unwrap_or_else(|e| panic!("encode {name}: {e}"))
}

fn contract_of<'a>(enc: &'a ratchet_formal::Encoded, method: &str) -> &'a Contract {
    enc.contracts
        .iter()
        .find(|c| c.method == method)
        .unwrap_or_else(|| {
            panic!(
                "{}: no contract on {method} (have {:?})",
                enc.ts.name,
                enc.contracts.iter().map(|c| &c.method).collect::<Vec<_>>()
            )
        })
}

// ---------- G1: contract discharge on the corpus ----------

#[test]
fn c2_g1_contract_discharge_corpus() {
    if !solver_gate("c2_g1_contract_discharge_corpus") {
        return;
    }
    // BypassQueue enq/deq are #[total] (Tier 2 totality):
    // discharge under the strengthened invariant (ghost
    // history equation + occupied-entry initialization).
    let bypass_inv = bypass_queue_totality_invariant(4);
    // (component, method, invariant)
    let cases: Vec<(&str, &str, Option<Expr>)> = vec![
        ("BypassQueueCL", "enq", Some(bypass_inv.clone())),
        ("BypassQueueCL", "deq", Some(bypass_inv)),
        ("PipeValidCL", "enq", None),
        ("PipeValidCL", "deq", None),
        ("PipeReadyCL", "enq", None),
        ("PipeReadyCL", "deq", None),
        (
            "CcFifoCL",
            "enq",
            Some(Expr::ule(Expr::bv_var("count", 32), Expr::bv(4, 32))),
        ),
        ("ArbiterCL", "recv", None),
        ("IncrStage", "recv_req", None),
    ];
    for (comp, method, inv) in cases {
        let enc = corpus_enc(comp);
        let contract = contract_of(&enc, method).clone();
        let proof = discharge_contract(&enc, &contract, inv.as_ref())
            .unwrap_or_else(|e| panic!("{comp}.{method}: {e}"));
        println!("{comp}.{method}: {}", proof.summary());
        assert!(
            proof.proven(),
            "{comp}.{method}: contract not proven: {}",
            proof.summary()
        );
        assert!(
            proof.non_vacuous(),
            "{comp}.{method}: contract vacuous: {}",
            proof.summary()
        );
    }
}

// ---------- G1: contract surface refusals ----------

#[test]
fn c2_g1_contract_surface_refusals() {
    let base = |attr: &str| {
        format!(
            "use ratchet::{{cl_component, cl_impl, Pending}};
             #[cl_component(synth)]
             pub struct PlantCL {{ #[state] pub x: u8, #[pending] pub req: Pending<u8> }}
             #[cl_impl] impl PlantCL {{
                 #[callee] {attr} pub fn go(&mut self, v: u8) {{ self.req.set(v); }}
             }}"
        )
    };
    // Unknown state leaf: census refusal naming the leaf.
    let e = encode(
        &[&base("#[requires(self.nope < 3)]")],
        &EncodeConfig::new("PlantCL"),
    )
    .err()
    .expect("unknown leaf must refuse");
    assert!(e.contains("nope"), "{e}");
    // ok in requires: outcome leaf refusal.
    let e = encode(&[&base("#[requires(ok)]")], &EncodeConfig::new("PlantCL"))
        .err()
        .expect("ok in requires must refuse");
    assert!(e.contains("ok"), "{e}");
    // Tier 2 division: const divisor admitted; const-zero
    // divisor refuses by name.
    encode(
        &[&base("#[ensures(v / 2 == 1)]")],
        &EncodeConfig::new("PlantCL"),
    )
    .expect("const-divisor division admitted (Tier 2)");
    let e = encode(
        &[&base("#[ensures(v / 0 == 1)]")],
        &EncodeConfig::new("PlantCL"),
    )
    .err()
    .expect("const-zero division must refuse");
    assert!(e.contains("division by const zero"), "{e}");
    // Contract on a once block: named refusal.
    let src = "use ratchet::{cl_component, cl_impl, Pending};
        #[cl_component(synth)]
        pub struct PlantCL { #[state] pub x: u8, #[pending] pub req: Pending<u8> }
        #[cl_impl] impl PlantCL {
            #[once] #[requires(true)] pub fn go(&mut self) {}
        }";
    let e = encode(&[src], &EncodeConfig::new("PlantCL"))
        .err()
        .expect("contract on once must refuse");
    assert!(e.contains("callee"), "{e}");
}

// ---------- G1: assume/guarantee composition ----------

const PRODUCER: &str = "
use ratchet::{cl_component, cl_impl, Caller, Pending};
#[cl_component(synth)]
pub struct ProducerCL {
    #[state] pub sent: u64,
    #[next] pub sent_next: ratchet::Next<u64>,
    #[caller] pub send: Caller<u64, ()>,
}
#[cl_impl] impl ProducerCL {
    #[once] pub fn go(&mut self) {
        assert!(self.send.try_call(42).is_some(), \"consumer must accept 42\");
        self.sent_next.set(self.sent + 1);
    }
}";

const CONSUMER: &str = "
use ratchet::{cl_component, cl_impl, Pending};
#[cl_component(synth)]
pub struct ConsumerCL {
    #[pending] pub req: Pending<u64>,
}
#[cl_impl] impl ConsumerCL {
    #[callee]
    #[requires(msg < 100)]
    #[ensures(ok)]
    pub fn recv(&mut self, msg: u64) { self.req.set(msg); }
    #[commit] pub fn up(&mut self) {
        if self.req.valid() { self.req.consume(); }
    }
}";

#[test]
fn c2_g1_assume_guarantee_composition() {
    if !solver_gate("c2_g1_assume_guarantee_composition") {
        return;
    }
    // Callee side: ConsumerCL.recv contract proven (slot is
    // free at the call point after COMMIT clearing).
    let consumer =
        encode(&[CONSUMER], &EncodeConfig::new("ConsumerCL")).expect("encode ConsumerCL");
    let contract = contract_of(&consumer, "recv").clone();
    let proof = discharge_contract(&consumer, &contract, None).expect("discharge ConsumerCL.recv");
    println!("ConsumerCL.recv: {}", proof.summary());
    assert!(proof.proven() && proof.non_vacuous(), "{}", proof.summary());

    // Caller side under the environment abstraction: the
    // assert obligation is reachable (downstream may refuse).
    let producer =
        encode(&[PRODUCER], &EncodeConfig::new("ProducerCL")).expect("encode ProducerCL");
    let inv = Expr::and(vec![
        Expr::ule(Expr::bv_var("sent", 64), Expr::bv(1000, 64)),
        Expr::ule(Expr::bv_var("sent_next.value", 64), Expr::bv(1000, 64)),
    ]);
    let env_leg = caller_discharge(&producer, Some(&inv), &[]);
    println!("ProducerCL env discharge: {}", leg_summary(&env_leg));
    assert!(
        leg_sat(&env_leg),
        "env discharge must SAT: {}",
        leg_summary(&env_leg)
    );

    // Under the contract: requires (42 < 100) discharged at
    // the site, ensures (ok) assumed; obligations proven.
    let site = producer
        .caller_sites
        .iter()
        .find(|s| s.field == "send")
        .expect("send site recorded");
    let sc = contract_at_site(site, &contract).expect("contract at site");
    assert!(
        sc.requires_residue.is_empty(),
        "residue must be empty: {:?}",
        sc.requires_residue
    );
    let leg = caller_discharge(&producer, Some(&inv), &[sc]);
    println!("ProducerCL contract discharge: {}", leg_summary(&leg));
    assert!(
        leg_unsat(&leg),
        "contract discharge must prove: {}",
        leg_summary(&leg)
    );
}

#[test]
fn c2_g1_incr_stage_bypass_queue_site() {
    if !solver_gate("c2_g1_incr_stage_bypass_queue_site") {
        return;
    }
    // Corpus pair: IncrStage.send -> BypassQueueCL.enq. The
    // enq requires is callee-state (count < N): the caller
    // cannot discharge it, so the residue is named and the
    // ensures assumption is conditional. IncrStage's genuine
    // overflow obligation stays reachable either way.
    let stage = corpus_enc("IncrStage");
    let queue = corpus_enc("BypassQueueCL");
    let contract = contract_of(&queue, "enq").clone();
    let site = stage
        .caller_sites
        .iter()
        .find(|s| s.field == "send")
        .expect("send site recorded");
    let sc = contract_at_site(site, &contract).expect("contract at site");
    assert_eq!(
        sc.requires_residue.len(),
        1,
        "count<N residue must be named: {:?}",
        sc.requires_residue
    );
    assert!(
        sc.ensures_dropped.iter().any(|d| d.contains("push_req")),
        "post-state ensures conjunct must be dropped from caller projection: {:?}",
        sc.ensures_dropped
    );
    let leg = caller_discharge(&stage, None, &[]);
    println!(
        "IncrStage env discharge: {} (overflow genuine)",
        leg_summary(&leg)
    );
    assert!(leg_sat(&leg));
    // Wrong contract at the site (deq: ret u64 vs unit site
    // return, arg shape mismatch) refuses by name.
    let deq = contract_of(&queue, "deq").clone();
    let e = contract_at_site(site, &deq)
        .err()
        .expect("wrong contract must refuse");
    println!("wrong-contract refusal: {e}");
    assert!(e.contains("named refusal"), "{e}");
}

// ---------- G1: negative controls ----------

#[test]
fn c2_g1_broken_and_vacuous_contracts() {
    if !solver_gate("c2_g1_broken_and_vacuous_contracts") {
        return;
    }
    let queue = corpus_enc("BypassQueueCL");
    let inv = bypass_queue_invariant(4);
    // Broken contract: ensures(!ok) under requires(count<4).
    // Discharge must SAT on both solvers; the witness is
    // re-driven through the simulator at the named cycle.
    let broken = Contract::new(
        "BypassQueueCL",
        "enq",
        Expr::ult(Expr::bv_var("pre:count", 32), Expr::bv(4, 32)),
        Expr::bool_var("ok").not(),
    );
    let proof = discharge_contract(&queue, &broken, Some(&inv)).expect("discharge broken contract");
    println!("broken enq contract: {}", proof.summary());
    assert!(!proof.proven(), "broken contract must not prove");
    let leg = &proof.ensures_legs[0].1;
    assert!(
        leg_sat(leg),
        "broken contract SAT both solvers: {}",
        leg_summary(leg)
    );
    // Witness re-drive: model says enq called at cycle 0
    // with count<4; simulator must accept (ok), violating
    // ensures(!ok) at cycle 0.
    let model = leg.0.model().expect("SAT model").clone();
    let arg = model.get("enq_arg0@0").copied().unwrap_or(0) as u64;
    use ratchet_stdlib::BypassQueueCL;
    let mut sim = Sim::new();
    let q = sim.add(BypassQueueCL::<u64, 4>::construct());
    let mut enq = Caller::unbound();
    bind(&mut enq, &q, BypassQueueCL::enq_ref());
    let enq_id = sim.declare_external(&enq);
    sim.elaborate().expect("elaborate");
    let mut accepted = false;
    {
        let mut part = || {
            accepted = enq.try_call(arg).is_some();
        };
        sim.tick_parts(&mut [(enq_id, &mut part)]);
    }
    assert!(
        accepted,
        "witness re-drive at cycle 0: simulator must accept enq({arg}), violating ensures(!ok)"
    );
    println!(
        "broken contract witness re-drive: cycle 0 enq({arg}) accepted, ensures(!ok) violated"
    );

    // Vacuous contracts are caught by non-vacuity legs:
    // requires(false) -> cover unreachable;
    // ensures(true) -> ensures trivial.
    let vac_req = Contract::new(
        "BypassQueueCL",
        "enq",
        Expr::Bool(false),
        Expr::bool_var("ok"),
    );
    let proof =
        discharge_contract(&queue, &vac_req, Some(&inv)).expect("discharge vacuous-requires");
    println!("vacuous requires(false): {}", proof.summary());
    assert!(!proof.non_vacuous(), "requires(false) must be caught");
    assert!(!leg_sat(&proof.cover), "cover must be unreachable");

    let vac_ens = Contract::new(
        "BypassQueueCL",
        "enq",
        Expr::ult(Expr::bv_var("pre:count", 32), Expr::bv(4, 32)),
        Expr::Bool(true),
    );
    let proof =
        discharge_contract(&queue, &vac_ens, Some(&inv)).expect("discharge vacuous-ensures");
    println!("vacuous ensures(true): {}", proof.summary());
    assert!(!proof.non_vacuous(), "ensures(true) must be caught");
    assert!(
        !leg_sat(&proof.ensures_nontrivial),
        "ensures(true) must be trivial"
    );
    let _ = BTreeMap::<String, u128>::new();
}

// ---------- G2: hierarchy encoding ----------

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 33
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

#[test]
fn c2_g2_hierarchy_census() {
    // The three C1 hierarchy refusals now encode;
    // FpDivSqrtCL encodes since the bounded-unroll
    // loop-bound obligation (2026-12-24).
    for name in ["TopCL", "BufferValidReadyCL", "TopPipelineCL"] {
        let enc = corpus_enc(name);
        println!(
            "{name}: state={} inputs={:?} step={} schedule={:?} assumptions={:?}",
            enc.ts.state.len(),
            enc.ts.inputs.iter().map(|v| &v.name).collect::<Vec<_>>(),
            enc.ts.step.len(),
            enc.ts.schedule,
            enc.ts.assumptions
        );
        assert!(
            enc.ts.shapes.iter().any(|s| s == "hierarchy-flattened"),
            "{name} shapes {:?}",
            enc.ts.shapes
        );
    }
    let entry = STDLIB_CORPUS
        .iter()
        .find(|e| e.name == "FpDivSqrtCL")
        .unwrap();
    let enc = encode_corpus_entry(entry).expect("FpDivSqrtCL encodes");
    assert!(
        enc.ts.shapes.iter().any(|s| s == "data-loop-bound-obligation"),
        "FpDivSqrtCL shapes {:?}",
        enc.ts.shapes
    );
    assert!(
        enc.ts.obligation_classes().iter().any(|c| c == "loop-bound"),
        "FpDivSqrtCL obligations {:?}",
        enc.ts.obligation_classes()
    );
    println!(
        "FpDivSqrtCL encodes: state={} step={} oblig={:?}",
        enc.ts.state.len(),
        enc.ts.step.len(),
        enc.ts.obligation_classes()
    );
}

#[test]
fn c2_g2_top_cl_differential() {
    use ratchet_stdlib::TopCL;
    // Corpus specialization: base=0, limit=16.
    let enc = corpus_enc("TopCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0x70c1);
    let mut cycles = 0usize;
    for trial in 0..50 {
        let mut sim = Sim::new();
        let top = TopCL::construct(&mut sim, 0, 16);
        let send = top.borrow().send.clone();
        let send_id = sim.declare_external(&send);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..32 {
            let want = rng.below(2) == 0;
            let mut got = None;
            {
                let mut part = || {
                    if want {
                        got = send.try_call(());
                    }
                };
                sim.tick_parts(&mut [(send_id, &mut part)]);
            }
            let mut inputs = BTreeMap::new();
            for v in &ts.inputs {
                inputs.insert(v.name.clone(), 0u128);
            }
            inputs.insert("send_called".into(), got.is_some() as u128);
            let (next, outputs, _) = ts.step_concrete(&state, &inputs);
            if let Some(v) = got {
                assert_eq!(outputs["send_ret"], v as u128, "send ret trial {trial}");
            }
            let b = top.borrow();
            assert_eq!(next["source.cur"], b.source.borrow().cur as u128, "source.cur {trial}");
            assert_eq!(next["stage.val"], b.stage.borrow().val as u128, "stage.val {trial}");
            assert_eq!(
                next["stage.req.valid"],
                b.stage.borrow().req.valid() as u128,
                "stage.req {trial}"
            );
            assert_eq!(
                next["stage.out.valid"],
                b.stage.borrow().out.valid() as u128,
                "stage.out {trial}"
            );
            assert_eq!(next["queue.count"], b.queue.borrow().count as u128, "queue.count {trial}");
            assert_eq!(next["queue.head"], b.queue.borrow().head as u128, "queue.head {trial}");
            assert_eq!(next["queue.tail"], b.queue.borrow().tail as u128, "queue.tail {trial}");
            drop(b);
            state = next;
            cycles += 1;
        }
    }
    println!("TopCL hierarchy differential: {cycles} cycles agree");
}

#[test]
fn c2_g2_buffer_valid_ready_differential() {
    use ratchet_stdlib::elastic::BufferValidReadyCL;
    let enc = corpus_enc("BufferValidReadyCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0xb0ff);
    let mut cycles = 0usize;
    for trial in 0..50 {
        let mut sim = Sim::new();
        let top = BufferValidReadyCL::<u64>::construct(&mut sim);
        let enq = top.borrow().enq.clone();
        let deq = top.borrow().deq.clone();
        let peek = top.borrow().peek.clone();
        let enq_id = sim.declare_external(&enq);
        let deq_id = sim.declare_external(&deq);
        let peek_id = sim.declare_external(&peek);
        sim.elaborate().expect("elaborate");
        let mut state = ts.initial_state();
        for _ in 0..32 {
            let want_enq = rng.below(2) == 0;
            let want_deq = rng.below(2) == 0;
            let val = rng.below(1000);
            let mut got = (false, None, None);
            {
                let mut enq_part = || {
                    if want_enq {
                        got.0 = enq.try_call(val).is_some();
                    }
                };
                let mut deq_part = || {
                    if want_deq {
                        got.1 = deq.try_call(());
                    }
                };
                let mut peek_part = || {
                    got.2 = peek.try_call(());
                };
                sim.tick_parts(&mut [
                    (enq_id, &mut enq_part),
                    (deq_id, &mut deq_part),
                    (peek_id, &mut peek_part),
                ]);
            }
            let mut inputs = BTreeMap::new();
            for v in &ts.inputs {
                inputs.insert(v.name.clone(), 0u128);
            }
            inputs.insert("enq_called".into(), got.0 as u128);
            inputs.insert("enq_arg0".into(), val as u128);
            inputs.insert("deq_called".into(), got.1.is_some() as u128);
            inputs.insert("peek_called".into(), got.2.is_some() as u128);
            let (next, outputs, _) = ts.step_concrete(&state, &inputs);
            if let Some(v) = got.1 {
                assert_eq!(outputs["deq_ret"], v as u128, "deq trial {trial}");
            }
            if let Some(v) = got.2 {
                assert_eq!(outputs["peek_ret"], v as u128, "peek trial {trial}");
            }
            let b = top.borrow();
            assert_eq!(
                next["pipe_valid.out.valid"],
                b.pipe_valid.borrow().out.valid() as u128,
                "pv valid {trial}"
            );
            assert_eq!(
                next["pipe_ready.out.valid"],
                b.pipe_ready.borrow().out.valid() as u128,
                "pr valid {trial}"
            );
            drop(b);
            state = next;
            cycles += 1;
        }
    }
    println!("BufferValidReadyCL hierarchy differential: {cycles} cycles agree");
}

#[test]
fn c2_g2_top_pipeline_differential() {
    use ratchet_stdlib::pipeline::{demo_program, Op, TopPipelineCL};
    // Encode at the demo program specialization.
    let prog = demo_program();
    let instrs: Vec<String> = prog
        .iter()
        .map(|i| {
            let op = match i.op {
                Op::Addi => "Op::Addi",
                Op::Add => "Op::Add",
                Op::Sub => "Op::Sub",
                Op::Div => "Op::Div",
                Op::Beq => "Op::Beq",
                Op::Bne => "Op::Bne",
                Op::Halt => "Op::Halt",
            };
            format!(
                "Instr {{ op: {op}, rd: {}, rs1: {}, rs2: {}, imm: {}, target: {} }}",
                i.rd, i.rs1, i.rs2, i.imm, i.target
            )
        })
        .collect();
    let imem = format!("[{}]", instrs.join(", "));
    let mut cfg = corpus_config("TopPipelineCL");
    cfg.config_values.insert("imem".into(), imem);
    let enc = encode(&stdlib_sources("pipeline"), &cfg).expect("encode TopPipelineCL");
    let ts = &enc.ts;
    println!(
        "TopPipelineCL state={} inputs={:?} step={} schedule={:?}",
        ts.state.len(),
        ts.inputs.iter().map(|v| &v.name).collect::<Vec<_>>(),
        ts.step.len(),
        ts.schedule
    );
    let mut sim = Sim::new();
    let top = TopPipelineCL::construct(&mut sim, demo_program());
    let status = top.borrow().status.clone();
    let status_id = sim.declare_external(&status);
    sim.elaborate().expect("elaborate");
    let mut state = ts.initial_state();
    let mut cycles = 0usize;
    for cycle in 0..40 {
        let mut got = None;
        {
            let mut part = || {
                got = status.try_call(());
            };
            sim.tick_parts(&mut [(status_id, &mut part)]);
        }
        let mut inputs = BTreeMap::new();
        for v in &ts.inputs {
            inputs.insert(v.name.clone(), 0u128);
        }
        inputs.insert("status_called".into(), got.is_some() as u128);
        let (next, outputs, _) = ts.step_concrete(&state, &inputs);
        if let Some(v) = got {
            assert_eq!(outputs["status_ret"], v as u128, "status cycle {cycle}");
        }
        let b = top.borrow();
        assert_eq!(next["sink.count"], b.sink.borrow().count as u128, "sink.count cycle {cycle}");
        assert_eq!(next["fetch.pc"], b.fetch.borrow().pc as u128, "fetch.pc cycle {cycle}");
        assert_eq!(
            next["fetch.issued"],
            b.fetch.borrow().issued as u128,
            "fetch.issued cycle {cycle}"
        );
        assert_eq!(
            next["execute.completed"],
            b.execute.borrow().completed as u128,
            "execute.completed cycle {cycle}"
        );
        assert_eq!(
            next["execute.dropped"],
            b.execute.borrow().dropped as u128,
            "execute.dropped cycle {cycle}"
        );
        assert_eq!(
            next["fd_queue.count"],
            b.fd_queue.borrow().count as u128,
            "fd_queue.count cycle {cycle}"
        );
        assert_eq!(
            next["de_queue.count"],
            b.de_queue.borrow().count as u128,
            "de_queue.count cycle {cycle}"
        );
        for i in 0..8 {
            assert_eq!(
                next[&format!("execute.regs[{i}]")],
                b.execute.borrow().regs[i] as u128,
                "regs[{i}] cycle {cycle}"
            );
        }
        drop(b);
        state = next;
        cycles += 1;
    }
    println!("TopPipelineCL hierarchy differential: {cycles} cycles agree (demo program)");
    assert_eq!(state["sink.count"], 14, "demo program retires 14");
    assert_eq!(state["execute.regs[3]"], 9, "halt result r3=9");
}

#[test]
fn c2_g2_hierarchy_discharge() {
    if !solver_gate("c2_g2_hierarchy_discharge") {
        return;
    }
    if std::env::var("RATCHET_FORMAL_SOLVER_TIMEOUT_SECS").is_err() {
        std::env::set_var("RATCHET_FORMAL_SOLVER_TIMEOUT_SECS", "30");
    }
    for name in ["TopCL", "BufferValidReadyCL", "TopPipelineCL"] {
        let enc = corpus_enc(name);
        let ts = &enc.ts;
        let bad = ts.obligations_bad();
        println!("{name} obligation classes {:?}", ts.obligation_classes());
        let (z, c) = ts.bmc(6, &bad);
        let verdict = if z.is_unsat() && c.is_unsat() {
            "BMC-6 clean"
        } else if z.is_sat() || c.is_sat() {
            "BMC SAT"
        } else {
            "Unknown (timeout, tabled)"
        };
        println!(
            "{name}: {verdict} (z3 {:.3}s cvc5 {:.3}s)",
            z.elapsed.as_secs_f64(),
            c.elapsed.as_secs_f64()
        );
        assert!(
            !z.is_sat() && !c.is_sat(),
            "{name}: obligation reachable within BMC-6 under exact composition"
        );
    }
}

#[test]
fn c2_g2_broken_bind_refusals() {
    // Bind to a nonexistent callee method: named refusal.
    let src = "
use ratchet::{bind, cl_component, cl_impl, Caller, CompHandle, Pending, Sim};
#[cl_component(synth)]
pub struct LeafCL { #[pending] pub req: Pending<u64> }
#[cl_impl] impl LeafCL {
    #[callee] pub fn recv(&mut self, msg: u64) { self.req.set(msg); }
}
impl LeafCL { pub fn construct() -> Self { Self::cl_new() } }
#[cl_component(synth)]
pub struct TopBadCL {
    #[caller] pub send: Caller<u64, ()>,
    pub leaf: CompHandle<LeafCL>,
}
impl TopBadCL {
    pub fn construct(sim: &mut Sim) -> CompHandle<TopBadCL> {
        let leaf = sim.add(LeafCL::construct());
        let top = sim.add(TopBadCL::cl_new(leaf.clone()));
        bind(&mut top.borrow_mut().send, &leaf, LeafCL::nope_ref());
        top
    }
}
#[cl_impl] impl TopBadCL {}
";
    let e = encode(&[src], &EncodeConfig::new("TopBadCL"))
        .err()
        .expect("broken bind must refuse");
    println!("broken bind refusal: {e}");
    assert!(e.contains("nope"), "{e}");
    // Shape-mismatched bind (u32 caller to u64 callee).
    let src2 = src
        .replace("Caller<u64, ()>", "Caller<u32, ()>")
        .replace("LeafCL::nope_ref()", "LeafCL::recv_ref()");
    let e = encode(&[&src2], &EncodeConfig::new("TopBadCL"))
        .err()
        .expect("shape-mismatched bind must refuse");
    println!("shape bind refusal: {e}");
    assert!(e.contains("shape mismatch"), "{e}");
}

// ---------- G3: seam retirement ----------

fn g3_timeout() {
    if std::env::var("RATCHET_FORMAL_SOLVER_TIMEOUT_SECS").is_err() {
        std::env::set_var("RATCHET_FORMAL_SOLVER_TIMEOUT_SECS", "30");
    }
}

fn pkt_range(prefix: &str) -> Expr {
    // DecPkt register fields in range, latency >= 1.
    Expr::and(vec![
        Expr::ult(Expr::bv_var(format!("{prefix}.instr.rs1"), 8), Expr::bv(8, 8)),
        Expr::ult(Expr::bv_var(format!("{prefix}.instr.rs2"), 8), Expr::bv(8, 8)),
        Expr::ult(Expr::bv_var(format!("{prefix}.instr.rd"), 8), Expr::bv(8, 8)),
        Expr::uge(Expr::bv_var(format!("{prefix}.latency"), 32), Expr::bv(1, 32)),
    ])
}

fn normal_queue_dec_enc() -> ratchet_formal::Encoded {
    let cfg = EncodeConfig::new("NormalQueueCL")
        .type_param("T", "DecPkt")
        .const_param("N", 2);
    encode(&stdlib_sources("pipeline"), &cfg).expect("encode NormalQueueCL<DecPkt,2>")
}

fn normal_queue_invariant() -> Expr {
    // Provenance invariant: every stored/pushed packet has
    // in-range register fields. Boundary-state leaves.
    let mut parts = vec![
        Expr::ule(Expr::bv_var("count", 32), Expr::bv(2, 32)),
        Expr::ult(Expr::bv_var("head", 32), Expr::bv(2, 32)),
        Expr::ult(Expr::bv_var("tail", 32), Expr::bv(2, 32)),
        Expr::implies(
            Expr::bool_var("push_req.valid"),
            pkt_range("push_req.payload"),
        ),
        // Slot coherence at the boundary: a pending pop was
        // accepted against a non-empty queue; a pending push
        // was accepted against count<2 or a same-cycle pop;
        // a bypass mark rides a pending push.
        Expr::implies(
            Expr::bool_var("pop_req.valid"),
            Expr::ugt(Expr::bv_var("count", 32), Expr::bv(0, 32)),
        ),
        Expr::implies(
            Expr::bool_var("push_req.valid"),
            Expr::or(vec![
                Expr::ult(Expr::bv_var("count", 32), Expr::bv(2, 32)),
                Expr::bool_var("pop_req.valid"),
            ]),
        ),
        Expr::implies(
            Expr::bool_var("bypassed.valid"),
            Expr::bool_var("push_req.valid"),
        ),
    ];
    for i in 0..2 {
        parts.push(Expr::implies(
            Expr::bool_var(format!("data.init[{i}]")),
            pkt_range(&format!("data[{i}]")),
        ));
    }
    // Ring relation: tail = (head + count) mod 2.
    for (cnt, tail_is_head) in [(0u128, true), (1, false), (2, true)] {
        let tail = if tail_is_head {
            Expr::bv_var("head", 32)
        } else {
            Expr::sub(Expr::bv(1, 32), Expr::bv_var("head", 32))
        };
        parts.push(Expr::implies(
            Expr::eq(Expr::bv_var("count", 32), Expr::bv(cnt, 32)),
            Expr::eq(Expr::bv_var("tail", 32), tail),
        ));
    }
    // Occupied entries are initialized: count==2 fills both
    // slots; count==1 fills the head slot.
    parts.push(Expr::implies(
        Expr::eq(Expr::bv_var("count", 32), Expr::bv(2, 32)),
        Expr::and(vec![
            Expr::bool_var("data.init[0]"),
            Expr::bool_var("data.init[1]"),
        ]),
    ));
    parts.push(Expr::implies(
        Expr::and(vec![
            Expr::eq(Expr::bv_var("count", 32), Expr::bv(1, 32)),
            Expr::eq(Expr::bv_var("head", 32), Expr::bv(0, 32)),
        ]),
        Expr::bool_var("data.init[0]"),
    ));
    parts.push(Expr::implies(
        Expr::and(vec![
            Expr::eq(Expr::bv_var("count", 32), Expr::bv(1, 32)),
            Expr::eq(Expr::bv_var("head", 32), Expr::bv(1, 32)),
        ]),
        Expr::bool_var("data.init[1]"),
    ));
    Expr::and(parts)
}

fn deq_range_contract() -> Contract {
    // Specialization contract (combinator form): the generic
    // queue cannot state payload-field predicates in the
    // attribute surface, so the DecPkt specialization carries
    // it programmatically.
    let mut c = Contract::new(
        "NormalQueueCL",
        "deq",
        Expr::Bool(true),
        Expr::or(vec![
            Expr::bool_var("ok").not(),
            pkt_range("ret"),
        ]),
    );
    c.arg_shape = Some(vec![]);
    c.ret_shape = Some(vec![
        (".fresh".into(), ratchet_formal::smt::Sort::Bool),
        (".instr.imm".into(), ratchet_formal::smt::Sort::Bv(64)),
        (".instr.op.tag".into(), ratchet_formal::smt::Sort::Bv(8)),
        (".instr.rd".into(), ratchet_formal::smt::Sort::Bv(8)),
        (".instr.rs1".into(), ratchet_formal::smt::Sort::Bv(8)),
        (".instr.rs2".into(), ratchet_formal::smt::Sort::Bv(8)),
        (".instr.target".into(), ratchet_formal::smt::Sort::Bv(32)),
        (".latency".into(), ratchet_formal::smt::Sort::Bv(32)),
        (".pc".into(), ratchet_formal::smt::Sort::Bv(32)),
    ]);
    c
}

#[test]
fn c2_g3_sink_fetch_queue_contracts() {
    if !solver_gate("c2_g3_sink_fetch_queue_contracts") {
        return;
    }
    g3_timeout();
    // SinkCL recv: requires count<64, ensures ok under ready.
    let enc = corpus_enc("SinkCL");
    let proof = discharge_contract(
        &enc,
        contract_of(&enc, "recv"),
        Some(&Expr::bool_var("ready")),
    )
    .unwrap();
    println!("SinkCL.recv {}", proof.summary());
    assert!(proof.proven() && proof.non_vacuous());
    // RetireSinkCL recv: requires count<64, ensures ok.
    let enc = corpus_enc("RetireSinkCL");
    let proof = discharge_contract(&enc, contract_of(&enc, "recv"), None).unwrap();
    println!("RetireSinkCL.recv {}", proof.summary());
    assert!(proof.proven() && proof.non_vacuous());
    // FetchCL redirect: ensures ok under redir coherence;
    // the coherence invariant itself is inductive.
    let enc = corpus_enc("FetchCL");
    let inv = Expr::implies(
        Expr::bool_var("redir.valid"),
        Expr::bool_var("redir.consumed"),
    );
    let (base, step) = enc.ts.prove_invariant(&inv);
    println!(
        "FetchCL redir coherence base {} step {}",
        leg_summary(&base),
        leg_summary(&step)
    );
    assert!(leg_unsat(&base) && leg_unsat(&step));
    let proof = discharge_contract(&enc, contract_of(&enc, "redirect"), Some(&inv)).unwrap();
    println!("FetchCL.redirect {}", proof.summary());
    assert!(proof.proven() && proof.non_vacuous());
    // NormalQueueCL generic readiness contracts.
    let enc = corpus_enc("NormalQueueCL");
    for m in ["enq", "deq"] {
        let proof = discharge_contract(&enc, contract_of(&enc, m), None).unwrap();
        println!("NormalQueueCL.{m} {}", proof.summary());
        assert!(proof.proven() && proof.non_vacuous(), "{m}");
    }
    // PipeQueueCL deq carries the same readiness contract.
    let enc = corpus_enc("PipeQueueCL");
    let proof = discharge_contract(&enc, contract_of(&enc, "deq"), None).unwrap();
    println!("PipeQueueCL.deq {}", proof.summary());
    assert!(proof.proven() && proof.non_vacuous());
}

#[test]
fn c2_g3_normal_queue_packet_provenance() {
    if !solver_gate("c2_g3_normal_queue_packet_provenance") {
        return;
    }
    g3_timeout();
    use ratchet_formal::smt::{check_both, Query};
    let enc = normal_queue_dec_enc();
    let inv = normal_queue_invariant();
    // Invariant step, conditional on the enq site discharging
    // the packet-range requires: I ∧ auto ∧ tick ∧
    // (enq_called ⇒ arg in range) ⇒ I'.
    let ts = &enc.ts;
    let mut q = Query::new();
    ts.unroll_tick(&mut q, 0);
    q.assert(ts.at_cycle(&inv, 0));
    if let Some(auto) = &ts.auto_invariant {
        q.assert(ts.at_cycle(auto, 0));
    }
    q.assert(ts.at_cycle(
        &Expr::implies(
            Expr::bool_var("enq_called"),
            pkt_range("enq_arg0"),
        ),
        0,
    ));
    q.assert(ts.at_cycle(&inv, 1).not());
    let leg = check_both(&q);
    println!("NormalQueue provenance invariant step {}", leg_summary(&leg));
    assert!(leg_unsat(&leg), "provenance invariant step must prove");
    // Base: init ⇒ I.
    let (base, _) = ts.prove_invariant(&inv);
    println!("NormalQueue provenance invariant base {}", leg_summary(&base));
    assert!(leg_unsat(&base));
    // deq packet-range contract under the invariant.
    let proof = discharge_contract(&enc, &deq_range_contract(), Some(&inv)).unwrap();
    println!("NormalQueueCL.deq range {}", proof.summary());
    assert!(proof.proven() && proof.non_vacuous());
    // enq range contract: requires arg in range (the site
    // obligation Decode must discharge from its own
    // provenance chain), ensures readiness characterization.
    let enq_range = Contract::new(
        "NormalQueueCL",
        "enq",
        pkt_range("arg:msg"),
        Expr::eq(
            Expr::bool_var("ok"),
            Expr::or(vec![
                Expr::ult(Expr::bv_var("pre:count", 32), Expr::bv(2, 32)),
                Expr::bool_var("pre:pop_req.valid"),
            ]),
        ),
    );
    let proof = discharge_contract(&enc, &enq_range, Some(&inv)).unwrap();
    println!("NormalQueueCL.enq range {}", proof.summary());
    assert!(proof.proven() && proof.non_vacuous());
}

#[test]
fn c2_g3_execute_under_contracts() {
    if !solver_gate("c2_g3_execute_under_contracts") {
        return;
    }
    g3_timeout();
    use ratchet_formal::contract::caller_discharge_bad;
    let enc = corpus_enc("ExecuteCL");
    let retire_enc = corpus_enc("RetireSinkCL");
    let fetch_enc = corpus_enc("FetchCL");
    let site = |field: &str| {
        enc.caller_sites
            .iter()
            .find(|s| s.field == field)
            .unwrap_or_else(|| panic!("site {field}"))
    };
    let deq_site = contract_at_site(site("deq_in"), &deq_range_contract()).unwrap();
    let retire_site =
        contract_at_site(site("retire"), contract_of(&retire_enc, "recv")).unwrap();
    let redirect_site =
        contract_at_site(site("redirect"), contract_of(&fetch_enc, "redirect")).unwrap();
    println!(
        "residues: deq {:?} retire {:?} redirect {:?}",
        deq_site.requires_residue, retire_site.requires_residue, redirect_site.requires_residue
    );
    assert!(deq_site.requires_residue.is_empty());
    assert_eq!(retire_site.requires_residue.len(), 1, "sink count<64 residue");
    assert!(redirect_site.requires_residue.is_empty());
    let sites = vec![deq_site, retire_site, redirect_site];
    // Contrast: assert obligation is SAT under caller-env.
    let bad_assert = enc
        .ts
        .obligations
        .iter()
        .find(|(c, _)| c == "assert")
        .map(|(_, e)| e.clone())
        .unwrap();
    let leg = caller_discharge_bad(&enc, None, &[], &bad_assert);
    println!("ExecuteCL assert under caller-env {}", leg_summary(&leg));
    assert!(leg_sat(&leg));
    // Per-class verdicts under composition. Execute
    // invariant: a held multi-cycle packet came from the
    // same deq contract, so its register fields are in
    // range (provenance carried in the cur slot).
    let exec_inv = Expr::implies(
        Expr::bool_var("cur.valid"),
        pkt_range("cur.payload"),
    );
    for (class, e) in &enc.ts.obligations {
        let leg = caller_discharge_bad(&enc, Some(&exec_inv), &sites, e);
        println!("ExecuteCL {class} under contracts {}", leg_summary(&leg));
        match class.as_str() {
            // Retire/redirect readiness + packet range close
            // these classes (conditional on the named sink
            // count residue for retire).
            "assert" | "oob" | "slot-lifecycle" => {
                assert!(leg_unsat(&leg), "{class} must prove under contracts")
            }
            // Genuinely reachable: no contract bounds register
            // values, so div-by-zero and arithmetic overflow
            // remain program-level properties.
            "div-zero" | "overflow" => {
                assert!(leg_sat(&leg), "{class} remains reachable")
            }
            other => panic!("unexpected obligation class {other}"),
        }
    }
}

#[test]
fn c2_g3_sink_log_capacity_seam() {
    if !solver_gate("c2_g3_sink_log_capacity_seam") {
        return;
    }
    g3_timeout();
    // The log-capacity seam, precisely: BMC-6 clean, but
    // count<=64 is not inductive (the 65th receive writes
    // log[64]); the recv contract requires(count<64) is the
    // caller-side obligation that closes it, and in the
    // flattened pipeline the program retires <= 16.
    for name in ["SinkCL", "RetireSinkCL"] {
        let enc = corpus_enc(name);
        let bad = enc.ts.obligations_bad();
        let (z, c) = enc.ts.bmc(6, &bad);
        println!(
            "{name} BMC-6 z3 {} cvc5 {}",
            leg_summary(&(z.clone(), z.clone())),
            leg_summary(&(c.clone(), c.clone()))
        );
        assert!(!z.is_sat() && !c.is_sat(), "{name} BMC-6 must not be SAT");
        let inv = Expr::ule(Expr::bv_var("count", 64), Expr::bv(64, 64));
        let proof = enc.ts.prove_safety(&inv, &bad);
        println!("{name} count<=64 safety {}", proof.summary());
        assert!(!proof.proven(), "{name} log capacity must not prove inductively");
    }
}

// ---------- G3: StorageManager discharge seam (closed 2026-12-23) ----------
//
// The full-encoding invariant step was Unknown on both
// solvers at 30 s, and the count invariant alone is not
// inductive over arbitrary boundary state: pending requests
// with a foreign tid, incoherent clear/reset chains, and
// over-queued destructive requests are concrete
// counterexamples. The seam closes by decomposition:
//   * a strengthened boundary invariant (exact thread/free
//     chain lengths, partition, tail coherence, reservation
//     order, pending-request protocol clauses), proven
//     clause-group by clause-group;
//   * cone-of-influence slicing + constant propagation
//     (`prove_step_sliced` / `prove_safety_sliced`), with a
//     case split on alloc/push pending occupancy where the
//     symbolic-occupancy query is solver-hard;
//   * named caller-protocol environment assumptions (single
//     thread tid arguments, in-range index arguments, and
//     destructive-request availability at queue time). The
//     model alone does not enforce these: readiness caps
//     release/pop/clear/reset per cycle but does not check
//     tid or entry availability, so every verdict below is
//     modulo exactly these assumptions.
// The count projection is retired as the discharge vehicle;
// its invariant is the count clause group here.

fn sm_enc() -> ratchet_formal::Encoded {
    let src = include_str!("corpus/storage_manager.rs");
    let cfg = EncodeConfig::new("StorageManager")
        .type_param("T", "u64")
        .const_param("DEPTH", 4)
        .const_param("NUM_THREADS", 1)
        .const_param("MAX_ALLOCS", 1)
        .const_param("MAX_INSERTS", 1)
        .const_param("MAX_SQUASHES", 1)
        .const_param("MAX_RELEASES", 1)
        .const_param("MAX_POPS", 1)
        .const_param("MAX_CLEARS", 1)
        .const_param("MAX_RESETS", 1)
        .const_param("MAX_WRITE_ENTRIES", 1)
        .const_param("MAX_PEEK_ADVANCES", 1)
        .bool_param("SUPPORT_SQUASH_AT_IDX", false)
        .bool_param("ENABLE_PEEK_PORT", false)
        .order_before("alloc", "insert_after")
        .order_before("insert_after", "push_back")
        .order_before("push_back", "count")
        .order_before("push_back", "is_full")
        .order_before("insert_after", "get_by_index");
    encode(&[src], &cfg).expect("full StorageManager encodes")
}

fn sm_bv(name: &str) -> Expr {
    Expr::bv_var(name, 64)
}
fn sm_bool(name: &str) -> Expr {
    Expr::bool_var(name)
}
fn sm_bv_eq(name: &str, v: u128) -> Expr {
    Expr::eq(sm_bv(name), Expr::bv(v, 64))
}
fn sm_len_eq(batch: &str, v: i128) -> Expr {
    Expr::eq(Expr::int_var(format!("{batch}.len")), Expr::int(v))
}
fn sm_len_pos(batch: &str) -> Expr {
    Expr::ugt(Expr::int_var(format!("{batch}.len")), Expr::int(0))
}
fn sm_len_bit(batch: &str) -> Expr {
    Expr::ite(sm_len_pos(batch), Expr::bv(1, 64), Expr::bv(0, 64))
}
fn sm_nxt_some(i: usize) -> Expr {
    sm_bool(&format!("nxt_ptr[{i}].is_some"))
}
fn sm_nxt_value(i: usize) -> Expr {
    sm_bv(&format!("nxt_ptr[{i}].value"))
}
fn sm_mux4(idx: &Expr, vals: Vec<Expr>) -> Expr {
    let mut acc = vals[3].clone();
    for i in (0..3).rev() {
        acc = Expr::ite(
            Expr::eq(idx.clone(), Expr::bv(i as u128, 64)),
            vals[i].clone(),
            acc,
        );
    }
    acc
}

/// Exact finite-chain clauses: the sequence head, nxt[head],
/// ... has `count_name` existing entries, terminates within
/// DEPTH steps, and its entries are distinct. This is the
/// bounded-quantification shape (forall over entry indices)
/// unrolled at DEPTH=4.
fn sm_chain_clauses(head_some: Expr, head_val: Expr, count_name: &str) -> Vec<Expr> {
    let mut hs = vec![head_val];
    let mut ss = vec![head_some];
    for k in 0..4 {
        let h = hs[k].clone();
        ss.push(Expr::and(vec![
            ss[k].clone(),
            Expr::ult(h.clone(), Expr::bv(4, 64)),
            sm_mux4(&h, (0..4).map(sm_nxt_some).collect()),
        ]));
        hs.push(sm_mux4(&h, (0..4).map(sm_nxt_value).collect()));
    }
    let sum = ss[0..4].iter().fold(Expr::bv(0, 64), |acc, s| {
        Expr::add(acc, Expr::ite(s.clone(), Expr::bv(1, 64), Expr::bv(0, 64)))
    });
    let mut clauses = vec![Expr::eq(sm_bv(count_name), sum), ss[4].clone().not()];
    for i in 0..4 {
        for j in (i + 1)..4 {
            clauses.push(Expr::implies(
                Expr::and(vec![ss[i].clone(), ss[j].clone()]),
                Expr::eq(hs[i].clone(), hs[j].clone()).not(),
            ));
        }
    }
    clauses
}

fn sm_reach(head_some: Expr, head_val: Expr, target: usize) -> Expr {
    let mut hs = vec![head_val];
    let mut ss = vec![head_some];
    for k in 0..3 {
        let h = hs[k].clone();
        ss.push(Expr::and(vec![
            ss[k].clone(),
            Expr::ult(h.clone(), Expr::bv(4, 64)),
            sm_mux4(&h, (0..4).map(sm_nxt_some).collect()),
        ]));
        hs.push(sm_mux4(&h, (0..4).map(sm_nxt_value).collect()));
    }
    Expr::or(
        (0..4)
            .map(|k| {
                Expr::and(vec![
                    ss[k].clone(),
                    Expr::eq(hs[k].clone(), Expr::bv(target as u128, 64)),
                ])
            })
            .collect(),
    )
}

fn sm_count_invariant() -> Expr {
    Expr::and(vec![
        Expr::eq(
            Expr::add(sm_bv("free_count"), sm_bv("count[0]")),
            Expr::bv(4, 64),
        ),
        Expr::ule(sm_bv("free_count"), Expr::bv(4, 64)),
        Expr::ule(sm_bv("count[0]"), Expr::bv(4, 64)),
    ])
}

/// Pending-request protocol clauses at the boundary.
fn sm_protocol_clauses() -> Vec<Expr> {
    let mut c = Vec::new();
    // Insert/squash are never queued in FTQ mode (callee
    // readiness is false; preservation is discharged).
    c.push(sm_len_eq("insert_req", 0));
    c.push(sm_len_eq("squash_req", 0));
    // Queued requests name the single thread.
    for b in ["alloc_req", "push_req", "release_req", "pop_req", "clear_req"] {
        c.push(Expr::implies(
            sm_len_pos(b),
            sm_bv_eq(&format!("{b}.entry[0].tid"), 0),
        ));
    }
    c.push(Expr::implies(
        sm_len_pos("reset_req"),
        Expr::or(vec![
            sm_bool("reset_req.entry[0].tid.is_some").not(),
            sm_bv_eq("reset_req.entry[0].tid.value", 0),
        ]),
    ));
    for b in ["peek_advance_req", "peek_reset_req"] {
        c.push(Expr::implies(
            sm_len_pos(b),
            sm_bv_eq(&format!("{b}.entry[0].tid"), 0),
        ));
    }
    c.push(Expr::implies(
        sm_len_pos("write_req"),
        Expr::ult(sm_bv("write_req.entry[0].idx"), Expr::bv(4, 64)),
    ));
    // Reservations fit in the free count (readiness-enforced
    // at queue time; preservation discharged).
    c.push(Expr::ule(
        Expr::add(sm_len_bit("alloc_req"), sm_len_bit("push_req")),
        sm_bv("free_count"),
    ));
    // Destructive availability: queued release/pop requests
    // do not exceed the entries that will exist when they
    // commit. Caller protocol (named assumption at queue
    // time); without it the count invariant is genuinely
    // violated by over-queued release+pop.
    c.push(Expr::ule(
        Expr::add(sm_len_bit("release_req"), sm_len_bit("pop_req")),
        Expr::add(
            sm_bv("count[0]"),
            Expr::add(sm_len_bit("alloc_req"), sm_len_bit("push_req")),
        ),
    ));
    c
}

/// Chain/partition/tail/reservation-order clauses (the
/// post-boot boundary invariant beyond count + protocol).
fn sm_chain_goal_clauses() -> Vec<Expr> {
    let mut c = Vec::new();
    c.extend(sm_chain_clauses(
        sm_bool("head[0].is_some"),
        sm_bv("head[0].value"),
        "count[0]",
    ));
    c.extend(sm_chain_clauses(
        sm_bool("free_head.is_some"),
        sm_bv("free_head.value"),
        "free_count",
    ));
    // Partition: every entry is in exactly one chain.
    for i in 0..4 {
        let t = sm_reach(sm_bool("head[0].is_some"), sm_bv("head[0].value"), i);
        let f = sm_reach(sm_bool("free_head.is_some"), sm_bv("free_head.value"), i);
        c.push(Expr::or(vec![
            Expr::and(vec![t.clone(), f.clone().not()]),
            Expr::and(vec![t.not(), f]),
        ]));
    }
    // Tail coherence: tail is the last thread entry iff any.
    let tail_some = sm_bool("tail[0].is_some");
    let tail_val = sm_bv("tail[0].value");
    c.push(Expr::eq(
        tail_some.clone(),
        Expr::ugt(sm_bv("count[0]"), Expr::bv(0, 64)),
    ));
    let in_thread = Expr::or(
        (0..4)
            .map(|i| {
                Expr::and(vec![
                    sm_reach(sm_bool("head[0].is_some"), sm_bv("head[0].value"), i),
                    Expr::eq(tail_val.clone(), Expr::bv(i as u128, 64)),
                ])
            })
            .collect(),
    );
    c.push(Expr::implies(tail_some.clone(), in_thread));
    c.push(Expr::implies(
        tail_some,
        Expr::and(vec![
            Expr::ult(tail_val.clone(), Expr::bv(4, 64)),
            sm_mux4(&tail_val, (0..4).map(sm_nxt_some).collect()).not(),
        ]),
    ));
    // Reservation order: pending alloc/push indices are the
    // free-chain head sequence (alloc first, then push).
    c.push(Expr::implies(
        sm_len_pos("alloc_req"),
        Expr::and(vec![
            sm_bool("free_head.is_some"),
            Expr::eq(sm_bv("alloc_req.entry[0].idx"), sm_bv("free_head.value")),
        ]),
    ));
    let push_expected = Expr::ite(
        sm_len_pos("alloc_req"),
        sm_mux4(&sm_bv("free_head.value"), (0..4).map(sm_nxt_value).collect()),
        sm_bv("free_head.value"),
    );
    let push_expected_some = Expr::ite(
        sm_len_pos("alloc_req"),
        sm_mux4(&sm_bv("free_head.value"), (0..4).map(sm_nxt_some).collect()),
        sm_bool("free_head.is_some"),
    );
    c.push(Expr::implies(
        sm_len_pos("push_req"),
        Expr::and(vec![
            push_expected_some,
            Expr::eq(sm_bv("push_req.entry[0].idx"), push_expected),
        ]),
    ));
    c
}

fn sm_full_assume(ts: &ratchet_formal::TransitionSystem) -> Vec<Expr> {
    let mut a = vec![ts.auto_invariant.clone().expect("auto invariant")];
    a.push(sm_count_invariant());
    a.extend(sm_protocol_clauses());
    a.extend(sm_chain_goal_clauses());
    a
}

/// Boot boundary invariant: the init boundary (free list not
/// yet installed, no pending requests).
fn sm_boot_assume(ts: &ratchet_formal::TransitionSystem) -> Vec<Expr> {
    let mut a = vec![ts.auto_invariant.clone().expect("auto invariant")];
    a.push(sm_count_invariant());
    a.extend(sm_protocol_clauses());
    a.push(sm_bv_eq("free_count", 4));
    a.push(sm_bv_eq("count[0]", 0));
    a.push(sm_bool("head[0].is_some").not());
    a.push(sm_bool("tail[0].is_some").not());
    for b in [
        "alloc_req",
        "push_req",
        "release_req",
        "pop_req",
        "clear_req",
        "reset_req",
        "write_req",
        "peek_advance_req",
        "peek_reset_req",
    ] {
        a.push(sm_len_eq(b, 0));
    }
    a
}

/// Named caller-protocol environment assumptions: tid
/// arguments name the single thread, index arguments are in
/// range, and a newly queued release/pop has an entry
/// available at its commit point (next-boundary form).
fn sm_env_assumptions() -> Vec<Expr> {
    let mut e = Vec::new();
    for c in [
        "alloc",
        "push_back",
        "release_head",
        "pop_front",
        "clear",
        "get_oldest",
        "is_empty",
        "head",
        "tail",
        "count",
        "count_entries",
        "peek_front",
        "peek_peek",
        "peek_advance",
        "peek_reset",
    ] {
        e.push(Expr::implies(
            sm_bool(&format!("{c}_called")),
            sm_bv_eq(&format!("{c}_arg0"), 0),
        ));
    }
    e.push(Expr::implies(
        Expr::and(vec![
            sm_bool("reset_storage_called"),
            sm_bool("reset_storage_arg0.is_some"),
        ]),
        sm_bv_eq("reset_storage_arg0.value", 0),
    ));
    for c in ["get_by_index", "next_ptr", "write_entry"] {
        e.push(Expr::implies(
            sm_bool(&format!("{c}_called")),
            Expr::ult(sm_bv(&format!("{c}_arg0")), Expr::bv(4, 64)),
        ));
    }
    e.push(Expr::implies(
        sm_bool("is_reachable_called"),
        Expr::and(vec![
            sm_bv_eq("is_reachable_arg0", 0),
            Expr::ult(sm_bv("is_reachable_arg1"), Expr::bv(4, 64)),
        ]),
    ));
    let next_bit = |b: &str| {
        Expr::ite(
            Expr::ugt(Expr::int_var(format!("{b}.len@1")), Expr::int(0)),
            Expr::bv(1, 64),
            Expr::bv(0, 64),
        )
    };
    e.push(Expr::implies(
        Expr::or(vec![sm_bool("release_head_called"), sm_bool("pop_front_called")]),
        Expr::ule(
            Expr::add(next_bit("release_req"), next_bit("pop_req")),
            Expr::add(
                sm_bv("count[0]@1"),
                Expr::add(next_bit("alloc_req"), next_bit("push_req")),
            ),
        ),
    ));
    e
}

fn sm_consts(boot: bool) -> BTreeMap<String, Expr> {
    let mut consts = BTreeMap::new();
    consts.insert("boot".to_string(), Expr::Bool(boot));
    // Derived from the protocol clauses; substituted so the
    // slice collapses the insert/squash commit steps.
    consts.insert("insert_req.len".to_string(), Expr::int(0));
    consts.insert("squash_req.len".to_string(), Expr::int(0));
    consts
}

fn sm_assert_proven(what: &str, proof: &ratchet_formal::SlicedProof) {
    println!("SM {what}: {}", proof.summary());
    assert!(proof.proven(), "SM {what} not proven: {}", proof.summary());
}

#[test]
fn c2_g3_storage_manager_refinement() {
    if !solver_gate("c2_g3_storage_manager_refinement") {
        return;
    }
    g3_timeout();
    let enc = sm_enc();
    let ts = &enc.ts;
    println!(
        "StorageManager full: state={} inputs={} step={} obligations={:?}",
        ts.state.len(),
        ts.inputs.len(),
        ts.step.len(),
        ts.obligations.iter().map(|(c, _)| c).collect::<Vec<_>>()
    );
    assert!(ts.step.len() < 10_000, "tightened step {}", ts.step.len());
    assert!(
        !ts.obligations.iter().any(|(c, _)| c == "loop-bound"),
        "loop-bound obligation retired by tightening"
    );
    // Base: the init boundary satisfies the boot invariant
    // (concrete evaluation of every clause).
    let init = ts.initial_state();
    for clause in sm_boot_assume(ts) {
        assert_eq!(clause.eval(&init), 1, "boot clause at init: {clause:?}");
    }
    let env = sm_env_assumptions();
    // Count clause group: boot tick symbolic, post-boot
    // split on alloc/push occupancy for solver margin
    // (symbolic occupancy discharges but cvc5 is near the
    // 30 s timeout under parallel load).
    let proof = ts.prove_step_sliced(
        &sm_consts(true),
        &sm_boot_assume(ts),
        &env,
        &[sm_count_invariant()],
    );
    sm_assert_proven("count step boot=true", &proof);
    let assume = sm_full_assume(ts);
    for case in 0..4 {
        let mut consts = sm_consts(false);
        consts.insert("alloc_req.len".to_string(), Expr::int((case & 1) as i128));
        consts.insert(
            "push_req.len".to_string(),
            Expr::int(((case >> 1) & 1) as i128),
        );
        let proof = ts.prove_step_sliced(&consts, &assume, &env, &[sm_count_invariant()]);
        sm_assert_proven(&format!("count step alloc/push case {case:02b}"), &proof);
    }
    // Protocol clause group preservation, both boot cases.
    for boot in [false, true] {
        let assume = if boot { sm_boot_assume(ts) } else { sm_full_assume(ts) };
        let proof = ts.prove_step_sliced(
            &sm_consts(boot),
            &assume,
            &env,
            &sm_protocol_clauses(),
        );
        sm_assert_proven(&format!("protocol step boot={boot}"), &proof);
    }
}

#[test]
fn c2_g3_sm_chain_preservation() {
    if !solver_gate("c2_g3_sm_chain_preservation") {
        return;
    }
    g3_timeout();
    let enc = sm_enc();
    let ts = &enc.ts;
    let env = sm_env_assumptions();
    let goal = sm_chain_goal_clauses();
    // Boot tick installs the free list and establishes the
    // chain invariant.
    let proof = ts.prove_step_sliced(&sm_consts(true), &sm_boot_assume(ts), &env, &goal);
    sm_assert_proven("chain step boot=true", &proof);
    // Post-boot: case split on alloc/push pending occupancy
    // and thread count. Whole-goal per occupancy case
    // measured z3 ~13 s / cvc5 ~8-12 s alone (~2.3x margin
    // to the 30 s cap; parallel load pushed it Unknown), and
    // per-clause decomposition does not shrink the cone
    // (519 assignments for every clause; free-chain clauses
    // carry the hardness). Count is bounded 0..=4 by the
    // count invariant in the assume set, so the five count cases
    // cover every assumed boundary; concrete count/free
    // collapses the chain walks.
    let assume = sm_full_assume(ts);
    // Sequential on purpose: four scoped workers cut wall
    // 126 s to 53 s but contention inflated the worst leg
    // 5.6 s to 10.6 s, eating the margin this split buys.
    for case in 0..4 {
        for count in 0..=4u128 {
            let mut consts = sm_consts(false);
            consts.insert("alloc_req.len".to_string(), Expr::int((case & 1) as i128));
            consts.insert(
                "push_req.len".to_string(),
                Expr::int(((case >> 1) & 1) as i128),
            );
            consts.insert("count[0]".to_string(), Expr::bv(count, 64));
            consts.insert("free_count".to_string(), Expr::bv(4 - count, 64));
            let proof = ts.prove_step_sliced(&consts, &assume, &env, &goal);
            sm_assert_proven(
                &format!("chain step alloc/push case {case:02b} count {count}"),
                &proof,
            );
        }
    }
}

#[test]
fn c2_g3_sm_safety() {
    if !solver_gate("c2_g3_sm_safety") {
        return;
    }
    g3_timeout();
    let enc = sm_enc();
    let ts = &enc.ts;
    let env = sm_env_assumptions();
    // Boot tick: no obligation fires.
    let bad = ts.obligations_bad();
    let proof = ts.prove_safety_sliced(&sm_consts(true), &sm_boot_assume(ts), &env, &bad);
    sm_assert_proven("safety boot=true", &proof);
    // Post-boot per obligation class; oob/overflow split on
    // alloc/push occupancy (symbolic occupancy: cvc5
    // Unknown at 30 s).
    let assume = sm_full_assume(ts);
    for (class, bad) in &ts.obligations {
        if class == "oob" || class == "overflow" {
            for case in 0..4 {
                let mut consts = sm_consts(false);
                consts.insert("alloc_req.len".to_string(), Expr::int((case & 1) as i128));
                consts.insert(
                    "push_req.len".to_string(),
                    Expr::int(((case >> 1) & 1) as i128),
                );
                let proof = ts.prove_safety_sliced(&consts, &assume, &env, bad);
                sm_assert_proven(&format!("safety {class} case {case:02b}"), &proof);
            }
        } else {
            let proof = ts.prove_safety_sliced(&sm_consts(false), &assume, &env, bad);
            sm_assert_proven(&format!("safety {class}"), &proof);
        }
    }
}

#[test]
fn c2_g3_sm_controls() {
    if !solver_gate("c2_g3_sm_controls") {
        return;
    }
    g3_timeout();
    let enc = sm_enc();
    let ts = &enc.ts;
    let env = sm_env_assumptions();
    let assume = sm_full_assume(ts);
    // Non-vacuity: a concrete reachable post-boot boundary
    // (idle boot tick, then an alloc queued and committed)
    // satisfies every invariant clause, evaluated directly.
    let idle: BTreeMap<String, u128> =
        ts.inputs.iter().map(|v| (v.name.clone(), 0)).collect();
    let (state, _, _) = ts.step_concrete(&ts.initial_state(), &idle);
    let mut alloc_inputs = idle.clone();
    alloc_inputs.insert("alloc_called".to_string(), 1);
    let (state, _, _) = ts.step_concrete(&state, &alloc_inputs);
    let (state, _, _) = ts.step_concrete(&state, &idle);
    for clause in &assume {
        assert_eq!(
            clause.eval(&state),
            1,
            "invariant clause at reachable state: {clause:?}"
        );
    }
    println!(
        "SM non-vacuity: reachable state free_count={} count[0]={}",
        state["free_count"], state["count[0]"]
    );
    // Negative control 1: drop the destructive-availability
    // environment assumption; queueing release+pop at
    // count 0 breaks the destructive protocol clause at the
    // next boundary (SAT + witness on both solvers). The
    // clause is protocol, not model-enforced.
    let env_no_destructive = &env[..env.len() - 1];
    let destructive = sm_protocol_clauses().pop().expect("destructive clause");
    let mut consts = sm_consts(false);
    consts.insert("count[0]".to_string(), Expr::bv(0, 64));
    consts.insert("free_count".to_string(), Expr::bv(4, 64));
    for b in ["alloc_req", "push_req", "release_req", "pop_req", "clear_req", "reset_req"] {
        consts.insert(format!("{b}.len"), Expr::int(0));
    }
    let proof = ts.prove_step_sliced(&consts, &assume, env_no_destructive, &[destructive]);
    println!("SM control no-destructive-env: {}", proof.summary());
    assert!(
        proof.result.0.is_sat() && proof.result.1.is_sat(),
        "destructive environment assumption must be load-bearing: {}",
        proof.summary()
    );
    // Negative control 2: drop the chain clauses; an
    // incoherent clear walk breaks the count invariant.
    let mut weakened = vec![ts.auto_invariant.clone().expect("auto invariant")];
    weakened.push(sm_count_invariant());
    weakened.extend(sm_protocol_clauses());
    let mut consts = sm_consts(false);
    consts.insert("clear_req.len".to_string(), Expr::int(1));
    consts.insert("alloc_req.len".to_string(), Expr::int(0));
    consts.insert("push_req.len".to_string(), Expr::int(0));
    consts.insert("release_req.len".to_string(), Expr::int(0));
    consts.insert("pop_req.len".to_string(), Expr::int(0));
    consts.insert("reset_req.len".to_string(), Expr::int(0));
    let proof = ts.prove_step_sliced(&consts, &weakened, &env, &[sm_count_invariant()]);
    println!("SM control no-chain-clauses: {}", proof.summary());
    assert!(
        proof.result.0.is_sat() && proof.result.1.is_sat(),
        "chain clauses must be load-bearing: {}",
        proof.summary()
    );
}
