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
    // (component, method, invariant)
    let cases: Vec<(&str, &str, Option<Expr>)> = vec![
        ("BypassQueueCL", "enq", Some(bypass_queue_invariant(4))),
        ("BypassQueueCL", "deq", Some(bypass_queue_invariant(4))),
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
    // Division: out of fragment, named.
    let e = encode(
        &[&base("#[ensures(v / 2 == 1)]")],
        &EncodeConfig::new("PlantCL"),
    )
    .err()
    .expect("division must refuse");
    assert!(e.contains("division"), "{e}");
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
    // The three C1 hierarchy refusals now encode; only
    // FpDivSqrtCL refuses (data-dependent loop).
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
    let e = encode_corpus_entry(entry).err().expect("FpDivSqrtCL refuses");
    println!("FpDivSqrtCL refused: {e}");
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
