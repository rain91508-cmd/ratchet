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
