//! Tier 2 gates: totality class + axiom surface.
//!
//! - `#[never_panics]` on callee/once/commit actions: no
//!   fault (div-zero, overflow, slot/batch lifecycle,
//!   readiness/call fault, assert, and every other
//!   obligation class the action raises, including inlined
//!   helpers and bound callees) under requires + invariant,
//!   discharged as a contract verdict leg over the
//!   per-action fault attribution. The action's own call
//!   legality is excluded from the query, so readiness is
//!   proved, not assumed.
//! - `#[total]` = never_panics + bounded-loop census.
//!   Loops bounded by construction only (proven counter
//!   bound, concrete unroll/break, const for-range, fixed
//!   iterator cap); an unbounded/data-dependent loop in a
//!   bare-total body refuses by name.
//! - `#[total(variant = <expr>)]` = termination variant:
//!   per-iteration decrease + bounded-below obligation
//!   for data-dependent loops, discharged pair-required
//!   alongside the loop-bound obligation (helper form
//!   marks loops only).
//! - `#[axiom]` / `#[axiom(name = "...")]` on a callee
//!   contract: ensures assumed without discharge, opt-in
//!   only, default off. Every verdict depending on an
//!   axiom lists it (summary `axioms [...]` is
//!   unconditional); `proven()` is false under an axiom.
//!   Non-vacuity legs still run; the ensures leg is named
//!   not-run. Corpus use: none -- demonstration is a
//!   blackbox/FFI-shaped fixture only, and no corpus
//!   verdict gains an axiom dependency (asserted by scan).
//! - Composition: a caller may assume a callee's
//!   never_panics only conditional on its requires (arg
//!   part discharged at the site, state part named
//!   residue), same projection discipline as ensures.

use ratchet::{bind, Caller, Sim};
use ratchet_formal::contract::{
    caller_discharge_proof, contract_at_site, discharge_contract,
    discharge_contract_with_sites, leg_sat, leg_summary, leg_unsat, Contract,
};
use ratchet_formal::corpus::*;
use ratchet_formal::{encode, solver_gate, EncodeConfig, Expr, Sort};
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

#[test]
fn totality_corpus_queue_callees_discharge() {
    if !solver_gate("totality_corpus_queue_callees_discharge") {
        return;
    }
    let bypass_inv = bypass_queue_totality_invariant(4);
    let cases: Vec<(&str, &str, Option<Expr>, bool)> = vec![
        ("BypassQueueCL", "enq", Some(bypass_inv.clone()), true),
        ("BypassQueueCL", "deq", Some(bypass_inv), true),
        ("PipeValidCL", "enq", None, true),
        ("PipeValidCL", "deq", None, true),
        ("PipeReadyCL", "enq", None, false),
        ("PipeReadyCL", "deq", None, false),
        (
            "CcFifoCL",
            "enq",
            Some(Expr::ule(Expr::bv_var("count", 32), Expr::bv(4, 32))),
            true,
        ),
    ];
    for (comp, method, inv, total) in cases {
        let enc = corpus_enc(comp);
        let contract = contract_of(&enc, method).clone();
        assert!(contract.never_panics, "{comp}.{method} marked never_panics");
        assert_eq!(contract.total, total, "{comp}.{method} total marker");
        assert!(contract.axiom.is_none(), "{comp}.{method} no axiom");
        let proof = discharge_contract(&enc, &contract, inv.as_ref())
            .unwrap_or_else(|e| panic!("{comp}.{method}: {e}"));
        println!("{comp}.{method}: {} :: {}", proof.verdict(), proof.summary());
        assert!(proof.proven(), "{comp}.{method}: {}", proof.summary());
        assert!(proof.non_vacuous(), "{comp}.{method}: {}", proof.summary());
        assert!(
            proof.never_panics_proven(),
            "{comp}.{method} never-panics leg: {}",
            proof.summary()
        );
        assert!(proof.axioms_used.is_empty());
        assert!(
            proof.summary().contains("axioms []"),
            "axiom listing unconditional: {}",
            proof.summary()
        );
        if total {
            assert!(
                proof.summary().contains("total loops [none]"),
                "{comp}.{method} loop census: {}",
                proof.summary()
            );
        }
    }
}

/// IncrStage overflow shape as a negative-control fixture:
/// the once action is marked #[never_panics] here (the
/// corpus IncrStage deliberately is not), and the class
/// must FAIL with a witness -- proving it has teeth.
const INCR_SHAPE: &str = "
use ratchet::{cl_component, cl_impl, Caller, Next, Pending};
#[cl_component(synth)]
pub struct IncrShapeCL {
    #[state] pub val: u64,
    #[pending] pub req: Pending<u64>,
    #[pending(vis = bypass)] pub out: Pending<u64>,
    #[next] pub val_next: Next<u64>,
    #[caller] pub send: Caller<u64, ()>,
}
#[cl_impl] impl IncrShapeCL {
    #[callee(vis = bypass)]
    pub fn recv_req(&mut self, msg: u64) { self.req.set(msg); }
    #[once]
    #[never_panics]
    pub fn up_process(&mut self) {
        if self.req.valid() && !self.out.valid() {
            let v = self.req.consume() + 1;
            self.out.set(v);
            self.val_next.set(v);
        }
    }
    #[once]
    pub fn up_send(&mut self) {
        if self.out.valid() && self.send.try_call(self.out.peek()).is_some() {
            self.out.consume();
        }
    }
}";

#[test]
fn totality_incr_overflow_negative_control() {
    // The corpus component is not marked: the fault is not
    // hidden behind a marker.
    let stage = corpus_enc("IncrStage");
    assert!(
        stage
            .contracts
            .iter()
            .all(|c| !c.never_panics && !c.total && c.axiom.is_none()),
        "corpus IncrStage carries no totality/axiom marker"
    );
    if !solver_gate("totality_incr_overflow_negative_control") {
        return;
    }
    let enc = encode(&[INCR_SHAPE], &EncodeConfig::new("IncrShapeCL"))
        .expect("encode IncrShapeCL");
    let contract = contract_of(&enc, "up_process").clone();
    assert_eq!(contract.kind, "once");
    assert!(!contract.has_contract_predicate);
    // Boundary lifecycle: consumed slots are cleared at
    // COMMIT, so the only fault left is the +1 overflow.
    let inv = Expr::and(vec![
        Expr::bool_var("req.consumed").not(),
        Expr::bool_var("out.consumed").not(),
    ]);
    let proof = discharge_contract(&enc, &contract, Some(&inv))
        .expect("discharge up_process never_panics");
    println!("IncrShapeCL.up_process: {} :: {}", proof.verdict(), proof.summary());
    assert!(!proof.proven(), "overflow shape must FAIL never_panics");
    assert!(!proof.never_panics_proven());
    assert_eq!(proof.never_panics_legs.len(), 1);
    let leg = &proof.never_panics_legs[0].1;
    assert!(
        leg_sat(leg),
        "never_panics leg SAT both solvers: {}",
        leg_summary(leg)
    );
    assert!(
        proof.never_panics_legs[0].0.contains("overflow"),
        "fault classes named: {}",
        proof.never_panics_legs[0].0
    );
    // Witness re-drive: the solver model at cycle 0,
    // re-evaluated concretely through the encoding, must
    // violate the overflow obligation in up_process.
    let model = leg.0.model().expect("SAT model").clone();
    let mut state: BTreeMap<String, u128> = BTreeMap::new();
    for v in &enc.ts.state {
        state.insert(
            v.name.clone(),
            model.get(&format!("{}@0", v.name)).copied().unwrap_or(0),
        );
    }
    let mut inputs: BTreeMap<String, u128> = BTreeMap::new();
    for v in &enc.ts.inputs {
        inputs.insert(
            v.name.clone(),
            model.get(&format!("{}@0", v.name)).copied().unwrap_or(0),
        );
    }
    let (_env, _next, _outs, _legal, violated) = enc.ts.eval_tick(&state, &inputs);
    println!(
        "witness re-drive: req.payload={:?} violated={violated:?}",
        state.get("req.payload")
    );
    assert!(
        violated.iter().any(|c| c == "overflow"),
        "witness must re-drive to an overflow violation: {violated:?}"
    );
    assert_eq!(
        state.get("req.payload").copied(),
        Some(u64::MAX as u128),
        "overflow witness payload is u64::MAX"
    );
    // Simulator re-drive at the witness value: the corpus
    // IncrStage genuinely panics on MAX + 1 in debug
    // arithmetic (the fault the class caught).
    use ratchet_stdlib::{IncrStage, SinkCL};
    let result = std::panic::catch_unwind(|| {
        let mut sim = Sim::new();
        let stage = sim.add(IncrStage::construct());
        let sink = sim.add(SinkCL::construct());
        bind(&mut stage.borrow_mut().send, &sink, SinkCL::recv_ref());
        let mut prod = Caller::unbound();
        bind(&mut prod, &stage, IncrStage::recv_req_ref());
        sim.declare_external(&prod);
        sim.elaborate().expect("elaborate");
        sim.tick_with(|| {
            let _ = prod.try_call(u64::MAX);
        });
        sim.tick();
    });
    let payload = result.expect_err("simulator must panic on u64::MAX + 1");
    let msg = payload
        .downcast_ref::<&str>()
        .map(|s| s.to_string())
        .or_else(|| payload.downcast_ref::<String>().cloned())
        .unwrap_or_default();
    assert!(
        msg.contains("overflow"),
        "panic is the witnessed overflow, not an elaborate error: {msg}"
    );
    println!("witness simulator re-drive: IncrStage panics on u64::MAX + 1 as witnessed");
}

#[test]
fn totality_planted_faults_and_signed_underflow() {
    if !solver_gate("totality_planted_faults_and_signed_underflow") {
        return;
    }
    // Planted assert + div-zero under a weak requires:
    // never_panics FAILs; under the guarding requires it
    // discharges. Signed underflow (i64::MIN - 1) is the
    // regression shape for the overflow lower bound: the
    // obligation must fire below MIN, not only above MAX.
    let src = "
use ratchet::{cl_component, cl_impl, Pending};
#[cl_component(synth)]
pub struct PlantCL {
    #[state] pub x: i64,
    #[pending] pub req: Pending<u64>,
    #[pending] pub req2: Pending<u64>,
}
#[cl_impl] impl PlantCL {
    #[callee]
    #[never_panics]
    #[requires(true)]
    #[ensures(ok)]
    pub fn go(&mut self, msg: u64) {
        assert!(msg < 10);
        self.req.set(100 / msg);
    }
    #[callee]
    #[never_panics]
    #[requires(msg > 0 && msg < 10)]
    #[ensures(ok)]
    pub fn go_guarded(&mut self, msg: u64) {
        assert!(msg < 10);
        self.req2.set(100 / msg);
    }
    #[callee]
    #[never_panics]
    #[requires(true)]
    #[ensures(ok)]
    pub fn dec(&mut self) {
        self.x = self.x - 1;
    }
}";
    let enc = encode(&[src], &EncodeConfig::new("PlantCL")).expect("encode PlantCL");
    let go = contract_of(&enc, "go").clone();
    let proof = discharge_contract(&enc, &go, None).expect("discharge go");
    println!("PlantCL.go: {} :: {}", proof.verdict(), proof.summary());
    assert!(!proof.never_panics_proven(), "planted faults must FAIL");
    assert!(leg_sat(&proof.never_panics_legs[0].1));
    for class in ["assert", "div-zero"] {
        assert!(
            proof.never_panics_legs[0].0.contains(class),
            "fault class {class} named: {}",
            proof.never_panics_legs[0].0
        );
    }
    let guarded = contract_of(&enc, "go_guarded").clone();
    let proof = discharge_contract(&enc, &guarded, None).expect("discharge go_guarded");
    println!("PlantCL.go_guarded: {} :: {}", proof.verdict(), proof.summary());
    assert!(proof.proven() && proof.never_panics_proven(), "{}", proof.summary());
    let dec = contract_of(&enc, "dec").clone();
    let proof = discharge_contract(&enc, &dec, None).expect("discharge dec");
    println!("PlantCL.dec: {} :: {}", proof.verdict(), proof.summary());
    assert!(
        !proof.never_panics_proven() && leg_sat(&proof.never_panics_legs[0].1),
        "signed underflow below i64::MIN must FAIL never_panics: {}",
        proof.summary()
    );
    let model = proof.never_panics_legs[0].1 .0.model().expect("SAT model");
    assert_eq!(
        model.get("x@0").copied(),
        Some(i64::MIN as u64 as u128),
        "underflow witness x = i64::MIN: {model:?}"
    );
}

const LOOP_FIXTURE: &str = "
use ratchet::{cl_component, cl_impl, Pending};
#[cl_component(synth)]
pub struct LoopCL {
    #[state] pub acc: u64,
    #[pending] pub req: Pending<u64>,
}
#[cl_impl] impl LoopCL {
    #[callee]
    #[total]
    #[requires(true)]
    #[ensures(ok)]
    pub fn go(&mut self, msg: u64) {
        let mut s = msg;
        for i in 0..4u64 {
            s = s.wrapping_add(i);
        }
        let mut k = 0u32;
        while k < 3 {
            s = s.wrapping_add(k as u64);
            k += 1;
        }
        self.acc = s;
        self.req.set(s);
    }
    #[commit]
    #[total]
    pub fn up(&mut self) {
        let mut s = self.acc;
        for i in 0..2u64 {
            s = s.wrapping_add(i);
        }
        self.acc = s;
    }
}";

#[test]
fn totality_bounded_loop_census_discharge() {
    if !solver_gate("totality_bounded_loop_census_discharge") {
        return;
    }
    let enc = encode(&[LOOP_FIXTURE], &EncodeConfig::new("LoopCL"))
        .expect("encode LoopCL");
    for method in ["go", "up"] {
        let contract = contract_of(&enc, method).clone();
        assert!(contract.total && contract.never_panics);
        let proof = discharge_contract(&enc, &contract, None)
            .unwrap_or_else(|e| panic!("LoopCL.{method}: {e}"));
        println!("LoopCL.{method}: {} :: {}", proof.verdict(), proof.summary());
        assert!(proof.proven(), "LoopCL.{method}: {}", proof.summary());
        assert!(proof.non_vacuous(), "LoopCL.{method}: {}", proof.summary());
        assert!(
            proof.loop_census.iter().all(|l| l.starts_with("bounded:")),
            "census all bounded: {:?}",
            proof.loop_census
        );
        assert!(
            proof.loop_census.iter().any(|l| l.contains("for range")),
            "for-range census entry: {:?}",
            proof.loop_census
        );
    }
    let go = contract_of(&enc, "go").clone();
    let proof = discharge_contract(&enc, &go, None).expect("discharge go");
    assert!(
        proof
            .loop_census
            .iter()
            .any(|l| l.contains("proven counter bound")),
        "while counter census entry: {:?}",
        proof.loop_census
    );
}

#[test]
fn totality_unbounded_loop_refusals() {
    // Data-dependent while in a #[total] body: named
    // refusal, explicitly not a termination prover.
    let src = "
use ratchet::{cl_component, cl_impl, Pending};
#[cl_component(synth)]
pub struct DrainCL {
    #[state] pub x: u64,
    #[pending] pub req: Pending<u64>,
}
#[cl_impl] impl DrainCL {
    #[once]
    #[total]
    pub fn drain(&mut self) {
        while self.x > 0 {
            self.x = self.x - 1;
        }
    }
}";
    let e = encode(&[src], &EncodeConfig::new("DrainCL"))
        .err()
        .expect("total data-dependent loop must refuse");
    println!("total refusal: {e}");
    assert!(e.contains("#[total]"), "{e}");
    assert!(e.contains("data-dependent"), "{e}");
    assert!(e.contains("#[total(variant = <expr>)]"), "{e}");

    // Same data-dependent while without #[total]: bounded
    // unroll (64 symbolic iterations) + named loop-bound
    // fault-on-exceed obligation, mirroring the auto-synth
    // bounded-unroll rung. The obligation is real: x > 64
    // exceeds the unroll, so it is SAT under the
    // auto-invariant (never assumed, never truncated).
    let src_plain = src.replace("#[total]\n    ", "");
    let enc = encode(&[&src_plain], &EncodeConfig::new("DrainCL"))
        .expect("unmarked data-dependent while encodes bounded-unroll");
    assert!(
        enc.ts.shapes.iter().any(|s| s == "data-loop-bound-obligation"),
        "shapes {:?}",
        enc.ts.shapes
    );
    assert!(
        enc.ts.obligation_classes().iter().any(|c| c == "loop-bound"),
        "loop-bound obligation recorded: {:?}",
        enc.ts.obligation_classes()
    );
    if solver_gate("totality_unbounded_loop_refusals") {
        use ratchet_formal::smt::Expr;
        let inv = enc.ts.auto_invariant.clone().unwrap_or(Expr::Bool(true));
        let bad = enc.ts.obligations.iter().find(|(c, _)| c == "loop-bound").unwrap().1.clone();
        let proof = enc.ts.prove_safety(&inv, &bad);
        println!("DrainCL loop-bound exceed witness: {}", proof.summary());
        assert!(
            proof.safety.0.is_sat() && proof.safety.1.is_sat(),
            "exceed obligation must be SAT both engines: {}",
            proof.summary()
        );
    }

    // Unproven counter bound (limit is an argument): the
    // loop-bound obligation form encodes without #[total],
    // but #[total] refuses it by name -- bounded by
    // construction only.
    let src = "
use ratchet::{cl_component, cl_impl, Pending};
#[cl_component(synth)]
pub struct CountCL {
    #[state] pub acc: u64,
    #[pending] pub req: Pending<u64>,
}
#[cl_impl] impl CountCL {
    #[callee]
    #[total]
    #[requires(true)]
    #[ensures(ok)]
    pub fn go(&mut self, msg: u64) {
        let mut k = 0u64;
        while k < msg {
            k += 1;
        }
        self.acc = k;
        self.req.set(k);
    }
}";
    let e = encode(&[src], &EncodeConfig::new("CountCL"))
        .err()
        .expect("total unproven counter bound must refuse");
    println!("total refusal: {e}");
    assert!(e.contains("#[total]") && e.contains("unproven counter bound"), "{e}");
    // Same body without #[total] encodes, carrying the
    // loop-bound obligation (never assumed).
    let src_plain = src.replace("#[total]\n    ", "");
    let enc = encode(&[&src_plain], &EncodeConfig::new("CountCL"))
        .expect("unmarked unproven counter loop encodes");
    assert!(
        enc.ts.obligation_classes().iter().any(|c| c == "loop-bound"),
        "loop-bound obligation recorded: {:?}",
        enc.ts.obligation_classes()
    );

    // FpDivSqrtCL exemplar shape: marking its engine once
    // #[total] refuses by name on the data-dependent
    // normalization loop inside the inlined helper.
    let sources = stdlib_sources("fp_divsqrt");
    let marked = sources[0].replace(
        "#[once]\n    pub fn up_engine",
        "#[once]\n    #[total]\n    pub fn up_engine",
    );
    assert_ne!(marked, sources[0], "total marker inserted");
    let mut marked_sources: Vec<&str> = vec![&marked];
    marked_sources.extend_from_slice(&sources[1..]);
    let e = encode(&marked_sources, &corpus_config("FpDivSqrtCL"))
        .err()
        .expect("total FpDivSqrtCL shape must refuse");
    println!("total refusal (FpDivSqrtCL shape): {e}");
    assert!(e.contains("#[total]"), "{e}");
    assert!(e.contains("data-dependent"), "{e}");
}

/// Blackbox/FFI-shaped axiom fixture: the callee body is a
/// stub returning 0; the ensures (ret == msg) is false of
/// the body and is assumed only because #[axiom] says so.
/// This is the sole axiom demonstration; the corpus has
/// none (scan-asserted below).
const AXIOM_CALLEE: &str = "
use ratchet::{cl_component, cl_impl, Pending};
#[cl_component(synth)]
pub struct FfiFixtureCL {
    #[pending] pub req: Pending<u64>,
}
#[cl_impl] impl FfiFixtureCL {
    #[callee]
    #[axiom(name = \"ffi_fixture_recv_echo\")]
    #[never_panics]
    #[requires(msg < 100)]
    #[ensures(ok && ret == msg)]
    pub fn recv(&mut self, msg: u64) -> u64 {
        self.req.set(msg);
        0
    }
    #[commit] pub fn up(&mut self) {
        if self.req.valid() { self.req.consume(); }
    }
}";

const AXIOM_CALLER: &str = "
use ratchet::{cl_component, cl_impl, Caller, Pending};
#[cl_component(synth)]
pub struct FfiCallerCL {
    #[pending] pub done: Pending<u64>,
    #[caller] pub send: Caller<u64, u64>,
}
#[cl_impl] impl FfiCallerCL {
    #[once]
    #[total]
    pub fn go(&mut self) {
        let r = self.send.call(42);
        assert!(r == 42);
        self.done.set(r);
    }
    #[commit] pub fn up(&mut self) {
        if self.done.valid() { self.done.consume(); }
    }
}";

#[test]
fn axiom_fixture_assumed_listed_and_composed() {
    if !solver_gate("axiom_fixture_assumed_listed_and_composed") {
        return;
    }
    let callee = encode(&[AXIOM_CALLEE], &EncodeConfig::new("FfiFixtureCL"))
        .expect("encode FfiFixtureCL");
    let contract = contract_of(&callee, "recv").clone();
    assert_eq!(contract.axiom.as_deref(), Some("ffi_fixture_recv_echo"));
    let proof = discharge_contract(&callee, &contract, None).expect("discharge recv");
    println!("FfiFixtureCL.recv: {} :: {}", proof.verdict(), proof.summary());
    // Ensures assumed, never proven; the proven part
    // (never_panics on the same method) still discharges.
    assert!(proof.ensures_assumed);
    assert!(proof.ensures_legs.is_empty());
    assert!(!proof.proven(), "axiom verdict is not proven");
    assert!(!proof.ensures_proven());
    assert!(proof.never_panics_proven(), "{}", proof.summary());
    assert_eq!(proof.axioms_used, vec!["ffi_fixture_recv_echo".to_string()]);
    assert!(
        proof.summary().contains("axioms [ffi_fixture_recv_echo]"),
        "axiom listing in summary: {}",
        proof.summary()
    );
    assert!(
        proof.verdict().contains("assumed (axiom [ffi_fixture_recv_echo]"),
        "verdict names assumption: {}",
        proof.verdict()
    );
    assert!(
        proof.not_run.iter().any(|n| n.contains("ensures: assumed under axiom")),
        "ensures leg named not-run: {:?}",
        proof.not_run
    );
    // Non-vacuity legs still run where meaningful.
    assert!(proof.non_vacuous(), "cover/nontrivial run: {}", proof.summary());
    assert!(leg_sat(&proof.cover) && leg_sat(&proof.requires_violable));

    // Axiom + proven contract on the same method: both
    // listed at the site, proven part still discharged.
    let proven_contract = Contract::new(
        "FfiFixtureCL",
        "recv",
        Expr::ult(
            Expr::bv_var("arg:msg", 64),
            Expr::bv(100, 64),
        ),
        Expr::bool_var("ok"),
    )
    .never_panics();
    // Shape-match the combinator contract to the site.
    let mut proven_contract = proven_contract;
    proven_contract.arg_shape = contract.arg_shape.clone();
    proven_contract.ret_shape = contract.ret_shape.clone();
    let proof = discharge_contract(&callee, &proven_contract, None)
        .expect("discharge proven recv contract");
    println!(
        "FfiFixtureCL.recv (proven contract): {} :: {}",
        proof.verdict(),
        proof.summary()
    );
    assert!(proof.proven() && proof.ensures_proven(), "{}", proof.summary());
    assert!(proof.summary().contains("axioms []"), "{}", proof.summary());

    // Caller side: call-fault + assert fault discharge
    // only under the axiom ensures; every dependent
    // verdict lists the axiom.
    let caller = encode(&[AXIOM_CALLER], &EncodeConfig::new("FfiCallerCL"))
        .expect("encode FfiCallerCL");
    let go = contract_of(&caller, "go").clone();
    let site = caller
        .caller_sites
        .iter()
        .find(|s| s.field == "send")
        .expect("send site recorded")
        .clone();
    // Without any site contract: SAT (call may not be
    // ready; return is environment).
    let proof = discharge_contract(&caller, &go, None).expect("discharge go bare");
    println!("FfiCallerCL.go bare: {} :: {}", proof.verdict(), proof.summary());
    assert!(!proof.never_panics_proven() && leg_sat(&proof.never_panics_legs[0].1));
    assert!(
        proof.never_panics_legs[0].0.contains("call-fault"),
        "call-fault class named: {}",
        proof.never_panics_legs[0].0
    );
    // Proven contract only (ensures ok): call-fault
    // discharges, assert ret == 42 still SAT, no axiom.
    let proven_site = contract_at_site(&site, &proven_contract).expect("proven at site");
    assert!(proven_site.axioms_used.is_empty());
    assert_eq!(
        proven_site.never_panics_assumed.as_deref(),
        Some("FfiFixtureCL.recv")
    );
    assert!(proven_site.requires_residue.is_empty());
    let proof = discharge_contract_with_sites(&caller, &go, None, &[proven_site])
        .expect("discharge go under proven contract");
    println!(
        "FfiCallerCL.go proven-site: {} :: {}",
        proof.verdict(),
        proof.summary()
    );
    assert!(!proof.never_panics_proven(), "assert still reachable");
    assert!(proof.axioms_used.is_empty());
    // Axiom contract: discharges, verdict lists the axiom
    // and is not proven.
    let axiom_site = contract_at_site(&site, &contract).expect("axiom at site");
    assert_eq!(axiom_site.axioms_used, vec!["ffi_fixture_recv_echo".to_string()]);
    let proof = discharge_contract_with_sites(&caller, &go, None, std::slice::from_ref(&axiom_site))
        .expect("discharge go under axiom");
    println!(
        "FfiCallerCL.go axiom-site: {} :: {}",
        proof.verdict(),
        proof.summary()
    );
    assert!(proof.never_panics_proven(), "{}", proof.summary());
    assert!(!proof.proven(), "axiom-dependent verdict is not proven");
    assert_eq!(proof.axioms_used, vec!["ffi_fixture_recv_echo".to_string()]);
    assert!(
        proof.summary().contains("axioms [ffi_fixture_recv_echo]"),
        "removing the listing must fail this test: {}",
        proof.summary()
    );
    // Both contracts at the site: both listed.
    let proven_site = contract_at_site(&site, &proven_contract).expect("proven at site");
    let proof = discharge_contract_with_sites(&caller, &go, None, &[proven_site, axiom_site])
        .expect("discharge go under both");
    println!(
        "FfiCallerCL.go both-sites: {} :: {}",
        proof.verdict(),
        proof.summary()
    );
    assert!(proof.never_panics_proven());
    assert_eq!(proof.contracts_used, vec!["FfiFixtureCL.recv".to_string()]);
    assert_eq!(proof.axioms_used, vec!["ffi_fixture_recv_echo".to_string()]);

    // CallerProof listing discipline on the same site.
    let axiom_site = contract_at_site(&site, &contract).expect("axiom at site");
    let bare = caller_discharge_proof(&caller, None, &[]);
    println!("caller bare: {} :: {}", bare.verdict(), bare.summary());
    assert!(leg_sat(&bare.leg) && bare.axioms_used.is_empty());
    assert!(bare.summary().contains("axioms []"), "{}", bare.summary());
    // Boundary invariant: commit consumed and cleared
    //  last tick, so it is invalid at tick start
    // (set on a consumed-but-valid slot would fault).
    let done_inv = Expr::bool_var("done.valid").not();
    let assumed = caller_discharge_proof(&caller, Some(&done_inv), &[axiom_site]);
    println!("caller axiom: {} :: {}", assumed.verdict(), assumed.summary());
    if leg_sat(&assumed.leg) {
        let model = assumed.leg.0.model().expect("model").clone();
        let mut state: BTreeMap<String, u128> = BTreeMap::new();
        for v in &caller.ts.state {
            state.insert(v.name.clone(), model.get(&format!("{}@0", v.name)).copied().unwrap_or(0));
        }
        let mut inputs: BTreeMap<String, u128> = BTreeMap::new();
        for v in &caller.ts.inputs {
            inputs.insert(v.name.clone(), model.get(&format!("{}@0", v.name)).copied().unwrap_or(0));
        }
        let (_e, _n, _o, _l, violated) = caller.ts.eval_tick(&state, &inputs);
        println!("caller axiom SAT model={model:?} violated={violated:?}");
    }
    assert!(leg_unsat(&assumed.leg), "{}", assumed.summary());
    assert!(!assumed.proven(), "axiom caller verdict is not proven");
    assert!(
        assumed.summary().contains("axioms [ffi_fixture_recv_echo]"),
        "caller axiom listing: {}",
        assumed.summary()
    );
    assert!(
        assumed
            .summary()
            .contains("never-panics-assumed [FfiFixtureCL.recv]"),
        "never-panics assumption listed: {}",
        assumed.summary()
    );
}

#[test]
fn totality_composition_residue_named() {
    if !solver_gate("totality_composition_residue_named") {
        return;
    }
    // Corpus pair IncrStage.send -> BypassQueueCL.enq
    // (now #[total]): the caller may assume never_panics
    // only conditional on the callee-state requires,
    // which stays named residue; IncrStage's own overflow
    // remains genuinely reachable in the caller verdict.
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
        sc.never_panics_assumed.as_deref(),
        Some("BypassQueueCL.enq")
    );
    assert_eq!(sc.requires_residue.len(), 1, "{:?}", sc.requires_residue);
    let proof = caller_discharge_proof(&stage, None, &[sc]);
    println!("IncrStage caller: {} :: {}", proof.verdict(), proof.summary());
    assert!(leg_sat(&proof.leg), "overflow genuine: {}", proof.summary());
    assert!(proof.axioms_used.is_empty());
    assert!(
        proof
            .summary()
            .contains("never-panics-assumed [BypassQueueCL.enq]"),
        "{}",
        proof.summary()
    );
    assert!(proof.summary().contains("residue ["), "{}", proof.summary());
    assert!(proof.summary().contains("axioms []"), "{}", proof.summary());
}

#[test]
fn totality_axiom_surface_refusals() {
    let base = |attr: &str, kind: &str| {
        format!(
            "use ratchet::{{cl_component, cl_impl, Pending}};
             #[cl_component(synth)]
             pub struct PlantCL {{ #[state] pub x: u8, #[pending] pub req: Pending<u8> }}
             #[cl_impl] impl PlantCL {{
                 #[{kind}] {attr} pub fn go(&mut self, v: u8) {{ self.req.set(v); }}
             }}"
        )
    };
    let refuse = |src: &str, needle: &str| {
        let e = encode(&[src], &EncodeConfig::new("PlantCL"))
            .err()
            .unwrap_or_else(|| panic!("must refuse ({needle})"));
        println!("refusal: {e}");
        assert!(e.contains(needle), "{e} lacks {needle}");
        assert!(e.contains("named refusal"), "{e}");
    };
    // Axiom on a once action.
    refuse(
        &base("#[axiom] #[ensures(ok)]", "once"),
        "#[axiom] contracts apply to #[callee] methods only",
    );
    // Axiom without ensures: nothing to assume.
    refuse(
        &base("#[axiom]", "callee"),
        "#[axiom] needs an #[ensures]",
    );
    // Totality marker on a pure helper.
    let src = "use ratchet::{cl_component, cl_impl, Pending};
        #[cl_component(synth)]
        pub struct PlantCL { #[state] pub x: u8, #[pending] pub req: Pending<u8> }
        #[cl_impl] impl PlantCL {
            #[total] pub fn helper(&mut self, v: u8) { self.req.set(v); }
        }";
    refuse(src, "not pure helpers");
    // Marker arguments refuse.
    refuse(&base("#[total(3)]", "callee"), "#[total] takes no arguments");
    refuse(
        &base("#[never_panics(x)]", "callee"),
        "#[never_panics] takes no arguments",
    );
    // Duplicate marker.
    refuse(
        &base("#[total] #[total]", "callee"),
        "duplicate #[total]",
    );
    // Axiom name shape.
    refuse(
        &base("#[axiom(name = \"not a name!\")] #[ensures(ok)]", "callee"),
        "not a flat listing name",
    );
    refuse(
        &base("#[axiom(foo = 1)] #[ensures(ok)]", "callee"),
        "#[axiom] takes no argument or name",
    );
    // Default axiom name is <component>.<method>.
    let enc = encode(
        &[&base("#[axiom] #[ensures(ok)]", "callee")],
        &EncodeConfig::new("PlantCL"),
    )
    .expect("bare axiom encodes");
    assert_eq!(
        contract_of(&enc, "go").axiom.as_deref(),
        Some("PlantCL.go")
    );
    let _ = Sort::Bool;
}

#[test]
fn totality_corpus_encoding_diff_scope() {
    // Encoding diff scope over the 60-entry corpus:
    // totality markers appear exactly on the demonstration
    // queue callees and the hierarchy tops carrying them;
    // axiom markers appear nowhere in the corpus.
    let mut marked: Vec<String> = Vec::new();
    let mut encoded = 0usize;
    for entry in STDLIB_CORPUS {
        let enc = match encode_corpus_entry(entry) {
            Ok(enc) => enc,
            Err(_) => continue, // encode refusal, census-pinned elsewhere
        };
        encoded += 1;
        for c in &enc.contracts {
            assert!(
                c.axiom.is_none(),
                "{}.{}: corpus verdict must not gain an axiom dependency",
                c.component,
                c.method
            );
            if c.never_panics || c.total {
                if !marked.contains(&entry.name.to_string()) {
                    marked.push(entry.name.to_string());
                }
            }
        }
        // Shapes agree with markers.
        assert_eq!(
            enc.ts.shapes.iter().any(|s| s == "never-panics"),
            enc.contracts.iter().any(|c| c.never_panics),
            "{} never-panics shape",
            entry.name
        );
        assert!(
            !enc.ts.shapes.iter().any(|s| s == "axiom"),
            "{} axiom shape absent",
            entry.name
        );
    }
    assert_eq!(encoded, 60, "census 60/60 encode");
    marked.sort();
    assert_eq!(
        marked,
        vec![
            "BufferValidReadyCL".to_string(),
            "BypassQueueCL".to_string(),
            "CcFifoCL".to_string(),
            "PipeReadyCL".to_string(),
            "PipeValidCL".to_string(),
            "TopCL".to_string(),
            "TopPipelineCL".to_string(),
        ],
        "totality markers scoped to demonstration components + hierarchy tops"
    );
    println!("corpus totality diff scope: {marked:?} only; axioms nowhere");
}

/// Termination variant: `#[total(variant = <expr>)]` on an
/// action (or a pure/free helper, marking its loops only)
/// replaces the data-dependent-loop refusal with a
/// per-iteration decrease + bounded-below obligation
/// (`termination-variant`), discharged pair-required
/// alongside the bounded-unroll loop-bound obligation --
/// a variant never licenses silent truncation.
#[test]
fn totality_variant_decrease_bounded_and_mutations() {
    // Positive: variant + loop-bound both discharge.
    let src = "
use ratchet::{cl_component, cl_impl, Pending};
#[cl_component(synth)]
pub struct DrainVarCL {
    #[state] pub acc: u64,
    #[pending] pub req: Pending<u64>,
}
#[cl_impl] impl DrainVarCL {
    #[callee]
    #[total(variant = k)]
    #[requires(msg < 10)]
    #[ensures(ok)]
    pub fn go(&mut self, msg: u64) {
        let mut k = msg;
        while k > 0 {
            k -= 1;
        }
        self.acc = k;
        self.req.set(k);
    }
    #[commit] pub fn up(&mut self) {
        if self.req.valid() { self.req.consume(); }
    }
}";
    let enc = encode(&[src], &EncodeConfig::new("DrainVarCL"))
        .expect("variant total encodes");
    let contract = contract_of(&enc, "go");
    assert_eq!(contract.total_variant.as_deref(), Some("k"));
    assert!(
        enc.ts.shapes.iter().any(|s| s == "termination-variant"),
        "shapes {:?}",
        enc.ts.shapes
    );
    if solver_gate("totality_variant_decrease_bounded_and_mutations") {
        let proof = discharge_contract(&enc, contract, None)
            .expect("discharge variant total");
        println!("variant total: {} | {}", proof.verdict(), proof.summary());
        assert!(proof.variant_proven(), "{}", proof.summary());
        assert!(
            proof.variant_legs.iter().all(|(_, l)| leg_unsat(l)),
            "variant legs UNSAT pair-required (counter shape              may discharge syntactically): {}",
            proof.summary()
        );
        assert!(proof.proven(), "{}", proof.summary());
        assert!(
            proof.verdict().contains("variant `k`"),
            "{}",
            proof.verdict()
        );
        assert!(
            proof.loop_census.iter().any(|l| l.starts_with("variant:")),
            "census {:?}",
            proof.loop_census
        );
    }

    // Differential: decrease holds but the loop can exceed
    // the bounded unroll -- loop-bound SAT, not proven.
    let src = "
use ratchet::{cl_component, cl_impl, Pending};
#[cl_component(synth)]
pub struct DrainBigCL {
    #[state] pub x: u64,
    #[pending] pub req: Pending<u64>,
}
#[cl_impl] impl DrainBigCL {
    #[once]
    #[total(variant = self.x)]
    pub fn drain(&mut self) {
        while self.x > 0 {
            self.x = self.x - 1;
        }
    }
}";
    let enc = encode(&[src], &EncodeConfig::new("DrainBigCL"))
        .expect("variant drain encodes");
    if solver_gate("totality_variant_decrease_bounded_and_mutations") {
        let proof = discharge_contract(&enc, contract_of(&enc, "drain"), None)
            .expect("discharge variant drain");
        println!("variant drain exceed: {}", proof.summary());
        assert!(proof.variant_proven(), "{}", proof.summary());
        assert!(!proof.proven(), "loop-bound exceed must not prove");
        assert!(
            proof.never_panics_legs.iter().any(|(_, l)| leg_sat(l)),
            "loop-bound leg SAT: {}",
            proof.summary()
        );
    }

    // Mutations: non-decreasing variant and signed variant
    // crossing below zero both SAT pair-required.
    for (name, body, variant) in [
        (
            "GrowCL",
            "let mut k = msg; while k < 10 { k += 1; } self.acc = k; self.req.set(k);",
            "k",
        ),
        (
            "SkipCL",
            "let mut k = msg; while k > 0 { k -= 2; } self.acc = k as u64; self.req.set(k as u64);",
            "k",
        ),
    ] {
        let arg_ty = if name == "SkipCL" { "i64" } else { "u64" };
        let src = format!(
            "
use ratchet::{{cl_component, cl_impl, Pending}};
#[cl_component(synth)]
pub struct {name} {{
    #[state] pub acc: u64,
    #[pending] pub req: Pending<u64>,
}}
#[cl_impl] impl {name} {{
    #[callee]
    #[total(variant = {variant})]
    #[requires(msg < 10)]
    #[ensures(ok)]
    pub fn go(&mut self, msg: {arg_ty}) {{
        {body}
    }}
    #[commit] pub fn up(&mut self) {{
        if self.req.valid() {{ self.req.consume(); }}
    }}
}}"
        );
        let enc = encode(&[&src], &EncodeConfig::new(name))
            .unwrap_or_else(|e| panic!("{name} encodes: {e}"));
        if solver_gate("totality_variant_decrease_bounded_and_mutations") {
            let proof = discharge_contract(&enc, contract_of(&enc, "go"), None)
                .expect("discharge mutation");
            println!("{name} variant mutation: {}", proof.summary());
            assert!(!proof.variant_proven(), "{name}: {}", proof.summary());
            assert!(
                proof.variant_legs.iter().any(|(_, l)| leg_sat(l)),
                "{name} variant leg SAT both engines: {}",
                proof.summary()
            );
            assert!(!proof.proven());
        }
    }

    // Declared-but-unconsumed variant refuses at discharge;
    // non-integer variant refuses at encode; malformed
    // variant argument refuses by name.
    let src = "
use ratchet::{cl_component, cl_impl, Pending};
#[cl_component(synth)]
pub struct NoLoopCL {
    #[state] pub x: u64,
    #[pending] pub req: Pending<u64>,
}
#[cl_impl] impl NoLoopCL {
    #[once]
    #[total(variant = self.x)]
    pub fn go(&mut self) {
        self.x = self.x + 1;
    }
}";
    let enc = encode(&[src], &EncodeConfig::new("NoLoopCL"))
        .expect("unused variant encodes");
    let e = discharge_contract(&enc, contract_of(&enc, "go"), None)
        .err()
        .expect("unused variant must refuse");
    assert!(e.contains("no data-dependent loop consumed it"), "{e}");
    let bad = src
        .replace("variant = self.x", "variant = self.x > 0")
        .replace(
            "self.x = self.x + 1;",
            "while self.x > 0 { self.x = self.x - 1; }",
        );
    let e = encode(&[&bad], &EncodeConfig::new("NoLoopCL"))
        .err()
        .expect("bool variant must refuse");
    assert!(e.contains("scalar integer"), "{e}");
    let bad = src.replace("variant = self.x", "bound = self.x");
    let e = encode(&[&bad], &EncodeConfig::new("NoLoopCL"))
        .err()
        .expect("malformed variant must refuse");
    assert!(e.contains("variant = <expr>"), "{e}");

    // FpDivSqrtCL fixture: the normalization helper carries
    // the variant (corpus specialization MAN=3, so the
    // significand bound is 8); marking the engine #[total]
    // now encodes, and the variant legs discharge
    // pair-required. Full never-panics for the engine is
    // the C1 safety surface, not claimed here.
    let sources = stdlib_sources("fp_divsqrt");
    let marked = sources[0]
        .replace(
            "#[once]\n    pub fn up_engine",
            "#[once]\n    #[total]\n    pub fn up_engine",
        )
        .replace(
            "    fn normalize<const EXP: usize, const MAN: usize>(c: FpClass) -> (u64, i32) {",
            "    #[total(variant = if sig < 8 { 8 - sig } else { 0 })]\n    fn normalize<const EXP: usize, const MAN: usize>(c: FpClass) -> (u64, i32) {",
        );
    assert_ne!(marked, sources[0], "variant markers inserted");
    assert!(marked.contains("variant = if sig < 8"), "normalize marked");
    let mut marked_sources: Vec<&str> = vec![&marked];
    marked_sources.extend_from_slice(&sources[1..]);
    let enc = encode(&marked_sources, &corpus_config("FpDivSqrtCL"))
        .expect("variant FpDivSqrtCL encodes");
    let rec = enc
        .action_faults
        .iter()
        .find(|r| r.method == "up_engine")
        .expect("up_engine fault record");
    assert!(
        rec.loops.iter().any(|l| l.starts_with("variant:")),
        "FpDivSqrt census {:?}",
        rec.loops
    );
    assert!(
        rec.faults.iter().any(|(c, _)| c == "termination-variant"),
        "FpDivSqrt variant obligations recorded"
    );
    if solver_gate("totality_variant_decrease_bounded_and_mutations") {
        // Variant obligations alone, sliced safety form:
        // full contract discharge would also run the
        // engine's never-panics leg (the C1 surface).
        let bad = Expr::or(
            rec.faults
                .iter()
                .filter(|(c, _)| c == "termination-variant")
                .map(|(_, e)| e.clone())
                .collect(),
        );
        let assume: Vec<Expr> = enc
            .ts
            .auto_invariant
            .iter()
            .cloned()
            .collect();
        let proof = enc.ts.prove_safety_sliced(
            &BTreeMap::new(),
            &assume,
            &[],
            &bad,
        );
        println!(
            "FpDivSqrt variant sliced: assignments={} {}",
            proof.assignments,
            leg_summary(&proof.result)
        );
        assert!(
            leg_unsat(&proof.result),
            "FpDivSqrt variant UNSAT pair-required: {}",
            leg_summary(&proof.result)
        );
    }
}
