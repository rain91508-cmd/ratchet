//! Tier 2 gates: ghost state + value specs / guarded
//! division.
//!
//! - Ghost: `#[ghost(default = ..)]` history fields updated
//!   only through `ghost!(self.<field> = ..)` at named
//!   schedule points; encoded as extra boundary state leaves
//!   with init + update constraints; never read by model
//!   code, excluded from SV/FST/KDB (SV byte-identical
//!   asserted), callee-private in contract composition
//!   (ghost ensures dropped-named, ghost requires named
//!   residue). Corpus demonstration: BypassQueueCL `hist`
//!   (accepted enq - accepted deq) equals occupancy adjusted
//!   for accepted-but-uncommitted operations, proven
//!   inductive + BMC; simulator differential replays ghost
//!   updates concretely vs the encoding; planted ghost
//!   divergence caught.
//! - Value specs: `#[spec]` integer-returning helpers in
//!   contract/invariant/sva! arithmetic; closed form is a
//!   define-fun, captured-leaf form expands; agreement xor
//!   UNSAT both solvers.
//! - Division: const divisor or guarded-nonzero denominator
//!   with named obligation; Rust truncation semantics
//!   (toward zero, `%` sign of dividend) fixture-tested on
//!   negative operands for BV and Int sorts; unguarded
//!   dynamic division in a property refuses by name, in a
//!   contract raises the named guard obligation.

use ratchet::{bind, Caller, FieldClass, Sim};
use ratchet_formal::contract::{
    contract_at_site, discharge_contract, leg_sat, leg_summary, leg_unsat, Contract,
};
use ratchet_formal::corpus::*;
use ratchet_formal::prop::{parse_prop_str, Prop};
use ratchet_formal::smt::{check_both, Query};
use ratchet_formal::spec::SpecRegistry;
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
        .unwrap_or_else(|| panic!("{}: no contract on {method}", enc.ts.name))
}

fn assert_form_agreement(c: &Contract) {
    let defs: BTreeMap<String, ratchet_formal::FunDef> = c
        .spec_defs
        .iter()
        .map(|d| (d.name.clone(), d.clone()))
        .collect();
    for (label, pred) in [("requires", &c.requires), ("ensures", &c.ensures)] {
        let expanded = pred.expand_apps(&defs);
        let mut q = Query::new();
        q.define_all(&c.spec_defs);
        q.assert(Expr::or(vec![
            Expr::and(vec![pred.clone(), expanded.clone().not()]),
            Expr::and(vec![pred.clone().not(), expanded]),
        ]));
        let leg = check_both(&q);
        assert!(
            leg_unsat(&leg),
            "{}.{} {label}: define-fun vs expansion disagree: {}",
            c.component,
            c.method,
            leg_summary(&leg)
        );
    }
}

/// BypassQueue ghost history invariant at the tick boundary:
/// hist == count + (accepted uncommitted enq) - (accepted
/// uncommitted deq). A bypassed enq/deq pair nets to zero.
fn ghost_hist_eq() -> Expr {
    let hist = Expr::bv_var("hist", 64);
    let count = Expr::bv_var("count", 32).zext(64);
    let push_adj = Expr::ite(
        Expr::and(vec![
            Expr::bool_var("push_req.valid"),
            Expr::bool_var("bypassed.valid").not(),
        ]),
        Expr::bv(1, 64),
        Expr::bv(0, 64),
    );
    let pop_adj = Expr::ite(
        Expr::bool_var("pop_req.valid"),
        Expr::bv(1, 64),
        Expr::bv(0, 64),
    );
    Expr::eq(hist, Expr::sub(Expr::add(count, push_adj), pop_adj))
}

#[test]
fn ghost_corpus_history_invariant_and_contracts() {
    if !solver_gate("ghost_corpus_history_invariant_and_contracts") {
        return;
    }
    let enc = corpus_enc("BypassQueueCL");
    assert_eq!(enc.ghost_leaves, vec!["hist".to_string()]);
    assert!(
        enc.ts.shapes.iter().any(|s| s == "ghost-field")
            && enc.ts.shapes.iter().any(|s| s == "ghost-update"),
        "ghost shapes recorded: {:?}",
        enc.ts.shapes
    );
    // Init: ghost starts at its declared default.
    assert!(
        enc.ts
            .init
            .iter()
            .any(|(n, e)| n == "hist" && *e == Expr::bv(0, 64)),
        "hist init: {:?}",
        enc.ts.init
    );
    let inv = Expr::and(vec![bypass_queue_invariant(4), ghost_hist_eq()]);
    let (base, step) = enc.ts.prove_invariant(&inv);
    println!(
        "BypassQueue ghost invariant base {} step {}",
        leg_summary(&base),
        leg_summary(&step)
    );
    assert!(leg_unsat(&base), "ghost invariant base: {}", leg_summary(&base));
    assert!(leg_unsat(&step), "ghost invariant step: {}", leg_summary(&step));
    // BMC from init: no ghost-history violation in 8 cycles.
    let bad = enc.ts.bmc(8, &ghost_hist_eq().not());
    assert!(leg_unsat(&bad), "ghost BMC: {}", leg_summary(&bad));
    // Contracts discharge with ghost conjuncts + value spec.
    // enq/deq are #[total] (Tier 2 totality): discharge
    // under the strengthened invariant (adds occupied-entry
    // initialization for the deq poison leg).
    let inv = bypass_queue_totality_invariant(4);
    for method in ["enq", "deq"] {
        let contract = contract_of(&enc, method).clone();
        assert_eq!(contract.ghost_leaves, vec!["hist".to_string()]);
        assert_form_agreement(&contract);
        let proof = discharge_contract(&enc, &contract, Some(&inv))
            .unwrap_or_else(|e| panic!("BypassQueueCL.{method}: {e}"));
        println!("BypassQueueCL.{method}: {}", proof.summary());
        assert!(
            proof.proven() && proof.non_vacuous(),
            "BypassQueueCL.{method}: {}",
            proof.summary()
        );
    }
    let enq = contract_of(&enc, "enq");
    assert!(
        enq.specs_used.iter().any(|s| s == "queue_room"),
        "value spec identity recorded: {:?}",
        enq.specs_used
    );
    assert!(
        enq.spec_defs
            .iter()
            .any(|d| d.body.sort() == Sort::Bv(32)),
        "queue_room define-fun returns BV32: {:?}",
        enq.spec_defs.iter().map(|d| (&d.name, d.body.sort())).collect::<Vec<_>>()
    );
}

struct Lcg(u64);
impl Lcg {
    fn below(&mut self, n: u64) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (self.0 >> 33) % n
    }
}

#[test]
fn ghost_simulator_differential() {
    use ratchet_stdlib::BypassQueueCL;
    let enc = corpus_enc("BypassQueueCL");
    let ts = &enc.ts;
    let mut rng = Lcg(0x9a057);
    let mut cycles = 0usize;
    for trial in 0..40 {
        let mut sim = Sim::new();
        let q = sim.add(BypassQueueCL::<u64, 4>::construct());
        let mut enq = Caller::unbound();
        let mut deq = Caller::unbound();
        bind(&mut enq, &q, BypassQueueCL::enq_ref());
        bind(&mut deq, &q, BypassQueueCL::deq_ref());
        let enq_id = sim.declare_external(&enq);
        let deq_id = sim.declare_external(&deq);
        sim.elaborate().expect("elaborate");
        // FST/KDB exclusion: no trace signal for the ghost
        // field; the snapshot names it as #[ghost] with no
        // trace definitions (KDB signals are the FST set).
        if trial == 0 {
            let snap = sim.design_snapshot();
            assert!(
                snap.trace_signals
                    .iter()
                    .all(|d| !d.path.iter().any(|p| p == "hist")),
                "ghost field in FST signal set: {:?}",
                snap.trace_signals
                    .iter()
                    .map(|d| d.path.join("."))
                    .collect::<Vec<_>>()
            );
            let hist_field = snap.components[0]
                .fields
                .iter()
                .find(|f| f.info.name == "hist")
                .expect("hist in snapshot fields");
            assert_eq!(hist_field.info.class, FieldClass::Ghost);
            assert!(hist_field.trace_defs.is_empty());
        }
        let mut state = ts.initial_state();
        for _ in 0..32 {
            let want_enq = rng.below(2) == 0;
            let want_deq = rng.below(2) == 0;
            let val = rng.below(1000);
            let mut got = (false, None);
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
                sim.tick_parts(&mut [(enq_id, &mut enq_part), (deq_id, &mut deq_part)]);
            }
            let mut inputs = BTreeMap::new();
            for v in &ts.inputs {
                inputs.insert(v.name.clone(), 0u128);
            }
            inputs.insert("enq_called".into(), got.0 as u128);
            inputs.insert("enq_arg0".into(), val as u128);
            inputs.insert("deq_called".into(), got.1.is_some() as u128);
            let (next, outputs, _) = ts.step_concrete(&state, &inputs);
            if let Some(v) = got.1 {
                assert_eq!(outputs["deq_ret"], v as u128, "deq ret trial {trial}");
            }
            let b = q.borrow();
            assert_eq!(
                next["hist"], b.hist as u128,
                "ghost hist trial {trial} cycle {cycles}"
            );
            assert_eq!(next["count"], b.count as u128, "count trial {trial}");
            assert_eq!(next["head"], b.head as u128, "head trial {trial}");
            assert_eq!(next["tail"], b.tail as u128, "tail trial {trial}");
            drop(b);
            state = next;
            cycles += 1;
        }
    }
    println!("ghost simulator differential: {cycles} cycles agree");
}

const GHOST_FIXTURE: &str = r#"
use ratchet::{cl_component, cl_impl, ghost, Pending};
#[cl_component(synth)]
pub struct CounterCL {
    #[state(default = 0)]
    pub count: u32,
    #[pending(vis = bypass)]
    pub req: Pending<u8>,
    #[ghost(default = 0)]
    pub hist: i64,
}
#[cl_impl]
impl CounterCL {
    #[callee]
    #[requires(self.count < 100)]
    #[ensures(ok && post(self.hist) == self.hist + 1)]
    pub fn inc(&mut self, v: u8) {
        self.req.set(v);
        ghost!(self.hist += 1);
    }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            self.req.consume();
            self.count += 1;
        }
    }
}
"#;

#[test]
fn ghost_fixture_invariant_planted_divergence() {
    if !solver_gate("ghost_fixture_invariant_planted_divergence") {
        return;
    }
    // Boundary lifecycle: a pending request at the boundary
    // is unconsumed (commit consumes and clears it). The
    // equality is modulo the count width: the transition
    // system does not assume the callee requires, so count
    // may wrap while hist keeps counting.
    let inv = Expr::and(vec![
        Expr::eq(
            Expr::Extract(Box::new(Expr::bv_var("hist", 64)), 31, 0),
            Expr::add(
                Expr::bv_var("count", 32),
                Expr::ite(
                    Expr::bool_var("req.valid"),
                    Expr::bv(1, 32),
                    Expr::bv(0, 32),
                ),
            ),
        ),
        Expr::bool_var("req.consumed").not(),
    ]);
    let enc = encode(&[GHOST_FIXTURE], &EncodeConfig::new("CounterCL"))
        .expect("encode ghost fixture");
    assert_eq!(enc.ghost_leaves, vec!["hist".to_string()]);
    let (base, step) = enc.ts.prove_invariant(&inv);
    assert!(leg_unsat(&base), "fixture base: {}", leg_summary(&base));
    assert!(leg_unsat(&step), "fixture step: {}", leg_summary(&step));
    // Planted ghost-update divergence (+= 2) is caught: the
    // invariant step is SAT.
    let planted = GHOST_FIXTURE.replace("self.hist += 1", "self.hist += 2");
    let enc2 = encode(&[&planted], &EncodeConfig::new("CounterCL"))
        .expect("encode planted fixture");
    let (_, step2) = enc2.ts.prove_invariant(&inv);
    assert!(
        leg_sat(&step2),
        "planted ghost divergence must be caught: {}",
        leg_summary(&step2)
    );
    // Planted contract divergence: ensures hist + 2 does not
    // discharge.
    let planted_c = GHOST_FIXTURE.replace(
        "post(self.hist) == self.hist + 1",
        "post(self.hist) == self.hist + 2",
    );
    let enc3 = encode(&[&planted_c], &EncodeConfig::new("CounterCL"))
        .expect("encode planted contract");
    let contract = contract_of(&enc3, "inc").clone();
    let proof = discharge_contract(&enc3, &contract, None).expect("discharge planted");
    assert!(!proof.proven(), "planted ghost ensures must not prove");
    println!("ghost fixture invariant proven; planted divergences caught");
}

#[test]
fn ghost_refusals_by_name() {
    let base = |body: &str| {
        format!(
            "use ratchet::{{cl_component, cl_impl, ghost, Pending}};
             #[cl_component(synth)]
             pub struct PlantCL {{
                 #[state(default = 0)] pub count: u32,
                 #[pending] pub req: Pending<u8>,
                 #[ghost(default = 0)] pub hist: i64,
             }}
             #[cl_impl] impl PlantCL {{
                 #[callee] pub fn go(&mut self, v: u8) {{ {body} }}
             }}"
        )
    };
    // Model code reading ghost refuses by name.
    let e = encode(
        &[&base("if self.hist > 0 { self.req.set(v); }")],
        &EncodeConfig::new("PlantCL"),
    )
    .err()
    .expect("model read of ghost must refuse");
    assert!(e.contains("ghost field hist read in model code"), "{e}");
    // Direct assignment outside ghost! refuses by name.
    let e = encode(
        &[&base("self.hist = 1; self.req.set(v);")],
        &EncodeConfig::new("PlantCL"),
    )
    .err()
    .expect("direct ghost assignment must refuse");
    assert!(e.contains("outside ghost!"), "{e}");
    // ghost! on a non-ghost field refuses by name.
    let e = encode(
        &[&base("ghost!(self.count += 1); self.req.set(v);")],
        &EncodeConfig::new("PlantCL"),
    )
    .err()
    .expect("ghost! on state must refuse");
    assert!(e.contains("not a #[ghost] field"), "{e}");
    // Interface/slot effect inside ghost! RHS refuses.
    let e = encode(
        &[&base("ghost!(self.hist = self.req.consume() as i64);")],
        &EncodeConfig::new("PlantCL"),
    )
    .err()
    .expect("ghost RHS effect must refuse");
    assert!(e.contains("ghost!"), "{e}");
    // Bare #[ghost] without default refuses (init required).
    let src = base("self.req.set(v);").replace("#[ghost(default = 0)]", "#[ghost]");
    let e = encode(&[&src], &EncodeConfig::new("PlantCL"))
        .err()
        .expect("ghost without default must refuse");
    assert!(e.contains("requires default"), "{e}");
    // Ghost wiring type refuses.
    let src = base("self.req.set(v);").replace("pub hist: i64", "pub hist: Pending<u8>");
    let e = encode(&[&src], &EncodeConfig::new("PlantCL"))
        .err()
        .expect("ghost slot type must refuse");
    assert!(e.contains("ghost type"), "{e}");
    println!("ghost refusals: all named");
}

#[test]
fn ghost_sv_byte_identical_and_read_refused() {
    use ratchet_sv::{emit, EmitConfig, SourceFile};
    let with_ghost = r#"
use ratchet::{cl_component, cl_impl, ghost, Pending};
#[cl_component(synth)]
pub struct CounterCL {
    #[state(default = 0)]
    pub count: u32,
    #[pending(vis = bypass)]
    pub req: Pending<u8>,
    #[ghost(default = 0)]
    pub hist: i64,
}
#[cl_impl]
impl CounterCL {
    #[callee]
    pub fn inc(&mut self, v: u8) {
        self.req.set(v);
        ghost!(self.hist += 1);
    }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            self.req.consume();
            self.count += 1;
        }
    }
}
"#;
    let without_ghost = r#"
use ratchet::{cl_component, cl_impl, Pending};
#[cl_component(synth)]
pub struct CounterCL {
    #[state(default = 0)]
    pub count: u32,
    #[pending(vis = bypass)]
    pub req: Pending<u8>,
}
#[cl_impl]
impl CounterCL {
    #[callee]
    pub fn inc(&mut self, v: u8) {
        self.req.set(v);
    }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            self.req.consume();
            self.count += 1;
        }
    }
}
"#;
    let cfg = EmitConfig::new("CounterCL");
    let a = emit(&[SourceFile::new("counter.rs", with_ghost)], &cfg)
        .expect("emit with ghost");
    let b = emit(&[SourceFile::new("counter.rs", without_ghost)], &cfg)
        .expect("emit without ghost");
    assert_eq!(a.sv, b.sv, "SV byte-identical with/without ghost fields");
    assert!(!a.sv.contains("hist"), "ghost name leaked into SV");
    // Ghost read in checked code: SV emission refuses by name.
    let bad = with_ghost.replace(
        "ghost!(self.hist += 1);",
        "if self.hist > 0 { self.req.set(v); }",
    );
    let e = emit(&[SourceFile::new("counter.rs", &bad)], &cfg)
        .err()
        .expect("ghost read must refuse SV emission");
    assert!(e.to_string().contains("ghost field hist"), "{e}");
    // Monitor binding of a ghost leaf refuses by name.
    let enc = corpus_enc("BypassQueueCL");
    let e = ratchet_formal::sv::bind_leaf(&enc, &[], &[], "hist")
        .err()
        .expect("ghost leaf binding must refuse");
    assert!(e.contains("ghost leaf `hist`"), "{e}");
    println!("ghost SV byte-identical; ghost-in-SV-path refusals named");
}

#[test]
fn ghost_composition_callee_private() {
    // Corpus site: IncrStage.send -> BypassQueueCL.enq. The
    // ghost ensures conjunct is callee-private: dropped from
    // the caller projection and named ghost-private.
    let stage = corpus_enc("IncrStage");
    let queue = corpus_enc("BypassQueueCL");
    let contract = contract_of(&queue, "enq").clone();
    let site = stage
        .caller_sites
        .iter()
        .find(|s| s.field == "send")
        .expect("send site recorded");
    let sc = contract_at_site(site, &contract).expect("contract at site");
    assert!(
        sc.ensures_dropped
            .iter()
            .any(|d| d.contains("ghost-private ensures") && d.contains("hist")),
        "ghost ensures dropped-named: {:?}",
        sc.ensures_dropped
    );
    // Ghost requires is named residue at the caller site.
    let callee = r#"
use ratchet::{cl_component, cl_impl, ghost, Pending};
#[cl_component(synth)]
pub struct CounterCL {
    #[state(default = 0)] pub count: u32,
    #[pending] pub req: Pending<u64>,
    #[ghost(default = 0)] pub hist: i64,
}
#[cl_impl]
impl CounterCL {
    #[callee]
    #[requires(self.hist >= 0)]
    #[ensures(ok && post(self.hist) == self.hist + 1)]
    pub fn inc(&mut self, v: u64) {
        self.req.set(v);
        ghost!(self.hist += 1);
    }
}
"#;
    let caller = r#"
use ratchet::{cl_component, cl_impl, Caller};
#[cl_component(synth)]
pub struct DriverCL {
    #[state(default = 0)] pub sent: u32,
    #[caller] pub send: Caller<u64, ()>,
}
#[cl_impl]
impl DriverCL {
    #[once] pub fn go(&mut self) {
        let _ = self.send.try_call(1);
    }
}
"#;
    let callee_enc = encode(&[callee], &EncodeConfig::new("CounterCL"))
        .expect("encode callee");
    let caller_enc = encode(&[caller], &EncodeConfig::new("DriverCL"))
        .expect("encode caller");
    let contract = contract_of(&callee_enc, "inc").clone();
    let site = caller_enc
        .caller_sites
        .iter()
        .find(|s| s.field == "send")
        .expect("send site");
    let sc = contract_at_site(site, &contract).expect("contract at site");
    assert!(
        sc.requires_residue
            .iter()
            .any(|r| r.contains("ghost-private requires") && r.contains("hist")),
        "ghost requires named residue: {:?}",
        sc.requires_residue
    );
    assert!(
        sc.ensures_dropped
            .iter()
            .any(|d| d.contains("ghost-private ensures")),
        "ghost ensures dropped-named: {:?}",
        sc.ensures_dropped
    );
    println!("ghost composition: ensures dropped-named, requires named residue");
}

const VALUE_PLANT: &str = r#"
use ratchet::{cl_component, cl_impl, invariant, spec, Pending};
#[spec]
pub fn room(count: u32, cap: u32) -> u32 { cap - count }
#[spec]
pub fn room_left(cap: u32) -> u32 { cap - self.count }
#[spec]
pub fn half(x: i32) -> i32 { x / 2 }
#[invariant(room(count, 4) >= 0)]
#[cl_component(synth)]
pub struct PlantCL {
    #[state(default = 0)] pub count: u32,
    #[pending] pub req: Pending<u8>,
}
#[cl_impl]
impl PlantCL {
    #[callee]
    #[requires(room(self.count, 4) >= 1)]
    #[ensures(ok && room_left(4) >= 0)]
    pub fn go(&mut self, v: u8) { self.req.set(v); }
}
"#;

#[test]
fn value_spec_forms_and_invariant() {
    if !solver_gate("value_spec_forms_and_invariant") {
        return;
    }
    let enc = encode(&[VALUE_PLANT], &EncodeConfig::new("PlantCL"))
        .expect("encode value plant");
    // Invariant arithmetic over a value spec.
    match &enc.invariant {
        Some(Prop::ArithCmp { .. }) => {}
        other => panic!("invariant arithmetic expected, got {other:?}"),
    }
    let contract = contract_of(&enc, "go").clone();
    // Closed value spec: define-fun with BV return.
    assert!(
        contract
            .spec_defs
            .iter()
            .any(|d| d.body.sort() == Sort::Bv(32)),
        "closed value spec define-fun: {:?}",
        contract
            .spec_defs
            .iter()
            .map(|d| (&d.name, d.body.sort()))
            .collect::<Vec<_>>()
    );
    assert_form_agreement(&contract);
    // Captured-leaf value spec expands: no application of a
    // room_left definition remains in ensures.
    let mut apps = Vec::new();
    contract.ensures.app_names(&mut apps);
    assert!(
        apps.iter().all(|a| !a.contains("room_left")),
        "captured value spec must expand, apps: {apps:?}"
    );
    // Value spec recursion refuses by name.
    let bad = VALUE_PLANT.replace("cap - count", "room(count, cap)");
    let e = encode(&[&bad], &EncodeConfig::new("PlantCL"))
        .err()
        .expect("recursive value spec must refuse");
    assert!(e.contains("recursive spec `room`"), "{e}");
    // Value spec as bare predicate refuses by name.
    let bad = VALUE_PLANT.replace("room(self.count, 4) >= 1", "room(self.count, 4)");
    let e = encode(&[&bad], &EncodeConfig::new("PlantCL"))
        .err()
        .expect("value spec as predicate must refuse");
    assert!(e.contains("must be bool"), "{e}");
    // Predicate spec as value refuses by name.
    let src = VALUE_PLANT.replace(
        "#[spec]\npub fn half(x: i32) -> i32 { x / 2 }",
        "#[spec]\npub fn pos(x: u32) -> bool { x > 0 }",
    )
    .replace("room(self.count, 4) >= 1", "pos(self.count) + 1 >= 1");
    let e = encode(&[&src], &EncodeConfig::new("PlantCL"))
        .err()
        .expect("predicate spec as value must refuse");
    assert!(e.contains("predicate spec is not a value"), "{e}");
    println!("value spec forms agree; sort misuse refused by name");
}

/// Directed division agreement: encoding vs Rust concrete
/// evaluation, negative operands included (truncation toward
/// zero, `%` sign of dividend).
#[test]
fn division_encoding_vs_concrete() {
    if !solver_gate("division_encoding_vs_concrete") {
        return;
    }
    // BV signed 32.
    for (a, b) in [
        (7i32, 2i32),
        (-7, 2),
        (7, -2),
        (-7, -2),
        (-6, 3),
        (0, 5),
        (i32::MIN + 1, -1),
        (i32::MAX, 7),
    ] {
        for (label, enc_expr, want) in [
            (
                "div",
                Expr::div_trunc(
                    Expr::bv(a as u32 as u128, 32),
                    Expr::bv(b as u32 as u128, 32),
                    true,
                ),
                a / b,
            ),
            (
                "rem",
                Expr::rem_trunc(
                    Expr::bv(a as u32 as u128, 32),
                    Expr::bv(b as u32 as u128, 32),
                    true,
                ),
                a % b,
            ),
        ] {
            let mut q = Query::new();
            q.assert(Expr::eq(enc_expr, Expr::bv(want as u32 as u128, 32)).not());
            let leg = check_both(&q);
            assert!(
                leg_unsat(&leg),
                "BV signed {label} {a}/{b}: {}",
                leg_summary(&leg)
            );
        }
    }
    // BV unsigned 32.
    for (a, b) in [(7u32, 2u32), (u32::MAX, 3), (5, 9)] {
        let mut q = Query::new();
        q.assert(
            Expr::eq(
                Expr::div_trunc(Expr::bv(a as u128, 32), Expr::bv(b as u128, 32), false),
                Expr::bv((a / b) as u128, 32),
            )
            .not(),
        );
        assert!(leg_unsat(&check_both(&q)), "BV unsigned div {a}/{b}");
    }
    // Int sort: truncation built over Euclidean div/mod.
    for (a, b) in [(7i128, 2i128), (-7, 2), (7, -2), (-7, -2), (-6, 3)] {
        for (label, enc_expr, want) in [
            ("div", Expr::div_trunc(Expr::int(a), Expr::int(b), true), a / b),
            ("rem", Expr::rem_trunc(Expr::int(a), Expr::int(b), true), a % b),
        ] {
            let mut q = Query::new();
            q.assert(Expr::eq(enc_expr, Expr::int(want)).not());
            let leg = check_both(&q);
            assert!(
                leg_unsat(&leg),
                "Int {label} {a}/{b}: {}",
                leg_summary(&leg)
            );
        }
    }
    println!("division encoding agrees with Rust truncation on directed values");
}

const DIV_PLANT: &str = r#"
use ratchet::{cl_component, cl_impl, spec, Pending};
#[spec]
pub fn share(total: u64, parts: u64) -> u64 { total / parts }
#[cl_component(synth)]
pub struct PlantCL {
    #[state(default = 0)] pub count: u64,
    #[pending] pub req0: Pending<u8>,
    #[pending] pub req1: Pending<u8>,
    #[pending] pub req2: Pending<u8>,
    #[pending] pub req3: Pending<u8>,
    #[pending] pub req4: Pending<u8>,
    #[pending] pub req5: Pending<u8>,
}
#[cl_impl]
impl PlantCL {
    #[callee]
    #[requires(v != 0 && self.count / v >= 1)]
    #[ensures(ok)]
    pub fn guarded(&mut self, v: u64) { self.req0.set(v as u8); }
    #[callee]
    #[requires(self.count / v >= 1)]
    #[ensures(ok)]
    pub fn unguarded_arg(&mut self, v: u64) { self.req1.set(v as u8); }
    #[callee]
    #[requires(self.count / self.count >= 1)]
    #[ensures(ok)]
    pub fn unguarded_state(&mut self, v: u64) { self.req2.set(v as u8); }
    #[callee]
    #[requires(true)]
    #[ensures(ok && self.count / 2 >= 0)]
    pub fn const_divisor(&mut self, v: u8) { self.req3.set(v); }
    #[callee]
    #[requires(share(self.count, v) >= 1)]
    #[ensures(ok)]
    pub fn spec_div(&mut self, v: u64) { self.req4.set(v as u8); }
    #[callee]
    #[requires(v != 0 && share(self.count, v) >= 1)]
    #[ensures(ok)]
    pub fn spec_div_guarded(&mut self, v: u64) { self.req5.set(v as u8); }
}
"#;

#[test]
fn division_guard_obligations() {
    let enc = encode(&[DIV_PLANT], &EncodeConfig::new("PlantCL"))
        .expect("encode division plant");
    // Syntactically guarded: no obligation.
    let c = contract_of(&enc, "guarded");
    assert!(
        c.requires_div_guards.is_empty(),
        "guarded division raised obligation: {:?}",
        c.requires_div_guards
    );
    // Unguarded dynamic: named obligation on the denominator.
    let c = contract_of(&enc, "unguarded_arg");
    assert_eq!(c.requires_div_guards.len(), 1, "unguarded arg obligation");
    // Const divisor: no obligation.
    let c = contract_of(&enc, "const_divisor");
    assert!(c.ensures_div_guards.is_empty(), "const divisor obligation");
    // Spec-body division bubbles the obligation to the use
    // site; a guard at the use site drops it.
    let c = contract_of(&enc, "spec_div");
    assert_eq!(
        c.requires_div_guards.len(),
        1,
        "spec-body division obligation at use site"
    );
    let c = contract_of(&enc, "spec_div_guarded");
    assert!(
        c.requires_div_guards.is_empty(),
        "guarded spec-body division obligation not dropped: {:?}",
        c.requires_div_guards
    );
    // Caller site: arg denominator obligation projects to the
    // caller; state denominator is named residue.
    let caller = r#"
use ratchet::{cl_component, cl_impl, Caller};
#[cl_component(synth)]
pub struct DriverCL {
    #[state(default = 0)] pub sent: u32,
    #[caller] pub send: Caller<u64, ()>,
    #[caller] pub send8: Caller<u64, ()>,
}
#[cl_impl]
impl DriverCL {
    #[once] pub fn go(&mut self) {
        let _ = self.send.try_call(2);
        let _ = self.send8.try_call(1);
    }
}
"#;
    let caller_enc = encode(&[caller], &EncodeConfig::new("DriverCL"))
        .expect("encode caller");
    let site = caller_enc
        .caller_sites
        .iter()
        .find(|s| s.field == "send")
        .expect("send site");
    let contract = contract_of(&enc, "unguarded_arg").clone();
    let sc = contract_at_site(site, &contract).expect("contract at site");
    assert!(
        sc.requires_obligation != Expr::Bool(true),
        "arg division guard must become caller obligation"
    );
    assert!(
        sc.requires_residue
            .iter()
            .all(|r| !r.contains("division guard")),
        "arg division guard must not be residue: {:?}",
        sc.requires_residue
    );
    let site8 = caller_enc
        .caller_sites
        .iter()
        .find(|s| s.field == "send8")
        .expect("send8 site");
    let contract = contract_of(&enc, "unguarded_state").clone();
    let sc = contract_at_site(site8, &contract).expect("contract at site");
    assert!(
        sc.requires_residue
            .iter()
            .any(|r| r.contains("division guard")),
        "state division guard named residue: {:?}",
        sc.requires_residue
    );
    println!("division guard obligations: guarded/const none, unguarded named");
}

#[test]
fn division_ensures_guard_leg_and_intmin() {
    if !solver_gate("division_ensures_guard_leg_and_intmin") {
        return;
    }
    // Ensures division guard is a proof obligation leg: a
    // denominator that is nonzero by invariant proves; a
    // planted possibly-zero denominator does not.
    let src = r#"
use ratchet::{cl_component, cl_impl, Pending};
#[cl_component(synth)]
pub struct PlantCL {
    #[state(default = 1)] pub count: u32,
    #[pending] pub req: Pending<u8>,
    #[pending] pub req2: Pending<u8>,
}
#[cl_impl]
impl PlantCL {
    #[callee]
    #[requires(self.count > 0)]
    #[ensures(ok && 100 / self.count >= 0)]
    pub fn go(&mut self, v: u8) { self.req.set(v); }
    #[callee]
    #[requires(true)]
    #[ensures(ok && 100 / self.count >= 0)]
    pub fn bad(&mut self, v: u8) { self.req2.set(v); }
}
"#;
    let enc = encode(&[src], &EncodeConfig::new("PlantCL")).expect("encode");
    let contract = contract_of(&enc, "go").clone();
    assert_eq!(contract.ensures_div_guards.len(), 1);
    let proof = discharge_contract(&enc, &contract, None).expect("discharge go");
    println!("division ensures guard: {}", proof.summary());
    assert!(proof.proven() && proof.non_vacuous(), "{}", proof.summary());
    assert_eq!(proof.div_guard_legs.len(), 1);
    let contract = contract_of(&enc, "bad").clone();
    let proof = discharge_contract(&enc, &contract, None).expect("discharge bad");
    assert!(
        !proof.proven(),
        "planted unprovable division guard must not prove: {}",
        proof.summary()
    );
    // INT_MIN / -1: named obligation; const form refuses.
    let src = r#"
use ratchet::{cl_component, cl_impl, Pending};
#[cl_component(synth)]
pub struct PlantCL {
    #[state(default = 0)] pub x: i32,
    #[pending] pub req: Pending<u8>,
}
#[cl_impl]
impl PlantCL {
    #[callee]
    #[requires(v != 0 && self.x / v >= 0)]
    #[ensures(ok)]
    pub fn go(&mut self, v: i32) { self.req.set(v as u8); }
}
"#;
    let enc = encode(&[src], &EncodeConfig::new("PlantCL")).expect("encode intmin");
    let c = contract_of(&enc, "go");
    assert_eq!(
        c.requires_div_guards.len(),
        1,
        "INT_MIN/-1 obligation beyond the nonzero guard: {:?}",
        c.requires_div_guards
    );
    let bad = src.replace("v != 0 && self.x / v >= 0", "(-2147483648i32) / -1 >= 0");
    let e = encode(&[&bad], &EncodeConfig::new("PlantCL"))
        .err()
        .expect("const INT_MIN/-1 must refuse");
    assert!(e.contains("INT_MIN"), "{e}");
    println!("division ensures guard leg + INT_MIN/-1 obligation verified");
}

#[test]
fn prop_and_sva_arithmetic() {
    let reg = SpecRegistry::default();
    // Ghost/state leaf arithmetic in a property.
    let p = parse_prop_str("hist == count + 1", &reg).expect("arith prop");
    let row: BTreeMap<String, u128> =
        [("hist".to_string(), 3), ("count".to_string(), 2)]
            .into_iter()
            .collect();
    assert_eq!(p.eval(&[row.clone()], 0), Some(true));
    let row2: BTreeMap<String, u128> =
        [("hist".to_string(), 3), ("count".to_string(), 3)]
            .into_iter()
            .collect();
    assert_eq!(p.eval(&[row2], 0), Some(false));
    // Const-divisor division, guarded dynamic division.
    let p = parse_prop_str("count / 2 == 2", &reg).expect("const divisor prop");
    let row: BTreeMap<String, u128> = [("count".to_string(), 5)].into_iter().collect();
    assert_eq!(p.eval(&[row], 0), Some(true));
    let p = parse_prop_str("d != 0 && x / d == 3", &reg).expect("guarded prop");
    let row: BTreeMap<String, u128> =
        [("d".to_string(), 0), ("x".to_string(), 7)]
            .into_iter()
            .collect();
    assert_eq!(p.eval(&[row], 0), Some(false));
    let p = parse_prop_str("d == 0 || x / d == 3", &reg).expect("guarded prop or");
    let row: BTreeMap<String, u128> =
        [("d".to_string(), 0), ("x".to_string(), 7)]
            .into_iter()
            .collect();
    assert_eq!(p.eval(&[row], 0), Some(true));
    // Unguarded dynamic division in a property refuses by
    // name; the wrong-polarity guard does not count.
    let e = parse_prop_str("x / d == 3", &reg)
        .err()
        .expect("unguarded prop division must refuse");
    assert!(e.contains("unguarded dynamic division"), "{e}");
    let e = parse_prop_str("d != 0 || x / d == 3", &reg)
        .err()
        .expect("wrong-polarity guard must refuse");
    assert!(e.contains("unguarded dynamic division"), "{e}");
    let e = parse_prop_str("x / 0 == 3", &reg)
        .err()
        .expect("const-zero prop division must refuse");
    assert!(e.contains("const zero"), "{e}");
    // Leaf-vs-const keeps the existing AST node.
    assert_eq!(
        parse_prop_str("count > 0", &reg).unwrap(),
        Prop::cmp("count", ">", 0)
    );
    // sva! arithmetic: value spec, ghost leaf, guarded and
    // const division, cast signedness.
    let props = ratchet::sva! {
        census(hist, count, d, x);
        spec room(c, cap) = cap - c;
        assert property (@(posedge clk) hist == count);
        assert property (@(posedge clk) room(count, 8) >= 1);
        assert property (@(posedge clk) count / 2 == 2);
        assert property (@(posedge clk) d != 0 && x / d == 3);
        assert property (@(posedge clk) (x as i32) / 2 == 3);
    };
    assert_eq!(props.len(), 5);
    for named in &props {
        assert!(
            matches!(named.prop, Prop::ArithCmp { .. } | Prop::And(_)),
            "sva arithmetic AST: {:?}",
            named.prop
        );
    }
    let row: BTreeMap<String, u128> = [
        ("hist".to_string(), 5),
        ("count".to_string(), 5),
        ("d".to_string(), 2),
        ("x".to_string(), 6),
    ]
    .into_iter()
    .collect();
    for named in &props {
        assert_eq!(
            named.prop.eval(&[row.clone()], 0),
            Some(true),
            "sva arithmetic eval: {:?}",
            named.prop
        );
    }
    println!("prop/sva arithmetic: eval agrees, unguarded division refused by name");
}

#[test]
fn prop_arith_compile_agrees_with_eval() {
    if !solver_gate("prop_arith_compile_agrees_with_eval") {
        return;
    }
    // Compiled arithmetic predicate vs concrete evaluation
    // over the census sorts, directed rows incl. a negative
    // ghost value (BV64 two's complement row encoding).
    let enc = corpus_enc("BypassQueueCL");
    let reg = SpecRegistry::default();
    let p = parse_prop_str("hist == count", &reg).expect("prop");
    let compiled = p
        .compile_at(&enc.ts, 0, 1)
        .expect("compile arith prop over census");
    for (hist, count) in [(0i64, 0u32), (2, 2), (3, 2), (-1, 0)] {
        let row: BTreeMap<String, u128> = [
            ("hist".to_string(), hist as u64 as u128),
            ("count".to_string(), count as u128),
        ]
        .into_iter()
        .collect();
        let concrete = p.eval(&[row.clone()], 0);
        let mut q = Query::new();
        q.assert(compiled.clone());
        q.assert(Expr::eq(
            Expr::bv_var("hist@0", 64),
            Expr::bv(hist as u64 as u128, 64),
        ));
        q.assert(Expr::eq(
            Expr::bv_var("count@0", 32),
            Expr::bv(count as u128, 32),
        ));
        let leg = check_both(&q);
        assert_eq!(
            leg_sat(&leg),
            concrete == Some(true),
            "hist={hist} count={count}: compiled vs eval disagree: {}",
            leg_summary(&leg)
        );
    }
    println!("prop arithmetic compile/eval agree on directed rows");
}
