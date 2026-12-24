//! Tier 2 gates: named spec definitions (define-fun form)
//! and bounded quantification.
//!
//! - Differential: define-fun contract form vs Tier 1
//!   expansion form agree under both solvers (xor UNSAT),
//!   corpus contracts discharge proven + non-vacuous with
//!   spec identity named in the verdict.
//! - ArbiterCL recv quantified frame contract: verdict
//!   identical to the pre-quantification per-index contract
//!   (same legs, proven); planted frame mutation caught.
//! - Planted spec-definition mutation caught; planted
//!   quantified invariant broken at one index caught.
//! - Refusals by name: dynamic range, shadowing (argument,
//!   nested bound variable), range cap, unbound index leaf;
//!   quantified state conjuncts are named residue/dropped
//!   at caller sites, arg-only quantified conjuncts project.

use ratchet_formal::contract::{
    caller_discharge, contract_at_site, discharge_contract, leg_sat, leg_summary, leg_unsat,
    Contract,
};
use ratchet_formal::corpus::*;
use ratchet_formal::prop::Prop;
use ratchet_formal::smt::{check_both, Query};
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

fn defs_map(c: &Contract) -> BTreeMap<String, ratchet_formal::FunDef> {
    c.spec_defs
        .iter()
        .map(|d| (d.name.clone(), d.clone()))
        .collect()
}

/// define-fun form and expansion form are the same predicate:
/// xor is UNSAT on both solvers, with the definitions
/// registered on the query.
fn assert_form_agreement(c: &Contract) {
    let defs = defs_map(c);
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

#[test]
fn tier2_define_fun_agreement_and_discharge() {
    if !solver_gate("tier2_define_fun_agreement_and_discharge") {
        return;
    }
    let cases: Vec<(&str, &str, Option<Expr>)> = vec![
        // enq/deq are #[total]: strengthened invariant.
        (
            "BypassQueueCL",
            "enq",
            Some(bypass_queue_totality_invariant(4)),
        ),
        (
            "BypassQueueCL",
            "deq",
            Some(bypass_queue_totality_invariant(4)),
        ),
        (
            "CcFifoCL",
            "enq",
            Some(Expr::ule(Expr::bv_var("count", 32), Expr::bv(4, 32))),
        ),
        ("ArbiterCL", "recv", None),
    ];
    for (comp, method, inv) in cases {
        let enc = corpus_enc(comp);
        let contract = contract_of(&enc, method).clone();
        assert!(
            !contract.spec_defs.is_empty() && !contract.specs_used.is_empty(),
            "{comp}.{method}: spec definitions/identity not recorded"
        );
        assert_form_agreement(&contract);
        let proof = discharge_contract(&enc, &contract, inv.as_ref())
            .unwrap_or_else(|e| panic!("{comp}.{method}: {e}"));
        println!("{comp}.{method}: {}", proof.summary());
        assert!(
            proof.proven() && proof.non_vacuous(),
            "{comp}.{method}: {}",
            proof.summary()
        );
        assert_eq!(proof.specs_used, contract.specs_used);
        assert!(
            proof.summary().contains("specs ["),
            "{comp}.{method}: spec identity not in verdict summary: {}",
            proof.summary()
        );
    }
}

#[test]
fn tier2_arbiter_quantified_frame_verdict_identity() {
    if !solver_gate("tier2_arbiter_quantified_frame_verdict_identity") {
        return;
    }
    let enc = corpus_enc("ArbiterCL");
    let contract = contract_of(&enc, "recv").clone();
    // Quantified frame unrolled: ensures mentions every
    // element's pre/post valid+consumed leaves.
    let mut vars = BTreeMap::new();
    contract.ensures.free_vars(&mut vars);
    for i in 0..4 {
        for leaf in [
            format!("pre:req[{i}].valid"),
            format!("post:req[{i}].valid"),
            format!("pre:req[{i}].consumed"),
            format!("post:req[{i}].consumed"),
        ] {
            assert!(vars.contains_key(&leaf), "frame leaf {leaf} missing");
        }
    }
    let proof = discharge_contract(&enc, &contract, None).expect("discharge quantified recv");
    println!("ArbiterCL.recv quantified: {}", proof.summary());
    assert!(proof.proven() && proof.non_vacuous(), "{}", proof.summary());
    assert_eq!(
        proof.ensures_legs.len(),
        4,
        "per-index legs preserved under quantified contract"
    );

    // Pre-quantification contract form (Tier 1 ensures):
    // same legs, same verdict.
    let sources = stdlib_sources("lib");
    let old: Vec<String> = sources
        .iter()
        .map(|src| {
            src.replace(
                "#[ensures(ok && post(self.req[idx].valid()) && forall(i, 0..N, i == idx || (post(self.req[i].valid()) == self.req[i].valid() && post(self.req[i].consumed()) == self.req[i].consumed())))]",
                "#[ensures(ok && post(self.req[idx].valid()))]",
            )
        })
        .collect();
    assert!(
        old.iter().any(|s| s.contains("#[ensures(ok && post(self.req[idx].valid()))]")),
        "old-form replacement did not apply"
    );
    let refs: Vec<&str> = old.iter().map(|s| s.as_str()).collect();
    let old_enc = encode(&refs, &corpus_config("ArbiterCL")).expect("encode old-form ArbiterCL");
    let old_contract = contract_of(&old_enc, "recv").clone();
    let old_proof =
        discharge_contract(&old_enc, &old_contract, None).expect("discharge old-form recv");
    println!("ArbiterCL.recv old form: {}", old_proof.summary());
    assert!(old_proof.proven() && old_proof.non_vacuous());
    assert_eq!(proof.ensures_legs.len(), old_proof.ensures_legs.len());

    // Planted frame mutation: other slots flip valid.
    let bad: Vec<String> = sources
        .iter()
        .map(|src| {
            src.replace(
                "post(self.req[i].valid()) == self.req[i].valid()",
                "post(self.req[i].valid()) != self.req[i].valid()",
            )
        })
        .collect();
    let refs: Vec<&str> = bad.iter().map(|s| s.as_str()).collect();
    let bad_enc = encode(&refs, &corpus_config("ArbiterCL")).expect("encode mutated ArbiterCL");
    let bad_contract = contract_of(&bad_enc, "recv").clone();
    let bad_proof =
        discharge_contract(&bad_enc, &bad_contract, None).expect("discharge mutated recv");
    println!("ArbiterCL.recv mutated frame: {}", bad_proof.summary());
    assert!(
        !bad_proof.proven(),
        "mutated quantified frame must not prove: {}",
        bad_proof.summary()
    );
    assert!(
        bad_proof.ensures_legs.iter().any(|(_, l)| leg_sat(l)),
        "mutated frame must SAT on both solvers: {}",
        bad_proof.summary()
    );
}

#[test]
fn tier2_planted_spec_mutation_caught() {
    if !solver_gate("tier2_planted_spec_mutation_caught") {
        return;
    }
    // batch_grew mutated to post == pre + 2: CcFifo enq
    // ensures must fail (the batch grows by exactly one).
    // (A weakened requires spec would be masked by the
    // called => ok legality constraint; the ensures-side
    // spec definition is the honest mutation target.)
    let sources = stdlib_sources("fifo_flagship");
    let bad: Vec<String> = sources
        .iter()
        .map(|src| src.replace("post_len == pre_len + 1", "post_len == pre_len + 2"))
        .collect();
    assert!(bad.iter().any(|s| s.contains("post_len == pre_len + 2")));
    let refs: Vec<&str> = bad.iter().map(|s| s.as_str()).collect();
    let enc = encode(&refs, &corpus_config("CcFifoCL")).expect("encode mutated CcFifoCL");
    let contract = contract_of(&enc, "enq").clone();
    let inv = Expr::ule(Expr::bv_var("count", 32), Expr::bv(4, 32));
    let proof = discharge_contract(&enc, &contract, Some(&inv)).expect("discharge mutated enq");
    println!("CcFifoCL.enq mutated spec: {}", proof.summary());
    assert!(!proof.proven(), "mutated spec must not prove");
    assert!(proof.ensures_legs.iter().any(|(_, l)| leg_sat(l)));
}

const FAMILY_PLANT: &str = "
use ratchet::{cl_component, cl_impl, invariant, Pending};
#[invariant(forall(i, 0..4, !req[i].valid))]
#[cl_component(synth)]
pub struct PlantCL {
    #[pending] pub req: Vec<Pending<u8>>,
    #[state] pub count: u32,
}
impl PlantCL {
    pub fn construct() -> Self {
        let mut s = Self::cl_new();
        s.req = (0..4).map(|_| Pending::new()).collect();
        s
    }
}
#[cl_impl] impl PlantCL {
    #[callee] pub fn go(&mut self, v: u8) { self.req[2].set(v); }
}";

#[test]
fn tier2_quantified_invariant_planted_break() {
    if !solver_gate("tier2_quantified_invariant_planted_break") {
        return;
    }
    let enc = encode(&[FAMILY_PLANT], &EncodeConfig::new("PlantCL").field_len("req", 4))
        .expect("encode plant");
    let inv = enc.invariant.clone().expect("invariant parsed");
    // Unrolled to one leaf per element.
    let mut leaves = std::collections::BTreeSet::new();
    inv.leaves(&mut leaves);
    for i in 0..4 {
        assert!(
            leaves.contains(&format!("req[{i}].valid")),
            "invariant leaf req[{i}].valid missing: {leaves:?}"
        );
    }
    // Broken at index 2 after one tick: BMC finds it.
    let compiled = inv.compile_at(&enc.ts, 0, 2).expect("compile invariant");
    let leg = enc.ts.bmc(2, &compiled.not());
    println!("quantified invariant BMC: {}", leg_summary(&leg));
    assert!(
        leg_sat(&leg),
        "planted quantified-invariant break must SAT: {}",
        leg_summary(&leg)
    );
    // Concrete evaluator agrees on a trace row.
    let mut row = BTreeMap::new();
    for i in 0..4 {
        row.insert(format!("req[{i}].valid"), (i == 2) as u128);
    }
    assert_eq!(inv.eval(&[row], 0), Some(false));
}

#[test]
fn tier2_quantifier_refusals_by_name() {
    let plant = |attr: &str| {
        format!(
            "use ratchet::{{cl_component, cl_impl, Pending}};
             #[cl_component(synth)]
             pub struct PlantCL {{ #[state] pub count: u32, #[pending] pub req: Pending<u8> }}
             #[cl_impl] impl PlantCL {{
                 #[callee] {attr} pub fn go(&mut self, v: u8) {{ self.req.set(v); }}
             }}"
        )
    };
    let err = |src: &str| {
        encode(
            &[src],
            &EncodeConfig::new("PlantCL").field_len("req", 4),
        )
        .err()
        .expect("must refuse by name")
    };
    // Dynamic range bound (method argument).
    let e = err(&plant("#[requires(forall(i, 0..v, self.count > i))]"));
    assert!(e.contains("dynamic quantification range"), "{e}");
    // Bound variable shadows method argument.
    let e = err(&plant("#[requires(forall(v, 0..4, self.count > v))]"));
    assert!(e.contains("shadows"), "{e}");
    // Nested quantification shadows bound variable.
    let e = err(&plant(
        "#[requires(forall(i, 0..4, forall(i, 0..4, self.count > i)))]",
    ));
    assert!(e.contains("shadows"), "{e}");
    // Range cap.
    let e = err(&plant("#[requires(forall(i, 0..2000, self.count > i))]"));
    assert!(e.contains("cap"), "{e}");
    // Unbound index leaf.
    let e = err(&plant("#[requires(forall(i, 0..4, self.req[j].valid()))]"));
    assert!(e.contains("dynamic index `j`"), "{e}");
    // Dynamic range in invariant (property surface).
    let src = FAMILY_PLANT.replace("0..4", "0..count");
    let e = err(&src);
    assert!(e.contains("dynamic quantification range"), "{e}");
    // Shadowed bound variable in invariant.
    let src = FAMILY_PLANT.replace(
        "forall(i, 0..4, !req[i].valid)",
        "forall(i, 0..4, forall(i, 0..4, !req[i].valid))",
    );
    let e = err(&src);
    assert!(e.contains("shadowed"), "{e}");
    println!("quantifier refusals: all named");
}

#[test]
fn tier2_quantified_projection_at_site() {
    if !solver_gate("tier2_quantified_projection_at_site") {
        return;
    }
    // Spec-application residue: BypassQueueCL.enq requires is
    // a spec application over callee state; at the IncrStage
    // site it is named residue, not assumed.
    let stage = corpus_enc("IncrStage");
    let queue = corpus_enc("BypassQueueCL");
    let enq = contract_of(&queue, "enq").clone();
    let site = stage
        .caller_sites
        .iter()
        .find(|s| s.field == "send")
        .expect("send site");
    let sc = contract_at_site(site, &enq).expect("enq at site");
    assert_eq!(sc.requires_residue.len(), 1, "{:?}", sc.requires_residue);
    assert!(
        sc.requires_residue[0].contains("spec__queue_has_room"),
        "residue names the spec application: {:?}",
        sc.requires_residue
    );
    // queue_room is the Tier 2 value-spec demonstration in
    // the enq ensures; queue_has_room is the requires spec.
    assert_eq!(
        sc.specs_used,
        vec!["queue_has_room".to_string(), "queue_room".to_string()]
    );

    // Quantified conjuncts: arg-only projects, state-mentioning
    // instances are named residue (requires) / dropped
    // (ensures), one per unrolled element.
    let consumer = "
use ratchet::{cl_component, cl_impl, Pending};
#[cl_component(synth)]
pub struct ConsumerCL {
    #[pending] pub req: Pending<u64>,
    #[state] pub count: u64,
}
#[cl_impl] impl ConsumerCL {
    #[callee]
    #[requires(msg < 100 && forall(i, 0..4, self.count > i))]
    #[ensures(ok && forall(i, 0..4, msg > i) && forall(i, 0..4, post(self.count) > i))]
    pub fn recv(&mut self, msg: u64) { self.req.set(msg); }
}";
    let producer = "
use ratchet::{cl_component, cl_impl, Caller};
#[cl_component(synth)]
pub struct ProducerCL {
    #[caller] pub send: Caller<u64, ()>,
}
#[cl_impl] impl ProducerCL {
    #[once] pub fn go(&mut self) {
        assert!(self.send.try_call(42).is_some());
    }
}";
    let consumer_enc =
        encode(&[consumer], &EncodeConfig::new("ConsumerCL")).expect("encode consumer");
    let contract = contract_of(&consumer_enc, "recv").clone();
    let producer_enc =
        encode(&[producer], &EncodeConfig::new("ProducerCL")).expect("encode producer");
    let site = producer_enc
        .caller_sites
        .iter()
        .find(|s| s.field == "send")
        .expect("send site");
    let sc = contract_at_site(site, &contract).expect("quantified contract at site");
    assert_eq!(
        sc.requires_residue.len(),
        4,
        "one named residue per quantified state instance: {:?}",
        sc.requires_residue
    );
    assert_eq!(
        sc.ensures_dropped.len(),
        4,
        "one named drop per quantified state instance: {:?}",
        sc.ensures_dropped
    );
    // Arg-only quantified ensures projected: assumption
    // mentions the site argument; caller obligation (42<100)
    // discharges under it.
    let leg = caller_discharge(&producer_enc, None, &[sc]);
    println!("quantified projection caller discharge: {}", leg_summary(&leg));
    assert!(leg_unsat(&leg), "{}", leg_summary(&leg));
}

#[test]
fn tier2_sva_quantification() {
    let props = ratchet::sva! {
        census(req, count);
        assert property (@(posedge clk) forall(i, 0..4, !req[i].valid));
        assert property (@(posedge clk) exists(i, 0..4, req[i].valid) |-> count > 0);
        assert property (@(posedge clk) forall(i, 0..=1, i < 2 || req[i].valid));
    };
    assert_eq!(props.len(), 3);
    assert_eq!(
        props[0].prop,
        Prop::And(vec![
            Prop::Not(Box::new(Prop::leaf("req[0].valid"))),
            Prop::Not(Box::new(Prop::leaf("req[1].valid"))),
            Prop::Not(Box::new(Prop::leaf("req[2].valid"))),
            Prop::Not(Box::new(Prop::leaf("req[3].valid"))),
        ])
    );
    // Constant-folded bound comparison: i<2 always true.
    assert_eq!(
        props[2].prop,
        Prop::And(vec![Prop::Or(vec![Prop::And(vec![]), Prop::leaf("req[0].valid")]),
                       Prop::Or(vec![Prop::And(vec![]), Prop::leaf("req[1].valid")])])
    );
    // Concrete evaluation of the quantified property.
    let mut row = BTreeMap::new();
    for i in 0..4 {
        row.insert(format!("req[{i}].valid"), (i == 1) as u128);
    }
    row.insert("count".to_string(), 3);
    assert_eq!(props[0].prop.eval(&[row.clone()], 0), Some(false));
    assert_eq!(props[1].prop.eval(&[row], 0), Some(true));
    println!("sva! quantification: unrolls, folds, evaluates");
}

#[test]
fn tier2_combinator_define_fun_query() {
    if !solver_gate("tier2_combinator_define_fun_query") {
        return;
    }
    // Combinator spec as named definition on a query:
    // room(count,4) with count=4 is false; xor with the
    // expansion form is UNSAT.
    use ratchet_formal::spec::SpecPredicate;
    let room = SpecPredicate::new(
        "room",
        vec![
            ("count".into(), Sort::Bv(32), false),
            ("cap".into(), Sort::Bv(32), false),
        ],
        Expr::ult(Expr::bv_var("count", 32), Expr::bv_var("cap", 32)),
    )
    .expect("spec");
    let app = room
        .call(vec![Expr::bv_var("count", 32), Expr::bv(4, 32)])
        .expect("call");
    let expanded = room
        .expand(vec![Expr::bv_var("count", 32), Expr::bv(4, 32)])
        .expect("expand");
    let mut q = Query::new();
    q.define(room.fun_def());
    q.assert(Expr::or(vec![
        Expr::and(vec![app.clone(), expanded.clone().not()]),
        Expr::and(vec![app.not(), expanded]),
    ]));
    let leg = check_both(&q);
    assert!(leg_unsat(&leg), "{}", leg_summary(&leg));
    // SMT-LIB carries the define-fun.
    let text = q.to_smtlib();
    assert!(text.contains("(define-fun spec__room__"), "{text}");
    println!("combinator define-fun query: agreement + emission");
}

#[test]
fn tier2_corpus_encoding_diff_scope() {
    // Encoding diff scope over the 60-entry corpus: spec
    // definitions (define-fun form) appear exactly on the
    // three rewritten components; every other contract is
    // application-free, so its encoding is unchanged.
    let mut with_specs: Vec<String> = Vec::new();
    let mut encoded = 0usize;
    for entry in STDLIB_CORPUS {
        let enc = match encode_corpus_entry(entry) {
            Ok(enc) => enc,
            Err(_) => continue, // FpDivSqrtCL refusal, census-pinned elsewhere
        };
        encoded += 1;
        for c in &enc.contracts {
            let mut apps = Vec::new();
            c.requires.app_names(&mut apps);
            c.ensures.app_names(&mut apps);
            if !apps.is_empty() || !c.spec_defs.is_empty() {
                assert!(
                    !c.spec_defs.is_empty() && !c.specs_used.is_empty(),
                    "{}.{}: applications without definitions/identity",
                    c.component,
                    c.method
                );
                if !with_specs.contains(&c.component) {
                    with_specs.push(c.component.clone());
                }
            }
        }
    }
    assert_eq!(encoded, 59, "census 59/60 encode");
    with_specs.sort();
    assert_eq!(
        with_specs,
        vec![
            "ArbiterCL".to_string(),
            "BypassQueueCL".to_string(),
            "CcFifoCL".to_string(),
            // Hierarchy tops carry rewritten subcomponent
            // contracts through flattening.
            "TopCL".to_string(),
            "TopPipelineCL".to_string()
        ],
        "define-fun form scoped to rewritten contracts only"
    );
    println!("corpus encoding diff scope: {with_specs:?} only");
}
