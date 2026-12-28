//! Tier 3 step 4 gates: Lean spec definitions on the
//! contract surface (`lean_spec("Qualified.Name", args..)`).
//!
//! - `BypassQueue.QueueInvariant` referenced from an
//!   ensures predicate end-to-end: census-validated
//!   against `formal-lean` (name, signature, definition
//!   hash in the verdict identity), generated VC emitted
//!   by qualified name and discharged by Lean proof in
//!   `GeneratedSpecSurface.lean` (byte-compared here,
//!   axiom-gated in `formal-lean/AxiomGate.lean`).
//! - A Lean spec whose body is in fragment
//!   (`queueHasRoom`) gets its SMT `define-fun` form
//!   generated from the same Lean definition and
//!   discharges pair-required on the SMT path.
//! - `QueueInvariant` has no SMT form: SMT discharge
//!   refuses by name while the Lean path discharges.
//! - Hash-mutation control: a mutated definition changes
//!   the identity and invalidates a recorded verdict.
//! - Census refusals: unknown name, arity/type mismatch;
//!   `sva!` surface refusal by name.

use ratchet_formal::contract::{discharge_contract, lower_contract_expr, ContractCensus};
use ratchet_formal::corpus::*;
use ratchet_formal::leanspec::{
    lean_spec_smt_form, LeanSpecRegistry,
};
use ratchet_formal::prop::parse_prop_str;
use ratchet_formal::spec::SpecRegistry;
use ratchet_formal::vcgen::{
    generate_vc, LeafBinding, LeanSpecBinding, LeanTy, SpecBinding, VcConfig, VcForm,
};
use ratchet_formal::{solver_gate, Contract};
use std::collections::BTreeMap;
use std::path::Path;

const QUEUE_INVARIANT: &str = "RatchetFormalLean.BypassQueue.QueueInvariant";
const QUEUE_HAS_ROOM: &str = "RatchetFormalLean.BypassQueue.queueHasRoom";
const ENQ_PHASE: &str = "(BypassQueue.enqPhase 4 (BypassQueue.commit 4 s) inp.enq)";
const DEQ_PHASE: &str = "(BypassQueue.deqPhase \
    (BypassQueue.enqPhase 4 (BypassQueue.commit 4 s) inp.enq).1 inp.deq)";

fn registry() -> LeanSpecRegistry {
    let dir = Path::new(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../formal-lean/RatchetFormalLean"
    ));
    LeanSpecRegistry::scan_dir(dir).expect("scan formal-lean")
}

fn corpus_enc(name: &str) -> ratchet_formal::Encoded {
    let entry = STDLIB_CORPUS
        .iter()
        .find(|e| e.name == name)
        .unwrap_or_else(|| panic!("corpus entry {name}"));
    encode_corpus_entry(entry).unwrap_or_else(|e| panic!("encode {name}: {e}"))
}

fn empty_census() -> ContractCensus {
    ContractCensus {
        args: BTreeMap::new(),
        ret: Vec::new(),
        state: BTreeMap::new(),
        consts: BTreeMap::new(),
        family_param: None,
        batch_fields: Vec::new(),
        slot_fields: Vec::new(),
        ghost_leaves: Vec::new(),
        specs: SpecRegistry::default(),
        ..Default::default()
    }
}

/// Lower an ensures predicate from surface text, as the
/// encoder census does for `#[ensures(..)]`.
fn lower_ensures(text: &str) -> (ratchet_formal::Expr, Vec<String>) {
    let expr: syn::Expr = syn::parse_str(text).expect("parse ensures");
    let (pred, _defs, used, _guards, _dts) =
        lower_contract_expr(&expr, &empty_census(), true, "specsurface test")
            .expect("lower ensures");
    (pred, used)
}

/// BypassQueue enq contract whose ensures references the
/// Lean `QueueInvariant` definition from the surface.
fn enq_queue_invariant_contract() -> Contract {
    let enc = corpus_enc("BypassQueueCL");
    let mut contract = enc
        .contracts
        .iter()
        .find(|c| c.method == "enq")
        .expect("enq contract")
        .clone();
    let (ensures, used) = lower_ensures(
        "ok && lean_spec(\"RatchetFormalLean.BypassQueue.QueueInvariant\", 4, post_state)",
    );
    contract.ensures = ensures;
    for u in used {
        if !contract.specs_used.contains(&u) {
            contract.specs_used.push(u);
        }
    }
    contract
}

fn enq_queue_invariant_cfg(reg: &LeanSpecRegistry) -> VcConfig {
    let param_tys = vec![LeanTy::Nat, LeanTy::Custom("State".into())];
    let identity = reg
        .validate(QUEUE_INVARIANT, &param_tys, LeanTy::Prop)
        .expect("validate QueueInvariant binding");
    let mut cfg = VcConfig::new(
        "BypassQueue.enq_queue_invariant_vc",
        "(s : BypassQueue.State) (inp : BypassQueue.Input) (v : Nat)",
    );
    cfg.form = VcForm::Theorem;
    cfg.invariant = Some("BypassQueue.QueueInvariant 4 s".into());
    cfg.called = "inp.enq = some v".into();
    cfg.step_eq = Some(format!("(BypassQueue.step 4 s inp).1 = {DEQ_PHASE}.1"));
    cfg = cfg
        .bind("pre:count", LeafBinding::nat("(BypassQueue.commit 4 s).count"))
        .bind("ok", LeafBinding::bool_(format!("{ENQ_PHASE}.2")))
        .bind(
            "post:state",
            LeafBinding::custom("(BypassQueue.step 4 s inp).1", "State"),
        )
        .spec(
            "queue_has_room",
            SpecBinding::new("BypassQueue.queueHasRoom", LeanTy::Prop)
                .params(vec![LeanTy::Nat, LeanTy::Nat]),
        )
        .lean_spec(
            QUEUE_INVARIANT,
            LeanSpecBinding {
                param_tys,
                return_ty: LeanTy::Prop,
                identity,
            },
        );
    cfg.proof = Some(
        "  intro hI hR hcalled _hstep\n  \
         obtain ⟨hok, _hpush, _hhist, _hroom, htick⟩ :=\n    \
         BypassQueue.enq_vc 4 (by omega) s inp v hI hcalled hR\n  \
         exact ⟨hok, htick⟩"
            .into(),
    );
    cfg
}

fn assemble_generated_file() -> String {
    let reg = registry();
    let contract = enq_queue_invariant_contract();
    let cfg = enq_queue_invariant_cfg(&reg);
    let vc = generate_vc(&contract, &cfg).expect("generate QueueInvariant VC");
    let mut out = String::new();
    out.push_str("import RatchetFormalLean.BypassQueue\n\n");
    out.push_str(
        "/-!\nGENERATED by Tier 3 spec surface integration\n\
         (`ratchet_formal::vcgen` + `leanspec`,\n\
         `crates/ratchet-formal/tests/tier3_specsurface.rs`).\n\
         Do not edit: regeneration is byte-compared in the\n\
         formal suite. See `docs/FORMAL_TIER3_SPECSURFACE.md`.\n-/\n\n",
    );
    out.push_str("namespace RatchetFormalLean.GeneratedSpecSurface\n\n");
    out.push_str(&vc.lean);
    out.push_str("\n\nend RatchetFormalLean.GeneratedSpecSurface\n");
    out
}

#[test]
fn specsurface_generated_file_matches_committed() {
    let committed =
        include_str!("../../../formal-lean/RatchetFormalLean/GeneratedSpecSurface.lean");
    assert_eq!(
        assemble_generated_file(),
        committed,
        "GeneratedSpecSurface.lean drifted from generator output; \
         regenerate via the ignored specsurface_write_generated_file test"
    );
}

/// Regeneration entry point (explicit, ignored by default).
#[test]
#[ignore]
fn specsurface_write_generated_file() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../formal-lean/RatchetFormalLean/GeneratedSpecSurface.lean"
    );
    std::fs::write(path, assemble_generated_file())
        .expect("write GeneratedSpecSurface.lean");
}

#[test]
fn specsurface_queue_invariant_end_to_end() {
    let reg = registry();
    let def = reg.get(QUEUE_INVARIANT).expect("QueueInvariant in census");
    assert_eq!(def.return_ty, "Prop");
    assert_eq!(def.params.len(), 2);
    let contract = enq_queue_invariant_contract();
    assert!(
        contract
            .specs_used
            .contains(&format!("lean:{QUEUE_INVARIANT}")),
        "specs_used: {:?}",
        contract.specs_used
    );
    let cfg = enq_queue_invariant_cfg(&reg);
    let vc = generate_vc(&contract, &cfg).expect("generate VC");
    // Reference emitted by qualified name, identity recorded.
    assert!(
        vc.ensures_lean.contains(QUEUE_INVARIANT),
        "ensures: {}",
        vc.ensures_lean
    );
    assert_eq!(vc.lean_specs_used, vec![def.identity()]);
    reg.check_identity(&def.identity())
        .expect("identity current");
    println!(
        "BypassQueueCL.enq lean-spec ensures: {} | identity {}",
        vc.ensures_lean, def.identity()
    );
}

#[test]
fn specsurface_no_smt_form_refuses_by_name() {
    if !solver_gate("specsurface_no_smt_form_refuses_by_name") {
        return;
    }
    let reg = registry();
    let def = reg.get(QUEUE_INVARIANT).expect("def");
    // No SMT form can be generated from the definition.
    let err = lean_spec_smt_form(def).expect_err("QueueInvariant has no SMT form");
    assert!(err.contains("no SMT form"), "{err}");
    assert!(err.contains("State"), "{err}");
    // And SMT discharge of the contract refuses by name,
    // while the Lean VC above discharges.
    let enc = corpus_enc("BypassQueueCL");
    let contract = enq_queue_invariant_contract();
    let inv = bypass_queue_totality_invariant(4);
    let err = match discharge_contract(&enc, &contract, Some(&inv)) {
        Ok(proof) => panic!("SMT discharge must refuse by name, got {}", proof.summary()),
        Err(e) => e,
    };
    assert!(err.contains(QUEUE_INVARIANT), "{err}");
    assert!(err.contains("no SMT form"), "{err}");
    println!("SMT refusal: {err}");
}

#[test]
fn specsurface_smt_form_from_lean_definition_discharges() {
    if !solver_gate("specsurface_smt_form_from_lean_definition") {
        return;
    }
    let reg = registry();
    let def = reg.get(QUEUE_HAS_ROOM).expect("queueHasRoom in census");
    let form = lean_spec_smt_form(def).expect("queueHasRoom SMT form");
    assert_eq!(form.params.len(), 2);
    // Enq contract with ensures referencing the Lean spec;
    // SMT form registered from the same definition.
    let enc = corpus_enc("BypassQueueCL");
    let mut contract = enc
        .contracts
        .iter()
        .find(|c| c.method == "enq")
        .expect("enq contract")
        .clone();
    let (ensures, used) =
        lower_ensures("ok && lean_spec(\"RatchetFormalLean.BypassQueue.queueHasRoom\", 0, 4)");
    contract.ensures = ensures;
    for u in used {
        if !contract.specs_used.contains(&u) {
            contract.specs_used.push(u);
        }
    }
    let contract = contract.with_lean_spec_smt_form(form);
    let inv = bypass_queue_totality_invariant(4);
    let proof = discharge_contract(&enc, &contract, Some(&inv))
        .expect("discharge with SMT form from Lean definition");
    assert!(
        proof.proven() && proof.non_vacuous(),
        "not proven/non-vacuous: {}",
        proof.summary()
    );
    println!("queueHasRoom SMT form discharge: {}", proof.summary());
}

#[test]
fn specsurface_hash_mutation_invalidates_verdict() {
    let reg = registry();
    let def = reg.get(QUEUE_INVARIANT).expect("def").clone();
    let identity = def.identity();
    reg.check_identity(&identity).expect("current identity");
    // Mutate the definition body in a fresh registry.
    let mut mutated = LeanSpecRegistry::default();
    mutated.scan_source(
        "namespace RatchetFormalLean.BypassQueue\n\
         def QueueInvariant (n : Nat) (s : State) : Prop :=\n  \
         s.count ≤ n\n\
         end RatchetFormalLean.BypassQueue\n",
        "mutation control",
    );
    let err = mutated
        .check_identity(&identity)
        .expect_err("mutated definition must invalidate the verdict");
    assert!(err.contains("invalidated"), "{err}");
    assert!(err.contains(QUEUE_INVARIANT), "{err}");
    println!("mutation control: {err}");
}

#[test]
fn specsurface_census_refusals() {
    let reg = registry();
    // Unknown name.
    let err = reg
        .validate("RatchetFormalLean.BypassQueue.noSuchSpec", &[], LeanTy::Prop)
        .expect_err("unknown spec");
    assert!(err.contains("not found"), "{err}");
    // Arity mismatch.
    let err = reg
        .validate(QUEUE_INVARIANT, &[LeanTy::Nat], LeanTy::Prop)
        .expect_err("arity");
    assert!(err.contains("argument"), "{err}");
    // Type mismatch.
    let err = reg
        .validate(
            QUEUE_INVARIANT,
            &[LeanTy::Int, LeanTy::Custom("State".into())],
            LeanTy::Prop,
        )
        .expect_err("type mismatch");
    assert!(err.contains("argument 0"), "{err}");
    // Return mismatch.
    let err = reg
        .validate(
            QUEUE_HAS_ROOM,
            &[LeanTy::Nat, LeanTy::Nat],
            LeanTy::Nat,
        )
        .expect_err("return mismatch");
    assert!(err.contains("returns"), "{err}");
    // VC generation without a census-validated binding.
    let contract = enq_queue_invariant_contract();
    let mut cfg = enq_queue_invariant_cfg(&reg);
    cfg.lean_specs.clear();
    let err = generate_vc(&contract, &cfg).expect_err("unbound lean spec");
    assert!(err.contains(QUEUE_INVARIANT), "{err}");
}

#[test]
fn specsurface_sva_refuses_by_name() {
    let err = parse_prop_str(
        "lean_spec(\"RatchetFormalLean.BypassQueue.QueueInvariant\", 4, post_state)",
        &SpecRegistry::default(),
    )
    .expect_err("sva! lean_spec must refuse by name");
    assert!(err.contains("lean_spec"), "{err}");
    println!("sva refusal: {err}");
}
