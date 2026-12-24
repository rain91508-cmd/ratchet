//! Tier 3 step 3 gates: VC generation machinery.
//!
//! The same `Contract` object feeds the SMT discharge
//! (pair-required, C2) and the Lean VC generator
//! (`ratchet_formal::vcgen`); agreement on the shared
//! fragment is: SMT proven + non-vacuous, generated Lean
//! statement compiles in `formal-lean` (committed
//! `GeneratedVc.lean`, byte-compared against regeneration
//! here), and the BypassQueue VCs are discharged by Lean
//! proof from the hand-written spike VCs. Mutation and
//! refusal negative controls below.

use ratchet_formal::contract::{conjuncts, discharge_contract, leg_sat};
use ratchet_formal::corpus::*;
use ratchet_formal::smt::Expr;
use ratchet_formal::vcgen::{
    expr_to_lean, generate_vc, spec_def_to_lean, GeneratedVc, LeafBinding, LeanTy, SpecBinding,
    VcConfig, VcForm,
};
use ratchet_formal::{solver_gate, Contract};

fn corpus_enc(name: &str) -> ratchet_formal::Encoded {
    let entry = STDLIB_CORPUS
        .iter()
        .find(|e| e.name == name)
        .unwrap_or_else(|| panic!("corpus entry {name}"));
    encode_corpus_entry(entry).unwrap_or_else(|e| panic!("encode {name}: {e}"))
}

fn contract_of(enc: &ratchet_formal::Encoded, method: &str) -> Contract {
    enc.contracts
        .iter()
        .find(|c| c.method == method)
        .unwrap_or_else(|| panic!("{}: no contract on {method}", enc.ts.name))
        .clone()
}

const ENQ_PHASE: &str = "(BypassQueue.enqPhase 4 (BypassQueue.commit 4 s) inp.enq)";
const DEQ_PHASE: &str = "(BypassQueue.deqPhase \
    (BypassQueue.enqPhase 4 (BypassQueue.commit 4 s) inp.enq).1 inp.deq)";

fn bypass_enq_cfg() -> VcConfig {
    let mut cfg = VcConfig::new(
        "BypassQueue.enq_vc_generated",
        "(s : BypassQueue.State) (inp : BypassQueue.Input) (v : Nat)",
    );
    cfg.form = VcForm::Theorem;
    cfg.invariant = Some("BypassQueue.QueueInvariant 4 s".into());
    cfg.called = "inp.enq = some v".into();
    cfg.step_eq = Some(format!("(BypassQueue.step 4 s inp).1 = {DEQ_PHASE}.1"));
    cfg.tick_invariant = Some("BypassQueue.QueueInvariant 4 (BypassQueue.step 4 s inp).1".into());
    cfg = cfg
        .bind(
            "pre:count",
            LeafBinding::nat("(BypassQueue.commit 4 s).count"),
        )
        .bind(
            "pre:hist",
            LeafBinding::int("(BypassQueue.commit 4 s).hist"),
        )
        .bind(
            "post:push_req.valid",
            LeafBinding::bool_(format!("{ENQ_PHASE}.1.push.isSome")),
        )
        .bind("post:hist", LeafBinding::int(format!("{ENQ_PHASE}.1.hist")))
        .bind("ok", LeafBinding::bool_(format!("{ENQ_PHASE}.2")))
        .spec(
            "queue_has_room",
            SpecBinding::new("BypassQueue.queueHasRoom", LeanTy::Prop)
                .params(vec![LeanTy::Nat, LeanTy::Nat]),
        )
        .spec(
            "queue_room",
            SpecBinding::new("BypassQueue.queueRoom", LeanTy::Nat)
                .params(vec![LeanTy::Nat, LeanTy::Nat]),
        );
    cfg.proof = Some(
        "  intro hI hR hcalled _hstep\n  \
         obtain ⟨hok, hpush, hhist, hroom, htick⟩ :=\n    \
         BypassQueue.enq_vc 4 (by omega) s inp v hI hcalled hR\n  \
         refine ⟨⟨?_, ?_, ?_, ?_⟩, htick⟩\n  \
         · exact hok\n  \
         · simp [hpush]\n  \
         · exact hhist\n  \
         · exact hroom"
            .into(),
    );
    cfg
}

fn bypass_deq_cfg() -> VcConfig {
    let mut cfg = VcConfig::new(
        "BypassQueue.deq_vc_generated",
        "(s : BypassQueue.State) (inp : BypassQueue.Input)",
    );
    cfg.form = VcForm::Theorem;
    cfg.invariant = Some("BypassQueue.QueueInvariant 4 s".into());
    cfg.called = "inp.deq = true".into();
    cfg.step_eq = Some(format!("(BypassQueue.step 4 s inp).1 = {DEQ_PHASE}.1"));
    cfg.tick_invariant = Some("BypassQueue.QueueInvariant 4 (BypassQueue.step 4 s inp).1".into());
    cfg = cfg
        .bind(
            "pre:count",
            LeafBinding::nat(format!("{ENQ_PHASE}.1.count")),
        )
        .bind("pre:hist", LeafBinding::int(format!("{ENQ_PHASE}.1.hist")))
        .bind(
            "post:pop_req.valid",
            LeafBinding::bool_(format!("{DEQ_PHASE}.1.pop")),
        )
        .bind("post:hist", LeafBinding::int(format!("{DEQ_PHASE}.1.hist")))
        // ok = derived readiness at the deq schedule point,
        // not ret.isSome (poison head is a totality
        // obligation, not acceptance).
        .bind(
            "ok",
            LeafBinding::bool_(format!("BypassQueue.deqReady {ENQ_PHASE}.1")),
        )
        .spec(
            "queue_nonempty",
            SpecBinding::new("BypassQueue.queueNonempty", LeanTy::Prop).params(vec![LeanTy::Nat]),
        );
    cfg.proof = Some(
        "  intro hI hR hcalled _hstep\n  \
         obtain ⟨_hret, hpop, hhist, htick⟩ :=\n    \
         BypassQueue.deq_vc 4 (by omega) s inp hI hcalled hR\n  \
         have hc : 0 < (BypassQueue.enqPhase 4 \
         (BypassQueue.commit 4 s) inp.enq).1.count := hR\n  \
         have hrdy : BypassQueue.deqReady \
         (BypassQueue.enqPhase 4 (BypassQueue.commit 4 s) \
         inp.enq).1 = true := by\n    \
         unfold BypassQueue.deqReady\n    simp [hc]\n  \
         exact ⟨⟨hrdy, hpop, hhist⟩, htick⟩"
            .into(),
    );
    cfg
}

fn ccfifo_enq_cfg() -> VcConfig {
    let mut cfg = VcConfig::new(
        "CcFifo.enq_vc_generated",
        "(pre post : CcFifo.State) (v : Nat) (attempt : Bool)",
    );
    // Binding correction (step 7): the attempt must bind
    // the enq input, and the batch capacity is part of the
    // invariant (init cap = 1); without either, the VC is
    // false as stated (inEnq = none / cap = 0 instances).
    cfg.form = VcForm::Theorem;
    cfg.invariant =
        Some("pre.count ≤ 4 ∧ pre.pushBatch.cap = 1".into());
    cfg.called = "attempt = true".into();
    cfg.step_eq = Some(
        "(CcFifo.enqAction 4).run { pre with inEnq := some v } \
         = .ok post"
            .into(),
    );
    cfg.proof = Some(
        "  intro hI hR _hcalled hstep\n  \
         obtain ⟨_hcount, hcap⟩ := hI\n  \
         obtain ⟨hroom, hbatch⟩ := hR\n  \
         have h := Proofs.ccfifo_enq_vc_generic 4 pre post v \
         hroom (by unfold batchHasRoom at hbatch; omega) hstep\n  \
         exact ⟨h.1, by unfold batchGrew; omega⟩"
            .into(),
    );
    cfg.bind("pre:count", LeafBinding::nat("pre.count"))
        .bind(
            "pre:push_batch.len",
            LeafBinding::int("(pre.pushBatch.len : Int)"),
        )
        .bind(
            "post:push_batch.len",
            LeafBinding::int("(post.pushBatch.len : Int)"),
        )
        .bind("ok", LeafBinding::bool_("post.outEnqOk"))
        .spec(
            "fifo_has_room",
            SpecBinding::new("fifoHasRoom", LeanTy::Prop).params(vec![LeanTy::Nat, LeanTy::Nat]),
        )
        .spec(
            "batch_has_room",
            SpecBinding::new("batchHasRoom", LeanTy::Prop).params(vec![LeanTy::Int]),
        )
        .spec(
            "batch_grew",
            SpecBinding::new("batchGrew", LeanTy::Prop).params(vec![LeanTy::Int, LeanTy::Int]),
        )
}

fn arbiter_recv_cfg() -> VcConfig {
    let mut cfg = VcConfig::new(
        "Arbiter.recv_vc_generated",
        "(pre post : Arbiter.State) (idx v : Nat) (attempt : Bool)",
    );
    cfg.invariant = Some("True".into());
    cfg.called = "attempt = true".into();
    cfg.step_eq = Some(
        "(Arbiter.recvAction idx).run \
         { pre with inRecv := fun i => if i = idx then some v else none } \
         = .ok post"
            .into(),
    );
    cfg = cfg
        .bind("arg:idx", LeafBinding::nat("idx"))
        .bind("ok", LeafBinding::bool_("post.outRecvOk idx"))
        .bind(
            "pre:req[idx].valid",
            LeafBinding::bool_("(pre.req idx).valid"),
        )
        .bind(
            "pre:req[idx].consumed",
            LeafBinding::bool_("(pre.req idx).consumed"),
        )
        .bind(
            "post:req[idx].valid",
            LeafBinding::bool_("(post.req idx).valid"),
        )
        .spec(
            "index_in_range",
            SpecBinding::new("indexInRange", LeanTy::Prop).params(vec![LeanTy::Nat, LeanTy::Nat]),
        )
        .spec(
            "slot_free",
            SpecBinding::new("slotFree", LeanTy::Prop).params(vec![LeanTy::Bool, LeanTy::Bool]),
        );
    cfg.form = VcForm::Theorem;
    cfg.proof = Some(
        "  intro _hI hR _hcalled hstep\n  \
         obtain ⟨hidx, hfree⟩ := hR\n  \
         have hfree2 : (pre.req idx).valid = false ∨ \
         (pre.req idx).consumed = true := by\n    \
         unfold slotFree at hfree\n    \
         cases hv : (pre.req idx).valid <;> simp [hv] at hfree ⊢ <;> exact hfree\n  \
         have h := Proofs.arbiter_recv_vc_generic 4 idx pre post v \
         hidx hfree2 hstep\n  \
         have hf : ∀ j : Nat, (j = idx) ∨ \
         (((post.req j).valid = (pre.req j).valid) ∧ \
         ((post.req j).consumed = (pre.req j).consumed)) := by\n    \
         intro j\n    \
         by_cases hi : j = idx\n    \
         · exact Or.inl hi\n    \
         · exact Or.inr (h.2.2 j hi)\n  \
         exact ⟨h.1, h.2.1, hf 0, hf 1, hf 2, hf 3⟩\n"
            .into(),
    );
    for i in 0..4 {
        cfg = cfg
            .bind(
                &format!("pre:req[{i}].valid"),
                LeafBinding::bool_(format!("(pre.req {i}).valid")),
            )
            .bind(
                &format!("pre:req[{i}].consumed"),
                LeafBinding::bool_(format!("(pre.req {i}).consumed")),
            )
            .bind(
                &format!("post:req[{i}].valid"),
                LeafBinding::bool_(format!("(post.req {i}).valid")),
            )
            .bind(
                &format!("post:req[{i}].consumed"),
                LeafBinding::bool_(format!("(post.req {i}).consumed")),
            );
    }
    cfg
}

/// Hierarchy snapshot binding for TopCL's forwarded
/// `send` interface: the callee is BypassQueueCL.deq, but
/// its schedule point is inside the flattened tick, after
/// COMMIT + source.send_once + stage.up_process +
/// stage.up_send (bypass enq). `pre` binds that snapshot
/// (`Top.preSend s`), `post` the tick boundary; `attempt`
/// binds the external input through `Top.step s attempt`
/// (not a free Bool: the CcFifo binding-defect shape).
/// Generic in base/limit, carried as state fields.
/// Snapshot invariant/pop/bypassed facts are reachable
/// from a boundary invariant
/// (`Top.preSend_queueInvariant`).
fn top_send_cfg() -> VcConfig {
    let mut cfg = VcConfig::new(
        "Top.send_vc_generated",
        "(base limit : Nat) (s pre post : Top.State) \
         (attempt : Bool)",
    );
    cfg.form = VcForm::Theorem;
    cfg.invariant = Some(
        "(s.base = base ∧ s.limit = limit ∧ \
         Top.preSend s = .ok pre ∧ \
         BypassQueue.QueueInvariant 4 pre.queue ∧ \
         pre.queue.pop = false ∧ \
         pre.queue.bypassed = false)"
            .into(),
    );
    cfg.called = "attempt = true".into();
    cfg.step_eq = Some("Top.step s attempt = .ok post".into());
    cfg.tick_invariant = Some(
        "(BypassQueue.QueueInvariant 4 post.queue ∧ \
         post.base = base ∧ post.limit = limit)"
            .into(),
    );
    cfg = cfg
        .bind("pre:count", LeafBinding::nat("pre.queue.count"))
        .bind("pre:hist", LeafBinding::int("pre.queue.hist"))
        .bind(
            "post:pop_req.valid",
            LeafBinding::bool_("post.queue.pop"),
        )
        .bind("post:hist", LeafBinding::int("post.queue.hist"))
        .bind(
            "ok",
            LeafBinding::bool_("BypassQueue.deqReady pre.queue"),
        )
        .spec(
            "queue_nonempty",
            SpecBinding::new("BypassQueue.queueNonempty", LeanTy::Prop)
                .params(vec![LeanTy::Nat]),
        );
    cfg.proof = Some(
        "  intro hI hR hcalled hstep\n  \
         obtain ⟨hbase, hlimit, hsnap, hIq, hpop, hbyp⟩ := hI\n  \
         rw [hcalled, Top.step_deq_decomp, hsnap] at hstep\n  \
         have h := Proofs.top_send_vc_generic base limit s pre \
         post hbase hlimit hsnap hIq hpop hbyp hR hstep\n  \
         exact ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2.1, \
         h.2.2.2.2.1, h.2.2.2.2.2⟩"
            .into(),
    );
    cfg
}

fn spec_def(
    contract: &Contract,
    source: &str,
    lean_name: &str,
    param_tys: &[LeanTy],
    return_ty: LeanTy,
    cfg: &VcConfig,
) -> String {
    let def = contract
        .spec_defs
        .iter()
        .find(|d| d.name.starts_with(&format!("spec__{source}__")))
        .unwrap_or_else(|| panic!("spec def {source} on {}", contract.name()));
    spec_def_to_lean(def, lean_name, param_tys, return_ty, cfg)
        .unwrap_or_else(|e| panic!("spec def {source}: {e}"))
}

/// Assemble the committed GeneratedVc.lean from the four
/// representative contracts. Byte-compared in the gate
/// test; regenerate with the ignored write test.
fn assemble_generated_file() -> String {
    let bypass = corpus_enc("BypassQueueCL");
    let enq = contract_of(&bypass, "enq");
    let deq = contract_of(&bypass, "deq");
    let ccfifo = corpus_enc("CcFifoCL");
    let fifo_enq = contract_of(&ccfifo, "enq");
    let arbiter = corpus_enc("ArbiterCL");
    let recv = contract_of(&arbiter, "recv");

    let enq_cfg = bypass_enq_cfg();
    let deq_cfg = bypass_deq_cfg();
    let fifo_cfg = ccfifo_enq_cfg();
    let recv_cfg = arbiter_recv_cfg();
    let top_cfg = top_send_cfg();

    let mut out = String::new();
    out.push_str(
        "import RatchetFormalLean.BypassQueue\n\
         import RatchetFormalLean.CcFifo\n\
         import RatchetFormalLean.Arbiter\n\
         import RatchetFormalLean.Top\n\
         import RatchetFormalLean.Proofs\n\n\
         /-!\n\
         GENERATED by Tier 3 VC generation \
         (`ratchet_formal::vcgen`,\n\
         `crates/ratchet-formal/tests/tier3_vcgen.rs`). \
         Do not edit:\n\
         regeneration is byte-compared in the formal suite. \
         See\n\
         `docs/FORMAL_TIER3_VCGEN.md`.\n\
         -/\n\n\
         namespace RatchetFormalLean.GeneratedVc\n\n",
    );
    // Spec definitions generated from the same Tier 2
    // FunDefs the SMT side emits as define-fun.
    for text in [
        spec_def(
            &enq,
            "queue_has_room",
            "queueHasRoomSpec",
            &[LeanTy::Nat, LeanTy::Nat],
            LeanTy::Prop,
            &enq_cfg,
        ),
        spec_def(
            &enq,
            "queue_room",
            "queueRoomSpec",
            &[LeanTy::Nat, LeanTy::Nat],
            LeanTy::Nat,
            &enq_cfg,
        ),
        spec_def(
            &deq,
            "queue_nonempty",
            "queueNonemptySpec",
            &[LeanTy::Nat],
            LeanTy::Prop,
            &deq_cfg,
        ),
        spec_def(
            &fifo_enq,
            "fifo_has_room",
            "fifoHasRoom",
            &[LeanTy::Nat, LeanTy::Nat],
            LeanTy::Prop,
            &fifo_cfg,
        ),
        spec_def(
            &fifo_enq,
            "batch_has_room",
            "batchHasRoom",
            &[LeanTy::Int],
            LeanTy::Prop,
            &fifo_cfg,
        ),
        spec_def(
            &fifo_enq,
            "batch_grew",
            "batchGrew",
            &[LeanTy::Int, LeanTy::Int],
            LeanTy::Prop,
            &fifo_cfg,
        ),
        spec_def(
            &recv,
            "index_in_range",
            "indexInRange",
            &[LeanTy::Nat, LeanTy::Nat],
            LeanTy::Prop,
            &recv_cfg,
        ),
        spec_def(
            &recv,
            "slot_free",
            "slotFree",
            &[LeanTy::Bool, LeanTy::Bool],
            LeanTy::Prop,
            &recv_cfg,
        ),
    ] {
        out.push_str(&text);
        out.push_str("\n\n");
    }
    for (contract, cfg) in [
        (&enq, &enq_cfg),
        (&deq, &deq_cfg),
        (&fifo_enq, &fifo_cfg),
        (&recv, &recv_cfg),
        // Forwarded interface: same callee contract object
        // (BypassQueue deq), hierarchy snapshot binding.
        (&deq, &top_cfg),
    ] {
        let vc: GeneratedVc = generate_vc(contract, cfg)
            .unwrap_or_else(|e| panic!("generate {}: {e}", contract.name()));
        out.push_str(&vc.lean);
        out.push_str("\n\n");
    }
    out.push_str("end RatchetFormalLean.GeneratedVc\n");
    out
}

#[test]
fn vcgen_generated_file_matches_committed() {
    let committed = include_str!("../../../formal-lean/RatchetFormalLean/GeneratedVc.lean");
    assert_eq!(
        assemble_generated_file(),
        committed,
        "GeneratedVc.lean drifted from generator output; \
         regenerate via the ignored vcgen_write_generated_file test"
    );
}

/// Regeneration entry point (explicit, ignored by default):
/// `cargo test -p ratchet-formal --test tier3_vcgen \
///   vcgen_write_generated_file -- --ignored`
#[test]
#[ignore]
fn vcgen_write_generated_file() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../formal-lean/RatchetFormalLean/GeneratedVc.lean"
    );
    std::fs::write(path, assemble_generated_file()).expect("write GeneratedVc.lean");
}

#[test]
fn vcgen_composition_projection() {
    let bypass = corpus_enc("BypassQueueCL");
    let enq = contract_of(&bypass, "enq");
    let vc = generate_vc(&enq, &bypass_enq_cfg()).expect("generate enq VC");
    // Requires is state-only: nothing caller-dischargeable,
    // named residue.
    assert_eq!(vc.caller_requires_lean, "True");
    assert_eq!(vc.requires_residue.len(), 1, "{:?}", vc.requires_residue);
    // Ensures projection keeps only `ok`; push validity and
    // queue_room are state, hist is ghost-private.
    assert!(
        vc.caller_ensures_lean.contains("enqPhase"),
        "{}",
        vc.caller_ensures_lean
    );
    assert_eq!(vc.ensures_dropped.len(), 3, "{:?}", vc.ensures_dropped);
    assert!(
        vc.ensures_dropped
            .iter()
            .any(|d| d.starts_with("ghost-private")),
        "{:?}",
        vc.ensures_dropped
    );

    let arbiter = corpus_enc("ArbiterCL");
    let recv = contract_of(&arbiter, "recv");
    let vc = generate_vc(&recv, &arbiter_recv_cfg()).expect("generate recv VC");
    // index_in_range is arg-only: caller obligation.
    assert!(
        vc.caller_requires_lean.contains("indexInRange"),
        "{}",
        vc.caller_requires_lean
    );
    assert_eq!(vc.requires_residue.len(), 1, "{:?}", vc.requires_residue);
    assert!(
        vc.caller_ensures_lean.contains("outRecvOk"),
        "{}",
        vc.caller_ensures_lean
    );
    // post valid + 4 quantified frame conjuncts dropped.
    assert_eq!(vc.ensures_dropped.len(), 5, "{:?}", vc.ensures_dropped);
}

#[test]
fn vcgen_refusals_by_name() {
    let bypass = corpus_enc("BypassQueueCL");
    let enq = contract_of(&bypass, "enq");

    // Unbound leaf.
    let mut cfg = bypass_enq_cfg();
    cfg.bindings.remove("post:hist");
    let e = generate_vc(&enq, &cfg).err().expect("unbound leaf refuses");
    assert!(e.contains("post:hist"), "{e}");

    // Axiom contract: assumed, no VC.
    let ax = enq.clone().axiom("planted_axiom");
    let e = generate_vc(&ax, &bypass_enq_cfg())
        .err()
        .expect("axiom refuses");
    assert!(e.contains("planted_axiom"), "{e}");

    // Unknown spec application.
    let mut cfg = bypass_enq_cfg();
    cfg.specs.remove("queue_has_room");
    let e = generate_vc(&enq, &cfg).err().expect("unknown spec refuses");
    assert!(e.contains("queue_has_room"), "{e}");

    // Signed comparison on a Nat abstraction.
    let cfg = bypass_enq_cfg();
    let e = expr_to_lean(
        &Expr::slt(Expr::bv_var("pre:count", 32), Expr::bv(4, 32)),
        &cfg,
    )
    .err()
    .expect("signed cmp on Nat refuses");
    assert!(e.contains("signed comparison"), "{e}");

    // Width change on a Nat abstraction.
    let e = expr_to_lean(&Expr::bv_var("pre:count", 32).zext(64), &cfg)
        .err()
        .expect("zext on Nat refuses");
    assert!(e.contains("zext"), "{e}");
}

/// Differential gate: same Contract objects, SMT discharge
/// (pair-required) vs generated Lean VC. BypassQueue Lean
/// side is discharged by proof in GeneratedVc.lean;
/// CcFifo/Arbiter Lean side is discharged by proof from
/// the generic theorems in Proofs.lean (step 7).
#[test]
fn vcgen_differential_smt_vs_generated() {
    if !solver_gate("vcgen_differential_smt_vs_generated") {
        return;
    }
    let bypass = corpus_enc("BypassQueueCL");
    let bypass_inv = bypass_queue_totality_invariant(4);
    let ccfifo = corpus_enc("CcFifoCL");
    let arbiter = corpus_enc("ArbiterCL");
    let cases: Vec<(&ratchet_formal::Encoded, Contract, Option<Expr>, VcConfig)> = vec![
        (
            &bypass,
            contract_of(&bypass, "enq"),
            Some(bypass_inv.clone()),
            bypass_enq_cfg(),
        ),
        (
            &bypass,
            contract_of(&bypass, "deq"),
            Some(bypass_inv),
            bypass_deq_cfg(),
        ),
        (
            &ccfifo,
            contract_of(&ccfifo, "enq"),
            Some(Expr::ule(Expr::bv_var("count", 32), Expr::bv(4, 32))),
            ccfifo_enq_cfg(),
        ),
        (
            &arbiter,
            contract_of(&arbiter, "recv"),
            None,
            arbiter_recv_cfg(),
        ),
        // TopCL forwarded send: SMT leg is the callee
        // contract discharge; Lean leg is the generated
        // hierarchy-snapshot VC (proof in GeneratedVc).
        (
            &bypass,
            contract_of(&bypass, "deq"),
            Some(bypass_queue_totality_invariant(4)),
            top_send_cfg(),
        ),
    ];
    for (enc, contract, inv, cfg) in &cases {
        let proof = discharge_contract(enc, contract, inv.as_ref())
            .unwrap_or_else(|e| panic!("{}: {e}", contract.name()));
        assert!(
            proof.proven() && proof.non_vacuous(),
            "{}: SMT side not proven/non-vacuous: {}",
            contract.name(),
            proof.summary()
        );
        let vc = generate_vc(contract, cfg)
            .unwrap_or_else(|e| panic!("{}: generate: {e}", contract.name()));
        assert!(vc.lean.contains(&cfg.name), "{}", vc.lean);
        println!(
            "{}: smt {} | lean vc {} ({} bytes)",
            contract.name(),
            proof.summary(),
            cfg.name,
            vc.lean.len()
        );
    }
}

/// Negative control: mutating the enq ensures ghost
/// conjunct (hist + 1 → hist + 2) changes the generated
/// goal and breaks SMT discharge (SAT leg), so the
/// generated goal is not vacuously dischargeable.
#[test]
fn vcgen_mutation_negative_control() {
    let bypass = corpus_enc("BypassQueueCL");
    let enq = contract_of(&bypass, "enq");
    let cfg = bypass_enq_cfg();
    let orig = generate_vc(&enq, &cfg).expect("generate orig");

    let mut parts = conjuncts(&enq.ensures);
    // Conjunct 2 is post(hist) = hist + 1.
    parts[2] = Expr::eq(
        Expr::bv_var("post:hist", 64),
        Expr::add(Expr::bv_var("pre:hist", 64), Expr::bv(2, 64)),
    );
    let mut mutated = enq.clone();
    mutated.ensures = Expr::and(parts);
    let mut_vc = generate_vc(&mutated, &cfg).expect("generate mutated");
    assert_ne!(orig.ensures_lean, mut_vc.ensures_lean);
    assert!(
        mut_vc.ensures_lean.contains("(2 : Int)"),
        "{}",
        mut_vc.ensures_lean
    );

    if !solver_gate("vcgen_mutation_negative_control") {
        return;
    }
    let inv = bypass_queue_totality_invariant(4);
    let proof = discharge_contract(&bypass, &mutated, Some(&inv)).expect("discharge mutated");
    assert!(
        !proof.proven(),
        "mutated contract must not prove: {}",
        proof.summary()
    );
    assert!(
        proof.ensures_legs.iter().any(|(_, leg)| leg_sat(leg)),
        "mutated ensures leg must be SAT: {}",
        proof.summary()
    );

    // TopCL forwarded-send mutation: hist - 1 -> hist - 2
    // changes the hierarchy-snapshot goal (Lean negative
    // control: Proofs.top_send_mutated_ensures_false).
    let deq = contract_of(&bypass, "deq");
    let top_cfg = top_send_cfg();
    let top_orig = generate_vc(&deq, &top_cfg).expect("generate top orig");
    let mut dparts = conjuncts(&deq.ensures);
    dparts[2] = Expr::eq(
        Expr::bv_var("post:hist", 64),
        Expr::sub(Expr::bv_var("pre:hist", 64), Expr::bv(2, 64)),
    );
    let mut dmut = deq.clone();
    dmut.ensures = Expr::and(dparts);
    let top_mut = generate_vc(&dmut, &top_cfg).expect("generate top mutated");
    assert_ne!(top_orig.ensures_lean, top_mut.ensures_lean);
    assert!(
        top_mut.ensures_lean.contains("pre.queue.hist"),
        "{}",
        top_mut.ensures_lean
    );
}
