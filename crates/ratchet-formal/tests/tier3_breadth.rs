//! Tier 3 binding/proofs breadth gates: generated VCs +
//! Lean proofs for the remaining corpus contracts.
//!
//! Binding tables are census-computed: leaf indices come
//! from the encoder state/input/output census (extended
//! census order: state, inputs, outputs), the action-body
//! index from the encoder action programs, and the
//! transcribed readiness (`ok`) formula is gated against
//! the encoder method-summary readiness string exactly.
//! The same Contract objects discharge SMT-side
//! (pair-required) in the differential test; Lean verdicts
//! are `lean` class, never conflated with SMT counts.
//! See `docs/FORMAL_TIER3_PROOFS.md` breadth addendum.

use ratchet_formal::contract::{conjuncts, discharge_contract, leg_sat};
use ratchet_formal::corpus::*;
use ratchet_formal::smt::Expr;
use ratchet_formal::vcgen::{generate_vc, LeafBinding, VcConfig, VcForm};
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

/// Extended-census index of a boundary state leaf.
fn sidx(enc: &ratchet_formal::Encoded, name: &str) -> usize {
    enc.ts
        .state
        .iter()
        .position(|v| v.name == name)
        .unwrap_or_else(|| panic!("{}: no state leaf {name}", enc.ts.name))
}

/// Extended-census index of a cycle input leaf.
fn iidx(enc: &ratchet_formal::Encoded, name: &str) -> usize {
    enc.ts.state.len()
        + enc
            .ts
            .inputs
            .iter()
            .position(|v| v.name == name)
            .unwrap_or_else(|| panic!("{}: no input leaf {name}", enc.ts.name))
}

/// Extended-census index of a callee output leaf.
fn oidx(enc: &ratchet_formal::Encoded, name: &str) -> usize {
    enc.ts.state.len()
        + enc.ts.inputs.len()
        + enc
            .ts
            .outputs
            .iter()
            .position(|(n, _)| n == name)
            .unwrap_or_else(|| panic!("{}: no output leaf {name}", enc.ts.name))
}

/// Schedule action index of the callee action body.
fn aidx(enc: &ratchet_formal::Encoded, comp: &str, method: &str) -> usize {
    let want = format!("testbench({comp}.{method})");
    enc.action_programs
        .iter()
        .find(|p| p.display == want)
        .and_then(|p| p.action_index)
        .unwrap_or_else(|| panic!("{comp}.{method}: no action program {want}"))
}

fn bool_leaf(var: &str, idx: usize) -> LeafBinding {
    LeafBinding::bool_(format!("({var} {idx} != 0)"))
}

fn nat_leaf(var: &str, idx: usize) -> LeafBinding {
    LeafBinding::nat(format!("{var} {idx}"))
}

/// One breadth case: component, method, and the exact
/// encoder readiness string the `ok` binding transcribes.
struct Case {
    comp: &'static str,
    method: &'static str,
    rdy: &'static str,
}

const CASES: &[Case] = &[
    Case { comp: "PipeValidCL", method: "enq", rdy: "(or (not |out.valid#1|) |out.consumed#3|)" },
    Case { comp: "PipeValidCL", method: "deq", rdy: "(and |out.valid#1| (not |out.consumed#2|))" },
    Case { comp: "PipeReadyCL", method: "enq", rdy: "(or (not |out.valid#1|) |out.consumed#2|)" },
    Case { comp: "PipeReadyCL", method: "deq", rdy: "(and |out.valid#4| (not |out.consumed#5|))" },
    Case { comp: "PipeQueueCL", method: "deq", rdy: "(and (bvugt |count#16| (_ bv0 32)) (or (not |pop_req.valid#19|) |pop_req.consumed#20|))" },
    Case { comp: "NormalQueueCL", method: "enq", rdy: "(and (or (bvult |count#16| ((_ extract 31 0) (_ bv4 64))) |pop_req.valid#23|) (or (not |push_req.valid#17|) |push_req.consumed#18|))" },
    Case { comp: "NormalQueueCL", method: "deq", rdy: "(and (bvugt |count#16| (_ bv0 32)) (or (not |pop_req.valid#19|) |pop_req.consumed#20|))" },
    Case { comp: "IncrStage", method: "recv_req", rdy: "(or (not |req.valid#3|) |req.consumed#4|)" },
    Case { comp: "SinkCL", method: "recv", rdy: "(and ready (bvult |count#67| (_ bv64 64)) (or (not |req.valid#70|) |req.consumed#71|))" },
    Case { comp: "FetchCL", method: "redirect", rdy: "(or (not |redir.valid#11|) |redir.consumed#12|)" },
    Case { comp: "RetireSinkCL", method: "recv", rdy: "(and (bvult |count#133| (_ bv64 64)) (or (not |req.valid#135|) |req.consumed#136|))" },
];

fn free_inv(enc: &ratchet_formal::Encoded, valid: &str, consumed: &str) -> String {
    format!(
        "(s {} = 0 ∨ s {} != 0)",
        sidx(enc, valid),
        sidx(enc, consumed)
    )
}

/// Convert a free-slot invariant disjunction over Nat
/// leaves to the Bool form the generic lemmas take.
fn free_conv(valid: usize, consumed: usize) -> String {
    format!(
        "have hfree : (s {valid} != 0) = false ∨ (s {consumed} != 0) = true := by\n    \
         cases hI with\n    \
         | inl h => left; simp [h]\n    \
         | inr h => right; simp [h]\n  "
    )
}

fn case_cfg(enc: &ratchet_formal::Encoded, case: &Case) -> VcConfig {
    let comp = case.comp;
    let method = case.method;
    let summary = enc
        .methods
        .iter()
        .find(|m| m.name == method)
        .unwrap_or_else(|| panic!("{comp}.{method}: no method summary"));
    // Readiness transcription gate: the binding below is
    // reviewed against exactly this encoder formula.
    assert_eq!(
        summary.rdy.to_string(),
        case.rdy,
        "{comp}.{method}: encoder readiness drifted from binding table"
    );
    let called = iidx(enc, &summary.called_input);
    let action = aidx(enc, comp, method);
    let mut cfg = VcConfig::new(
        &format!("{comp}.{method}_vc_generated"),
        "(s post : Nat → Nat)",
    );
    cfg.form = VcForm::Theorem;
    cfg.called = format!("s {called} = 1");
    cfg.step_eq = Some(format!(
        "(({comp}_actionBodies.get ⟨{action}, by decide⟩).toAction.run s = .ok post)"
    ));
    let slot_ok = |valid: &str, consumed: &str| {
        format!(
            "(!(s {} != 0) || (s {} != 0))",
            sidx(enc, valid),
            sidx(enc, consumed)
        )
    };
    match (comp, method) {
        ("PipeValidCL", "enq") | ("PipeReadyCL", "enq") => {
            let lemma = if comp == "PipeValidCL" {
                "pipeValid_enq_post_valid"
            } else {
                "pipeReady_enq_post_valid"
            };
            cfg.invariant = Some("True".into());
            cfg = cfg
                .bind("pre:out.valid", bool_leaf("s", sidx(enc, "out.valid")))
                .bind("pre:out.consumed", bool_leaf("s", sidx(enc, "out.consumed")))
                .bind("post:out.valid", bool_leaf("post", sidx(enc, "out.valid")))
                .bind("ok", LeafBinding::bool_(slot_ok("out.valid", "out.consumed")));
            cfg.proof = Some(format!(
                "  intro _hI hR hcalled hstep\n  \
                 have hpost := BreadthProofs.{lemma} s post hcalled hstep\n  \
                 exact ⟨(BreadthProofs.slot_free_iff _ _).mpr hR, by simp [hpost]⟩"
            ));
        }
        ("PipeValidCL", "deq") | ("PipeReadyCL", "deq") => {
            let lemma = if comp == "PipeValidCL" {
                "pipeValid_deq_ret"
            } else {
                "pipeReady_deq_ret"
            };
            let payload = sidx(enc, "out.payload");
            cfg.invariant = Some("True".into());
            cfg = cfg
                .bind("pre:out.valid", bool_leaf("s", sidx(enc, "out.valid")))
                .bind("pre:out.consumed", bool_leaf("s", sidx(enc, "out.consumed")))
                .bind(
                    "pre:out.payload",
                    LeafBinding::nat(format!("(s {payload} % 18446744073709551616)")),
                )
                .bind("ret", nat_leaf("post", oidx(enc, "deq_ret")))
                .bind(
                    "ok",
                    LeafBinding::bool_(format!(
                        "((s {} != 0) && (!(s {} != 0)))",
                        sidx(enc, "out.valid"),
                        sidx(enc, "out.consumed")
                    )),
                );
            cfg.proof = Some(format!(
                "  intro _hI hR hcalled hstep\n  \
                 exact ⟨(BreadthProofs.slot_consume_iff _ _).mpr hR, \
                 BreadthProofs.{lemma} s post hcalled hstep⟩"
            ));
        }
        ("PipeQueueCL", "deq") | ("NormalQueueCL", "deq") => {
            let lemma = if comp == "PipeQueueCL" {
                "pipeQueue_deq_post_pop_valid"
            } else {
                "normalQueue_deq_post_pop_valid"
            };
            let (count, pv, pc) = (
                sidx(enc, "count"),
                sidx(enc, "pop_req.valid"),
                sidx(enc, "pop_req.consumed"),
            );
            cfg.invariant = Some(free_inv(enc, "pop_req.valid", "pop_req.consumed"));
            cfg = cfg.bind("pre:count", nat_leaf("s", count)).bind(
                "ok",
                LeafBinding::bool_(format!(
                    "((s {count} != 0) && (!(s {pv} != 0) || (s {pc} != 0)))"
                )),
            );
            cfg.proof = Some(format!(
                "  intro hI _hR hcalled hstep\n  \
                 have _hpost := BreadthProofs.{lemma} s post hcalled hstep\n  \
                 {}exact BreadthProofs.queue_deq_ready_iff (s {count}) \
                 (s {pv} != 0) (s {pc} != 0) hfree",
                free_conv(pv, pc)
            ));
        }
        ("NormalQueueCL", "enq") => {
            let (count, pv, pushv, pushc) = (
                sidx(enc, "count"),
                sidx(enc, "pop_req.valid"),
                sidx(enc, "push_req.valid"),
                sidx(enc, "push_req.consumed"),
            );
            cfg.invariant = Some(free_inv(enc, "push_req.valid", "push_req.consumed"));
            cfg = cfg
                .bind("pre:count", nat_leaf("s", count))
                .bind("pre:pop_req.valid", bool_leaf("s", pv))
                .bind(
                    "ok",
                    LeafBinding::bool_(format!(
                        "((decide (s {count} < 4) || (s {pv} != 0)) && \
                         (!(s {pushv} != 0) || (s {pushc} != 0)))"
                    )),
                );
            cfg.proof = Some(format!(
                "  intro hI _hR hcalled hstep\n  \
                 have _hpost := BreadthProofs.normalQueue_enq_post_push_valid \
                 s post hcalled hstep\n  \
                 {}exact BreadthProofs.normal_enq_ready_iff (s {count}) 4 \
                 (s {pv} != 0) (s {pushv} != 0) (s {pushc} != 0) hfree",
                free_conv(pushv, pushc)
            ));
        }
        ("IncrStage", "recv_req") => {
            cfg.invariant = Some("True".into());
            cfg = cfg
                .bind("pre:req.valid", bool_leaf("s", sidx(enc, "req.valid")))
                .bind("pre:req.consumed", bool_leaf("s", sidx(enc, "req.consumed")))
                .bind("ok", LeafBinding::bool_(slot_ok("req.valid", "req.consumed")));
            cfg.proof = Some(
                "  intro _hI _hR hcalled hstep\n  \
                 have _hpost := BreadthProofs.incrStage_recv_post_valid \
                 s post hcalled hstep\n  \
                 exact BreadthProofs.slot_free_iff _ _"
                    .into(),
            );
        }
        ("SinkCL", "recv") => {
            let (ready, count, rv, rc) = (
                sidx(enc, "ready"),
                sidx(enc, "count"),
                sidx(enc, "req.valid"),
                sidx(enc, "req.consumed"),
            );
            cfg.invariant = Some(format!(
                "(s {ready} != 0 ∧ {})",
                free_inv(enc, "req.valid", "req.consumed")
            ));
            cfg = cfg.bind("pre:count", nat_leaf("s", sidx(enc, "count"))).bind(
                "ok",
                LeafBinding::bool_(format!(
                    "((s {ready} != 0) && decide (s {count} < 64) && (!(s {rv} != 0) || (s {rc} != 0)))"
                )),
            );
            cfg.proof = Some(format!(
                "  intro hI hR hcalled hstep\n  \
                 have _hpost := BreadthProofs.sink_recv_post_valid \
                 s post hcalled hstep\n  \
                 obtain ⟨hready, hfreeI⟩ := hI\n  \
                 have hfree : (s {rv} != 0) = false ∨ (s {rc} != 0) = true := by\n    \
                 cases hfreeI with\n    \
                 | inl h => left; simp [h]\n    \
                 | inr h => right; simp [h]\n  \
                 exact BreadthProofs.sink_ready (s {ready} != 0) \
                 (s {count}) (s {rv} != 0) (s {rc} != 0) \
                 (by simp [hready]) hR hfree"
            ));
        }
        ("FetchCL", "redirect") => {
            cfg.invariant = Some(free_inv(enc, "redir.valid", "redir.consumed"));
            cfg = cfg.bind(
                "ok",
                LeafBinding::bool_(slot_ok("redir.valid", "redir.consumed")),
            );
            cfg.proof = Some(
                "  intro hI _hR hcalled hstep\n  \
                 have _hpost := BreadthProofs.fetch_redirect_post_valid \
                 s post hcalled hstep\n  \
                 exact (BreadthProofs.slot_free_iff _ _).mpr (by\n    \
                 cases hI with\n    \
                 | inl h => left; simp [h]\n    \
                 | inr h => right; simp [h])"
                    .into(),
            );
        }
        ("RetireSinkCL", "recv") => {
            let (count, rv, rc) = (
                sidx(enc, "count"),
                sidx(enc, "req.valid"),
                sidx(enc, "req.consumed"),
            );
            cfg.invariant = Some(free_inv(enc, "req.valid", "req.consumed"));
            cfg = cfg
                .bind("pre:count", nat_leaf("s", count))
                .bind(
                    "ok",
                    LeafBinding::bool_(format!(
                        "(decide (s {count} < 64) && (!(s {rv} != 0) || (s {rc} != 0)))"
                    )),
                );
            cfg.proof = Some(format!(
                "  intro hI hR hcalled hstep\n  \
                 have _hpost := BreadthProofs.retireSink_recv_post_valid \
                 s post hcalled hstep\n  \
                 cases hI with\n  \
                 | inl h => simp [h, hR]\n  \
                 | inr h => simp [h, hR]"
            ));
        }
        other => panic!("breadth case {other:?}"),
    }
    cfg
}

/// SMT-side invariant for the differential leg, mirroring
/// the C2 corpus discharge cases.
fn smt_invariant(case: &Case) -> Option<Expr> {
    match (case.comp, case.method) {
        ("SinkCL", "recv") => Some(Expr::bool_var("ready")),
        ("FetchCL", "redirect") => Some(Expr::implies(
            Expr::bool_var("redir.valid"),
            Expr::bool_var("redir.consumed"),
        )),
        _ => None,
    }
}

fn assemble_generated_file() -> String {
    let mut out = String::new();
    out.push_str(
        "import RatchetFormalLean.Corpus.PipeValidCL\n\
         import RatchetFormalLean.Corpus.PipeReadyCL\n\
         import RatchetFormalLean.Corpus.PipeQueueCL\n\
         import RatchetFormalLean.Corpus.NormalQueueCL\n\
         import RatchetFormalLean.Corpus.IncrStage\n\
         import RatchetFormalLean.Corpus.SinkCL\n\
         import RatchetFormalLean.Corpus.FetchCL\n\
         import RatchetFormalLean.Corpus.RetireSinkCL\n\
         import RatchetFormalLean.BreadthProofs\n\n\
         /-!\n\
         GENERATED by Tier 3 VC generation\n\
         (`ratchet_formal::vcgen`,\n\
         `crates/ratchet-formal/tests/tier3_breadth.rs`).\n\
         Do not edit: regeneration is byte-compared in the\n\
         formal suite. Binding tables are census-computed;\n\
         proofs are in `BreadthProofs.lean`. See\n\
         `docs/FORMAL_TIER3_PROOFS.md` breadth addendum.\n\
         -/\n\n\
         namespace RatchetFormalLean.GeneratedBreadthVc\n\n\
         open RatchetFormalLean.Corpus\n\n",
    );
    for case in CASES {
        let enc = corpus_enc(case.comp);
        let contract = contract_of(&enc, case.method);
        let cfg = case_cfg(&enc, case);
        let vc = generate_vc(&contract, &cfg)
            .unwrap_or_else(|e| panic!("generate {}.{}: {e}", case.comp, case.method));
        out.push_str(&vc.lean);
        out.push_str("\n\n");
    }
    out.push_str("end RatchetFormalLean.GeneratedBreadthVc\n");
    out
}

#[test]
fn breadth_generated_file_matches_committed() {
    let committed =
        include_str!("../../../formal-lean/RatchetFormalLean/GeneratedBreadthVc.lean");
    assert_eq!(
        assemble_generated_file(),
        committed,
        "GeneratedBreadthVc.lean drifted; regenerate via the \
         ignored breadth_write_generated_file test"
    );
}

/// Regeneration entry point (explicit, ignored by default).
#[test]
#[ignore]
fn breadth_write_generated_file() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../formal-lean/RatchetFormalLean/GeneratedBreadthVc.lean"
    );
    std::fs::write(path, assemble_generated_file()).expect("write GeneratedBreadthVc.lean");
}

/// Ledger reconciliation: every contract on the
/// contract-carrying corpus components is either already
/// lean-proven (step 3/7: BypassQueue enq/deq, CcFifo enq,
/// Arbiter recv) or a breadth case here. 15 = 4 + 11.
#[test]
fn breadth_ledger_reconciles_contracts() {
    let proven: &[(&str, &str)] = &[
        ("BypassQueueCL", "enq"),
        ("BypassQueueCL", "deq"),
        ("CcFifoCL", "enq"),
        ("ArbiterCL", "recv"),
    ];
    let comps = [
        "BypassQueueCL",
        "CcFifoCL",
        "ArbiterCL",
        "PipeValidCL",
        "PipeReadyCL",
        "PipeQueueCL",
        "NormalQueueCL",
        "IncrStage",
        "SinkCL",
        "FetchCL",
        "RetireSinkCL",
    ];
    let mut total = 0usize;
    for comp in comps {
        let enc = corpus_enc(comp);
        for c in &enc.contracts {
            total += 1;
            let key = (comp, c.method.as_str());
            assert!(
                proven.contains(&key)
                    || CASES.iter().any(|k| k.comp == comp && k.method == c.method),
                "{comp}.{}: contract neither proven nor breadth case (tabled by name required)",
                c.method
            );
        }
    }
    assert_eq!(total, proven.len() + CASES.len(), "contract ledger");
    assert_eq!(total, 15, "contract census");
}

/// Differential gate: same Contract objects, SMT discharge
/// pair-required proven + non-vacuous, generated Lean VC
/// (proof in GeneratedBreadthVc.lean, axiom-gated).
/// Bool/Prop equality ensures (`ok == (count > 0)`) emit
/// the iff form, asserted here.
#[test]
fn breadth_differential_smt_vs_generated() {
    if !solver_gate("breadth_differential_smt_vs_generated") {
        return;
    }
    for case in CASES {
        let enc = corpus_enc(case.comp);
        let contract = contract_of(&enc, case.method);
        let inv = smt_invariant(case);
        let proof = discharge_contract(&enc, &contract, inv.as_ref())
            .unwrap_or_else(|e| panic!("{}.{}: {e}", case.comp, case.method));
        assert!(
            proof.proven() && proof.non_vacuous(),
            "{}.{}: SMT side not proven/non-vacuous: {}",
            case.comp,
            case.method,
            proof.summary()
        );
        let cfg = case_cfg(&enc, case);
        let vc = generate_vc(&contract, &cfg)
            .unwrap_or_else(|e| panic!("{}.{} generate: {e}", case.comp, case.method));
        assert!(vc.lean.contains(&cfg.name), "{}", vc.lean);
        if matches!(
            (case.comp, case.method),
            ("PipeQueueCL", "deq")
                | ("NormalQueueCL", "enq")
                | ("NormalQueueCL", "deq")
                | ("IncrStage", "recv_req")
        ) {
            assert!(
                vc.ensures_lean.contains('↔'),
                "{}.{}: Bool/Prop equality must emit iff: {}",
                case.comp,
                case.method,
                vc.ensures_lean
            );
        }
        println!(
            "{}.{}: smt {} | lean vc {}",
            case.comp,
            case.method,
            proof.summary(),
            cfg.name
        );
    }
}

/// Negative control: mutating PipeValid enq ensures
/// (post slot valid → invalid) changes the generated goal
/// and breaks SMT discharge (SAT leg). Lean-side mutated
/// ensures are false in BreadthProofs negative controls.
#[test]
fn breadth_mutation_negative_control() {
    let enc = corpus_enc("PipeValidCL");
    let enq = contract_of(&enc, "enq");
    let case = &CASES[0];
    let cfg = case_cfg(&enc, case);
    let orig = generate_vc(&enq, &cfg).expect("generate orig");
    let mut parts = conjuncts(&enq.ensures);
    parts[1] = Expr::not(Expr::bool_var("post:out.valid"));
    let mut mutated = enq.clone();
    mutated.ensures = Expr::and(parts);
    let mut_vc = generate_vc(&mutated, &cfg).expect("generate mutated");
    assert_ne!(orig.ensures_lean, mut_vc.ensures_lean);
    assert!(mut_vc.ensures_lean.contains('¬'), "{}", mut_vc.ensures_lean);
    if !solver_gate("breadth_mutation_negative_control") {
        return;
    }
    let proof = discharge_contract(&enc, &mutated, None).expect("discharge mutated");
    assert!(
        !proof.proven() && proof.ensures_legs.iter().any(|(_, leg)| leg_sat(leg)),
        "mutated ensures must be SAT: {}",
        proof.summary()
    );
}
