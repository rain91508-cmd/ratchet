//! Tier 3 step 5 acceptance: DIY Lean-spec fragment
//! translator (`formal-lean-xlate/`) discharge gates.
//!
//! The translator is a Lean elaborator emitting SMT-LIB
//! query text into `formal-lean-xlate/queries/`; this test
//! regenerates the queries when a Lean toolchain is present
//! (skip-with-lines otherwise, committed queries still
//! discharge), then discharges pair-required z3+cvc5 via
//! `SolverConfig::check_smtlib`.
//!
//! Gates:
//! 1. Probe failure set discharged (BV commutativity, BV
//!    mux, BV64 overflow, tail-relation mod + obligation).
//! 2. Spike arithmetic conjuncts leaf-abstracted (enq room
//!    through spec define-fun, deq hist/nonempty). Full VC
//!    refusal is gated by `formal-lean-xlate/check.sh`
//!    (refuse/ goals name the exact construct).
//! 3. Differential vs the encoder: xor-UNSAT between the
//!    translator goal and the same spec fragment built with
//!    encoder `Expr`/`FunDef`, planted mutation xor-SAT.
//! 4. Negative controls: weakened spec SAT with witness,
//!    unguarded-division obligation SAT (verdict not claimed).
//! 5. Widening (2026-12-24): extract/concat, toNat/toInt
//!    bit-sum, setWidth, symbolic Nat/BitVec shifts;
//!    weakened controls SAT, encoder xor-differential for
//!    extract/concat, toNat, and both shift amount forms.
//!
//! Verdict class for every discharge here is `lean+smt`
//! (Lean-stated spec, SMT-trusted discharge, no proof
//! reconstruction claimed), per docs/FORMAL_TIER3_WORKFLOW.md.

use ratchet_formal::{
    solver_gate, Expr, FunDef, QueryNeeds, SolverConfig, Sort,
};
use std::path::PathBuf;
use std::process::Command;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn query_text(name: &str) -> String {
    let path = repo_root()
        .join("formal-lean-xlate/queries")
        .join(format!("{name}.smt2"));
    std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("read {}: {e}", path.display()))
}

fn needs_of(text: &str) -> QueryNeeds {
    let logic = text
        .lines()
        .find_map(|l| {
            l.trim()
                .strip_prefix("(set-logic ")
                .and_then(|r| r.strip_suffix(')'))
        })
        .expect("query carries set-logic");
    QueryNeeds::from_logic_name(logic).expect("known logic")
}

/// Discharge one query pair-required; assert every definite
/// verdict is `expect_unsat`, print per-solver timing.
fn discharge(name: &str, text: &str, expect_unsat: bool) {
    let cfg = SolverConfig::from_env().expect("solver config");
    let results = cfg
        .check_smtlib(text, needs_of(text))
        .unwrap_or_else(|e| panic!("{name}: discharge: {e}"));
    assert_eq!(results.len(), 2, "{name}: pair-required engines");
    for r in &results {
        eprintln!(
            "lean+smt {name}: {} {} in {:?}",
            r.solver,
            if r.is_unsat() {
                "UNSAT"
            } else if r.is_sat() {
                "SAT"
            } else {
                "Unknown"
            },
            r.elapsed
        );
        if expect_unsat {
            assert!(r.is_unsat(), "{name}: {} not UNSAT: {:?}", r.solver, r.verdict);
        } else {
            assert!(r.is_sat(), "{name}: {} not SAT: {:?}", r.solver, r.verdict);
        }
    }
    if !expect_unsat {
        // SAT verdicts carry a witness model.
        assert!(
            results.iter().any(|r| r.model().is_some_and(|m| !m.is_empty())),
            "{name}: SAT without witness model"
        );
    }
}

/// Translator query with the negation/check stripped, for
/// xor-differential composition with an encoder goal.
fn goal_prelude(name: &str) -> String {
    query_text(name)
        .lines()
        .filter(|l| {
            let t = l.trim();
            t != "(assert (not lean_goal))"
                && t != "(check-sat)"
                && t != "(get-model)"
        })
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn tier3_translator_gates() {
    // Regenerate queries + refusal gates when Lean is present.
    // check.sh is skip-with-lines without a toolchain; a
    // failure with a toolchain is a hard failure here.
    let root = repo_root();
    let out = Command::new("sh")
        .arg(root.join("formal-lean-xlate/check.sh"))
        .output()
        .expect("run formal-lean-xlate/check.sh");
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let stderr = String::from_utf8_lossy(&out.stderr).to_string();
    eprint!("{stdout}{stderr}");
    assert!(
        out.status.success(),
        "formal-lean-xlate/check.sh failed (translator build or refusal gate)"
    );
    if stdout.contains("SKIP formal-lean-xlate") {
        eprintln!(
            "SKIP tier3_translator regeneration: no Lean toolchain; \
             discharging committed queries"
        );
    } else {
        // Every refuse/ goal named its construct (check.sh
        // asserts the exact refusal text per file).
        let ok_lines = stdout.matches("OK refuse/").count();
        assert_eq!(ok_lines, 12, "refusal gates: {stdout}");
    }

    if !solver_gate("tier3_translator_gates") {
        return;
    }

    // Gate 1+2+3(coverage): main queries UNSAT, obligations
    // UNSAT under hypotheses.
    for name in [
        "bv8_add_comm",
        "bv32_mux",
        "bv64_overflow",
        "tail_mod",
        "tail_mod.obl0",
        "enq_room",
        "deq_hist",
        "deq_nonempty",
        "bounded_forall",
        "bounded_exists",
        "guarded_div_nat",
        "guarded_div_nat.obl0",
        "guarded_div_int",
        "guarded_div_int.obl0",
        "bv_sdiv_guard",
        "bv_sdiv_guard.obl0",
        "bv_sdiv_guard.obl1",
        // Widening.
        "bv_extract_concat",
        "bv_concat_extract",
        "bv_extract_oob",
        "bv_toNat_lt",
        "bv_toNat_inj",
        "bv_toInt_range",
        "bv_setWidth",
        "bv_shift_nat_ge",
        "bv_shift_nat_add",
        "bv_shift_bv_amount",
        "bv_sshiftRight_ge",
        // lean-smt adoption differential conjuncts.
        "ccfifo_fifo_room",
        "ccfifo_batch",
        "arbiter_index",
        "arbiter_slot_free",
        "breadth_queue_deq_ready",
        "breadth_normal_enq_ready",
        "breadth_sink_room",
    ] {
        discharge(name, &query_text(name), true);
    }

    // Gate 4: negative controls.
    discharge("weakened_room", &query_text("weakened_room"), false);
    // Unguarded division: goal holds under total semantics,
    // obligation does not, so no verdict is claimed.
    discharge("unguarded_div", &query_text("unguarded_div"), true);
    discharge(
        "unguarded_div.obl0",
        &query_text("unguarded_div.obl0"),
        false,
    );
    // Widening negative controls + equality-pinning props
    // (false as stated; SAT with witness, xor below pins
    // the encoding value).
    for name in [
        "weakened_extract",
        "weakened_toNat",
        "weakened_shift",
        "toNat_eq_prop",
        "shift_bv_eq_zero_prop",
        "shift_nat_eq_zero_prop",
    ] {
        discharge(name, &query_text(name), false);
    }

    // Gate 3: differential vs encoder, xor-UNSAT.
    // enq_room: encoder-side spec define-fun over Int leaves,
    // mirroring Tier 2 queue_has_room/queue_room.
    let count = || Expr::int_var("count");
    let cap = || Expr::int_var("cap");
    let has_room = FunDef {
        name: "enc_queue_has_room".into(),
        params: vec![
            ("count".into(), Sort::Int),
            ("cap".into(), Sort::Int),
        ],
        body: Expr::BvCmp("<", Box::new(count()), Box::new(cap())),
        recursive: false,
    };
    let room = FunDef {
        name: "enc_queue_room".into(),
        params: vec![
            ("count".into(), Sort::Int),
            ("cap".into(), Sort::Int),
        ],
        body: Expr::ite(
            Expr::BvCmp(">=", Box::new(cap()), Box::new(count())),
            Expr::BvBin("-", Box::new(cap()), Box::new(count())),
            Expr::int(0),
        ),
        recursive: false,
    };
    let enc_goal = |bound: i128| {
        Expr::implies(
            Expr::App(
                "enc_queue_has_room".into(),
                vec![count(), cap()],
                Sort::Bool,
            ),
            Expr::BvCmp(
                "<=",
                Box::new(Expr::int(bound)),
                Box::new(Expr::App(
                    "enc_queue_room".into(),
                    vec![count(), cap()],
                    Sort::Int,
                )),
            ),
        )
    };
    let xor_query = |prelude: &str, defs: &[FunDef], goal: &Expr| {
        let mut s = prelude.to_string();
        for d in defs {
            let params: Vec<String> = d
                .params
                .iter()
                .map(|(n, sort)| {
                    format!(
                        "({n} {})",
                        match sort {
                            Sort::Bool => "Bool".to_string(),
                            Sort::Int => "Int".to_string(),
                            Sort::Bv(w) => format!("(_ BitVec {w})"),
                        }
                    )
                })
                .collect();
            let ret = match d.body.sort() {
                Sort::Bool => "Bool".to_string(),
                Sort::Int => "Int".to_string(),
                Sort::Bv(w) => format!("(_ BitVec {w})"),
            };
            s.push_str(&format!(
                "\n(define-fun {} ({}) {ret} {})",
                d.name,
                params.join(" "),
                d.body.to_smt()
            ));
        }
        s.push_str(&format!(
            "\n(define-fun enc_goal () Bool {})\n\
             (assert (xor lean_goal enc_goal))\n(check-sat)\n(get-model)\n",
            goal.to_smt()
        ));
        s
    };
    discharge(
        "enq_room_xor_encoder",
        &xor_query(
            &goal_prelude("enq_room"),
            &[has_room.clone(), room.clone()],
            &enc_goal(1),
        ),
        true,
    );
    // Planted mutation: encoder bound 1 -> 2, xor must be SAT.
    discharge(
        "enq_room_xor_mutated",
        &xor_query(
            &goal_prelude("enq_room"),
            &[has_room, room],
            &enc_goal(2),
        ),
        false,
    );

    // BV differential: commutativity, encoder Expr goal.
    let x = || Expr::bv_var("x", 8);
    let y = || Expr::bv_var("y", 8);
    let bv_goal = Expr::eq(
        Expr::add(x(), y()),
        Expr::add(y(), x()),
    );
    discharge(
        "bv8_add_comm_xor_encoder",
        &xor_query(&goal_prelude("bv8_add_comm"), &[], &bv_goal),
        true,
    );
    let bv_mutated = Expr::eq(
        Expr::add(x(), y()),
        Expr::add(y(), Expr::bv(1, 8)),
    );
    discharge(
        "bv8_add_comm_xor_mutated",
        &xor_query(&goal_prelude("bv8_add_comm"), &[], &bv_mutated),
        false,
    );

    // Widening differential vs encoder.
    // Extract/concat: encoder Extract/Concat goal.
    let cat = || {
        Expr::Concat(
            Box::new(Expr::bv_var("x", 8)),
            Box::new(Expr::bv_var("y", 8)),
        )
    };
    let extract_goal = |hi_part: Expr| {
        Expr::and(vec![
            Expr::eq(
                Expr::Extract(Box::new(cat()), 15, 8),
                hi_part,
            ),
            Expr::eq(
                Expr::Extract(Box::new(cat()), 7, 0),
                Expr::bv_var("y", 8),
            ),
        ])
    };
    discharge(
        "bv_extract_concat_xor_encoder",
        &xor_query(
            &goal_prelude("bv_extract_concat"),
            &[],
            &extract_goal(Expr::bv_var("x", 8)),
        ),
        true,
    );
    // Planted mutation: high half claimed to be y.
    discharge(
        "bv_extract_concat_xor_mutated",
        &xor_query(
            &goal_prelude("bv_extract_concat"),
            &[],
            &extract_goal(Expr::bv_var("y", 8)),
        ),
        false,
    );

    // toNat: encoder bit-sum over single-bit extracts,
    // equality-pinned against the Nat leaf.
    let bit_sum = (0..8u32).fold(Expr::int(0), |acc, i| {
        Expr::add(
            acc,
            Expr::ite(
                Expr::eq(
                    Expr::Extract(
                        Box::new(Expr::bv_var("x", 8)),
                        i,
                        i,
                    ),
                    Expr::bv(1, 1),
                ),
                Expr::int(1i128 << i),
                Expr::int(0),
            ),
        )
    });
    let to_nat_goal = |sum: Expr| {
        Expr::eq(sum, Expr::int_var("n"))
    };
    discharge(
        "toNat_eq_xor_encoder",
        &xor_query(
            &goal_prelude("toNat_eq_prop"),
            &[],
            &to_nat_goal(bit_sum.clone()),
        ),
        true,
    );
    discharge(
        "toNat_eq_xor_mutated",
        &xor_query(
            &goal_prelude("toNat_eq_prop"),
            &[],
            &to_nat_goal(Expr::add(bit_sum, Expr::int(1))),
        ),
        false,
    );

    // Symbolic BitVec shift amount: encoder bvshl.
    let shift_bv_goal = |amt: Expr| {
        Expr::eq(
            Expr::BvBin(
                "bvshl",
                Box::new(Expr::bv_var("x", 8)),
                Box::new(amt),
            ),
            Expr::bv(0, 8),
        )
    };
    discharge(
        "shift_bv_xor_encoder",
        &xor_query(
            &goal_prelude("shift_bv_eq_zero_prop"),
            &[],
            &shift_bv_goal(Expr::bv_var("n", 8)),
        ),
        true,
    );
    discharge(
        "shift_bv_xor_mutated",
        &xor_query(
            &goal_prelude("shift_bv_eq_zero_prop"),
            &[],
            &shift_bv_goal(Expr::add(
                Expr::bv_var("n", 8),
                Expr::bv(1, 8),
            )),
        ),
        false,
    );

    // Symbolic Nat shift amount: encoder ite chain over
    // amount cases, zero fill past the width.
    let shift_nat_goal = |fill: Expr| {
        let chain = (0..8u32).rev().fold(fill, |acc, i| {
            Expr::ite(
                Expr::eq(
                    Expr::int_var("n"),
                    Expr::int(i as i128),
                ),
                Expr::BvBin(
                    "bvshl",
                    Box::new(Expr::bv_var("x", 8)),
                    Box::new(Expr::bv(i as u128, 8)),
                ),
                acc,
            )
        });
        Expr::eq(chain, Expr::bv(0, 8))
    };
    discharge(
        "shift_nat_xor_encoder",
        &xor_query(
            &goal_prelude("shift_nat_eq_zero_prop"),
            &[],
            &shift_nat_goal(Expr::bv(0, 8)),
        ),
        true,
    );
    // Planted mutation: fill past the width claimed to be x.
    discharge(
        "shift_nat_xor_mutated",
        &xor_query(
            &goal_prelude("shift_nat_eq_zero_prop"),
            &[],
            &shift_nat_goal(Expr::bv_var("x", 8)),
        ),
        false,
    );
}
