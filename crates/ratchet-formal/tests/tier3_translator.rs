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
        assert_eq!(ok_lines, 9, "refusal gates: {stdout}");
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
}
