//! Abort family / strong-weak / ranged always-eventually
//! (2026-12-27 syntax audit): accept_on/reject_on and
//! sync forms abort with a verdict at or before the
//! deciding cycle (never after it), strong(seq) fails
//! unmatched at trace end where weak(seq) passes, and
//! ranged always/eventually weak forms pass when time
//! ends inside the range where strong forms fail.
//! Differential gates: evaluator directed cases, SMT
//! bad/hit over every 5-cycle trace, monitor/native
//! forms. Mutation controls: window-abort (abort after
//! an early decision changes the verdict), weak=strong
//! at trace end, and ranged weak requiring the full
//! range each fail specific cases below. Verilator
//! 5.055 checked: abort wins at the deciding cycle,
//! s_always [m:$] and eventually [m:$] are IEEE-illegal,
//! strong(...) and eventually [..] unsupported there
//! (native text for external formal tools).

use ratchet_formal::prop::{AbortKind, NamedProp, Prop, PropKind};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::sv::{emit_monitor, emit_native_sva, BoundClass, BoundLeaf, Timing};
use ratchet_formal::ts::TransitionSystem;
use std::collections::BTreeMap;

fn leaf(name: &str) -> Prop {
    Prop::leaf(name)
}

fn rows(spec: &[(u128, u128, u128)]) -> Vec<BTreeMap<String, u128>> {
    // (a, b, c) per cycle; c is the abort condition.
    spec.iter()
        .map(|(a, b, c)| {
            BTreeMap::from([
                ("a".to_string(), *a),
                ("b".to_string(), *b),
                ("c".to_string(), *c),
            ])
        })
        .collect()
}

fn abort(kind: AbortKind, p: Prop) -> Prop {
    Prop::Abort(kind, Box::new(leaf("c")), Box::new(p))
}

#[test]
fn abort_strength_ranged_evaluator() {
    let delay2 = Prop::Delay(2, Box::new(leaf("b")));
    // Accept mid-attempt and at the deciding cycle wins
    // over a failing body; reject fails a passing body.
    let acc = abort(AbortKind::AcceptOn, delay2.clone());
    assert_eq!(acc.eval(&rows(&[(0,0,0),(0,0,1),(0,0,0)]), 0), Some(true));
    assert_eq!(acc.eval(&rows(&[(0,0,0),(0,0,0),(0,0,1)]), 0), Some(true),
        "abort at deciding cycle wins");
    assert_eq!(acc.eval(&rows(&[(0,0,0),(0,0,0),(0,0,0)]), 0), Some(false));
    let rej = abort(AbortKind::SyncRejectOn, delay2.clone());
    assert_eq!(rej.eval(&rows(&[(0,0,0),(0,0,1),(0,1,0)]), 0), Some(false));
    assert_eq!(rej.eval(&rows(&[(0,0,0),(0,0,0),(0,1,0)]), 0), Some(true));
    // Abort after an early decision does not change it
    // (window-abort mutation flips both).
    let early_pass = abort(AbortKind::RejectOn,
        Prop::DelayRange(1, 3, Box::new(leaf("b"))));
    assert_eq!(
        early_pass.eval(&rows(&[(0,0,0),(0,1,0),(0,0,1),(0,0,0)]), 0),
        Some(true), "b at 1 decided before c at 2");
    let early_fail = abort(AbortKind::AcceptOn, Prop::And(vec![
        leaf("a"), Prop::Delay(2, Box::new(leaf("b")))]));
    assert_eq!(
        early_fail.eval(&rows(&[(0,0,0),(0,0,1),(0,1,0)]), 0),
        Some(false), "a false at 0 decided before c at 1");
    // Sync and async agree on cycle rows (named boundary).
    let sync = abort(AbortKind::SyncAcceptOn, delay2.clone());
    assert_eq!(sync.eval(&rows(&[(0,0,0),(0,0,1),(0,0,0)]), 0), Some(true));
    // Liveness body: abort while pending decides.
    let live = abort(AbortKind::AcceptOn,
        Prop::StrongEventually(Box::new(leaf("b"))));
    assert_eq!(live.eval(&rows(&[(0,0,0),(0,0,1)]), 0), Some(true));
    assert_eq!(live.eval(&rows(&[(0,0,0),(0,1,0),(0,0,1)]), 0), Some(true));
    // Temporal abort condition refuses by name.
    let bad = Prop::Abort(AbortKind::AcceptOn,
        Box::new(Prop::Delay(1, Box::new(leaf("c")))), Box::new(leaf("b")));
    assert!(bad.breadth_error().unwrap().contains("accept_on condition"));
    assert_eq!(bad.eval(&rows(&[(0,1,0),(0,1,1)]), 0), None);

    // strong/weak sequence at trace end.
    let seq = Prop::And(vec![leaf("a"), Prop::Delay(2, Box::new(leaf("b")))]);
    let strong = Prop::SeqStrength(true, Box::new(seq.clone()));
    let weak = Prop::SeqStrength(false, Box::new(seq));
    // Match completes: both pass. Decided no-match: both fail.
    assert_eq!(strong.eval(&rows(&[(1,0,0),(0,0,0),(0,1,0)]), 0), Some(true));
    assert_eq!(weak.eval(&rows(&[(1,0,0),(0,0,0),(0,1,0)]), 0), Some(true));
    assert_eq!(strong.eval(&rows(&[(1,0,0),(0,0,0),(0,0,0)]), 0), Some(false));
    assert_eq!(weak.eval(&rows(&[(1,0,0),(0,0,0),(0,0,0)]), 0), Some(false),
        "weak still fails a decided no-match");
    // Trace ends before the match can complete.
    assert_eq!(strong.eval(&rows(&[(1,0,0),(0,0,0)]), 0), Some(false),
        "strong unmatched at trace end fails");
    assert_eq!(weak.eval(&rows(&[(1,0,0),(0,0,0)]), 0), Some(true),
        "weak unmatched at trace end passes");
    // Unbounded goto operand: same end-of-time split.
    let goto = Prop::GotoUnbounded(Box::new(leaf("b")), 2);
    assert_eq!(Prop::SeqStrength(true, Box::new(goto.clone()))
        .eval(&rows(&[(0,1,0),(0,0,0)]), 0), Some(false));
    assert_eq!(Prop::SeqStrength(false, Box::new(goto))
        .eval(&rows(&[(0,1,0),(0,0,0)]), 0), Some(true));
    // Property-form operand refuses by name.
    let bad = Prop::SeqStrength(true, Box::new(Prop::StrongEventually(
        Box::new(leaf("b")))));
    assert!(bad.breadth_error().unwrap().contains("strong(sequence) operand"));

    // Ranged always/eventually, weak vs strong at end.
    let wa = Prop::RangedAlways(1, Some(3), false, Box::new(leaf("b")));
    let sa = Prop::RangedAlways(1, Some(3), true, Box::new(leaf("b")));
    assert_eq!(wa.eval(&rows(&[(0,0,0),(0,1,0),(0,1,0)]), 0), Some(true),
        "weak always passes when time ends in range");
    assert_eq!(sa.eval(&rows(&[(0,0,0),(0,1,0),(0,1,0)]), 0), Some(false),
        "strong always needs the n-th tick");
    assert_eq!(wa.eval(&rows(&[(0,0,0),(0,1,0),(0,0,0),(0,1,0)]), 0), Some(false));
    assert_eq!(sa.eval(&rows(&[(0,0,0),(0,1,0),(0,1,0),(0,1,0)]), 0), Some(true));
    let we = Prop::RangedEventually(1, Some(3), false, Box::new(leaf("b")));
    let se = Prop::RangedEventually(1, Some(3), true, Box::new(leaf("b")));
    assert_eq!(we.eval(&rows(&[(0,0,0),(0,0,0)]), 0), Some(true),
        "weak eventually passes when time ends first");
    assert_eq!(se.eval(&rows(&[(0,0,0),(0,0,0)]), 0), Some(false));
    assert_eq!(we.eval(&rows(&[(0,0,0),(0,0,0),(0,0,0),(0,0,0)]), 0), Some(false),
        "weak eventually fails once the full range elapsed");
    assert_eq!(se.eval(&rows(&[(0,0,0),(0,0,0),(0,1,0)]), 0), Some(true));
    // Unbounded ranged: always [m:$] / s_eventually [m:$].
    let ua = Prop::RangedAlways(1, None, false, Box::new(leaf("b")));
    assert_eq!(ua.eval(&rows(&[(0,0,0),(0,1,0),(0,0,0)]), 0), Some(false));
    assert_eq!(ua.eval(&rows(&[(0,0,0),(0,1,0)]), 0), None);
    let ue = Prop::RangedEventually(1, None, true, Box::new(leaf("b")));
    assert_eq!(ue.eval(&rows(&[(0,0,0),(0,0,0),(0,1,0)]), 0), Some(true));
    assert_eq!(ue.eval(&rows(&[(0,0,0),(0,0,0)]), 0), Some(false),
        "strong unbounded eventually fails at trace end");
    // IEEE-illegal unbounded ranges refuse by name.
    let bad = Prop::RangedAlways(1, None, true, Box::new(leaf("b")));
    assert!(bad.breadth_error().unwrap().contains("s_always [m:$]"));
    let bad = Prop::RangedEventually(1, None, false, Box::new(leaf("b")));
    assert!(bad.breadth_error().unwrap().contains("eventually [m:$]"));

    // sva! surface parses to the same AST shapes.
    let props = ratchet::sva! {
        census(reset, req, grant);
        a1: assert property (@(posedge clk) accept_on (reset) req ##1 grant);
        a2: assert property (@(posedge clk) sync_reject_on (reset) req);
        a3: assert property (@(posedge clk) strong(req ##1 grant));
        a4: assert property (@(posedge clk) weak(req[->2]));
        a5: assert property (@(posedge clk) s_always [1:3] grant);
        a6: assert property (@(posedge clk) eventually [0:2] grant);
        a7: assert property (@(posedge clk) always [1:$] grant);
        a8: assert property (@(posedge clk) s_eventually [1:$] grant);
    };
    assert_eq!(props.len(), 8);
    assert!(matches!(props[0].prop, Prop::Abort(AbortKind::AcceptOn, ..)));
    assert!(matches!(props[1].prop, Prop::Abort(AbortKind::SyncRejectOn, ..)));
    assert!(matches!(props[2].prop, Prop::SeqStrength(true, _)));
    assert!(matches!(props[3].prop, Prop::SeqStrength(false, _)));
    assert!(matches!(props[4].prop, Prop::RangedAlways(1, Some(3), true, _)));
    assert!(matches!(props[5].prop, Prop::RangedEventually(0, Some(2), false, _)));
    assert!(matches!(props[6].prop, Prop::RangedAlways(1, None, false, _)));
    assert!(matches!(props[7].prop, Prop::RangedEventually(1, None, true, _)));
    println!("abort/strength/ranged evaluator exact");
}

#[test]
fn abort_strength_ranged_smt_differential() {
    let ts = TransitionSystem {
        name: "abort_diff".into(),
        leaves: BTreeMap::from([
            ("a".to_string(), Expr::bool_var("a")),
            ("b".to_string(), Expr::bool_var("b")),
            ("c".to_string(), Expr::bool_var("c")),
        ]),
        ..Default::default()
    };
    let delay2 = Prop::Delay(2, Box::new(leaf("b")));
    let props: Vec<(&str, Prop)> = vec![
        ("accept", abort(AbortKind::AcceptOn, delay2.clone())),
        ("reject", abort(AbortKind::RejectOn, delay2.clone())),
        ("sync_accept", abort(AbortKind::SyncAcceptOn,
            Prop::DelayRange(1, 3, Box::new(leaf("b"))))),
        ("sync_reject_early", abort(AbortKind::SyncRejectOn, Prop::And(vec![
            leaf("a"), Prop::Delay(2, Box::new(leaf("b")))]))),
        ("not_accept", Prop::Not(Box::new(
            abort(AbortKind::AcceptOn, delay2.clone())))),
        ("and_reject", Prop::And(vec![
            abort(AbortKind::RejectOn, delay2.clone()),
            Prop::Delay(1, Box::new(leaf("a")))])),
        ("strong_seq", Prop::SeqStrength(true, Box::new(Prop::And(vec![
            leaf("a"), Prop::Delay(2, Box::new(leaf("b")))])))),
        ("weak_seq", Prop::SeqStrength(false, Box::new(
            Prop::DelayRange(1, 3, Box::new(leaf("b")))))),
        ("ranged_always_weak",
            Prop::RangedAlways(1, Some(3), false, Box::new(leaf("b")))),
        ("ranged_always_strong",
            Prop::RangedAlways(0, Some(2), true, Box::new(leaf("b")))),
        ("ranged_eventually_weak",
            Prop::RangedEventually(1, Some(3), false, Box::new(leaf("b")))),
        ("ranged_eventually_strong",
            Prop::RangedEventually(0, Some(2), true, Box::new(leaf("b")))),
        ("accept_ranged", abort(AbortKind::AcceptOn,
            Prop::RangedAlways(1, Some(3), true, Box::new(leaf("b"))))),
    ];
    // Every 5-cycle trace: SMT bad = evaluator-false,
    // SMT hit = evaluator-true. Bounded forms decide
    // inside the trace, so no undecided verdicts.
    let cycles = 5usize;
    for (name, prop) in &props {
        let bad = prop.compile_at(&ts, 0, cycles).unwrap().not();
        let hit = prop.compile_hit_at(&ts, 0, cycles).unwrap();
        for bits in 0..(1u32 << (3 * cycles)) {
            let mut trace = Vec::new();
            let mut env: BTreeMap<String, u128> = BTreeMap::new();
            for t in 0..cycles {
                let mut row = BTreeMap::new();
                for (i, leaf_name) in ["a", "b", "c"].iter().enumerate() {
                    let v = ((bits >> (3 * t + i)) & 1) as u128;
                    row.insert(leaf_name.to_string(), v);
                    env.insert(format!("{leaf_name}@{t}"), v);
                }
                trace.push(row);
            }
            let verdict = prop.eval(&trace, 0);
            assert!(verdict.is_some(), "{name} undecided bits={bits:#x}");
            assert_eq!(bad.eval(&env) != 0, verdict == Some(false),
                "{name} bad mismatch bits={bits:#x} verdict={verdict:?}");
            assert_eq!(hit.eval(&env) != 0, verdict == Some(true),
                "{name} hit mismatch bits={bits:#x} verdict={verdict:?}");
        }
        println!("abort/ranged SMT differential {name} exact");
    }
    // Liveness forms refuse SMT by name.
    for prop in [
        Prop::RangedAlways(1, None, false, Box::new(leaf("b"))),
        Prop::RangedEventually(1, None, true, Box::new(leaf("b"))),
        Prop::SeqStrength(true, Box::new(
            Prop::GotoUnbounded(Box::new(leaf("b")), 2))),
        abort(AbortKind::AcceptOn,
            Prop::StrongEventually(Box::new(leaf("b")))),
    ] {
        let e = prop.compile_at(&ts, 0, 4).unwrap_err();
        assert!(e.contains("liveness"), "{e}");
    }
}

fn binding(leaf_name: &str) -> BoundLeaf {
    BoundLeaf {
        leaf: leaf_name.to_string(),
        class: BoundClass::CalleeCalled,
        sort: Sort::Bv(1),
        width: 1,
        timing: Timing::Comb,
        expr: leaf_name.to_string(),
        init: 0,
        uninit: false,
    }
}

#[test]
fn abort_strength_ranged_monitor_native_forms() {
    let binds = vec![binding("a"), binding("b"), binding("c")];
    let named = |name: &str, prop: Prop| NamedProp {
        kind: PropKind::Assert,
        name: Some(name.to_string()),
        prop,
        form: ratchet_formal::prop::StmtForm::Property,
        action: None,
    };
    // Monitor + native spellings for bounded forms.
    for (name, prop, needle) in [
        ("acc", abort(AbortKind::AcceptOn, Prop::Delay(2, Box::new(leaf("b")))),
            "accept_on"),
        ("srej", abort(AbortKind::SyncRejectOn, leaf("b")), "sync_reject_on"),
        ("weak", Prop::SeqStrength(false, Box::new(Prop::And(vec![
            leaf("a"), Prop::Delay(1, Box::new(leaf("b")))]))), "weak("),
        ("salw", Prop::RangedAlways(1, Some(3), true, Box::new(leaf("b"))),
            "s_always [1:3]"),
        ("ev", Prop::RangedEventually(0, Some(2), false, Box::new(leaf("b"))),
            "eventually [0:2]"),
    ] {
        let n = named(name, prop);
        let mon = emit_monitor(&format!("mon_{name}"), &n, &binds).unwrap();
        assert!(mon.sv.contains("assign bad = attempt_valid &&"), "{}", mon.sv);
        let chk = emit_native_sva(&format!("chk_{name}"), &n, &binds).unwrap();
        assert!(chk.property.contains(needle),
            "{name}: {} lacks {needle}", chk.property);
    }
    // Unbounded ranged: monitor refuses, native spells.
    let ua = named("ua", Prop::RangedAlways(1, None, false, Box::new(leaf("b"))));
    assert!(emit_monitor("mon_ua", &ua, &binds).err().unwrap().contains("liveness"));
    let chk = emit_native_sva("chk_ua", &ua, &binds).unwrap();
    assert!(chk.property.contains("always [1:$]"), "{}", chk.property);
    assert!(chk.liveness);
    // Abort over deciding-cycle expansion: monitor
    // exact, native refuses by name.
    let goto_body = named("goto_abort", abort(AbortKind::AcceptOn,
        Prop::Goto(Box::new(leaf("b")), 2, 3)));
    assert!(emit_monitor("mon_goto_abort", &goto_body, &binds).is_ok());
    let e = emit_native_sva("chk_goto_abort", &goto_body, &binds).err().unwrap();
    assert!(e.contains("deciding-cycle expansion"), "{e}");
    println!("abort/strength/ranged monitor+native forms exact");
}
