//! Followed-by  /  (IEEE 1800 16.12.9, last
//! core property operator from the 2026-12-27 syntax
//! re-audit):  starts p at a seq match end,
//!  the cycle after. Existential dual of
//! implication -- some match end with p holding there;
//! no seq match is false, never vacuous. Differential
//! gates: evaluator directed cases, SMT bad/hit over
//! every 5-cycle trace, monitor/native forms (bounded
//! forms deciding-cycle expansion; liveness forms
//! native spelling). Mutation controls: implication
//! reading (vacuous no-match, p at every match end)
//! and overlap/non-overlap swap each fail specific
//! cases below. Verilator 5.055 checked: boolean
//! antecedent #-# passes same-cycle, #=# next-cycle,
//! both fail on a false antecedent; a sequence
//! antecedent is Verilator-unsupported there (bounded
//! forms expand, liveness native text is for external
//! formal tools).

use ratchet_formal::prop::{parse_prop, NamedProp, Prop, PropKind};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::sv::{emit_monitor, emit_native_sva, BoundClass, BoundLeaf, Timing};
use ratchet_formal::ts::TransitionSystem;
use std::collections::BTreeMap;

fn leaf(name: &str) -> Prop {
    Prop::leaf(name)
}

fn rows(spec: &[(u128, u128, u128)]) -> Vec<BTreeMap<String, u128>> {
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

/// : match ends at cycle 1 and/or 2.
fn seq() -> Prop {
    Prop::Concat(Box::new(leaf("a")), 1, Some(2), Box::new(leaf("b")))
}

#[test]
fn followed_by_evaluator() {
    let over = Prop::followed_by(leaf("a"), leaf("b"));
    let next = Prop::followed_by_next(leaf("a"), leaf("b"));
    // Overlap: b at the match-end cycle. Non-overlap:
    // b the cycle after (swap mutation flips both).
    assert_eq!(over.eval(&rows(&[(1, 1, 0), (0, 0, 0)]), 0), Some(true));
    assert_eq!(over.eval(&rows(&[(1, 0, 0), (0, 1, 0)]), 0), Some(false));
    assert_eq!(next.eval(&rows(&[(1, 0, 0), (0, 1, 0)]), 0), Some(true));
    assert_eq!(next.eval(&rows(&[(1, 1, 0), (0, 0, 0)]), 0), Some(false));
    // No match is false, never vacuous (implication
    // reading passes both).
    assert_eq!(over.eval(&rows(&[(0, 1, 0)]), 0), Some(false));
    assert_eq!(next.eval(&rows(&[(0, 0, 0), (0, 1, 0)]), 0), Some(false));
    assert_eq!(
        Prop::Overlap(Box::new(leaf("a")), Box::new(leaf("b"))).eval(&rows(&[(0, 0, 0)]), 0),
        Some(true),
        "implication control: vacuous"
    );
    // Existential match end: c at the first end only
    // passes #-#; implication requires c at every end.
    let fb = Prop::followed_by(seq(), leaf("c"));
    let trace = rows(&[(1, 0, 0), (0, 1, 1), (0, 1, 0), (0, 0, 0)]);
    assert_eq!(fb.eval(&trace, 0), Some(true));
    assert_eq!(
        Prop::Overlap(Box::new(seq()), Box::new(leaf("c"))).eval(&trace, 0),
        Some(false),
        "implication control: every match end"
    );
    // c at no match end fails; c only after the last
    // end passes #=# (c at end+1) but not #-#.
    let trace = rows(&[(1, 0, 0), (0, 1, 0), (0, 1, 0), (0, 0, 1)]);
    assert_eq!(fb.eval(&trace, 0), Some(false));
    assert_eq!(
        Prop::followed_by_next(seq(), leaf("c")).eval(&trace, 0),
        Some(true)
    );
    // No seq match at all fails even with c everywhere.
    assert_eq!(
        fb.eval(&rows(&[(0, 1, 1), (0, 1, 1), (0, 1, 1)]), 0),
        Some(false)
    );
    // Pending seq / pending property is undecided.
    assert_eq!(fb.eval(&rows(&[(1, 0, 0)]), 0), None);
    let live_p = Prop::followed_by(leaf("a"), Prop::StrongEventually(Box::new(leaf("b"))));
    assert_eq!(live_p.eval(&rows(&[(1, 0, 0), (0, 0, 0)]), 0), None);
    assert_eq!(live_p.eval(&rows(&[(1, 0, 0), (0, 1, 0)]), 0), Some(true));
    assert_eq!(live_p.eval(&rows(&[(0, 0, 0), (0, 1, 0)]), 0), Some(false));
    // Liveness sequence: match may still come.
    let live_seq = Prop::followed_by(Prop::GotoUnbounded(Box::new(leaf("b")), 2), leaf("c"));
    assert_eq!(live_seq.eval(&rows(&[(0, 1, 0), (0, 0, 0)]), 0), None);
    assert_eq!(live_seq.eval(&rows(&[(0, 1, 0), (0, 1, 1)]), 0), Some(true));
    assert!(live_seq.is_liveness());
    assert_eq!(live_seq.window(), None);
    assert_eq!(fb.window(), Some(2));
    assert_eq!(Prop::followed_by_next(seq(), leaf("c")).window(), Some(3));
    // Property-form / empty-match left operand refuses
    // by name; evaluator undecided, never a pass.
    let bad = Prop::followed_by(
        Prop::Overlap(Box::new(leaf("a")), Box::new(leaf("b"))),
        leaf("c"),
    );
    assert!(bad
        .breadth_error()
        .unwrap()
        .contains("left operand is not a sequence"));
    assert_eq!(bad.eval(&rows(&[(1, 1, 1)]), 0), None);
    let bad = Prop::followed_by(Prop::Repeat(Box::new(leaf("a")), 0, Some(2)), leaf("b"));
    assert!(bad.breadth_error().unwrap().contains("empty match"));

    // sva! surface: AST shapes and right-associative
    // precedence with implication.
    let props = ratchet::sva! {
        census(req, grant, busy, done);
        f1: assert property (@(posedge clk) req ##1 grant #-# busy);
        f2: assert property (@(posedge clk) req #=# grant);
        f3: cover property (@(posedge clk) req |-> grant #-# busy |-> done);
        f4: assert property (@(posedge clk) req #-# grant #=# busy);
    };
    assert_eq!(props.len(), 4);
    assert!(matches!(props[0].prop, Prop::FollowedBy(true, ..)));
    assert!(matches!(props[1].prop, Prop::FollowedBy(false, ..)));
    // req |-> (grant #-# (busy |-> done))
    match &props[2].prop {
        Prop::Overlap(_, rhs) => match rhs.as_ref() {
            Prop::FollowedBy(true, _, p) => {
                assert!(matches!(p.as_ref(), Prop::Overlap(..)))
            }
            other => panic!("f3 rhs {other:?}"),
        },
        other => panic!("f3 {other:?}"),
    }
    // req #-# (grant #=# busy): the inner followed-by
    // is the property operand, not the left sequence.
    match &props[3].prop {
        Prop::FollowedBy(true, _, p) => {
            assert!(matches!(p.as_ref(), Prop::FollowedBy(false, ..)))
        }
        other => panic!("f4 {other:?}"),
    }
    // Combinator forms parse to the same AST.
    let parsed = parse_prop(&syn::parse_str("followed_by(a, b)").unwrap()).unwrap();
    assert_eq!(parsed, Prop::followed_by(leaf("a"), leaf("b")));
    let parsed = parse_prop(&syn::parse_str("followed_by_next(a, b)").unwrap()).unwrap();
    assert_eq!(parsed, Prop::followed_by_next(leaf("a"), leaf("b")));
    let e = parse_prop(&syn::parse_str("followed_by(overlap(a, b), c)").unwrap()).unwrap_err();
    assert!(e.contains("left operand is not a sequence"), "{e}");
    println!("followed-by evaluator exact");
}

#[test]
fn followed_by_smt_differential() {
    let ts = TransitionSystem {
        name: "followed_by_diff".into(),
        leaves: BTreeMap::from([
            ("a".to_string(), Expr::bool_var("a")),
            ("b".to_string(), Expr::bool_var("b")),
            ("c".to_string(), Expr::bool_var("c")),
        ]),
        ..Default::default()
    };
    let props: Vec<(&str, Prop)> = vec![
        ("fb_bool", Prop::followed_by(leaf("a"), leaf("b"))),
        ("fb_next_bool", Prop::followed_by_next(leaf("a"), leaf("b"))),
        ("fb_seq", Prop::followed_by(seq(), leaf("c"))),
        ("fb_seq_next", Prop::followed_by_next(seq(), leaf("c"))),
        (
            "fb_temporal_p",
            Prop::followed_by(leaf("a"), Prop::Delay(1, Box::new(leaf("b")))),
        ),
        (
            "fb_implies_p",
            Prop::followed_by(
                leaf("a"),
                Prop::Overlap(Box::new(leaf("b")), Box::new(leaf("c"))),
            ),
        ),
        (
            "not_fb",
            Prop::Not(Box::new(Prop::followed_by(seq(), leaf("c")))),
        ),
        (
            "disable_fb",
            Prop::DisableIf(
                Box::new(leaf("c")),
                Box::new(Prop::followed_by_next(seq(), leaf("b"))),
            ),
        ),
        (
            "abort_fb",
            Prop::Abort(
                ratchet_formal::prop::AbortKind::RejectOn,
                Box::new(leaf("c")),
                Box::new(Prop::followed_by(seq(), leaf("b"))),
            ),
        ),
    ];
    // Every 5-cycle trace: SMT bad = evaluator-false,
    // SMT hit = evaluator-true. Bounded forms decide
    // inside the trace (disable may abort: neither).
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
            assert_eq!(
                bad.eval(&env) != 0,
                verdict == Some(false),
                "{name} bad mismatch bits={bits:#x} verdict={verdict:?}"
            );
            assert_eq!(
                hit.eval(&env) != 0,
                verdict == Some(true),
                "{name} hit mismatch bits={bits:#x} verdict={verdict:?}"
            );
        }
        println!("followed-by SMT differential {name} exact");
    }
    // Liveness sequence/property refuse SMT by name.
    for prop in [
        Prop::followed_by(Prop::GotoUnbounded(Box::new(leaf("b")), 2), leaf("c")),
        Prop::followed_by(leaf("a"), Prop::StrongEventually(Box::new(leaf("b")))),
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
fn followed_by_monitor_native_forms() {
    let binds = vec![binding("a"), binding("b"), binding("c")];
    let named = |name: &str, prop: Prop| NamedProp {
        kind: PropKind::Assert,
        name: Some(name.to_string()),
        prop,
        form: ratchet_formal::prop::StmtForm::Property,
        action: None,
    };
    // Bounded forms: monitor exact, native deciding-
    // cycle expansion (##window), not native spelling.
    for (name, prop, needle) in [
        ("fb_seq", Prop::followed_by(seq(), leaf("c")), "##2"),
        (
            "fb_next",
            Prop::followed_by_next(leaf("a"), leaf("b")),
            "##1",
        ),
    ] {
        let n = named(name, prop);
        let mon = emit_monitor(&format!("mon_{name}"), &n, &binds).unwrap();
        assert!(
            mon.sv.contains("assign bad = attempt_valid &&"),
            "{}",
            mon.sv
        );
        let chk = emit_native_sva(&format!("chk_{name}"), &n, &binds).unwrap();
        assert!(
            chk.property.contains(needle),
            "{name}: {} lacks {needle}",
            chk.property
        );
        assert!(!chk.liveness);
    }
    // Liveness property: monitor refuses by name,
    // native spells #-# with the liveness operand.
    let live_p = named(
        "fb_live_p",
        Prop::followed_by(leaf("a"), Prop::StrongEventually(Box::new(leaf("b")))),
    );
    assert!(emit_monitor("mon_fb_live_p", &live_p, &binds)
        .err()
        .unwrap()
        .contains("liveness"));
    let chk = emit_native_sva("chk_fb_live_p", &live_p, &binds).unwrap();
    assert!(chk.property.contains("#-#"), "{}", chk.property);
    assert!(chk.property.contains("s_eventually"), "{}", chk.property);
    assert!(chk.liveness);
    // Liveness sequence: monitor refuses, native
    // spells the sequence #-# property.
    let live_seq = named(
        "fb_live_seq",
        Prop::followed_by_next(Prop::GotoUnbounded(Box::new(leaf("b")), 2), leaf("c")),
    );
    assert!(emit_monitor("mon_fb_live_seq", &live_seq, &binds)
        .err()
        .unwrap()
        .contains("liveness"));
    let chk = emit_native_sva("chk_fb_live_seq", &live_seq, &binds).unwrap();
    assert!(chk.property.contains("[->2]"), "{}", chk.property);
    assert!(chk.property.contains("#=#"), "{}", chk.property);
    // Disable over bounded followed-by: monitor exact,
    // native refuses (deciding-cycle expansion body).
    let dis = named(
        "fb_disable",
        Prop::DisableIf(
            Box::new(leaf("c")),
            Box::new(Prop::followed_by(seq(), leaf("b"))),
        ),
    );
    assert!(emit_monitor("mon_fb_disable", &dis, &binds).is_ok());
    let e = emit_native_sva("chk_fb_disable", &dis, &binds)
        .err()
        .unwrap();
    assert!(e.contains("deciding-cycle expansion"), "{e}");
    // Cover sequence / immediate forms refuse by name
    // through validate_form.
    let mut cover_seq = named("fb_cover_seq", Prop::followed_by(leaf("a"), leaf("b")));
    cover_seq.kind = PropKind::Cover;
    cover_seq.form = ratchet_formal::prop::StmtForm::Sequence;
    let e = cover_seq.validate_form().unwrap_err();
    assert!(e.contains("#-# followed-by"), "{e}");
    println!("followed-by monitor+native forms exact");
}
