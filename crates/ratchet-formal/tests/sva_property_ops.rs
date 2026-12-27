//! Cheap SVA property operators (2026-12-27 syntax
//! audit): `not`/`and`/`or`/`implies`/`iff`/`if`/`case`/
//! `nexttime`/`s_nexttime`/`until_with`/`s_until_with`.
//! Differential gates: sva! surface AST = combinator AST,
//! evaluator directed cases with mutation controls (the
//! neighbouring operator that must differ), SMT bad/hit
//! formulas vs evaluator over every trace, monitor/native
//! emission forms. Verilator differential for the forms it
//! supports (implies/iff) lives in native_sva.rs; temporal
//! if/case, nexttime, and until_with in complex property
//! expressions are Verilator-unsupported (checked
//! 2026-12-27), so their native texts are for external
//! formal tools and evaluator/SMT/monitor are exact here.

use ratchet_formal::prop::{parse_prop, NamedProp, Prop, PropExpr, PropKind};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::sv::{emit_monitor, emit_native_sva, BoundClass, BoundLeaf, Timing};
use ratchet_formal::ts::TransitionSystem;
use std::collections::BTreeMap;

fn leaf(name: &str) -> Prop {
    Prop::leaf(name)
}

/// Rows of (a, b, c, count) per cycle.
fn rows(spec: &[(u128, u128, u128, u128)]) -> Vec<BTreeMap<String, u128>> {
    spec.iter()
        .map(|(a, b, c, count)| {
            BTreeMap::from([
                ("a".to_string(), *a),
                ("b".to_string(), *b),
                ("c".to_string(), *c),
                ("count".to_string(), *count),
                ("mode".to_string(), *count),
            ])
        })
        .collect()
}

fn combinator(text: &str) -> Prop {
    let e: syn::Expr = syn::parse_str(text).expect("combinator parses");
    parse_prop(&e).unwrap_or_else(|err| panic!("{text}: {err}"))
}

#[test]
fn property_ops_surface_and_combinator_ast() {
    let props = ratchet::sva! {
        census(a, b, c, count, mode);
        p_not: assert property (@(posedge clk) not a);
        p_and: assert property (@(posedge clk) a ##1 b and c ##1 a);
        p_or: assert property (@(posedge clk) a or b);
        p_implies: assert property (@(posedge clk) a implies b);
        p_iff: assert property (@(posedge clk) a iff b);
        p_if: assert property (@(posedge clk) if (a) b);
        p_if_else: assert property (@(posedge clk) if (a) ##1 b else ##1 c);
        p_case: assert property (@(posedge clk) case (mode) 1, 2: b; 3: c; default: a; endcase);
        p_next: assert property (@(posedge clk) nexttime b);
        p_next2: assert property (@(posedge clk) nexttime [2] b);
        p_snext: assert property (@(posedge clk) s_nexttime [2] b);
        p_uw: assert property (@(posedge clk) a until_with b);
        p_suw: assert property (@(posedge clk) a s_until_with b);
        // Precedence: and/or bind tighter than implies/iff
        // (Verilator-checked for implies/and), until binds
        // tighter than and, |-> loosest.
        p_prec1: assert property (@(posedge clk) a implies b and c);
        p_prec2: assert property (@(posedge clk) a and b implies c);
        p_prec3: assert property (@(posedge clk) a until b and c);
        p_prec4: assert property (@(posedge clk) not a and b);
        // Arithmetic predicate ends at the infix operator.
        p_arith: assert property (@(posedge clk) count + 1 == 2 and a);
        p_guard: assert property (@(posedge clk) count != 0 && a / count == 0 and b);
    };
    let got: Vec<Prop> = props.into_iter().map(|p| p.prop).collect();
    let want = vec![
        Prop::Not(Box::new(leaf("a"))),
        // Sequence operands: sequence `and` over
        // concatenation nodes (repetition completion).
        Prop::SeqAnd(
            Box::new(Prop::Concat(
                Box::new(leaf("a")),
                1,
                Some(1),
                Box::new(leaf("b")),
            )),
            Box::new(Prop::Concat(
                Box::new(leaf("c")),
                1,
                Some(1),
                Box::new(leaf("a")),
            )),
        ),
        Prop::Or(vec![leaf("a"), leaf("b")]),
        Prop::implies(leaf("a"), leaf("b")),
        Prop::iff(leaf("a"), leaf("b")),
        Prop::If(Box::new(leaf("a")), Box::new(leaf("b")), None),
        Prop::If(
            Box::new(leaf("a")),
            // Leading ##1 seq_expr shape: Concat[true, 1, b].
            Box::new(Prop::Concat(
                Box::new(Prop::And(vec![])),
                1,
                Some(1),
                Box::new(leaf("b")),
            )),
            Some(Box::new(Prop::Concat(
                Box::new(Prop::And(vec![])),
                1,
                Some(1),
                Box::new(leaf("c")),
            ))),
        ),
        Prop::Case(
            PropExpr::Leaf("mode".into()),
            vec![
                (vec![PropExpr::Const(1), PropExpr::Const(2)], leaf("b")),
                (vec![PropExpr::Const(3)], leaf("c")),
            ],
            Some(Box::new(leaf("a"))),
        ),
        Prop::nexttime(1, leaf("b")),
        Prop::nexttime(2, leaf("b")),
        Prop::s_nexttime(2, leaf("b")),
        Prop::until_with(leaf("a"), leaf("b")),
        Prop::s_until_with(leaf("a"), leaf("b")),
        Prop::implies(
            leaf("a"),
            Prop::And(vec![leaf("b"), leaf("c")]),
        ),
        Prop::implies(
            Prop::And(vec![leaf("a"), leaf("b")]),
            leaf("c"),
        ),
        Prop::And(vec![
            Prop::WeakUntil(Box::new(leaf("a")), Box::new(leaf("b"))),
            leaf("c"),
        ]),
        Prop::And(vec![
            Prop::Not(Box::new(leaf("a"))),
            leaf("b"),
        ]),
    ];
    assert_eq!(&got[..want.len()], &want[..]);
    // Combinators build the identical AST.
    for (text, want) in [
        ("pnot(a)", &want[0]),
        ("pand(a, b)", &Prop::And(vec![leaf("a"), leaf("b")])),
        ("por(a, b)", &want[2]),
        ("implies(a, b)", &want[3]),
        ("iff(a, b)", &want[4]),
        ("pif(a, b)", &want[5]),
        ("pif(a, delay(1, b), delay(1, c))", &Prop::If(
            Box::new(leaf("a")),
            Box::new(Prop::Delay(1, Box::new(leaf("b")))),
            Some(Box::new(Prop::Delay(1, Box::new(leaf("c"))))),
        )),
        ("nexttime(b)", &want[8]),
        ("nexttime(2, b)", &want[9]),
        ("s_nexttime(2, b)", &want[10]),
        ("until_with(a, b)", &want[11]),
        ("s_until_with(a, b)", &want[12]),
    ] {
        assert_eq!(&combinator(text), want, "{text}");
    }
    // A census leaf named like an operator still parses
    // as a leaf where it cannot be the operator.
    let shadow = ratchet::sva! {
        census(not, and, req);
        p1: assert property (@(posedge clk) not |-> req);
        p2: assert property (@(posedge clk) and |-> req);
        p3: assert property (@(posedge clk) not req);
    };
    assert_eq!(
        shadow[0].prop,
        Prop::Overlap(Box::new(leaf("not")), Box::new(leaf("req")))
    );
    assert_eq!(
        shadow[1].prop,
        Prop::Overlap(Box::new(leaf("and")), Box::new(leaf("req")))
    );
    assert_eq!(shadow[2].prop, Prop::Not(Box::new(leaf("req"))));
    println!("property ops surface/combinator AST exact");
}

#[test]
fn property_ops_evaluator_directed() {
    // until_with vs until mutation: a drops on the b
    // cycle -- until passes, until_with fails.
    let uw = Prop::until_with(leaf("a"), leaf("b"));
    let un = Prop::WeakUntil(Box::new(leaf("a")), Box::new(leaf("b")));
    let tr = rows(&[(1, 0, 0, 0), (0, 1, 0, 0)]);
    assert_eq!(un.eval(&tr, 0), Some(true));
    assert_eq!(uw.eval(&tr, 0), Some(false), "a must hold through b");
    let tr = rows(&[(1, 0, 0, 0), (1, 1, 0, 0)]);
    assert_eq!(uw.eval(&tr, 0), Some(true));
    // b never: both weak and strong are undecided on a
    // finite trace (never a pass).
    let tr = rows(&[(1, 0, 0, 0), (1, 0, 0, 0)]);
    assert_eq!(uw.eval(&tr, 0), None);
    assert_eq!(
        Prop::s_until_with(leaf("a"), leaf("b")).eval(&tr, 0),
        None
    );
    // a false before b: decided false even if b later.
    let tr = rows(&[(1, 0, 0, 0), (0, 0, 0, 0), (1, 1, 0, 0)]);
    assert_eq!(uw.eval(&tr, 0), Some(false));

    // nexttime weak vs strong at trace end; inside the
    // trace both are ##n.
    let weak = Prop::nexttime(2, leaf("b"));
    let strong = Prop::s_nexttime(2, leaf("b"));
    let short = rows(&[(0, 0, 0, 0), (0, 0, 0, 0)]);
    assert_eq!(weak.eval(&short, 0), Some(true), "weak passes at end");
    assert_eq!(strong.eval(&short, 0), Some(false), "strong fails");
    let full = rows(&[(0, 0, 0, 0), (0, 0, 0, 0), (0, 1, 0, 0)]);
    assert_eq!(weak.eval(&full, 0), Some(true));
    assert_eq!(strong.eval(&full, 0), Some(true));
    let full0 = rows(&[(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)]);
    assert_eq!(weak.eval(&full0, 0), Some(false));
    // Disable abort inside the nexttime window wins over
    // the weak end-of-trace pass (prefix evaluation must
    // not decide weak nexttime early).
    let dis = Prop::DisableIf(Box::new(leaf("c")), Box::new(weak.clone()));
    assert_eq!(
        dis.eval(&rows(&[(0, 0, 0, 0), (0, 0, 1, 0)]), 0),
        None,
        "c at cycle 1 aborts before trace end decides weak"
    );
    assert_eq!(
        dis.eval(&rows(&[(0, 0, 0, 0), (0, 0, 0, 0)]), 0),
        Some(true)
    );
    let dis_strong =
        Prop::DisableIf(Box::new(leaf("c")), Box::new(strong.clone()));
    assert_eq!(
        dis_strong.eval(&rows(&[(0, 0, 0, 0), (0, 0, 1, 0)]), 0),
        None,
        "c at last cycle aborts strong end-of-trace failure"
    );

    // if: no-else vacuous, else selects, undecided
    // condition ($past at cycle 0) needs both branches
    // to agree.
    let pif = Prop::If(Box::new(leaf("a")), Box::new(leaf("b")), None);
    assert_eq!(pif.eval(&rows(&[(0, 0, 0, 0)]), 0), Some(true));
    assert_eq!(pif.eval(&rows(&[(1, 0, 0, 0)]), 0), Some(false));
    let pif_else = Prop::If(
        Box::new(Prop::Past(Box::new(leaf("a")))),
        Box::new(leaf("b")),
        Some(Box::new(leaf("c"))),
    );
    assert_eq!(
        pif_else.eval(&rows(&[(0, 1, 1, 0)]), 0),
        Some(true),
        "branches agree under undecided condition"
    );
    assert_eq!(pif_else.eval(&rows(&[(0, 1, 0, 0)]), 0), None);
    // Temporal if condition refuses by name, undecided.
    let bad_if = Prop::If(
        Box::new(Prop::Delay(1, Box::new(leaf("a")))),
        Box::new(leaf("b")),
        None,
    );
    let e = bad_if.breadth_error().unwrap();
    assert!(e.contains("property if condition"), "{e}");
    assert_eq!(bad_if.eval(&rows(&[(1, 1, 0, 0), (1, 1, 0, 0)]), 0), None);

    // case: first match wins (overlapping items),
    // multi-value item, default, no-match-no-default
    // true, arithmetic scrutinee.
    let case = Prop::Case(
        PropExpr::Leaf("mode".into()),
        vec![
            (vec![PropExpr::Const(1), PropExpr::Const(2)], leaf("b")),
            (vec![PropExpr::Const(2)], leaf("c")),
        ],
        Some(Box::new(leaf("a"))),
    );
    // mode=2 (count column), b=0, c=1: first item wins.
    assert_eq!(case.eval(&rows(&[(0, 0, 1, 2)]), 0), Some(false));
    assert_eq!(case.eval(&rows(&[(0, 1, 0, 1)]), 0), Some(true));
    assert_eq!(case.eval(&rows(&[(1, 0, 0, 7)]), 0), Some(true), "default");
    let case_nodefault = Prop::Case(
        PropExpr::Bin(
            "+",
            Box::new(PropExpr::Leaf("count".into())),
            Box::new(PropExpr::Const(1)),
        ),
        vec![(vec![PropExpr::Const(2)], leaf("b"))],
        None,
    );
    assert_eq!(
        case_nodefault.eval(&rows(&[(0, 0, 0, 5)]), 0),
        Some(true),
        "no match, no default: vacuously true"
    );
    assert_eq!(case_nodefault.eval(&rows(&[(0, 0, 0, 1)]), 0), Some(false));

    // implies/iff Kleene undecided operands; implies is
    // same-cycle, not sequence match-end |->.
    let imp = Prop::implies(
        Prop::DelayRange(1, 2, Box::new(leaf("b"))),
        leaf("c"),
    );
    assert_eq!(
        imp.eval(&rows(&[(0, 0, 1, 0), (0, 0, 0, 0), (0, 0, 0, 0)]), 0),
        Some(true),
        "consequent true decides under undecided antecedent"
    );
    assert_eq!(
        imp.eval(&rows(&[(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 0, 0)]), 0),
        Some(false)
    );
    let iff = Prop::iff(leaf("a"), Prop::Delay(1, Box::new(leaf("b"))));
    assert_eq!(iff.eval(&rows(&[(1, 0, 0, 0)]), 0), None);
    assert_eq!(
        iff.eval(&rows(&[(1, 0, 0, 0), (0, 1, 0, 0)]), 0),
        Some(true)
    );
    // implies vs |-> mutation: undecided antecedent
    // with true consequent decides implies (Kleene);
    // overlap stays undecided.
    let range = Prop::DelayRange(1, 2, Box::new(leaf("b")));
    let tr = rows(&[(0, 0, 1, 0), (0, 0, 0, 0)]);
    assert_eq!(
        Prop::implies(range.clone(), leaf("c")).eval(&tr, 0),
        Some(true)
    );
    assert_eq!(
        Prop::Overlap(Box::new(range), Box::new(leaf("c"))).eval(&tr, 0),
        None
    );
    println!("property ops evaluator directed exact");
}

#[test]
fn property_ops_smt_bad_hit_differential() {
    let ts = TransitionSystem {
        name: "property_ops_diff".into(),
        leaves: BTreeMap::from([
            ("a".to_string(), Expr::bool_var("a")),
            ("b".to_string(), Expr::bool_var("b")),
            ("c".to_string(), Expr::bool_var("c")),
            ("count".to_string(), Expr::bv_var("count", 3)),
            ("mode".to_string(), Expr::bv_var("mode", 3)),
        ]),
        ..Default::default()
    };
    let props: Vec<(&str, Prop)> = vec![
        ("not_seq", Prop::Not(Box::new(Prop::And(vec![
            leaf("a"),
            Prop::Delay(1, Box::new(leaf("b"))),
        ])))),
        ("and_seq", Prop::And(vec![
            Prop::And(vec![leaf("a"), Prop::Delay(1, Box::new(leaf("b")))]),
            Prop::Delay(2, Box::new(leaf("c"))),
        ])),
        ("or_seq", Prop::Or(vec![
            Prop::Delay(1, Box::new(leaf("b"))),
            Prop::Delay(2, Box::new(leaf("c"))),
        ])),
        ("implies", Prop::implies(
            Prop::DelayRange(1, 2, Box::new(leaf("b"))),
            leaf("c"),
        )),
        ("iff", Prop::iff(
            leaf("a"),
            Prop::Delay(1, Box::new(leaf("b"))),
        )),
        ("if_else", Prop::If(
            Box::new(leaf("a")),
            Box::new(Prop::Delay(1, Box::new(leaf("b")))),
            Some(Box::new(Prop::Delay(2, Box::new(leaf("c"))))),
        )),
        ("if_no_else", Prop::If(
            Box::new(leaf("a")),
            Box::new(Prop::Delay(1, Box::new(leaf("b")))),
            None,
        )),
        ("case", Prop::Case(
            PropExpr::Leaf("mode".into()),
            vec![
                (
                    vec![PropExpr::Const(1), PropExpr::Const(2)],
                    Prop::Delay(1, Box::new(leaf("b"))),
                ),
                (vec![PropExpr::Const(2)], leaf("c")),
            ],
            Some(Box::new(leaf("a"))),
        )),
        ("nexttime2", Prop::nexttime(2, leaf("b"))),
        ("s_nexttime2", Prop::s_nexttime(2, leaf("b"))),
        ("disable_nexttime", Prop::DisableIf(
            Box::new(leaf("c")),
            Box::new(Prop::nexttime(2, leaf("b"))),
        )),
        ("disable_if", Prop::DisableIf(
            Box::new(leaf("c")),
            Box::new(Prop::If(
                Box::new(leaf("a")),
                Box::new(Prop::Delay(2, Box::new(leaf("b")))),
                None,
            )),
        )),
        ("implies_and", Prop::implies(
            leaf("a"),
            Prop::And(vec![leaf("b"), Prop::Delay(1, Box::new(leaf("c")))]),
        )),
    ];
    // Every 4-cycle trace over (a, b, c) x count/mode in
    // 0..4 at cycle 0 (mode only matters at attempt).
    let cycles = 4usize;
    for (name, prop) in &props {
        let bad = prop.compile_at(&ts, 0, cycles).unwrap().not();
        let hit = prop.compile_hit_at(&ts, 0, cycles).unwrap();
        for bits in 0..(1u32 << (3 * cycles)) {
            for mode in 0..4u128 {
                let mut trace = Vec::new();
                let mut env: BTreeMap<String, u128> = BTreeMap::new();
                for t in 0..cycles {
                    let mut row = BTreeMap::new();
                    for (i, leaf_name) in ["a", "b", "c"].iter().enumerate() {
                        let v = ((bits >> (3 * t + i)) & 1) as u128;
                        row.insert(leaf_name.to_string(), v);
                        env.insert(format!("{leaf_name}@{t}"), v);
                    }
                    row.insert("count".to_string(), mode);
                    row.insert("mode".to_string(), mode);
                    env.insert(format!("count@{t}"), mode);
                    env.insert(format!("mode@{t}"), mode);
                    trace.push(row);
                }
                // Evaluator verdict on the full trace: the
                // SMT horizon is the deciding window, so
                // nexttime weak/strong agree with ##n here
                // (tick present in trace).
                let verdict = prop.eval(&trace, 0);
                assert_eq!(
                    bad.eval(&env) != 0,
                    verdict == Some(false),
                    "{name} bad mismatch bits={bits:#x} mode={mode} verdict={verdict:?}"
                );
                assert_eq!(
                    hit.eval(&env) != 0,
                    verdict == Some(true),
                    "{name} hit mismatch bits={bits:#x} mode={mode} verdict={verdict:?}"
                );
            }
        }
        println!("property ops SMT differential {name} exact");
    }
    // until_with is liveness: SMT/monitor refuse by name.
    let uw = Prop::until_with(leaf("a"), leaf("b"));
    let e = uw.compile_at(&ts, 0, 4).unwrap_err();
    assert!(e.contains("until_with"), "{e}");
    assert!(uw.is_liveness() && uw.window().is_none());
}

fn binding(leaf_name: &str, width: u32) -> BoundLeaf {
    BoundLeaf {
        leaf: leaf_name.to_string(),
        class: BoundClass::CalleeCalled,
        sort: Sort::Bv(width),
        width,
        timing: Timing::Comb,
        expr: leaf_name.to_string(),
        init: 0,
        uninit: false,
    }
}

#[test]
fn property_ops_monitor_and_native_forms() {
    let binds = vec![
        binding("a", 1),
        binding("b", 1),
        binding("c", 1),
        binding("mode", 3),
    ];
    let named = |kind: PropKind, name: &str, prop: Prop| NamedProp {
        kind,
        name: Some(name.to_string()),
        prop,
        form: ratchet_formal::prop::StmtForm::Property,
        action: None,
    };
    // Monitor emits for every bounded form; window is
    // the deciding offset.
    for (name, prop, window) in [
        ("m_implies", Prop::implies(leaf("a"), Prop::Delay(1, Box::new(leaf("b")))), 1),
        ("m_iff", Prop::iff(leaf("a"), leaf("b")), 0),
        ("m_if", Prop::If(
            Box::new(leaf("a")),
            Box::new(Prop::Delay(2, Box::new(leaf("b")))),
            Some(Box::new(leaf("c"))),
        ), 2),
        ("m_case", Prop::Case(
            PropExpr::Leaf("mode".into()),
            vec![(vec![PropExpr::Const(1)], Prop::Delay(1, Box::new(leaf("b"))))],
            Some(Box::new(leaf("a"))),
        ), 1),
        ("m_next", Prop::nexttime(2, leaf("b")), 2),
        ("m_snext", Prop::s_nexttime(2, leaf("b")), 2),
    ] {
        let mon = emit_monitor(name, &named(PropKind::Assert, name, prop), &binds)
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(mon.window, window, "{name}");
    }
    // Monitor refuses until_with by name (liveness).
    let e = emit_monitor(
        "m_uw",
        &named(PropKind::Assert, "m_uw", Prop::until_with(leaf("a"), leaf("b"))),
        &binds,
    )
    .err()
    .unwrap();
    assert!(e.contains("liveness"), "{e}");

    // Native texts spell the IEEE operators.
    for (name, prop, needle) in [
        ("n_implies", Prop::implies(leaf("a"), leaf("b")), "implies"),
        ("n_iff", Prop::iff(leaf("a"), leaf("b")), "iff"),
        ("n_if", Prop::If(
            Box::new(leaf("a")),
            Box::new(leaf("b")),
            Some(Box::new(leaf("c"))),
        ), "if ("),
        ("n_case", Prop::Case(
            PropExpr::Leaf("mode".into()),
            vec![(vec![PropExpr::Const(1), PropExpr::Const(2)], leaf("b"))],
            Some(Box::new(leaf("a"))),
        ), "case ("),
        ("n_next", Prop::nexttime(2, leaf("b")), "nexttime [2]"),
        ("n_snext", Prop::s_nexttime(1, leaf("b")), "s_nexttime"),
        ("n_uw", Prop::until_with(leaf("a"), leaf("b")), "until_with"),
        ("n_suw", Prop::s_until_with(leaf("a"), leaf("b")), "s_until_with"),
        ("n_and", Prop::And(vec![leaf("a"), leaf("b")]), "&&"),
        ("n_and_seq", Prop::And(vec![Prop::Delay(1, Box::new(leaf("b"))), leaf("c")]), " and "),
        ("n_or", Prop::Or(vec![leaf("a"), leaf("b")]), "||"),
        ("n_not", Prop::Not(Box::new(leaf("a"))), "!"),
        ("n_not_seq", Prop::Not(Box::new(Prop::Delay(1, Box::new(leaf("b"))))), "not"),
    ] {
        let chk = emit_native_sva(name, &named(PropKind::Assert, name, prop), &binds)
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        assert!(
            chk.property.contains(needle),
            "{name}: property {} lacks {needle}",
            chk.property
        );
    }
    // Nested always through a new operator still refuses
    // native by name; disable over an if containing a
    // deciding expansion refuses native, monitor exact.
    let nested_always = named(
        PropKind::Assert,
        "nested_always",
        Prop::If(
            Box::new(leaf("a")),
            Box::new(Prop::Always(Box::new(leaf("b")))),
            None,
        ),
    );
    let e = emit_native_sva("chk_na", &nested_always, &binds)
        .err()
        .unwrap();
    assert!(e.contains("nested always"), "{e}");
    let dis_expansion = named(
        PropKind::Assert,
        "dis_expansion",
        Prop::DisableIf(
            Box::new(leaf("c")),
            Box::new(Prop::If(
                Box::new(leaf("a")),
                Box::new(Prop::Goto(Box::new(leaf("b")), 1, 3)),
                None,
            )),
        ),
    );
    assert!(emit_monitor("mon_de", &dis_expansion, &binds).is_ok());
    let e = emit_native_sva("chk_de", &dis_expansion, &binds)
        .err()
        .unwrap();
    assert!(e.contains("deciding-cycle expansion"), "{e}");
    println!("property ops monitor/native forms exact");
}
