//! Sampled-value system functions (2026-12-25):
//! `$rose`/`$fell`/`$stable`/`$changed`/`$onehot`/
//! `$onehot0`/`$countones` over census leaves, exact
//! IEEE 1800 semantics (LSB edge, full-value stability,
//! bit population), across evaluator, SMT monitor
//! compilation, monitor RTL, and native SVA emission.
//! History functions are undecided at attempt cycle 0.
//! Differential: evaluator vs SMT (pair-required) on
//! directed assignments; monitor vs native SVA under
//! Verilator lives in native_sva.rs cases. Mutation:
//! the historical boolean desugaring of `$stable(count)`
//! (nonzero-ness) is caught by the 2 -> 3 trace.

use ratchet_formal::prop::{parse_prop, NamedProp, Prop, PropExpr, PropKind, SysFn};
use ratchet_formal::smt::{check_both, Expr, Query, Sort};
use ratchet_formal::sv::{emit_monitor, emit_native_sva, BoundClass, BoundLeaf, Timing};
use ratchet_formal::ts::TransitionSystem;
use ratchet_formal::solver_gate;
use std::collections::BTreeMap;

fn rows(spec: &[(&str, &[u128])]) -> Vec<BTreeMap<String, u128>> {
    let n = spec[0].1.len();
    (0..n)
        .map(|t| {
            spec.iter()
                .map(|(k, v)| (k.to_string(), v[t]))
                .collect()
        })
        .collect()
}

#[test]
fn sysfn_evaluator_exact_semantics() {
    // count: 2,3,3,2,0,1 -- LSB and full-value edges
    // differ: 2->3 is $rose and $changed, not $stable,
    // even though nonzero-ness is stable (the old
    // boolean desugaring would wrongly pass $stable).
    let trace = rows(&[
        ("count", &[2, 3, 3, 2, 0, 1]),
        ("grant", &[1, 2, 3, 0, 4, 6]),
        ("req", &[0, 1, 1, 0, 0, 1]),
    ]);
    let at = |p: &Prop| -> Vec<Option<bool>> {
        (0..trace.len()).map(|t| p.eval(&trace, t)).collect()
    };
    assert_eq!(
        at(&Prop::rose("count")),
        vec![None, Some(true), Some(false), Some(false), Some(false), Some(true)]
    );
    assert_eq!(
        at(&Prop::fell("count")),
        vec![None, Some(false), Some(false), Some(true), Some(false), Some(false)]
    );
    assert_eq!(
        at(&Prop::stable("count")),
        vec![None, Some(false), Some(true), Some(false), Some(false), Some(false)]
    );
    assert_eq!(
        at(&Prop::changed("count")),
        vec![None, Some(true), Some(false), Some(true), Some(true), Some(true)]
    );
    assert_eq!(
        at(&Prop::rose("req")),
        vec![None, Some(true), Some(false), Some(false), Some(false), Some(true)]
    );
    // Bit population: decided at cycle 0 (no history).
    assert_eq!(
        at(&Prop::onehot("grant")),
        vec![Some(true), Some(true), Some(false), Some(false), Some(true), Some(false)]
    );
    assert_eq!(
        at(&Prop::onehot0("grant")),
        vec![Some(true), Some(true), Some(false), Some(true), Some(true), Some(false)]
    );
    let countones_le1 = Prop::ArithCmp {
        lhs: PropExpr::CountOnes(Box::new(PropExpr::Leaf("grant".into()))),
        op: "<=",
        rhs: PropExpr::Const(1),
    };
    assert_eq!(at(&countones_le1), at(&Prop::onehot0("grant")));
    let countones_eq2 = Prop::ArithCmp {
        lhs: PropExpr::CountOnes(Box::new(PropExpr::Leaf("grant".into()))),
        op: "==",
        rhs: PropExpr::Const(2),
    };
    assert_eq!(
        at(&countones_eq2),
        vec![Some(false), Some(false), Some(true), Some(false), Some(false), Some(true)]
    );
    // Mutation control: boolean-desugared $stable(count)
    // passes 2->3; exact SysFn fails it. The directed
    // trace distinguishes the two semantics.
    let desugared = Prop::Or(vec![
        Prop::And(vec![
            Prop::leaf("count"),
            Prop::Past(Box::new(Prop::leaf("count"))),
        ]),
        Prop::And(vec![
            Prop::Not(Box::new(Prop::leaf("count"))),
            Prop::Not(Box::new(Prop::Past(Box::new(Prop::leaf("count"))))),
        ]),
    ]);
    assert_eq!(desugared.eval(&trace, 1), Some(true), "mutant passes 2->3");
    assert_eq!(Prop::stable("count").eval(&trace, 1), Some(false));
    println!("sysfn evaluator exact; stable mutant distinguished");
}

#[test]
fn sysfn_surfaces_parse_and_refuse() {
    // Combinator surface.
    for (text, kind) in [
        ("rose(req)", SysFn::Rose),
        ("fell(req)", SysFn::Fell),
        ("stable(count)", SysFn::Stable),
        ("changed(count)", SysFn::Changed),
        ("onehot(grant)", SysFn::OneHot),
        ("onehot0(grant)", SysFn::OneHot0),
    ] {
        let e: syn::Expr = syn::parse_str(text).unwrap();
        let leaf = text.split('(').nth(1).unwrap().trim_end_matches(')');
        assert_eq!(
            parse_prop(&e).unwrap(),
            Prop::SysFn(kind, Box::new(PropExpr::Leaf(leaf.to_string()))),
            "{text}"
        );
    }
    let e: syn::Expr = syn::parse_str("countones(grant) <= 1").unwrap();
    assert_eq!(
        parse_prop(&e).unwrap(),
        Prop::ArithCmp {
            lhs: PropExpr::CountOnes(Box::new(PropExpr::Leaf("grant".into()))),
            op: "<=",
            rhs: PropExpr::Const(1),
        }
    );
    // Non-leaf expression argument (2026-12-27 sysfn
    // args); boolean-operator combinator form refuses
    // by name (arithmetic operand only there).
    let e: syn::Expr = syn::parse_str("rose(req && grant)").unwrap();
    let err = parse_prop(&e).unwrap_err();
    assert!(err.contains("not an expression operand"), "{err}");
    let e: syn::Expr = syn::parse_str("countones(grant + 1) == 1").unwrap();
    assert!(parse_prop(&e).is_ok());

    // sva! surface: leaf forms lower to SysFn nodes,
    // $countones comparison to ArithCmp.
    let props = ratchet::sva! {
        census(req, grant, count, busy);
        edge: assert property (@(posedge clk) $rose(req) |-> ##[1:4] busy);
        quiet: assert property (@(posedge clk) $fell(req) |=> $stable(count));
        arb: assert property (@(posedge clk) $onehot0(grant) && $countones(grant) <= 1);
        chg: cover property (@(posedge clk) $changed(count));
    };
    assert_eq!(props.len(), 4);
    assert!(matches!(
        &props[0].prop,
        Prop::Overlap(a, _) if **a == Prop::rose("req")
    ));
    assert!(matches!(
        &props[1].prop,
        Prop::NonOverlap(a, b)
            if **a == Prop::fell("req") && **b == Prop::stable("count")
    ));
    assert_eq!(
        props[2].prop,
        Prop::And(vec![
            Prop::onehot0("grant"),
            Prop::ArithCmp {
                lhs: PropExpr::CountOnes(Box::new(PropExpr::Leaf("grant".into()))),
                op: "<=",
                rhs: PropExpr::Const(1),
            },
        ])
    );
    assert_eq!(props[3].prop, Prop::changed("count"));

    // Unknown leaf refuses by name; non-leaf bit
    // function over an expression parses (sysfn args).
    let err = ratchet_derive::expand_sva(
        "census(req); assert property (@(posedge clk) $rose(nope));"
            .parse()
            .unwrap(),
    )
    .expect_err("unknown leaf must refuse");
    assert!(err.to_string().contains("unknown leaf"), "{err}");
    assert!(ratchet_derive::expand_sva(
        "census(req, grant); assert property (@(posedge clk) $onehot(req && grant));"
            .parse()
            .unwrap(),
    )
    .is_ok());
    println!("sysfn surfaces parse; refusals named");
}

fn sysfn_ts() -> TransitionSystem {
    let mut leaves = BTreeMap::new();
    leaves.insert("req".to_string(), Expr::bool_var("req"));
    leaves.insert("grant".to_string(), Expr::bv_var("grant", 4));
    leaves.insert("count".to_string(), Expr::bv_var("count", 4));
    leaves.insert("occ".to_string(), Expr::int_var("occ"));
    TransitionSystem {
        name: "sysfn".into(),
        leaves,
        ..Default::default()
    }
}

#[test]
fn sysfn_smt_differential_and_refusals() {
    if !solver_gate("sysfn_smt_differential_and_refusals") {
        return;
    }
    let ts = sysfn_ts();
    // (prop, assignments at cycles 0/1, expected at t=1)
    let cases: Vec<(Prop, Vec<(&str, Expr)>, bool)> = vec![
        (
            Prop::stable("count"),
            vec![("count@0", Expr::bv(2, 4)), ("count@1", Expr::bv(3, 4))],
            false,
        ),
        (
            Prop::stable("count"),
            vec![("count@0", Expr::bv(3, 4)), ("count@1", Expr::bv(3, 4))],
            true,
        ),
        (
            Prop::rose("count"),
            vec![("count@0", Expr::bv(2, 4)), ("count@1", Expr::bv(3, 4))],
            true,
        ),
        (
            Prop::rose("count"),
            vec![("count@0", Expr::bv(1, 4)), ("count@1", Expr::bv(3, 4))],
            false,
        ),
        (
            Prop::fell("count"),
            vec![("count@0", Expr::bv(3, 4)), ("count@1", Expr::bv(2, 4))],
            true,
        ),
        (
            Prop::changed("count"),
            vec![("count@0", Expr::bv(2, 4)), ("count@1", Expr::bv(3, 4))],
            true,
        ),
        (
            Prop::onehot("grant"),
            vec![("grant@1", Expr::bv(4, 4))],
            true,
        ),
        (
            Prop::onehot("grant"),
            vec![("grant@1", Expr::bv(6, 4))],
            false,
        ),
        (
            Prop::onehot0("grant"),
            vec![("grant@1", Expr::bv(0, 4))],
            true,
        ),
        (
            Prop::ArithCmp {
                lhs: PropExpr::CountOnes(Box::new(PropExpr::Leaf("grant".into()))),
                op: "==",
                rhs: PropExpr::Const(2),
            },
            vec![("grant@1", Expr::bv(6, 4))],
            true,
        ),
        (
            Prop::rose("req"),
            vec![
                ("req@0", Expr::Bool(false)),
                ("req@1", Expr::Bool(true)),
            ],
            true,
        ),
        // Int leaf: stable/rose exact (count projection).
        (
            Prop::stable("occ"),
            vec![("occ@0", Expr::int(2)), ("occ@1", Expr::int(3))],
            false,
        ),
        (
            Prop::rose("occ"),
            vec![("occ@0", Expr::int(2)), ("occ@1", Expr::int(3))],
            true,
        ),
    ];
    for (prop, assigns, expected) in &cases {
        let compiled = prop.compile_at(&ts, 1, 2).unwrap();
        let mut q = Query::new();
        for (name, val) in assigns {
            let sort = val.sort();
            q.assert(Expr::eq(Expr::var(*name, sort), val.clone()));
        }
        // Assert the opposite of the expected verdict:
        // UNSAT on both engines iff compilation agrees
        // with the evaluator semantics.
        q.assert(if *expected {
            compiled.not()
        } else {
            compiled
        });
        let (z, c) = check_both(&q);
        assert!(
            z.is_unsat() && c.is_unsat(),
            "{prop:?} assigns {assigns:?} expected {expected}: z3 unsat={} cvc5 unsat={}",
            z.is_unsat(),
            c.is_unsat()
        );
    }
    // History at attempt 0 refuses; Int bit functions
    // refuse by name (no width).
    let e = Prop::stable("count").compile_at(&ts, 0, 2).unwrap_err();
    assert!(e.contains("$stable at attempt cycle 0"), "{e}");
    let e = Prop::onehot("occ").compile_at(&ts, 1, 2).unwrap_err();
    assert!(e.contains("Int-sorted"), "{e}");
    let e = Prop::ArithCmp {
        lhs: PropExpr::CountOnes(Box::new(PropExpr::Leaf("occ".into()))),
        op: "<=",
        rhs: PropExpr::Const(1),
    }
    .compile_at(&ts, 1, 2)
    .unwrap_err();
    assert!(e.contains("Int-sorted"), "{e}");
    println!("sysfn SMT differential pair-required UNSAT x{}", cases.len());
}

fn binding(leaf: &str, width: u32) -> BoundLeaf {
    BoundLeaf {
        leaf: leaf.to_string(),
        class: BoundClass::CalleeCalled,
        sort: Sort::Bv(width),
        width,
        timing: Timing::Comb,
        expr: leaf.to_string(),
        init: 0,
        uninit: false,
    }
}

#[test]
fn sysfn_monitor_and_native_text() {
    let binds = vec![binding("req", 1), binding("grant", 4), binding("count", 4)];
    let named = |name: &str, prop: Prop| NamedProp {
        kind: PropKind::Assert,
        name: Some(name.to_string()),
        prop,
        form: ratchet_formal::prop::StmtForm::Property,
        action: None,
    };
    // Native spellings + history guard.
    let out = emit_native_sva(
        "chk",
        &named(
            "p_sysfn",
            Prop::And(vec![
                Prop::rose("req"),
                Prop::stable("count"),
                Prop::onehot0("grant"),
                Prop::ArithCmp {
                    lhs: PropExpr::CountOnes(Box::new(PropExpr::Leaf("grant".into()))),
                    op: "<=",
                    rhs: PropExpr::Const(1),
                },
            ]),
        ),
        &binds,
    )
    .unwrap();
    for spelling in [
        "$rose(leaf_req)",
        "$stable(leaf_count)",
        "$onehot0(leaf_grant)",
        "$countones(leaf_grant)",
    ] {
        assert!(out.property.contains(spelling), "{spelling} in {}", out.property);
    }
    assert_eq!(out.past, 1);
    assert!(out.sv.contains("cycle_count < 32'd1"), "{}", out.sv);

    // One-hot alone needs no history.
    let out = emit_native_sva("chk", &named("p_oh", Prop::onehot("grant")), &binds).unwrap();
    assert_eq!(out.past, 0);
    assert!(out.property.contains("$onehot(leaf_grant)"), "{}", out.property);

    // Monitor: history register + attempt-relative
    // expansion; past depth reported.
    let mon = emit_monitor(
        "mon",
        &named(
            "p_sysfn",
            Prop::And(vec![
                Prop::stable("count"),
                Prop::changed("grant"),
                Prop::onehot("grant"),
            ]),
        ),
        &binds,
    )
    .unwrap();
    assert_eq!(mon.past, 1);
    assert_eq!(mon.window, 0);
    assert!(mon.sv.contains("hist_count_1"), "{}", mon.sv);
    assert!(mon.sv.contains("$onehot(leaf_grant)"), "{}", mon.sv);
    println!("sysfn monitor/native text as expected");
}
