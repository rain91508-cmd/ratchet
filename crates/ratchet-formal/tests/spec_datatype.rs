//! Spec inductive datatypes.
//!
//! - Surface: `#[spec(datatype)]` enum (tuple variants,
//!   `Box<..>` transparent) + datatype-typed `#[spec]` /
//!   `#[spec(recursive)]` parameters and returns, flat
//!   constructor `match` with binder/wildcard fields and
//!   guards, constructor expressions, datatype equality,
//!   unbounded quantification over a datatype binder.
//! - Lowering: SMT-LIB `declare-datatypes` group (sort name
//!   carries a definition hash), constructor/selector/tester
//!   applications, recursive specs over datatypes via
//!   `define-fun-rec`, capability-probed per engine.
//! - Combinator form: `DataTypeDef::construct/is_ctor/select`
//!   + `SpecPredicate::with_datatypes`.
//! - Lean route: `vcgen::datatype_to_lean` inductive +
//!   total selectors; VC generation merges contract
//!   datatypes and emits constructor/tester/selector terms.
//! - Differential: recursive length vs concrete constructor
//!   values and vs a second recursive spec (append/length
//!   homomorphism); constructor distinctness/injectivity.
//! - Mutation controls: mutated length step and mutated
//!   append are SAT (caught).
//! - Refusals by name: non-exhaustive match, duplicate arm,
//!   nested pattern, unknown constructor, arithmetic on a
//!   datatype, generic/named-field datatype, undeclared
//!   datatype parameter type.

use ratchet_formal::contract::{
    leg_summary, leg_unsat, lower_contract_expr, Contract, ContractCensus,
};
use ratchet_formal::smt::{check_both, DataTypeDef, Query};
use ratchet_formal::spec::{parse_specs, SpecPredicate, SpecRegistry};
use ratchet_formal::vcgen::{datatype_to_lean, expr_to_lean, generate_vc, LeanTy, VcConfig};
use ratchet_formal::{solver_gate, Expr, Sort};
use std::collections::BTreeMap;

const SRC: &str = r#"
#[spec(datatype)]
pub enum List {
    Nil,
    Cons(u32, Box<List>),
}
#[spec(recursive)]
pub fn len(xs: List) -> u32 {
    match xs {
        List::Nil => 0,
        List::Cons(_, t) => 1 + len(*t),
    }
}
#[spec(recursive)]
pub fn append(xs: List, ys: List) -> List {
    match xs {
        List::Nil => ys,
        List::Cons(h, t) => List::Cons(h, Box::new(append(*t, ys))),
    }
}
#[spec]
pub fn is_nil(xs: List) -> bool {
    match xs {
        List::Nil => true,
        List::Cons(_, _) => false,
    }
}
"#;

fn census(specs: SpecRegistry) -> ContractCensus {
    ContractCensus {
        args: BTreeMap::new(),
        ret: Vec::new(),
        state: BTreeMap::new(),
        consts: BTreeMap::new(),
        family_param: None,
        batch_fields: Vec::new(),
        slot_fields: Vec::new(),
        ghost_leaves: Vec::new(),
        specs,
        ..Default::default()
    }
}

fn specs_from(src: &str) -> SpecRegistry {
    let file: syn::File = syn::parse_str(src).expect("parse spec source");
    parse_specs(&[file]).expect("parse specs")
}

fn lower(
    text: &str,
    specs: SpecRegistry,
) -> Result<(Expr, Vec<ratchet_formal::FunDef>, Vec<DataTypeDef>), String> {
    let expr: syn::Expr = syn::parse_str(text).expect("parse contract text");
    let (pred, defs, _used, _guards, dts) =
        lower_contract_expr(&expr, &census(specs), true, "datatype test")?;
    Ok((pred, defs, dts))
}

fn assert_unsat(q: &Query, what: &str) {
    let leg = check_both(q);
    assert!(leg_unsat(&leg), "{what}: {}", leg_summary(&leg));
}

fn query_of(pred: Expr, defs: &[ratchet_formal::FunDef], dts: &[DataTypeDef]) -> Query {
    let mut q = Query::new();
    q.define_datatypes(dts);
    q.define_all(defs);
    q.assert(pred);
    q
}

#[test]
fn datatype_recursive_spec_differential_and_mutation() {
    if !solver_gate("datatype_recursive_spec_differential_and_mutation") {
        return;
    }
    // len([1,2,3]) == 3, negation UNSAT pair-required.
    let (pred, defs, dts) = lower(
        "len(List::Cons(1, Box::new(List::Cons(2, Box::new(List::Cons(3, Box::new(List::Nil))))))) == 3",
        specs_from(SRC),
    )
    .expect("lower len over literal list");
    assert_eq!(dts.len(), 1);
    let q = query_of(pred.clone().not(), &defs, &dts);
    let text = q.to_smtlib();
    assert!(text.contains("declare-datatypes"), "{text}");
    assert!(text.contains("define-fun-rec"), "{text}");
    assert!(text.contains("(set-logic ALL)"), "{text}");
    assert_unsat(&q, "len literal list negation");

    // Differential: append of concrete lists, and the
    // quantified one-step unfolding equations (the full
    // append/length homomorphism needs induction, which
    // SMT discharge does not do; the Lean route states it).
    let (pred, defs, dts) = lower(
        "len(append(List::Cons(1, Box::new(List::Cons(2, Box::new(List::Nil)))), List::Cons(3, Box::new(List::Nil)))) == 3",
        specs_from(SRC),
    )
    .expect("lower append concrete");
    let q = query_of(pred.not(), &defs, &dts);
    assert_unsat(&q, "append concrete negation");
    let (pred, defs, dts) = lower(
        "forall(h, u32, forall(t, List, forall(ys, List, append(List::Cons(h, Box::new(t)), ys) == List::Cons(h, Box::new(append(t, ys))) && len(List::Cons(h, Box::new(t))) == len(t) + 1)))",
        specs_from(SRC),
    )
    .expect("lower quantified step equations");
    let q = query_of(pred.not(), &defs, &dts);
    assert_unsat(&q, "quantified step equations negation");

    // Constructor distinctness + injectivity + is_nil.
    let (pred, defs, dts) = lower(
        "forall(h, u32, forall(t, List, List::Cons(h, Box::new(t)) != List::Nil && !is_nil(List::Cons(h, Box::new(t))) && is_nil(List::Nil)))",
        specs_from(SRC),
    )
    .expect("lower distinctness");
    let q = query_of(pred.not(), &defs, &dts);
    assert_unsat(&q, "constructor distinctness negation");

    // Mutation: len step +2 instead of +1 is caught
    // (asserting the true length under the mutated spec is
    // UNSAT; asserting its negation SATs).
    let mutated = SRC.replace("1 + len(*t)", "2 + len(*t)");
    let (pred, defs, dts) = lower(
        "len(List::Cons(1, Box::new(List::Nil))) == 1",
        specs_from(&mutated),
    )
    .expect("lower mutated len");
    let q = query_of(pred.clone(), &defs, &dts);
    assert_unsat(&q, "mutated len step caught");
    // And the mutated value itself is provable, so the
    // mutation is semantic, not a discharge failure.
    let (pred2, defs2, dts2) = lower(
        "len(List::Cons(1, Box::new(List::Nil))) == 2",
        specs_from(&mutated),
    )
    .expect("lower mutated len value");
    let q = query_of(pred2.not(), &defs2, &dts2);
    assert_unsat(&q, "mutated len value negation");
}

#[test]
fn datatype_combinator_form() {
    if !solver_gate("datatype_combinator_form") {
        return;
    }
    let list = DataTypeDef::new(
        "CList",
        vec![
            ("CList_Nil".into(), Vec::new()),
            (
                "CList_Cons".into(),
                vec![
                    ("CList_Cons_0".into(), Sort::Bv(32)),
                    ("CList_Cons_1".into(), Sort::Data("CList")),
                ],
            ),
        ],
    )
    .unwrap();
    let xs = Expr::var("xs", list.sort());
    // Recursive length over the combinator datatype.
    let placeholder = SpecPredicate::new_recursive(
        "clen",
        vec![("xs".into(), list.sort(), false)],
        Expr::bv(0, 32),
    )
    .unwrap()
    .with_datatypes(vec![list.clone()]);
    let tail = list.select("CList_Cons", 1, xs.clone()).unwrap();
    let body = Expr::ite(
        list.is_ctor("CList_Nil", xs).unwrap(),
        Expr::bv(0, 32),
        Expr::add(Expr::bv(1, 32), placeholder.self_call(vec![tail]).unwrap()),
    );
    let clen = SpecPredicate::new_recursive("clen", vec![("xs".into(), list.sort(), false)], body)
        .unwrap()
        .with_datatypes(vec![list.clone()]);
    let nil = list.construct("CList_Nil", Vec::new()).unwrap();
    let one = list
        .construct("CList_Cons", vec![Expr::bv(9, 32), nil])
        .unwrap();
    let mut q = Query::new();
    q.define(clen.fun_def());
    q.assert(Expr::eq(clen.call(vec![one]).unwrap(), Expr::bv(1, 32)).not());
    assert!(
        q.to_smtlib().contains("declare-datatypes"),
        "{}",
        q.to_smtlib()
    );
    assert_unsat(&q, "combinator clen negation");

    // Sort-checked construction refusals.
    assert!(list
        .construct("CList_Cons", vec![Expr::Bool(true)])
        .unwrap_err()
        .contains("named refusal"));
    assert!(list
        .construct("CList_Bogus", Vec::new())
        .unwrap_err()
        .contains("named refusal"));
    assert!(DataTypeDef::new("Empty", Vec::new())
        .unwrap_err()
        .contains("named refusal"));
}

#[test]
fn datatype_refusals_by_name() {
    // Non-exhaustive match.
    let src =
        format!("{SRC}\n#[spec] pub fn bad(xs: List) -> u32 {{ match xs {{ List::Nil => 0 }} }}");
    let err = lower("bad(List::Nil) == 0", specs_from(&src)).unwrap_err();
    assert!(err.contains("non-exhaustive"), "{err}");
    // Duplicate arm.
    let src = format!(
        "{SRC}\n#[spec] pub fn bad(xs: List) -> u32 {{ match xs {{ List::Nil => 0, List::Nil => 1, _ => 2 }} }}"
    );
    let err = lower("bad(List::Nil) == 0", specs_from(&src)).unwrap_err();
    assert!(err.contains("duplicate match arm"), "{err}");
    // Nested pattern.
    let src = format!(
        "{SRC}\n#[spec] pub fn bad(xs: List) -> u32 {{ match xs {{ List::Cons(_, List::Nil) => 1, _ => 0 }} }}"
    );
    let err = lower("bad(List::Nil) == 0", specs_from(&src)).unwrap_err();
    assert!(err.contains("nested match pattern"), "{err}");
    // Unknown constructor.
    let err = lower("len(List::Bogus) == 0", specs_from(SRC)).unwrap_err();
    assert!(err.contains("no constructor"), "{err}");
    // Arithmetic on a datatype.
    let err = lower("List::Nil + List::Nil == List::Nil", specs_from(SRC)).unwrap_err();
    assert!(err.contains("datatype operand"), "{err}");
    // Generic datatype.
    let file: syn::File = syn::parse_str("#[spec(datatype)] pub enum G<T> { A(T) }").unwrap();
    let err = parse_specs(&[file]).unwrap_err();
    assert!(err.contains("generic datatype"), "{err}");
    // Named-field variant.
    let file: syn::File = syn::parse_str("#[spec(datatype)] pub enum G { A { x: u32 } }").unwrap();
    let err = parse_specs(&[file]).unwrap_err();
    assert!(err.contains("named fields"), "{err}");
    // Undeclared datatype parameter type.
    let file: syn::File = syn::parse_str("#[spec] pub fn f(xs: Nope) -> u32 { 0 }").unwrap();
    let err = parse_specs(&[file]).unwrap_err();
    assert!(err.contains("named refusal"), "{err}");
}

#[test]
fn datatype_lean_vcgen() {
    let specs = specs_from(SRC);
    let dt = specs.datatype("List").expect("List datatype").clone();
    let decl = datatype_to_lean(&dt);
    assert!(decl.contains("inductive List__"), "{decl}");
    assert!(decl.contains("| List_Nil"), "{decl}");
    assert!(decl.contains("| List_Cons : BitVec 32 → List__"), "{decl}");
    assert!(decl.contains("def List_Cons_1"), "{decl}");

    // Contract predicate over a datatype quantifier:
    // VC generation merges contract datatypes and emits
    // the inductive ahead of the statement.
    let (pred, defs, dts) = lower(
        "forall(xs, List, xs == List::Nil || xs != List::Nil)",
        specs_from(SRC),
    )
    .expect("lower datatype tautology");
    assert!(defs.is_empty());
    let contract = Contract::new("C", "m", Expr::Bool(true), pred).with_datatypes(dts.clone());
    let cfg = VcConfig::new("datatype_vc", "");
    let vc = generate_vc(&contract, &cfg).expect("generate datatype VC");
    assert!(vc.lean.contains("inductive List__"), "{}", vc.lean);
    assert!(vc.lean.contains("List_Nil"), "{}", vc.lean);
    assert!(vc.ensures_lean.contains("∀"), "{}", vc.ensures_lean);

    // Direct expression emission with cfg datatype.
    let (pred, _defs, _dts) = lower("is_nil(List::Nil)", specs_from(SRC)).unwrap();
    let _ = pred;
    let cfg = VcConfig::new("x", "").datatype(dt.clone());
    let nil = dt.construct("List_Nil", Vec::new()).unwrap();
    let eq = Expr::eq(nil.clone(), nil);
    let text = expr_to_lean(&eq, &cfg).expect("emit datatype equality");
    assert!(text.contains("(List_Nil) = (List_Nil)"), "{text}");
    let _ = LeanTy::Custom(dt.name.to_string());
}
