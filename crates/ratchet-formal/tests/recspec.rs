//! Unbounded quantification + recursive specs.
//!
//! - Surface: `forall(i, u32, pred)` / `exists(i, u32, pred)`
//!   in contracts lowers to a real SMT quantifier (non-QF
//!   `ALL` logic, capability-probed); bounded form unchanged.
//! - `#[spec(recursive)]` closed spec lowers to
//!   `define-fun-rec`; a mutually recursive group of
//!   closed recursive specs lowers to one
//!   `define-funs-rec`; intra-group calls are named
//!   applications.
//! - Differential: quantified predicate vs its bounded
//!   unrolling agree on the bounded domain (xor UNSAT pair);
//!   recursive sum vs closed form pair-required.
//! - Mutation controls: weakened quantifier body and
//!   mutated recursive step are SAT (caught).
//! - Refusals by name: shadowing, division obligation
//!   escaping the binder, non-recursive cycle member,
//!   captured-leaf (mutually) recursive spec, division
//!   obligation inside a mutual group, unknown
//!   #[spec(..)] argument,
//!   property-surface unbounded quantifier, expansion of a
//!   recursive spec, SV emission of a quantifier.

use ratchet_formal::contract::{leg_sat, leg_summary, leg_unsat, lower_contract_expr, ContractCensus};
use ratchet_formal::prop::parse_prop_str;
use ratchet_formal::smt::{check_both, Query};
use ratchet_formal::spec::{parse_specs, SpecPredicate, SpecRegistry};
use ratchet_formal::{solver_gate, Expr, Sort};
use std::collections::BTreeMap;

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

fn lower(text: &str, specs: SpecRegistry) -> Result<(Expr, Vec<ratchet_formal::FunDef>), String> {
    let expr: syn::Expr = syn::parse_str(text).expect("parse contract text");
    let (pred, defs, _used, _guards, _dts) =
        lower_contract_expr(&expr, &census(specs), true, "recspec test")?;
    Ok((pred, defs))
}

fn specs_from(src: &str) -> SpecRegistry {
    let file: syn::File = syn::parse_str(src).expect("parse spec source");
    parse_specs(&[file]).expect("parse specs")
}

fn assert_unsat(q: &Query, what: &str) {
    let leg = check_both(q);
    assert!(leg_unsat(&leg), "{what}: {}", leg_summary(&leg));
}
fn assert_sat(q: &Query, what: &str) {
    let leg = check_both(q);
    assert!(leg_sat(&leg), "{what}: {}", leg_summary(&leg));
}

#[test]
fn unbounded_quantifier_differential_and_mutation() {
    if !solver_gate("unbounded_quantifier_differential_and_mutation") {
        return;
    }
    // forall i:u32, i <= i+1 (BV wrap makes i=MAX the edge:
    // MAX+1 wraps to 0, so use i < 100 -> i+1 <= 100 form).
    let (pred, defs) = lower(
        "forall(i, u32, i >= 100 || i + 1 <= 100)",
        SpecRegistry::default(),
    )
    .expect("lower unbounded forall");
    assert!(defs.is_empty());
    assert!(pred.has_quantifier());
    let mut q = Query::new();
    q.assert(pred.clone().not());
    assert!(q.to_smtlib().contains("(set-logic ALL)"), "{}", q.to_smtlib());
    assert_unsat(&q, "unbounded forall negation");

    // Differential vs bounded unrolling on 0..8: the
    // quantified statement restricted to i<8 agrees with
    // the bounded forall form.
    let (bounded, _) = lower(
        "forall(i, 0..8, i + 1 <= 100)",
        SpecRegistry::default(),
    )
    .expect("lower bounded forall");
    let (quant_restricted, _) = lower(
        "forall(i, u32, i >= 8 || i + 1 <= 100)",
        SpecRegistry::default(),
    )
    .expect("lower restricted forall");
    let mut q = Query::new();
    q.assert(Expr::or(vec![
        Expr::and(vec![bounded.clone(), quant_restricted.clone().not()]),
        Expr::and(vec![bounded.not(), quant_restricted]),
    ]));
    assert_unsat(&q, "quantified vs bounded differential");

    // Exists witness + mutation: exists i, i > 5 is SAT;
    // forall i, i > 5 negation is SAT (mutation caught).
    let (ex, _) = lower("exists(i, u32, i > 5)", SpecRegistry::default()).unwrap();
    let mut q = Query::new();
    q.assert(ex);
    assert_sat(&q, "exists witness");
    let (bad, _) = lower("forall(i, u32, i > 5)", SpecRegistry::default()).unwrap();
    let mut q = Query::new();
    q.assert(bad.not());
    assert_sat(&q, "mutated forall body caught");
}

#[test]
fn recursive_spec_define_fun_rec() {
    if !solver_gate("recursive_spec_define_fun_rec") {
        return;
    }
    let specs = specs_from(
        "#[spec(recursive)] pub fn sum_to(n: u32) -> u32 { \
           if n == 0 { 0 } else { n + sum_to(n - 1) } }",
    );
    let (pred, defs) = lower("sum_to(4) == 10", specs).expect("lower recursive spec call");
    assert_eq!(defs.len(), 1);
    assert!(defs[0].recursive, "definition must be recursive");
    let mut q = Query::new();
    q.define_all(&defs);
    q.assert(pred.not());
    assert!(q.to_smtlib().contains("define-fun-rec"), "{}", q.to_smtlib());
    assert_unsat(&q, "surface recursive sum_to(4)=10");
    // Differential vs closed form on a symbolic bound:
    // forall n<=8, 2*sum_to(n) == n*(n+1) (quantifier +
    // recursion together).
    let specs = specs_from(
        "#[spec(recursive)] pub fn sum_to(n: u32) -> u32 { \
           if n == 0 { 0 } else { n + sum_to(n - 1) } }",
    );
    let (pred, defs) = lower(
        "forall(n, u32, n > 8 || 2 * sum_to(n) == n * (n + 1))",
        specs,
    )
    .expect("lower quantified recursive spec");
    let mut q = Query::new();
    q.define_all(&defs);
    q.assert(pred.not());
    assert_unsat(&q, "quantified recursive closed-form differential");
}

#[test]
fn recursive_spec_ite_body() {
    if !solver_gate("recursive_spec_ite_body") {
        return;
    }
    // Combinator form: sum_to(n) = ite(n==0, 0, n+sum_to(n-1))
    let n = Expr::bv_var("n", 32);
    let placeholder = SpecPredicate::new_recursive(
        "sum_to",
        vec![("n".into(), Sort::Bv(32), false)],
        Expr::bv(0, 32),
    )
    .unwrap();
    let self_call = placeholder
        .self_call(vec![Expr::sub(n.clone(), Expr::bv(1, 32))])
        .unwrap();
    let body = Expr::ite(
        Expr::eq(n.clone(), Expr::bv(0, 32)),
        Expr::bv(0, 32),
        Expr::add(n, self_call),
    );
    let spec = SpecPredicate::new_recursive(
        "sum_to",
        vec![("n".into(), Sort::Bv(32), false)],
        body,
    )
    .unwrap();
    let def = spec.fun_def();
    assert!(def.recursive);
    let mut q = Query::new();
    q.define(def);
    // sum_to(4) == 10
    q.assert(
        Expr::eq(
            spec.call(vec![Expr::bv(4, 32)]).unwrap(),
            Expr::bv(10, 32),
        )
        .not(),
    );
    assert!(q.to_smtlib().contains("define-fun-rec"), "{}", q.to_smtlib());
    assert_unsat(&q, "recursive sum_to(4)=10");
    // Mutation: sum_to(4) == 11 is false, asserting it SATs
    // only if the definition were wrong; assert negation
    // of the true value already covered. Asserting the
    // mutated equality must be UNSAT.
    let mut q = Query::new();
    q.define(spec.fun_def());
    q.assert(Expr::eq(
        spec.call(vec![Expr::bv(4, 32)]).unwrap(),
        Expr::bv(11, 32),
    ));
    assert_unsat(&q, "mutated recursive value caught");
    // Expansion refuses by name.
    let e = spec.expand(vec![Expr::bv(4, 32)]).unwrap_err();
    assert!(e.contains("recursive"), "{e}");
}

#[test]
fn recspec_refusals_by_name() {
    // Shadowing a spec/arg name.
    let e = lower("forall(ok, u32, ok > 0)", SpecRegistry::default()).unwrap_err();
    assert!(e.contains("shadows"), "{e}");
    // Division obligation escaping binder.
    let e = lower(
        "forall(i, u32, 10 / i > 0)",
        SpecRegistry::default(),
    )
    .unwrap_err();
    assert!(e.contains("bound variable"), "{e}");
    // Unknown spec attribute argument.
    let file: syn::File =
        syn::parse_str("#[spec(bogus)] pub fn f(n: u32) -> bool { n > 0 }").unwrap();
    let e = parse_specs(&[file]).unwrap_err();
    assert!(e.contains("unknown #[spec"), "{e}");
    // Non-recursive cycle member refuses by name.
    let specs = specs_from(
        "#[spec(recursive)] pub fn a(n: u32) -> bool { if n == 0 { true } else { b(n - 1) } } \
         #[spec] pub fn b(n: u32) -> bool { a(n) }",
    );
    let e = lower("a(1)", specs).unwrap_err();
    assert!(e.contains("recursive"), "{e}");
    // Captured-leaf mutual member refuses by name.
    let specs = specs_from(
        "#[spec(recursive)] pub fn a(n: u32) -> bool { if n == 0 { true } else { b(n - 1) } } \
         #[spec(recursive)] pub fn b(n: u32) -> bool { ok && a(n) }",
    );
    let e = lower("a(1)", specs).unwrap_err();
    assert!(e.contains("captures"), "{e}");
    // Division obligation inside a mutual group refuses.
    let specs = specs_from(
        "#[spec(recursive)] pub fn a(n: u32) -> bool { if n == 0 { true } else { b(n - 1) } } \
         #[spec(recursive)] pub fn b(n: u32) -> bool { 10 / n > 0 && a(n - 1) }",
    );
    let e = lower("a(4)", specs).unwrap_err();
    assert!(e.contains("division obligation"), "{e}");
    // Captured-leaf recursive spec refuses.
    let specs = specs_from(
        "#[spec(recursive)] pub fn c(n: u32) -> bool { ok && c(n) }",
    );
    let e = lower("c(1)", specs).unwrap_err();
    assert!(e.contains("captures"), "{e}");
    // Property surface unbounded quantifier refuses.
    let e = parse_prop_str("forall(i, u32, i > 0)", &SpecRegistry::default())
        .unwrap_err();
    assert!(e.contains("unbounded"), "{e}");
    // SV emission of quantifier refuses.
    let (pred, _) = lower("forall(i, u32, i >= 0)", SpecRegistry::default()).unwrap();
    let e = ratchet_formal::sv::expr_to_sv(&pred, &|_, _| Ok(("x".into(), 32)), None)
        .unwrap_err();
    assert!(e.contains("quantifier"), "{e}");
    // Capture-avoiding subst: subst i:=x under forall x.
    let x = Expr::bv_var("x", 32);
    let i = Expr::bv_var("i", 32);
    let q = Expr::forall(
        vec![("x".into(), Sort::Bv(32))],
        Expr::eq(x.clone(), i),
    );
    let subst: BTreeMap<String, Expr> = [("i".to_string(), x)].into();
    let out = q.subst(&subst);
    // Binder alpha-renamed, body eq(binder, x) not eq(x,x).
    assert_ne!(out, Expr::forall(vec![("x".into(), Sort::Bv(32))],
        Expr::eq(Expr::bv_var("x",32), Expr::bv_var("x",32))));
    let mut free = BTreeMap::new();
    out.free_vars(&mut free);
    assert!(free.contains_key("x") && free.len() == 1, "{free:?}");
}

#[test]
fn vcgen_quantifier_emission() {
    let (pred, _) = lower(
        "forall(i, u32, i >= 100 || i + 1 <= 100)",
        SpecRegistry::default(),
    )
    .unwrap();
    let cfg = ratchet_formal::vcgen::VcConfig::new("test_vc", "");
    let lean = ratchet_formal::vcgen::expr_to_lean(&pred, &cfg).unwrap();
    assert!(lean.contains("\u{2200} (i : BitVec 32)"), "{lean}");
}

const EVEN_ODD: &str = "#[spec(recursive)] pub fn is_even(n: u32) -> bool { \
    if n == 0 { true } else { is_odd(n - 1) } } \
    #[spec(recursive)] pub fn is_odd(n: u32) -> bool { \
    if n == 0 { false } else { is_even(n - 1) } }";

#[test]
fn mutual_recursive_specs_define_funs_rec() {
    if !solver_gate("mutual_recursive_specs_define_funs_rec") {
        return;
    }
    let (pred, defs) = lower("is_even(4) && is_odd(5)", specs_from(EVEN_ODD))
        .expect("lower mutual spec calls");
    assert_eq!(defs.len(), 2, "one definition per group member");
    assert!(defs.iter().all(|d| d.recursive));
    let suffix = |n: &str| n.rsplit("__").next().unwrap().to_string();
    assert_eq!(suffix(&defs[0].name), suffix(&defs[1].name));
    let mut q = Query::new();
    q.define_all(&defs);
    assert!(q.has_mutual_recursion());
    q.assert(pred.not());
    let text = q.to_smtlib();
    assert!(text.contains("define-funs-rec"), "{text}");
    assert_unsat(&q, "mutual is_even(4) && is_odd(5)");
    // Differential vs parity closed form, symbolic bound.
    let (pred, defs) = lower(
        "forall(n, u32, n > 8 || \
         (is_even(n) == (n % 2 == 0) && is_odd(n) == (n % 2 == 1)))",
        specs_from(EVEN_ODD),
    )
    .expect("lower quantified mutual specs");
    let mut q = Query::new();
    q.define_all(&defs);
    q.assert(pred.not());
    assert_unsat(&q, "mutual parity differential");
    // Mutation: is_even(5) false; asserting it UNSAT.
    let (pred, defs) = lower("is_even(5)", specs_from(EVEN_ODD)).unwrap();
    let mut q = Query::new();
    q.define_all(&defs);
    q.assert(pred);
    assert_unsat(&q, "mutated mutual value caught");
    // Second entry point reuses group definitions.
    let (pred, defs) = lower("is_odd(3) && is_even(2)", specs_from(EVEN_ODD)).unwrap();
    assert_eq!(defs.len(), 2);
    let mut q = Query::new();
    q.define_all(&defs);
    q.assert(pred.not());
    assert_unsat(&q, "mutual group second entry");
}

#[test]
fn mutual_recursive_combinator_group() {
    if !solver_gate("mutual_recursive_combinator_group") {
        return;
    }
    let params = vec![("n".to_string(), Sort::Bv(32), false)];
    let n = Expr::bv_var("n", 32);
    let dec = Expr::sub(n.clone(), Expr::bv(1, 32));
    let is_zero = Expr::eq(n, Expr::bv(0, 32));
    let even_ph = SpecPredicate::new_recursive("is_even", params.clone(), Expr::Bool(true)).unwrap();
    let odd_ph = SpecPredicate::new_recursive("is_odd", params.clone(), Expr::Bool(false)).unwrap();
    let even = SpecPredicate::new_recursive(
        "is_even",
        params.clone(),
        Expr::ite(is_zero.clone(), Expr::Bool(true), odd_ph.self_call(vec![dec.clone()]).unwrap()),
    )
    .unwrap();
    let odd = SpecPredicate::new_recursive(
        "is_odd",
        params,
        Expr::ite(is_zero, Expr::Bool(false), even_ph.self_call(vec![dec]).unwrap()),
    )
    .unwrap();
    let specs = vec![even.clone(), odd];
    let defs = SpecPredicate::fun_defs_group(&specs).unwrap();
    let mut q = Query::new();
    q.define_all(&defs);
    q.assert(even.group_call(&specs, vec![Expr::bv(6, 32)]).unwrap().not());
    assert!(q.to_smtlib().contains("define-funs-rec"), "{}", q.to_smtlib());
    assert_unsat(&q, "combinator mutual is_even(6)");
    let plain = SpecPredicate::new("plain", vec![], Expr::Bool(true)).unwrap();
    let e = SpecPredicate::fun_defs_group(&[even.clone(), plain]).unwrap_err();
    assert!(e.contains("not recursive"), "{e}");
    let e = SpecPredicate::fun_defs_group(&[even]).unwrap_err();
    assert!(e.contains("not in the mutually recursive group"), "{e}");
}
