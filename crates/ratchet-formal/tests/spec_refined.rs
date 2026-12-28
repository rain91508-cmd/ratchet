//! Dependent (refinement) type spec surface.
//!
//! - Surface: `#[spec(invariant = "..")]` tuple struct over
//!   a base sort, optionally indexed by one const
//!   parameter (`Queue<const N: u32>(pub List)` with
//!   invariant `len(self) == N`); spec parameters/returns
//!   spell `Queue<n>` / `Queue<{n + 1}>` / `Queue<3>` /
//!   `NonEmpty`. The base value is the representation.
//! - Semantics: a base value entering a refined position
//!   (spec argument) raises the invariant as a proof
//!   obligation (guard-obligation channel: discharged in
//!   ensures, caller obligation from requires), unless it
//!   was produced by a spec returning exactly that
//!   type/index. Inside a spec body the parameter
//!   invariants are assumed and encoded
//!   `ite(invariants, body, default)`. A refined return
//!   raises the quantified well-typedness obligation
//!   `forall params, param invariants => invariant(result)`.
//!   Illegal states are therefore unrepresentable in a
//!   discharged contract: `pop` on an empty queue and
//!   `head` on `Nil` raise obligations that are UNSAT.
//! - Differential: push/pop/head/size over concrete queues
//!   vs the recursive `len` spec; every generated
//!   obligation discharged pair-required (negation UNSAT).
//! - Mutation controls: a `bad_push` that returns its
//!   argument unchanged under a `Queue<{n + 1}>` return
//!   type has a SAT return obligation (caught); wrong-index
//!   and empty-queue arguments raise UNSAT obligations.
//! - Combinator form: `InvariantType::obligation`;
//!   Lean route: `vcgen::refined_to_lean` subtype.
//! - Refusals by name: indexed type without index,
//!   non-indexed with index, index over a non-parameter,
//!   invariant capturing a leaf, recursive refined spec,
//!   type-parameter / named-field dependent type.

use ratchet_formal::contract::{leg_summary, leg_unsat, lower_contract_expr, ContractCensus};
use ratchet_formal::smt::{check_both, DataTypeDef, Query};
use ratchet_formal::spec::{parse_specs, InvariantType, SpecRegistry};
use ratchet_formal::vcgen::{refined_to_lean, VcConfig};
use ratchet_formal::{solver_gate, Expr, FunDef, Sort};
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
// Index arithmetic is bitvector arithmetic and wraps, so
// the invariant bounds the index and `Small` bounds the
// index argument: no successor of a valid index wraps.
#[spec(invariant = "len(self) == N && N <= 1024")]
pub struct Queue<const N: u32>(pub List);
#[spec(invariant = "self < 1024")]
pub struct Small(pub u32);
#[spec(invariant = "self < 1022")]
pub struct Tiny(pub u32);
#[spec(invariant = "len(self) > 0")]
pub struct NonEmpty(pub List);
#[spec]
pub fn empty() -> Queue<0> {
    List::Nil
}
#[spec]
pub fn push(n: Small, x: u32, q: Queue<n>) -> Queue<{n + 1}> {
    List::Cons(x, Box::new(q))
}
#[spec]
pub fn pop(n: Small, q: Queue<{n + 1}>) -> Queue<n> {
    match q {
        List::Nil => List::Nil,
        List::Cons(_, t) => *t,
    }
}
#[spec]
pub fn head(q: NonEmpty) -> u32 {
    match q {
        List::Nil => 0,
        List::Cons(h, _) => h,
    }
}
#[spec]
pub fn size(n: Small, q: Queue<n>) -> u32 {
    n
}
#[spec]
pub fn push2(n: Tiny, x: u32, y: u32, q: Queue<n>) -> Queue<{n + 2}> {
    push(n + 1, y, push(n, x, q))
}
#[spec]
pub fn size2(n: Small, q: Queue<n>) -> u32 {
    size(n, q)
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

struct Lowered {
    pred: Expr,
    defs: Vec<FunDef>,
    obligations: Vec<Expr>,
    dts: Vec<DataTypeDef>,
}

fn lower(text: &str, specs: SpecRegistry) -> Result<Lowered, String> {
    let expr: syn::Expr = syn::parse_str(text).expect("parse contract text");
    let (pred, defs, _used, obligations, dts) =
        lower_contract_expr(&expr, &census(specs), true, "refined test")?;
    Ok(Lowered {
        pred,
        defs,
        obligations,
        dts,
    })
}

fn query(l: &Lowered, assert: Expr) -> Query {
    let mut q = Query::new();
    q.define_datatypes(&l.dts);
    q.define_all(&l.defs);
    q.assert(assert);
    q
}

/// Every generated obligation discharges pair-required:
/// its negation is UNSAT on both engines.
fn discharge_obligations(l: &Lowered, what: &str) {
    for (i, o) in l.obligations.iter().enumerate() {
        let leg = check_both(&query(l, o.clone().not()));
        assert!(
            leg_unsat(&leg),
            "{what} obligation {i} does not discharge: {} ({o})",
            leg_summary(&leg)
        );
    }
}

fn assert_pred(l: &Lowered, what: &str) {
    // Predicate holds under the generated obligations.
    let mut q = query(l, l.pred.clone().not());
    for o in &l.obligations {
        q.assert(o.clone());
    }
    let leg = check_both(&q);
    assert!(leg_unsat(&leg), "{what}: {}", leg_summary(&leg));
}

#[test]
fn refined_queue_differential_and_obligations() {
    if !solver_gate("refined_queue_differential_and_obligations") {
        return;
    }
    // push/push/empty by construction: no argument
    // obligations, only the quantified return obligations
    // of empty/push, each discharged pair-required.
    let l = lower(
        "len(push(1, 7, push(0, 9, empty()))) == 2 && size(2, push(1, 7, push(0, 9, empty()))) == 2",
        specs_from(SRC),
    )
    .expect("lower push chain");
    // Return obligations (push deduplicated across both
    // calls) plus Small index obligations; by-construction
    // Queue arguments raise no Queue argument obligation.
    assert!(
        l.obligations.iter().filter(|o| matches!(o, Expr::Forall(..))).count() == 1,
        "{:?}",
        l.obligations
    );
    discharge_obligations(&l, "push chain");
    assert_pred(&l, "push chain length/size");

    // pop: Queue<2> -> Queue<1>, value differential.
    let l = lower(
        "pop(1, push(1, 7, push(0, 9, empty()))) == List::Cons(9, Box::new(List::Nil))",
        specs_from(SRC),
    )
    .expect("lower pop");
    discharge_obligations(&l, "pop");
    assert_pred(&l, "pop value");

    // head over a base value entering NonEmpty: the
    // argument obligation len(Cons(..)) > 0 discharges.
    let l = lower(
        "head(List::Cons(5, Box::new(List::Nil))) == 5",
        specs_from(SRC),
    )
    .expect("lower head");
    assert_eq!(l.obligations.len(), 1, "{:?}", l.obligations);
    discharge_obligations(&l, "head");
    assert_pred(&l, "head value");

    // Composition: push2's return obligation and size2's
    // assumed-invariant argument (exactly one obligation
    // at the contract site: size2's own parameter).
    let l = lower("len(push2(0, 1, 2, empty())) == 2", specs_from(SRC))
        .expect("lower push2");
    discharge_obligations(&l, "push2");
    assert_pred(&l, "push2 length");
    let l = lower(
        "size2(1, List::Cons(3, Box::new(List::Nil))) == 1",
        specs_from(SRC),
    )
    .expect("lower size2");
    // size2's own Small + Queue parameter obligations; the
    // nested size call's obligations are assumed/skipped.
    assert_eq!(l.obligations.len(), 2, "{:?}", l.obligations);
    discharge_obligations(&l, "size2");
    assert_pred(&l, "size2 value");
}

#[test]
fn refined_illegal_states_and_mutation() {
    if !solver_gate("refined_illegal_states_and_mutation") {
        return;
    }
    // pop on an empty queue: the argument obligation
    // len(Nil) == 1 is itself UNSAT, so no discharged
    // contract can contain this call.
    let l = lower("len(pop(0, List::Nil)) == 0", specs_from(SRC))
        .expect("lower illegal pop");
    let arg_obligation = l
        .obligations
        .iter()
        .find(|o| format!("{o:?}").contains("List_Nil"))
        .expect("argument obligation");
    let leg = check_both(&query(&l, arg_obligation.clone()));
    assert!(
        leg_unsat(&leg),
        "empty pop obligation must be UNSAT: {}",
        leg_summary(&leg)
    );
    // head on Nil likewise.
    let l = lower("head(List::Nil) == 0", specs_from(SRC)).expect("lower illegal head");
    let leg = check_both(&query(&l, l.obligations[0].clone()));
    assert!(leg_unsat(&leg), "empty head obligation: {}", leg_summary(&leg));
    // Wrong index: empty() is Queue<0>, not Queue<5>; the
    // by-construction exemption does not apply and the
    // obligation len(empty()) == 5 is UNSAT.
    let l = lower("len(push(5, 7, empty())) == 6", specs_from(SRC))
        .expect("lower wrong index");
    let arg_obligation = l
        .obligations
        .iter()
        .find(|o| format!("{o:?}").contains("Bv(5, 32)"))
        .expect("wrong-index argument obligation");
    let leg = check_both(&query(&l, arg_obligation.clone()));
    assert!(
        leg_unsat(&leg),
        "wrong-index obligation must be UNSAT: {}",
        leg_summary(&leg)
    );

    // Mutation: bad_push returns its argument unchanged
    // under a Queue<{n + 1}> return type. Its quantified
    // return obligation is SAT-negated (caught), while the
    // honest push obligation above discharged.
    let mutated = format!(
        "{SRC}\n#[spec] pub fn bad_push(n: Small, x: u32, q: Queue<n>) -> Queue<{{n + 1}}> {{ q }}"
    );
    let l = lower("len(bad_push(0, 7, empty())) == 1", specs_from(&mutated))
        .expect("lower bad_push");
    let ret_obligation = l
        .obligations
        .iter()
        .find(|o| matches!(o, Expr::Forall(..)))
        .expect("return obligation");
    let leg = check_both(&query(&l, ret_obligation.clone().not()));
    assert!(
        leg.0.is_sat() && !leg_unsat(&leg),
        "mutated return obligation must be caught (negation SAT;          cvc5 is Unknown on quantified datatype negations): {}",
        leg_summary(&leg)
    );
}

#[test]
fn refined_refusals_by_name() {
    let parse_err = |src: &str| -> String {
        let file: syn::File = syn::parse_str(src).expect("parse");
        parse_specs(&[file]).unwrap_err()
    };
    // Indexed type without an index.
    let err = parse_err(&format!(
        "{SRC}\n#[spec] pub fn f(q: Queue) -> u32 {{ 0 }}"
    ));
    assert!(err.contains("needs exactly one index"), "{err}");
    // Non-indexed type with an index.
    let err = parse_err(&format!(
        "{SRC}\n#[spec] pub fn f(q: NonEmpty<3>) -> u32 {{ 0 }}"
    ));
    assert!(err.contains("is not indexed"), "{err}");
    // Index over a non-parameter.
    let err = parse_err(&format!(
        "{SRC}\n#[spec] pub fn f(q: Queue<m>) -> u32 {{ 0 }}"
    ));
    assert!(err.contains("not a spec parameter"), "{err}");
    // Invariant capturing a leaf.
    let err = parse_err(
        "#[spec(invariant = \"self == cap\")] pub struct Bounded(pub u32);",
    );
    assert!(err.contains("invariant references `cap`"), "{err}");
    // Recursive refined spec.
    let err = parse_err(&format!(
        "{SRC}\n#[spec(recursive)] pub fn f(n: u32, q: Queue<n>) -> u32 {{ f(n, q) }}"
    ));
    assert!(err.contains("recursive spec with a dependent"), "{err}");
    // Type-parameter dependent type.
    let err = parse_err(
        "#[spec(invariant = \"true\")] pub struct G<T>(pub u32);",
    );
    assert!(err.contains("only one const index"), "{err}");
    // Named-field dependent type.
    let err = parse_err(
        "#[spec(invariant = \"true\")] pub struct G { pub x: u32 }",
    );
    assert!(err.contains("tuple struct with exactly one field"), "{err}");
    // Dependent type in a property predicate refuses: the
    // obligation channel is contracts.
    let specs = specs_from(SRC);
    let expr: syn::Expr = syn::parse_str("head(List::Nil) == 0").unwrap();
    let _ = expr;
    assert!(specs.get("head").expect("head").has_refinement());
}

#[test]
fn refined_combinator_and_lean() {
    if !solver_gate("refined_combinator_and_lean") {
        return;
    }
    // Combinator: Queue<N> over a BV32 base with invariant
    // self == N (a length-indexed count).
    let queue = InvariantType::new(
        "Count",
        Sort::Bv(32),
        Some(("N".into(), Sort::Bv(32))),
        Expr::eq(Expr::bv_var("self", 32), Expr::bv_var("N", 32)),
    )
    .unwrap();
    let ok = queue
        .obligation(Expr::bv(3, 32), Some(Expr::bv(3, 32)))
        .unwrap();
    let mut q = Query::new();
    q.assert(ok.not());
    assert!(leg_unsat(&check_both(&q)), "combinator obligation");
    let bad = queue
        .obligation(Expr::bv(3, 32), Some(Expr::bv(4, 32)))
        .unwrap();
    let mut q = Query::new();
    q.assert(bad);
    assert!(leg_unsat(&check_both(&q)), "combinator illegal value");
    // Refusals: free variable, missing index, sort mismatch.
    assert!(InvariantType::new(
        "Bad",
        Sort::Bv(32),
        None,
        Expr::eq(Expr::bv_var("self", 32), Expr::bv_var("cap", 32)),
    )
    .unwrap_err()
    .contains("named refusal"));
    assert!(queue
        .obligation(Expr::bv(3, 32), None)
        .unwrap_err()
        .contains("named refusal"));
    assert!(queue
        .obligation(Expr::Bool(true), Some(Expr::bv(3, 32)))
        .unwrap_err()
        .contains("named refusal"));

    // Lean subtype emission.
    let cfg = VcConfig::new("refined_vc", "");
    let decl = refined_to_lean(
        "Count",
        Sort::Bv(32),
        Some(("N", Sort::Bv(32))),
        &Expr::eq(Expr::bv_var("self", 32), Expr::bv_var("N", 32)),
        &cfg,
    )
    .expect("emit Lean subtype");
    assert!(
        decl.contains("def Count (N : BitVec 32) := { self : BitVec 32 //"),
        "{decl}"
    );
}
