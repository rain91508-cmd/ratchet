//! Datatype SMT induction: structural-induction
//! obligations discharged pair-required.
//!
//! - Headline: append/length homomorphism for all lists,
//!   the theorem plain SMT discharge leaves Unknown
//!   (one-step unfolding only) -- proved here by cases.
//! - Generalized motive (parameter quantifier inside the
//!   motive) and mutual Tree/Forest induction.
//! - Differential: obligation shape (base no hypothesis,
//!   step one hypothesis at the tail field) and concrete
//!   append/length enumeration.
//! - Mutation: false theorem and mutated append refute a
//!   named case; contradictory assumptions are vacuous,
//!   never proven.
//! - Refusals by name: motive not mentioning the variable,
//!   uninhabited datatype, duplicate motive, assumption
//!   mentioning the induction variable, missing /
//!   non-datatype forall binder.

use ratchet_formal::contract::{lower_contract_expr, ContractCensus};
use ratchet_formal::data_induction::{
    induction_obligations, prove_by_induction, prove_by_mutual_induction,
    prove_forall_by_induction, prove_forall_by_induction_with, InductionMotive, InductionVerdict,
};
use ratchet_formal::smt::DataTypeDef;
use ratchet_formal::spec::{parse_specs, SpecPredicate, SpecRegistry};
use ratchet_formal::{solver_gate, Expr, SolverConfig, Sort};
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
"#;

fn census(specs: SpecRegistry) -> ContractCensus {
    ContractCensus {
        specs,
        ..Default::default()
    }
}

fn specs_from(src: &str) -> SpecRegistry {
    let file: syn::File = syn::parse_str(src).expect("parse spec source");
    parse_specs(&[file]).expect("parse specs")
}

fn lower(text: &str, src: &str) -> (Expr, Vec<ratchet_formal::FunDef>, Vec<DataTypeDef>) {
    let expr: syn::Expr = syn::parse_str(text).expect("parse contract text");
    let (pred, defs, _used, _guards, dts) =
        lower_contract_expr(&expr, &census(specs_from(src)), true, "induction test")
            .expect("lower theorem");
    (pred, defs, dts)
}

const THEOREM: &str =
    "forall(xs, List, forall(ys, List, len(append(xs, ys)) == len(xs) + len(ys)))";

#[test]
fn append_length_homomorphism_by_induction() {
    if !solver_gate("append_length_homomorphism_by_induction") {
        return;
    }
    let (theorem, defs, dts) = lower(THEOREM, SRC);
    assert_eq!(dts.len(), 1);
    let report = prove_forall_by_induction(&dts, &defs, &theorem, "xs").unwrap();
    assert!(report.proven(), "{}", report.summary());
    assert_eq!(report.legs.len(), 2);
    assert!(report.legs.iter().all(|l| l.status == "Proven"));

    // Differential: concrete append/length over every pair
    // of lists of length <= 3 over {0,1} heads.
    fn lists(n: usize) -> Vec<Vec<u32>> {
        if n == 0 {
            return vec![Vec::new()];
        }
        let mut out = Vec::new();
        for rest in lists(n - 1) {
            for h in [0u32, 1] {
                let mut v = vec![h];
                v.extend(rest.iter());
                out.push(v);
            }
        }
        out
    }
    for a in (0..=3).flat_map(lists) {
        for b in (0..=3).flat_map(lists) {
            let mut c = a.clone();
            c.extend(b.iter());
            assert_eq!(c.len(), a.len() + b.len());
        }
    }

    // Obligation shape: base case no hypothesis, step case
    // exactly one hypothesis (the motive at the tail).
    let body = match &theorem {
        Expr::Forall(_, inner) => (**inner).clone(),
        other => panic!("theorem shape {other:?}"),
    };
    let motive = InductionMotive::new("xs", dts[0].name, body);
    let obs = induction_obligations(&dts, &[motive], &[]).unwrap();
    assert_eq!(obs.len(), 2);
    assert!(obs[0].name.ends_with("Nil"), "{}", obs[0].name);
    assert!(obs[0].hypotheses.is_empty());
    assert!(obs[1].name.ends_with("Cons"), "{}", obs[1].name);
    assert_eq!(obs[1].hypotheses.len(), 1);
    assert_eq!(obs[1].fields.len(), 2);
}

#[test]
fn generalized_motive_and_mutations() {
    if !solver_gate("generalized_motive_and_mutations") {
        return;
    }
    // Motive with the parameter quantifier inside:
    // P(xs) := forall ys, len(append(xs, ys)) == ..
    let (theorem, defs, dts) = lower(THEOREM, SRC);
    let body = match &theorem {
        Expr::Forall(_, inner) => (**inner).clone(),
        other => panic!("theorem shape {other:?}"),
    };
    let report =
        prove_by_induction(&dts, &defs, InductionMotive::new("xs", dts[0].name, body)).unwrap();
    assert!(report.proven(), "{}", report.summary());

    // Mutation 1: false theorem (appending a singleton
    // does not change length) refutes the base case.
    let (false_thm, defs, dts) = lower(
        "forall(xs, List, len(append(xs, List::Cons(1, Box::new(List::Nil)))) == len(xs))",
        SRC,
    );
    let report = prove_forall_by_induction(&dts, &defs, &false_thm, "xs").unwrap();
    assert!(!report.proven(), "{}", report.summary());
    assert_eq!(report.legs[0].status, "Unknown");
    assert!(
        report.legs[0].legs.iter().any(|l| l.is_sat()),
        "base case must carry a SAT leg: {:?}",
        report.legs[0].legs
    );

    // Mutation 2: append that drops the head refutes the
    // step case (base still holds).
    let mutated = SRC.replace(
        "List::Cons(h, t) => List::Cons(h, Box::new(append(*t, ys))),",
        "List::Cons(_, t) => append(*t, ys),",
    );
    let (theorem, defs, dts) = lower(THEOREM, &mutated);
    let report = prove_forall_by_induction(&dts, &defs, &theorem, "xs").unwrap();
    assert!(!report.proven(), "{}", report.summary());
    assert_eq!(report.legs[0].status, "Proven");
    assert_ne!(report.legs[1].status, "Proven");
    assert!(
        report.legs[1].legs.iter().any(|l| l.is_sat()),
        "step case must carry a SAT leg: {:?}",
        report.legs[1].legs
    );

    // Contradictory named assumptions: vacuous, not proven.
    let (theorem, defs, dts) = lower(THEOREM, SRC);
    let n = Expr::int_var("n");
    let assumptions = vec![
        ("n_zero".to_string(), Expr::eq(n.clone(), Expr::int(0))),
        ("n_one".to_string(), Expr::eq(n, Expr::int(1))),
    ];
    let report = prove_forall_by_induction_with(
        &SolverConfig::default_pair(),
        &dts,
        &defs,
        &theorem,
        "xs",
        &assumptions,
    )
    .unwrap();
    assert_eq!(report.verdict, InductionVerdict::VacuousAssumptions);
    assert_eq!(report.assumptions, vec!["n_zero", "n_one"]);
}

#[test]
fn mutual_tree_forest_induction() {
    if !solver_gate("mutual_tree_forest_induction") {
        return;
    }
    // Tree = Leaf | Node(Forest); Forest = FNil |
    // FCons(Tree, Forest). size_tree >= 1 needs the forest
    // hypothesis; size_forest >= 0 needs both.
    let tree = DataTypeDef::new(
        "ITree",
        vec![
            ("ITree_Leaf".into(), Vec::new()),
            (
                "ITree_Node".into(),
                vec![("ITree_Node_0".into(), Sort::Data("IForest"))],
            ),
        ],
    )
    .unwrap();
    let forest = DataTypeDef::new(
        "IForest",
        vec![
            ("IForest_FNil".into(), Vec::new()),
            (
                "IForest_FCons".into(),
                vec![
                    ("IForest_FCons_0".into(), Sort::Data("ITree")),
                    ("IForest_FCons_1".into(), Sort::Data("IForest")),
                ],
            ),
        ],
    )
    .unwrap();
    let dts = vec![tree.clone(), forest.clone()];
    let t = Expr::var("t", tree.sort());
    let f = Expr::var("f", forest.sort());
    // Placeholders for the mutually recursive size specs.
    let st_ph = SpecPredicate::new_recursive(
        "isize_tree",
        vec![("t".into(), tree.sort(), false)],
        Expr::int(0),
    )
    .unwrap()
    .with_datatypes(dts.clone());
    let sf_ph = SpecPredicate::new_recursive(
        "isize_forest",
        vec![("f".into(), forest.sort(), false)],
        Expr::int(0),
    )
    .unwrap()
    .with_datatypes(dts.clone());
    let st_body = Expr::ite(
        tree.is_ctor("ITree_Leaf", t.clone()).unwrap(),
        Expr::int(1),
        Expr::add(
            Expr::int(1),
            sf_ph
                .self_call(vec![tree.select("ITree_Node", 0, t.clone()).unwrap()])
                .unwrap(),
        ),
    );
    let sf_body = Expr::ite(
        forest.is_ctor("IForest_FNil", f.clone()).unwrap(),
        Expr::int(0),
        Expr::add(
            st_ph
                .self_call(vec![forest.select("IForest_FCons", 0, f.clone()).unwrap()])
                .unwrap(),
            sf_ph
                .self_call(vec![forest.select("IForest_FCons", 1, f.clone()).unwrap()])
                .unwrap(),
        ),
    );
    let st = SpecPredicate::new_recursive(
        "isize_tree",
        vec![("t".into(), tree.sort(), false)],
        st_body,
    )
    .unwrap()
    .with_datatypes(dts.clone());
    let sf = SpecPredicate::new_recursive(
        "isize_forest",
        vec![("f".into(), forest.sort(), false)],
        sf_body,
    )
    .unwrap()
    .with_datatypes(dts.clone());
    let group = vec![st.clone(), sf.clone()];
    let defs = SpecPredicate::fun_defs_group(&group).unwrap();
    let motives = vec![
        InductionMotive::new(
            "t",
            "ITree",
            Expr::sle(Expr::int(1), st.group_call(&group, vec![t]).unwrap()),
        ),
        InductionMotive::new(
            "f",
            "IForest",
            Expr::sle(Expr::int(0), sf.group_call(&group, vec![f]).unwrap()),
        ),
    ];
    // Obligation census: 4 cases; FCons carries two
    // hypotheses (tree + forest), Node one (forest).
    let obs = induction_obligations(&dts, &motives, &[]).unwrap();
    assert_eq!(obs.len(), 4);
    let hyps: BTreeMap<&str, usize> = obs
        .iter()
        .map(|o| (o.ctor.as_str(), o.hypotheses.len()))
        .collect();
    assert_eq!(hyps["ITree_Leaf"], 0);
    assert_eq!(hyps["ITree_Node"], 1);
    assert_eq!(hyps["IForest_FNil"], 0);
    assert_eq!(hyps["IForest_FCons"], 2);

    let report = prove_by_mutual_induction(&dts, &defs, &motives).unwrap();
    assert!(report.proven(), "{}", report.summary());
}

#[test]
fn induction_refusals_by_name() {
    let (_theorem, _defs, dts) = lower(THEOREM, SRC);
    let dt = dts[0].clone();
    // Motive not mentioning the variable.
    let err = induction_obligations(
        &dts,
        &[InductionMotive::new("xs", dt.name, Expr::Bool(true))],
        &[],
    )
    .unwrap_err();
    assert!(err.contains("does not mention"), "{err}");
    // Duplicate motive for one sort.
    let xs = Expr::var("xs", dt.sort());
    let m = InductionMotive::new("xs", dt.name, Expr::eq(xs.clone(), xs));
    let err = induction_obligations(&dts, &[m.clone(), m], &[]).unwrap_err();
    assert!(err.contains("two motives"), "{err}");
    // Assumption mentioning the induction variable.
    let xs = Expr::var("xs", dt.sort());
    let err = induction_obligations(
        &dts,
        &[InductionMotive::new(
            "xs",
            dt.name,
            Expr::eq(xs.clone(), xs.clone()),
        )],
        &[("bad".to_string(), Expr::eq(xs.clone(), xs))],
    )
    .unwrap_err();
    assert!(err.contains("mentions induction variable"), "{err}");
    // Uninhabited datatype.
    let loopy = DataTypeDef::new(
        "ILoop",
        vec![(
            "ILoop_Mk".into(),
            vec![("ILoop_Mk_0".into(), Sort::Data("ILoop"))],
        )],
    )
    .unwrap();
    let x = Expr::var("x", loopy.sort());
    let err = induction_obligations(
        &[loopy],
        &[InductionMotive::new("x", "ILoop", Expr::eq(x.clone(), x))],
        &[],
    )
    .unwrap_err();
    assert!(err.contains("uninhabited"), "{err}");
    // Missing / non-datatype forall binder.
    let (theorem, defs, dts) = lower(THEOREM, SRC);
    let err = prove_forall_by_induction(&dts, &defs, &theorem, "zs").unwrap_err();
    assert!(err.contains("no forall binder"), "{err}");
    let (theorem, defs, dts) = lower("forall(n, u32, n == n)", SRC);
    let err = prove_forall_by_induction(&dts, &defs, &theorem, "n").unwrap_err();
    assert!(err.contains("not a datatype"), "{err}");
}
