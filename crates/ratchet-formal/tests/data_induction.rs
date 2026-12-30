//! Datatype SMT induction: structural-induction
//! obligations discharged pair-required.
//!
//! - Headline: append/length homomorphism for all lists,
//!   the theorem plain SMT discharge leaves Unknown
//!   (one-step unfolding only) -- proved here by cases.
//! - Generalized motive (parameter quantifier inside the
//!   motive) and mutual Tree/Forest induction.
//! - Nested recursion (`Rose = Node(label, ListRose)`):
//!   the lifted container motive is synthesized, a deeper
//!   two-container chain, a mutated list spec refuting the
//!   container step, definition-name collision refusal,
//!   and an uninhabited container contributing nothing.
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
    induction_obligations, nested_induction_definitions, prove_by_induction,
    prove_by_mutual_induction, prove_forall_by_induction, prove_forall_by_induction_with,
    InductionMotive, InductionVerdict,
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

/// Rose = Leaf | Node(label, ListRose);
/// ListRose = Nil | Cons(Rose, ListRose), with mutually
/// recursive node-count specs. `mutated` makes the list
/// count decrement per element instead of adding the
/// element count (the nested step must then refute).
fn rose_fixture(
    mutated: bool,
) -> (
    Vec<DataTypeDef>,
    Vec<ratchet_formal::FunDef>,
    InductionMotive,
) {
    let rose = DataTypeDef::new(
        "NRose",
        vec![
            ("NRose_Leaf".into(), Vec::new()),
            (
                "NRose_Node".into(),
                vec![
                    ("NRose_Node_0".into(), Sort::Int),
                    ("NRose_Node_1".into(), Sort::Data("NList")),
                ],
            ),
        ],
    )
    .unwrap();
    let list = DataTypeDef::new(
        "NList",
        vec![
            ("NList_Nil".into(), Vec::new()),
            (
                "NList_Cons".into(),
                vec![
                    ("NList_Cons_0".into(), Sort::Data("NRose")),
                    ("NList_Cons_1".into(), Sort::Data("NList")),
                ],
            ),
        ],
    )
    .unwrap();
    let dts = vec![rose.clone(), list.clone()];
    let r = Expr::var("r", rose.sort());
    let xs = Expr::var("xs", list.sort());
    let nr_ph = SpecPredicate::new_recursive(
        "nnodes_rose",
        vec![("r".into(), rose.sort(), false)],
        Expr::int(0),
    )
    .unwrap()
    .with_datatypes(dts.clone());
    let nl_ph = SpecPredicate::new_recursive(
        "nnodes_list",
        vec![("xs".into(), list.sort(), false)],
        Expr::int(0),
    )
    .unwrap()
    .with_datatypes(dts.clone());
    let nr_body = Expr::ite(
        rose.is_ctor("NRose_Leaf", r.clone()).unwrap(),
        Expr::int(1),
        Expr::add(
            Expr::int(1),
            nl_ph
                .self_call(vec![rose.select("NRose_Node", 1, r.clone()).unwrap()])
                .unwrap(),
        ),
    );
    let cons_body = if mutated {
        Expr::sub(
            nl_ph
                .self_call(vec![list.select("NList_Cons", 1, xs.clone()).unwrap()])
                .unwrap(),
            Expr::int(1),
        )
    } else {
        Expr::add(
            nr_ph
                .self_call(vec![list.select("NList_Cons", 0, xs.clone()).unwrap()])
                .unwrap(),
            nl_ph
                .self_call(vec![list.select("NList_Cons", 1, xs.clone()).unwrap()])
                .unwrap(),
        )
    };
    let nl_body = Expr::ite(
        list.is_ctor("NList_Nil", xs.clone()).unwrap(),
        Expr::int(0),
        cons_body,
    );
    let nr = SpecPredicate::new_recursive(
        "nnodes_rose",
        vec![("r".into(), rose.sort(), false)],
        nr_body,
    )
    .unwrap()
    .with_datatypes(dts.clone());
    let nl = SpecPredicate::new_recursive(
        "nnodes_list",
        vec![("xs".into(), list.sort(), false)],
        nl_body,
    )
    .unwrap()
    .with_datatypes(dts.clone());
    let group = vec![nr.clone(), nl.clone()];
    let defs = SpecPredicate::fun_defs_group(&group).unwrap();
    let motive = InductionMotive::new(
        "r",
        "NRose",
        Expr::sle(Expr::int(1), nr.group_call(&group, vec![r]).unwrap()),
    );
    (dts, defs, motive)
}

#[test]
fn nested_rose_induction() {
    if !solver_gate("nested_rose_induction") {
        return;
    }
    let (dts, defs, motive) = rose_fixture(false);
    // Obligation census: the container sort's cases join
    // the induction; Node assumes the lifted motive at the
    // child list, Cons assumes the element motive and the
    // lifted motive at the tail.
    let obs = induction_obligations(&dts, &[motive.clone()], &[]).unwrap();
    let census: Vec<(&str, usize)> = obs
        .iter()
        .map(|o| (o.name.as_str(), o.hypotheses.len()))
        .collect();
    assert_eq!(
        census,
        vec![
            ("NRose.NRose_Leaf", 0),
            ("NRose.NRose_Node", 1),
            ("NList.NList_Nil", 0),
            ("NList.NList_Cons", 2),
        ]
    );
    // One lifted definition, recursive, over the list sort.
    let lifted = nested_induction_definitions(&dts, &[motive.clone()], &[]).unwrap();
    assert_eq!(lifted.len(), 1);
    assert!(
        lifted[0].name.starts_with("__ind_all_NList__"),
        "{}",
        lifted[0].name
    );
    assert!(lifted[0].recursive);
    assert_eq!(lifted[0].params.len(), 1);
    assert_eq!(lifted[0].params[0].1, Sort::Data("NList"));

    let report = prove_by_induction(&dts, &defs, motive).unwrap();
    assert!(report.proven(), "{}", report.summary());
    assert_eq!(report.nested, vec!["NList"]);
    assert_eq!(report.legs.len(), 4);
    assert!(report.legs.iter().all(|l| l.status == "Proven"));

    // Differential: concrete roses to depth 3; every rose
    // has at least one node, and the lifted motive's
    // reading (every element satisfies the motive, and so
    // does Node(label, xs) for sampled labels) holds for
    // every generated child list.
    #[derive(Clone)]
    enum Rose {
        Leaf,
        Node(i64, Vec<Rose>),
    }
    fn nodes(r: &Rose) -> i64 {
        match r {
            Rose::Leaf => 1,
            Rose::Node(label, xs) => {
                let _ = label;
                1 + xs.iter().map(nodes).sum::<i64>()
            }
        }
    }
    fn q_list(xs: &[Rose]) -> bool {
        xs.iter().all(|r| nodes(r) >= 1)
            && [-2, 0, 3]
                .iter()
                .all(|label| nodes(&Rose::Node(*label, xs.to_vec())) >= 1)
    }
    fn lists(trees: &[Rose], max_len: usize) -> Vec<Vec<Rose>> {
        let mut out = vec![Vec::new()];
        if max_len > 0 {
            for rest in lists(trees, max_len - 1) {
                for t in trees {
                    let mut v = vec![t.clone()];
                    v.extend(rest.iter().cloned());
                    out.push(v);
                }
            }
        }
        out
    }
    fn trees(depth: usize) -> Vec<Rose> {
        let mut out = vec![Rose::Leaf];
        if depth > 0 {
            for xs in lists(&trees(depth - 1), 2) {
                for label in [-1, 2] {
                    out.push(Rose::Node(label, xs.clone()));
                }
            }
        }
        out
    }
    for r in trees(3) {
        assert!(nodes(&r) >= 1);
        if let Rose::Node(_, xs) = &r {
            assert!(q_list(xs));
        }
    }
    for xs in lists(&trees(2), 2) {
        assert!(q_list(&xs));
    }
}

#[test]
fn nested_chain_mutation_and_refusals() {
    if !solver_gate("nested_chain_mutation_and_refusals") {
        return;
    }
    // Deeper chain: A = Mk(B), B = Mk(C),
    // C = Nil | Cons(A, C). Two container sorts lift.
    let a = DataTypeDef::new(
        "NA",
        vec![("NA_Mk".into(), vec![("NA_Mk_0".into(), Sort::Data("NB"))])],
    )
    .unwrap();
    let b = DataTypeDef::new(
        "NB",
        vec![("NB_Mk".into(), vec![("NB_Mk_0".into(), Sort::Data("NC"))])],
    )
    .unwrap();
    let c = DataTypeDef::new(
        "NC",
        vec![
            ("NC_Nil".into(), Vec::new()),
            (
                "NC_Cons".into(),
                vec![
                    ("NC_Cons_0".into(), Sort::Data("NA")),
                    ("NC_Cons_1".into(), Sort::Data("NC")),
                ],
            ),
        ],
    )
    .unwrap();
    let dts = vec![a.clone(), b.clone(), c.clone()];
    let va = Expr::var("a", a.sort());
    let vb = Expr::var("b", b.sort());
    let vc = Expr::var("c", c.sort());
    let ph = |name: &'static str, var: &str, sort: Sort| {
        SpecPredicate::new_recursive(name, vec![(var.into(), sort, false)], Expr::int(0))
            .unwrap()
            .with_datatypes(dts.clone())
    };
    let sa_ph = ph("nsize_a", "a", a.sort());
    let sb_ph = ph("nsize_b", "b", b.sort());
    let sc_ph = ph("nsize_c", "c", c.sort());
    let sa = SpecPredicate::new_recursive(
        "nsize_a",
        vec![("a".into(), a.sort(), false)],
        Expr::add(
            Expr::int(1),
            sb_ph
                .self_call(vec![a.select("NA_Mk", 0, va.clone()).unwrap()])
                .unwrap(),
        ),
    )
    .unwrap()
    .with_datatypes(dts.clone());
    let sb = SpecPredicate::new_recursive(
        "nsize_b",
        vec![("b".into(), b.sort(), false)],
        sc_ph
            .self_call(vec![b.select("NB_Mk", 0, vb.clone()).unwrap()])
            .unwrap(),
    )
    .unwrap()
    .with_datatypes(dts.clone());
    let sc = SpecPredicate::new_recursive(
        "nsize_c",
        vec![("c".into(), c.sort(), false)],
        Expr::ite(
            c.is_ctor("NC_Nil", vc.clone()).unwrap(),
            Expr::int(0),
            Expr::add(
                sa_ph
                    .self_call(vec![c.select("NC_Cons", 0, vc.clone()).unwrap()])
                    .unwrap(),
                sc_ph
                    .self_call(vec![c.select("NC_Cons", 1, vc.clone()).unwrap()])
                    .unwrap(),
            ),
        ),
    )
    .unwrap()
    .with_datatypes(dts.clone());
    let group = vec![sa.clone(), sb.clone(), sc.clone()];
    let defs = SpecPredicate::fun_defs_group(&group).unwrap();
    let motive = InductionMotive::new(
        "a",
        "NA",
        Expr::sle(Expr::int(1), sa.group_call(&group, vec![va]).unwrap()),
    );
    let obs = induction_obligations(&dts, &[motive.clone()], &[]).unwrap();
    let census: Vec<(&str, usize)> = obs
        .iter()
        .map(|o| (o.name.as_str(), o.hypotheses.len()))
        .collect();
    assert_eq!(
        census,
        vec![
            ("NA.NA_Mk", 1),
            ("NB.NB_Mk", 1),
            ("NC.NC_Nil", 0),
            ("NC.NC_Cons", 2)
        ]
    );
    let report = prove_by_induction(&dts, &defs, motive).unwrap();
    assert!(report.proven(), "{}", report.summary());
    assert_eq!(report.nested, vec!["NB", "NC"]);

    // Mutation: the list count decrements per element; the
    // container Cons step refutes (SAT leg present), the
    // rose cases still discharge through the lifted motive.
    let (dts, defs, motive) = rose_fixture(true);
    let report = prove_by_induction(&dts, &defs, motive.clone()).unwrap();
    assert!(!report.proven(), "{}", report.summary());
    let cons = report
        .legs
        .iter()
        .find(|l| l.name == "NList.NList_Cons")
        .unwrap();
    assert_ne!(cons.status, "Proven");
    assert!(
        cons.legs.iter().any(|l| l.is_sat()),
        "Cons case must carry a SAT leg: {:?}",
        cons.legs
    );

    // Caller definitions carrying the lifted name refuse:
    // prove_* adds the lifted definitions itself.
    let lifted = nested_induction_definitions(&dts, &[motive.clone()], &[]).unwrap();
    let mut defs2 = defs.clone();
    defs2.extend(lifted);
    let err = prove_by_induction(&dts, &defs2, motive).unwrap_err();
    assert!(err.contains("collides"), "{err}");

    // Uninhabited container: M = Leaf | Node(D),
    // D = Mk(M, U), U = Mk(U). D contains M elements but
    // has no values; it contributes no lifted motive and
    // no hypothesis (the Node case is vacuous).
    let m = DataTypeDef::new(
        "NM",
        vec![
            ("NM_Leaf".into(), Vec::new()),
            (
                "NM_Node".into(),
                vec![("NM_Node_0".into(), Sort::Data("ND"))],
            ),
        ],
    )
    .unwrap();
    let d = DataTypeDef::new(
        "ND",
        vec![(
            "ND_Mk".into(),
            vec![
                ("ND_Mk_0".into(), Sort::Data("NM")),
                ("ND_Mk_1".into(), Sort::Data("NU")),
            ],
        )],
    )
    .unwrap();
    let u = DataTypeDef::new(
        "NU",
        vec![("NU_Mk".into(), vec![("NU_Mk_0".into(), Sort::Data("NU"))])],
    )
    .unwrap();
    let dts = vec![m.clone(), d, u];
    let vm = Expr::var("m", m.sort());
    let motive = InductionMotive::new("m", "NM", Expr::eq(vm.clone(), vm));
    let obs = induction_obligations(&dts, &[motive.clone()], &[]).unwrap();
    let census: Vec<(&str, usize)> = obs
        .iter()
        .map(|o| (o.name.as_str(), o.hypotheses.len()))
        .collect();
    assert_eq!(census, vec![("NM.NM_Leaf", 0), ("NM.NM_Node", 0)]);
    assert!(nested_induction_definitions(&dts, &[motive], &[])
        .unwrap()
        .is_empty());
}
