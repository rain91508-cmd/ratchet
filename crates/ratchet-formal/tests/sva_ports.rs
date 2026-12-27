//! Sequence/property ports, instances, local variables,
//! and match items (IEEE 1800 16.12/16.13, syntax-audit
//! item 7). Expansion is formal substitution + capture
//! lowering to PropExpr::Past, so the AST is identical
//! to the inline spelling; differential gates pin
//! surface = inline AST, evaluator capture semantics
//! with mutation controls, SMT bad/hit vs evaluator
//! over every trace, and monitor/native $past forms.

use ratchet_formal::prop::{NamedProp, Prop, PropExpr, PropKind};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::sv::{emit_monitor, emit_native_sva, BoundClass, BoundLeaf, Timing};
use ratchet_formal::ts::TransitionSystem;
use std::collections::BTreeMap;

fn leaf(name: &str) -> Prop {
    Prop::leaf(name)
}

#[test]
fn ports_surface_ast_equals_inline() {
    let props = ratchet::sva! {
        census(req, grant, busy, done, data, out_data);
        sequence hs(sequence a, sequence b);
            a ##1 b;
        endsequence
        sequence hs_def(sequence a, sequence b = grant);
            a ##1 b;
        endsequence
        property resp(property p, int bound = 3);
            req |-> ##[1:bound] p;
        endproperty
        property simple;
            req |-> ##1 grant;
        endproperty
        p_inst: assert property (@(posedge clk) hs(req, grant));
        p_named: assert property (@(posedge clk) hs(.b(grant), .a(req)));
        p_def: assert property (@(posedge clk) hs_def(req));
        p_def_empty: assert property (@(posedge clk) hs_def(req, ));
        p_prop: assert property (@(posedge clk) resp(grant));
        p_simple: assert property (@(posedge clk) simple);
        p_trig: cover property (@(posedge clk) hs(req, grant).triggered);
        p_seq_actual: assert property (@(posedge clk) hs(req ##1 busy, done));
    };
    let got: Vec<Prop> = props.into_iter().map(|p| p.prop).collect();
    let hs = Prop::Concat(
        Box::new(leaf("req")),
        1,
        Some(1),
        Box::new(leaf("grant")),
    );
    assert_eq!(got[0], hs, "positional instance = inline");
    assert_eq!(got[1], hs, "named actuals = inline");
    assert_eq!(got[2], hs, "default actual");
    assert_eq!(got[3], hs, "empty positional actual = default");
    // bound default 3 substitutes into the delay range.
    assert_eq!(
        got[4],
        Prop::Overlap(
            Box::new(leaf("req")),
            // Leading ##[1:3] seq_expr shape.
            Box::new(Prop::Concat(
                Box::new(Prop::And(vec![])),
                1,
                Some(3),
                Box::new(leaf("grant")),
            )),
        ),
        "property port + data default in bound"
    );
    assert_eq!(
        got[5],
        Prop::Overlap(
            Box::new(leaf("req")),
            Box::new(Prop::Concat(
                Box::new(Prop::And(vec![])),
                1,
                Some(1),
                Box::new(leaf("grant")),
            )),
        ),
        "bare property reference"
    );
    assert_eq!(got[6], Prop::Triggered(Box::new(hs.clone())), "instance .triggered");
    assert_eq!(
        got[7],
        Prop::Concat(
            Box::new(Prop::Concat(
                Box::new(leaf("req")),
                1,
                Some(1),
                Box::new(leaf("busy")),
            )),
            1,
            Some(1),
            Box::new(leaf("done")),
        ),
        "sequence actual parenthesized"
    );
    println!("ports surface AST = inline exact");
}

#[test]
fn local_capture_evaluator_and_ast() {
    let props = ratchet::sva! {
        census(req, grant, data, out_data, busy);
        sequence pipe;
            local int x;
            (req, x = data) ##2 (out_data == x);
        endsequence
        property pipe_prop;
            int x;
            (req, x = data) |-> ##2 (out_data == x);
        endproperty
        property init_prop;
            local int x = data;
            ##1 (out_data == x);
        endproperty
        p_pipe: assert property (@(posedge clk) pipe);
        p_prop: assert property (@(posedge clk) pipe_prop);
        p_init: assert property (@(posedge clk) init_prop);
    };
    let got: Vec<Prop> = props.into_iter().map(|p| p.prop).collect();
    // Capture at offset 0, use at offset 2: Past(data, 2)
    // inside the ##2 predicate.
    let want_pipe = Prop::Concat(
        Box::new(leaf("req")),
        2,
        Some(2),
        Box::new(Prop::ArithCmp {
            lhs: PropExpr::Leaf("out_data".into()),
            op: "==",
            rhs: PropExpr::Past(Box::new(PropExpr::Leaf("data".into())), 2),
        }),
    );
    assert_eq!(got[0], want_pipe, "sequence capture lowering");
    assert_eq!(
        got[1],
        Prop::Overlap(
            Box::new(leaf("req")),
            Box::new(Prop::Concat(
                Box::new(Prop::And(vec![])),
                2,
                Some(2),
                Box::new(Prop::ArithCmp {
                    lhs: PropExpr::Leaf("out_data".into()),
                    op: "==",
                    rhs: PropExpr::Past(
                        Box::new(PropExpr::Leaf("data".into())),
                        2,
                    ),
                }),
            )),
        ),
        "property capture lowering"
    );
    let rows = |spec: &[(u128, u128, u128)]| -> Vec<BTreeMap<String, u128>> {
        spec.iter()
            .map(|(req, data, out)| {
                BTreeMap::from([
                    ("req".to_string(), *req),
                    ("grant".to_string(), 0),
                    ("busy".to_string(), 0),
                    ("data".to_string(), *data),
                    ("out_data".to_string(), *out),
                ])
            })
            .collect()
    };
    // data=7 at req cycle, out=7 two cycles later: pass.
    // Mutation: out equals current data (9) instead of
    // captured data -- a no-capture reading would pass,
    // capture must fail.
    assert_eq!(got[0].eval(&rows(&[(1, 7, 0), (0, 9, 0), (0, 9, 7)]), 0), Some(true));
    assert_eq!(
        got[0].eval(&rows(&[(1, 7, 0), (0, 9, 0), (0, 9, 9)]), 0),
        Some(false),
        "captured value, not current data"
    );
    // Init capture at attempt cycle, use ##1.
    assert_eq!(got[2].eval(&rows(&[(0, 5, 0), (0, 6, 5)]), 0), Some(true));
    assert_eq!(got[2].eval(&rows(&[(0, 5, 0), (0, 6, 6)]), 0), Some(false));
    println!("local capture evaluator exact");
}

trait IntoDelay2 {
    fn into_delay2(self) -> Prop;
}
impl IntoDelay2 for Prop {
    fn into_delay2(self) -> Prop {
        match self {
            Prop::And(v) => v.into_iter().nth(1).unwrap(),
            other => other,
        }
    }
}

#[test]
fn capture_smt_bad_hit_differential() {
    let ts = TransitionSystem {
        name: "ports_diff".into(),
        leaves: BTreeMap::from([
            ("req".to_string(), Expr::bool_var("req")),
            ("data".to_string(), Expr::bv_var("data", 2)),
            ("out_data".to_string(), Expr::bv_var("out_data", 2)),
        ]),
        ..Default::default()
    };
    let props = ratchet::sva! {
        census(req, data, out_data);
        sequence pipe;
            local int x;
            (req, x = data) ##2 (out_data == x);
        endsequence
        p_pipe: assert property (@(posedge clk) pipe);
    };
    let prop = &props[0].prop;
    let cycles = 3usize;
    let bad = prop.compile_at(&ts, 0, cycles).unwrap().not();
    let hit = prop.compile_hit_at(&ts, 0, cycles).unwrap();
    for req_bits in 0..8u32 {
        for data_bits in 0..64u32 {
            for out_bits in 0..64u32 {
                let mut trace = Vec::new();
                let mut env: BTreeMap<String, u128> = BTreeMap::new();
                for t in 0..cycles {
                    let req = ((req_bits >> t) & 1) as u128;
                    let data = ((data_bits >> (2 * t)) & 3) as u128;
                    let out = ((out_bits >> (2 * t)) & 3) as u128;
                    trace.push(BTreeMap::from([
                        ("req".to_string(), req),
                        ("data".to_string(), data),
                        ("out_data".to_string(), out),
                    ]));
                    env.insert(format!("req@{t}"), req);
                    env.insert(format!("data@{t}"), data);
                    env.insert(format!("out_data@{t}"), out);
                }
                let verdict = prop.eval(&trace, 0);
                assert_eq!(
                    bad.eval(&env) != 0,
                    verdict == Some(false),
                    "bad req={req_bits} data={data_bits} out={out_bits} verdict={verdict:?}"
                );
                assert_eq!(
                    hit.eval(&env) != 0,
                    verdict == Some(true),
                    "hit req={req_bits} data={data_bits} out={out_bits} verdict={verdict:?}"
                );
            }
        }
    }
    println!("capture SMT differential exact over every trace");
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
fn capture_monitor_and_native_forms() {
    let binds = vec![binding("req", 1), binding("data", 8), binding("out_data", 8)];
    let props = ratchet::sva! {
        census(req, data, out_data);
        sequence pipe;
            local int x;
            (req, x = data) ##2 (out_data == x);
        endsequence
        p_pipe: assert property (@(posedge clk) pipe);
    };
    let named = NamedProp {
        kind: PropKind::Assert,
        name: Some("p_pipe".to_string()),
        prop: props[0].prop.clone(),
        form: ratchet_formal::prop::StmtForm::Property,
        action: None,
    };
    let mon = emit_monitor("m_pipe", &named, &binds).unwrap();
    assert_eq!(mon.window, 2);
    assert!(
        mon.sv.contains("hist_data_2"),
        "monitor reads captured data from history: {}",
        mon.sv
    );
    let native = emit_native_sva("chk_pipe", &named, &binds).unwrap();
    assert!(
        native.property.contains("$past(leaf_data, 2)"),
        "native spells $past capture: {}",
        native.property
    );
    println!("capture monitor/native forms exact");
}
