//! IEEE `let` declarations, clocking/default-clocking
//! blocks, and `default disable iff` (2026-12-27
//! syntax-audit item 7, sugar): expansion is formal
//! substitution + ordinary parse, so every route sees
//! the identical AST an inline spelling builds.
//! Differential gates pin surface = inline AST
//! (let bare/instance/named/default/arithmetic,
//! omitted clock under default clocking, `@cb` /
//! `@(cb)`, default disable, explicit-disable
//! override), evaluator abort semantics with mutation
//! controls (no-default and explicit-override readings
//! distinguished), SMT bad/hit vs evaluator over every
//! trace, and monitor/native disable forms.
//! Semantics probed under Verilator 5.055: explicit
//! `disable iff` overrides the default (assertion
//! still fails when only the default condition holds),
//! one default clocking / one default disable per
//! module, bare `default disable iff expr;` form.

use ratchet_formal::prop::{NamedProp, Prop, PropKind, StmtForm};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::sv::{emit_monitor, emit_native_sva, BoundClass, BoundLeaf, Timing};
use ratchet_formal::ts::TransitionSystem;
use std::collections::BTreeMap;

fn props_of(src_props: Vec<NamedProp>) -> Vec<Prop> {
    src_props.into_iter().map(|p| p.prop).collect()
}

#[test]
fn let_surface_ast_equals_inline() {
    let got = props_of(ratchet::sva! {
        census(req, grant, busy, count, reset);
        let ready = req && grant;
        let room(n = 4) = count < n;
        let total = count + 1;
        let both(sequence a, sequence b) = a ##1 b;
        let later(sequence a) = a ##2 grant;
        p_ready: assert property (@(posedge clk) ready |-> ##1 grant);
        p_room_def: assert property (@(posedge clk) room() |-> grant);
        p_room_bare: assert property (@(posedge clk) room |-> grant);
        p_room_arg: assert property (@(posedge clk) room(2) |-> grant);
        p_room_named: assert property (@(posedge clk) room(.n(2)) |-> grant);
        p_room_empty: assert property (@(posedge clk) room(.n()) |-> grant);
        p_total: assert property (@(posedge clk) total == 3 |-> grant);
        p_total_arith: assert property (@(posedge clk) total + count >= 5 |-> grant);
        p_both: assert property (@(posedge clk) both(req, busy));
        p_later: cover property (@(posedge clk) later(req));
        p_nested_let: assert property (@(posedge clk) ready && room(9) |-> grant);
    });
    let want = props_of(ratchet::sva! {
        census(req, grant, busy, count, reset);
        p_ready: assert property (@(posedge clk) (req && grant) |-> ##1 grant);
        p_room_def: assert property (@(posedge clk) (count < 4) |-> grant);
        p_room_bare: assert property (@(posedge clk) (count < 4) |-> grant);
        p_room_arg: assert property (@(posedge clk) (count < 2) |-> grant);
        p_room_named: assert property (@(posedge clk) (count < 2) |-> grant);
        p_room_empty: assert property (@(posedge clk) (count < 4) |-> grant);
        p_total: assert property (@(posedge clk) (count + 1) == 3 |-> grant);
        p_total_arith: assert property (@(posedge clk) (count + 1) + count >= 5 |-> grant);
        p_both: assert property (@(posedge clk) req ##1 busy);
        p_later: cover property (@(posedge clk) req ##2 grant);
        p_nested_let: assert property (@(posedge clk) (req && grant) && (count < 9) |-> grant);
    });
    assert_eq!(got, want, "let expansion = inline AST exact");
    println!("let surface AST = inline exact");
}

#[test]
fn clocking_and_default_disable_ast_equals_inline() {
    let got = props_of(ratchet::sva! {
        census(req, grant, reset);
        clocking cb @(posedge clk); endclocking
        default clocking @(posedge clk); endclocking
        default disable iff (reset);
        p_omit: assert property (req |-> ##1 grant);
        p_cb: assert property (@cb req |-> grant);
        p_cb_paren: assert property (@(cb) req |-> grant);
        p_explicit_clock: assert property (@(posedge clk) req |-> grant);
        p_override: assert property (disable iff (!reset) req |-> grant);
        p_cover_seq: cover sequence (req ##1 grant);
        p_restrict: restrict property (req |-> grant);
    });
    let want = props_of(ratchet::sva! {
        census(req, grant, reset);
        p_omit: assert property (@(posedge clk) disable iff (reset) req |-> ##1 grant);
        p_cb: assert property (@(posedge clk) disable iff (reset) req |-> grant);
        p_cb_paren: assert property (@(posedge clk) disable iff (reset) req |-> grant);
        p_explicit_clock: assert property (@(posedge clk) disable iff (reset) req |-> grant);
        p_override: assert property (@(posedge clk) disable iff (!reset) req |-> grant);
        p_cover_seq: cover property (@(posedge clk) disable iff (reset) req ##1 grant);
        p_restrict: restrict property (@(posedge clk) disable iff (reset) req |-> grant);
    });
    // Cover-sequence form differs in StmtForm only; the
    // Prop AST (incl. default disable) is identical.
    assert_eq!(got, want, "clocking/default-disable = inline AST exact");

    // Named default clocking registers @name too, and a
    // bare default-disable expression is the IEEE form.
    let named = props_of(ratchet::sva! {
        census(req, grant, reset);
        default clocking main_cb @(posedge clk); endclocking : main_cb
        default disable iff reset;
        p1: assert property (@main_cb req |-> grant);
        p2: assert property (req |-> grant);
    });
    assert_eq!(named[0], named[1]);
    assert_eq!(named[0], want[1]);
    println!("clocking/default-disable AST = inline exact");
}

#[test]
fn default_disable_evaluator_mutations() {
    let props = ratchet::sva! {
        census(req, grant, reset);
        default clocking @(posedge clk); endclocking
        default disable iff (reset);
        p_def: assert property (req |-> grant);
        p_over: assert property (disable iff (!reset) req |-> grant);
    };
    let row = |req: u128, grant: u128, reset: u128| {
        vec![BTreeMap::from([
            ("req".to_string(), req),
            ("grant".to_string(), grant),
            ("reset".to_string(), reset),
        ])]
    };
    // reset held, req without grant: default disable
    // aborts (undecided, never pass/fail). Mutation: a
    // no-default reading would decide false here.
    assert_eq!(props[0].prop.eval(&row(1, 0, 1), 0), None);
    // Explicit disable iff (!reset) overrides the
    // default: at reset=1 the explicit condition is
    // false, so the attempt is live and fails.
    // Mutation: merging default+explicit (reset ||
    // !reset) would abort and never fail.
    assert_eq!(props[1].prop.eval(&row(1, 0, 1), 0), Some(false));
    // No reset: default inactive, ordinary verdicts.
    assert_eq!(props[0].prop.eval(&row(1, 0, 0), 0), Some(false));
    assert_eq!(props[0].prop.eval(&row(1, 1, 0), 0), Some(true));
    println!("default-disable evaluator mutations exact");
}

#[test]
fn let_default_disable_smt_differential() {
    let ts = TransitionSystem {
        name: "let_clocking_diff".into(),
        leaves: BTreeMap::from([
            ("req".to_string(), Expr::bool_var("req")),
            ("grant".to_string(), Expr::bool_var("grant")),
            ("reset".to_string(), Expr::bool_var("reset")),
        ]),
        ..Default::default()
    };
    let props = ratchet::sva! {
        census(req, grant, reset);
        let ready = req && !grant;
        default clocking @(posedge clk); endclocking
        default disable iff (reset);
        p1: assert property (ready ##1 grant);
    };
    let prop = &props[0].prop;
    let cycles = 2usize;
    let bad = prop.compile_at(&ts, 0, cycles).unwrap().not();
    let hit = prop.compile_hit_at(&ts, 0, cycles).unwrap();
    for bits in 0..64u32 {
        let mut trace = Vec::new();
        let mut env: BTreeMap<String, u128> = BTreeMap::new();
        for t in 0..cycles {
            let req = ((bits >> (3 * t)) & 1) as u128;
            let grant = ((bits >> (3 * t + 1)) & 1) as u128;
            let reset = ((bits >> (3 * t + 2)) & 1) as u128;
            trace.push(BTreeMap::from([
                ("req".to_string(), req),
                ("grant".to_string(), grant),
                ("reset".to_string(), reset),
            ]));
            env.insert(format!("req@{t}"), req);
            env.insert(format!("grant@{t}"), grant);
            env.insert(format!("reset@{t}"), reset);
        }
        let verdict = prop.eval(&trace, 0);
        assert_eq!(
            bad.eval(&env) != 0,
            verdict == Some(false),
            "bad bits={bits} verdict={verdict:?}"
        );
        assert_eq!(
            hit.eval(&env) != 0,
            verdict == Some(true),
            "hit bits={bits} verdict={verdict:?}"
        );
    }
    println!("let/default-disable SMT differential exact over every trace");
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
fn let_clocking_monitor_and_native_forms() {
    let binds = vec![binding("req"), binding("grant"), binding("reset")];
    let props = ratchet::sva! {
        census(req, grant, reset);
        let ready = req && !grant;
        default clocking @(posedge clk); endclocking
        default disable iff (reset);
        p1: assert property (ready);
    };
    let named = NamedProp {
        kind: PropKind::Assert,
        name: Some("p1".to_string()),
        prop: props[0].prop.clone(),
        form: StmtForm::Property,
        action: None,
    };
    let mon = emit_monitor("m_let", &named, &binds).unwrap();
    assert_eq!(mon.window, 0);
    let native = emit_native_sva("chk_let", &named, &binds).unwrap();
    assert!(
        native.sv.contains("disable iff (rst || ("),
        "native spells default disable as disable iff: {}",
        native.sv
    );
    println!("let/clocking monitor/native forms exact");
}
