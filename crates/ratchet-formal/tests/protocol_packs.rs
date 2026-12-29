//! Protocol packs (2026-12-28): ready/valid, AXI
//! channel, credit, APB, req/ack, deadlock/latency
//! templates. Differential: exhaustive trace enumeration
//! vs independent hand predicates per pack; SMT bounded
//! discharge on a ready/valid fixture pair-required with
//! a data-mutation SAT control; named refusals.

use ratchet_formal::prop::PropKind;
use ratchet_formal::protocol::*;
use ratchet_formal::smt::{check_both, Expr, Query, Sort};
use ratchet_formal::solver_gate;
use ratchet_formal::ts::{TransitionSystem, Var};
use std::collections::BTreeMap;

fn rows(spec: &[&[(&str, u128)]]) -> Vec<BTreeMap<String, u128>> {
    spec.iter()
        .map(|r| r.iter().map(|(k, v)| (k.to_string(), *v)).collect())
        .collect()
}
fn assert_violated(pack: &ProtocolPack, trace: &[BTreeMap<String, u128>]) -> Vec<String> {
    pack.asserts()
        .iter()
        .filter(|p| p.prop.check_trace(trace).is_some())
        .filter_map(|p| p.name.clone())
        .collect()
}

#[test]
fn protocol_ready_valid_exhaustive_differential() {
    let pack = ready_valid(&ReadyValid {
        prefix: "rv".into(),
        valid: "valid".into(),
        ready: "ready".into(),
        data: Some("data".into()),
        ..Default::default()
    })
    .unwrap();
    // Every 4-cycle trace, valid/ready bits, data in 0..2.
    for bits in 0..(1u32 << 12) {
        let trace: Vec<BTreeMap<String, u128>> = (0..4)
            .map(|t| {
                BTreeMap::from([
                    ("valid".into(), ((bits >> (t * 3)) & 1) as u128),
                    ("ready".into(), ((bits >> (t * 3 + 1)) & 1) as u128),
                    ("data".into(), ((bits >> (t * 3 + 2)) & 1) as u128),
                ])
            })
            .collect();
        let manual = (0..3).any(|t| {
            trace[t]["valid"] == 1
                && trace[t]["ready"] == 0
                && (trace[t + 1]["valid"] == 0 || trace[t + 1]["data"] != trace[t]["data"])
        });
        assert_eq!(
            !assert_violated(&pack, &trace).is_empty(),
            manual,
            "trace {trace:?}"
        );
    }
    // Mutation traces name the broken rule.
    let drop_valid = rows(&[
        &[("valid", 1), ("ready", 0), ("data", 1)],
        &[("valid", 0), ("ready", 0), ("data", 1)],
    ]);
    assert_eq!(
        assert_violated(&pack, &drop_valid),
        vec!["rv.valid_stable_until_ready"]
    );
    let change_data = rows(&[
        &[("valid", 1), ("ready", 0), ("data", 1)],
        &[("valid", 1), ("ready", 1), ("data", 0)],
    ]);
    assert_eq!(
        assert_violated(&pack, &change_data),
        vec!["rv.data_stable_until_ready"]
    );
    // sva! spelling lowers to the identical AST (no reset).
    let sva = ratchet::sva! {
        census(valid, ready);
        a: assert property (@(posedge clk) valid && !ready |=> valid);
    };
    let bare = ready_valid(&ReadyValid {
        prefix: "x".into(),
        valid: "valid".into(),
        ready: "ready".into(),
        ..Default::default()
    })
    .unwrap();
    assert_eq!(bare.props[0].prop, sva[0].prop);
    println!("ready/valid: exhaustive differential + rule mutations exact");
}

#[test]
fn protocol_credit_exhaustive_differential() {
    let pack = credit(&Credit {
        prefix: "cr".into(),
        send: "send".into(),
        credit_return: "ret".into(),
        outstanding: "count".into(),
        capacity: 2,
        reset: None,
    })
    .unwrap();
    for bits in 0..(1u32 << 12) {
        let trace: Vec<BTreeMap<String, u128>> = (0..4)
            .map(|t| {
                BTreeMap::from([
                    ("send".into(), ((bits >> (t * 3)) & 1) as u128),
                    ("ret".into(), ((bits >> (t * 3 + 1)) & 1) as u128),
                    ("count".into(), ((bits >> (t * 3 + 2)) & 1) as u128 * 2),
                ])
            })
            .collect();
        let mut manual = trace.iter().any(|r| r["count"] > 2);
        for t in 0..4 {
            let (s, r, c) = (trace[t]["send"], trace[t]["ret"], trace[t]["count"]);
            manual |= s == 1 && c == 2 && r == 0;
            manual |= r == 1 && c == 0 && s == 0;
            if t < 3 {
                let expect = c as i128 + s as i128 - r as i128;
                manual |= trace[t + 1]["count"] as i128 != expect;
            }
        }
        assert_eq!(
            !assert_violated(&pack, &trace).is_empty(),
            manual,
            "trace {trace:?}"
        );
    }
    let full_send = rows(&[
        &[("send", 1), ("ret", 0), ("count", 2)],
        &[("send", 0), ("ret", 0), ("count", 2)],
    ]);
    assert!(assert_violated(&pack, &full_send).contains(&"cr.no_send_when_full".to_string()));
    println!("credit: exhaustive differential + full-send mutation exact");
}

#[test]
fn protocol_apb_exhaustive_differential() {
    let pack = apb(&Apb {
        prefix: "apb".into(),
        psel: "psel".into(),
        penable: "penable".into(),
        pready: "pready".into(),
        pwrite: "pwrite".into(),
        paddr: "paddr".into(),
        pwdata: Some("pwdata".into()),
        pslverr: Some("pslverr".into()),
        reset: None,
    })
    .unwrap();
    // 4 cycles x (psel,penable,pready,pwrite,pslverr bits
    // + addr/wdata bits) sampled: exhaustive over control
    // bits with addr/wdata tied to cycle parity pattern
    // chosen by two extra bits per trace.
    for bits in 0..(1u32 << 17) {
        let trace: Vec<BTreeMap<String, u128>> = (0..3)
            .map(|t| {
                let b = |i: u32| ((bits >> (t * 5 + i)) & 1) as u128;
                BTreeMap::from([
                    ("psel".into(), b(0)),
                    ("penable".into(), b(1)),
                    ("pready".into(), b(2)),
                    ("pwrite".into(), b(3)),
                    ("pslverr".into(), b(4)),
                    ("paddr".into(), ((bits >> 15) & 1) as u128 ^ (t as u128 & 1)),
                    (
                        "pwdata".into(),
                        ((bits >> 16) & 1) as u128 ^ (t as u128 & 1),
                    ),
                ])
            })
            .collect();
        let mut manual = false;
        for t in 0..3 {
            let r = &trace[t];
            manual |= r["penable"] == 1 && r["psel"] == 0;
            manual |=
                r["pslverr"] == 1 && !(r["psel"] == 1 && r["penable"] == 1 && r["pready"] == 1);
            if t > 0 {
                let p = &trace[t - 1];
                let setup = p["psel"] == 1 && p["penable"] == 0;
                let wait = p["psel"] == 1 && p["penable"] == 1 && p["pready"] == 0;
                let complete = p["psel"] == 1 && p["penable"] == 1 && p["pready"] == 1;
                manual |= setup && r["penable"] == 0;
                manual |= wait && !(r["psel"] == 1 && r["penable"] == 1);
                manual |= complete && r["penable"] == 1;
                manual |=
                    (setup || wait) && (r["paddr"] != p["paddr"] || r["pwrite"] != p["pwrite"]);
                manual |= wait && p["pwrite"] == 1 && r["pwdata"] != p["pwdata"];
                manual |= r["penable"] == 1 && p["penable"] == 0 && !setup;
            }
        }
        // Cycle-0 penable rose is undecided (pre-trace
        // setup unknown): exclude traces starting in access
        // from the rose leg by requiring penable low at 0
        // for the manual comparison of that rule only.
        let violated = assert_violated(&pack, &trace);
        if trace[0]["penable"] == 0 {
            assert_eq!(
                !violated.is_empty(),
                manual,
                "trace {trace:?} violated {violated:?}"
            );
        }
    }
    let legal = rows(&[
        &[
            ("psel", 1),
            ("penable", 0),
            ("pready", 0),
            ("pwrite", 1),
            ("paddr", 4),
            ("pwdata", 9),
            ("pslverr", 0),
        ],
        &[
            ("psel", 1),
            ("penable", 1),
            ("pready", 0),
            ("pwrite", 1),
            ("paddr", 4),
            ("pwdata", 9),
            ("pslverr", 0),
        ],
        &[
            ("psel", 1),
            ("penable", 1),
            ("pready", 1),
            ("pwrite", 1),
            ("paddr", 4),
            ("pwdata", 9),
            ("pslverr", 0),
        ],
        &[
            ("psel", 0),
            ("penable", 0),
            ("pready", 0),
            ("pwrite", 0),
            ("paddr", 0),
            ("pwdata", 0),
            ("pslverr", 0),
        ],
    ]);
    assert!(assert_violated(&pack, &legal).is_empty());
    println!("apb: exhaustive differential + legal write exact");
}

#[test]
fn protocol_axi_reqack_templates_and_refusals() {
    let axi = axi_channel(&AxiChannel {
        prefix: "aw".into(),
        valid: "awvalid".into(),
        ready: "awready".into(),
        payload: vec!["awaddr".into(), "awlen".into()],
        last: Some("awlast".into()),
        reset: Some("reset".into()),
        assume_eventually_ready: true,
        max_stall: Some(4),
    })
    .unwrap();
    assert_eq!(axi.assumptions().len(), 1);
    assert!(axi
        .names()
        .contains(&"aw.payload_stable_awaddr".to_string()));
    let bad = rows(&[
        &[
            ("awvalid", 1),
            ("awready", 0),
            ("awaddr", 4),
            ("awlen", 1),
            ("awlast", 0),
            ("reset", 0),
        ],
        &[
            ("awvalid", 1),
            ("awready", 1),
            ("awaddr", 8),
            ("awlen", 1),
            ("awlast", 0),
            ("reset", 0),
        ],
    ]);
    assert_eq!(
        assert_violated(&axi, &bad),
        vec!["aw.payload_stable_awaddr"]
    );

    let ra = req_ack(&ReqAck {
        prefix: "ra".into(),
        req: "req".into(),
        ack: "ack".into(),
        reset: None,
        assume_eventually_ack: false,
    })
    .unwrap();
    let bad = rows(&[&[("req", 0), ("ack", 1)]]);
    assert_eq!(assert_violated(&ra, &bad), vec!["ra.ack_requires_req"]);

    let lat = latency_bound("lat", "req", "resp", 2).unwrap();
    let slow = rows(&[
        &[("req", 1), ("resp", 0)],
        &[("req", 0), ("resp", 0)],
        &[("req", 0), ("resp", 0)],
        &[("req", 0), ("resp", 1)],
    ]);
    assert_eq!(
        assert_violated(&lat, &slow),
        vec!["lat.response_within_bound"]
    );
    let prog = eventually_progress("dl", "pending", "progress", true).unwrap();
    assert_eq!(prog.props[0].kind, PropKind::Assume);

    // Named refusals.
    assert!(ready_valid(&ReadyValid {
        prefix: "x".into(),
        valid: "v".into(),
        ready: "v".into(),
        ..Default::default()
    })
    .unwrap_err()
    .contains("multiple roles"));
    assert!(credit(&Credit {
        prefix: "x".into(),
        send: "s".into(),
        credit_return: "r".into(),
        outstanding: "c".into(),
        capacity: 0,
        reset: None
    })
    .unwrap_err()
    .contains("capacity"));
    assert!(latency_bound("x", "a", "b", 129)
        .unwrap_err()
        .contains("128"));
    let dup = ProtocolPack::merge("m", vec![ra.clone(), ra]);
    assert!(dup.unwrap_err().contains("duplicate statement name"));
    println!("axi/req-ack/templates: mutations + refusals exact");
}

fn rv_fixture(mutant_data: bool) -> TransitionSystem {
    let mut leaves = BTreeMap::new();
    for (name, var) in [
        ("valid", "valid_q"),
        ("ready", "ready"),
        ("data", "data_q"),
        ("reset", "reset"),
    ] {
        leaves.insert(name.to_string(), Expr::eq(Expr::int_var(var), Expr::int(1)));
    }
    // data leaf is the payload value itself, not boolean.
    leaves.insert("data".into(), Expr::int_var("data_q"));
    let stall = Expr::and(vec![
        Expr::eq(Expr::int_var("valid_q"), Expr::int(1)),
        Expr::eq(Expr::int_var("ready"), Expr::int(0)),
    ]);
    let next_valid = Expr::ite(
        Expr::eq(Expr::int_var("reset"), Expr::int(1)),
        Expr::int(0),
        Expr::ite(stall.clone(), Expr::int(1), Expr::int_var("load")),
    );
    let next_data = if mutant_data {
        Expr::int_var("data_in")
    } else {
        Expr::ite(stall, Expr::int_var("data_q"), Expr::int_var("data_in"))
    };
    TransitionSystem {
        name: "protocol-rv-fixture".into(),
        state: ["valid_q", "data_q"]
            .iter()
            .map(|n| Var {
                name: n.to_string(),
                sort: Sort::Int,
            })
            .collect(),
        inputs: ["ready", "load", "data_in", "reset"]
            .iter()
            .map(|n| Var {
                name: n.to_string(),
                sort: Sort::Int,
            })
            .collect(),
        init: vec![
            ("valid_q".into(), Expr::int(0)),
            ("data_q".into(), Expr::int(0)),
        ],
        step: vec![],
        constraints: ["ready", "load", "reset"]
            .iter()
            .map(|n| {
                Expr::or(vec![
                    Expr::eq(Expr::int_var(*n), Expr::int(0)),
                    Expr::eq(Expr::int_var(*n), Expr::int(1)),
                ])
            })
            .collect(),
        next_state: vec![("valid_q".into(), next_valid), ("data_q".into(), next_data)],
        post_commit: vec![],
        outputs: vec![],
        leaves,
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    }
}

#[test]
fn protocol_ready_valid_smt_discharge_and_mutant() {
    if !solver_gate("protocol_ready_valid_smt") {
        return;
    }
    let pack = ready_valid(&ReadyValid {
        prefix: "rv".into(),
        valid: "valid".into(),
        ready: "ready".into(),
        data: Some("data".into()),
        reset: Some("reset".into()),
        ..Default::default()
    })
    .unwrap();
    for mutant in [false, true] {
        let ts = rv_fixture(mutant);
        pack.validate(&ts).unwrap();
        let depth = 6;
        let mut q = Query::new();
        ts.unroll(&mut q, depth);
        let mut bads = Vec::new();
        for p in pack.asserts() {
            for t in 0..depth - 1 {
                bads.push(p.prop.compile_at(&ts, t, depth).unwrap().not());
            }
        }
        q.assert(Expr::or(bads));
        let (z, c) = check_both(&q);
        if mutant {
            assert!(
                z.is_sat() && c.is_sat(),
                "mutant data must SAT both engines"
            );
        } else {
            assert!(
                z.is_unsat() && c.is_unsat(),
                "pack asserts must discharge pair-required"
            );
        }
    }
    println!("ready/valid SMT: pack UNSAT/UNSAT, data mutant SAT/SAT");
}
