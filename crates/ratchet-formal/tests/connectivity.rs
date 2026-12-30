//! Connectivity / structural checks (2026-12-30):
//! port connection (same-cycle, delayed, inverted,
//! conditional + vacuity guard), tie-off, one-hot,
//! dead/reachable state, structural census, signoff
//! mapping, named refusals. Differential: exhaustive
//! concrete enumeration of the fixture over every
//! input sequence to a bounded depth agrees with the
//! unbounded verdicts; mutations (mis-wired sink,
//! dropped grant exclusion, reachable dead value)
//! fail with replayed counterexamples.

use ratchet_formal::connectivity::{
    check_connectivity_with, connectivity_census, ConnectivityCheck, ConnectivityOptions,
    ConnectivityVerdict,
};
use ratchet_formal::signoff::{SignoffBundle, SignoffStatus};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::solver_gate;
use ratchet_formal::ts::{TransitionSystem, Var};
use std::collections::BTreeMap;

fn var(name: &str, sort: Sort) -> Var {
    Var {
        name: name.into(),
        sort,
    }
}

/// Two-stage pipeline + grant decoder:
/// state: stage (BV4, registered `din`), mode (BV2,
/// cycles 0->1->2->0; 3 is dead), spare_q (dead
/// state, self-loop only). Inputs: din, sel, spare_in
/// (unconnected). Outputs: dout = stage, grant0/1/2
/// decode mode (exactly one), tied = 0.
/// Leaves: din_leaf, dout_leaf, sel_leaf.
fn fixture(miswire: bool, grant_overlap: bool) -> TransitionSystem {
    let din = Expr::bv_var("din", 4);
    let sel = Expr::bool_var("sel");
    let stage = Expr::bv_var("stage", 4);
    let mode = Expr::bv_var("mode", 2);
    let next_mode = Expr::ite(
        Expr::eq(mode.clone(), Expr::bv(2, 2)),
        Expr::bv(0, 2),
        Expr::add(mode.clone(), Expr::bv(1, 2)),
    );
    let grant = |v: u128| Expr::eq(mode.clone(), Expr::bv(v, 2));
    let grant1 = if grant_overlap {
        // Mutation: grant1 also fires in mode 0.
        Expr::or(vec![grant(1), grant(0)])
    } else {
        grant(1)
    };
    let dout = if miswire {
        // Mutation: dout is stage+1, not stage.
        Expr::add(stage.clone(), Expr::bv(1, 4))
    } else {
        stage.clone()
    };
    let mut leaves = BTreeMap::new();
    leaves.insert("din_leaf".into(), din.clone());
    leaves.insert("dout_leaf".into(), dout.clone());
    leaves.insert("sel_leaf".into(), sel.clone());
    leaves.insert(
        "mux_leaf".into(),
        Expr::ite(sel.clone(), din.clone(), stage.clone()),
    );
    TransitionSystem {
        name: "conn-fixture".into(),
        state: vec![
            var("stage", Sort::Bv(4)),
            var("mode", Sort::Bv(2)),
            var("spare_q", Sort::Bool),
        ],
        inputs: vec![
            var("din", Sort::Bv(4)),
            var("sel", Sort::Bool),
            var("spare_in", Sort::Bool),
        ],
        init: vec![
            ("stage".into(), Expr::bv(0, 4)),
            ("mode".into(), Expr::bv(0, 2)),
            ("spare_q".into(), Expr::Bool(false)),
        ],
        step: Vec::new(),
        constraints: Vec::new(),
        next_state: vec![
            ("stage".into(), din),
            ("mode".into(), next_mode),
            ("spare_q".into(), Expr::bool_var("spare_q")),
        ],
        post_commit: Vec::new(),
        outputs: vec![
            ("dout".into(), dout),
            ("grant0".into(), grant(0)),
            ("grant1".into(), grant1),
            ("grant2".into(), grant(2)),
            ("tied".into(), Expr::bv(0, 4)),
            ("nsel".into(), sel.not()),
        ],
        leaves,
        obligations: Vec::new(),
        auto_invariant: None,
        schedule: Vec::new(),
        assumptions: Vec::new(),
        shapes: Vec::new(),
    }
}

fn checks() -> Vec<ConnectivityCheck> {
    vec![
        // dout(t) == din(t-1): the pipeline register.
        ConnectivityCheck::Connected {
            name: "pipe".into(),
            sink: "dout".into(),
            source: "din".into(),
            delay: 1,
            invert: false,
            when: None,
        },
        // mux output equals din while sel.
        ConnectivityCheck::Connected {
            name: "mux".into(),
            sink: "mux_leaf".into(),
            source: "din_leaf".into(),
            delay: 0,
            invert: false,
            when: Some("sel_leaf".into()),
        },
        ConnectivityCheck::Connected {
            name: "inv".into(),
            sink: "nsel".into(),
            source: "sel".into(),
            delay: 0,
            invert: true,
            when: None,
        },
        ConnectivityCheck::TieOff {
            name: "tie".into(),
            sink: "tied".into(),
            value: 0,
            when: None,
        },
        ConnectivityCheck::OneHot {
            name: "grants".into(),
            signals: vec!["grant0".into(), "grant1".into(), "grant2".into()],
            exactly: true,
        },
        ConnectivityCheck::DeadState {
            name: "mode3-dead".into(),
            state: "mode".into(),
            value: 3,
        },
        ConnectivityCheck::ReachableState {
            name: "mode2-live".into(),
            state: "mode".into(),
            value: 2,
            depth: 4,
        },
        ConnectivityCheck::ReachableState {
            name: "mode3-nowitness".into(),
            state: "mode".into(),
            value: 3,
            depth: 6,
        },
    ]
}

#[test]
fn connectivity_proven_witnessed_and_census() {
    if !solver_gate("connectivity_proven") {
        return;
    }
    let ts = fixture(false, false);
    let report = check_connectivity_with(&ts, &checks(), &ConnectivityOptions::default())
        .expect("connectivity checks");
    for leg in &report.legs {
        match leg.name.as_str() {
            "mode2-live" => match &leg.verdict {
                ConnectivityVerdict::Witness(w) => assert_eq!(w.cycle, 2, "{}", leg.summary()),
                other => panic!("mode2-live: {other:?}"),
            },
            "mode3-nowitness" => assert!(
                matches!(
                    leg.verdict,
                    ConnectivityVerdict::NoWitnessWithinBound { depth: 6 }
                ),
                "{}",
                leg.summary()
            ),
            _ => assert!(
                matches!(leg.verdict, ConnectivityVerdict::Proven),
                "{}",
                leg.summary()
            ),
        }
    }
    // Census: spare_in unconnected, spare_q dead,
    // tied constant; nothing else.
    let census = connectivity_census(&ts);
    assert_eq!(census.unconnected_inputs, vec!["spare_in"]);
    assert_eq!(census.dead_state, vec!["spare_q"]);
    assert_eq!(census.constant_outputs, vec!["tied"]);
    assert!(census.undriven_state.is_empty(), "{census:?}");
    assert!(census.duplicate_drivers.is_empty(), "{census:?}");
    assert!(census.unknown_reads.is_empty(), "{census:?}");

    // Signoff: proven + witness Proven, no-witness
    // Bounded -> Conditional; census exclusions named.
    let mut bundle = SignoffBundle::new("conn");
    bundle.add_connectivity(&report);
    bundle.add_connectivity_census("conn-fixture", &census);
    assert_eq!(bundle.status(), SignoffStatus::Conditional);
    let rendered = bundle.render();
    assert!(rendered.contains("connectivity:pipe"), "{rendered}");
    assert!(
        rendered.contains("unconnected input spare_in"),
        "{rendered}"
    );
}

#[test]
fn connectivity_mutations_fail_replayed() {
    if !solver_gate("connectivity_mutations") {
        return;
    }
    // Mis-wired dout: pipe connection fails, replayed
    // with endpoint values differing.
    let ts = fixture(true, false);
    let report = check_connectivity_with(&ts, &checks()[..1], &ConnectivityOptions::default())
        .expect("miswire check");
    match &report.legs[0].verdict {
        ConnectivityVerdict::Failed(c) => {
            assert!(c.cycle >= 1);
            let sink = c.values.iter().find(|(n, _)| n == "dout").unwrap().1;
            let source = c.values.iter().find(|(n, _)| n == "din").unwrap().1;
            assert_ne!(sink, source, "{}", report.legs[0].summary());
        }
        other => panic!("miswire must fail: {other:?}"),
    }
    // Overlapping grants: one-hot fails at cycle 0
    // (mode 0 asserts grant0 and mutated grant1).
    let ts = fixture(false, true);
    let report = check_connectivity_with(&ts, &checks()[4..5], &ConnectivityOptions::default())
        .expect("one-hot check");
    match &report.legs[0].verdict {
        ConnectivityVerdict::Failed(c) => {
            assert_eq!(c.cycle, 0);
            let asserted = c.values.iter().filter(|(_, v)| *v != 0).count();
            assert_eq!(asserted, 2, "{}", report.legs[0].summary());
        }
        other => panic!("overlap must fail: {other:?}"),
    }
    // Dead-state claim on a live value fails.
    let ts = fixture(false, false);
    let dead_live = vec![ConnectivityCheck::DeadState {
        name: "mode2-dead".into(),
        state: "mode".into(),
        value: 2,
    }];
    let report = check_connectivity_with(&ts, &dead_live, &ConnectivityOptions::default())
        .expect("dead-live check");
    assert!(
        matches!(report.legs[0].verdict, ConnectivityVerdict::Failed(_)),
        "{}",
        report.legs[0].summary()
    );
}

#[test]
fn connectivity_vacuous_condition_and_refusals() {
    if !solver_gate("connectivity_vacuous") {
        return;
    }
    let ts = fixture(false, false);
    // Condition on grant decode of dead mode 3 via a
    // leaf that never holds: mux_leaf == din when
    // never_leaf. Vacuous -> Unknown named.
    let mut ts2 = ts.clone();
    ts2.leaves.insert(
        "never_leaf".into(),
        Expr::eq(Expr::bv_var("mode", 2), Expr::bv(3, 2)),
    );
    let vacuous = vec![ConnectivityCheck::Connected {
        name: "vac".into(),
        sink: "mux_leaf".into(),
        source: "din_leaf".into(),
        delay: 0,
        invert: false,
        when: Some("never_leaf".into()),
    }];
    let report = check_connectivity_with(&ts2, &vacuous, &ConnectivityOptions::default())
        .expect("vacuous check");
    match &report.legs[0].verdict {
        ConnectivityVerdict::Unknown(why) => {
            assert!(why.contains("vacuous"), "{why}")
        }
        other => panic!("vacuous must be Unknown: {other:?}"),
    }

    // Named refusals, no solver needed.
    let opts = ConnectivityOptions::default();
    let refuse = |checks: Vec<ConnectivityCheck>, needle: &str| {
        let err = check_connectivity_with(&ts, &checks, &opts).unwrap_err();
        assert!(err.contains(needle), "{err} !~ {needle}");
    };
    refuse(
        vec![ConnectivityCheck::connected("x", "dout", "nope")],
        "not a leaf, output, state, or input",
    );
    refuse(
        vec![ConnectivityCheck::connected("x", "dout", "sel")],
        "width mismatch",
    );
    refuse(
        vec![ConnectivityCheck::connected("x", "dout", "dout")],
        "same signal",
    );
    refuse(
        vec![ConnectivityCheck::Connected {
            name: "x".into(),
            sink: "dout".into(),
            source: "din".into(),
            delay: 129,
            invert: false,
            when: None,
        }],
        "over cap",
    );
    refuse(
        vec![ConnectivityCheck::OneHot {
            name: "x".into(),
            signals: vec!["grant0".into()],
            exactly: true,
        }],
        "at least 2",
    );
    refuse(
        vec![ConnectivityCheck::OneHot {
            name: "x".into(),
            signals: vec!["grant0".into(), "dout".into()],
            exactly: false,
        }],
        "not Bool/BitVec 1",
    );
    refuse(
        vec![ConnectivityCheck::DeadState {
            name: "x".into(),
            state: "din".into(),
            value: 0,
        }],
        "not a state variable",
    );
    refuse(
        vec![ConnectivityCheck::TieOff {
            name: "x".into(),
            sink: "tied".into(),
            value: 16,
            when: None,
        }],
        "does not fit BitVec 4",
    );
    refuse(vec![], "no checks supplied");
    refuse(
        vec![
            ConnectivityCheck::connected("dup", "dout", "stage"),
            ConnectivityCheck::connected("dup", "dout", "stage"),
        ],
        "duplicate check name",
    );
    // Ambiguous name: leaf and output share `dout`.
    let mut ts3 = ts.clone();
    ts3.leaves.insert("dout".into(), Expr::bv_var("stage", 4));
    let err = check_connectivity_with(
        &ts3,
        &[ConnectivityCheck::connected("x", "dout", "stage")],
        &opts,
    )
    .unwrap_err();
    assert!(err.contains("ambiguous"), "{err}");
    // Qualified resolves it.
    let report = check_connectivity_with(
        &ts3,
        &[ConnectivityCheck::connected(
            "x",
            "output:dout",
            "state:stage",
        )],
        &opts,
    )
    .expect("qualified check");
    assert!(matches!(
        report.legs[0].verdict,
        ConnectivityVerdict::Proven
    ));
}

/// Exhaustive concrete differential: every din/sel
/// sequence to depth 4 (din restricted to 0..4 for
/// enumeration; the properties are value-generic)
/// satisfies pipe/mux/one-hot/dead-mode concretely,
/// and the mis-wired fixture violates pipe on some
/// enumerated sequence — agreeing with the unbounded
/// verdicts above.
#[test]
fn connectivity_exhaustive_differential() {
    for miswire in [false, true] {
        let ts = fixture(miswire, false);
        let mut pipe_violations = 0usize;
        // 8 input combos per cycle (din 0..4 x sel), depth 4.
        for seq in 0..8usize.pow(4) {
            let mut state = ts.initial_state();
            let mut prev_din: Option<u128> = None;
            let mut code = seq;
            for _cycle in 0..4 {
                let din = (code % 4) as u128;
                let sel = ((code / 4) % 2) as u128;
                code /= 8;
                let inputs: BTreeMap<String, u128> = [
                    ("din".into(), din),
                    ("sel".into(), sel),
                    ("spare_in".into(), 0),
                ]
                .into_iter()
                .collect();
                let (_env, next, outputs, legal, _v) = ts.eval_tick(&state, &inputs);
                assert!(legal);
                if let Some(prev) = prev_din {
                    if outputs["dout"] != prev {
                        pipe_violations += 1;
                    }
                }
                let grants = ["grant0", "grant1", "grant2"]
                    .iter()
                    .filter(|g| outputs[**g] != 0)
                    .count();
                assert_eq!(grants, 1);
                assert_ne!(state["mode"], 3);
                prev_din = Some(din);
                state = next;
            }
        }
        if miswire {
            assert!(pipe_violations > 0);
        } else {
            assert_eq!(pipe_violations, 0);
        }
    }
}
