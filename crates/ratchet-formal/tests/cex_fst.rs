//! Counterexample -> FST export: witness replay, violation
//! marker, fst2vcd differential (tool absence is
//! skip-with-lines, failure under
//! RATCHET_FORMAL_REQUIRE_TOOLS=1), mutation control.

use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::sv::{run_tool, tool_gate};
use ratchet_formal::ts::{TransitionSystem, Var};
use ratchet_formal::{solver_gate, CexFstQuery};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::time::Duration;

/// Counter: count (Bv8) increments while `inc`; obligation
/// `count_limit` fires at count == 3.
fn counter_ts() -> TransitionSystem {
    let count = Expr::bv_var("count", 8);
    let next = Expr::ite(
        Expr::bool_var("inc"),
        Expr::add(count.clone(), Expr::bv(1, 8)),
        count.clone(),
    );
    let bad = Expr::eq(count.clone(), Expr::bv(3, 8));
    let mut leaves = BTreeMap::new();
    leaves.insert("count".to_string(), count.clone());
    TransitionSystem {
        name: "counter".into(),
        state: vec![Var { name: "count".into(), sort: Sort::Bv(8) }],
        inputs: vec![Var { name: "inc".into(), sort: Sort::Bool }],
        init: vec![("count".into(), Expr::bv(0, 8))],
        step: vec![],
        constraints: vec![],
        next_state: vec![("count".into(), next)],
        post_commit: vec![],
        outputs: vec![("count_out".into(), count)],
        leaves,
        obligations: vec![("count_limit".into(), bad)],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    }
}

fn hand_model() -> BTreeMap<String, u128> {
    // inc at cycles 0..2: count 0,1,2,3 -> violation cycle 3.
    let mut m = BTreeMap::new();
    for t in 0..3 {
        m.insert(format!("inc@{t}"), 1u128);
        m.insert(format!("count@{t}"), t as u128);
    }
    m.insert("count@3".into(), 3u128);
    m.insert("count@4".into(), 3u128);
    m
}

fn tmpdir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "ratchet-cexfst-{tag}-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("tmpdir");
    dir
}

/// Parse VCD from fst2vcd: (dotted signal -> id, list of
/// (time, id, value-string)).
fn parse_vcd(text: &str) -> (BTreeMap<String, String>, Vec<(u64, String, String)>) {
    let mut ids = BTreeMap::new();
    let mut changes = Vec::new();
    let mut scope: Vec<String> = Vec::new();
    let mut time = 0u64;
    for line in text.lines() {
        let line = line.trim();
        if let Some(rest) = line.strip_prefix("$scope") {
            // $scope module counter $end
            let name = rest.split_whitespace().nth(1).unwrap_or("");
            scope.push(name.to_string());
        } else if line.starts_with("$upscope") {
            scope.pop();
        } else if let Some(rest) = line.strip_prefix("$var") {
            // $var wire 8 ! count[7:0] $end
            let toks: Vec<&str> = rest.split_whitespace().collect();
            if toks.len() >= 4 {
                let id = toks[2].to_string();
                let name = toks[3].split('[').next().unwrap_or(toks[3]);
                let mut path = scope.clone();
                path.push(name.to_string());
                ids.insert(path.join("."), id);
            }
        } else if let Some(rest) = line.strip_prefix('#') {
            time = rest.trim().parse().unwrap_or(time);
        } else if let Some(rest) = line.strip_prefix('b') {
            // b1010 !
            let mut it = rest.split_whitespace();
            if let (Some(v), Some(id)) = (it.next(), it.next()) {
                changes.push((time, id.to_string(), v.to_string()));
            }
        } else if line.len() >= 2 && (line.starts_with('0') || line.starts_with('1')) {
            changes.push((time, line[1..].to_string(), line[..1].to_string()));
        }
    }
    (ids, changes)
}

fn value_at(
    ids: &BTreeMap<String, String>,
    changes: &[(u64, String, String)],
    signal: &str,
    time: u64,
) -> Option<u128> {
    let id = ids.get(signal)?;
    let mut cur = None;
    for (t, cid, v) in changes {
        if *t > time {
            break;
        }
        if cid == id {
            cur = u128::from_str_radix(v, 2).ok();
        }
    }
    cur
}

#[test]
fn cex_trace_replay_marker_and_mutation() {
    let ts = counter_ts();
    let model = hand_model();
    let bad = Expr::eq(Expr::bv_var("count", 8), Expr::bv(3, 8));
    let trace = ts.counterexample_trace(&model, 4, Some(&bad));
    assert_eq!(trace.violation_cycle, Some(3));
    assert_eq!(trace.value("counter.state.count", 0), Some(0));
    assert_eq!(trace.value("counter.state.count", 3), Some(3));
    assert_eq!(trace.value("counter.state.count", 4), Some(3));
    assert_eq!(trace.value("counter.inputs.inc", 0), Some(1));
    assert_eq!(trace.value("counter.outputs.count_out", 2), Some(2));
    assert_eq!(trace.value("counter.violation", 2), Some(0));
    assert_eq!(trace.value("counter.violation", 3), Some(1));
    assert_eq!(trace.value("counter.violation", 4), Some(0));
    assert_eq!(trace.value("counter.obligations.count_limit", 3), Some(1));
    assert_eq!(trace.violated[3], vec!["count_limit".to_string()]);
    assert!(trace.legal.iter().all(|&l| l));
    // Differential replay: model assignments agree exactly.
    assert!(ts.counterexample_replay_mismatches(&model, &trace).is_empty());

    // No explicit bad: marker from obligation classes.
    let trace2 = ts.counterexample_trace(&model, 4, None);
    assert_eq!(trace2.violation_cycle, Some(3));

    // Mutation control: drop the cycle-1 increment. The
    // violation disappears and replay now disagrees with the
    // original model's state assignments.
    let mut mutant = model.clone();
    mutant.insert("inc@1".into(), 0u128);
    let mtrace = ts.counterexample_trace(&mutant, 4, Some(&bad));
    assert_eq!(mtrace.violation_cycle, None);
    assert_eq!(mtrace.value("counter.state.count", 3), Some(2));
    assert!(!ts.counterexample_replay_mismatches(&model, &mtrace).is_empty());
}

#[test]
fn cex_fst_roundtrip_via_fst2vcd() {
    let ts = counter_ts();
    let model = hand_model();
    let bad = Expr::eq(Expr::bv_var("count", 8), Expr::bv(3, 8));
    let dir = tmpdir("roundtrip");
    let fst = dir.join("cex.fst");
    let trace = ts
        .write_counterexample_fst(&model, 4, Some(&bad), &fst)
        .expect("write fst");
    assert_eq!(trace.violation_cycle, Some(3));
    let bytes = std::fs::read(&fst).expect("fst bytes");
    assert!(!bytes.is_empty());

    let Some(fst2vcd) = tool_gate("cex_fst_roundtrip", "RATCHET_FORMAL_FST2VCD", "fst2vcd")
    else {
        return;
    };
    let run = run_tool(
        &fst2vcd,
        &[fst.to_str().expect("utf8 path")],
        &dir,
        Duration::from_secs(60),
    );
    assert!(run.success, "fst2vcd failed: {}", run.stderr);
    let (ids, changes) = parse_vcd(&run.stdout);
    for sig in [
        "counter.clk",
        "counter.violation",
        "counter.state.count",
        "counter.inputs.inc",
        "counter.outputs.count_out",
        "counter.obligations.count_limit",
    ] {
        assert!(ids.contains_key(sig), "missing {sig} in VCD: {ids:?}");
    }
    // Cycle t spans times 2t (clk 0) .. 2t+1 (clk 1).
    assert_eq!(value_at(&ids, &changes, "counter.clk", 6), Some(0));
    assert_eq!(value_at(&ids, &changes, "counter.clk", 7), Some(1));
    assert_eq!(value_at(&ids, &changes, "counter.state.count", 7), Some(3));
    assert_eq!(value_at(&ids, &changes, "counter.violation", 5), Some(0));
    assert_eq!(value_at(&ids, &changes, "counter.violation", 6), Some(1));
    assert_eq!(value_at(&ids, &changes, "counter.violation", 7), Some(1));
    assert_eq!(value_at(&ids, &changes, "counter.violation", 9), Some(0));
    assert_eq!(
        value_at(&ids, &changes, "counter.obligations.count_limit", 7),
        Some(1)
    );
    // Every trace value round-trips through FST at its cycle's
    // posedge time.
    for (t, row) in trace.cycles.iter().enumerate() {
        for (i, sig) in trace.signals.iter().enumerate() {
            if sig.dotted() == "counter.clk" {
                continue;
            }
            assert_eq!(
                value_at(&ids, &changes, &sig.dotted(), 2 * t as u64 + 1),
                Some(row[i] & ((1u128 << sig.width.min(127)) - 1)),
                "{} cycle {t}",
                sig.dotted()
            );
        }
    }
}

#[test]
fn cex_from_bmc_solver_witness() {
    if !solver_gate("cex_from_bmc_solver_witness") {
        return;
    }
    let ts = counter_ts();
    let bad = Expr::eq(Expr::bv_var("count", 8), Expr::bv(3, 8));
    let (r1, r2) = ts.bmc(4, &bad);
    assert!(r1.is_sat() && r2.is_sat(), "BMC must be SAT: {r1:?} {r2:?}");
    let model = r1.model().expect("SAT model").clone();
    let dir = tmpdir("bmc");
    let trace = ts
        .write_counterexample_fst(&model, 4, Some(&bad), dir.join("bmc.fst"))
        .expect("write fst");
    let vc = trace.violation_cycle.expect("violation cycle");
    assert!(vc < 4);
    assert_eq!(trace.value("counter.state.count", vc), Some(3));
    assert_eq!(trace.value("counter.violation", vc), Some(1));
    // Replay agrees with every assignment the solver made.
    let mismatches = ts.counterexample_replay_mismatches(&model, &trace);
    assert!(mismatches.is_empty(), "{mismatches:?}");
}

#[test]
fn cex_fst_auto_naming_in_dir() {
    let ts = counter_ts();
    let model = hand_model();
    let bad = Expr::eq(Expr::bv_var("count", 8), Expr::bv(3, 8));
    // Nested directory that does not exist yet: created.
    let dir = tmpdir("autoname").join("nested").join("cex");
    let (path, trace) = ts
        .write_counterexample_fst_in_dir(&dir, "counter.inc", &model, 4, Some(&bad))
        .expect("write auto-named fst");
    // <component>_<contract>_<class>_cycle<cycle>.fst, dots
    // in the contract name sanitized.
    assert_eq!(
        path.file_name().unwrap().to_str().unwrap(),
        "counter_counter_inc_count_limit_cycle3.fst"
    );
    assert_eq!(trace.violation_cycle, Some(3));
    assert_eq!(trace.violation_class(), "count_limit");
    assert_eq!(
        trace.auto_file_name("counter.inc"),
        "counter_counter_inc_count_limit_cycle3.fst"
    );
    assert!(!std::fs::read(&path).expect("fst bytes").is_empty());
    // Differential: replay agrees with the solver model.
    assert!(ts.counterexample_replay_mismatches(&model, &trace).is_empty());

    // Collision: same query again takes _2, never overwrites.
    let before = std::fs::read(&path).expect("fst bytes");
    let (path2, _) = ts
        .write_counterexample_fst_in_dir(&dir, "counter.inc", &model, 4, Some(&bad))
        .expect("write colliding fst");
    assert_eq!(
        path2.file_name().unwrap().to_str().unwrap(),
        "counter_counter_inc_count_limit_cycle3_2.fst"
    );
    assert_eq!(std::fs::read(&path).expect("fst bytes"), before);
}

#[test]
fn cex_fst_batch_multi_contract() {
    // Two contracts failing on the same component, plus a
    // duplicate of the first: three files, distinct names.
    let mut ts = counter_ts();
    let count = Expr::bv_var("count", 8);
    ts.obligations
        .push(("count_parity".into(), Expr::eq(count, Expr::bv(2, 8))));
    let model = hand_model();
    let bad_limit = Expr::eq(Expr::bv_var("count", 8), Expr::bv(3, 8));
    let bad_parity = Expr::eq(Expr::bv_var("count", 8), Expr::bv(2, 8));
    let dir = tmpdir("batch");
    let queries = [
        CexFstQuery {
            contract: "counter.limit",
            model: &model,
            depth: 4,
            bad: Some(&bad_limit),
        },
        CexFstQuery {
            contract: "counter.parity",
            model: &model,
            depth: 4,
            bad: Some(&bad_parity),
        },
        CexFstQuery {
            contract: "counter.limit",
            model: &model,
            depth: 4,
            bad: Some(&bad_limit),
        },
    ];
    let out = ts
        .write_counterexamples_fst_in_dir(&dir, &queries)
        .expect("write batch");
    let names: Vec<&str> = out
        .iter()
        .map(|(p, _)| p.file_name().unwrap().to_str().unwrap())
        .collect();
    // Class segment lists every class violated at the first
    // violating cycle: at cycle 2 only count_parity fires;
    // at cycle 3 only count_limit.
    assert_eq!(
        names,
        [
            "counter_counter_limit_count_limit_cycle3.fst",
            "counter_counter_parity_count_parity_cycle2.fst",
            "counter_counter_limit_count_limit_cycle3_2.fst",
        ]
    );
    for (path, trace) in &out {
        assert!(path.exists(), "{path:?}");
        assert!(!std::fs::read(path).expect("fst bytes").is_empty());
        assert!(ts.counterexample_replay_mismatches(&model, trace).is_empty());
    }
    assert_eq!(out[0].1.violation_cycle, Some(3));
    assert_eq!(out[1].1.violation_cycle, Some(2));
}

#[test]
fn cex_fst_auto_name_no_violation_and_sanitize() {
    // Replay that never fires still names deterministically;
    // hostile contract characters sanitize to underscores.
    let ts = counter_ts();
    let mut model = BTreeMap::new();
    model.insert("inc@0".into(), 0u128);
    let dir = tmpdir("noviol");
    let (path, trace) = ts
        .write_counterexample_fst_in_dir(&dir, "weird/name: x", &model, 2, None)
        .expect("write fst");
    assert_eq!(trace.violation_cycle, None);
    assert_eq!(
        path.file_name().unwrap().to_str().unwrap(),
        "counter_weird_name__x_no_violation_cycle_none.fst"
    );
}
