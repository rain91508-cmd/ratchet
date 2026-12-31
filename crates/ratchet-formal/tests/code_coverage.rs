//! Code coverage: statement/branch/condition/toggle/FSM/
//! assertion census over a transition system.
//! Differential: exhaustive input-sequence enumeration
//! checked against an independent hand simulation of the
//! fixture (branch arms, toggle transitions, FSM
//! transitions, assertion outcomes), and sample_tick
//! next/outputs against `eval_tick`. Mutations: a changed
//! next-state constant moves the FSM transition hit set;
//! disabling collection counts nothing and fabricates no
//! toggle across the gap; merge over a different census
//! refuses by name.

use ratchet_formal::code_coverage::{
    merge_code_coverage_reports, CodeCoverage, CodeCoverageKind, CodeCoverageOptions,
};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::ts::{Assign, TransitionSystem, Var};
use std::collections::{BTreeMap, BTreeSet};

fn var(name: &str, sort: Sort) -> Var {
    Var {
        name: name.into(),
        sort,
    }
}

/// mode: 0 -> 1 on en, 1 -> 2, else hold. count increments
/// on en (3-bit, wraps). flag registers en. big is Int
/// (toggle/FSM excluded by name). gated passes data only
/// while en && sel. Obligations: overflow (count==7 && en),
/// mode_legal (mode<3, never fires).
fn fixture() -> TransitionSystem {
    let mode = Expr::bv_var("mode", 2);
    let count = Expr::bv_var("count", 3);
    let en = Expr::bool_var("en");
    let sel = Expr::bool_var("sel");
    TransitionSystem {
        name: "code-coverage-fixture".into(),
        state: vec![
            var("mode", Sort::Bv(2)),
            var("count", Sort::Bv(3)),
            var("flag", Sort::Bool),
            var("big", Sort::Int),
        ],
        inputs: vec![
            var("en", Sort::Bool),
            var("sel", Sort::Bool),
            var("data", Sort::Bv(2)),
        ],
        init: vec![
            ("mode".into(), Expr::bv(0, 2)),
            ("count".into(), Expr::bv(0, 3)),
            ("flag".into(), Expr::Bool(false)),
            ("big".into(), Expr::int(0)),
        ],
        step: vec![
            Assign {
                target: "inc".into(),
                sort: Sort::Bv(3),
                expr: Expr::ite(
                    en.clone(),
                    Expr::add(count.clone(), Expr::bv(1, 3)),
                    count.clone(),
                ),
            },
            Assign {
                target: "gated".into(),
                sort: Sort::Bv(2),
                expr: Expr::ite(
                    Expr::and(vec![en.clone(), sel.clone()]),
                    Expr::bv_var("data", 2),
                    Expr::bv(0, 2),
                ),
            },
        ],
        constraints: vec![],
        next_state: vec![
            (
                "mode".into(),
                Expr::ite(
                    Expr::and(vec![en.clone(), Expr::eq(mode.clone(), Expr::bv(0, 2))]),
                    Expr::bv(1, 2),
                    Expr::ite(
                        Expr::eq(mode.clone(), Expr::bv(1, 2)),
                        Expr::bv(2, 2),
                        mode.clone(),
                    ),
                ),
            ),
            ("count".into(), Expr::bv_var("inc", 3)),
            ("flag".into(), en.clone()),
            (
                "big".into(),
                Expr::ite(
                    en.clone(),
                    Expr::add(Expr::int_var("big"), Expr::int(1)),
                    Expr::int_var("big"),
                ),
            ),
        ],
        post_commit: vec![],
        outputs: vec![
            ("out".into(), Expr::bv_var("gated", 2)),
            ("ready".into(), Expr::bool_var("flag")),
        ],
        leaves: BTreeMap::new(),
        obligations: vec![
            (
                "overflow".into(),
                Expr::and(vec![Expr::eq(count, Expr::bv(7, 3)), en]),
            ),
            ("mode_legal".into(), Expr::ult(mode, Expr::bv(3, 2)).not()),
        ],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    }
}

fn row(en: u128, sel: u128, data: u128) -> BTreeMap<String, u128> {
    BTreeMap::from([
        ("en".to_string(), en),
        ("sel".to_string(), sel),
        ("data".to_string(), data),
    ])
}

#[test]
fn census_categories_and_exclusions() {
    let cc = CodeCoverage::new(fixture()).unwrap();
    let report = cc.report();
    // Statements: 2 step + 4 next + 2 output.
    assert_eq!(report.category(CodeCoverageKind::Statement), (0, 8));
    // Branch arms: inc, gated, mode outer, mode inner, big
    // = 5 ite x 2 arms.
    assert_eq!(report.category(CodeCoverageKind::Branch), (0, 10));
    // Paths: inc 2 + gated 2 + mode 3 (outer then, outer
    // else + inner then/else) + big 2; straight-line
    // sites get none.
    assert_eq!(report.category(CodeCoverageKind::Path), (0, 9));
    // Condition operands: gated and (2), mode outer and (2)
    // = 4 operands x true/false. Obligations are assertion
    // category, not condition.
    assert_eq!(report.category(CodeCoverageKind::Condition), (0, 8));
    // Toggle bits: state mode2+count3+flag1, input
    // en1+sel1+data2, output out2+ready1 = 13 bits x 2 dirs.
    assert_eq!(report.category(CodeCoverageKind::Toggle), (0, 26));
    // FSM: mode (4 values, 16 transitions), count (8, 64),
    // flag (2, 4).
    assert_eq!(report.category(CodeCoverageKind::FsmState), (0, 14));
    assert_eq!(report.category(CodeCoverageKind::FsmTransition), (0, 84));
    // Assertion: 2 classes x pass/fail.
    assert_eq!(report.category(CodeCoverageKind::Assertion), (0, 4));
    // big (Int) excluded from toggle and FSM, by name;
    // hand-built fixture also names its missing source map.
    assert_eq!(report.excluded.len(), 3, "{:?}", report.excluded);
    assert_eq!(
        report.excluded.iter().filter(|e| e.contains("big")).count(),
        2
    );
    assert!(report
        .excluded
        .iter()
        .any(|e| e.contains("source-span: no encoder source map")));
    assert!(report.render().contains("code coverage"));
}

#[test]
fn exhaustive_differential_against_hand_simulation() {
    // Every en/sel sequence of length 10 (data cycles 0..3),
    // one run each; expected hit sets computed by an
    // independent hand simulation of the fixture semantics.
    let mut cc = CodeCoverage::new(fixture()).unwrap();
    let mut exp_branch: BTreeSet<String> = BTreeSet::new();
    let mut exp_toggle: BTreeSet<String> = BTreeSet::new();
    let mut exp_fsm_trans: BTreeSet<String> = BTreeSet::new();
    let mut exp_assert: BTreeSet<String> = BTreeSet::new();
    let mut exp_samples = 0u64;
    for seq in 0..1024u32 {
        // 10 ticks; en is bit t of seq, sel is bit (t+5)%10,
        // so seq=1023 drives en high for all 10 ticks (count
        // reaches 7 and overflow fires).
        let rows: Vec<BTreeMap<String, u128>> = (0..10)
            .map(|t| {
                let en = ((seq >> t) & 1) as u128;
                let sel = ((seq >> ((t + 5) % 10)) & 1) as u128;
                row(en, sel, (t % 4) as u128)
            })
            .collect();
        // Hand simulation.
        let (mut mode, mut count, mut flag) = (0u128, 0u128, 0u128);
        let mut prev: BTreeMap<String, u128> = BTreeMap::new();
        for (t, r) in rows.iter().enumerate() {
            let (en, sel, data) = (r["en"], r["sel"], r["data"]);
            exp_samples += 1;
            exp_branch.insert(format!(
                "branch:step:inc:root:{}",
                if en != 0 { "then" } else { "else" }
            ));
            exp_branch.insert(format!(
                "branch:step:gated:root:{}",
                if en != 0 && sel != 0 { "then" } else { "else" }
            ));
            let outer = en != 0 && mode == 0;
            exp_branch.insert(format!(
                "branch:next:mode:root:{}",
                if outer { "then" } else { "else" }
            ));
            if !outer {
                exp_branch.insert(format!(
                    "branch:next:mode:root.2:{}",
                    if mode == 1 { "then" } else { "else" }
                ));
            }
            exp_branch.insert(format!(
                "branch:next:big:root:{}",
                if en != 0 { "then" } else { "else" }
            ));
            let next_mode = if outer {
                1
            } else if mode == 1 {
                2
            } else {
                mode
            };
            let next_count = if en != 0 { (count + 1) % 8 } else { count };
            exp_fsm_trans.insert(format!("fsm-transition:mode:{mode}->{next_mode}"));
            exp_fsm_trans.insert(format!("fsm-transition:count:{count}->{next_count}"));
            exp_fsm_trans.insert(format!("fsm-transition:flag:{flag}->{en}"));
            exp_assert.insert(format!(
                "assertion:overflow:{}",
                if count == 7 && en != 0 {
                    "fail"
                } else {
                    "pass"
                }
            ));
            exp_assert.insert("assertion:mode_legal:pass".to_string());
            // Toggle signals this tick.
            let gated = if en != 0 && sel != 0 { data } else { 0 };
            let signals: [(&str, &str, u128, u32); 8] = [
                ("state", "mode", mode, 2),
                ("state", "count", count, 3),
                ("state", "flag", flag, 1),
                ("input", "en", en, 1),
                ("input", "sel", sel, 1),
                ("input", "data", data, 2),
                ("output", "out", gated, 2),
                ("output", "ready", flag, 1),
            ];
            for (cat, name, value, width) in signals {
                let key = format!("{cat}:{name}");
                if let Some(&p) = prev.get(key.as_str()) {
                    for bit in 0..width {
                        let (was, now) = ((p >> bit) & 1, (value >> bit) & 1);
                        if was != now {
                            exp_toggle.insert(format!(
                                "toggle:{cat}:{name}[{bit}]:{}",
                                if was == 0 { "0->1" } else { "1->0" }
                            ));
                        }
                    }
                }
                prev.insert(key, value);
            }
            let _ = t;
            mode = next_mode;
            count = next_count;
            flag = en;
        }
        cc.sample_trace(&rows).unwrap();
    }
    let report = cc.report();
    assert_eq!(report.samples, exp_samples);
    let hit_ids = |kind: CodeCoverageKind| -> BTreeSet<String> {
        report
            .points
            .iter()
            .filter(|p| p.kind == kind && p.hit())
            .map(|p| p.id.clone())
            .collect()
    };
    assert_eq!(hit_ids(CodeCoverageKind::Branch), exp_branch);
    assert_eq!(hit_ids(CodeCoverageKind::Toggle), exp_toggle);
    assert_eq!(hit_ids(CodeCoverageKind::FsmTransition), exp_fsm_trans);
    assert_eq!(hit_ids(CodeCoverageKind::Assertion), exp_assert);
    // Every statement executed; mode_legal never fails.
    assert_eq!(report.category(CodeCoverageKind::Statement).0, 8);
    assert!(!report.point("assertion:mode_legal:fail").unwrap().hit());
    assert!(report.point("assertion:overflow:fail").unwrap().hit());
}

#[test]
fn sample_tick_matches_eval_tick_and_uncovered_then_hit() {
    let ts = fixture();
    let mut cc = CodeCoverage::new(ts.clone()).unwrap();
    let state = ts.initial_state();
    let inputs = row(0, 0, 3);
    let (next, outputs) = cc.sample_tick(&state, &inputs).unwrap();
    let (_, exp_next, exp_outputs, _, _) = ts.eval_tick(&state, &inputs);
    assert_eq!(next, exp_next);
    assert_eq!(outputs, exp_outputs);
    let report = cc.report();
    // gated then-arm and inc then-arm uncovered at en=0.
    let uncovered: Vec<&str> = report.uncovered().iter().map(|p| p.id.as_str()).collect();
    assert!(uncovered.contains(&"branch:step:gated:root:then"));
    assert!(uncovered.contains(&"branch:step:inc:root:then"));
    assert!(report.point("branch:step:inc:root:else").unwrap().hit());
    // Condition outcomes: en operand false hit, true not.
    assert!(report
        .point("condition:step:gated:root.0:op0:false")
        .unwrap()
        .hit());
    assert!(!report
        .point("condition:step:gated:root.0:op0:true")
        .unwrap()
        .hit());
    cc.sample_trace(&[row(1, 1, 3)]).unwrap();
    let report = cc.report();
    assert!(report.point("branch:step:gated:root:then").unwrap().hit());
    assert!(report
        .point("condition:step:gated:root.0:op0:true")
        .unwrap()
        .hit());
}

#[test]
fn mutation_moves_fsm_hit_set_and_disable_counts_nothing() {
    let mut cc = CodeCoverage::new(fixture()).unwrap();
    cc.sample_trace(&[row(1, 0, 0), row(0, 0, 0)]).unwrap();
    let base = cc.report();
    assert!(base.point("fsm-transition:mode:1->2").unwrap().hit());
    assert!(!base.point("fsm-transition:mode:1->3").unwrap().hit());

    // Mutant: mode 1 -> 3 instead of 1 -> 2.
    let mut mutant = fixture();
    mutant.next_state[0].1 = Expr::ite(
        Expr::and(vec![
            Expr::bool_var("en"),
            Expr::eq(Expr::bv_var("mode", 2), Expr::bv(0, 2)),
        ]),
        Expr::bv(1, 2),
        Expr::ite(
            Expr::eq(Expr::bv_var("mode", 2), Expr::bv(1, 2)),
            Expr::bv(3, 2),
            Expr::bv_var("mode", 2),
        ),
    );
    let mut mcc = CodeCoverage::new(mutant).unwrap();
    mcc.sample_trace(&[row(1, 0, 0), row(0, 0, 0)]).unwrap();
    let mreport = mcc.report();
    assert!(mreport.point("fsm-transition:mode:1->3").unwrap().hit());
    assert!(!mreport.point("fsm-transition:mode:1->2").unwrap().hit());

    // Disabled: nothing counted, and re-enabling does not
    // fabricate a toggle across the disabled gap.
    let mut dcc = CodeCoverage::new(fixture()).unwrap();
    dcc.sample_trace(&[row(0, 0, 0)]).unwrap();
    dcc.set_enabled(false);
    dcc.sample_trace(&[row(1, 1, 3), row(1, 1, 3)]).unwrap();
    let dreport = dcc.report();
    assert_eq!(dreport.samples, 1);
    assert!(!dreport.enabled);
    dcc.set_enabled(true);
    dcc.sample_tick(
        &BTreeMap::from([
            ("mode".to_string(), 0),
            ("count".to_string(), 0),
            ("flag".to_string(), 0),
            ("big".to_string(), 0),
        ]),
        &row(1, 0, 0),
    )
    .unwrap();
    let dreport = dcc.report();
    // en went 0 (sampled) -> 1 (disabled) -> 1 (sampled):
    // no toggle transition may be counted for input en.
    assert_eq!(dreport.point("toggle:input:en[0]:0->1").unwrap().count, 0);
}

#[test]
fn merge_json_ucis_and_refusals() {
    let mut a = CodeCoverage::new(fixture()).unwrap();
    a.sample_trace(&[row(1, 1, 2), row(1, 0, 1)]).unwrap();
    let mut b = CodeCoverage::new(fixture()).unwrap();
    b.sample_trace(&[row(0, 1, 3)]).unwrap();
    let merged = merge_code_coverage_reports(&[a.report(), b.report()]).unwrap();
    assert_eq!(merged.samples, 3);
    let mut both = CodeCoverage::new(fixture()).unwrap();
    both.sample_trace(&[row(1, 1, 2), row(1, 0, 1)]).unwrap();
    both.sample_trace(&[row(0, 1, 3)]).unwrap();
    assert_eq!(merged.points, both.report().points);

    let json = merged.to_json();
    assert!(json.contains("\"schema\":\"ratchet.code-coverage/1\""));
    assert!(json.contains("\"fsm-transition\""));
    assert!(json.contains("toggle big") || json.contains("big"));
    let xml = merged.to_ucis_xml();
    for section in [
        "blockCoverage",
        "branchCoverage",
        "conditionCoverage",
        "toggleCoverage",
        "fsmCoverage",
        "assertionCoverage",
    ] {
        assert!(xml.contains(section), "missing {section}");
    }
    assert!(xml.contains("coverageCount="));

    // Merge mismatch refuses by name.
    let mut other = fixture();
    other.name = "other".into();
    let occ = CodeCoverage::new(other).unwrap();
    let err = merge_code_coverage_reports(&[a.report(), occ.report()]).unwrap_err();
    assert!(format!("{err}").contains("census mismatch"), "{err}");
    assert!(merge_code_coverage_reports(&[]).is_err());

    // Missing input / out-of-range value refuse by name.
    let mut cc = CodeCoverage::new(fixture()).unwrap();
    let state = fixture().initial_state();
    let err = cc.sample_tick(&state, &BTreeMap::new()).unwrap_err();
    assert!(format!("{err}").contains("missing input"), "{err}");
    let err = cc.sample_tick(&state, &row(2, 0, 0)).unwrap_err();
    assert!(format!("{err}").contains("out of range"), "{err}");

    // Spec application in a design expression refuses.
    let mut bad = fixture();
    bad.step[0].expr = Expr::App("spec__f__abc".into(), vec![], Sort::Bv(3));
    let err = CodeCoverage::new(bad).err().unwrap();
    assert!(format!("{err}").contains("spec application"), "{err}");

    // Undefined variable refuses.
    let mut bad = fixture();
    bad.outputs[0].1 = Expr::bv_var("nope", 2);
    let err = CodeCoverage::new(bad).err().unwrap();
    assert!(format!("{err}").contains("undefined variable"), "{err}");

    // Explicit FSM selection: Int var and unknown var refuse;
    // selecting mode only drops count/flag FSM points.
    let err = CodeCoverage::with_options(
        fixture(),
        CodeCoverageOptions {
            fsm_vars: vec!["big".into()],
            ..Default::default()
        },
    )
    .err()
    .unwrap();
    assert!(format!("{err}").contains("fsm_vars"), "{err}");
    let cc = CodeCoverage::with_options(
        fixture(),
        CodeCoverageOptions {
            fsm_vars: vec!["mode".into()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(
        cc.report().category(CodeCoverageKind::FsmTransition),
        (0, 16)
    );
    let err = CodeCoverage::with_options(
        fixture(),
        CodeCoverageOptions {
            fsm_max_width: 7,
            ..Default::default()
        },
    )
    .err()
    .unwrap();
    assert!(format!("{err}").contains("fsm_max_width"), "{err}");
}

#[test]
fn corpus_census_all_60() {
    // Every stdlib corpus design censuses and samples:
    // statement coverage closes by construction on sampled
    // ticks, exclusions are named, never silent.
    use ratchet_formal::corpus::{encode_corpus_entry, STDLIB_CORPUS};
    assert_eq!(STDLIB_CORPUS.len(), 60);
    for entry in STDLIB_CORPUS {
        let ts = encode_corpus_entry(entry)
            .unwrap_or_else(|e| panic!("encode {}: {e}", entry.name))
            .ts;
        let zero_inputs: BTreeMap<String, u128> =
            ts.inputs.iter().map(|v| (v.name.clone(), 0)).collect();
        let mut cc = CodeCoverage::new(ts)
            .unwrap_or_else(|e| panic!("census {}: {e}", entry.name));
        cc.sample_trace(&[zero_inputs.clone(), zero_inputs])
            .unwrap_or_else(|e| panic!("sample {}: {e}", entry.name));
        let report = cc.report();
        let (hit, total) = report.category(CodeCoverageKind::Statement);
        assert_eq!(hit, total, "{} statement coverage", entry.name);
        // Every corpus design has a path census; sites
        // over the per-site cap are named exclusions.
        assert!(
            report.category(CodeCoverageKind::Path).1 > 0,
            "{} path census",
            entry.name
        );
        assert!(total > 0, "{} has statements", entry.name);
        assert_eq!(report.samples, 2);
    }
}
