//! SVA statement forms (2026-12-27 syntax audit):
//! `restrict property`, `cover sequence`, immediate and
//! deferred (`#0`/`final`) assertions, action blocks
//! (statement lists with format arguments and
//! if/case guards), `expect`.
//! Differential gates: sva! surface kind/form/action,
//! evaluator action events at exact deciding cycles with
//! mutation controls (restrict vs assert, expect single
//! attempt vs per-cycle assert, cover-sequence match end,
//! disable-aborted attempt executes no action), named
//! refusals, monitor vs native SVA under Verilator
//! (expect is Verilator-unsupported, checked 5.055, and
//! deferred pass+else is Verilator-unparseable, checked:
//! those native texts are for external tools, evaluator
//! and monitor are exact here). Tool absence is
//! skip-with-lines (failure under
//! RATCHET_FORMAL_REQUIRE_TOOLS=1).

use ratchet_formal::prop::{ActionOutcome, ActionSeverity, NamedProp, Prop, PropKind, StmtForm};
use ratchet_formal::smt::Sort;
use ratchet_formal::sv::{
    emit_monitor, emit_native_sva, run_tool, tool_gate, BoundClass, BoundLeaf, Timing,
};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::time::Duration;

fn rows(spec: &[(u128, u128, u128)]) -> Vec<BTreeMap<String, u128>> {
    spec.iter()
        .map(|(a, b, c)| {
            BTreeMap::from([
                ("a".to_string(), *a),
                ("b".to_string(), *b),
                ("c".to_string(), *c),
                ("req".to_string(), *a),
                ("grant".to_string(), *b),
                ("reset".to_string(), *c),
            ])
        })
        .collect()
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

fn binds() -> Vec<BoundLeaf> {
    vec![binding("a"), binding("b"), binding("c")]
}

#[test]
fn stmt_surface_kinds_forms_actions() {
    let props = ratchet::sva! {
        census(req, grant, reset);
        r1: restrict property (@(posedge clk) req |-> ##[1:4] grant);
        cs: cover sequence (@(posedge clk) req ##1 grant) $display("hit");
        ia: assert (req || grant) $info("ok") else $error("bad");
        im: assume (grant || reset);
        ic: cover (grant) begin $display("cov"); end
        d0: assert #0 (req || reset) else $warning("d0");
        df: assert final (grant || reset) $info("df") else $fatal(1, "dff");
        ap: assert property (@(posedge clk) req |-> ##1 grant)
            begin $info("pass"); end else begin $error("fail"); end
        ae: assert property (@(posedge clk) disable iff (reset) req |=> grant)
            else $error;
        ex: expect (@(posedge clk) req ##[1:3] grant) $display("expass") else $error("exfail");
    };
    assert_eq!(props.len(), 10);
    let kinds: Vec<PropKind> = props.iter().map(|p| p.kind).collect();
    assert_eq!(
        kinds,
        vec![
            PropKind::Restrict,
            PropKind::Cover,
            PropKind::Assert,
            PropKind::Assume,
            PropKind::Cover,
            PropKind::Assert,
            PropKind::Assert,
            PropKind::Assert,
            PropKind::Assert,
            PropKind::Expect,
        ]
    );
    let forms: Vec<StmtForm> = props.iter().map(|p| p.form).collect();
    assert_eq!(
        forms,
        vec![
            StmtForm::Property,
            StmtForm::Sequence,
            StmtForm::Immediate,
            StmtForm::Immediate,
            StmtForm::Immediate,
            StmtForm::DeferredZero,
            StmtForm::DeferredFinal,
            StmtForm::Property,
            StmtForm::Property,
            StmtForm::Property,
        ]
    );
    assert!(props[0].action.is_none(), "restrict takes no action");
    let cs = props[1].action.as_ref().unwrap();
    assert_eq!(cs.pass[0].severity, ActionSeverity::Display);
    assert_eq!(cs.pass[0].message.as_deref(), Some("hit"));
    assert!(cs.fail.is_empty());
    let ia = props[2].action.as_ref().unwrap();
    assert_eq!(ia.pass[0].severity, ActionSeverity::Info);
    assert_eq!(ia.fail[0].severity, ActionSeverity::Error);
    let df = props[6].action.as_ref().unwrap();
    assert_eq!(df.fail[0].severity, ActionSeverity::Fatal);
    assert_eq!(df.fail[0].finish, Some(1));
    let ae = props[8].action.as_ref().unwrap();
    assert!(ae.pass.is_empty());
    assert_eq!(ae.fail[0].message, None);
    for p in &props {
        p.validate_form().unwrap();
    }
    println!("statement surface kinds/forms/actions exact");
}

#[test]
fn stmt_evaluator_action_events_and_mutations() {
    // req/grant/reset rows: grant follows req except
    // attempt 3 (req, no grant next).
    let trace = rows(&[
        (1, 0, 0),
        (0, 1, 0),
        (1, 0, 0),
        (1, 1, 0),
        (0, 0, 0),
        (0, 1, 0),
    ]);
    let props = ratchet::sva! {
        census(req, grant, reset);
        ap: assert property (@(posedge clk) req |-> ##1 grant)
            $info("pass") else $error("fail");
        rp: restrict property (@(posedge clk) req |-> ##1 grant);
        cs: cover sequence (@(posedge clk) req ##1 grant) $display("hit");
        ia: assert (req || grant) else $error("iafail");
        ex: expect (@(posedge clk) req ##[1:3] grant)
            $display("expass") else $error("exfail");
    };
    // Assert: attempts 0,2 pass (decide 1,3), attempt 3
    // fails (decides 4); vacuous attempts 1,4,5 pass at
    // the antecedent cycle.
    let events = props[0].action_events(&trace);
    let got: Vec<(usize, usize, ActionOutcome)> = events
        .iter()
        .map(|e| (e.attempt, e.cycle, e.outcome))
        .collect();
    assert_eq!(
        got,
        vec![
            (0, 1, ActionOutcome::Pass),
            (1, 1, ActionOutcome::Pass),
            (2, 3, ActionOutcome::Pass),
            (3, 4, ActionOutcome::Fail),
            (4, 4, ActionOutcome::Pass),
            (5, 5, ActionOutcome::Pass),
        ],
        "assert action events"
    );
    assert_eq!(props[0].first_violation(&trace), Some(3));
    // Restrict mutation control: same property, formal
    // only -- no simulation violation, no actions.
    assert_eq!(props[1].first_violation(&trace), None);
    assert!(props[1].action_events(&trace).is_empty());
    // Cover sequence: hits at match ends 1 and 3
    // (attempts 0 and 2); attempt 3 match never ends.
    let cs: Vec<(usize, usize)> = props[2]
        .action_events(&trace)
        .iter()
        .map(|e| (e.attempt, e.cycle))
        .collect();
    assert_eq!(cs, vec![(0, 1), (2, 3)], "cover sequence match ends");
    assert_eq!(props[2].first_violation(&trace), None);
    // Immediate: fails only cycle 4 (neither req nor
    // grant); pass action absent, fail only.
    let ia: Vec<(usize, usize)> = props[3]
        .action_events(&trace)
        .iter()
        .map(|e| (e.attempt, e.cycle))
        .collect();
    assert_eq!(ia, vec![(4, 4)], "immediate fail cycle");
    assert_eq!(props[3].first_violation(&trace), Some(4));
    // Expect: single attempt at 0, passes at cycle 1
    // even though a later req (attempt 3) is ungranted
    // -- the per-cycle assert above fails there.
    let ex = props[4].action_events(&trace);
    assert_eq!(ex.len(), 1);
    assert_eq!(
        (ex[0].attempt, ex[0].cycle, ex[0].outcome),
        (0, 1, ActionOutcome::Pass)
    );
    assert_eq!(props[4].first_violation(&trace), None);
    // Expect mutation: grant never comes within range.
    let bad = rows(&[(1, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 1, 0)]);
    let ex = props[4].action_events(&bad);
    assert_eq!(ex.len(), 1);
    assert_eq!(ex[0].outcome, ActionOutcome::Fail);
    assert_eq!(props[4].first_violation(&bad), Some(0));
    // Disable-aborted attempt executes no action:
    // reset at the deciding cycle aborts attempt 0.
    let dis = ratchet::sva! {
        census(req, grant, reset);
        da: assert property (@(posedge clk) disable iff (reset) req |-> ##1 grant)
            $info("pass") else $error("fail");
    };
    let aborted = rows(&[(1, 0, 0), (0, 0, 1), (0, 1, 0)]);
    let ev = dis[0].action_events(&aborted);
    assert!(
        ev.iter().all(|e| e.attempt != 0),
        "aborted attempt 0 must execute no action: {ev:?}"
    );
    println!("statement evaluator events + mutations exact");
}

#[test]
fn stmt_action_breadth_events_and_mutations() {
    let props = ratchet::sva! {
        census(req, grant, count);
        ap: assert property (@(posedge clk) req |-> ##1 grant)
            begin
                $display("pass count=%0d req=%b t=%t eq=%0d", count, req, $time, count == 2);
                if (count == 2) $info("two");
                else $warning("notwo %h", count);
                case (count)
                    1: $display("one");
                    2, 3: $display("small");
                    2: $display("overlap");
                    default: $display("big");
                endcase
            end
            else begin
                $error("fail count=%0d", count);
                $write("tail");
            end
        ia: assert (req)
            begin
                $display("ia count=%0d", count);
                if (count == 1) $info("ia-one");
                else $info("ia-notone");
            end
            else begin
                $warning("ia-fail %0d", count);
                $display("ia-tail");
            end
        cv: cover (req) $displayh(count);
        fin: assert (req) $info("fin-pass")
            else begin
                $error("fin-fail");
                $finish(1);
                $display("unreachable");
            end
    };
    // Surface: statement lists, format args, guards.
    let ap = props[0].action.as_ref().unwrap();
    assert_eq!(ap.pass.len(), 7, "display + if/else + case items");
    assert_eq!(ap.fail.len(), 2);
    assert_eq!(ap.pass[0].args.len(), 4);
    assert!(ap.pass[1].guard.is_some() && ap.pass[2].guard.is_some());
    for p in &props {
        p.validate_form().unwrap();
    }
    let trace: Vec<BTreeMap<String, u128>> = [(1, 0, 1), (0, 1, 2), (1, 0, 3), (0, 0, 4)]
        .iter()
        .map(|(req, grant, count)| {
            BTreeMap::from([
                ("req".to_string(), *req),
                ("grant".to_string(), *grant),
                ("count".to_string(), *count),
            ])
        })
        .collect();
    // Immediate: exact rendered sequence. Cycle 0 pass
    // count=1/one, cycle 1 fail count=2 + tail,
    // cycle 2 pass count=3/notone, cycle 3 fail + tail.
    let ia: Vec<Option<String>> = props[1]
        .action_events(&trace)
        .iter()
        .map(|e| e.rendered.clone())
        .collect();
    assert_eq!(
        ia,
        vec![
            Some("ia count=1".into()),
            Some("ia-one".into()),
            Some("ia-fail 2".into()),
            Some("ia-tail".into()),
            Some("ia count=3".into()),
            Some("ia-notone".into()),
            Some("ia-fail 4".into()),
            Some("ia-tail".into()),
        ],
        "immediate action breadth rendered"
    );
    // Cover $displayh: hex of count at req cycles.
    let cv: Vec<Option<String>> = props[2]
        .action_events(&trace)
        .iter()
        .map(|e| e.rendered.clone())
        .collect();
    assert_eq!(cv, vec![Some("1".into()), Some("3".into())]);
    // Concurrent pass at deciding cycle 1 renders the
    // deciding-cycle count/req/time, if and case pick
    // exactly one branch (first-match: no "overlap").
    let ap_events = props[0].action_events(&trace);
    let at1: Vec<Option<String>> = ap_events
        .iter()
        .filter(|e| e.attempt == 0)
        .map(|e| e.rendered.clone())
        .collect();
    assert_eq!(
        at1,
        vec![
            Some("pass count=2 req=0 t=1 eq=1".into()),
            Some("two".into()),
            Some("small".into()),
        ],
        "concurrent action breadth at deciding cycle"
    );
    // Fail attempt 2 decides cycle 3: error + write.
    let fail: Vec<Option<String>> = ap_events
        .iter()
        .filter(|e| e.outcome == ActionOutcome::Fail)
        .map(|e| e.rendered.clone())
        .collect();
    assert_eq!(fail, vec![Some("fail count=4".into()), Some("tail".into())]);
    // $finish ends the event stream: no unreachable
    // statement, no later attempts.
    let fin = props[3].action_events(&trace);
    let fin_rendered: Vec<Option<String>> = fin.iter().map(|e| e.rendered.clone()).collect();
    assert_eq!(
        fin_rendered,
        vec![Some("fin-pass".into()), Some("fin-fail".into()), None,],
        "finish truncates action events: {fin:?}"
    );
    assert_eq!(fin.last().unwrap().stmt.severity, ActionSeverity::Finish);
    println!("action breadth events/render/guards exact");
}

#[test]
fn stmt_named_refusals() {
    fn expand(src: &str) -> Result<String, String> {
        let ts: proc_macro2::TokenStream = src.parse().expect("tokenizes");
        ratchet_derive::expand_sva(ts)
            .map(|out| out.to_string())
            .map_err(|e| e.to_string())
    }
    let census = "census(req, grant, reset, count); ";
    let cases: &[(&str, &str)] = &[
        ("assert (req ##1 grant);", "temporal ## delay in immediate"),
        (
            "assert (req |-> grant);",
            "temporal |-> implication in immediate",
        ),
        ("cover (req[*2]);", "temporal [*n] repetition in immediate"),
        (
            "assert (s_eventually grant);",
            "temporal `s_eventually` in immediate",
        ),
        (
            "sequence hs; req ##1 grant; endsequence assert (hs);",
            "sequence `hs` in immediate",
        ),
        ("assert #1 (req);", "deferred assert #1"),
        ("restrict (req);", "immediate restrict"),
        (
            "restrict property (@(posedge clk) req) $error(\"x\");",
            "restrict property action block",
        ),
        (
            "cover property (@(posedge clk) req) $display(\"h\") else $error(\"x\");",
            "cover action block else",
        ),
        (
            "cover sequence (@(posedge clk) req |-> grant);",
            "cover sequence operand is a property form",
        ),
        (
            "cover sequence (@(posedge clk) disable iff (reset) req);",
            "disable iff in cover sequence",
        ),
        ("assert sequence (@(posedge clk) req);", "assert sequence"),
        ("expect (req) $display(\"x\");", "omitted clocking"),
        (
            "assert property (@(posedge clk) req) count = 1;",
            "action block statement",
        ),
        (
            "assert property (@(posedge clk) req) else $monitor(\"x\");",
            "continuous $monitor",
        ),
        (
            "assert property (@(posedge clk) req) else while (req) $info(\"x\");",
            "while loop",
        ),
        (
            "assert property (@(posedge clk) req) else $error(\"%m\");",
            "format conversion `%m`",
        ),
        (
            "assert property (@(posedge clk) req) else $error(\"%0d %0d\", count);",
            "format string takes 2",
        ),
        (
            "assert property (@(posedge clk) req) else $finish(1, \"x\");",
            "$finish message/format",
        ),
        (
            "assert #0 (req) begin $info(\"a\"); $info(\"b\"); end",
            "deferred immediate action block with multiple",
        ),
        (
            "assert property (@(posedge clk) req) else $fatal(3, \"x\");",
            "$fatal finish number",
        ),
    ];
    for (src, needle) in cases {
        let e = expand(&format!("{census}{src}"))
            .err()
            .unwrap_or_else(|| panic!("{src} must refuse"));
        assert!(e.contains(needle), "{src}: {e} lacks {needle}");
        assert!(e.contains("refused") || e.contains("refusal"), "{src}: {e}");
    }
    // Programmatic validate_form refusals.
    let bad = NamedProp {
        kind: PropKind::Cover,
        form: StmtForm::Property,
        name: None,
        prop: Prop::leaf("a"),
        action: Some(ratchet_formal::prop::ActionBlock {
            pass: Vec::new(),
            fail: vec![ratchet_formal::prop::ActionStmt::new(
                ActionSeverity::Error,
                None,
            )],
        }),
    };
    assert!(bad
        .validate_form()
        .unwrap_err()
        .contains("pass statement only"));
    let temporal_imm = NamedProp {
        kind: PropKind::Assert,
        form: StmtForm::Immediate,
        name: None,
        prop: Prop::Delay(1, Box::new(Prop::leaf("a"))),
        action: None,
    };
    assert!(temporal_imm
        .validate_form()
        .unwrap_err()
        .contains("temporal"));
    println!("statement named refusals exact ({} cases)", cases.len());
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("ratchet-stmt-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn stmt_monitor_native_differential() {
    // Cases over leaves a/b/c, rows per cycle.
    let props = ratchet::sva! {
        census(a, b, c);
        ap: assert property (@(posedge clk) a |-> ##1 b)
            $info("userpass") else $warning("userfail");
        cs: cover sequence (@(posedge clk) a ##1 b) $display("userhit");
        ia: assert (a || b) $info("iapass") else $warning("iafail");
        d0: assert #0 (a || b) else $warning("d0fail");
        rp: restrict property (@(posedge clk) a |-> ##1 b);
        ex: expect (@(posedge clk) a ##[1:3] b)
            $display("expass") else $warning("exfail");
    };
    let binds = binds();
    // Native texts spell the statement forms.
    let texts: Vec<String> = props
        .iter()
        .map(|p| {
            emit_native_sva(&format!("chk_{}", p.name.as_deref().unwrap()), p, &binds)
            .unwrap()
            .sv
        })
        .collect();
    assert!(
        texts[0].contains("assert property") && texts[0].contains("$info(\"userpass\")"),
        "{}",
        texts[0]
    );
    assert!(texts[1].contains("cover sequence"), "{}", texts[1]);
    assert!(texts[2].contains("ia: assert ("), "{}", texts[2]);
    assert!(texts[3].contains("assert #0 ("), "{}", texts[3]);
    assert!(texts[4].contains("restrict property"), "{}", texts[4]);
    assert!(texts[5].contains("expect (@(posedge clk)"), "{}", texts[5]);
    // Monitor forms: expect bad/hit gated to deciding
    // cycle; restrict assumes under the formal define.
    let mon_ex = emit_monitor("mon_ex", &props[5], &binds).unwrap();
    assert!(mon_ex.sv.contains("cycle_count == 32'd3"), "{}", mon_ex.sv);
    let mon_rp = emit_monitor("mon_rp", &props[4], &binds).unwrap();
    assert!(mon_rp.sv.contains("assume (!bad)"), "{}", mon_rp.sv);

    let Some(verilator) = tool_gate(
        "stmt_monitor_native_differential",
        "RATCHET_FORMAL_VERILATOR",
        "verilator",
    ) else {
        return;
    };
    // Design: monitors for all, native checkers except
    // expect (Verilator-unsupported, checked).
    let mut design = String::new();
    for (i, p) in props.iter().enumerate() {
        design.push_str(&emit_monitor(&format!("mon{i}"), p, &binds).unwrap().sv);
        if p.kind != PropKind::Expect {
            design.push_str(&texts[i]);
        }
    }
    // Rows (a,b,c): attempt0 a->b ok, attempt2 a->b
    // fails (b=0 at 3), immediate fails cycle 4.
    let trace: [(u128, u128, u128); 6] = [
        (1, 0, 0),
        (0, 1, 0),
        (1, 0, 0),
        (1, 0, 0),
        (0, 0, 0),
        (0, 1, 0),
    ];
    let mut tb = String::from("module tb;\n    logic clk = 0, rst = 1, a = 0, b = 0, c = 0;\n");
    for i in 0..props.len() {
        tb.push_str(&format!("    logic bad{i}, hit{i}, valid{i};\n"));
        let mut leaves = BTreeSet::new();
        props[i].prop.leaves(&mut leaves);
        let conns: Vec<String> = leaves.iter().map(|l| format!(".in_{l}({l})")).collect();
        let conns = conns.join(", ");
        tb.push_str(&format!(
            "    mon{i} u_mon{i} (.clk(clk), .rst(rst), {conns}, .bad(bad{i}), .hit(hit{i}), .attempt_valid(valid{i}));\n"
        ));
        if props[i].kind != PropKind::Expect {
            let name = props[i].name.as_deref().unwrap();
            tb.push_str(&format!(
                "    chk_{name} u_chk{i} (.clk(clk), .rst(rst), {conns});\n"
            ));
        }
    }
    tb.push_str("    initial begin\n        #2 clk = 1; #5 clk = 0; rst = 0;\n");
    for (cyc, (a, b, c)) in trace.iter().enumerate() {
        tb.push_str(&format!("        a = {a}; b = {b}; c = {c};\n"));
        for i in 0..props.len() {
            tb.push_str(&format!(
                "        #0 $display(\"MON {i} {cyc} bad=%0d hit=%0d valid=%0d\", bad{i}, hit{i}, valid{i});\n"
            ));
        }
        tb.push_str("        #4; #1 clk = 1; #5 clk = 0;\n");
    }
    tb.push_str("        $finish;\n    end\nendmodule\n");
    let dir = temp_dir("diff");
    std::fs::write(dir.join("design.sv"), &design).unwrap();
    std::fs::write(dir.join("tb.sv"), &tb).unwrap();
    let build = run_tool(
        &verilator,
        &[
            "--binary",
            "--assert",
            "--coverage",
            "-Wno-fatal",
            "-DRATCHET_NATIVE_SVA_REPORT",
            "-DRATCHET_MONITOR_ACTION",
            "-j",
            "2",
            "--top-module",
            "tb",
            "-Mdir",
            "obj",
            "design.sv",
            "tb.sv",
        ],
        &dir,
        Duration::from_secs(300),
    );
    assert!(
        build.success,
        "verilator build failed:\n{}\n{}",
        build.stdout, build.stderr
    );
    let run = run_tool(&dir.join("obj/Vtb"), &[], &dir, Duration::from_secs(60));
    assert!(
        run.success,
        "verilator run failed:\n{}\n{}",
        run.stdout, run.stderr
    );
    let stdout = format!("{}\n{}", run.stdout, run.stderr);

    // Monitor bad/hit deciding cycles per case.
    let mut mon_bad: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); props.len()];
    let mut mon_hit: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); props.len()];
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("MON ") {
            let parts: Vec<&str> = rest.split_whitespace().collect();
            let i: usize = parts[0].parse().unwrap();
            let cyc: usize = parts[1].parse().unwrap();
            let get = |k: &str| {
                parts
                    .iter()
                    .find_map(|p| p.strip_prefix(k))
                    .map(|v| v == "1")
                    .unwrap_or(false)
            };
            if get("valid=") && get("bad=") {
                mon_bad[i].insert(cyc);
            }
            if get("valid=") && get("hit=") {
                mon_hit[i].insert(cyc);
            }
        }
    }
    // Evaluator expectations: ap fails deciding cycle 3
    // (attempt 2) and 4 (attempt 3, b=0 at 4); cs hits
    // 1; ia/d0 bad cycle 4; rp monitor bad = ap bad
    // (formal assume), native restrict silent; ex hit
    // gated to deciding cycle 3 window end? Expect
    // attempt 0 match ends cycle 1, monitor hit gates
    // to cycle_count == window (3) with hit_expr the
    // decided-true formula at window end.
    assert_eq!(mon_bad[0], BTreeSet::from([3, 4]), "ap monitor bad");
    assert_eq!(mon_hit[1], BTreeSet::from([1]), "cs monitor hit");
    assert_eq!(mon_bad[2], BTreeSet::from([4]), "ia monitor bad");
    assert_eq!(mon_bad[3], BTreeSet::from([4]), "d0 monitor bad");
    assert_eq!(mon_bad[4], mon_bad[0], "rp monitor bad = ap");
    assert!(
        mon_bad[5].is_empty(),
        "ex monitor bad gated: {:?}",
        mon_bad[5]
    );
    assert_eq!(mon_hit[5], BTreeSet::from([3]), "ex monitor hit gated");

    // Native report cycles match monitor for ap/cs/ia.
    let report = |tag: &str, label: &str| -> BTreeSet<usize> {
        stdout
            .lines()
            .filter_map(|l| l.strip_prefix(&format!("RATCHET_SVA_{tag} {label} cyc=")))
            .map(|v| v.trim().parse().unwrap())
            .collect()
    };
    assert_eq!(report("FAIL", "ap"), mon_bad[0], "ap native fail = monitor");
    assert_eq!(report("HIT", "cs"), mon_hit[1], "cs native hit = monitor");
    assert_eq!(report("FAIL", "ia"), mon_bad[2], "ia native fail = monitor");
    assert!(report("FAIL", "rp").is_empty(), "restrict native silent");
    // User action messages executed.
    for msg in [
        "userpass", "userfail", "userhit", "iapass", "iafail", "d0fail",
    ] {
        assert!(
            stdout.contains(msg),
            "action message {msg} missing:\n{stdout}"
        );
    }
    println!("statement monitor/native differential exact");
}

#[test]
fn stmt_action_breadth_monitor_native_differential() {
    // Action-only leaf `count` (not in the property)
    // must bind and render at the deciding cycle on
    // both monitor and native routes. Immediate form
    // decides at the attempt cycle on both routes.
    let props = ratchet::sva! {
        census(a, b, count);
        ia: assert (a)
            begin
                $display("ACT pass count=%0d", count);
                if (count == 1) $display("ACT one");
                else $display("ACT notone");
            end
            else begin
                $warning("ACT fail count=%0d", count);
                $display("ACT tail");
            end
    };
    let mut count_bind = binding("count");
    count_bind.sort = Sort::Bv(4);
    count_bind.width = 4;
    let binds = vec![binding("a"), binding("b"), count_bind];
    let mon = emit_monitor("mon_act", &props[0], &binds).unwrap();
    let nat = emit_native_sva("chk_act", &props[0], &binds).unwrap();
    assert!(mon.sv.contains("in_count"), "{}", mon.sv);
    assert!(nat.sv.contains("in_count"), "{}", nat.sv);
    assert!(
        nat.sv
            .contains("$display(\"ACT pass count=%0d\", leaf_count)"),
        "{}",
        nat.sv
    );
    let Some(verilator) = tool_gate(
        "stmt_action_breadth_monitor_native_differential",
        "RATCHET_FORMAL_VERILATOR",
        "verilator",
    ) else {
        return;
    };
    let design = format!("{}{}", mon.sv, nat.sv);
    // Rows (a,b,count): pass 1/one, fail 2, pass
    // 3/notone, fail 4.
    let trace: [(u128, u128, u128); 4] = [(1, 0, 1), (0, 1, 2), (1, 0, 3), (0, 0, 4)];
    let mut tb = String::from(
        "module tb;\n    logic clk = 0, rst = 1, a = 0, b = 0;\n    logic [3:0] count = 0;\n    logic bad, hit, valid;\n    mon_act u_mon (.clk(clk), .rst(rst), .in_a(a), .in_count(count), .bad(bad), .hit(hit), .attempt_valid(valid));\n    chk_act u_chk (.clk(clk), .rst(rst), .in_a(a), .in_count(count));\n    initial begin\n        #2 clk = 1; #5 clk = 0; rst = 0;\n",
    );
    for (a, b, count) in trace {
        tb.push_str(&format!(
            "        a = {a}; b = {b}; count = {count};\n        #4; #1 clk = 1; #5 clk = 0;\n"
        ));
    }
    tb.push_str("        $finish;\n    end\nendmodule\n");
    let dir = temp_dir("actdiff");
    std::fs::write(dir.join("design.sv"), &design).unwrap();
    std::fs::write(dir.join("tb.sv"), &tb).unwrap();
    let build = run_tool(
        &verilator,
        &[
            "--binary",
            "--assert",
            "-Wno-fatal",
            "-DRATCHET_MONITOR_ACTION",
            "-j",
            "2",
            "--top-module",
            "tb",
            "-Mdir",
            "obj",
            "design.sv",
            "tb.sv",
        ],
        &dir,
        Duration::from_secs(300),
    );
    assert!(
        build.success,
        "verilator build failed:\n{}\n{}",
        build.stdout, build.stderr
    );
    let run = run_tool(&dir.join("obj/Vtb"), &[], &dir, Duration::from_secs(60));
    assert!(
        run.success,
        "verilator run failed:\n{}\n{}",
        run.stdout, run.stderr
    );
    let stdout = format!("{}\n{}", run.stdout, run.stderr);
    // Monitor + native: every message twice.
    for (msg, n) in [
        ("ACT pass count=1", 2),
        ("ACT one", 2),
        ("ACT pass count=3", 2),
        ("ACT notone", 2),
        ("ACT fail count=2", 2),
        ("ACT fail count=4", 2),
        ("ACT tail", 4),
    ] {
        assert_eq!(stdout.matches(msg).count(), n, "{msg} count in:\n{stdout}");
    }
    println!("action breadth monitor/native differential exact");
}
