//! Source-span code coverage: encoder span plumbing from
//! statement/expression lowering to statement/branch/
//! condition points and per-source-line rollup.
//!
//! Differential: every spanned point's start line, read
//! back against the source text itself, must be a line
//! inside the component body (never a fabricated or
//! shifted location); inserting blank lines shifts every
//! span by exactly that many lines (mutation control
//! against hardcoded lines).

use ratchet_formal::code_coverage::{merge_code_coverage_reports, CodeCoverage, CodeCoverageKind};
use ratchet_formal::corpus::{encode_corpus_entry, STDLIB_CORPUS};
use ratchet_formal::{encode, EncodeConfig};
use std::collections::BTreeMap;

// Line numbers (1-based) in SRC:
//  1 use ...
//  2 (blank)
//  3 #[cl_component]
//  4 pub struct SpanCL {
//  5     #[state(default = 0)]
//  6     pub count: u64,
//  7     #[next]
//  8     pub count_next: Next<u64>,
//  9     #[pending(vis = bypass)]
// 10     pub req: Pending<bool>,
// 11 }
// 12 impl SpanCL {
// 13     pub fn construct() -> Self { Self::cl_new() }
// 14 }
// 15 #[cl_impl]
// 16 impl SpanCL {
// 17     #[callee(vis = bypass)]
// 18     pub fn push(&mut self, v: bool) { self.req.set(v); }
// 19     #[once]
// 20     pub fn step(&mut self) {
// 21         if self.req.valid() {
// 22             let inc = self.count + 1;
// 23             self.count_next.set(inc);
// 24             let _ = self.req.consume();
// 25         } else {
// 26             self.count_next.set(self.count + 10);
// 27         }
// 28     }
// 29 }
const SRC: &str = r#"use ratchet::{cl_component, cl_impl, Next, Pending};

#[cl_component]
pub struct SpanCL {
    #[state(default = 0)]
    pub count: u64,
    #[next]
    pub count_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<bool>,
}
impl SpanCL {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl SpanCL {
    #[callee(vis = bypass)]
    pub fn push(&mut self, v: bool) { self.req.set(v); }
    #[once]
    pub fn step(&mut self) {
        if self.req.valid() {
            let inc = self.count + 1;
            self.count_next.set(inc);
            let _ = self.req.consume();
        } else {
            self.count_next.set(self.count + 10);
        }
    }
}
"#;

fn encode_src(src: &str) -> ratchet_formal::Encoded {
    let cfg = EncodeConfig::new("SpanCL").source_names(vec!["span.rs".to_string()]);
    encode(&[src], &cfg).expect("SpanCL encodes")
}

#[test]
fn statement_and_branch_points_carry_source_spans() {
    let enc = encode_src(SRC);
    assert_eq!(enc.source_map.source_names, vec!["span.rs".to_string()]);
    assert_eq!(enc.source_map.step_spans.len(), enc.ts.step.len());
    assert_eq!(
        enc.source_map.next_state_spans.len(),
        enc.ts.next_state.len()
    );
    assert_eq!(enc.source_map.output_spans.len(), enc.ts.outputs.len());
    let (spanned, total) = enc.source_map.step_coverage();
    assert!(spanned > 0, "some step assignments spanned");
    assert!(spanned <= total);

    let mut cc = CodeCoverage::from_encoded(&enc).unwrap();
    let report0 = cc.report();
    assert_eq!(report0.source_names, vec!["span.rs".to_string()]);

    // Differential against the source text: every spanned
    // point starts on a real body line of SRC.
    let src_lines: Vec<&str> = SRC.lines().collect();
    let mut spanned_points = 0usize;
    for p in &report0.points {
        if let Some(span) = p.span {
            spanned_points += 1;
            assert_eq!(span.source, 0, "point {}", p.id);
            assert!(
                (1..=src_lines.len() as u32).contains(&span.start_line),
                "point {} span line {} outside source",
                p.id,
                span.start_line
            );
            assert!(span.end_line >= span.start_line, "point {}", p.id);
        }
    }
    assert!(spanned_points > 0);

    // The increment line and the else line each own at
    // least one statement point.
    let stmt_lines: Vec<u32> = report0
        .points
        .iter()
        .filter(|p| p.kind == CodeCoverageKind::Statement)
        .filter_map(|p| p.span.map(|s| s.start_line))
        .collect();
    assert!(stmt_lines.contains(&22), "let inc line: {stmt_lines:?}");
    assert!(stmt_lines.contains(&26), "else line: {stmt_lines:?}");
    // The line text at those spans is the statement itself.
    assert!(src_lines[21].contains("let inc"));
    assert!(src_lines[25].contains("count + 10"));

    // Branch points inherit the containing site span.
    let branch_spans: Vec<u32> = report0
        .points
        .iter()
        .filter(|p| p.kind == CodeCoverageKind::Branch)
        .filter_map(|p| p.span.map(|s| s.start_line))
        .collect();
    assert!(!branch_spans.is_empty(), "branch points spanned");

    // Before sampling every line is uncovered; after
    // sampling ticks with and without a request, the
    // statement lines are hit.
    assert!(!report0.uncovered_lines().is_empty());
    let idle: BTreeMap<String, u128> = enc.ts.inputs.iter().map(|v| (v.name.clone(), 0)).collect();
    let mut called = idle.clone();
    for (name, value) in called.iter_mut() {
        if name.ends_with("_called") {
            *value = 1;
        }
    }
    cc.sample_trace(&[called, idle.clone(), idle]).unwrap();
    let report = cc.report();
    let lines = report.source_lines();
    assert!(!lines.is_empty());
    for line in [22u32, 26] {
        let entry = lines
            .iter()
            .find(|l| l.line == line)
            .unwrap_or_else(|| panic!("line {line} in rollup: {lines:?}"));
        assert_eq!(entry.source_name, "span.rs");
        assert!(entry.hit > 0, "line {line} hit after sampling");
        assert!(entry.hit <= entry.total);
    }
    assert!(report.render().contains("source lines:"));
    let json = report.to_json();
    assert!(json.contains("\"source_names\":[\"span.rs\"]"), "{json}");
    assert!(json.contains("\"span\":{\"source\":0"), "{json}");
    assert!(json.contains("\"lines\":[{"), "{json}");
    let ucis = report.to_ucis_xml();
    assert!(ucis.contains("fileName=\"span.rs\""), "{ucis}");
    assert!(ucis.contains("ratchet_span"), "{ucis}");
}

#[test]
fn blank_line_shift_moves_every_span() {
    // Mutation control: spans are plumbed, not hardcoded.
    let shifted = format!("\n\n\n{SRC}");
    let base = encode_src(SRC);
    let moved = encode_src(&shifted);
    assert_eq!(base.ts.step.len(), moved.ts.step.len());
    let mut compared = 0usize;
    for (a, b) in base
        .source_map
        .step_spans
        .iter()
        .zip(moved.source_map.step_spans.iter())
    {
        match (a, b) {
            (Some(a), Some(b)) => {
                assert_eq!(b.start_line, a.start_line + 3);
                assert_eq!(b.end_line, a.end_line + 3);
                assert_eq!(b.start_col, a.start_col);
                compared += 1;
            }
            (None, None) => {}
            _ => panic!("span presence changed under blank-line shift"),
        }
    }
    assert!(compared > 0);
}

#[test]
fn merge_and_drift_refusals_are_named() {
    let enc = encode_src(SRC);
    let shifted = encode_src(&format!("\n{SRC}"));
    let a = CodeCoverage::from_encoded(&enc).unwrap().report();
    let b = CodeCoverage::from_encoded(&shifted).unwrap().report();
    // Same design, spans shifted by one line: census
    // identity differs, merge refuses by name.
    let err = merge_code_coverage_reports(&[a.clone(), b]).unwrap_err();
    assert!(format!("{err:?}").contains("census mismatch"), "{err:?}");
    // Identical census merges.
    let merged = merge_code_coverage_reports(&[a.clone(), a]).unwrap();
    assert_eq!(merged.source_names, vec!["span.rs".to_string()]);

    // Drifted source map (truncated span vector) refuses.
    let mut map = enc.source_map.clone();
    map.step_spans.pop();
    let err = match CodeCoverage::with_source_map(enc.ts.clone(), Default::default(), &map) {
        Ok(_) => panic!("drifted map must refuse"),
        Err(e) => e,
    };
    assert!(format!("{err:?}").contains("drifted source map"), "{err:?}");

    // Span naming an unlabeled source refuses.
    let mut map = enc.source_map.clone();
    for span in map.step_spans.iter_mut().flatten() {
        span.source = 7;
    }
    let err = match CodeCoverage::with_source_map(enc.ts.clone(), Default::default(), &map) {
        Ok(_) => panic!("unlabeled source must refuse"),
        Err(e) => e,
    };
    assert!(format!("{err:?}").contains("labels"), "{err:?}");

    // Source-name count mismatch refuses at encode time.
    let cfg =
        EncodeConfig::new("SpanCL").source_names(vec!["a.rs".to_string(), "b.rs".to_string()]);
    let err = match encode(&[SRC], &cfg) {
        Ok(_) => panic!("source_names mismatch must refuse"),
        Err(e) => e,
    };
    assert!(err.contains("source_names"), "{err}");
}

#[test]
fn hand_built_system_names_missing_spans() {
    let enc = encode_src(SRC);
    // No source map: points are SSA sites only, and the
    // absence is listed, never silent.
    let cc = CodeCoverage::new(enc.ts.clone()).unwrap();
    let report = cc.report();
    assert!(report.points.iter().all(|p| p.span.is_none()));
    assert!(report.source_lines().is_empty());
    assert!(
        report
            .excluded
            .iter()
            .any(|e| e.contains("source-span: no encoder source map")),
        "{:?}",
        report.excluded
    );
}

#[test]
fn corpus_designs_carry_spans() {
    // Every corpus design: step spans parallel to the step,
    // most assignments attributed to a source statement,
    // every span inside its labeled source.
    let mut checked = 0usize;
    for entry in STDLIB_CORPUS {
        let enc =
            encode_corpus_entry(entry).unwrap_or_else(|e| panic!("{} encodes: {e}", entry.name));
        assert_eq!(
            enc.source_map.step_spans.len(),
            enc.ts.step.len(),
            "{}",
            entry.name
        );
        let (spanned, total) = enc.source_map.step_coverage();
        assert!(
            spanned * 2 >= total,
            "{}: only {spanned}/{total} step assignments spanned",
            entry.name
        );
        let cc = CodeCoverage::from_encoded(&enc)
            .unwrap_or_else(|e| panic!("{} census: {e:?}", entry.name));
        let report = cc.report();
        assert!(
            report.source_names.iter().all(|n| n.ends_with(".rs")),
            "{}: {:?}",
            entry.name,
            report.source_names
        );
        assert!(
            !report.source_lines().is_empty(),
            "{}: line rollup non-empty",
            entry.name
        );
        checked += 1;
    }
    assert_eq!(checked, STDLIB_CORPUS.len());
}
