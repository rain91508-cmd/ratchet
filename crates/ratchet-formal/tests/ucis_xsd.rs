//! UCIS 1.0 schema validation gates.
//!
//! Differential: every UCIS export shape (functional
//! covergroup with crosses and temporal bins, code
//! coverage with every section, empty covergroup,
//! merged runs) validates against the vendored UCIS
//! 1.0 schema via `validate_ucis_xml`, which parses
//! the schema itself. The same documents were checked
//! against an independent XSD validator (JDK
//! `javax.xml.validation`) during development; the
//! in-tree validator is the gate that runs everywhere.
//!
//! Mutation controls: each schema rule the exporters
//! once violated (missing namespace, missing
//! `writtenTime`, wrapper `sourceFiles`/`historyNodes`
//! shapes, `name`/`key` on bins, crosses before
//! coverpoints, missing instance `id`) plus bad
//! enumerations, mistyped counts, unknown elements,
//! and character data in complex content refuse by
//! name.

use ratchet_formal::code_coverage::CodeCoverage;
use ratchet_formal::coverage::*;
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::ts::{Assign, TransitionSystem, Var};
use ratchet_formal::{validate_ucis_xml, UCIS_XSD};
use std::collections::BTreeMap;

fn row(pairs: &[(&str, u128)]) -> BTreeMap<String, u128> {
    pairs.iter().map(|(k, v)| (k.to_string(), *v)).collect()
}

fn functional_xml() -> String {
    let mut g = Covergroup::new("cg");
    g.add_point(
        Coverpoint::new("x_cp", "x")
            .bin(Bin::range("lo", 0, 3))
            .bin(Bin::range("hi", 4, 7))
            .ignore_bin(Bin::range("skip", 8, 15))
            .illegal_bin(Bin::range("reserved", 16, 16)),
    )
    .unwrap();
    g.add_point(
        Coverpoint::new("y_cp", "y")
            .bin(Bin::value("off", 0))
            .bin(Bin::value("on", 1)),
    )
    .unwrap();
    g.add_cross(
        Cross::new("x_x_y", &["x_cp", "y_cp"])
            .ignore_combo(&["hi", "off"])
            .illegal_combo(&["lo", "on"]),
    )
    .unwrap();
    g.add_temporal_point(
        TemporalCoverpoint::new("tp")
            .bin(SequenceBin::latency("grant_1", "req", "grant", 1, 2))
            .ignore_bin(SequenceBin::latency("g0", "req", "grant", 0, 0)),
    )
    .unwrap();
    g.add_temporal_cross(TemporalCross::new("tp_x_y", "tp", "y_cp"))
        .unwrap();
    g.sample(&row(&[("x", 1), ("y", 0), ("req", 1), ("grant", 0)]))
        .unwrap();
    g.sample(&row(&[("x", 5), ("y", 1), ("req", 0), ("grant", 1)]))
        .unwrap();
    g.export_ucis_xml()
}

fn code_xml() -> String {
    let ts = TransitionSystem {
        name: "dut".into(),
        state: vec![
            Var {
                name: "mode".into(),
                sort: Sort::Bv(2),
            },
            Var {
                name: "flag".into(),
                sort: Sort::Bool,
            },
        ],
        inputs: vec![Var {
            name: "en".into(),
            sort: Sort::Bool,
        }],
        init: vec![
            ("mode".into(), Expr::bv(0, 2)),
            ("flag".into(), Expr::Bool(false)),
        ],
        step: vec![Assign {
            target: "nxt".into(),
            sort: Sort::Bv(2),
            expr: Expr::ite(
                Expr::and(vec![Expr::bool_var("en"), Expr::bool_var("flag")]),
                Expr::bv(1, 2),
                Expr::bv_var("mode", 2),
            ),
        }],
        constraints: vec![],
        next_state: vec![
            ("mode".into(), Expr::bv_var("nxt", 2)),
            ("flag".into(), Expr::bool_var("en")),
        ],
        post_commit: vec![],
        outputs: vec![("out".into(), Expr::bv_var("mode", 2))],
        leaves: Default::default(),
        obligations: vec![("ovf".into(), Expr::bool_var("en"))],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let mut cc = CodeCoverage::new(ts).unwrap();
    cc.sample_trace(&[
        BTreeMap::from([("en".to_string(), 1u128)]),
        BTreeMap::from([("en".to_string(), 0u128)]),
    ])
    .unwrap();
    cc.report().to_ucis_xml()
}

#[test]
fn exports_validate_against_vendored_schema() {
    // The vendored schema is the standard's: namespace
    // UCIS, qualified elements, writtenTime required.
    assert!(UCIS_XSD.contains("targetNamespace=\"UCIS\""));
    assert!(UCIS_XSD.contains("writtenTime"));
    validate_ucis_xml(&functional_xml()).expect("functional export validates");
    validate_ucis_xml(&code_xml()).expect("code export validates");
    // Empty covergroup: no cgInstance (schema requires a
    // coverpoint inside one), still valid.
    let empty = Covergroup::new("empty").export_ucis_xml();
    assert!(!empty.contains("cgInstance"), "{empty}");
    validate_ucis_xml(&empty).expect("empty export validates");
    // Merged runs validate too.
    let merged = merge_coverage_ucis_xml(&[
        &Covergroup::new("m").export_json(),
        &Covergroup::new("m").export_json(),
    ])
    .unwrap();
    validate_ucis_xml(&merged).expect("merged export validates");
}

fn refuse(xml: &str, needle: &str) {
    let err = validate_ucis_xml(xml).unwrap_err();
    let msg = format!("{err}");
    assert!(msg.contains(needle), "want `{needle}` in `{msg}`");
}

#[test]
fn schema_violations_refuse_by_name() {
    let xml = functional_xml();
    // Namespace dropped: the original defect.
    refuse(&xml.replace(" xmlns=\"UCIS\"", ""), "not in the UCIS namespace");
    // writtenTime dropped / mistyped.
    let no_time = {
        let i = xml.find(" writtenTime=\"").unwrap();
        let j = xml[i..].find('"').map(|k| i + k + 1).unwrap();
        let j = xml[j..].find('"').map(|k| j + k + 1).unwrap();
        format!("{}{}", &xml[..i], &xml[j..])
    };
    refuse(&no_time, "missing required attribute `writtenTime`");
    let bad_time = {
        let i = xml.find("writtenTime=\"").unwrap() + "writtenTime=\"".len();
        let j = xml[i..].find('"').unwrap() + i;
        format!("{}not-a-date{}", &xml[..i], &xml[j..])
    };
    refuse(&bad_time, "not a valid xs:dateTime");
    // Old wrapper shapes.
    refuse(
        &xml.replace(
            "<sourceFiles id=\"1\" fileName=\"ratchet-formal\"/>",
            "<sourceFiles><sourceFile id=\"1\" fileName=\"ratchet-formal\"/></sourceFiles>",
        ),
        "missing required attribute `fileName`",
    );
    refuse(
        &xml.replace("historyNodeId=\"1\"", "id=\"1\""),
        "attribute `id` is not allowed on <historyNodes>",
    );
    // Bin name/key attributes the schema does not allow.
    refuse(
        &xml.replacen("<coverpointBin alias=\"lo\"", "<coverpointBin name=\"lo\" key=\"0\" alias=\"lo\"", 1),
        "attribute `name` is not allowed on <coverpointBin>",
    );
    // Instance id dropped.
    refuse(
        &xml.replace("    <id file=\"1\" line=\"1\" inlineCount=\"1\"/>\n", ""),
        "does not match the schema content model",
    );
    // Bad userAttr type enumeration.
    refuse(
        &xml.replacen("type=\"str\"", "type=\"string\"", 1),
        "is not one of int/float/double/str/bits/int64",
    );
    // Negative coverage count.
    refuse(
        &xml.replacen("coverageCount=\"1\"", "coverageCount=\"-1\"", 1),
        "not a valid xs:nonNegativeInteger",
    );
    // Unknown element inside a coverpoint.
    refuse(
        &xml.replacen("</coverpoint>", "<bogus/></coverpoint>", 1),
        "<bogus> is not allowed inside <coverpoint>",
    );
    // Character data in complex content.
    refuse(
        &xml.replacen("<covergroupCoverage weight=\"1\">", "<covergroupCoverage weight=\"1\">text", 1),
        "must not contain character data",
    );
    // Cross moved before coverpoints: schema order.
    let cross_start = xml.find("        <cross ").unwrap();
    let cross_end = xml[cross_start..].find("        </cross>\n").unwrap() + cross_start + "        </cross>\n".len();
    let cross = &xml[cross_start..cross_end];
    let rest = format!("{}{}", &xml[..cross_start], &xml[cross_end..]);
    let cp = rest.find("        <coverpoint ").unwrap();
    let reordered = format!("{}{}{}", &rest[..cp], cross, &rest[cp..]);
    refuse(&reordered, "does not match the schema content model");
    // Malformed XML and wrong root.
    refuse("<UCIS xmlns=\"UCIS\">", "unterminated element");
    refuse("<coverage/>", "not declared in the UCIS schema");
    refuse("", "expected an element");
}
