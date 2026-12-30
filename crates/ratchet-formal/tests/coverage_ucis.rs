//! UCIS 1.0 XML interchange export gates.
//!
//! Differential controls: exact XML text for a small group
//! (any element/attribute/count/escaping drift fails), the
//! `coverageCount` sequence re-parsed from the XML against
//! the report's per-bin/per-combination counts, split-run
//! merge-to-UCIS against the single run over all rows
//! (either order), and the merge CLI `--format ucis`
//! byte-equal to the library. Mutation controls: a
//! tampered count breaks the exact text, an unknown CLI
//! format refuses by name, and a disabled group exports
//! zero counts with `ratchet_enabled=false`.

use ratchet_formal::coverage::*;
use std::collections::BTreeMap;

fn row(pairs: &[(&str, u128)]) -> BTreeMap<String, u128> {
    pairs.iter().map(|(k, v)| (k.to_string(), *v)).collect()
}

fn small_group() -> Covergroup {
    let mut g = Covergroup::new("cg");
    g.add_point(
        Coverpoint::new("x_cp", "x")
            .bin(Bin::range("lo", 0, 3))
            .bin(Bin::range("hi", 4, 7))
            .ignore_bin(Bin::range("skip", 8, 15))
            .illegal_bin(Bin::range("reserved", 16, 16)),
    )
    .expect("x_cp");
    g.add_point(
        Coverpoint::new("y_cp", "y")
            .bin(Bin::value("off", 0))
            .bin(Bin::value("on", 1)),
    )
    .expect("y_cp");
    g.add_cross(
        Cross::new("x_x_y", &["x_cp", "y_cp"])
            .ignore_combo(&["hi", "off"])
            .illegal_combo(&["lo", "on"]),
    )
    .expect("cross");
    g
}

fn sampled_small() -> Covergroup {
    let mut g = small_group();
    g.sample(&row(&[("x", 1), ("y", 0)])).expect("s1");
    g.sample(&row(&[("x", 2), ("y", 0)])).expect("s2");
    g.sample(&row(&[("x", 5), ("y", 1)])).expect("s3");
    g.sample(&row(&[("x", 12), ("y", 1)])).expect("ignored");
    g
}

/// Every `coverageCount="N"` in document order.
fn coverage_counts(xml: &str) -> Vec<u64> {
    let mut out = Vec::new();
    let mut rest = xml;
    while let Some(i) = rest.find("coverageCount=\"") {
        rest = &rest[i + "coverageCount=\"".len()..];
        let end = rest.find('"').expect("count quote");
        out.push(rest[..end].parse().expect("count number"));
        rest = &rest[end..];
    }
    out
}

/// Replace the export timestamps (writtenTime/date, the
/// schema-required xs:dateTime values) with a placeholder
/// so exact-text comparisons stay deterministic.
fn normalize_time(xml: &str) -> String {
    let mut out = xml.to_string();
    for attr in ["writtenTime", "date"] {
        let pat = format!("{attr}=\"");
        if let Some(i) = out.find(&pat) {
            let start = i + pat.len();
            if let Some(j) = out[start..].find('"') {
                out.replace_range(start..start + j, "TIME");
            }
        }
    }
    out
}

#[test]
fn exact_ucis_xml_and_count_differential() {
    let g = sampled_small();
    let xml = g.export_ucis_xml();
    let expected = concat!(
        "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n",
        "<UCIS xmlns=\"UCIS\" ucisVersion=\"1.0\" writtenBy=\"ratchet-formal\" writtenTime=\"TIME\">\n",
        "  <sourceFiles id=\"1\" fileName=\"ratchet-formal\"/>\n",
        "  <historyNodes historyNodeId=\"1\" logicalName=\"ratchet\" kind=\"TEST\" testStatus=\"true\" date=\"TIME\" toolCategory=\"formal\" ucisVersion=\"1.0\" vendorId=\"ratchet\" vendorTool=\"ratchet-formal\" vendorToolVersion=\"0.1.0\"/>\n",
        "  <instanceCoverages name=\"cg\" moduleName=\"cg\" key=\"0\">\n",
        "    <id file=\"1\" line=\"1\" inlineCount=\"1\"/>\n",
        "    <covergroupCoverage weight=\"1\">\n",
        "      <cgInstance name=\"cg\" key=\"0\">\n",
        "        <options weight=\"1\" goal=\"100\" at_least=\"1\" per_instance=\"false\" merge_instances=\"true\" auto_bin_max=\"0\"/>\n",
        "        <cgId cgName=\"cg\" moduleName=\"cg\">\n",
        "          <cginstSourceId file=\"1\" line=\"1\" inlineCount=\"1\"/>\n",
        "          <cgSourceId file=\"1\" line=\"1\" inlineCount=\"1\"/>\n",
        "        </cgId>\n",
        "        <coverpoint name=\"x_cp\" key=\"0\" exprString=\"x\">\n",
        "          <options weight=\"1\" goal=\"100\" at_least=\"1\" auto_bin_max=\"0\" comment=\"leaf=x\"/>\n",
        "          <coverpointBin alias=\"lo\" type=\"bins\">\n",
        "            <range from=\"0\" to=\"3\">\n",
        "              <contents coverageCount=\"2\"/>\n",
        "            </range>\n",
        "            <userAttr key=\"ratchet_id\" type=\"str\">cg/x_cp/lo</userAttr>\n",
        "          </coverpointBin>\n",
        "          <coverpointBin alias=\"hi\" type=\"bins\">\n",
        "            <range from=\"4\" to=\"7\">\n",
        "              <contents coverageCount=\"1\"/>\n",
        "            </range>\n",
        "            <userAttr key=\"ratchet_id\" type=\"str\">cg/x_cp/hi</userAttr>\n",
        "          </coverpointBin>\n",
        "          <coverpointBin alias=\"skip\" type=\"ignore\">\n",
        "            <range from=\"8\" to=\"15\">\n",
        "              <contents coverageCount=\"0\"/>\n",
        "            </range>\n",
        "            <userAttr key=\"ratchet_id\" type=\"str\">cg/x_cp/skip</userAttr>\n",
        "          </coverpointBin>\n",
        "          <coverpointBin alias=\"reserved\" type=\"illegal\">\n",
        "            <range from=\"16\" to=\"16\">\n",
        "              <contents coverageCount=\"0\"/>\n",
        "            </range>\n",
        "            <userAttr key=\"ratchet_id\" type=\"str\">cg/x_cp/reserved</userAttr>\n",
        "          </coverpointBin>\n",
        "        </coverpoint>\n",
        "        <coverpoint name=\"y_cp\" key=\"1\" exprString=\"y\">\n",
        "          <options weight=\"1\" goal=\"100\" at_least=\"1\" auto_bin_max=\"0\" comment=\"leaf=y\"/>\n",
        "          <coverpointBin alias=\"off\" type=\"bins\">\n",
        "            <range from=\"0\" to=\"0\">\n",
        "              <contents coverageCount=\"2\"/>\n",
        "            </range>\n",
        "            <userAttr key=\"ratchet_id\" type=\"str\">cg/y_cp/off</userAttr>\n",
        "          </coverpointBin>\n",
        "          <coverpointBin alias=\"on\" type=\"bins\">\n",
        "            <range from=\"1\" to=\"1\">\n",
        "              <contents coverageCount=\"2\"/>\n",
        "            </range>\n",
        "            <userAttr key=\"ratchet_id\" type=\"str\">cg/y_cp/on</userAttr>\n",
        "          </coverpointBin>\n",
        "        </coverpoint>\n",
        "        <cross name=\"x_x_y\" key=\"0\">\n",
        "          <options weight=\"1\" goal=\"100\" at_least=\"1\"/>\n",
        "          <crossExpr>x_cp</crossExpr>\n",
        "          <crossExpr>y_cp</crossExpr>\n",
        "          <crossBin alias=\"&lt;lo,off&gt;\" type=\"bins\">\n",
        "            <index>0</index>\n",
        "            <index>0</index>\n",
        "            <contents coverageCount=\"2\"/>\n",
        "          </crossBin>\n",
        "          <crossBin alias=\"&lt;hi,on&gt;\" type=\"bins\">\n",
        "            <index>1</index>\n",
        "            <index>1</index>\n",
        "            <contents coverageCount=\"1\"/>\n",
        "          </crossBin>\n",
        "          <crossBin alias=\"&lt;hi,off&gt;\" type=\"ignore\">\n",
        "            <index>-1</index>\n",
        "            <index>-1</index>\n",
        "            <contents coverageCount=\"0\"/>\n",
        "          </crossBin>\n",
        "          <crossBin alias=\"&lt;lo,on&gt;\" type=\"illegal\">\n",
        "            <index>-1</index>\n",
        "            <index>-1</index>\n",
        "            <contents coverageCount=\"0\"/>\n",
        "          </crossBin>\n",
        "        </cross>\n",
        "      </cgInstance>\n",
        "      <userAttr key=\"ratchet_id\" type=\"str\">cg</userAttr>\n",
        "      <userAttr key=\"ratchet_enabled\" type=\"str\">true</userAttr>\n",
        "      <userAttr key=\"ratchet_samples\" type=\"str\">4</userAttr>\n",
        "      <userAttr key=\"ratchet_illegal_hits\" type=\"str\">0</userAttr>\n",
        "    </covergroupCoverage>\n",
        "  </instanceCoverages>\n",
        "</UCIS>\n",
    );
    assert_eq!(normalize_time(&xml), expected);
    assert_eq!(normalize_time(&g.report().to_ucis_xml()), expected);

    // Differential: counts re-parsed from the XML equal the
    // report's per-bin (regular/ignore/illegal) and
    // per-combination (regular/ignore/illegal) counts.
    let report = g.report();
    let mut want: Vec<u64> = Vec::new();
    for p in &report.point_details {
        for b in p.bins.iter().chain(&p.ignore_bins).chain(&p.illegal_bins) {
            want.push(b.count);
        }
    }
    for c in &report.cross_details {
        for combo in &c.combos {
            want.push(combo.count);
        }
        want.extend(std::iter::repeat_n(0, c.ignore_combos.len()));
        want.extend(std::iter::repeat_n(0, c.illegal_combos.len()));
    }
    assert_eq!(coverage_counts(&xml), want);

    // Mutation control: a tampered count is not the export.
    assert_ne!(
        xml.replace("coverageCount=\"2\"", "coverageCount=\"3\""),
        xml
    );
    assert_ne!(
        xml.replace("coverageCount=\"2\"", "coverageCount=\"3\""),
        expected
    );

    // File export is byte-identical to the string export.
    let path =
        std::env::temp_dir().join(format!("ratchet-coverage-ucis-{}.xml", std::process::id()));
    g.export_ucis_xml_to(&path).expect("write ucis");
    assert_eq!(normalize_time(&std::fs::read_to_string(&path).expect("read ucis")), expected);
    let _ = std::fs::remove_file(&path);
}

#[test]
fn ucis_escaping_u128_and_disabled() {
    // XML-special and control characters in names escape;
    // u128 range bounds stay exact decimal.
    let mut g = Covergroup::new("a&b<c>\"d'e\nf");
    g.add_point(Coverpoint::new("x&cp", "x").bin(Bin::range("lo<", 0, u128::MAX)))
        .expect("point");
    let xml = g.export_ucis_xml();
    assert!(
        xml.contains("name=\"a&amp;b&lt;c&gt;&quot;d&apos;e&#xA;f\""),
        "escaped group name: {xml}"
    );
    assert!(xml.contains("name=\"x&amp;cp\""), "escaped point: {xml}");
    assert!(xml.contains("alias=\"lo&lt;\""), "escaped bin: {xml}");
    assert!(
        xml.contains(&format!("to=\"{}\"", u128::MAX)),
        "u128 hi exact: {xml}"
    );
    assert!(!xml.contains("a&b"), "no raw ampersand name: {xml}");

    // Disabled collection exports zero counts and says so.
    let off = small_group().with_enabled(false);
    let xml = off.export_ucis_xml();
    assert!(
        xml.contains("<userAttr key=\"ratchet_enabled\" type=\"str\">false</userAttr>"),
        "disabled marker: {xml}"
    );
    assert!(
        xml.contains("<userAttr key=\"ratchet_samples\" type=\"str\">0</userAttr>"),
        "disabled samples: {xml}"
    );
    assert!(
        coverage_counts(&xml).iter().all(|&c| c == 0),
        "disabled counts all zero: {xml}"
    );
}

#[test]
fn ucis_merge_differential_and_cli() {
    use std::process::Command;
    // Split rows across two runs; merged UCIS must equal
    // the single run over all rows, either order.
    let rows_a = [row(&[("x", 1), ("y", 0)]), row(&[("x", 2), ("y", 0)])];
    let rows_b = [row(&[("x", 5), ("y", 1)]), row(&[("x", 12), ("y", 1)])];
    let mut ga = small_group();
    for r in &rows_a {
        ga.sample(r).expect("a");
    }
    let mut gb = small_group();
    for r in &rows_b {
        gb.sample(r).expect("b");
    }
    let (ja, jb) = (ga.export_json(), gb.export_json());
    let all = sampled_small().export_ucis_xml();
    assert_eq!(
        normalize_time(&merge_coverage_ucis_xml(&[&ja, &jb]).expect("merge ucis")),
        normalize_time(&all)
    );
    assert_eq!(
        normalize_time(&merge_coverage_ucis_xml(&[&jb, &ja]).expect("merge ucis swapped")),
        normalize_time(&all)
    );
    // Refusals carry over from the JSON merge.
    let err = merge_coverage_ucis_xml(&[]).unwrap_err().to_string();
    assert!(err.contains("no input"), "named: {err}");

    // CLI --format ucis byte-equal to the library merge;
    // default format stays JSON.
    let bin = env!("CARGO_BIN_EXE_ratchet-coverage-merge");
    let dir =
        std::env::temp_dir().join(format!("ratchet-coverage-ucis-cli-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let pa = dir.join("run-a.json");
    let pb = dir.join("run-b.json");
    std::fs::write(&pa, &ja).expect("write a");
    std::fs::write(&pb, &jb).expect("write b");
    let out = Command::new(bin)
        .arg("--format")
        .arg("ucis")
        .arg(&pa)
        .arg(&pb)
        .output()
        .expect("run cli ucis");
    assert!(out.status.success(), "cli ucis: {:?}", out.stderr);
    assert_eq!(normalize_time(&String::from_utf8(out.stdout).expect("utf8")), normalize_time(&all));
    let out = Command::new(bin)
        .arg("--format=json")
        .arg(&pa)
        .arg(&pb)
        .output()
        .expect("run cli json");
    assert!(out.status.success());
    assert_eq!(
        String::from_utf8(out.stdout).expect("utf8").trim(),
        merge_coverage_json(&[&ja, &jb]).expect("library json merge")
    );
    // Mutation: unknown format refuses by name, nonzero.
    let out = Command::new(bin)
        .arg("--format")
        .arg("yaml")
        .arg(&pa)
        .output()
        .expect("run cli yaml");
    assert!(!out.status.success());
    let stderr = String::from_utf8(out.stderr).expect("utf8 stderr");
    assert!(stderr.contains("unknown format `yaml`"), "named: {stderr}");
    let _ = std::fs::remove_dir_all(&dir);
}
