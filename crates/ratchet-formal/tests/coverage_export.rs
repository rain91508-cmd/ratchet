//! Coverage JSON export + per-bin counts + runtime
//! collection on/off gates.
//!
//! Differential controls: enabled vs disabled over identical
//! rows (disabled counts nothing, not even illegal/missing
//! rows), disabled cover-directed campaign vs plain campaign
//! (identical stimulus history), exact JSON text for a small
//! group (any field/count/escaping drift fails), and a
//! mutation control — rows sampled while disabled must not
//! appear after re-enabling (an always-count implementation
//! fails this).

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

#[test]
fn per_bin_counts_and_exact_json() {
    let mut g = small_group();
    assert!(g.enabled(), "collection defaults on");
    // lo/off x2, hi/on x1, ignored x=12 (sampled, uncounted).
    g.sample(&row(&[("x", 1), ("y", 0)])).expect("s1");
    g.sample(&row(&[("x", 2), ("y", 0)])).expect("s2");
    g.sample(&row(&[("x", 5), ("y", 1)])).expect("s3");
    g.sample(&row(&[("x", 12), ("y", 1)])).expect("ignored");
    let report = g.report();
    assert_eq!(report.name, "cg");
    assert!(report.enabled);
    assert_eq!(report.samples, 4);
    assert_eq!(report.illegal_hits, 0);
    // points 2/2 + 2/2, cross 2 hit of 4-1-1=2 regular.
    assert_eq!((report.hit, report.total), (6, 6));
    let x = &report.point_details[0];
    assert_eq!(x.bins[0].count, 2, "lo count");
    assert_eq!(x.bins[1].count, 1, "hi count");
    assert_eq!(x.ignore_bins[0].count, 0);
    assert_eq!(x.illegal_bins[0].count, 0);
    let cross = &report.cross_details[0];
    assert_eq!(cross.combos.len(), 2, "ignore/illegal excluded");
    assert_eq!(cross.combos[0].bins, vec!["lo", "off"]);
    assert_eq!(cross.combos[0].count, 2);
    assert_eq!(cross.combos[1].bins, vec!["hi", "on"]);
    assert_eq!(cross.combos[1].count, 1);
    assert_eq!(cross.ignore_combos, vec![vec!["hi", "off"]]);
    assert_eq!(cross.illegal_combos, vec![vec!["lo", "on"]]);

    let expected = concat!(
        "{\"schema\":\"ratchet.coverage/1\",\"id\":\"cg\",\"path\":[\"cg\"],\"name\":\"cg\",",
        "\"enabled\":true,\"samples\":4,\"illegal_hits\":0,",
        "\"hit\":6,\"total\":6,\"pct\":100.0000,\"weighted_pct\":100.0000,",
        "\"coverpoints\":[",
        "{\"id\":\"cg/x_cp\",\"path\":[\"cg\",\"x_cp\"],\"name\":\"x_cp\",\"leaf\":\"x\",\"weight\":1,\"hit\":2,\"total\":2,",
        "\"bins\":[{\"id\":\"cg/x_cp/lo\",\"path\":[\"cg\",\"x_cp\",\"lo\"],\"name\":\"lo\",\"lo\":\"0\",\"hi\":\"3\",\"count\":2},",
        "{\"id\":\"cg/x_cp/hi\",\"path\":[\"cg\",\"x_cp\",\"hi\"],\"name\":\"hi\",\"lo\":\"4\",\"hi\":\"7\",\"count\":1}],",
        "\"ignore_bins\":[{\"id\":\"cg/x_cp/skip\",\"path\":[\"cg\",\"x_cp\",\"skip\"],\"name\":\"skip\",\"lo\":\"8\",\"hi\":\"15\",\"count\":0}],",
        "\"illegal_bins\":[{\"id\":\"cg/x_cp/reserved\",\"path\":[\"cg\",\"x_cp\",\"reserved\"],\"name\":\"reserved\",\"lo\":\"16\",\"hi\":\"16\",\"count\":0}]},",
        "{\"id\":\"cg/y_cp\",\"path\":[\"cg\",\"y_cp\"],\"name\":\"y_cp\",\"leaf\":\"y\",\"weight\":1,\"hit\":2,\"total\":2,",
        "\"bins\":[{\"id\":\"cg/y_cp/off\",\"path\":[\"cg\",\"y_cp\",\"off\"],\"name\":\"off\",\"lo\":\"0\",\"hi\":\"0\",\"count\":2},",
        "{\"id\":\"cg/y_cp/on\",\"path\":[\"cg\",\"y_cp\",\"on\"],\"name\":\"on\",\"lo\":\"1\",\"hi\":\"1\",\"count\":2}],",
        "\"ignore_bins\":[],\"illegal_bins\":[]}],",
        "\"crosses\":[{\"id\":\"cg/x_x_y\",\"path\":[\"cg\",\"x_x_y\"],\"name\":\"x_x_y\",\"points\":[\"x_cp\",\"y_cp\"],",
        "\"weight\":1,\"hit\":2,\"total\":2,",
        "\"combos\":[{\"id\":\"cg/x_x_y/lo/off\",\"path\":[\"cg\",\"x_x_y\",\"lo\",\"off\"],\"bins\":[\"lo\",\"off\"],\"count\":2},",
        "{\"id\":\"cg/x_x_y/hi/on\",\"path\":[\"cg\",\"x_x_y\",\"hi\",\"on\"],\"bins\":[\"hi\",\"on\"],\"count\":1}],",
        "\"ignore_combos\":[[\"hi\",\"off\"]],",
        "\"illegal_combos\":[[\"lo\",\"on\"]]}],",
        "\"temporal_coverpoints\":[],\"temporal_crosses\":[]}"
    );
    assert_eq!(g.export_json(), expected);
    assert_eq!(report.to_json(), expected);

    // File export is byte-identical to the string export.
    let path = std::env::temp_dir().join(format!(
        "ratchet-coverage-export-{}.json",
        std::process::id()
    ));
    g.export_json_to(&path).expect("write json");
    let back = std::fs::read_to_string(&path).expect("read json");
    assert_eq!(back, expected);
    let _ = std::fs::remove_file(&path);
}

#[test]
fn json_escaping_and_unhit_zero_counts() {
    let mut g = Covergroup::new("a\"b\\c\nd");
    g.add_point(Coverpoint::new("x_cp", "x").bin(Bin::range("lo", 0, u128::MAX)))
        .expect("x_cp");
    let json = g.export_json();
    assert!(
        json.contains("\"name\":\"a\\\"b\\\\c\\nd\""),
        "escaped name: {json}"
    );
    // Unhit bin present with count 0; u128 hi exact as string.
    assert!(
        json.contains(&format!(
            "\"name\":\"lo\",\"lo\":\"0\",\"hi\":\"{}\",\"count\":0}}",
            u128::MAX
        )),
        "zero-count bin: {json}"
    );
    assert!(json.contains("\"samples\":0"));
}

#[test]
fn disabled_collection_counts_nothing_and_resumes() {
    let rows = [row(&[("x", 1), ("y", 0)]), row(&[("x", 5), ("y", 1)])];
    // Differential: enabled counts both rows.
    let mut on = small_group();
    for r in &rows {
        on.sample(r).expect("on sample");
    }
    assert_eq!(on.report().samples, 2);
    assert_eq!(on.report().point_details[0].bins[0].count, 1);

    // Disabled from construction: identical rows count
    // nothing; illegal and missing-leaf rows are not even
    // inspected (no error, no illegal_hits).
    let mut off = small_group().with_enabled(false);
    assert!(!off.enabled());
    for r in &rows {
        off.sample(r).expect("off sample");
    }
    off.sample(&row(&[("x", 16), ("y", 0)]))
        .expect("illegal row ignored while off");
    off.sample(&row(&[]))
        .expect("missing leaves ignored while off");
    off.sample_trace(&rows).expect("off trace");
    let report = off.report();
    assert!(!report.enabled);
    assert_eq!(report.samples, 0);
    assert_eq!(report.illegal_hits, 0);
    assert_eq!(report.hit, 0);
    assert!(report
        .point_details
        .iter()
        .all(|p| p.bins.iter().all(|b| b.count == 0)));
    assert!(report
        .cross_details
        .iter()
        .all(|c| c.combos.iter().all(|b| b.count == 0)));
    assert!(off.export_json().contains("\"enabled\":false"));
    assert!(report.render().contains("collection disabled"));

    // Mutation control: rows seen while off must not appear
    // after re-enabling; counting resumes from prior counts
    // (not cleared by toggling).
    off.set_enabled(true);
    off.sample(&rows[0]).expect("resumed sample");
    let report = off.report();
    assert_eq!(report.samples, 1, "only the enabled row counted");
    assert_eq!(report.point_details[0].bins[0].count, 1, "lo");
    assert_eq!(
        report.point_details[0].bins[1].count, 0,
        "hi not retro-counted"
    );
    off.set_enabled(false);
    off.sample(&rows[1]).expect("off again");
    assert_eq!(off.report().samples, 1, "counts preserved while off");
    assert_eq!(off.report().point_details[0].bins[0].count, 1);
}

#[test]
fn disabled_cover_directed_is_plain_campaign() {
    if !ratchet_formal::solver_gate("disabled_cover_directed_is_plain_campaign") {
        return;
    }
    use ratchet_formal::corpus::*;
    use ratchet_formal::crg::Campaign;
    let entry = STDLIB_CORPUS
        .iter()
        .find(|e| e.name == "BypassQueueCL")
        .unwrap();
    let ts = encode_corpus_entry(entry).expect("encode").ts;

    let mut plain = Campaign::new(ts.clone(), 0xf00d, Vec::new(), &BTreeMap::new()).expect("plain");
    plain.run(10).expect("plain run");

    let mut directed = Campaign::new(ts, 0xf00d, Vec::new(), &BTreeMap::new()).expect("directed");
    let mut g = Covergroup::new("off_cg").with_enabled(false);
    g.add_point(Coverpoint::new("count_cp", "count").bins_split("cnt", 0, 4, 5))
        .expect("count_cp");
    let report = directed
        .run_cover_directed(&mut g, 10)
        .expect("disabled directed");
    assert_eq!(report.samples, 0);
    assert_eq!(report.hit, 0);
    // Identical stimulus history to the plain campaign:
    // disabling collection removes targeting, not cycles.
    assert_eq!(directed.history.len(), plain.history.len());
    for (a, b) in directed.history.iter().zip(plain.history.iter()) {
        assert_eq!(a.leaves, b.leaves);
        assert_eq!(a.inputs, b.inputs);
    }
}

#[test]
fn hierarchical_paths_and_stable_ids() {
    // Slash/space in names: path stays unambiguous, id
    // percent-encodes so it cannot alias a deeper path.
    assert_eq!(stable_id(&["a/b", "c d"]), "a%2Fb/c%20d");
    assert_eq!(stable_id(&["a", "b/c"]), "a/b%2Fc");
    assert_ne!(stable_id(&["a/b", "c"]), stable_id(&["a", "b/c"]));
    let mut g = Covergroup::new("top/cg");
    g.add_point(Coverpoint::new("x cp", "x").bin(Bin::range("lo", 0, 3)))
        .expect("point");
    g.sample(&row(&[("x", 1)])).expect("sample");
    let report = g.report();
    assert_eq!(report.id, "top%2Fcg");
    assert_eq!(report.path, vec!["top/cg"]);
    assert_eq!(report.point_details[0].id, "top%2Fcg/x%20cp");
    assert_eq!(report.point_details[0].path, vec!["top/cg", "x cp"]);
    assert_eq!(report.point_details[0].bins[0].id, "top%2Fcg/x%20cp/lo");
    assert_eq!(
        report.point_details[0].bins[0].path,
        vec!["top/cg", "x cp", "lo"]
    );
    // Same definition rebuilt: identical ids (stable).
    let mut g2 = Covergroup::new("top/cg");
    g2.add_point(Coverpoint::new("x cp", "x").bin(Bin::range("lo", 0, 3)))
        .expect("point2");
    assert_eq!(
        g2.report().point_details[0].bins[0].id,
        report.point_details[0].bins[0].id
    );
}

#[test]
fn merge_runs_differential_and_refusals() {
    // Split rows across two runs; merged must equal the
    // single run over all rows (differential), either order.
    let rows_a = [row(&[("x", 1), ("y", 0)]), row(&[("x", 2), ("y", 0)])];
    let rows_b = [row(&[("x", 5), ("y", 1)])];
    let mut ga = small_group();
    for r in &rows_a {
        ga.sample(r).expect("a");
    }
    let mut gb = small_group();
    for r in &rows_b {
        gb.sample(r).expect("b");
    }
    let mut gall = small_group();
    for r in rows_a.iter().chain(rows_b.iter()) {
        gall.sample(r).expect("all");
    }
    let (ja, jb, jall) = (ga.export_json(), gb.export_json(), gall.export_json());
    assert_eq!(merge_coverage_json(&[&ja, &jb]).expect("merge"), jall);
    assert_eq!(
        merge_coverage_json(&[&jb, &ja]).expect("merge swapped"),
        jall
    );
    assert_eq!(merge_coverage_json(&[&jall]).expect("merge one"), jall);

    // Disabled run merges as zero counts; enabled = any on.
    let goff = small_group().with_enabled(false);
    let merged = merge_coverage_json(&[&goff.export_json(), &jb]).expect("merge off+on");
    assert_eq!(merged, jb, "off run contributes nothing");
    let merged_off = merge_coverage_json(&[&goff.export_json()]).expect("merge off only");
    assert!(merged_off.contains("\"enabled\":false"));

    // Mutation controls: tampered definition / schema /
    // malformed / empty all refuse by name.
    let tampered = jb.replace("\"hi\":\"3\"", "\"hi\":\"9\"");
    assert_ne!(tampered, jb);
    let err = merge_coverage_json(&[&ja, &tampered])
        .unwrap_err()
        .to_string();
    assert!(err.contains("definition differs"), "named: {err}");
    let wrong_schema = jb.replace("ratchet.coverage/1", "other/9");
    let err = merge_coverage_json(&[&wrong_schema])
        .unwrap_err()
        .to_string();
    assert!(err.contains("schema"), "named: {err}");
    let err = merge_coverage_json(&["{\"schema\":"])
        .unwrap_err()
        .to_string();
    assert!(err.contains("merge refused"), "named: {err}");
    let err = merge_coverage_json(&[]).unwrap_err().to_string();
    assert!(err.contains("no input"), "named: {err}");
    // Different covergroup refuses.
    let mut other = Covergroup::new("other_cg");
    other
        .add_point(Coverpoint::new("x_cp", "x").bin(Bin::range("lo", 0, 3)))
        .expect("other point");
    let err = merge_coverage_json(&[&ja, &other.export_json()])
        .unwrap_err()
        .to_string();
    assert!(err.contains("does not match"), "named: {err}");
}

#[test]
fn coverage_merge_cli_tool() {
    use std::io::Write;
    use std::process::{Command, Stdio};
    let bin = env!("CARGO_BIN_EXE_ratchet-coverage-merge");
    let dir = std::env::temp_dir().join(format!("ratchet-coverage-merge-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let mut ga = small_group();
    ga.sample(&row(&[("x", 1), ("y", 0)])).expect("a");
    let mut gb = small_group();
    gb.sample(&row(&[("x", 5), ("y", 1)])).expect("b");
    let (ja, jb) = (ga.export_json(), gb.export_json());
    let pa = dir.join("run-a.json");
    let pb = dir.join("run-b.json");
    let pout = dir.join("merged.json");
    std::fs::write(&pa, &ja).expect("write a");
    std::fs::write(&pb, &jb).expect("write b");
    let expected = merge_coverage_json(&[&ja, &jb]).expect("library merge");

    // File inputs -> -o output file, byte-equal to library.
    let status = Command::new(bin)
        .arg("-o")
        .arg(&pout)
        .arg(&pa)
        .arg(&pb)
        .status()
        .expect("run cli");
    assert!(status.success());
    assert_eq!(
        std::fs::read_to_string(&pout).expect("read merged").trim(),
        expected
    );

    // Stdin input -> stdout.
    let mut child = Command::new(bin)
        .arg("-")
        .arg(&pb)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn cli");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(ja.as_bytes())
        .expect("write stdin");
    let out = child.wait_with_output().expect("cli output");
    assert!(out.status.success());
    assert_eq!(
        String::from_utf8(out.stdout).expect("utf8").trim(),
        expected
    );

    // Mutation: tampered definition exits nonzero, named.
    let ptamper = dir.join("tampered.json");
    std::fs::write(&ptamper, jb.replace("\"hi\":\"3\"", "\"hi\":\"9\"")).expect("write tampered");
    let out = Command::new(bin)
        .arg(&pa)
        .arg(&ptamper)
        .output()
        .expect("run cli tampered");
    assert!(!out.status.success());
    let stderr = String::from_utf8(out.stderr).expect("utf8 stderr");
    assert!(stderr.contains("definition differs"), "named: {stderr}");

    // No inputs / missing file: nonzero, named.
    let out = Command::new(bin).output().expect("run cli empty");
    assert!(!out.status.success());
    assert!(String::from_utf8(out.stderr)
        .expect("utf8")
        .contains("no input"));
    let out = Command::new(bin)
        .arg(dir.join("does-not-exist.json"))
        .output()
        .expect("run cli missing");
    assert!(!out.status.success());
    assert!(String::from_utf8(out.stderr)
        .expect("utf8")
        .contains("does-not-exist"));
    let _ = std::fs::remove_dir_all(&dir);
}
