//! Coverage cluster 2: transition bins, N-way cross, and JSON
//! serialization / merge-from-serialized across runs.

use ratchet_verify::coverage::{
    merge_serialized_runs, Coverpoint, Cross, NCross, SerializableCoverage, Transitions,
};

fn fsm() -> Transitions {
    Transitions::new("fsm", &["idle", "req", "grant", "done"])
        .transition("idle", "req")
        .transition("req", "grant")
        .transition("grant", "done")
        .transition("done", "idle")
        .transition_named("to_idle", "*", "idle")
        .illegal("idle", "grant")
        .ignore("grant", "grant")
}

#[test]
fn transition_hits_wildcard_and_percent() {
    let mut t = fsm();
    // First label only sets prev.
    assert_eq!(t.sample_label("idle").unwrap(), None);
    assert_eq!(
        t.sample_label("req").unwrap(),
        Some(vec!["idle->req".to_string()])
    );
    t.sample_label("grant").unwrap();
    t.sample_label("done").unwrap();
    // done->idle hits both the exact bin and the `*->idle` wildcard.
    let hit = t.sample_label("idle").unwrap().unwrap();
    assert_eq!(hit, vec!["done->idle".to_string(), "to_idle".to_string()]);
    assert_eq!(t.bin_hits("idle->req"), 1);
    assert_eq!(t.bin_hits("to_idle"), 1);
    assert_eq!(t.hit_bins(), 5);
    assert_eq!(t.total_bins(), 5);
    assert_eq!(t.percent(), 100.0);
    assert!(t.unhit_labels().is_empty());
    assert_eq!(t.samples(), 4);
    assert!(t.report_line().contains("5/5 transition bins (100.0%)"));
}

#[test]
fn transition_illegal_ignore_and_reset() {
    let mut t = fsm();
    t.sample_label("idle").unwrap();
    // Illegal transition: named failure, prev still advances.
    let err = t.sample_label("grant").unwrap_err();
    assert_eq!(err, "illegal:idle->grant");
    assert_eq!(t.illegal_hits("illegal:idle->grant"), 1);
    assert_eq!(t.prev(), Some("grant"));
    // Ignored self-transition drops without hitting bins.
    assert_eq!(t.sample_label("grant").unwrap(), None);
    assert_eq!(t.ignored(), 1);
    assert_eq!(t.hit_bins(), 0);
    // Reset breaks the chain: no fabricated grant->idle.
    t.reset();
    assert_eq!(t.sample_label("idle").unwrap(), None);
    assert_eq!(t.bin_hits("to_idle"), 0);
    // Stateless pair sampling does not touch prev.
    assert_eq!(
        t.sample_pair("req", "grant").unwrap(),
        Some(vec!["req->grant".to_string()])
    );
    assert_eq!(t.prev(), Some("idle"));
    // Unknown labels are named errors, not panics/silent drops.
    let err = t.sample_label("bogus").unwrap_err();
    assert!(err.contains("unknown label `bogus`"), "{err}");
}

#[test]
fn transition_illegal_takes_precedence_over_ignore() {
    // Negative control: a pair in both ignore and illegal is a
    // named illegal failure (aligned with Coverpoint).
    let mut t = Transitions::new("fsm", &["a", "b"])
        .transition("a", "b")
        .ignore("a", "b")
        .illegal_named("never", "a", "b");
    t.sample_label("a").unwrap();
    assert_eq!(t.sample_label("b").unwrap_err(), "never");
    assert_eq!(t.ignored(), 0);
    assert_eq!(t.bin_hits("a->b"), 0);
}

#[test]
fn transition_via_coverpoint_unbinned_breaks_chain() {
    let cp = Coverpoint::new("state").bins_for_values(&[0u64, 1, 2]);
    let mut t = Transitions::for_coverpoint("state_t", &cp)
        .transition("0", "1")
        .transition("1", "2");
    t.sample(&cp, &0).unwrap();
    t.sample(&cp, &1).unwrap();
    assert_eq!(t.bin_hits("0->1"), 1);
    // Unbinned value breaks the chain instead of fabricating 1->2.
    assert_eq!(t.sample(&cp, &99).unwrap(), None);
    assert_eq!(t.prev(), None);
    t.sample(&cp, &2).unwrap();
    assert_eq!(t.bin_hits("1->2"), 0);
}

fn cross3() -> NCross {
    NCross::new("op_x_occ_x_mode")
        .axis("op", &["add", "sub"])
        .axis("occ", &["empty", "full"])
        .axis("mode", &["fast", "slow"])
        .ignore(&["add", "full", "*"]) // removes 2 of 8
        .illegal(&["sub", "empty", "slow"]) // removes 1 more
}

#[test]
fn three_way_cross_counts_ignore_illegal_unhit() {
    let mut x = cross3();
    assert_eq!(x.total_bins(), 5);
    // Tuple, vec, array, slice, and label sampling all land.
    x.sample((0, 0, 0)).unwrap(); // add empty fast
    x.sample(vec![0, 0, 1]).unwrap(); // add empty slow
    x.sample([1, 1, 0]).unwrap(); // sub full fast
    x.sample_labels(&["sub", "full", "slow"]).unwrap();
    x.sample((0, 0, 0)).unwrap(); // repeat: count 2, still 4 bins
    assert_eq!(x.hits_for_indices(&[0, 0, 0]), 2);
    assert_eq!(x.hits_for_labels(&["sub", "full", "slow"]), 1);
    assert_eq!(x.hit_bins(), 4);
    assert_eq!(x.percent(), 80.0);
    assert_eq!(x.unhit(), vec![vec!["sub", "empty", "fast"]]);
    assert_eq!(x.unhit_labels(), vec!["sub x empty x fast"]);
    assert!(
        x.report_line().contains("4/5 3-way cross bins (80.0%)"),
        "{}",
        x.report_line()
    );
    // Ignored wildcard combination drops; illegal is named.
    assert_eq!(x.sample_labels(&["add", "full", "fast"]).unwrap(), None);
    assert_eq!(x.ignored(), 1);
    let err = x.sample((1, 0, 1)).unwrap_err();
    assert_eq!(err, "illegal:sub x empty x slow");
    assert_eq!(x.illegal_hits("illegal:sub x empty x slow"), 1);
    assert_eq!(x.hit_bins(), 4);
    // Arity / unknown label / out-of-range index are named errors.
    assert!(x.sample((0, 0)).unwrap_err().contains("expected 3 axes"));
    assert!(x
        .sample_labels(&["add", "empty", "bogus"])
        .unwrap_err()
        .contains("unknown label `bogus` for axis `mode`"));
    assert!(x
        .sample((0, 0, 7))
        .unwrap_err()
        .contains("bin index 7 out of range for axis `mode`"));
}

#[test]
fn ncross_illegal_takes_precedence_over_ignore() {
    let mut x = NCross::new("x")
        .axis("a", &["a0", "a1"])
        .axis("b", &["b0", "b1"])
        .ignore(&["a0", "*"])
        .illegal_named("never", &["a0", "b1"]);
    assert_eq!(x.sample((0, 1)).unwrap_err(), "never");
    assert_eq!(x.ignored(), 0);
    assert_eq!(x.total_bins(), 2); // a1 x {b0,b1}
}

fn op_cp() -> Coverpoint<u64> {
    Coverpoint::new("op")
        .bins_for_values(&[0u64, 1, 2])
        .ignore(|v| *v == 99)
        .illegal("reserved", |v| *v == 3)
}

#[test]
fn coverpoint_json_round_trip_and_load_replaces() {
    let mut cp = op_cp();
    cp.sample(&0).unwrap();
    cp.sample(&0).unwrap();
    cp.sample(&1).unwrap();
    cp.sample(&99).unwrap();
    assert_eq!(cp.sample(&3).unwrap_err(), "reserved");
    let json = cp.to_json();
    assert!(json.contains("\"kind\":\"coverpoint\""), "{json}");

    let mut fresh = op_cp();
    fresh.sample(&2).unwrap();
    fresh.load_json(&json).unwrap(); // replaces, does not add
    assert_eq!(fresh.bin_hits("0"), 2);
    assert_eq!(fresh.bin_hits("1"), 1);
    assert_eq!(fresh.bin_hits("2"), 0);
    assert_eq!(fresh.samples(), 5);
    assert_eq!(fresh.ignored(), 1);
    assert_eq!(fresh.illegal_hits("reserved"), 1);
    assert_eq!(fresh.report_line(), cp.report_line());
    assert_eq!(fresh.to_json(), json); // deterministic round-trip
}

#[test]
fn coverpoint_json_escapes_labels() {
    let make = || {
        Coverpoint::new("weird \"name\"")
            .bin("quo\"te\\back\tslash", |v: &u64| *v == 7)
            .bin("plain", |v: &u64| *v == 8)
    };
    let mut cp = make();
    cp.sample(&7).unwrap();
    let json = cp.to_json();
    let mut fresh = make();
    fresh.load_json(&json).unwrap();
    assert_eq!(fresh.bin_hits("quo\"te\\back\tslash"), 1);
    assert_eq!(fresh.to_json(), json);
}

#[test]
fn merged_report_across_serialized_runs() {
    // Nova gap: caller owns the target coverpoint; serialized
    // runs from separate executions merge into one report.
    let mut run1 = op_cp();
    run1.sample(&0).unwrap();
    run1.sample(&0).unwrap();
    run1.sample(&1).unwrap();
    let mut run2 = op_cp();
    run2.sample(&1).unwrap();
    run2.sample(&2).unwrap();
    assert_eq!(run2.sample(&3).unwrap_err(), "reserved");

    let mut merged = op_cp();
    let report = merge_serialized_runs(&mut merged, &[&run1.to_json(), &run2.to_json()]).unwrap();
    assert_eq!(merged.bin_hits("0"), 2);
    assert_eq!(merged.bin_hits("1"), 2);
    assert_eq!(merged.bin_hits("2"), 1);
    assert_eq!(merged.samples(), 6);
    assert_eq!(merged.illegal_hits("reserved"), 1);
    assert_eq!(merged.percent(), 100.0);
    assert!(report.contains("3/3 bins (100.0%)"), "{report}");
}

#[test]
fn json_shape_mismatch_and_malformed_are_errors_and_atomic() {
    let mut cp = op_cp();
    cp.sample(&0).unwrap();
    let before = cp.to_json();

    // Wrong kind, malformed JSON, trailing garbage.
    assert!(cp.load_json("{\"kind\":\"cross\",\"version\":1}").is_err());
    assert!(cp.load_json("{nope").is_err());
    assert!(cp.load_json(&format!("{before} garbage")).is_err());
    // Same name, different bin labels: shape mismatch, no mutation.
    let mut other = Coverpoint::new("op").bins_for_values(&[0u64, 1, 9]);
    other.sample(&9).unwrap();
    let err = cp.merge_json(&other.to_json()).unwrap_err();
    assert!(err.contains("bin labels differ"), "{err}");
    assert_eq!(cp.to_json(), before);
    // Merge helper names the offending run.
    let mut target = op_cp();
    let err = merge_serialized_runs(&mut target, &[&before, "{bad"]).unwrap_err();
    assert!(err.contains("run 1"), "{err}");
    assert_eq!(target.bin_hits("0"), 1); // run 0 stayed merged
}

#[test]
fn cross_json_round_trip_and_merge() {
    let op = op_cp();
    let occ = Coverpoint::new("occ")
        .bin("empty", |v: &u64| *v == 0)
        .bin("full", |v: &u64| *v >= 4);
    let make = || Cross::new("op_x_occ", &op, &occ).ignore("0", "full");
    let mut run1 = make();
    run1.sample_labels("0", "empty");
    run1.sample_labels("1", "full");
    let mut run2 = make();
    run2.sample_labels("1", "full");
    run2.sample_labels("2", "empty");

    let mut merged = make();
    let report = merge_serialized_runs(&mut merged, &[&run1.to_json(), &run2.to_json()]).unwrap();
    assert_eq!(merged.hits_for("1", "full"), 2);
    assert_eq!(merged.hit_bins(), 3);
    assert_eq!(merged.total_bins(), 5);
    assert_eq!(merged.samples(), 4);
    assert!(report.contains("3/5 cross bins (60.0%)"), "{report}");
    assert_eq!(merged.unhit_labels(), vec!["1xempty", "2xfull"]);

    let mut fresh = make();
    fresh.load_json(&merged.to_json()).unwrap();
    assert_eq!(fresh.to_json(), merged.to_json());
    // A serialized hit in an ignored combination is refused.
    let bad = merged
        .to_json()
        .replace("\"a\":\"0\",\"b\":\"empty\"", "\"a\":\"0\",\"b\":\"full\"");
    assert!(fresh.load_json(&bad).is_err());
}

#[test]
fn transitions_json_round_trip_prev_and_merge() {
    let mut run1 = fsm();
    for s in ["idle", "req", "grant"] {
        run1.sample_label(s).unwrap();
    }
    let json = run1.to_json();
    // Load restores prev, so the sequence resumes mid-flight.
    let mut resumed = fsm();
    resumed.load_json(&json).unwrap();
    assert_eq!(resumed.prev(), Some("grant"));
    resumed.sample_label("done").unwrap();
    assert_eq!(resumed.bin_hits("grant->done"), 1);
    assert_eq!(resumed.bin_hits("idle->req"), 1);

    let mut run2 = fsm();
    for s in ["grant", "done", "idle"] {
        run2.sample_label(s).unwrap();
    }
    let mut merged = fsm();
    let report = merge_serialized_runs(&mut merged, &[&json, &run2.to_json()]).unwrap();
    assert_eq!(merged.bin_hits("req->grant"), 1);
    assert_eq!(merged.bin_hits("grant->done"), 1);
    assert_eq!(merged.bin_hits("to_idle"), 1);
    assert_eq!(merged.hit_bins(), 5);
    assert!(report.contains("5/5 transition bins (100.0%)"), "{report}");
    // Merge does not import a prev label.
    assert_eq!(merged.prev(), None);
}

#[test]
fn ncross_json_round_trip_and_merge() {
    let mut run1 = cross3();
    run1.sample((0, 0, 0)).unwrap();
    run1.sample((1, 1, 0)).unwrap();
    assert!(run1.sample((1, 0, 1)).is_err()); // illegal, counted
    let mut run2 = cross3();
    run2.sample((0, 0, 0)).unwrap();
    run2.sample_labels(&["sub", "full", "slow"]).unwrap();

    let mut merged = cross3();
    let report = merge_serialized_runs(&mut merged, &[&run1.to_json(), &run2.to_json()]).unwrap();
    assert_eq!(merged.hits_for_indices(&[0, 0, 0]), 2);
    assert_eq!(merged.hit_bins(), 3);
    assert_eq!(merged.illegal_hits("illegal:sub x empty x slow"), 1);
    assert!(report.contains("3/5 3-way cross bins (60.0%)"), "{report}");

    let mut fresh = cross3();
    fresh.load_json(&merged.to_json()).unwrap();
    assert_eq!(fresh.to_json(), merged.to_json());
    assert_eq!(fresh.unhit_labels(), merged.unhit_labels());

    // In-memory merge agrees with serialized merge.
    let mut in_mem = cross3();
    in_mem.merge(&run1).unwrap();
    in_mem.merge(&run2).unwrap();
    assert_eq!(in_mem.to_json(), merged.to_json());
}

#[test]
fn serializable_trait_object_free_generic_use() {
    // The trait is usable generically without importing inherent
    // methods' types beyond construction.
    fn round_trip<C: SerializableCoverage>(c: &C, fresh: &mut C) {
        fresh.load_json(&c.to_json()).unwrap();
        assert_eq!(fresh.report_line(), c.report_line());
    }
    let mut t = fsm();
    t.sample_label("idle").unwrap();
    t.sample_label("req").unwrap();
    round_trip(&t, &mut fsm());
    let mut x = cross3();
    x.sample((0, 0, 0)).unwrap();
    round_trip(&x, &mut cross3());
}
