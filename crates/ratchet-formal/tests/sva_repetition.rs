//! Repetition completion (2026-12-27): consecutive
//! repetition range/zero/unbounded `[*m:n]` / `[*0]` /
//! `[*m:$]` / `[*]` / `[+]`, unbounded delay
//! concatenation `##[*]` / `##[+]` / `##[m:$]`,
//! unbounded non-consecutive `[=n]` / `[=n:$]`, and
//! sequence `and` / `or` with match-end semantics.
//! Also gates the two pre-existing silent divergences
//! found by the syntax audit follow-up: left-associative
//! concatenation chains (`a ##1 b ##1 c` ends c two
//! cycles after a) and sequence-antecedent implication
//! (consequent starts at the antecedent match end).
//! Differential: evaluator vs monitor RTL vs native SVA
//! (Verilator) at the exact deciding cycle for bounded
//! forms; native spelling + weak-pending for unbounded
//! forms; ranking discharge for `[=n]` with mutations.
//! Tool/solver absence is skip-with-lines (failure
//! under the REQUIRE gates).

use ratchet_formal::ltl::prove_nonconsecutive_ranked;
use ratchet_formal::prop::{parse_prop, NamedProp, Prop, PropKind};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::sv::{
    emit_monitor, emit_native_sva, run_tool, tool_gate, BoundClass,
    BoundLeaf, Timing,
};
use ratchet_formal::ts::{TransitionSystem, Var};
use ratchet_formal::solver_gate;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::time::Duration;

fn leaf(name: &str) -> Prop {
    Prop::leaf(name)
}
fn rows(spec: &[&[(&str, u128)]]) -> Vec<BTreeMap<String, u128>> {
    spec.iter()
        .map(|r| r.iter().map(|(k, v)| (k.to_string(), *v)).collect())
        .collect()
}
fn binding(leaf: &str) -> BoundLeaf {
    BoundLeaf {
        leaf: leaf.to_string(),
        class: BoundClass::CalleeCalled,
        sort: Sort::Bv(1),
        width: 1,
        timing: Timing::Comb,
        expr: leaf.to_string(),
        init: 0,
        uninit: false,
    }
}
fn named(name: &str, kind: PropKind, prop: Prop) -> NamedProp {
    NamedProp {
        kind,
        name: Some(name.to_string()),
        prop,
    }
}
fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "ratchet-repetition-{tag}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn repetition_evaluator_match_ends() {
    // a at 0,1,2,3; b at 1,5; c at 2,4,6.
    let trace = rows(&[
        &[("a", 1), ("b", 0), ("c", 0)],
        &[("a", 1), ("b", 1), ("c", 0)],
        &[("a", 1), ("b", 0), ("c", 1)],
        &[("a", 1), ("b", 0), ("c", 0)],
        &[("a", 0), ("b", 0), ("c", 1)],
        &[("a", 0), ("b", 1), ("c", 0)],
        &[("a", 0), ("b", 0), ("c", 1)],
        &[("a", 0), ("b", 0), ("c", 0)],
    ]);
    // [*2:4]: ends after 2, 3, or 4 consecutive a.
    let r = Prop::Repeat(Box::new(leaf("a")), 2, Some(4));
    assert_eq!(r.match_ends(&trace, 0).0, BTreeSet::from([1, 2, 3]));
    assert_eq!(r.eval(&trace, 4), Some(false), "a=0 at attempt");
    // [*0] admits only the empty match; [*0:2] adds ends.
    let z = Prop::Repeat(Box::new(leaf("a")), 0, Some(0));
    assert!(z.admits_empty());
    assert_eq!(z.eval(&trace, 4), Some(true), "empty match unconditional");
    assert!(z.match_ends(&trace, 0).0.is_empty());
    let opt = Prop::Repeat(Box::new(leaf("a")), 0, Some(2));
    assert_eq!(opt.match_ends(&trace, 0).0, BTreeSet::from([0, 1]));
    // Optional element in concatenation:
    // a ##1 b[*0:1] ##1 c. From 0: a@0, b@1 taken,
    // c@2; or b empty (##1 over empty = c@1, c=0).
    // Ends {2}. Mutation: c at 1 instead would end 1.
    let optcat = Prop::Concat(
        Box::new(leaf("a")),
        1,
        Some(1),
        Box::new(Prop::Concat(
            Box::new(Prop::Repeat(Box::new(leaf("b")), 0, Some(1))),
            1,
            Some(1),
            Box::new(leaf("c")),
        )),
    );
    assert_eq!(optcat.match_ends(&trace, 0).0, BTreeSet::from([2]));
    // Multi-cycle operand: (a ##1 b)[*2] needs a,b,a,b
    // on consecutive cycles; here b@1 then a@2, b@3=0.
    let multi = Prop::Repeat(
        Box::new(Prop::Concat(
            Box::new(leaf("a")),
            1,
            Some(1),
            Box::new(leaf("b")),
        )),
        2,
        Some(2),
    );
    assert_eq!(multi.eval(&trace, 0), Some(false));
    let trace2 = rows(&[
        &[("a", 1), ("b", 0)],
        &[("a", 0), ("b", 1)],
        &[("a", 1), ("b", 0)],
        &[("a", 0), ("b", 1)],
        &[("a", 0), ("b", 0)],
    ]);
    assert_eq!(multi.match_ends(&trace2, 0).0, BTreeSet::from([3]));
    // Concatenation chain mutation: a ##1 b ##1 c from
    // trace2-style rows requires c two cycles after a,
    // not one (the pre-2026-12-27 And/Delay desugaring
    // put c at attempt+1).
    let chain = Prop::Concat(
        Box::new(Prop::Concat(
            Box::new(leaf("a")),
            1,
            Some(1),
            Box::new(leaf("b")),
        )),
        1,
        Some(1),
        Box::new(leaf("c")),
    );
    assert_eq!(chain.match_ends(&trace, 0).0, BTreeSet::from([2]));
    // Sequence and: both start together, end at the
    // later end. (a ##1 b) and c[*3] from 0: left ends
    // 1, right needs c@0..2 (c@0=0) -> no match; with
    // a[*2] and (b ##1 c): ends max(1,2)=2. Intersect
    // of the same pair has no common end (mutation).
    let sand = Prop::SeqAnd(
        Box::new(Prop::Repeat(Box::new(leaf("a")), 2, Some(2))),
        Box::new(Prop::Concat(
            Box::new(leaf("b")),
            1,
            Some(1),
            Box::new(leaf("c")),
        )),
    );
    // b@0=0 so right fails from 0; from... b@1, c@2,
    // a[*2] from 1 ends 2: common start 1 ends 2.
    assert_eq!(sand.eval(&trace, 0), Some(false));
    assert_eq!(sand.match_ends(&trace, 1).0, BTreeSet::from([2]));
    // Same pair under and vs intersect: a[*2] ends 1,
    // ##[0:4] c ends 2 and 4. Sequence and ends at the
    // later end {2, 4}; intersect has no common end.
    let pair = || {
        (
            Box::new(Prop::Repeat(Box::new(leaf("a")), 2, Some(2))),
            Box::new(Prop::DelayRange(0, 4, Box::new(leaf("c")))),
        )
    };
    let (l, r) = pair();
    assert_eq!(
        Prop::SeqAnd(l, r).match_ends(&trace, 0).0,
        BTreeSet::from([2, 4]),
        "sequence and: later end"
    );
    let (l, r) = pair();
    assert_eq!(
        Prop::Intersect(l, r).match_ends(&trace, 0).0,
        BTreeSet::new(),
        "intersect: common end only"
    );
    // Sequence or: union of ends; empty branch admits
    // the empty match.
    let sor = Prop::SeqOr(
        Box::new(Prop::Repeat(Box::new(leaf("a")), 0, Some(1))),
        Box::new(Prop::Concat(
            Box::new(leaf("b")),
            1,
            Some(1),
            Box::new(leaf("c")),
        )),
    );
    assert!(sor.admits_empty());
    assert_eq!(sor.match_ends(&trace, 1).0, BTreeSet::from([1, 2]));
    // Empty-match concatenation rules (IEEE 1800):
    // empty ##0 b: no match; empty ##1 b: b at attempt;
    // a ##1 empty: ends at a cycle; empty ##1 empty:
    // no match; empty ##2 empty: length-1 true match.
    let empty = || Prop::Repeat(Box::new(leaf("a")), 0, Some(0));
    let e0 = Prop::Concat(Box::new(empty()), 0, Some(0), Box::new(leaf("b")));
    assert_eq!(e0.eval(&trace, 1), Some(false), "empty ##0 b never matches");
    let e1 = Prop::Concat(Box::new(empty()), 1, Some(1), Box::new(leaf("b")));
    assert_eq!(e1.match_ends(&trace, 1).0, BTreeSet::from([1]));
    let ae = Prop::Concat(Box::new(leaf("a")), 1, Some(1), Box::new(empty()));
    assert_eq!(ae.match_ends(&trace, 0).0, BTreeSet::from([0]));
    let ee1 = Prop::Concat(Box::new(empty()), 1, Some(1), Box::new(empty()));
    assert_eq!(ee1.eval(&trace, 0), Some(false));
    let ee2 = Prop::Concat(Box::new(empty()), 2, Some(2), Box::new(empty()));
    assert_eq!(ee2.match_ends(&trace, 0).0, BTreeSet::from([0]));
    // Antecedent match-end mutation: (a ##1 b) |-> c
    // requires c at the b cycle (1 from attempt 0:
    // c@1=0 -> false), not at the a cycle. |=> c at 2.
    let ante = Prop::Concat(
        Box::new(leaf("a")),
        1,
        Some(1),
        Box::new(leaf("b")),
    );
    let ov = Prop::Overlap(Box::new(ante.clone()), Box::new(leaf("c")));
    assert_eq!(ov.eval(&trace, 0), Some(false), "c at ack cycle 1 is 0");
    let nov = Prop::NonOverlap(Box::new(ante), Box::new(leaf("c")));
    assert_eq!(nov.eval(&trace, 0), Some(true), "c at cycle 2 is 1");
    println!("repetition evaluator: ends, empty rules, chain, antecedent exact");
}

#[test]
fn repetition_unbounded_evaluator() {
    // a at 1,3,6; b at 5; req at 0.
    let trace = rows(&[
        &[("a", 0), ("b", 0), ("req", 1)],
        &[("a", 1), ("b", 0), ("req", 0)],
        &[("a", 0), ("b", 0), ("req", 0)],
        &[("a", 1), ("b", 0), ("req", 0)],
        &[("a", 0), ("b", 0), ("req", 0)],
        &[("a", 0), ("b", 1), ("req", 0)],
        &[("a", 1), ("b", 0), ("req", 0)],
        &[("a", 0), ("b", 0), ("req", 0)],
    ]);
    // [=2]: ends after the 2nd a (3), before the 3rd
    // (6) -- never on the occurrence cycle itself
    // (IEEE; Verilator cover hits at 4, checked).
    let nc = Prop::NonConsecutiveUnbounded(Box::new(leaf("a")), 2, Some(2));
    assert!(nc.is_liveness() && nc.window().is_none());
    assert_eq!(nc.match_ends(&trace, 0).0, BTreeSet::from([4, 5]));
    assert_eq!(nc.eval(&trace, 5), None, "one a left: pending");
    // [=2:$]: ends on any cycle after the 2nd a.
    let nca = Prop::NonConsecutiveUnbounded(Box::new(leaf("a")), 2, None);
    assert_eq!(
        nca.match_ends(&trace, 0).0,
        BTreeSet::from([4, 5, 6, 7])
    );
    // ##[*] / ##[+] / ##[2:$] delay concatenation.
    let dstar = Prop::Concat(Box::new(leaf("req")), 0, None, Box::new(leaf("b")));
    assert!(dstar.is_liveness());
    assert_eq!(dstar.match_ends(&trace, 0).0, BTreeSet::from([5]));
    let dplus = Prop::Concat(Box::new(leaf("req")), 1, None, Box::new(leaf("b")));
    assert_eq!(dplus.match_ends(&trace, 0).0, BTreeSet::from([5]));
    let d2 = Prop::Concat(Box::new(leaf("req")), 2, None, Box::new(leaf("b")));
    assert_eq!(d2.match_ends(&trace, 0).0, BTreeSet::from([5]));
    let d6 = Prop::Concat(Box::new(leaf("req")), 6, None, Box::new(leaf("b")));
    assert_eq!(d6.eval(&trace, 0), None, "b before lo: still pending");
    // [+] / [*]: a[+] from 1 ends 1 (a@2=0 stops);
    // from 0 fails at once (required first repetition);
    // a[*] from 0 is true by the empty match.
    let plus = Prop::Repeat(Box::new(leaf("a")), 1, None);
    assert!(plus.is_liveness());
    assert_eq!(plus.match_ends(&trace, 1).0, BTreeSet::from([1]));
    assert_eq!(plus.eval(&trace, 0), Some(false));
    let star = Prop::Repeat(Box::new(leaf("a")), 0, None);
    assert!(star.admits_empty());
    assert_eq!(star.eval(&trace, 0), Some(true));
    // [*2:$]: two consecutive a required; never here.
    let two = Prop::Repeat(Box::new(leaf("a")), 2, None);
    assert_eq!(two.eval(&trace, 1), Some(false), "a@2=0 breaks run");
    println!("repetition unbounded evaluator: [=n], ##[*], [+]/[*] exact");
}

#[test]
fn repetition_surface_and_refusals() {
    // sva! surface, exact AST.
    let props = ratchet::sva! {
        census(a, b, c);
        r1: cover property (@(posedge clk) a[*2:4]);
        r2: cover property (@(posedge clk) a[*0]);
        r3: cover property (@(posedge clk) a[*]);
        r4: cover property (@(posedge clk) a[+]);
        r5: cover property (@(posedge clk) a[*2:$]);
        d1: cover property (@(posedge clk) a ##[*] b);
        d2: cover property (@(posedge clk) a ##[+] b);
        d3: cover property (@(posedge clk) a ##[2:$] b);
        n1: cover property (@(posedge clk) a[=2]);
        n2: cover property (@(posedge clk) a[=2:$]);
        s1: cover property (@(posedge clk) a[*2] and b ##1 c);
        s2: cover property (@(posedge clk) a or b ##1 c);
        ch: cover property (@(posedge clk) a ##1 b ##1 c);
    };
    let a = || Box::new(leaf("a"));
    assert_eq!(props[0].prop, Prop::Repeat(a(), 2, Some(4)));
    assert_eq!(props[1].prop, Prop::Repeat(a(), 0, Some(0)));
    assert_eq!(props[2].prop, Prop::Repeat(a(), 0, None));
    assert_eq!(props[3].prop, Prop::Repeat(a(), 1, None));
    assert_eq!(props[4].prop, Prop::Repeat(a(), 2, None));
    assert_eq!(
        props[5].prop,
        Prop::Concat(a(), 0, None, Box::new(leaf("b")))
    );
    assert_eq!(
        props[6].prop,
        Prop::Concat(a(), 1, None, Box::new(leaf("b")))
    );
    assert_eq!(
        props[7].prop,
        Prop::Concat(a(), 2, None, Box::new(leaf("b")))
    );
    assert_eq!(
        props[8].prop,
        Prop::NonConsecutiveUnbounded(a(), 2, Some(2))
    );
    assert_eq!(props[9].prop, Prop::NonConsecutiveUnbounded(a(), 2, None));
    assert!(matches!(props[10].prop, Prop::SeqAnd(..)));
    assert!(matches!(props[11].prop, Prop::SeqOr(..)));
    // Chain is left-associative Concat, not And/Delay.
    assert!(matches!(
        &props[12].prop,
        Prop::Concat(l, 1, Some(1), _) if matches!(**l, Prop::Concat(..))
    ));
    for i in [2, 3, 4, 5, 6, 7, 8, 9] {
        assert!(props[i].prop.is_liveness(), "props[{i}] liveness");
    }
    // Combinator surface.
    for (text, want) in [
        ("repeat(a, 2)", Prop::Repeat(a(), 2, Some(2))),
        ("repeat_range(a, 2, 4)", Prop::Repeat(a(), 2, Some(4))),
        ("repeat_unbounded(a, 1)", Prop::Repeat(a(), 1, None)),
        (
            "nonconsecutive_unbounded(a, 2)",
            Prop::NonConsecutiveUnbounded(a(), 2, Some(2)),
        ),
        (
            "nonconsecutive_at_least(a, 2)",
            Prop::NonConsecutiveUnbounded(a(), 2, None),
        ),
        (
            "seq_and(a, b)",
            Prop::SeqAnd(a(), Box::new(leaf("b"))),
        ),
        ("seq_or(a, b)", Prop::SeqOr(a(), Box::new(leaf("b")))),
        (
            "concat(a, 1, b)",
            Prop::Concat(a(), 1, Some(1), Box::new(leaf("b"))),
        ),
        (
            "concat_range(a, 1, 3, b)",
            Prop::Concat(a(), 1, Some(3), Box::new(leaf("b"))),
        ),
        (
            "concat_unbounded(a, 0, b)",
            Prop::Concat(a(), 0, None, Box::new(leaf("b"))),
        ),
    ] {
        let e: syn::Expr = syn::parse_str(text).unwrap();
        assert_eq!(parse_prop(&e).unwrap(), want, "{text}");
    }
    // Named refusals: combinator breadth.
    for (text, needle) in [
        ("repeat_range(a, 4, 2)", "empty"),
        ("repeat(a, 65)", "cap 64"),
        ("repeat(s_eventually(a), 2)", "bounded"),
        ("repeat(repeat_range(a, 0, 2), 2)", "empty"),
        ("nonconsecutive_unbounded(a, 0)", "count 0"),
        ("seq_and(s_eventually(a), b)", "property"),
        ("seq_or(a, always(b))", "property"),
        ("concat(s_eventually(a), 1, b)", "sequence"),
        ("triggered(repeat_range(a, 0, 2))", "bounded nonempty"),
    ] {
        let e: syn::Expr = syn::parse_str(text).unwrap();
        let err = parse_prop(&e).expect_err(text);
        assert!(err.contains(needle), "{text}: {err}");
    }
    // Empty antecedent / delay of empty operand refuse
    // at breadth validation.
    let bad = Prop::Overlap(
        Box::new(Prop::Repeat(a(), 0, Some(2))),
        Box::new(leaf("b")),
    );
    let e = bad.breadth_error().unwrap();
    assert!(e.contains("empty"), "{e}");
    let bad = Prop::Delay(1, Box::new(Prop::Repeat(a(), 0, Some(2))));
    assert!(bad.breadth_error().is_some());
    // Monitor / SMT refuse unbounded forms by name.
    let binds = vec![binding("a"), binding("b")];
    for (name, prop) in [
        ("nc", Prop::NonConsecutiveUnbounded(a(), 2, Some(2))),
        ("plus", Prop::Repeat(a(), 1, None)),
        (
            "dstar",
            Prop::Concat(a(), 0, None, Box::new(leaf("b"))),
        ),
    ] {
        let e = emit_monitor("mon", &named(name, PropKind::Assert, prop.clone()), &binds)
            .err()
            .unwrap();
        assert!(
            e.contains("liveness") || e.contains("unbounded"),
            "{name}: {e}"
        );
    }
    // Native [*] boundary: lo=0 repetition has no
    // native sequence spelling in this route (named
    // refusal); bounded [*0:hi] expands instead.
    let e = emit_native_sva(
        "chk",
        &named("star", PropKind::Cover, Prop::Repeat(a(), 0, None)),
        &binds,
    )
    .err()
    .unwrap();
    assert!(e.contains("[*0:hi]"), "{e}");
    let out = emit_native_sva(
        "chk",
        &named(
            "opt",
            PropKind::Assert,
            Prop::Concat(
                a(),
                1,
                Some(1),
                Box::new(Prop::Repeat(Box::new(leaf("b")), 0, Some(1))),
            ),
        ),
        &binds,
    )
    .unwrap();
    assert!(!out.liveness);
    println!("repetition surface: AST exact, refusals named, [*] native boundary");
}

/// Bounded differential: evaluator vs monitor RTL vs
/// native SVA at the exact deciding cycle (attempt +
/// window), same harness shape as sva_breadth.
#[test]
fn repetition_bounded_differential() {
    let cases: Vec<(&str, Prop, Vec<[u128; 3]>)> = vec![
        (
            "rep_range",
            Prop::Repeat(Box::new(leaf("a")), 2, Some(4)),
            vec![[1,0,0],[1,0,0],[1,0,0],[0,0,0],[1,0,0],[0,0,0],[1,0,0],[1,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]],
        ),
        (
            "opt_concat",
            Prop::Concat(
                Box::new(leaf("a")),
                1,
                Some(1),
                Box::new(Prop::Concat(
                    Box::new(Prop::Repeat(Box::new(leaf("b")), 0, Some(1))),
                    1,
                    Some(1),
                    Box::new(leaf("c")),
                )),
            ),
            vec![[1,1,0],[0,1,1],[1,0,1],[0,0,0],[1,1,0],[0,0,1],[0,1,0],[1,0,0],[0,0,1],[0,0,0],[0,0,0],[0,0,0]],
        ),
        (
            "multi_rep",
            Prop::Repeat(
                Box::new(Prop::Concat(
                    Box::new(leaf("a")),
                    1,
                    Some(1),
                    Box::new(leaf("b")),
                )),
                2,
                Some(2),
            ),
            vec![[1,0,0],[0,1,0],[1,0,0],[0,1,0],[1,1,0],[0,0,0],[1,0,0],[0,1,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]],
        ),
        (
            "seq_and_case",
            Prop::SeqAnd(
                Box::new(Prop::Repeat(Box::new(leaf("a")), 2, Some(2))),
                Box::new(Prop::Concat(
                    Box::new(leaf("b")),
                    1,
                    Some(1),
                    Box::new(leaf("c")),
                )),
            ),
            vec![[1,1,0],[1,0,1],[0,1,0],[1,0,1],[1,1,1],[0,0,0],[1,1,0],[1,0,0],[0,0,1],[0,0,0],[0,0,0],[0,0,0]],
        ),
        (
            "seq_or_case",
            Prop::SeqOr(
                Box::new(Prop::Repeat(Box::new(leaf("a")), 2, Some(3))),
                Box::new(Prop::Concat(
                    Box::new(leaf("b")),
                    1,
                    Some(1),
                    Box::new(leaf("c")),
                )),
            ),
            vec![[1,0,0],[1,1,0],[0,0,1],[0,1,0],[0,0,0],[1,0,1],[1,0,0],[0,1,1],[0,0,0],[0,0,0],[0,0,0],[0,0,0]],
        ),
        (
            "chain",
            Prop::Concat(
                Box::new(Prop::Concat(
                    Box::new(leaf("a")),
                    1,
                    Some(1),
                    Box::new(leaf("b")),
                )),
                1,
                Some(1),
                Box::new(leaf("c")),
            ),
            vec![[1,0,0],[0,1,0],[0,0,1],[1,0,1],[0,1,0],[0,0,0],[1,1,0],[0,0,1],[0,0,0],[0,0,0],[0,0,0],[0,0,0]],
        ),
        (
            "antecedent",
            Prop::Overlap(
                Box::new(Prop::Concat(
                    Box::new(leaf("a")),
                    1,
                    Some(1),
                    Box::new(leaf("b")),
                )),
                Box::new(leaf("c")),
            ),
            vec![[1,0,1],[0,1,0],[1,0,0],[0,1,1],[1,0,0],[0,0,1],[0,1,0],[1,0,1],[0,1,1],[0,0,0],[0,0,0],[0,0,0]],
        ),
    ];
    let binds = vec![binding("a"), binding("b"), binding("c")];
    let cycles = cases.iter().map(|c| c.2.len()).max().unwrap() + 6;
    let mut design = String::new();
    let mut tb = String::new();
    tb.push_str("`timescale 1ns/1ps\nmodule tb;\n    logic clk = 0;\n    logic rst = 1;\n");
    for (i, (name, prop, _)) in cases.iter().enumerate() {
        let named = named(name, PropKind::Assert, prop.clone());
        design.push_str(&emit_monitor(&format!("mon{i}"), &named, &binds).unwrap().sv);
        design.push_str(&emit_native_sva(&format!("chk{i}"), &named, &binds).unwrap().sv);
        tb.push_str(&format!(
            "    logic a{i} = 0, b{i} = 0, c{i} = 0;\n    logic bad{i}, hit{i}, valid{i};\n"
        ));
        let mut leaves = BTreeSet::new();
        prop.leaves(&mut leaves);
        let conns: Vec<String> = leaves
            .iter()
            .map(|l| format!(".in_{l}({l}{i})"))
            .collect();
        let conns = conns.join(", ");
        tb.push_str(&format!(
            "    mon{i} u_mon{i} (.clk(clk), .rst(rst), {conns}, .bad(bad{i}), .hit(hit{i}), .attempt_valid(valid{i}));\n"
        ));
        tb.push_str(&format!(
            "    chk{i} u_chk{i} (.clk(clk), .rst(rst), {conns});\n"
        ));
    }
    tb.push_str("    initial begin\n        #2 clk = 1; #5 clk = 0; rst = 0;\n");
    for cyc in 0..cycles {
        for (i, (_, _, case_rows)) in cases.iter().enumerate() {
            let row = case_rows.get(cyc).copied().unwrap_or([0, 0, 0]);
            tb.push_str(&format!(
                "        a{i} = {}; b{i} = {}; c{i} = {};\n",
                row[0], row[1], row[2]
            ));
        }
        for i in 0..cases.len() {
            tb.push_str(&format!(
                "        #0 $display(\"MON {i} {cyc} bad=%0d hit=%0d valid=%0d\", bad{i}, hit{i}, valid{i});\n"
            ));
        }
        tb.push_str("        #4; #1 clk = 1; #5 clk = 0;\n");
    }
    tb.push_str("        $finish;\n    end\nendmodule\n");
    let Some(verilator) = tool_gate(
        "repetition_bounded_differential",
        "RATCHET_FORMAL_VERILATOR",
        "verilator",
    ) else {
        return;
    };
    let dir = temp_dir("bounded");
    std::fs::write(dir.join("design.sv"), &design).unwrap();
    std::fs::write(dir.join("tb.sv"), &tb).unwrap();
    let build = run_tool(
        &verilator,
        &[
            "--binary", "--assert", "--coverage", "-Wno-fatal",
            "-DRATCHET_NATIVE_SVA_REPORT", "-j", "2",
            "--top-module", "tb", "-Mdir", "obj", "design.sv", "tb.sv",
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
    assert!(run.success, "verilator run failed:\n{}\n{}", run.stdout, run.stderr);
    let mut mon_bad: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); cases.len()];
    let mut sva_fail: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); cases.len()];
    let name_to_case: BTreeMap<&str, usize> = cases
        .iter()
        .enumerate()
        .map(|(i, c)| (c.0, i))
        .collect();
    for line in run.stdout.lines() {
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
        } else if let Some(rest) = line.strip_prefix("RATCHET_SVA_FAIL ") {
            let mut it = rest.split_whitespace();
            let label = it.next().unwrap();
            let cyc: usize = it
                .next()
                .unwrap()
                .strip_prefix("cyc=")
                .unwrap()
                .parse()
                .unwrap();
            sva_fail[name_to_case[label]].insert(cyc);
        }
    }
    for (i, (name, prop, case_rows)) in cases.iter().enumerate() {
        let window = prop.window().unwrap() as usize;
        let mut padded: Vec<BTreeMap<String, u128>> = (0..cycles)
            .map(|cyc| {
                let row = case_rows.get(cyc).copied().unwrap_or([0, 0, 0]);
                BTreeMap::from([
                    ("a".to_string(), row[0]),
                    ("b".to_string(), row[1]),
                    ("c".to_string(), row[2]),
                ])
            })
            .collect();
        padded.extend((0..window + 2).map(|_| {
            BTreeMap::from([
                ("a".to_string(), 0),
                ("b".to_string(), 0),
                ("c".to_string(), 0),
            ])
        }));
        let expected: BTreeSet<usize> = (0..cycles)
            .filter(|&t| t + window < cycles && prop.eval(&padded, t) == Some(false))
            .map(|t| t + window)
            .collect();
        assert_eq!(
            mon_bad[i], expected,
            "case {name}: monitor bad {:?} vs evaluator {:?}",
            mon_bad[i], expected
        );
        assert_eq!(
            sva_fail[i], expected,
            "case {name}: native fail {:?} vs expected bad {:?}",
            sva_fail[i], expected
        );
        println!(
            "repetition differential {name}: monitor bad {:?} == evaluator, native fail {:?}",
            mon_bad[i], sva_fail[i]
        );
    }
}

/// Unbounded native differential: [=n] / ##[*] / [+]
/// spelled natively, cover hits witnessed by Verilator,
/// pending [=n:$] attempt weak (no $finish failure).
#[test]
fn repetition_unbounded_native_differential() {
    let binds = vec![binding("a"), binding("b"), binding("c")];
    let cases = vec![
        named(
            "cov_nc",
            PropKind::Cover,
            Prop::NonConsecutiveUnbounded(Box::new(leaf("a")), 2, Some(2)),
        ),
        named(
            "cov_delay",
            PropKind::Cover,
            Prop::Concat(Box::new(leaf("a")), 0, None, Box::new(leaf("b"))),
        ),
        named(
            "cov_plus",
            PropKind::Cover,
            Prop::Repeat(Box::new(leaf("a")), 1, None),
        ),
        // [=2:$] spells IEEE natively but Verilator
        // 5.055 rejects the $ bound (checked); the
        // pending-weak witness uses exact [=2].
        named(
            "pend",
            PropKind::Assert,
            Prop::NonConsecutiveUnbounded(Box::new(leaf("c")), 2, Some(2)),
        ),
    ];
    let mut design = String::new();
    for (i, case) in cases.iter().enumerate() {
        let out = emit_native_sva(&format!("chk{i}"), case, &binds).unwrap();
        assert!(out.liveness && out.window == u32::MAX, "{}", out.property);
        design.push_str(&out.sv);
    }
    assert!(design.contains("[=2]"), "{design}");
    assert!(design.contains("##[*]"), "{design}");
    assert!(design.contains("[+]"), "{design}");
    // a at 1,3,6; b at 5; c never.
    let trace: [(u128, u128); 8] = [
        (0, 0),
        (1, 0),
        (0, 0),
        (1, 0),
        (0, 0),
        (0, 1),
        (1, 0),
        (0, 0),
    ];
    let mut tb = String::new();
    tb.push_str(
        "`timescale 1ns/1ps\nmodule tb;\n    logic clk = 0; logic rst = 1;\n    logic a = 0, b = 0, c = 0;\n",
    );
    tb.push_str("    chk0 u0 (.clk(clk), .rst(rst), .in_a(a));\n");
    tb.push_str("    chk1 u1 (.clk(clk), .rst(rst), .in_a(a), .in_b(b));\n");
    tb.push_str("    chk2 u2 (.clk(clk), .rst(rst), .in_a(a));\n");
    tb.push_str("    chk3 u3 (.clk(clk), .rst(rst), .in_c(c));\n");
    tb.push_str("    initial begin\n        #2 clk = 1; #5 clk = 0; rst = 0;\n");
    for (av, bv) in trace {
        tb.push_str(&format!(
            "        a = {av}; b = {bv}; #4; #1 clk = 1; #5 clk = 0;\n"
        ));
    }
    tb.push_str("        $finish;\n    end\nendmodule\n");
    let Some(verilator) = tool_gate(
        "repetition_unbounded_native_differential",
        "RATCHET_FORMAL_VERILATOR",
        "verilator",
    ) else {
        return;
    };
    let dir = temp_dir("unbounded");
    std::fs::write(dir.join("design.sv"), &design).unwrap();
    std::fs::write(dir.join("tb.sv"), &tb).unwrap();
    let build = run_tool(
        &verilator,
        &[
            "--binary", "--assert", "--coverage", "-Wno-fatal",
            "-DRATCHET_NATIVE_SVA_REPORT", "-j", "2",
            "--top-module", "tb", "-Mdir", "obj", "design.sv", "tb.sv",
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
    assert!(run.success, "verilator run failed:\n{}\n{}", run.stdout, run.stderr);
    println!("{}", run.stdout);
    let hits = |label: &str| -> BTreeSet<usize> {
        run.stdout
            .lines()
            .filter_map(|l| l.strip_prefix(&format!("RATCHET_SVA_HIT {label} cyc=")))
            .map(|c| c.trim().parse().unwrap())
            .collect()
    };
    assert!(hits("cov_nc").contains(&4), "cov_nc hits {:?}", hits("cov_nc"));
    assert_eq!(hits("cov_delay"), BTreeSet::from([5]));
    assert_eq!(hits("cov_plus"), BTreeSet::from([1, 3, 6]));
    assert!(
        !run.stdout.contains("RATCHET_SVA_FAIL pend"),
        "pending c[=2] is weak: no $finish failure: {}",
        run.stdout
    );
    println!("repetition unbounded native: [=2] hit 4, ##[*] hit 5, [+] hits 1/3/6, pend weak");
}

/// Cyclic counter for ranking: count 3->2->1->0->3,
/// occurrence count == 0, rank count.
fn cyclic_counter_ts() -> TransitionSystem {
    let count = Expr::int_var("count");
    let next = Expr::ite(
        Expr::ugt(count.clone(), Expr::int(0)),
        Expr::sub(count.clone(), Expr::int(1)),
        Expr::int(3),
    );
    TransitionSystem {
        name: "cyclic_counter".into(),
        state: vec![Var {
            name: "count".into(),
            sort: Sort::Int,
        }],
        inputs: vec![],
        init: vec![("count".into(), Expr::int(3))],
        step: vec![],
        constraints: vec![],
        next_state: vec![("count".into(), next)],
        post_commit: vec![],
        outputs: vec![],
        leaves: BTreeMap::new(),
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    }
}

#[test]
fn repetition_nonconsecutive_ranking_and_mutations() {
    if !solver_gate("repetition_nonconsecutive_ranking") {
        return;
    }
    let inv = Expr::and(vec![
        Expr::uge(Expr::int_var("count"), Expr::int(0)),
        Expr::ule(Expr::int_var("count"), Expr::int(3)),
    ]);
    let occurrence = Expr::eq(Expr::int_var("count"), Expr::int(0));
    let rank = Expr::int_var("count");
    let ts = cyclic_counter_ts();
    let proof = prove_nonconsecutive_ranked(
        &ts,
        &inv,
        &occurrence,
        2,
        &rank,
        &Expr::Bool(true),
        None,
    );
    println!("noncons[=2]: {}", proof.summary());
    assert!(proof.proven(), "{}", proof.summary());
    // Count 0 refuses by name in the verdict.
    let proof = prove_nonconsecutive_ranked(
        &ts,
        &inv,
        &occurrence,
        0,
        &rank,
        &Expr::Bool(true),
        None,
    );
    assert!(!proof.proven());
    assert!(
        proof.obligations.iter().any(|o| {
            o.name == "nonconsecutive-count-positive"
                && o.result.0.is_sat()
                && o.result.1.is_sat()
        }),
        "count-0 leg must be SAT on both engines"
    );
    // Mutation: constant rank does not decrease.
    let proof = prove_nonconsecutive_ranked(
        &ts,
        &inv,
        &occurrence,
        2,
        &Expr::int(7),
        &Expr::Bool(true),
        None,
    );
    assert!(!proof.proven());
    assert!(
        proof.obligations.iter().any(|o| {
            o.name == "rank-decreases"
                && (o.result.0.is_sat() || o.result.1.is_sat())
        }),
        "const-rank mutation must be SAT on rank-decreases"
    );
    // Mutation: stuck counter never reaches occurrence.
    let mut stuck = cyclic_counter_ts();
    stuck.next_state = vec![("count".into(), Expr::int_var("count"))];
    let proof = prove_nonconsecutive_ranked(
        &stuck,
        &inv,
        &occurrence,
        1,
        &rank,
        &Expr::Bool(true),
        None,
    );
    assert!(!proof.proven(), "stuck counter must not prove");
    println!("repetition ranking: [=2] proven pair-required, mutations caught");
}
