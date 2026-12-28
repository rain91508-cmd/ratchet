//! Formal mutation score (2026-12-28): single-point design
//! mutants discharged against named assertions, survivors
//! classified by bounded equivalence miter.
//! Differential: exhaustive concrete input enumeration over
//! every mutant vs the SMT kill verdict. Mutations of the
//! score itself: weak property set scores below the strong
//! set, equivalent (dead-logic) mutants leave the adjusted
//! denominator, an assumption that disables the mutated
//! cone turns a kill into equivalence within the bound.

use ratchet_formal::mutation::{
    check_mutation_score, check_mutation_score_with, generate_mutants, MutationKind,
    MutationOptions, MutationSiteKind, MutationStatus,
};
use ratchet_formal::prop::{NamedProp, Prop};
use ratchet_formal::smt::{Expr, Sort};
use ratchet_formal::solver::SolverConfig;
use ratchet_formal::solver_gate;
use ratchet_formal::ts::{Assign, TransitionSystem, Var};
use std::collections::{BTreeMap, BTreeSet};

fn int_var(n: &str) -> Expr {
    Expr::int_var(n)
}

fn eq1(n: &str) -> Expr {
    Expr::eq(int_var(n), Expr::int(1))
}

/// grant_q registers req; count increments while en; `dead`
/// and `inv` are unobserved internal logic (their mutants
/// are the equivalent-within-bound class); outputs mirror
/// state (their mutants are observable but no property
/// speaks about them: the survived class).
fn fixture() -> TransitionSystem {
    let mut leaves = BTreeMap::new();
    leaves.insert("req".to_string(), eq1("req"));
    leaves.insert("grant".to_string(), eq1("grant_q"));
    leaves.insert("en".to_string(), eq1("en"));
    leaves.insert("count".to_string(), int_var("count"));
    TransitionSystem {
        name: "mutation-fixture".into(),
        state: vec![
            Var {
                name: "count".into(),
                sort: Sort::Int,
            },
            Var {
                name: "grant_q".into(),
                sort: Sort::Int,
            },
        ],
        inputs: ["req", "en"]
            .iter()
            .map(|n| Var {
                name: n.to_string(),
                sort: Sort::Int,
            })
            .collect(),
        init: vec![
            ("count".into(), Expr::int(0)),
            ("grant_q".into(), Expr::int(0)),
        ],
        step: vec![
            Assign {
                target: "inc".into(),
                sort: Sort::Int,
                expr: Expr::ite(eq1("en"), Expr::int(1), Expr::int(0)),
            },
            Assign {
                target: "dead".into(),
                sort: Sort::Int,
                expr: Expr::add(int_var("count"), Expr::int(0)),
            },
            Assign {
                target: "gate".into(),
                sort: Sort::Bool,
                expr: Expr::and(vec![eq1("en"), eq1("req")]),
            },
            Assign {
                target: "inv".into(),
                sort: Sort::Bool,
                expr: Expr::not(eq1("en")),
            },
        ],
        constraints: vec![],
        next_state: vec![
            ("count".into(), Expr::add(int_var("count"), int_var("inc"))),
            ("grant_q".into(), int_var("req")),
        ],
        post_commit: vec![],
        outputs: vec![
            ("count_out".into(), int_var("count")),
            ("grant_out".into(), int_var("grant_q")),
        ],
        leaves,
        obligations: vec![(
            "count-nonneg".into(),
            Expr::slt(int_var("count"), Expr::int(0)),
        )],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    }
}

fn strong_props() -> Vec<NamedProp> {
    ratchet::sva! {
        census(req, grant, en, count);
        resp: assert property (@(posedge clk) req |=> grant);
        step: assert property (@(posedge clk) en |-> ##1 count == $past(count) + 1);
        nonneg: assert property (@(posedge clk) count >= 0);
    }
}

fn weak_props() -> Vec<NamedProp> {
    ratchet::sva! {
        census(req, grant, en, count);
        resp: assert property (@(posedge clk) req |=> grant);
    }
}

#[test]
fn mutation_generation_shapes() {
    let ts = fixture();
    let mutants = generate_mutants(&ts, &MutationOptions::default());
    assert!(!mutants.is_empty());
    // Stable, unique ids; deterministic regeneration.
    let ids: Vec<&str> = mutants.iter().map(|m| m.id.as_str()).collect();
    let unique: BTreeSet<&str> = ids.iter().copied().collect();
    assert_eq!(ids.len(), unique.len(), "duplicate mutant ids: {ids:?}");
    let again = generate_mutants(&ts, &MutationOptions::default());
    assert_eq!(ids, again.iter().map(|m| m.id.as_str()).collect::<Vec<_>>());
    // Every operator class fires on this fixture.
    let kinds: BTreeSet<MutationKind> = mutants.iter().map(|m| m.kind).collect();
    for kind in MutationKind::all() {
        assert!(
            kinds.contains(&kind),
            "kind {} never generated",
            kind.name()
        );
    }
    // Every site class fires.
    let sites: BTreeSet<MutationSiteKind> = mutants.iter().map(|m| m.site).collect();
    for site in [
        MutationSiteKind::Init,
        MutationSiteKind::Step,
        MutationSiteKind::NextState,
        MutationSiteKind::Output,
    ] {
        assert!(
            sites.contains(&site),
            "site {} never generated",
            site.name()
        );
    }
    // Syntactic dedup: no two mutants of one site carry the
    // identical mutated site expression (ite drop-then and
    // stuck-at-one on `inc` are the same mutant).
    let mut seen = BTreeSet::new();
    for m in &mutants {
        let expr = match m.site {
            MutationSiteKind::Init => format!("{:?}", m.ts.init),
            MutationSiteKind::Step => format!(
                "{:?}",
                m.ts.step
                    .iter()
                    .find(|a| a.target == m.site_name)
                    .map(|a| &a.expr)
            ),
            MutationSiteKind::NextState => format!(
                "{:?}",
                m.ts.next_state
                    .iter()
                    .find(|(n, _)| *n == m.site_name)
                    .map(|(_, e)| e)
            ),
            MutationSiteKind::Output => format!(
                "{:?}",
                m.ts.outputs
                    .iter()
                    .find(|(n, _)| *n == m.site_name)
                    .map(|(_, e)| e)
            ),
        };
        assert!(
            seen.insert(format!("{}:{}:{expr}", m.site.name(), m.site_name)),
            "duplicate mutated expression for {}",
            m.id
        );
        // A mutant actually differs from the original.
        assert_ne!(format!("{:?}", m.ts), format!("{:?}", ts), "{}", m.id);
    }
    // Kind / site filters and the cap.
    let ops = generate_mutants(
        &ts,
        &MutationOptions {
            kinds: vec![MutationKind::OperatorReplacement],
            ..Default::default()
        },
    );
    assert!(!ops.is_empty());
    assert!(ops
        .iter()
        .all(|m| m.kind == MutationKind::OperatorReplacement));
    let outs = generate_mutants(
        &ts,
        &MutationOptions {
            sites: vec![MutationSiteKind::Output],
            ..Default::default()
        },
    );
    assert!(!outs.is_empty());
    assert!(outs.iter().all(|m| m.site == MutationSiteKind::Output));
    let capped = generate_mutants(
        &ts,
        &MutationOptions {
            max_mutants: Some(5),
            ..Default::default()
        },
    );
    assert_eq!(capped.len(), 5);
    assert_eq!(
        capped.iter().map(|m| &m.id).collect::<Vec<_>>(),
        mutants[..5].iter().map(|m| &m.id).collect::<Vec<_>>()
    );
}

/// Concrete violation search over every input sequence:
/// the differential oracle for the SMT kill verdict.
fn brute_force_killed(ts: &TransitionSystem, props: &[NamedProp], depth: usize) -> bool {
    let widths = Prop::ts_leaf_widths(ts);
    let bound: Vec<Prop> = props
        .iter()
        .map(|p| p.prop.bind_leaf_widths(&widths))
        .collect();
    for seq in 0..(1usize << (2 * depth)) {
        let mut state = ts.initial_state();
        let mut rows: Vec<BTreeMap<String, u128>> = Vec::new();
        for t in 0..depth {
            let inputs: BTreeMap<String, u128> = [
                ("req".to_string(), ((seq >> (2 * t)) & 1) as u128),
                ("en".to_string(), ((seq >> (2 * t + 1)) & 1) as u128),
            ]
            .into_iter()
            .collect();
            let (env, next, _outputs, legal, _violated) = ts.eval_tick(&state, &inputs);
            assert!(legal);
            rows.push(
                ts.leaves
                    .iter()
                    .map(|(n, e)| (n.clone(), e.eval(&env)))
                    .collect(),
            );
            state = next;
        }
        for prop in &bound {
            let w = prop.window().expect("bounded fixture prop") as usize;
            for t in 0..depth - w {
                if prop.eval(&rows, t) == Some(false) {
                    return true;
                }
            }
        }
    }
    false
}

#[test]
fn mutation_kill_differential_exhaustive() {
    if !solver_gate("mutation_kill_differential_exhaustive") {
        return;
    }
    let ts = fixture();
    let props = strong_props();
    let depth = 4;
    assert!(
        !brute_force_killed(&ts, &props, depth),
        "baseline must be clean concretely"
    );
    let report = check_mutation_score(&ts, &props, depth).unwrap();
    assert_eq!(report.legs.len(), report.generated);
    assert!(!report.truncated);
    let mutants = generate_mutants(&ts, &MutationOptions::default());
    assert_eq!(mutants.len(), report.legs.len());
    for (mutant, leg) in mutants.iter().zip(report.legs.iter()) {
        assert_eq!(mutant.id, leg.id);
        let brute = brute_force_killed(&mutant.ts, &props, depth);
        let killed = matches!(leg.status, MutationStatus::Killed { .. });
        assert_eq!(
            killed,
            brute,
            "{}: SMT status {} vs exhaustive concrete killed={brute}",
            leg.id,
            leg.status.name()
        );
        assert_ne!(
            leg.status,
            MutationStatus::Unknown,
            "{}: unknown on the small fixture",
            leg.id
        );
    }
    // Dead-logic mutants are equivalent within the bound;
    // output mutants survive observably; the adjusted
    // score excludes the equivalent class.
    assert!(report.equivalent() >= 5, "{}", report.summary());
    assert!(report.survived() >= 6, "{}", report.summary());
    assert!(report.killed() > 0, "{}", report.summary());
    let score = report.score().expect("decided mutants");
    let raw = report.raw_score().expect("mutants");
    assert!(score > raw, "adjusted {score} should exceed raw {raw}");
    assert!(report.summary().contains("mutation score"));
    assert!(report.render().contains("[killed]"));
    // Kill attribution replays: some grant-path mutant is
    // killed by resp by name.
    assert!(
        report.legs.iter().any(|l| matches!(
            &l.status,
            MutationStatus::Killed { by: Some(by), .. } if by == "resp"
        )),
        "no resp-attributed kill:\n{}",
        report.render()
    );
}

#[test]
fn mutation_weak_property_scores_lower() {
    if !solver_gate("mutation_weak_property_scores_lower") {
        return;
    }
    let ts = fixture();
    let strong = check_mutation_score(&ts, &strong_props(), 4).unwrap();
    let weak = check_mutation_score(&ts, &weak_props(), 4).unwrap();
    assert_eq!(strong.legs.len(), weak.legs.len());
    assert!(
        weak.killed() < strong.killed(),
        "weak {} vs strong {}",
        weak.summary(),
        strong.summary()
    );
    assert!(
        weak.score().unwrap() < strong.score().unwrap(),
        "weak {} vs strong {}",
        weak.summary(),
        strong.summary()
    );
    // The count-cone mutant the strong set kills survives
    // the weak set observably.
    let id = "step:inc:root:stuck-at-zero:site-stuck-at-zero";
    let leg = |r: &ratchet_formal::mutation::MutationReport| {
        r.legs.iter().find(|l| l.id == id).unwrap().status.clone()
    };
    assert!(matches!(leg(&strong), MutationStatus::Killed { .. }));
    assert_eq!(leg(&weak), MutationStatus::Survived);
}

#[test]
fn mutation_assumption_disables_cone() {
    if !solver_gate("mutation_assumption_disables_cone") {
        return;
    }
    let ts = fixture();
    let props = ratchet::sva! {
        census(req, grant, en, count);
        no_en: assume property (@(posedge clk) !en);
        resp: assert property (@(posedge clk) req |=> grant);
        step: assert property (@(posedge clk) en |-> ##1 count == $past(count) + 1);
        nonneg: assert property (@(posedge clk) count >= 0);
        cov: cover property (@(posedge clk) req);
    };
    let report = check_mutation_score(&ts, &props, 4).unwrap();
    assert_eq!(report.assumptions, vec!["no_en".to_string()]);
    assert_eq!(report.ignored_covers, vec!["cov".to_string()]);
    // inc stuck at zero dies by `step` when en may rise
    // (weak/strong test); under !en the mutated cone never
    // fires and the mutant is equivalent within the bound.
    let leg = report
        .legs
        .iter()
        .find(|l| l.id == "step:inc:root:stuck-at-zero:site-stuck-at-zero")
        .unwrap();
    assert_eq!(
        leg.status,
        MutationStatus::EquivalentWithinBound,
        "{}",
        report.render()
    );
}

#[test]
fn mutation_refusals_and_obligations() {
    if !solver_gate("mutation_refusals_and_obligations") {
        return;
    }
    let ts = fixture();
    // Baseline already violated: refused by name.
    let bad = ratchet::sva! {
        census(req, grant, en, count);
        always_grant: assert property (@(posedge clk) grant);
    };
    let err = check_mutation_score(&ts, &bad, 4).unwrap_err();
    assert!(err.contains("baseline"), "{err}");
    // No kill criterion.
    let cover_only = ratchet::sva! {
        census(req, grant, en, count);
        cov: cover property (@(posedge clk) req);
    };
    let err = check_mutation_score(&ts, &cover_only, 4).unwrap_err();
    assert!(err.contains("no kill criterion"), "{err}");
    // Liveness criterion refused by name.
    let live = ratchet::sva! {
        census(req, grant, en, count);
        eventually_grant: assert property (@(posedge clk) s_eventually grant);
    };
    let err = check_mutation_score(&ts, &live, 4).unwrap_err();
    assert!(err.contains("liveness"), "{err}");
    // Window wider than the depth refused by name.
    let err = check_mutation_score(&ts, &strong_props(), 1).unwrap_err();
    assert!(err.contains("does not fit"), "{err}");
    // Obligations as the only criterion.
    let options = MutationOptions {
        include_obligations: true,
        max_mutants: Some(4),
        ..Default::default()
    };
    let report =
        check_mutation_score_with(&ts, &cover_only, 4, &options, &SolverConfig::default_pair())
            .unwrap();
    assert_eq!(report.criteria, vec!["obligation:count-nonneg".to_string()]);
    assert_eq!(report.legs.len(), 4);
    assert!(report.truncated);
    assert!(report.generated > 4);
    // Survivor classification off: equivalent class folds
    // into survived, adjusted score drops to raw.
    let options = MutationOptions {
        classify_survivors: false,
        kinds: vec![MutationKind::ConstantPerturbation],
        sites: vec![MutationSiteKind::Step],
        ..Default::default()
    };
    let report = check_mutation_score_with(
        &ts,
        &strong_props(),
        4,
        &options,
        &SolverConfig::default_pair(),
    )
    .unwrap();
    assert_eq!(report.equivalent(), 0);
    assert_eq!(report.score(), report.raw_score());
}
