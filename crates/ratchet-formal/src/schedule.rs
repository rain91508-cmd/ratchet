//! C4 — per-design schedule-invariance checking.
//!
//! Theorem checked, exactly: for one encoded component
//! specialization, every legal linear extension of the
//! derived schedule DAG (next RAW + vis-generated + accepted
//! order witnesses) produces identical observables and next
//! boundary state from identical boundary pre-state and
//! identical inputs, on executions that are legal and
//! fault-free under both orders compared. Observables are
//! callee readiness + returns, caller call/try_call attempt
//! conditions and argument leaves, and the post-COMMIT
//! snapshot; next state is every boundary leaf.
//!
//! Formulation: adjacent-pair commutativity as the primary
//! proof, two-order miter as cross-check.
//!
//! - For every incomparable action pair (i, j) in the DAG,
//!   encode the two-action subset i;j and j;i from an
//!   arbitrary mid-tick leaf state (COMMIT skipped) and
//!   prove the miter UNSAT under the auto-invariant, both
//!   orders' legality constraints, and no obligation
//!   violated in either order. Quantifying over arbitrary
//!   leaf state (a superset of reachable intermediate
//!   states) is what makes the composition argument sound:
//!   any two linear extensions are connected by adjacent
//!   transpositions of incomparable actions, each swap is
//!   an instance of a checked pair at whatever intermediate
//!   state the prefix produced, and COMMIT is fixed before
//!   ONCE. The auto-invariant hypothesis holds at every
//!   swap point: COMMIT clears consumed flags and does not
//!   change batch occupancy, so it preserves the invariant
//!   by construction, and a separate single-action
//!   preservation check per action (legal + fault-free
//!   execution preserves it) covers every ONCE prefix; pair
//!   queries also assert preservation across the pair. The
//!   induction over swaps therefore stays inside the
//!   hypothesis.
//! - The two-order miter (elaborator order vs reversed
//!   tie-break extension, full tick) proves only that pair
//!   of extensions; it is a differential cross-check on the
//!   commutativity formulation, not the theorem.
//!
//! What this does not prove: the general elaborator theorem
//! (all designs, all parameterizations), legality/fault
//! equivalence for executions illegal or faulting under one
//! order (readiness equality is checked, so a called input
//! whose legality differs is a divergence; an uncalled
//! action's internal faults are excluded by the fault-free
//! hypothesis), and anything about COMMIT order (fixed by
//! construction, declaration order within a component).

use crate::encode::{encode, EncodeConfig, Encoded, ScheduleDag};
use crate::smt::{Expr, Query, SolverResult, Verdict};
use crate::solver::SolverConfig;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
pub enum ScheduleVerdict {
    Proven,
    Divergent {
        model: BTreeMap<String, u128>,
        divergences: Vec<String>,
    },
    Unknown,
}

impl ScheduleVerdict {
    pub fn name(&self) -> &'static str {
        match self {
            ScheduleVerdict::Proven => "proven",
            ScheduleVerdict::Divergent { .. } => "DIVERGENT",
            ScheduleVerdict::Unknown => "Unknown",
        }
    }
    pub fn is_proven(&self) -> bool {
        matches!(self, ScheduleVerdict::Proven)
    }
}

#[derive(Clone, Debug)]
pub struct ScheduleMiterResult {
    pub verdict: ScheduleVerdict,
    pub results: Vec<SolverResult>,
    pub order_a: Vec<usize>,
    pub order_b: Vec<usize>,
}

impl ScheduleMiterResult {
    pub fn times(&self) -> String {
        self.results
            .iter()
            .map(|r| format!("{} {:.2}s", r.solver, r.elapsed.as_secs_f64()))
            .collect::<Vec<_>>()
            .join(", ")
    }
}

/// A legal linear extension of the DAG. `reverse` picks the
/// largest display name among ready actions (maximally
/// different tie-break from the encoder's smallest-first).
pub fn legal_extension(dag: &ScheduleDag, reverse: bool) -> Vec<usize> {
    let n = dag.actions.len();
    let mut done = vec![false; n];
    let mut order = Vec::new();
    while order.len() < n {
        let mut ready: Vec<usize> = (0..n)
            .filter(|&i| !done[i] && !dag.edges.iter().any(|&(a, b)| b == i && !done[a]))
            .collect();
        ready.sort_by(|&a, &b| dag.actions[a].display.cmp(&dag.actions[b].display));
        let next = if reverse {
            *ready.last().expect("DAG has a ready action")
        } else {
            *ready.first().expect("DAG has a ready action")
        };
        done[next] = true;
        order.push(next);
    }
    order
}

/// Action pairs the DAG leaves unordered (no path either
/// way): exactly the pairs an adjacent transposition in
/// some linear extension can swap.
pub fn incomparable_pairs(dag: &ScheduleDag) -> Vec<(usize, usize)> {
    let n = dag.actions.len();
    let mut reach = vec![vec![false; n]; n];
    for &(a, b) in &dag.edges {
        reach[a][b] = true;
    }
    for k in 0..n {
        for i in 0..n {
            if reach[i][k] {
                for j in 0..n {
                    if reach[k][j] {
                        reach[i][j] = true;
                    }
                }
            }
        }
    }
    let mut out = Vec::new();
    for i in 0..n {
        for j in (i + 1)..n {
            if !reach[i][j] && !reach[j][i] {
                out.push((i, j));
            }
        }
    }
    out
}

type CallerKey = (String, String, String, Option<usize>, usize);

fn caller_keys(enc: &Encoded) -> Vec<CallerKey> {
    let mut counts: BTreeMap<(String, String, String, Option<usize>), usize> = BTreeMap::new();
    enc.caller_sites
        .iter()
        .map(|s| {
            let base = (s.action.clone(), s.field.clone(), s.op.clone(), s.elem);
            let occ = counts.entry(base.clone()).or_insert(0);
            let key = (base.0, base.1, base.2, base.3, *occ);
            *occ += 1;
            key
        })
        .collect()
}

struct Miter {
    query: Query,
    divergences: Vec<(String, Expr)>,
    /// Side-B input name -> side-A input name (caller-site
    /// numbering is lowering-order dependent; identity is
    /// by containing action + field + op + element).
    input_map_b: BTreeMap<String, String>,
}

fn build_miter(a: &Encoded, b: &Encoded) -> Result<Miter, String> {
    let state_a: BTreeMap<&str, _> =
        a.ts.state
            .iter()
            .map(|v| (v.name.as_str(), v.sort))
            .collect();
    let state_b: BTreeMap<&str, _> =
        b.ts.state
            .iter()
            .map(|v| (v.name.as_str(), v.sort))
            .collect();
    if state_a != state_b {
        return Err(format!(
            "schedule miter: boundary state mismatch ({} vs {} leaves; named refusal)",
            state_a.len(),
            state_b.len()
        ));
    }
    // Caller-site identity mapping B -> A.
    let keys_a = caller_keys(a);
    let keys_b = caller_keys(b);
    let index_a: BTreeMap<&CallerKey, usize> =
        keys_a.iter().enumerate().map(|(i, k)| (k, i)).collect();
    let mut input_map_b: BTreeMap<String, String> = BTreeMap::new();
    let mut matched_sites: Vec<(usize, usize)> = Vec::new();
    for (bi, key) in keys_b.iter().enumerate() {
        let ai = index_a.get(key).copied().ok_or_else(|| {
            format!("schedule miter: caller site {key:?} has no counterpart (named refusal)")
        })?;
        matched_sites.push((ai, bi));
        input_map_b.insert(
            b.caller_sites[bi].ok_input.clone(),
            a.caller_sites[ai].ok_input.clone(),
        );
        for (suffix, input_b, _) in &b.caller_sites[bi].ret_inputs {
            let input_a = a.caller_sites[ai]
                .ret_inputs
                .iter()
                .find(|(s, _, _)| s == suffix)
                .map(|(_, n, _)| n.clone())
                .ok_or_else(|| {
                    format!("schedule miter: caller ret leaf {suffix} unmatched (named refusal)")
                })?;
            input_map_b.insert(input_b.clone(), input_a);
        }
    }
    if matched_sites.len() != a.caller_sites.len() {
        return Err("schedule miter: caller site count mismatch (named refusal)".to_string());
    }
    let inputs_a: BTreeMap<&str, _> =
        a.ts.inputs
            .iter()
            .map(|v| (v.name.as_str(), v.sort))
            .collect();
    let inputs_b: BTreeMap<String, _> =
        b.ts.inputs
            .iter()
            .map(|v| {
                (
                    input_map_b
                        .get(&v.name)
                        .cloned()
                        .unwrap_or_else(|| v.name.clone()),
                    v.sort,
                )
            })
            .collect();
    if inputs_a.len() != inputs_b.len() || inputs_a.iter().any(|(n, s)| inputs_b.get(*n) != Some(s))
    {
        return Err(
            "schedule miter: input mismatch after caller-site mapping (named refusal)".to_string(),
        );
    }

    let rename_side =
        |enc: &Encoded, prefix: &str, map_inputs: bool| -> Box<dyn Fn(&str) -> String> {
            let internals: BTreeSet<String> =
                enc.ts.step.iter().map(|s| s.target.clone()).collect();
            let prefix = prefix.to_string();
            let input_map = input_map_b.clone();
            Box::new(move |n: &str| {
                if internals.contains(n) {
                    format!("{prefix}{n}")
                } else if map_inputs {
                    input_map.get(n).cloned().unwrap_or_else(|| n.to_string())
                } else {
                    n.to_string()
                }
            })
        };
    let ra = rename_side(a, "sched_a:", false);
    let rb = rename_side(b, "sched_b:", true);

    let mut q = Query::new();
    for (enc, r) in [(a, &ra), (b, &rb)] {
        for assign in &enc.ts.step {
            q.assert(Expr::eq(
                Expr::var(r(&assign.target), assign.sort),
                assign.expr.rename(r.as_ref()),
            ));
        }
        for c in &enc.ts.constraints {
            q.assert(c.rename(r.as_ref()));
        }
        for (_, bad) in &enc.ts.obligations {
            q.assert(bad.rename(r.as_ref()).not());
        }
        if let Some(inv) = &enc.ts.auto_invariant {
            q.assert(inv.rename(r.as_ref()));
        }
    }

    let mut divergences: Vec<(String, Expr)> = Vec::new();
    let mut compare = |name: String, ea: &Expr, eb: &Expr| {
        divergences.push((
            name,
            Expr::eq(ea.rename(ra.as_ref()), eb.rename(rb.as_ref())).not(),
        ));
    };
    let outputs_a: BTreeMap<&str, &Expr> =
        a.ts.outputs.iter().map(|(n, e)| (n.as_str(), e)).collect();
    let outputs_b: BTreeMap<&str, &Expr> =
        b.ts.outputs.iter().map(|(n, e)| (n.as_str(), e)).collect();
    if outputs_a.keys().collect::<Vec<_>>() != outputs_b.keys().collect::<Vec<_>>() {
        return Err("schedule miter: output mismatch (named refusal)".to_string());
    }
    for (n, ea) in &outputs_a {
        compare(format!("output {n}"), ea, outputs_b[n]);
    }
    let rdy_a: BTreeMap<&str, &Expr> = a
        .methods
        .iter()
        .map(|m| (m.base.as_str(), &m.rdy))
        .collect();
    let rdy_b: BTreeMap<&str, &Expr> = b
        .methods
        .iter()
        .map(|m| (m.base.as_str(), &m.rdy))
        .collect();
    if rdy_a.keys().collect::<Vec<_>>() != rdy_b.keys().collect::<Vec<_>>() {
        return Err("schedule miter: callee readiness mismatch (named refusal)".to_string());
    }
    for (n, ea) in &rdy_a {
        compare(format!("rdy {n}"), ea, rdy_b[n]);
    }
    for &(ai, bi) in &matched_sites {
        let (sa, sb) = (&a.caller_sites[ai], &b.caller_sites[bi]);
        if sa.op == "rdy" {
            continue;
        }
        compare(
            format!("caller attempt {} {} {}", sa.action, sa.field, sa.op),
            &sa.attempt,
            &sb.attempt,
        );
        let args_b: BTreeMap<&str, &Expr> =
            sb.arg_leaves.iter().map(|(s, e)| (s.as_str(), e)).collect();
        for (suffix, ea) in &sa.arg_leaves {
            if let Some(eb) = args_b.get(suffix.as_str()) {
                compare(
                    format!("caller arg {} {} {}{}", sa.action, sa.field, sa.op, suffix),
                    ea,
                    eb,
                );
            }
        }
    }
    let next_a: BTreeMap<&str, &Expr> =
        a.ts.next_state
            .iter()
            .map(|(n, e)| (n.as_str(), e))
            .collect();
    let next_b: BTreeMap<&str, &Expr> =
        b.ts.next_state
            .iter()
            .map(|(n, e)| (n.as_str(), e))
            .collect();
    for (n, ea) in &next_a {
        compare(format!("next {n}"), ea, next_b[n]);
    }
    let post_a: BTreeMap<&str, &Expr> =
        a.ts.post_commit
            .iter()
            .map(|(n, e)| (n.as_str(), e))
            .collect();
    let post_b: BTreeMap<&str, &Expr> =
        b.ts.post_commit
            .iter()
            .map(|(n, e)| (n.as_str(), e))
            .collect();
    for (n, ea) in &post_a {
        if let Some(eb) = post_b.get(n) {
            compare(format!("post-commit {n}"), ea, eb);
        }
    }
    // Auto-invariant preservation across the compared
    // execution (the swap induction hypothesis): the next
    // boundary state must still satisfy it. Stated over
    // next-state expressions of side A (equal to side B
    // wherever the miter is UNSAT).
    if let Some(inv) = &a.ts.auto_invariant {
        divergences.push((
            "auto-invariant preservation".to_string(),
            substitute_state(inv, &next_a, ra.as_ref()).not(),
        ));
    }
    q.assert(Expr::or(
        divergences.iter().map(|(_, e)| e.clone()).collect(),
    ));
    Ok(Miter {
        query: q,
        divergences,
        input_map_b,
    })
}

/// Invariant expression with boundary-state variables
/// replaced by side-A next-state expressions (renamed).
fn substitute_state(
    inv: &Expr,
    next: &BTreeMap<&str, &Expr>,
    rename: &dyn Fn(&str) -> String,
) -> Expr {
    match inv {
        Expr::Var(n, _) => match next.get(n.as_str()) {
            Some(e) => e.rename(rename),
            None => inv.clone(),
        },
        Expr::Not(x) => substitute_state(x, next, rename).not(),
        Expr::And(xs) => Expr::and(
            xs.iter()
                .map(|x| substitute_state(x, next, rename))
                .collect(),
        ),
        Expr::Or(xs) => Expr::or(
            xs.iter()
                .map(|x| substitute_state(x, next, rename))
                .collect(),
        ),
        Expr::Implies(x, y) => Expr::implies(
            substitute_state(x, next, rename),
            substitute_state(y, next, rename),
        ),
        Expr::Eq(x, y) => Expr::eq(
            substitute_state(x, next, rename),
            substitute_state(y, next, rename),
        ),
        Expr::Ite(c, x, y) => Expr::ite(
            substitute_state(c, next, rename),
            substitute_state(x, next, rename),
            substitute_state(y, next, rename),
        ),
        Expr::BvBin(op, x, y) => Expr::BvBin(
            op,
            Box::new(substitute_state(x, next, rename)),
            Box::new(substitute_state(y, next, rename)),
        ),
        Expr::BvCmp(op, x, y) => Expr::BvCmp(
            op,
            Box::new(substitute_state(x, next, rename)),
            Box::new(substitute_state(y, next, rename)),
        ),
        Expr::BvNot(x) => {
            Expr::BvNot(Box::new(substitute_state(x, next, rename)))
        }
        Expr::BvNeg(x) => {
            Expr::BvNeg(Box::new(substitute_state(x, next, rename)))
        }
        Expr::ZExt(x, w) => {
            Expr::ZExt(Box::new(substitute_state(x, next, rename)), *w)
        }
        Expr::SExt(x, w) => {
            Expr::SExt(Box::new(substitute_state(x, next, rename)), *w)
        }
        Expr::Extract(x, hi, lo) => Expr::Extract(
            Box::new(substitute_state(x, next, rename)),
            *hi,
            *lo,
        ),
        Expr::Concat(x, y) => Expr::Concat(
            Box::new(substitute_state(x, next, rename)),
            Box::new(substitute_state(y, next, rename)),
        ),
        other => other.clone(),
    }
}

/// Discharge one schedule miter (two encodings of the same
/// component under two action orders) under the solver
/// configuration. UNSAT on every definite engine = proven
/// for this pair of orders; SAT = divergent with witness.
pub fn check_miter(
    a: &Encoded,
    b: &Encoded,
    solver: &SolverConfig,
) -> Result<ScheduleMiterResult, String> {
    let miter = build_miter(a, b)?;
    let results = solver.check(&miter.query)?;
    let verdict = if results.iter().all(|r| r.is_unsat()) {
        ScheduleVerdict::Proven
    } else if let Some(sat) = results.iter().find(|r| r.is_sat()) {
        let model = match &sat.verdict {
            Verdict::Sat(m) => m.clone(),
            _ => unreachable!(),
        };
        let mut env = model.clone();
        for (_, e) in &miter.divergences {
            let mut fv = BTreeMap::new();
            e.free_vars(&mut fv);
            for n in fv.keys() {
                env.entry(n.clone()).or_insert(0);
            }
        }
        let divergences = miter
            .divergences
            .iter()
            .filter(|(_, e)| e.eval(&env) != 0)
            .map(|(n, _)| n.clone())
            .collect();
        ScheduleVerdict::Divergent { model, divergences }
    } else {
        ScheduleVerdict::Unknown
    };
    Ok(ScheduleMiterResult {
        verdict,
        results,
        order_a: a.schedule_dag.order.clone(),
        order_b: b.schedule_dag.order.clone(),
    })
}

/// Two-order check: base encoding vs the same component
/// encoded under `order_b` (validated legal extension).
/// Proves this pair of extensions only.
pub fn check_two_orders(
    sources: &[&str],
    cfg: &EncodeConfig,
    order_b: Vec<usize>,
    solver: &SolverConfig,
) -> Result<ScheduleMiterResult, String> {
    let a = encode(sources, cfg)?;
    let mut cfg_b = cfg.clone();
    cfg_b.schedule_order = Some(order_b);
    cfg_b.schedule_subset = false;
    let b = encode(sources, &cfg_b)?;
    check_miter(&a, &b, solver)
}

/// Pair commutativity: two-action subsets i;j vs j;i from
/// arbitrary mid-tick leaf state.
pub fn check_pair_commutativity(
    sources: &[&str],
    cfg: &EncodeConfig,
    pair: (usize, usize),
    solver: &SolverConfig,
) -> Result<ScheduleMiterResult, String> {
    let mut cfg_a = cfg.clone();
    cfg_a.schedule_order = Some(vec![pair.0, pair.1]);
    cfg_a.schedule_subset = true;
    let mut cfg_b = cfg.clone();
    cfg_b.schedule_order = Some(vec![pair.1, pair.0]);
    cfg_b.schedule_subset = true;
    let a = encode(sources, &cfg_a)?;
    let b = encode(sources, &cfg_b)?;
    check_miter(&a, &b, solver)
}

#[derive(Clone, Debug)]
pub struct ScheduleInvarianceReport {
    pub actions: usize,
    pub edges: usize,
    pub pairs: Vec<((usize, usize), ScheduleMiterResult)>,
    /// Single-action auto-invariant preservation, per action
    /// index (the swap-induction hypothesis discharge).
    pub preservation: Vec<(usize, ScheduleMiterResult)>,
    pub reverse: Option<ScheduleMiterResult>,
}

impl ScheduleInvarianceReport {
    pub fn verdict(&self) -> ScheduleVerdict {
        let mut unknown = false;
        for (_, r) in &self.pairs {
            match &r.verdict {
                ScheduleVerdict::Divergent { .. } => return r.verdict.clone(),
                ScheduleVerdict::Unknown => unknown = true,
                ScheduleVerdict::Proven => {}
            }
        }
        for (_, r) in &self.preservation {
            match &r.verdict {
                ScheduleVerdict::Divergent { .. } => return r.verdict.clone(),
                ScheduleVerdict::Unknown => unknown = true,
                ScheduleVerdict::Proven => {}
            }
        }
        if let Some(r) = &self.reverse {
            match &r.verdict {
                ScheduleVerdict::Divergent { .. } => return r.verdict.clone(),
                ScheduleVerdict::Unknown => unknown = true,
                ScheduleVerdict::Proven => {}
            }
        }
        if unknown {
            ScheduleVerdict::Unknown
        } else {
            ScheduleVerdict::Proven
        }
    }
    pub fn total_solver_secs(&self) -> f64 {
        let pair_secs: f64 = self
            .pairs
            .iter()
            .flat_map(|(_, r)| r.results.iter())
            .map(|r| r.elapsed.as_secs_f64())
            .sum();
        let rev_secs: f64 = self
            .reverse
            .iter()
            .flat_map(|r| r.results.iter())
            .map(|r| r.elapsed.as_secs_f64())
            .sum();
        let pres_secs: f64 = self
            .preservation
            .iter()
            .flat_map(|(_, r)| r.results.iter())
            .map(|r| r.elapsed.as_secs_f64())
            .sum();
        pair_secs + rev_secs + pres_secs
    }
}

/// Full per-design check: commutativity for every
/// incomparable pair, plus (optionally) the reversed
/// tie-break two-order cross-check when it differs from
/// the elaborator order.
pub fn check_schedule_invariance(
    sources: &[&str],
    cfg: &EncodeConfig,
    solver: &SolverConfig,
    include_reverse: bool,
) -> Result<ScheduleInvarianceReport, String> {
    let base = encode(sources, cfg)?;
    let dag = base.schedule_dag.clone();
    let mut pairs = Vec::new();
    for pair in incomparable_pairs(&dag) {
        let r = check_pair_commutativity(sources, cfg, pair, solver)?;
        pairs.push((pair, r));
    }
    // Single-action auto-invariant preservation: subset
    // self-miter, whose only satisfiable divergence is the
    // preservation clause.
    let mut preservation = Vec::new();
    for i in 0..dag.actions.len() {
        let mut cfg_i = cfg.clone();
        cfg_i.schedule_order = Some(vec![i]);
        cfg_i.schedule_subset = true;
        let enc_i = encode(sources, &cfg_i)?;
        let r = check_miter(&enc_i, &enc_i, solver)?;
        preservation.push((i, r));
    }
    let reverse = if include_reverse {
        let rev = legal_extension(&dag, true);
        if rev != dag.order {
            Some(check_two_orders(sources, cfg, rev, solver)?)
        } else {
            None
        }
    } else {
        None
    };
    Ok(ScheduleInvarianceReport {
        actions: dag.actions.len(),
        edges: dag.edges.len(),
        pairs,
        preservation,
        reverse,
    })
}

/// Concrete replay of a divergent witness under both
/// encodings: same boundary state and inputs (caller-site
/// inputs mapped by identity), evaluated tick by tick.
pub struct ScheduleReplay {
    pub state: BTreeMap<String, u128>,
    pub inputs_a: BTreeMap<String, u128>,
    pub inputs_b: BTreeMap<String, u128>,
    pub next_a: BTreeMap<String, u128>,
    pub next_b: BTreeMap<String, u128>,
    pub outputs_a: BTreeMap<String, u128>,
    pub outputs_b: BTreeMap<String, u128>,
    pub rdy_a: BTreeMap<String, u128>,
    pub rdy_b: BTreeMap<String, u128>,
    pub legal_a: bool,
    pub legal_b: bool,
    pub violated_a: Vec<String>,
    pub violated_b: Vec<String>,
}

pub fn replay_divergence(
    a: &Encoded,
    b: &Encoded,
    model: &BTreeMap<String, u128>,
) -> Result<ScheduleReplay, String> {
    let miter = build_miter(a, b)?;
    let state: BTreeMap<String, u128> =
        a.ts.state
            .iter()
            .map(|v| (v.name.clone(), model.get(&v.name).copied().unwrap_or(0)))
            .collect();
    let inputs_a: BTreeMap<String, u128> =
        a.ts.inputs
            .iter()
            .map(|v| (v.name.clone(), model.get(&v.name).copied().unwrap_or(0)))
            .collect();
    let inputs_b: BTreeMap<String, u128> =
        b.ts.inputs
            .iter()
            .map(|v| {
                let a_name = miter
                    .input_map_b
                    .get(&v.name)
                    .cloned()
                    .unwrap_or_else(|| v.name.clone());
                (v.name.clone(), inputs_a.get(&a_name).copied().unwrap_or(0))
            })
            .collect();
    let (env_a, next_a, outputs_a, legal_a, violated_a) =
        a.ts.eval_tick(&state, &inputs_a);
    let (env_b, next_b, outputs_b, legal_b, violated_b) =
        b.ts.eval_tick(&state, &inputs_b);
    let rdy_a: BTreeMap<String, u128> = a
        .methods
        .iter()
        .map(|m| (m.base.clone(), m.rdy.eval(&env_a)))
        .collect();
    let rdy_b: BTreeMap<String, u128> = b
        .methods
        .iter()
        .map(|m| (m.base.clone(), m.rdy.eval(&env_b)))
        .collect();
    Ok(ScheduleReplay {
        state,
        inputs_a,
        inputs_b,
        next_a,
        next_b,
        outputs_a,
        outputs_b,
        rdy_a,
        rdy_b,
        legal_a,
        legal_b,
        violated_a,
        violated_b,
    })
}
