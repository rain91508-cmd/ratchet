//! Ranking-function synthesis (2026-12-28).
//!
//! The liveness discharges in `crate::ltl` and
//! `crate::buchi` take a user-supplied ranking
//! expression: the proof burden automation had not
//! removed. This module synthesizes that expression
//! for the common shape -- a *linear* combination of
//! state features -- by counterexample-guided inductive
//! synthesis (CEGIS):
//!
//! - Basis features are derived from boundary state:
//!   Int variables as themselves, BV variables by exact
//!   unsigned bit decomposition (width <= 64), Bool
//!   variables as indicators, and Bool-gated numeric
//!   features `ite(b, f, 0)` (phase-gated countdowns).
//!   With `nonlinear_basis`, quadratic monomials of the
//!   numeric features join the basis -- squares `f * f`,
//!   cross products `f * g`, and Bool-gated squares
//!   `ite(b, f * f, 0)` -- so ranks no linear form can
//!   spell (an unbounded reload `x := y` under a `y`
//!   countdown needs `y * y`) are inside the template.
//!   It is opt-in: nonlinear arithmetic can turn solver
//!   legs Unknown where the linear template discharges,
//!   and the wider basis changes which simple rank is
//!   found first. The user may also add basis
//!   expressions or replace the state basis entirely.
//! - The template is `rank = c0 + sum c_i * f_i` with
//!   bounded integer coefficients. Coefficient bounds
//!   escalate (1, 2, 4, ...) up to the configured cap,
//!   so simple ranks are found before weighted ones.
//! - Each candidate is checked against the negated
//!   rank obligations (bounded below; strictly
//!   decreasing, or for Büchi: decreasing on wrapping
//!   transitions and nonincreasing on others). A SAT
//!   model is a concrete transition the candidate
//!   mishandles; its feature values become a linear
//!   constraint on the coefficients, and the loop
//!   repeats. Samples are validated concretely against
//!   the current candidate before they constrain the
//!   search, so a solver/model parsing artifact can
//!   waste iterations but never manufacture a proof.
//! - A candidate that survives is minimized (constant
//!   lowered by binary search, coefficients stepped
//!   toward zero while the obligations still hold) and
//!   then discharged by the existing pair-required
//!   provers (`prove_eventually_ranked` /
//!   `prove_ltl_buchi`), invariant legs included. The
//!   search is never its own proof: `Proven` means the
//!   standing two-engine discharge passed with the
//!   synthesized rank.
//!
//! Verdicts are named and bounded, never silent:
//! `NoRankWithinTemplate` means the accumulated samples
//! prove no coefficient vector inside the configured
//! bounds satisfies the rank obligations -- it is a
//! statement about the template, not about the
//! property (a higher-degree or lexicographic rank, a
//! wider coefficient, `nonlinear_basis`, or a user
//! basis feature may still exist). `Unknown` names the
//! cap or solver
//! result that stopped the search. A synthesized rank
//! whose invariant legs do not discharge is returned
//! with the failed proof and an `Unknown` verdict
//! naming the invariant, never as proven.
//!
//! Büchi synthesis (`synthesize_buchi_rank`) uses a
//! piecewise-linear product potential: features are
//! gated per automaton state (`ite(__buchi_state == s,
//! f, 0)` plus a per-state indicator), so the
//! constant-before-commitment / countdown-after shape
//! is inside the template. Feature count is
//! `states * (basis + 1)` and capped by name.
//!
//! Boundaries: BV features are unsigned (a signed
//! countdown needs a user basis feature); datatype
//! state and BV width > 64 contribute no feature, and
//! BV width > 16 no automatic nonlinear feature (the
//! squared bit decomposition is solver-hostile; both
//! omissions are noted in the report, and a user basis
//! can cover them); Bool-gated cross products and
//! degree > 2 monomials are user-basis territory;
//! basis expressions with spec
//! applications, quantifiers, datatype applications,
//! or division/modulo refuse by name (concrete sample
//! evaluation must agree with solver semantics).

use crate::buchi::{buchi_automaton, prove_ltl_buchi, BUCHI_STATE_VAR};
use crate::ltl::{prove_eventually_ranked, LivenessProof};
use crate::prop::Prop;
use crate::smt::{check_both, Expr, Query, Sort};
use crate::ts::TransitionSystem;
use std::collections::{BTreeMap, BTreeSet};

/// Synthesis options. Defaults: 200 CEGIS iterations,
/// coefficients within +-16 (escalating from 1),
/// constant within +-256, state basis included,
/// nonlinear basis off, at most 160 features.
#[derive(Clone, Debug)]
pub struct RankOptions {
    pub max_iterations: usize,
    pub coeff_bound: i128,
    pub constant_bound: i128,
    /// Extra (or replacement) basis features: name and
    /// Int expression over boundary state (plus
    /// `__buchi_state` for Büchi synthesis).
    pub basis: Vec<(String, Expr)>,
    pub include_state_basis: bool,
    /// Add quadratic monomials of the numeric state
    /// features (squares, cross products, Bool-gated
    /// squares) to the basis. Opt-in: nonlinear solver
    /// legs can report Unknown where linear ones
    /// discharge. No effect without the state basis.
    pub nonlinear_basis: bool,
    pub max_features: usize,
}

impl Default for RankOptions {
    fn default() -> Self {
        RankOptions {
            max_iterations: 200,
            coeff_bound: 16,
            constant_bound: 256,
            basis: Vec::new(),
            include_state_basis: true,
            nonlinear_basis: false,
            max_features: 160,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RankVerdict {
    /// Synthesized rank discharged pair-required by
    /// the existing prover, invariant legs included.
    Proven,
    /// Samples prove no rank inside the template
    /// bounds satisfies the rank obligations.
    NoRankWithinTemplate,
    /// Cap, solver Unknown, or invariant legs stopped
    /// the search; reason named in the report.
    Unknown,
}

/// Outcome of a synthesis call.
pub struct RankSynthesis {
    pub verdict: RankVerdict,
    /// The synthesized rank expression, when one was
    /// found (also returned when only the invariant
    /// legs failed).
    pub rank: Option<Expr>,
    /// Nonzero coefficients by feature name.
    pub coefficients: Vec<(String, i128)>,
    pub constant: i128,
    /// Pair-required discharge with the synthesized
    /// rank, when a candidate survived the search.
    pub proof: Option<LivenessProof>,
    pub iterations: usize,
    pub samples: usize,
    pub notes: Vec<String>,
    pub reason: Option<String>,
}

impl std::fmt::Debug for RankSynthesis {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.summary())
    }
}

impl RankSynthesis {
    pub fn proven(&self) -> bool {
        self.verdict == RankVerdict::Proven && self.proof.as_ref().is_some_and(|p| p.proven())
    }
    pub fn summary(&self) -> String {
        let rank = if self.coefficients.is_empty() && self.rank.is_none() {
            "no rank".to_string()
        } else {
            let mut terms: Vec<String> = self
                .coefficients
                .iter()
                .map(|(n, c)| {
                    if *c == 1 {
                        n.clone()
                    } else if *c == -1 {
                        format!("-{n}")
                    } else {
                        format!("{c}*{n}")
                    }
                })
                .collect();
            if self.constant != 0 || terms.is_empty() {
                terms.push(self.constant.to_string());
            }
            format!("rank = {}", terms.join(" + ").replace("+ -", "- "))
        };
        let verdict = match self.verdict {
            RankVerdict::Proven => "PROVEN",
            RankVerdict::NoRankWithinTemplate => "NO RANK WITHIN TEMPLATE",
            RankVerdict::Unknown => "UNKNOWN",
        };
        let mut s = format!(
            "{verdict}: {rank} ({} iterations, {} samples)",
            self.iterations, self.samples
        );
        if let Some(p) = &self.proof {
            s.push_str(&format!("; {}", p.summary()));
        }
        if let Some(r) = &self.reason {
            s.push_str(&format!("; {r}"));
        }
        s
    }
}

struct Feature {
    name: String,
    expr: Expr,
}

/// One concrete constraint on coefficients, from a
/// transition (or state) the previous candidate
/// mishandled.
enum Sample {
    /// sum c_i f_i + c0 >= 0 at these feature values.
    Bounded(Vec<i128>),
    /// sum c_i (to_i - from_i) <= -1 (strict) or <= 0.
    Decrease {
        from: Vec<i128>,
        to: Vec<i128>,
        strict: bool,
    },
}

impl Sample {
    /// Does this coefficient vector violate the sample
    /// constraint? (Concrete validation of solver
    /// models before they constrain the search.)
    fn violated_by(&self, coeffs: &[i128], constant: i128) -> bool {
        match self {
            Sample::Bounded(f) => {
                coeffs.iter().zip(f).map(|(c, v)| c * v).sum::<i128>() + constant < 0
            }
            Sample::Decrease { from, to, strict } => {
                let delta: i128 = coeffs
                    .iter()
                    .zip(from.iter().zip(to))
                    .map(|(c, (a, b))| c * (b - a))
                    .sum();
                if *strict {
                    delta >= 0
                } else {
                    delta > 0
                }
            }
        }
    }
}

enum CandidateCheck {
    Holds,
    Violated(Sample),
    Unknown(String),
}

fn validate_options(opts: &RankOptions) -> Result<(), String> {
    if opts.max_iterations == 0 {
        return Err("rank synthesis max_iterations is 0 (refused by name)".into());
    }
    if opts.coeff_bound <= 0 {
        return Err(format!(
            "rank synthesis coeff_bound {} is not positive (refused by name)",
            opts.coeff_bound
        ));
    }
    if opts.constant_bound < 0 {
        return Err(format!(
            "rank synthesis constant_bound {} is negative (refused by name)",
            opts.constant_bound
        ));
    }
    if opts.max_features == 0 {
        return Err("rank synthesis max_features is 0 (refused by name)".into());
    }
    Ok(())
}

/// Refuse basis expressions whose concrete evaluation
/// could disagree with solver semantics.
fn check_basis_expr(name: &str, e: &Expr) -> Result<(), String> {
    match e {
        Expr::App(..) => Err(format!(
            "rank basis `{name}` contains a spec application (refused by name; expand it into state arithmetic)"
        )),
        Expr::DataApp(..) => Err(format!(
            "rank basis `{name}` contains a datatype application (refused by name)"
        )),
        Expr::Forall(..) | Expr::Exists(..) => Err(format!(
            "rank basis `{name}` contains a quantifier (refused by name)"
        )),
        Expr::BvBin(op, a, b) => {
            if matches!(*op, "bvudiv" | "bvurem" | "bvsdiv" | "bvsrem" | "div" | "mod") {
                return Err(format!(
                    "rank basis `{name}` contains division/modulo (refused by name; sample evaluation totalizes differently)"
                ));
            }
            check_basis_expr(name, a)?;
            check_basis_expr(name, b)
        }
        Expr::Not(a) | Expr::BvNot(a) | Expr::BvNeg(a) | Expr::ZExt(a, _)
        | Expr::SExt(a, _) | Expr::Extract(a, ..) => check_basis_expr(name, a),
        Expr::And(v) | Expr::Or(v) => {
            for x in v {
                check_basis_expr(name, x)?;
            }
            Ok(())
        }
        Expr::Implies(a, b) | Expr::Eq(a, b) | Expr::BvCmp(_, a, b) | Expr::Concat(a, b) => {
            check_basis_expr(name, a)?;
            check_basis_expr(name, b)
        }
        Expr::Ite(c, a, b) => {
            check_basis_expr(name, c)?;
            check_basis_expr(name, a)?;
            check_basis_expr(name, b)
        }
        Expr::Bool(_) | Expr::Bv(..) | Expr::Var(..) => Ok(()),
    }
}

/// Exact unsigned BV-to-Int by bit decomposition.
fn bv_to_int_exact(e: &Expr, width: u32) -> Expr {
    let mut acc = Expr::int(0);
    for i in 0..width {
        let bit = Expr::Extract(Box::new(e.clone()), i, i);
        acc = Expr::add(
            acc,
            Expr::ite(
                Expr::eq(bit, Expr::bv(1, 1)),
                Expr::int(1i128 << i),
                Expr::int(0),
            ),
        );
    }
    acc
}

/// State-derived basis features plus user basis.
/// `extra_allowed` names additional free variables a
/// user basis may read (`__buchi_state`).
fn build_basis(
    ts: &TransitionSystem,
    opts: &RankOptions,
    extra_allowed: &[&str],
    notes: &mut Vec<String>,
) -> Result<Vec<Feature>, String> {
    let mut features: Vec<Feature> = Vec::new();
    // Numeric features with BV width (`None` = Int):
    // the width gates automatic nonlinear monomials.
    let mut numeric: Vec<(Feature, Option<u32>)> = Vec::new();
    let mut bools: Vec<(String, Expr)> = Vec::new();
    if opts.include_state_basis {
        for v in &ts.state {
            match v.sort {
                Sort::Int => numeric.push((
                    Feature {
                        name: v.name.clone(),
                        expr: Expr::int_var(v.name.clone()),
                    },
                    None,
                )),
                Sort::Bv(w) if w <= 64 => numeric.push((
                    Feature {
                        name: v.name.clone(),
                        expr: bv_to_int_exact(&Expr::bv_var(v.name.clone(), w), w),
                    },
                    Some(w),
                )),
                Sort::Bv(w) => notes.push(format!(
                    "state `{}` is BV{w} (> 64): no automatic feature (supply a basis feature)",
                    v.name
                )),
                Sort::Bool => bools.push((v.name.clone(), Expr::bool_var(v.name.clone()))),
                Sort::Data(_) => notes.push(format!(
                    "state `{}` is datatype-sorted: no automatic feature (supply a basis feature)",
                    v.name
                )),
            }
        }
    }
    for (name, expr) in &bools {
        features.push(Feature {
            name: format!("ite({name},1,0)"),
            expr: Expr::ite(expr.clone(), Expr::int(1), Expr::int(0)),
        });
    }
    // Bool-gated numeric features: phase-gated
    // countdowns. ite(!b, f, 0) = f - ite(b, f, 0) is
    // already in the linear span.
    let mut gated: Vec<Feature> = Vec::new();
    for (bname, bexpr) in &bools {
        for (f, _) in &numeric {
            gated.push(Feature {
                name: format!("ite({bname},{},0)", f.name),
                expr: Expr::ite(bexpr.clone(), f.expr.clone(), Expr::int(0)),
            });
        }
    }
    // Quadratic monomials, opt-in. Squares first, then
    // cross products, then Bool-gated squares, so a
    // feature-cap refusal names a basis whose useful
    // head the caller can reproduce with a user basis.
    let mut nonlinear: Vec<Feature> = Vec::new();
    if opts.nonlinear_basis {
        let quad: Vec<&Feature> = numeric
            .iter()
            .filter_map(|(f, w)| match w {
                Some(w) if *w > 16 => {
                    notes.push(format!(
                        "state `{}` is BV{w} (> 16): no automatic nonlinear feature (supply a basis feature)",
                        f.name
                    ));
                    None
                }
                _ => Some(f),
            })
            .collect();
        for f in &quad {
            nonlinear.push(Feature {
                name: format!("{}*{}", f.name, f.name),
                expr: Expr::mul(f.expr.clone(), f.expr.clone()),
            });
        }
        for (i, f) in quad.iter().enumerate() {
            for g in &quad[i + 1..] {
                nonlinear.push(Feature {
                    name: format!("{}*{}", f.name, g.name),
                    expr: Expr::mul(f.expr.clone(), g.expr.clone()),
                });
            }
        }
        for (bname, bexpr) in &bools {
            for f in &quad {
                nonlinear.push(Feature {
                    name: format!("ite({bname},{}*{},0)", f.name, f.name),
                    expr: Expr::ite(
                        bexpr.clone(),
                        Expr::mul(f.expr.clone(), f.expr.clone()),
                        Expr::int(0),
                    ),
                });
            }
        }
        if nonlinear.is_empty() {
            notes.push(
                "nonlinear_basis requested but no numeric state feature can carry a monomial"
                    .to_string(),
            );
        }
    }
    features.extend(numeric.into_iter().map(|(f, _)| f));
    features.extend(gated);
    features.extend(nonlinear);

    let allowed: BTreeSet<String> = ts
        .state
        .iter()
        .map(|v| v.name.clone())
        .chain(extra_allowed.iter().map(|s| s.to_string()))
        .collect();
    for (name, expr) in &opts.basis {
        if expr.sort() != Sort::Int {
            return Err(format!(
                "rank basis `{name}` has sort {:?}, not Int (refused by name)",
                expr.sort()
            ));
        }
        check_basis_expr(name, expr)?;
        let mut fv = BTreeMap::new();
        expr.free_vars(&mut fv);
        for var in fv.keys() {
            if !allowed.contains(var) {
                return Err(format!(
                    "rank basis `{name}` reads `{var}`, which is not boundary state{} (refused by name)",
                    if extra_allowed.is_empty() {
                        ""
                    } else {
                        " or the Büchi state"
                    }
                ));
            }
        }
        features.push(Feature {
            name: name.clone(),
            expr: expr.clone(),
        });
    }
    // Dedupe by name, first wins.
    let mut seen = BTreeSet::new();
    features.retain(|f| seen.insert(f.name.clone()));
    if features.is_empty() {
        return Err(
            "rank synthesis has no basis features (no Int/BV/Bool state and no user basis; refused by name)"
                .into(),
        );
    }
    if features.len() > opts.max_features {
        return Err(format!(
            "rank synthesis basis has {} features, over max_features {} (refused by name; raise the cap or supply a smaller basis with include_state_basis = false)",
            features.len(),
            opts.max_features
        ));
    }
    Ok(features)
}

fn rank_expr(features: &[Feature], coeffs: &[i128], constant: i128) -> Expr {
    let mut acc = Expr::int(constant);
    for (f, c) in features.iter().zip(coeffs) {
        if *c != 0 {
            acc = Expr::add(acc, Expr::mul(Expr::int(*c), f.expr.clone()));
        }
    }
    acc
}

/// Solve for coefficients satisfying every sample
/// constraint within bounds. Coefficient variables are
/// offset (`c = d - bound`, `d >= 0`) so solver models
/// parse as nonnegative integers. Returns Ok(None)
/// when both engines prove no coefficient vector in
/// bounds satisfies the samples.
fn solve_coeffs(
    n: usize,
    samples: &[Sample],
    coeff_bound: i128,
    constant_bound: i128,
) -> Result<Option<(Vec<i128>, i128)>, String> {
    let mut q = Query::new();
    let d = |i: usize| Expr::int_var(format!("__rank_d{i}"));
    let e = Expr::int_var("__rank_e");
    for i in 0..n {
        q.assert(Expr::uge(d(i), Expr::int(0)));
        q.assert(Expr::ule(d(i), Expr::int(2 * coeff_bound)));
    }
    q.assert(Expr::uge(e.clone(), Expr::int(0)));
    q.assert(Expr::ule(e.clone(), Expr::int(2 * constant_bound)));
    // Linear form sum d_i * a_i (+ e when with_e).
    let lin = |a: &[i128], with_e: bool| -> Expr {
        let mut acc = if with_e { e.clone() } else { Expr::int(0) };
        for (i, ai) in a.iter().enumerate() {
            if *ai != 0 {
                acc = Expr::add(acc, Expr::mul(d(i), Expr::int(*ai)));
            }
        }
        acc
    };
    for s in samples {
        match s {
            Sample::Bounded(f) => {
                // sum (d_i-B) f_i + (e-C) >= 0
                let rhs = coeff_bound * f.iter().sum::<i128>() + constant_bound;
                q.assert(Expr::uge(lin(f, true), Expr::int(rhs)));
            }
            Sample::Decrease { from, to, strict } => {
                let delta: Vec<i128> = from.iter().zip(to).map(|(a, b)| b - a).collect();
                // sum (d_i-B) delta_i <= -strict
                let rhs = coeff_bound * delta.iter().sum::<i128>() - if *strict { 1 } else { 0 };
                q.assert(Expr::ule(lin(&delta, false), Expr::int(rhs)));
            }
        }
    }
    let (r0, r1) = check_both(&q);
    for r in [&r0, &r1] {
        if let Some(model) = r.model() {
            let coeffs: Vec<i128> = (0..n)
                .map(|i| {
                    model.get(&format!("__rank_d{i}")).copied().unwrap_or(0) as i128 - coeff_bound
                })
                .collect();
            let constant = model.get("__rank_e").copied().unwrap_or(0) as i128 - constant_bound;
            // Validate concretely: a model that does not
            // satisfy the samples (parse artifact) must
            // not drive the search.
            if samples.iter().all(|s| !s.violated_by(&coeffs, constant)) {
                return Ok(Some((coeffs, constant)));
            }
        }
    }
    if r0.is_unsat() && r1.is_unsat() {
        return Ok(None);
    }
    Err(format!(
        "coefficient search inconclusive: {} / {}",
        r0.solver, r1.solver
    ))
}

fn contains_mul(e: &Expr) -> bool {
    match e {
        Expr::BvBin(op, a, b) => *op == "*" || *op == "bvmul" || contains_mul(a) || contains_mul(b),
        Expr::Not(a)
        | Expr::BvNot(a)
        | Expr::BvNeg(a)
        | Expr::ZExt(a, _)
        | Expr::SExt(a, _)
        | Expr::Extract(a, ..) => contains_mul(a),
        Expr::And(v) | Expr::Or(v) => v.iter().any(contains_mul),
        Expr::Implies(a, b) | Expr::Eq(a, b) | Expr::BvCmp(_, a, b) | Expr::Concat(a, b) => {
            contains_mul(a) || contains_mul(b)
        }
        Expr::Ite(c, a, b) => contains_mul(c) || contains_mul(a) || contains_mul(b),
        Expr::App(_, args, _) | Expr::DataApp(_, args, _) => args.iter().any(contains_mul),
        Expr::Forall(_, body) | Expr::Exists(_, body) => contains_mul(body),
        Expr::Bool(_) | Expr::Bv(..) | Expr::Var(..) => false,
    }
}

/// Feature values at a cycle from a solver model.
/// Missing variables are named, never defaulted: a
/// defaulted sample could over-constrain the search.
fn feature_values(
    ts: &TransitionSystem,
    features: &[Feature],
    model: &BTreeMap<String, u128>,
    cycle: usize,
) -> Result<Vec<i128>, String> {
    let mut out = Vec::with_capacity(features.len());
    for f in features {
        let renamed = ts.at_cycle(&f.expr, cycle);
        let mut fv = BTreeMap::new();
        renamed.free_vars(&mut fv);
        for var in fv.keys() {
            if !model.contains_key(var) {
                return Err(format!(
                    "solver model omits `{var}` needed for feature `{}` (sample unusable; negative Int state is a known model-parse boundary)",
                    f.name
                ));
            }
            // A quadratic feature evaluated concretely at
            // a huge model value overflows i128 sample
            // arithmetic; name the sample unusable rather
            // than wrap or panic.
            if contains_mul(&renamed) && (model[var] as i128).unsigned_abs() > (1u128 << 40) {
                return Err(format!(
                    "solver model value for `{var}` is too large to evaluate nonlinear feature `{}` concretely (sample unusable)",
                    f.name
                ));
            }
        }
        out.push(renamed.eval(model) as i128);
    }
    Ok(out)
}

/// Run one negated rank-obligation query pair. SAT on
/// either engine yields a sample (validated by the
/// caller); UNSAT on both means the leg holds.
fn check_leg(
    build: impl Fn(&mut Query),
    sample: impl Fn(&BTreeMap<String, u128>) -> Result<Sample, String>,
) -> CandidateCheck {
    let mut q = Query::new();
    build(&mut q);
    let (r0, r1) = check_both(&q);
    for r in [&r0, &r1] {
        if let Some(model) = r.model() {
            return match sample(model) {
                Ok(s) => CandidateCheck::Violated(s),
                Err(why) => CandidateCheck::Unknown(why),
            };
        }
    }
    if r0.is_unsat() && r1.is_unsat() {
        CandidateCheck::Holds
    } else {
        CandidateCheck::Unknown(format!(
            "rank obligation inconclusive: {} / {}",
            r0.solver, r1.solver
        ))
    }
}

struct SearchOutcome {
    coeffs: Vec<i128>,
    constant: i128,
    iterations: usize,
    samples: usize,
}

/// CEGIS loop over coefficient-bound stages.
/// `check` maps a candidate rank expression to its
/// obligation verdict. Err carries (verdict, reason,
/// iterations, samples) for non-success exits.
fn search(
    features: &[Feature],
    opts: &RankOptions,
    check: &dyn Fn(&Expr) -> CandidateCheck,
) -> Result<SearchOutcome, (RankVerdict, String, usize, usize)> {
    let mut samples: Vec<Sample> = Vec::new();
    let mut iterations = 0usize;
    let mut stages: Vec<i128> = Vec::new();
    let mut b = 1i128;
    while b < opts.coeff_bound {
        stages.push(b);
        b *= 2;
    }
    stages.push(opts.coeff_bound);
    for bound in stages {
        loop {
            if iterations >= opts.max_iterations {
                return Err((
                    RankVerdict::Unknown,
                    format!(
                        "rank synthesis iteration cap {} reached ({} samples); raise max_iterations or widen the basis",
                        opts.max_iterations,
                        samples.len()
                    ),
                    iterations,
                    samples.len(),
                ));
            }
            iterations += 1;
            let (coeffs, constant) =
                match solve_coeffs(features.len(), &samples, bound, opts.constant_bound) {
                    Ok(Some(v)) => v,
                    Ok(None) => break, // escalate bound
                    Err(why) => return Err((RankVerdict::Unknown, why, iterations, samples.len())),
                };
            let rank = rank_expr(features, &coeffs, constant);
            match check(&rank) {
                CandidateCheck::Holds => {
                    // Minimize: lower the constant by
                    // binary search (decrease legs are
                    // constant-invariant, bounded leg is
                    // monotone), then step coefficients
                    // toward zero while obligations hold.
                    let (coeffs, constant) = minimize(features, coeffs, constant, opts, check);
                    return Ok(SearchOutcome {
                        coeffs,
                        constant,
                        iterations,
                        samples: samples.len(),
                    });
                }
                CandidateCheck::Violated(sample) => {
                    if !sample.violated_by(&coeffs, constant) {
                        return Err((
                            RankVerdict::Unknown,
                            "solver sample does not concretely violate the candidate rank (model/sample mismatch; search stopped rather than over-constrain)"
                                .into(),
                            iterations,
                            samples.len(),
                        ));
                    }
                    samples.push(sample);
                }
                CandidateCheck::Unknown(why) => {
                    return Err((RankVerdict::Unknown, why, iterations, samples.len()))
                }
            }
        }
    }
    Err((
        RankVerdict::NoRankWithinTemplate,
        format!(
            "no rank over {} features with coefficients within +-{}/constant within +-{} satisfies the rank obligations ({} samples prove it); widen bounds, enable nonlinear_basis, or add basis features",
            features.len(),
            opts.coeff_bound,
            opts.constant_bound,
            samples.len()
        ),
        iterations,
        samples.len(),
    ))
}

fn minimize(
    features: &[Feature],
    mut coeffs: Vec<i128>,
    mut constant: i128,
    opts: &RankOptions,
    check: &dyn Fn(&Expr) -> CandidateCheck,
) -> (Vec<i128>, i128) {
    let holds =
        |c: &[i128], k: i128| matches!(check(&rank_expr(features, c, k)), CandidateCheck::Holds);
    // Binary-search the smallest constant that holds.
    let (mut lo, mut hi) = (-opts.constant_bound, constant);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if holds(&coeffs, mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    constant = lo;
    // Step each nonzero coefficient toward zero.
    for i in 0..coeffs.len() {
        while coeffs[i] != 0 {
            let mut trial = coeffs.clone();
            trial[i] -= trial[i].signum();
            if holds(&trial, constant) {
                coeffs = trial;
            } else {
                break;
            }
        }
    }
    // Coefficients may have freed constant headroom.
    let (mut lo, mut hi) = (-opts.constant_bound, constant);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if holds(&coeffs, mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    constant = lo;
    (coeffs, constant)
}

fn finish(
    features: &[Feature],
    outcome: Result<SearchOutcome, (RankVerdict, String, usize, usize)>,
    notes: Vec<String>,
    prove: impl Fn(&Expr) -> Result<LivenessProof, String>,
) -> Result<RankSynthesis, String> {
    match outcome {
        Err((verdict, reason, iterations, samples)) => Ok(RankSynthesis {
            verdict,
            rank: None,
            coefficients: Vec::new(),
            constant: 0,
            proof: None,
            iterations,
            samples,
            notes,
            reason: Some(reason),
        }),
        Ok(found) => {
            let rank = rank_expr(features, &found.coeffs, found.constant);
            let proof = prove(&rank)?;
            let coefficients: Vec<(String, i128)> = features
                .iter()
                .zip(&found.coeffs)
                .filter(|(_, c)| **c != 0)
                .map(|(f, c)| (f.name.clone(), *c))
                .collect();
            if proof.proven() {
                Ok(RankSynthesis {
                    verdict: RankVerdict::Proven,
                    rank: Some(rank),
                    coefficients,
                    constant: found.constant,
                    proof: Some(proof),
                    iterations: found.iterations,
                    samples: found.samples,
                    notes,
                    reason: None,
                })
            } else {
                let failed: Vec<&str> = proof
                    .obligations
                    .iter()
                    .filter(|o| !o.proven())
                    .map(|o| o.name)
                    .collect();
                Ok(RankSynthesis {
                    verdict: RankVerdict::Unknown,
                    rank: Some(rank),
                    coefficients,
                    constant: found.constant,
                    proof: Some(proof),
                    iterations: found.iterations,
                    samples: found.samples,
                    notes,
                    reason: Some(format!(
                        "rank synthesized but discharge legs failed: {} (invariant legs are the usual cause; the rank itself satisfies the rank obligations)",
                        failed.join(", ")
                    )),
                })
            }
        }
    }
}

/// Synthesize a ranking function for
/// `s_eventually(goal)` from every `inv` state under
/// named one-tick fairness `fair`, and discharge it
/// pair-required via `prove_eventually_ranked`. The
/// synthesized rank also feeds
/// `prove_strong_until_ranked` / `prove_goto_ranked` /
/// `prove_nonconsecutive_ranked` directly.
pub fn synthesize_eventually_rank(
    ts: &TransitionSystem,
    inv: &Expr,
    goal: &Expr,
    fair: &Expr,
    fair_name: Option<&str>,
    opts: &RankOptions,
) -> Result<RankSynthesis, String> {
    validate_options(opts)?;
    for (what, e) in [("invariant", inv), ("goal", goal), ("fairness", fair)] {
        if e.sort() != Sort::Bool {
            return Err(format!(
                "rank synthesis {what} has sort {:?}, not Bool (refused by name)",
                e.sort()
            ));
        }
    }
    let mut notes = Vec::new();
    let features = build_basis(ts, opts, &[], &mut notes)?;
    let check = |rank: &Expr| -> CandidateCheck {
        // Decrease leg first: it constrains coefficients
        // most; bounded leg then fixes the constant.
        let dec = check_leg(
            |q| {
                ts.unroll_tick(q, 0);
                ts.unroll_tick(q, 1);
                q.assert(ts.state_at(inv, 0));
                q.assert(ts.at_cycle(fair, 0));
                q.assert(ts.at_cycle(goal, 0).not());
                q.assert(ts.at_cycle(goal, 1).not());
                q.assert(Expr::uge(ts.state_at(rank, 1), ts.state_at(rank, 0)));
            },
            |model| {
                Ok(Sample::Decrease {
                    from: feature_values(ts, &features, model, 0)?,
                    to: feature_values(ts, &features, model, 1)?,
                    strict: true,
                })
            },
        );
        if !matches!(dec, CandidateCheck::Holds) {
            return dec;
        }
        check_leg(
            |q| {
                ts.unroll_tick(q, 0);
                q.assert(ts.state_at(inv, 0));
                q.assert(ts.at_cycle(goal, 0).not());
                q.assert(Expr::ult(ts.state_at(rank, 0), Expr::int(0)));
            },
            |model| Ok(Sample::Bounded(feature_values(ts, &features, model, 0)?)),
        )
    };
    let outcome = search(&features, opts, &check);
    finish(&features, outcome, notes, |rank| {
        Ok(prove_eventually_ranked(
            ts, inv, goal, rank, fair, fair_name,
        ))
    })
}

/// Synthesize a Büchi product potential for `prop`
/// under named LTL fairness assumptions, and discharge
/// it pair-required via `prove_ltl_buchi`. `inv` is
/// over transition-system state plus `__buchi_state`,
/// exactly as in `prove_ltl_buchi`; only the rank is
/// synthesized.
pub fn synthesize_buchi_rank(
    ts: &TransitionSystem,
    prop: &Prop,
    fairness: &[(String, Prop)],
    inv: &Expr,
    opts: &RankOptions,
) -> Result<RankSynthesis, String> {
    validate_options(opts)?;
    if inv.sort() != Sort::Bool {
        return Err(format!(
            "rank synthesis invariant has sort {:?}, not Bool (refused by name)",
            inv.sort()
        ));
    }
    let aut = buchi_automaton(prop, fairness)?;
    let trans = crate::buchi::transition_expr(ts, &aut, 0, 2)?;
    let wrap = crate::buchi::wrap_expr(&aut, 0);
    let mut notes = vec![format!(
        "Büchi automaton: {} states, {} wrap edges",
        aut.states.len(),
        aut.wrap_edges.len()
    )];
    let base = build_basis(ts, opts, &[BUCHI_STATE_VAR], &mut notes)?;
    // Piecewise-linear potential: gate every feature
    // per automaton state, plus a per-state indicator
    // (per-state constant). User basis features that
    // already read __buchi_state are kept ungated.
    let mut features: Vec<Feature> = Vec::new();
    for (name, expr) in &opts.basis {
        let mut fv = BTreeMap::new();
        expr.free_vars(&mut fv);
        if fv.contains_key(BUCHI_STATE_VAR) {
            features.push(Feature {
                name: name.clone(),
                expr: expr.clone(),
            });
        }
    }
    let plain: Vec<&Feature> = base
        .iter()
        .filter(|f| {
            let mut fv = BTreeMap::new();
            f.expr.free_vars(&mut fv);
            !fv.contains_key(BUCHI_STATE_VAR)
        })
        .collect();
    for s in 0..aut.states.len() {
        let here = Expr::eq(Expr::int_var(BUCHI_STATE_VAR), Expr::int(s as i128));
        features.push(Feature {
            name: format!("ite(bs=={s},1,0)"),
            expr: Expr::ite(here.clone(), Expr::int(1), Expr::int(0)),
        });
        for f in &plain {
            features.push(Feature {
                name: format!("ite(bs=={s},{},0)", f.name),
                expr: Expr::ite(here.clone(), f.expr.clone(), Expr::int(0)),
            });
        }
    }
    if features.len() > opts.max_features {
        return Err(format!(
            "Büchi rank synthesis basis has {} features ({} states x ({} basis + 1)), over max_features {} (refused by name; raise the cap or supply a smaller basis)",
            features.len(),
            aut.states.len(),
            plain.len(),
            opts.max_features
        ));
    }
    let check = |rank: &Expr| -> CandidateCheck {
        let wrap_leg = check_leg(
            |q| {
                ts.unroll_tick(q, 0);
                q.assert(ts.at_cycle(inv, 0));
                q.assert(trans.clone());
                q.assert(wrap.clone());
                q.assert(Expr::uge(ts.at_cycle(rank, 1), ts.at_cycle(rank, 0)));
            },
            |model| {
                Ok(Sample::Decrease {
                    from: feature_values(ts, &features, model, 0)?,
                    to: feature_values(ts, &features, model, 1)?,
                    strict: true,
                })
            },
        );
        if !matches!(wrap_leg, CandidateCheck::Holds) {
            return wrap_leg;
        }
        let nonwrap_leg = check_leg(
            |q| {
                ts.unroll_tick(q, 0);
                q.assert(ts.at_cycle(inv, 0));
                q.assert(trans.clone());
                q.assert(wrap.clone().not());
                q.assert(Expr::ugt(ts.at_cycle(rank, 1), ts.at_cycle(rank, 0)));
            },
            |model| {
                Ok(Sample::Decrease {
                    from: feature_values(ts, &features, model, 0)?,
                    to: feature_values(ts, &features, model, 1)?,
                    strict: false,
                })
            },
        );
        if !matches!(nonwrap_leg, CandidateCheck::Holds) {
            return nonwrap_leg;
        }
        check_leg(
            |q| {
                ts.unroll_tick(q, 0);
                q.assert(ts.at_cycle(inv, 0));
                q.assert(Expr::ult(ts.at_cycle(rank, 0), Expr::int(0)));
            },
            |model| Ok(Sample::Bounded(feature_values(ts, &features, model, 0)?)),
        )
    };
    let outcome = search(&features, opts, &check);
    finish(&features, outcome, notes, |rank| {
        prove_ltl_buchi(ts, prop, fairness, inv, std::slice::from_ref(rank))
    })
}
