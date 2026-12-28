//! IC3 / PDR invariant strengthening (2026-12-28).
//!
//! One-step induction (`TransitionSystem::prove_safety`)
//! needs the user to supply an invariant that is already
//! inductive. The common failure is a true safety property
//! whose statement is not inductive: an arbitrary state
//! satisfying it can step to a bad state, even though no
//! reachable state does. IC3 (property-directed
//! reachability) discovers the strengthening instead of
//! asking the user to guess it.
//!
//! Shape, over a transition system and a *state* safety
//! predicate `bad` (Bool expression over boundary state
//! only):
//!
//! - Frames `F0 = init`, `F1, F2, ...` over-approximate
//!   the states reachable in at most `i` ticks. A frame
//!   is a set of clauses; a clause is the negation of a
//!   cube (a conjunction of literals). `F0` is the init
//!   formula itself, never a clause set.
//! - A counterexample-to-induction (CTI) is a bad state
//!   in the frontier frame. Blocking a cube at frame `k`
//!   asks for a predecessor in `F(k-1)`; a predecessor
//!   becomes a proof obligation at `k-1`, recursively.
//!   Reaching `F0` is a counterexample, concretely
//!   replayed before it is reported.
//! - Learned clauses are generalized by MIC (minimal
//!   inductive cube): literals are dropped one at a time
//!   while the cube stays disjoint from init and
//!   inductive relative to `F(k-1)`
//!   (`F(k-1) /\ !cube /\ tick => !cube'`). A drop that
//!   would make the cube unsatisfiable is rejected --
//!   the resulting clause would be a tautology and block
//!   nothing. The clause is added to every frame up to
//!   `k`.
//! - Cube literals are state-variable equalities from
//!   the solver model plus predicate assignments:
//!   user-supplied predicates, atoms extracted from
//!   `bad` / seed formulas, and Bool state variables.
//!   Predicate literals are what let a learned clause
//!   spell `count <= 2` instead of excluding one exact
//!   count value at a time.
//! - When the frontier frame is bad-free, clauses are
//!   propagated forward while they are inductive
//!   relative to their frame. Two adjacent equal frames
//!   give a candidate invariant, which is then verified
//!   independently (init / safety / step, pair-required)
//!   before `Proven` is reported: the search itself is
//!   never the proof.
//!
//! Seed material is never assumed. An explicit
//! `seed_invariant` and each `seed_clauses` entry must
//! discharge init + preservation (relative to the whole
//! seed) or the call refuses by name. The encoder's
//! `auto_invariant` is validated the same way when
//! `use_auto_invariant` is set; an auto-invariant that
//! does not discharge is rejected with a note and the
//! search continues without it -- it is never silently
//! assumed.
//!
//! Verdict discipline is the standing one: every query
//! is discharged under the configured agreement policy
//! (pair-required by default: any two independent
//! engines agreeing on a definite verdict; single-engine
//! only under explicit configuration and named in the
//! summary). Definite disagreement is a hard error from
//! `SolverConfig::check`. Caps (frames / clauses /
//! queries) and solver Unknowns report `Unknown` with
//! the reason named -- never a proof, never a
//! counterexample. A reported counterexample is
//! replayed concretely (init, legality, next-state
//! agreement, bad at the last state) before it counts.
//!
//! Boundaries, named rather than silent: `bad`, seed
//! formulas, and predicates must be Bool expressions
//! over boundary state only (an input/internal-dependent
//! obligation has no frame meaning here; encode it as a
//! state flag or use BMC / `prove_safety`); datatype
//! state, spec applications, and quantifiers in the
//! transition or property refuse by name; Int state is
//! supported but equality cubes over an unbounded sort
//! may not converge -- the caps report that as
//! `Unknown`, not as a verdict.

use crate::smt::{Expr, Query, SolverResult, Sort};
use crate::solver::{AgreementPolicy, SolverConfig};
use crate::ts::TransitionSystem;
use std::collections::{BTreeMap, BTreeSet};

/// IC3 search options. Defaults: 32 frames, 1024 frame
/// clauses (counted across frames), 10000 solver
/// queries, auto-invariant validated and used when it
/// discharges, solver configuration from the
/// environment in `prove_safety_ic3` (the `Default`
/// solver here is the standing z3+cvc5 pair).
#[derive(Clone, Debug)]
pub struct Ic3Options {
    pub max_frames: usize,
    pub max_clauses: usize,
    pub max_queries: usize,
    /// Extra predicate literals for cubes (Bool, state
    /// only). Relational invariants (`x <= y`) are
    /// discovered as clauses over these when supplied.
    pub predicates: Vec<Expr>,
    /// Candidate invariant clauses (Bool, state only).
    /// Each must discharge init + preservation relative
    /// to the whole seed, or the call refuses by name.
    pub seed_clauses: Vec<Expr>,
    /// Candidate invariant formula (Bool, state only),
    /// validated like a seed clause.
    pub seed_invariant: Option<Expr>,
    /// Validate and use `ts.auto_invariant` as seed.
    pub use_auto_invariant: bool,
    pub solver: SolverConfig,
}

impl Default for Ic3Options {
    fn default() -> Self {
        Ic3Options {
            max_frames: 32,
            max_clauses: 1024,
            max_queries: 10_000,
            predicates: Vec::new(),
            seed_clauses: Vec::new(),
            seed_invariant: None,
            use_auto_invariant: true,
            solver: SolverConfig::default_pair(),
        }
    }
}

/// One final-verification obligation (init / safety /
/// step) with its discharge results.
#[derive(Clone, Debug)]
pub struct Ic3Obligation {
    pub name: &'static str,
    pub results: Vec<SolverResult>,
}

/// A concretely replayed counterexample: `states[0]`
/// satisfies init, each `inputs[i]` legally steps
/// `states[i]` to `states[i + 1]`, and `bad` holds at
/// the last state.
#[derive(Clone, Debug)]
pub struct Ic3Counterexample {
    pub states: Vec<BTreeMap<String, u128>>,
    pub inputs: Vec<BTreeMap<String, u128>>,
}

impl Ic3Counterexample {
    pub fn summary(&self) -> String {
        format!(
            "counterexample: {} states, {} ticks, bad at cycle {}",
            self.states.len(),
            self.inputs.len(),
            self.states.len().saturating_sub(1)
        )
    }
}

#[derive(Clone, Debug)]
pub enum Ic3Verdict {
    /// Candidate invariant discharged init / safety /
    /// step under the agreement policy.
    Proven,
    Counterexample(Ic3Counterexample),
    /// Cap, solver Unknown, or final-verification
    /// failure, reason named. Never a proof.
    Unknown(String),
}

/// IC3 result: verdict plus the discovered invariant /
/// frames and search statistics, so a caller can reuse
/// the strengthening (e.g. as a `prove_safety`
/// invariant) or see exactly where the search stopped.
#[derive(Clone, Debug)]
pub struct Ic3Report {
    pub verdict: Ic3Verdict,
    /// Discovered invariant (seed + frame clauses) when
    /// two frames met. Present but unproven when the
    /// verdict is `Unknown` from final verification;
    /// `None` on counterexample / cap / solver Unknown.
    pub invariant: Option<Expr>,
    /// Clauses of the invariant frame (empty when no
    /// invariant was reached).
    pub clauses: Vec<Expr>,
    /// Clause sets of frames F1..Fk at the end of the
    /// search (F0 is the init formula, not listed).
    pub frames: Vec<Vec<Expr>>,
    pub queries: usize,
    pub blocked_cubes: usize,
    pub learned_clauses: usize,
    /// Named environment assumptions of the transition
    /// system: the verdict is modulo exactly these.
    pub assumptions: Vec<String>,
    /// Seed validation notes (auto-invariant used /
    /// rejected, predicate truncation, ...).
    pub seed_notes: Vec<String>,
    pub final_obligations: Vec<Ic3Obligation>,
    pub solver_description: String,
}

impl Ic3Report {
    pub fn proven(&self) -> bool {
        matches!(self.verdict, Ic3Verdict::Proven)
    }
    pub fn summary(&self) -> String {
        let head = match &self.verdict {
            Ic3Verdict::Proven => format!(
                "IC3 proven: invariant with {} clause(s) over {} frame(s)",
                self.clauses.len(),
                self.frames.len()
            ),
            Ic3Verdict::Counterexample(cex) => format!("IC3 {}", cex.summary()),
            Ic3Verdict::Unknown(why) => format!("IC3 unknown: {why}"),
        };
        format!(
            "{head}; {} queries, {} blocked cube(s), {} learned clause(s); {}",
            self.queries, self.blocked_cubes, self.learned_clauses, self.solver_description
        )
    }
}

#[derive(Clone, Debug, PartialEq)]
struct Literal {
    pred: Expr,
    value: bool,
    /// State equality literals carry the variable and
    /// value so a cube's concrete state is recoverable.
    state: Option<(String, u128)>,
}

impl Literal {
    fn signed(&self) -> Expr {
        if self.value {
            self.pred.clone()
        } else {
            self.pred.clone().not()
        }
    }
    fn negated(&self) -> Expr {
        if self.value {
            self.pred.clone().not()
        } else {
            self.pred.clone()
        }
    }
    fn key(&self) -> String {
        format!("{}={}", self.pred, self.value as u8)
    }
}

type Cube = Vec<Literal>;

fn cube_expr(cube: &Cube) -> Expr {
    Expr::and(cube.iter().map(|l| l.signed()).collect())
}

fn clause_expr(cube: &Cube) -> Expr {
    Expr::or(cube.iter().map(|l| l.negated()).collect())
}

fn cube_key(cube: &Cube) -> Vec<String> {
    let mut keys: Vec<String> = cube.iter().map(|l| l.key()).collect();
    keys.sort();
    keys.dedup();
    keys
}

enum Flow {
    Unknown(String),
    Counterexample(Ic3Counterexample),
    Hard(String),
}

enum Outcome {
    Sat(BTreeMap<String, u128>),
    Unsat,
}

struct Discharge {
    outcome: Option<Outcome>,
    results: Vec<SolverResult>,
    unknown_reason: String,
}

fn unsupported(e: &Expr) -> Option<&'static str> {
    match e {
        Expr::App(..) => Some("spec application"),
        Expr::DataApp(..) => Some("datatype application"),
        Expr::Forall(..) | Expr::Exists(..) => Some("quantifier"),
        Expr::Not(a)
        | Expr::BvNot(a)
        | Expr::BvNeg(a)
        | Expr::ZExt(a, _)
        | Expr::SExt(a, _)
        | Expr::Extract(a, ..) => unsupported(a),
        Expr::And(v) | Expr::Or(v) => v.iter().find_map(unsupported),
        Expr::Implies(a, b)
        | Expr::Eq(a, b)
        | Expr::BvBin(_, a, b)
        | Expr::BvCmp(_, a, b)
        | Expr::Concat(a, b) => unsupported(a).or_else(|| unsupported(b)),
        Expr::Ite(c, a, b) => unsupported(c)
            .or_else(|| unsupported(a))
            .or_else(|| unsupported(b)),
        Expr::Bool(_) | Expr::Bv(..) | Expr::Var(..) => None,
    }
}

fn validate_state_bool(ts: &TransitionSystem, e: &Expr, what: &str) -> Result<(), String> {
    if e.sort() != Sort::Bool {
        return Err(format!(
            "IC3: {what} is not Bool-sorted (refused by name; safety/seed/predicate formulas are Bool over boundary state)"
        ));
    }
    if let Some(kind) = unsupported(e) {
        return Err(format!(
            "IC3: {what} contains a {kind} (refused by name; no definition rides on IC3 queries)"
        ));
    }
    let mut free = BTreeMap::new();
    e.free_vars(&mut free);
    for (name, sort) in &free {
        match ts.state_sort(name) {
            None => {
                return Err(format!(
                    "IC3: {what} reads `{name}`, which is not boundary state (refused by name; input/internal-dependent obligations have no frame meaning -- encode a state flag or use BMC/prove_safety)"
                ));
            }
            Some(state_sort) if state_sort != *sort => {
                return Err(format!(
                    "IC3: {what} reads state `{name}` at sort {sort:?}, state sort is {state_sort:?} (refused by name)"
                ));
            }
            _ => {}
        }
    }
    Ok(())
}

fn collect_atoms(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::And(v) | Expr::Or(v) => {
            for x in v {
                collect_atoms(x, out);
            }
        }
        Expr::Implies(a, b) => {
            collect_atoms(a, out);
            collect_atoms(b, out);
        }
        Expr::Not(a) => collect_atoms(a, out),
        Expr::Eq(..) | Expr::BvCmp(..) => out.push(e.clone()),
        Expr::Var(_, Sort::Bool) => out.push(e.clone()),
        Expr::Ite(c, a, b) => {
            collect_atoms(c, out);
            collect_atoms(a, out);
            collect_atoms(b, out);
        }
        _ => {}
    }
}

fn normalize(sort: Sort, v: u128) -> u128 {
    match sort {
        Sort::Bool => (v != 0) as u128,
        Sort::Bv(w) if w < 128 => v & ((1u128 << w) - 1),
        _ => v,
    }
}

fn const_expr(sort: Sort, v: u128) -> Expr {
    match sort {
        Sort::Bool => Expr::Bool(v != 0),
        Sort::Bv(w) => Expr::bv(normalize(sort, v), w),
        Sort::Int => Expr::int(v as i128),
        Sort::Data(_) => unreachable!("datatype state refused in validation"),
    }
}

struct Engine<'a> {
    ts: &'a TransitionSystem,
    bad: &'a Expr,
    options: &'a Ic3Options,
    predicates: Vec<Expr>,
    /// Validated seed formula (explicit seed invariant
    /// and/or discharged auto-invariant), `true` when
    /// there is none. Asserted in every frame.
    seed_formula: Expr,
    seed_clauses: Vec<Expr>,
    seed_notes: Vec<String>,
    /// Clause cubes of F1..Fk (index 0 is F1).
    frames: Vec<Vec<Cube>>,
    queries: usize,
    blocked_cubes: usize,
    learned_clauses: usize,
}

impl<'a> Engine<'a> {
    fn need(&self) -> usize {
        match self.options.solver.policy {
            AgreementPolicy::PairRequired => 2,
            AgreementPolicy::SingleEngine => 1,
        }
    }

    fn discharge(&mut self, q: &Query) -> Result<Discharge, String> {
        if self.queries >= self.options.max_queries {
            return Ok(Discharge {
                outcome: None,
                results: Vec::new(),
                unknown_reason: format!(
                    "query cap {} reached (named cap; increase max_queries)",
                    self.options.max_queries
                ),
            });
        }
        self.queries += 1;
        let results = self.options.solver.check(q)?;
        let sat = results.iter().filter(|r| r.is_sat()).count();
        let unsat = results.iter().filter(|r| r.is_unsat()).count();
        let need = self.need();
        let outcome = if sat >= need && unsat == 0 {
            let model = results
                .iter()
                .filter_map(|r| r.model().cloned())
                .next()
                .unwrap_or_default();
            Some(Outcome::Sat(model))
        } else if unsat >= need && sat == 0 {
            Some(Outcome::Unsat)
        } else {
            None
        };
        let unknown_reason = if outcome.is_none() {
            let legs: Vec<String> = results
                .iter()
                .map(|r| format!("{}={:?}", r.solver, r.verdict))
                .collect();
            format!(
                "no counted verdict under {} policy ({})",
                self.options.solver.policy.name(),
                legs.join(", ")
            )
        } else {
            String::new()
        };
        Ok(Discharge {
            outcome,
            results,
            unknown_reason,
        })
    }

    fn assert_init(&self, q: &mut Query, cycle: usize) {
        for (name, expr) in &self.ts.init {
            let lhs = Expr::var(
                format!("{name}@{cycle}"),
                self.ts.state_sort(name).expect("init var validated"),
            );
            q.assert(Expr::eq(lhs, expr.clone()));
        }
    }

    fn assert_seed(&self, q: &mut Query, cycle: usize) {
        q.assert(self.ts.at_cycle(&self.seed_formula, cycle));
        for clause in &self.seed_clauses {
            q.assert(self.ts.at_cycle(clause, cycle));
        }
    }

    /// Frame `level` at `cycle`: F0 is init, Fk>=1 is
    /// seed + learned clauses of that frame.
    fn assert_frame(&self, q: &mut Query, level: usize, cycle: usize) {
        if level == 0 {
            self.assert_init(q, cycle);
        } else {
            for cube in &self.frames[level - 1] {
                q.assert(self.ts.at_cycle(&clause_expr(cube), cycle));
            }
        }
        self.assert_seed(q, cycle);
    }

    fn state_from_model(
        &self,
        model: &BTreeMap<String, u128>,
        cycle: usize,
    ) -> BTreeMap<String, u128> {
        self.ts
            .state
            .iter()
            .map(|v| {
                let raw = model
                    .get(&format!("{}@{cycle}", v.name))
                    .copied()
                    .unwrap_or(0);
                (v.name.clone(), normalize(v.sort, raw))
            })
            .collect()
    }

    fn inputs_from_model(
        &self,
        model: &BTreeMap<String, u128>,
        cycle: usize,
    ) -> BTreeMap<String, u128> {
        self.ts
            .inputs
            .iter()
            .map(|v| {
                let raw = model
                    .get(&format!("{}@{cycle}", v.name))
                    .copied()
                    .unwrap_or(0);
                (v.name.clone(), normalize(v.sort, raw))
            })
            .collect()
    }

    fn cube_from_state(&self, state: &BTreeMap<String, u128>) -> Cube {
        let mut cube = Vec::new();
        for pred in &self.predicates {
            let value = pred.eval(state) != 0;
            cube.push(Literal {
                pred: pred.clone(),
                value,
                state: None,
            });
        }
        for v in &self.ts.state {
            let value = normalize(v.sort, state.get(&v.name).copied().unwrap_or(0));
            cube.push(Literal {
                pred: Expr::eq(Expr::var(v.name.clone(), v.sort), const_expr(v.sort, value)),
                value: true,
                state: Some((v.name.clone(), value)),
            });
        }
        cube
    }

    fn cube_state(&self, cube: &Cube) -> BTreeMap<String, u128> {
        let mut state: BTreeMap<String, u128> =
            self.ts.state.iter().map(|v| (v.name.clone(), 0)).collect();
        for lit in cube {
            if let Some((name, value)) = &lit.state {
                state.insert(name.clone(), *value);
            }
        }
        state
    }

    /// Validate one seed formula: init => seed and
    /// seed /\ tick => seed'. `Ok(true)` discharged,
    /// `Ok(false)` refuted/unknown (caller decides
    /// refusal vs rejection note).
    fn seed_discharges(&mut self, seed: &Expr) -> Result<bool, String> {
        let mut q = Query::new();
        self.assert_init(&mut q, 0);
        q.assert(self.ts.at_cycle(seed, 0).not());
        if !matches!(self.discharge(&q)?.outcome, Some(Outcome::Unsat)) {
            return Ok(false);
        }
        let mut q = Query::new();
        self.ts.unroll_tick(&mut q, 0);
        q.assert(self.ts.at_cycle(seed, 0));
        q.assert(self.ts.at_cycle(seed, 1).not());
        Ok(matches!(self.discharge(&q)?.outcome, Some(Outcome::Unsat)))
    }
}

impl<'a> Engine<'a> {
    /// Cube disjoint from init? Counted UNSAT only;
    /// SAT/Unknown both answer false (no drop on an
    /// uncounted verdict).
    fn init_disjoint(&mut self, cube: &Cube) -> Result<bool, String> {
        let mut q = Query::new();
        self.assert_init(&mut q, 0);
        q.assert(self.ts.at_cycle(&cube_expr(cube), 0));
        Ok(matches!(self.discharge(&q)?.outcome, Some(Outcome::Unsat)))
    }

    /// `F(level-1) /\ !cube /\ tick => !cube'`, counted
    /// UNSAT only.
    fn relative_inductive(&mut self, cube: &Cube, level: usize) -> Result<bool, String> {
        let mut q = Query::new();
        self.ts.unroll_tick(&mut q, 0);
        self.assert_frame(&mut q, level - 1, 0);
        q.assert(self.ts.at_cycle(&cube_expr(cube), 0).not());
        q.assert(self.ts.at_cycle(&cube_expr(cube), 1));
        Ok(matches!(self.discharge(&q)?.outcome, Some(Outcome::Unsat)))
    }

    /// MIC generalization: drop literals (state
    /// equalities first, predicate literals last, so
    /// relational clauses survive) while the cube stays
    /// init-disjoint and inductive relative
    /// to `F(level-1)`. The starting cube already
    /// satisfies both (checked by the caller), so
    /// the result is a valid clause cube even when a
    /// drop query is Unknown -- the literal is kept.
    fn generalize(&mut self, cube: &Cube, level: usize) -> Result<Cube, String> {
        let mut current = cube.clone();
        let mut order: Vec<String> = cube
            .iter()
            .filter(|l| l.state.is_some())
            .map(|l| l.key())
            .collect();
        order.extend(cube.iter().filter(|l| l.state.is_none()).map(|l| l.key()));
        for key in order {
            if current.len() <= 1 {
                break;
            }
            let Some(pos) = current.iter().position(|l| l.key() == key) else {
                continue;
            };
            let mut candidate = current.clone();
            candidate.remove(pos);
            if self.init_disjoint(&candidate)?
                && self.relative_inductive(&candidate, level)?
            {
                current = candidate;
            }
        }
        Ok(current)
    }

    fn clause_subsumed(frame: &[Cube], cube: &Cube) -> bool {
        let key = cube_key(cube);
        frame.iter().any(|existing| {
            let existing_key = cube_key(existing);
            existing_key.iter().all(|k| key.contains(k))
        })
    }

    /// Add clause `!cube` to frames F1..=Flevel, with
    /// subsumption (a stronger existing clause wins; a
    /// stronger new clause replaces weaker ones).
    fn add_clause(&mut self, cube: &Cube, level: usize) -> Result<(), Flow> {
        let key = cube_key(cube);
        let mut added = false;
        for frame in self.frames.iter_mut().take(level) {
            if Self::clause_subsumed(frame, cube) {
                continue;
            }
            frame.retain(|existing| {
                let existing_key = cube_key(existing);
                !key.iter().all(|k| existing_key.contains(k))
            });
            frame.push(cube.clone());
            added = true;
        }
        if added {
            self.learned_clauses += 1;
        }
        let total: usize = self.frames.iter().map(|f| f.len()).sum();
        if total > self.options.max_clauses {
            return Err(Flow::Unknown(format!(
                "clause cap {} reached ({total} frame clauses; named cap, increase max_clauses)",
                self.options.max_clauses
            )));
        }
        Ok(())
    }

    /// Block an exact-state cube at `level`: learn a
    /// clause excluding it from F1..=Flevel, or return
    /// the counterexample trace ending at the cube state
    /// (the caller appends its own transition to bad).
    fn block(&mut self, cube: &Cube, level: usize) -> Result<(), Flow> {
        // Already excluded at this level by a stronger
        // or equal clause.
        if level >= 1 && Self::clause_subsumed(&self.frames[level - 1], cube) {
            return Ok(());
        }
        // Cube reachable at init: the trace is this
        // state alone; parents append their transitions.
        let mut q = Query::new();
        self.assert_init(&mut q, 0);
        q.assert(self.ts.at_cycle(&cube_expr(cube), 0));
        match self.discharge(&q).map_err(Flow::Hard)?.outcome {
            Some(Outcome::Sat(_)) => {
                return Err(Flow::Counterexample(Ic3Counterexample {
                    states: vec![self.cube_state(cube)],
                    inputs: Vec::new(),
                }));
            }
            Some(Outcome::Unsat) => {}
            None => {
                return Err(Flow::Unknown(
                    "init-intersection query returned no counted verdict".into(),
                ));
            }
        }
        loop {
            // Predecessor in F(level-1) outside the cube.
            let mut q = Query::new();
            self.ts.unroll_tick(&mut q, 0);
            self.assert_frame(&mut q, level - 1, 0);
            q.assert(self.ts.at_cycle(&cube_expr(cube), 0).not());
            q.assert(self.ts.at_cycle(&cube_expr(cube), 1));
            let discharge = self.discharge(&q).map_err(Flow::Hard)?;
            match discharge.outcome {
                Some(Outcome::Unsat) => {
                    let generalized = self.generalize(cube, level).map_err(Flow::Hard)?;
                    self.add_clause(&generalized, level)?;
                    self.blocked_cubes += 1;
                    return Ok(());
                }
                Some(Outcome::Sat(model)) => {
                    let pred_state = self.state_from_model(&model, 0);
                    let pred_inputs = self.inputs_from_model(&model, 0);
                    if level == 1 {
                        // Predecessor is an init state.
                        return Err(Flow::Counterexample(Ic3Counterexample {
                            states: vec![pred_state, self.cube_state(cube)],
                            inputs: vec![pred_inputs],
                        }));
                    }
                    let pred_cube = self.cube_from_state(&pred_state);
                    match self.block(&pred_cube, level - 1) {
                        Ok(()) => continue,
                        Err(Flow::Counterexample(mut cex)) => {
                            cex.inputs.push(pred_inputs);
                            cex.states.push(self.cube_state(cube));
                            return Err(Flow::Counterexample(cex));
                        }
                        Err(other) => return Err(other),
                    }
                }
                None => {
                    return Err(Flow::Unknown(format!(
                        "predecessor query at frame {level}: {}",
                        discharge.unknown_reason
                    )));
                }
            }
        }
    }

    /// Push clauses forward while inductive relative to
    /// their frame. Returns the invariant frame level
    /// when two adjacent frames become equal.
    fn propagate(&mut self) -> Result<Option<usize>, Flow> {
        let frontier = self.frames.len();
        for level in 1..frontier {
            let clauses = self.frames[level - 1].clone();
            for cube in clauses {
                if Self::clause_subsumed(&self.frames[level], &cube) {
                    continue;
                }
                let mut q = Query::new();
                self.ts.unroll_tick(&mut q, 0);
                self.assert_frame(&mut q, level, 0);
                q.assert(self.ts.at_cycle(&cube_expr(&cube), 1));
                let discharge = self.discharge(&q).map_err(Flow::Hard)?;
                match discharge.outcome {
                    Some(Outcome::Unsat) => {
                        // Add to the next frame only;
                        // earlier frames already carry it
                        // or a stronger clause.
                        let key = cube_key(&cube);
                        let frame = &mut self.frames[level];
                        frame.retain(|existing| {
                            let existing_key = cube_key(existing);
                            !key.iter().all(|k| existing_key.contains(k))
                        });
                        frame.push(cube);
                    }
                    Some(Outcome::Sat(_)) => {}
                    None => {
                        return Err(Flow::Unknown(format!(
                            "propagation query at frame {level}: {}",
                            discharge.unknown_reason
                        )));
                    }
                }
            }
        }
        for level in 1..frontier {
            let a: BTreeSet<Vec<String>> = self.frames[level - 1].iter().map(cube_key).collect();
            let b: BTreeSet<Vec<String>> = self.frames[level].iter().map(cube_key).collect();
            if a == b {
                return Ok(Some(level));
            }
        }
        Ok(None)
    }
}

impl<'a> Engine<'a> {
    fn invariant_at(&self, level: usize) -> (Expr, Vec<Expr>) {
        let clauses: Vec<Expr> = self.frames[level - 1].iter().map(clause_expr).collect();
        let mut parts = vec![self.seed_formula.clone()];
        parts.extend(self.seed_clauses.iter().cloned());
        parts.extend(clauses.iter().cloned());
        (Expr::and(parts), clauses)
    }

    /// Independent final verification: the candidate
    /// invariant must discharge init / safety / step
    /// under the agreement policy. The search is never
    /// its own proof.
    fn verify_invariant(
        &mut self,
        invariant: &Expr,
    ) -> Result<(bool, Vec<Ic3Obligation>, String), String> {
        let mut obligations = Vec::new();
        let mut all_unsat = true;
        let mut reason = String::new();

        let mut q = Query::new();
        self.assert_init(&mut q, 0);
        q.assert(self.ts.at_cycle(invariant, 0).not());
        let d = self.discharge(&q)?;
        if !matches!(d.outcome, Some(Outcome::Unsat)) {
            all_unsat = false;
            reason = format!("invariant base not discharged: {}", d.unknown_reason);
        }
        obligations.push(Ic3Obligation {
            name: "ic3-invariant-base",
            results: d.results,
        });

        let mut q = Query::new();
        q.assert(self.ts.at_cycle(invariant, 0));
        q.assert(self.ts.at_cycle(self.bad, 0));
        let d = self.discharge(&q)?;
        if !matches!(d.outcome, Some(Outcome::Unsat)) {
            all_unsat = false;
            if reason.is_empty() {
                reason = format!("invariant safety not discharged: {}", d.unknown_reason);
            }
        }
        obligations.push(Ic3Obligation {
            name: "ic3-invariant-safety",
            results: d.results,
        });

        let mut q = Query::new();
        self.ts.unroll_tick(&mut q, 0);
        q.assert(self.ts.at_cycle(invariant, 0));
        q.assert(self.ts.at_cycle(invariant, 1).not());
        let d = self.discharge(&q)?;
        if !matches!(d.outcome, Some(Outcome::Unsat)) {
            all_unsat = false;
            if reason.is_empty() {
                reason = format!("invariant step not discharged: {}", d.unknown_reason);
            }
        }
        obligations.push(Ic3Obligation {
            name: "ic3-invariant-step",
            results: d.results,
        });

        Ok((all_unsat, obligations, reason))
    }

    /// Concrete replay of a counterexample trace: init
    /// holds at state 0, every tick is legal and lands
    /// on the next recorded state, `bad` holds at the
    /// last state. A trace that does not replay is
    /// `Unknown`, never a counterexample.
    fn replay(&self, cex: &Ic3Counterexample) -> Result<(), String> {
        if cex.states.is_empty() || cex.inputs.len() + 1 != cex.states.len() {
            return Err("counterexample trace shape is malformed".into());
        }
        for (name, expr) in &self.ts.init {
            let want = expr.eval(&BTreeMap::new());
            let got = cex.states[0].get(name).copied().unwrap_or(0);
            let sort = self.ts.state_sort(name).expect("init var validated");
            if normalize(sort, got) != normalize(sort, want) {
                return Err(format!(
                    "counterexample initial state disagrees with init on `{name}`"
                ));
            }
        }
        for (i, inputs) in cex.inputs.iter().enumerate() {
            let (_env, next, _outputs, legal, _violated) =
                self.ts.eval_tick(&cex.states[i], inputs);
            if !legal {
                return Err(format!("counterexample tick {i} is not legal"));
            }
            for v in &self.ts.state {
                let got = normalize(v.sort, next.get(&v.name).copied().unwrap_or(0));
                let want = normalize(v.sort, cex.states[i + 1].get(&v.name).copied().unwrap_or(0));
                if got != want {
                    return Err(format!(
                        "counterexample tick {i} next state disagrees on `{}`",
                        v.name
                    ));
                }
            }
        }
        if self.bad.eval(cex.states.last().expect("nonempty")) == 0 {
            return Err("counterexample last state is not bad".into());
        }
        Ok(())
    }

    fn report(
        &self,
        verdict: Ic3Verdict,
        invariant: Option<Expr>,
        clauses: Vec<Expr>,
        final_obligations: Vec<Ic3Obligation>,
    ) -> Ic3Report {
        Ic3Report {
            verdict,
            invariant,
            clauses,
            frames: self
                .frames
                .iter()
                .map(|f| f.iter().map(clause_expr).collect())
                .collect(),
            queries: self.queries,
            blocked_cubes: self.blocked_cubes,
            learned_clauses: self.learned_clauses,
            assumptions: self.ts.assumptions.clone(),
            seed_notes: self.seed_notes.clone(),
            final_obligations,
            solver_description: self.options.solver.describe(),
        }
    }

    fn run(&mut self) -> Result<Ic3Report, String> {
        // Init must be satisfiable: a contradictory init
        // formula is an encoding bug, not a proof.
        let mut q = Query::new();
        self.assert_init(&mut q, 0);
        let d = self.discharge(&q)?;
        match d.outcome {
            Some(Outcome::Sat(_)) => {}
            Some(Outcome::Unsat) => {
                return Ok(self.report(
                    Ic3Verdict::Unknown(
                        "init formula is unsatisfiable (named; encoding bug, not a proof)".into(),
                    ),
                    None,
                    Vec::new(),
                    Vec::new(),
                ));
            }
            None => {
                return Ok(self.report(
                    Ic3Verdict::Unknown(format!("init query: {}", d.unknown_reason)),
                    None,
                    Vec::new(),
                    Vec::new(),
                ));
            }
        }
        // Bad at init is a zero-tick counterexample.
        let mut q = Query::new();
        self.assert_init(&mut q, 0);
        q.assert(self.ts.at_cycle(self.bad, 0));
        let d = self.discharge(&q)?;
        match d.outcome {
            Some(Outcome::Sat(model)) => {
                let cex = Ic3Counterexample {
                    states: vec![self.state_from_model(&model, 0)],
                    inputs: Vec::new(),
                };
                let verdict = match self.replay(&cex) {
                    Ok(()) => Ic3Verdict::Counterexample(cex),
                    Err(why) => Ic3Verdict::Unknown(format!(
                        "initial bad model failed concrete replay: {why}"
                    )),
                };
                return Ok(self.report(verdict, None, Vec::new(), Vec::new()));
            }
            Some(Outcome::Unsat) => {}
            None => {
                return Ok(self.report(
                    Ic3Verdict::Unknown(format!("initial bad query: {}", d.unknown_reason)),
                    None,
                    Vec::new(),
                    Vec::new(),
                ));
            }
        }

        loop {
            let frontier = self.frames.len();
            let mut q = Query::new();
            self.assert_frame(&mut q, frontier, 0);
            q.assert(self.ts.at_cycle(self.bad, 0));
            let d = self.discharge(&q)?;
            match d.outcome {
                Some(Outcome::Sat(model)) => {
                    let state = self.state_from_model(&model, 0);
                    let cube = self.cube_from_state(&state);
                    match self.block(&cube, frontier) {
                        Ok(()) => continue,
                        Err(Flow::Counterexample(cex)) => {
                            let verdict = match self.replay(&cex) {
                                Ok(()) => Ic3Verdict::Counterexample(cex),
                                Err(why) => Ic3Verdict::Unknown(format!(
                                    "counterexample model failed concrete replay: {why}"
                                )),
                            };
                            return Ok(self.report(verdict, None, Vec::new(), Vec::new()));
                        }
                        Err(Flow::Unknown(why)) => {
                            return Ok(self.report(
                                Ic3Verdict::Unknown(why),
                                None,
                                Vec::new(),
                                Vec::new(),
                            ));
                        }
                        Err(Flow::Hard(e)) => return Err(e),
                    }
                }
                Some(Outcome::Unsat) => match self.propagate() {
                    Ok(Some(level)) => {
                        let (invariant, clauses) = self.invariant_at(level);
                        let (proven, obligations, reason) = self.verify_invariant(&invariant)?;
                        let verdict = if proven {
                            Ic3Verdict::Proven
                        } else {
                            Ic3Verdict::Unknown(format!(
                                "candidate invariant from frame {level} failed final verification: {reason}"
                            ))
                        };
                        return Ok(self.report(verdict, Some(invariant), clauses, obligations));
                    }
                    Ok(None) => {
                        if frontier >= self.options.max_frames {
                            return Ok(self.report(
                                Ic3Verdict::Unknown(format!(
                                    "frame cap {} reached without adjacent equal frames (named cap; increase max_frames)",
                                    self.options.max_frames
                                )),
                                None,
                                Vec::new(),
                                Vec::new(),
                            ));
                        }
                        self.frames.push(Vec::new());
                    }
                    Err(Flow::Unknown(why)) => {
                        return Ok(self.report(
                            Ic3Verdict::Unknown(why),
                            None,
                            Vec::new(),
                            Vec::new(),
                        ));
                    }
                    Err(Flow::Counterexample(_)) => {
                        unreachable!("propagation returns no counterexample")
                    }
                    Err(Flow::Hard(e)) => return Err(e),
                },
                None => {
                    return Ok(self.report(
                        Ic3Verdict::Unknown(format!(
                            "frontier bad query at frame {frontier}: {}",
                            d.unknown_reason
                        )),
                        None,
                        Vec::new(),
                        Vec::new(),
                    ));
                }
            }
        }
    }
}

/// Prove state safety `!bad` by IC3/PDR invariant
/// strengthening, solver configuration from the
/// environment, default options otherwise.
pub fn prove_safety_ic3(ts: &TransitionSystem, bad: &Expr) -> Result<Ic3Report, String> {
    let mut options = Ic3Options::default();
    options.solver = SolverConfig::from_env()?;
    prove_safety_ic3_with(ts, bad, &options)
}

/// [`prove_safety_ic3`] with explicit options
/// (predicates, seed material, caps, solver policy).
pub fn prove_safety_ic3_with(
    ts: &TransitionSystem,
    bad: &Expr,
    options: &Ic3Options,
) -> Result<Ic3Report, String> {
    if options.max_frames == 0 || options.max_frames > 128 {
        return Err(format!(
            "IC3: max_frames {} outside 1..=128 (refused by name)",
            options.max_frames
        ));
    }
    if options.max_clauses == 0 {
        return Err("IC3: max_clauses 0 (refused by name)".into());
    }
    if options.max_queries == 0 {
        return Err("IC3: max_queries 0 (refused by name)".into());
    }
    options.solver.check_shape()?;
    if ts.state.is_empty() {
        return Err(
            "IC3: transition system has no boundary state (refused by name; use BMC/prove_safety)"
                .into(),
        );
    }
    let mut state_names = BTreeSet::new();
    for v in &ts.state {
        if !state_names.insert(v.name.clone()) {
            return Err(format!(
                "IC3: duplicate state variable `{}` (refused by name)",
                v.name
            ));
        }
        match v.sort {
            Sort::Bool | Sort::Int => {}
            Sort::Bv(0) => {
                return Err(format!(
                    "IC3: state `{}` has zero-width bitvector sort (refused by name)",
                    v.name
                ));
            }
            Sort::Bv(_) => {}
            Sort::Data(name) => {
                return Err(format!(
                    "IC3: state `{}` has datatype sort {name} (refused by name; cubes are scalar equalities)",
                    v.name
                ));
            }
        }
    }
    let mut next_names = BTreeSet::new();
    for (name, expr) in &ts.next_state {
        if !state_names.contains(name) || !next_names.insert(name.clone()) {
            return Err(format!(
                "IC3: next_state entry `{name}` is not a unique state variable (refused by name)"
            ));
        }
        if let Some(kind) = unsupported(expr) {
            return Err(format!(
                "IC3: next_state `{name}` contains a {kind} (refused by name)"
            ));
        }
    }
    if next_names.len() != ts.state.len() {
        return Err(
            "IC3: next_state does not cover every state variable (refused by name; an unconstrained next value has no concrete replay)"
                .into(),
        );
    }
    let mut init_names = BTreeSet::new();
    for (name, expr) in &ts.init {
        if !state_names.contains(name) || !init_names.insert(name.clone()) {
            return Err(format!(
                "IC3: init entry `{name}` is not a unique state variable (refused by name)"
            ));
        }
        let mut free = BTreeMap::new();
        expr.free_vars(&mut free);
        if !free.is_empty() || unsupported(expr).is_some() {
            return Err(format!(
                "IC3: init value for `{name}` is not a closed constant expression (refused by name)"
            ));
        }
    }
    for assign in &ts.step {
        if let Some(kind) = unsupported(&assign.expr) {
            return Err(format!(
                "IC3: step assignment `{}` contains a {kind} (refused by name)",
                assign.target
            ));
        }
    }
    for constraint in &ts.constraints {
        if let Some(kind) = unsupported(constraint) {
            return Err(format!(
                "IC3: legality constraint contains a {kind} (refused by name)"
            ));
        }
    }
    validate_state_bool(ts, bad, "bad predicate")?;
    for (i, pred) in options.predicates.iter().enumerate() {
        validate_state_bool(ts, pred, &format!("predicate[{i}]"))?;
    }
    for (i, clause) in options.seed_clauses.iter().enumerate() {
        validate_state_bool(ts, clause, &format!("seed clause[{i}]"))?;
    }
    if let Some(seed) = &options.seed_invariant {
        validate_state_bool(ts, seed, "seed invariant")?;
    }
    if options.use_auto_invariant {
        if let Some(auto) = &ts.auto_invariant {
            validate_state_bool(ts, auto, "auto-invariant")?;
        }
    }

    // Predicate vocabulary: user predicates first, then
    // atoms from bad/seed formulas, then Bool state.
    const MAX_PREDICATES: usize = 64;
    if options.predicates.len() > MAX_PREDICATES {
        return Err(format!(
            "IC3: {} user predicates over cap {MAX_PREDICATES} (refused by name)",
            options.predicates.len()
        ));
    }
    let mut predicates: Vec<Expr> = Vec::new();
    let mut predicate_keys = BTreeSet::new();
    let mut add_predicate = |pred: Expr, predicates: &mut Vec<Expr>| {
        if predicate_keys.insert(format!("{pred}")) {
            predicates.push(pred);
        }
    };
    for pred in &options.predicates {
        add_predicate(pred.clone(), &mut predicates);
    }
    let mut atoms = Vec::new();
    collect_atoms(bad, &mut atoms);
    if let Some(seed) = &options.seed_invariant {
        collect_atoms(seed, &mut atoms);
    }
    for clause in &options.seed_clauses {
        collect_atoms(clause, &mut atoms);
    }
    if options.use_auto_invariant {
        if let Some(auto) = &ts.auto_invariant {
            collect_atoms(auto, &mut atoms);
        }
    }
    for v in &ts.state {
        if v.sort == Sort::Bool {
            atoms.push(Expr::bool_var(v.name.clone()));
        }
    }
    let mut truncated = false;
    for atom in atoms {
        if predicates.len() >= MAX_PREDICATES {
            truncated = true;
            break;
        }
        add_predicate(atom, &mut predicates);
    }

    let mut engine = Engine {
        ts,
        bad,
        options,
        predicates,
        seed_formula: Expr::Bool(true),
        seed_clauses: Vec::new(),
        seed_notes: Vec::new(),
        frames: vec![Vec::new()],
        queries: 0,
        blocked_cubes: 0,
        learned_clauses: 0,
    };
    if truncated {
        engine.seed_notes.push(format!(
            "predicate vocabulary truncated at cap {MAX_PREDICATES} (completeness only; soundness unaffected)"
        ));
    }

    // Seed validation: explicit material refuses by
    // name when it does not discharge; the
    // auto-invariant is rejected with a note instead.
    let mut seed_parts: Vec<Expr> = Vec::new();
    if let Some(seed) = &options.seed_invariant {
        if engine.seed_discharges(seed)? {
            seed_parts.push(seed.clone());
            engine
                .seed_notes
                .push("explicit seed invariant discharged (init + step)".into());
        } else {
            return Err(
                "IC3: explicit seed invariant does not discharge init + preservation (refused by name; seed material is never assumed)"
                    .into(),
            );
        }
    }
    if options.use_auto_invariant {
        if let Some(auto) = &ts.auto_invariant {
            if engine.seed_discharges(auto)? {
                seed_parts.push(auto.clone());
                engine
                    .seed_notes
                    .push("auto-invariant discharged and used as seed".into());
            } else {
                engine.seed_notes.push(
                    "auto-invariant did not discharge init + preservation; rejected, search continues without it (never assumed)"
                        .into(),
                );
            }
        }
    }
    engine.seed_formula = Expr::and(seed_parts);

    // Seed clauses discharge relative to the whole
    // seed (formula + all clauses).
    if !options.seed_clauses.is_empty() {
        let seed_all = Expr::and(
            std::iter::once(engine.seed_formula.clone())
                .chain(options.seed_clauses.iter().cloned())
                .collect(),
        );
        for (i, clause) in options.seed_clauses.iter().enumerate() {
            let mut q = Query::new();
            engine.assert_init(&mut q, 0);
            q.assert(ts.at_cycle(clause, 0).not());
            let base = matches!(engine.discharge(&q)?.outcome, Some(Outcome::Unsat));
            let mut q = Query::new();
            ts.unroll_tick(&mut q, 0);
            q.assert(ts.at_cycle(&seed_all, 0));
            q.assert(ts.at_cycle(clause, 1).not());
            let step = matches!(engine.discharge(&q)?.outcome, Some(Outcome::Unsat));
            if !base || !step {
                return Err(format!(
                    "IC3: seed clause[{i}] does not discharge init + preservation relative to the seed (refused by name; seed material is never assumed)"
                ));
            }
        }
        engine.seed_clauses = options.seed_clauses.clone();
        engine.seed_notes.push(format!(
            "{} seed clause(s) discharged relative to the seed",
            options.seed_clauses.len()
        ));
    }

    engine.run()
}
