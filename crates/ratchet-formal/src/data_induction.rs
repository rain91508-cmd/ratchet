//! Structural induction over spec inductive datatypes,
//! discharged by SMT.
//!
//! Plain SMT discharge does not do induction: a quantified
//! recursive equation unfolds one step, so a theorem like
//! the append/length homomorphism
//! `len(append(xs, ys)) == len(xs) + len(ys)` for all `xs`
//! is `Unknown` as a single query (the Lean route states
//! and proves it with a proof term). This module is the
//! SMT route: the caller supplies a *motive* -- a Bool
//! expression over an induction variable of datatype sort,
//! possibly with other free parameters -- and the module
//! generates the structural-induction obligations, one per
//! constructor:
//!
//! ```text
//! for each constructor C(f0, ..., fn) of the datatype:
//!     (induction hypotheses for every field whose sort
//!      carries a motive)  =>  motive[C(fields) / var]
//! ```
//!
//! Each obligation is discharged pair-required (negation
//! UNSAT on any two independent engines) with the spec
//! definitions (`define-fun-rec` recursive specs over the
//! datatype) on the query, so the recursive definitions
//! unfold exactly one constructor step -- which is all a
//! structural step needs. All obligations discharged is a
//! proof of `forall var, motive` (parameters universally
//! quantified): the induction principle itself is the
//! meta-theorem, the solver only checks the cases.
//!
//! Mutual datatypes take one motive per sort
//! ([`prove_by_mutual_induction`]); a field whose sort
//! carries a motive contributes that motive at the field
//! as its induction hypothesis. A field of a datatype sort
//! with no motive contributes no hypothesis -- the
//! obligation is still sound, just stronger; supply a
//! motive for that sort (mutual form) when the step needs
//! it. Nested recursion through another datatype
//! (`Rose = Node(List<Rose>)`) gets no hypothesis for the
//! elements inside the container field: the motive for
//! `List` would speak about the whole list, not about
//! `Rose` elements. That boundary is named, not papered
//! over; strengthen the motive or use the Lean route.
//!
//! Parameters other than the induction variable are fixed
//! across the step (the hypothesis is the motive at the
//! recursive field with the same parameters). When the
//! step needs the hypothesis at different parameter
//! values, generalize: put the parameter quantifier inside
//! the motive (`forall(ys, List, P(xs, ys))`), so the
//! hypothesis is the generalized statement.
//!
//! Named assumptions may be supplied; they must not
//! mention an induction variable, they are named in the
//! report, and a satisfiability leg runs first so
//! contradictory assumptions report
//! [`InductionVerdict::VacuousAssumptions`], never a
//! vacuous proof. A SAT obligation leg is a genuine
//! refutation of that case (constructor fields range over
//! all values of their sorts), reported
//! [`InductionVerdict::NotProven`] with the leg named;
//! scalar model assignments ride along when the solver
//! returns them (datatype-valued assignments have no
//! portable model spelling). Measured boundary: cvc5 is
//! incomplete on SAT recursive-datatype queries (returns
//! Unknown where z3 refutes), and bitwuzla has no
//! datatype theory, so a false case commonly reports
//! Unknown naming the case with a SAT leg present --
//! never Proven. Proof (UNSAT) legs discharge on both
//! engines.

use crate::smt::{DataTypeDef, Expr, FunDef, Query, SolverResult, Sort};
use crate::solver::SolverConfig;
use std::collections::BTreeMap;

/// One induction motive: `motive` is a Bool expression
/// whose free variable `var` has sort `Data(datatype)`.
/// Other free variables are parameters, fixed across the
/// step and universally quantified in the theorem.
#[derive(Clone, Debug)]
pub struct InductionMotive {
    pub var: String,
    pub datatype: &'static str,
    pub motive: Expr,
}

impl InductionMotive {
    pub fn new(var: impl Into<String>, datatype: &'static str, motive: Expr) -> InductionMotive {
        InductionMotive {
            var: var.into(),
            datatype,
            motive,
        }
    }
}

/// One generated structural-induction obligation: prove
/// `goal` assuming `hypotheses` (the induction hypotheses
/// for recursive fields; empty for a base constructor).
/// Field variables are fresh (`__ind_<ctor>_<i>`), free in
/// both, and universally quantified by the discharge.
#[derive(Clone, Debug)]
pub struct InductionObligation {
    /// `<datatype>.<ctor>` (the case name).
    pub name: String,
    pub datatype: &'static str,
    pub ctor: String,
    /// (field variable, sort) in constructor order.
    pub fields: Vec<(String, Sort)>,
    pub hypotheses: Vec<Expr>,
    pub goal: Expr,
}

/// Per-obligation discharge record.
#[derive(Clone, Debug)]
pub struct InductionLeg {
    pub name: String,
    /// `Proven` / `Refuted` / `Unknown` for this case.
    pub status: &'static str,
    pub legs: Vec<SolverResult>,
    /// Scalar model assignments on a refuted leg.
    pub model: BTreeMap<String, u128>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum InductionVerdict {
    /// Every case discharged pair-required: the motive
    /// holds for every value of the datatype (modulo the
    /// named assumptions).
    Proven,
    /// A case obligation is false (pair-required SAT on
    /// its negation); the leg is named.
    NotProven(String),
    /// No pair-required definite verdict on some leg.
    Unknown(String),
    /// The named assumptions are unsatisfiable
    /// (pair-required): no vacuous proof is reported.
    VacuousAssumptions,
}

#[derive(Clone, Debug)]
pub struct InductionReport {
    pub verdict: InductionVerdict,
    pub legs: Vec<InductionLeg>,
    /// Named assumptions the proof is modulo.
    pub assumptions: Vec<String>,
    pub solver: String,
}

impl InductionReport {
    pub fn proven(&self) -> bool {
        self.verdict == InductionVerdict::Proven
    }
    pub fn summary(&self) -> String {
        let legs = self
            .legs
            .iter()
            .map(|l| format!("{}:{}", l.name, l.status))
            .collect::<Vec<_>>()
            .join(", ");
        format!(
            "datatype induction {:?} [{}] modulo assumptions [{}] ({})",
            self.verdict,
            legs,
            self.assumptions.join("; "),
            self.solver
        )
    }
}

fn validate(
    datatypes: &[DataTypeDef],
    motives: &[InductionMotive],
    assumptions: &[(String, Expr)],
) -> Result<(), String> {
    if datatypes.is_empty() {
        return Err("datatype induction: no datatype definitions (named refusal)".into());
    }
    if motives.is_empty() {
        return Err("datatype induction: no motive (named refusal)".into());
    }
    let mut names: Vec<&str> = Vec::new();
    for dt in datatypes {
        if names.contains(&dt.name) {
            return Err(format!(
                "datatype induction: duplicate datatype definition `{}` (named refusal)",
                dt.name
            ));
        }
        names.push(dt.name);
        // Every field datatype must be in the group, so the
        // declare-datatypes emission is closed.
        for (ctor, fields) in &dt.ctors {
            for (sel, sort) in fields {
                if let Sort::Data(f) = sort {
                    if !datatypes.iter().any(|d| d.name == *f) {
                        return Err(format!(
                            "datatype induction: field `{sel}` of `{ctor}` has datatype sort `{f}` with no definition in the group (named refusal)"
                        ));
                    }
                }
            }
        }
    }
    // Inhabitedness (least fixed point): a datatype with no
    // base constructor (`Loop(Loop)`) has no values to
    // induct over; refuse by name instead of letting the
    // step obligation vacuously "prove" the motive.
    let mut inhabited: Vec<&str> = Vec::new();
    loop {
        let mut grew = false;
        for dt in datatypes {
            if inhabited.contains(&dt.name) {
                continue;
            }
            let ok = dt.ctors.iter().any(|(_, fields)| {
                fields.iter().all(|(_, s)| match s {
                    Sort::Data(f) => inhabited.contains(f),
                    _ => true,
                })
            });
            if ok {
                inhabited.push(dt.name);
                grew = true;
            }
        }
        if !grew {
            break;
        }
    }
    let mut motive_sorts: Vec<&str> = Vec::new();
    for m in motives {
        let dt = datatypes
            .iter()
            .find(|d| d.name == m.datatype)
            .ok_or_else(|| {
                format!(
                    "datatype induction: motive datatype `{}` has no definition in the group (named refusal)",
                    m.datatype
                )
            })?;
        if motive_sorts.contains(&m.datatype) {
            return Err(format!(
                "datatype induction: two motives for datatype `{}` (named refusal; conjoin them into one motive)",
                m.datatype
            ));
        }
        motive_sorts.push(m.datatype);
        if !inhabited.contains(&dt.name) {
            return Err(format!(
                "datatype induction: datatype `{}` has no base constructor (uninhabited; named refusal)",
                dt.name
            ));
        }
        if m.var.is_empty() {
            return Err("datatype induction: empty induction variable name (named refusal)".into());
        }
        if m.motive.sort() != Sort::Bool {
            return Err(format!(
                "datatype induction: motive over `{}` is {:?}-sorted, not Bool (named refusal)",
                m.var,
                m.motive.sort()
            ));
        }
        let mut free = BTreeMap::new();
        m.motive.free_vars(&mut free);
        match free.get(&m.var) {
            None => {
                return Err(format!(
                    "datatype induction: motive does not mention induction variable `{}` (named refusal)",
                    m.var
                ))
            }
            Some(s) if *s != dt.sort() => {
                return Err(format!(
                    "datatype induction: induction variable `{}` has sort {s:?} in the motive, datatype `{}` is {:?} (named refusal)",
                    m.var,
                    dt.name,
                    dt.sort()
                ))
            }
            _ => {}
        }
    }
    for (name, a) in assumptions {
        if name.is_empty() {
            return Err("datatype induction: unnamed assumption (named refusal)".into());
        }
        if a.sort() != Sort::Bool {
            return Err(format!(
                "datatype induction: assumption `{name}` is {:?}-sorted, not Bool (named refusal)",
                a.sort()
            ));
        }
        let mut free = BTreeMap::new();
        a.free_vars(&mut free);
        for m in motives {
            if free.contains_key(&m.var) {
                return Err(format!(
                    "datatype induction: assumption `{name}` mentions induction variable `{}` (named refusal; assumptions are parameter facts, fixed across the step)",
                    m.var
                ));
            }
        }
    }
    Ok(())
}

/// Generate the structural-induction obligations for the
/// motives over the datatype group. Pure: no discharge.
/// Field variables are fresh against every free variable
/// of the motives and assumptions.
pub fn induction_obligations(
    datatypes: &[DataTypeDef],
    motives: &[InductionMotive],
    assumptions: &[(String, Expr)],
) -> Result<Vec<InductionObligation>, String> {
    validate(datatypes, motives, assumptions)?;
    let mut taken: Vec<String> = Vec::new();
    for m in motives {
        let mut free = BTreeMap::new();
        m.motive.free_vars(&mut free);
        taken.extend(free.into_keys());
    }
    for (_, a) in assumptions {
        let mut free = BTreeMap::new();
        a.free_vars(&mut free);
        taken.extend(free.into_keys());
    }
    let fresh = |base: String, taken: &mut Vec<String>| -> String {
        let mut cand = base.clone();
        let mut k = 0usize;
        while taken.contains(&cand) {
            k += 1;
            cand = format!("{base}_{k}");
        }
        taken.push(cand.clone());
        cand
    };
    let mut out = Vec::new();
    for m in motives {
        let dt = datatypes.iter().find(|d| d.name == m.datatype).unwrap();
        for (ctor, fields) in &dt.ctors {
            let mut field_vars: Vec<(String, Sort)> = Vec::new();
            let mut args: Vec<Expr> = Vec::new();
            for (i, (_, sort)) in fields.iter().enumerate() {
                let name = fresh(format!("__ind_{ctor}_{i}"), &mut taken);
                args.push(Expr::var(name.clone(), *sort));
                field_vars.push((name, *sort));
            }
            let value = dt.construct(ctor, args.clone())?;
            let goal = m
                .motive
                .subst(&[(m.var.clone(), value)].into_iter().collect());
            let mut hypotheses = Vec::new();
            for (arg, (_, sort)) in args.iter().zip(fields.iter()) {
                if let Sort::Data(f) = sort {
                    if let Some(fm) = motives.iter().find(|x| x.datatype == *f) {
                        hypotheses.push(
                            fm.motive
                                .subst(&[(fm.var.clone(), arg.clone())].into_iter().collect()),
                        );
                    }
                }
            }
            out.push(InductionObligation {
                name: format!("{}.{}", dt.name, ctor),
                datatype: dt.name,
                ctor: ctor.clone(),
                fields: field_vars,
                hypotheses,
                goal,
            });
        }
    }
    Ok(out)
}

fn discharge(
    cfg: &SolverConfig,
    datatypes: &[DataTypeDef],
    defs: &[FunDef],
    motives: &[InductionMotive],
    assumptions: &[(String, Expr)],
) -> Result<InductionReport, String> {
    let obligations = induction_obligations(datatypes, motives, assumptions)?;
    let assumption_names: Vec<String> = assumptions.iter().map(|(n, _)| n.clone()).collect();
    let base_query = |extra: &[Expr]| -> Query {
        let mut q = Query::new();
        q.define_datatypes(datatypes);
        q.define_all(defs);
        for (_, a) in assumptions {
            q.assert(a.clone());
        }
        for e in extra {
            q.assert(e.clone());
        }
        q
    };
    // Assumption satisfiability first: contradictory
    // assumptions must not vacuously prove every case.
    if !assumptions.is_empty() {
        let legs = cfg.check(&base_query(&[]))?;
        match SolverConfig::agreed_verdict(&legs) {
            Some(true) => {}
            Some(false) => {
                return Ok(InductionReport {
                    verdict: InductionVerdict::VacuousAssumptions,
                    legs: Vec::new(),
                    assumptions: assumption_names,
                    solver: cfg.describe(),
                })
            }
            None => {
                return Ok(InductionReport {
                    verdict: InductionVerdict::Unknown(
                        "assumption satisfiability: no pair-required definite verdict".into(),
                    ),
                    legs: Vec::new(),
                    assumptions: assumption_names,
                    solver: cfg.describe(),
                })
            }
        }
    }
    let mut legs_out: Vec<InductionLeg> = Vec::new();
    let mut verdict = InductionVerdict::Proven;
    for ob in &obligations {
        let mut extra: Vec<Expr> = Vec::new();
        // Skolemize a leading forall in the goal: the
        // obligation `hyps => forall ys, body` is
        // discharged as `hyps /\ not body[ys := fresh]`,
        // which is the same UNSAT question with the
        // quantifier the solver would otherwise have to
        // instantiate against a quantified hypothesis
        // (measured: the generalized append/length motive
        // times out unskolemized, discharges at once
        // skolemized). Fresh names avoid every free
        // variable of hypotheses, goal, and assumptions.
        let mut goal = ob.goal.clone();
        let mut taken: Vec<String> = Vec::new();
        for e in ob.hypotheses.iter().chain([&ob.goal]) {
            let mut free = BTreeMap::new();
            e.free_vars(&mut free);
            taken.extend(free.into_keys());
        }
        for (_, a) in assumptions {
            let mut free = BTreeMap::new();
            a.free_vars(&mut free);
            taken.extend(free.into_keys());
        }
        while let Expr::Forall(binders, body) = goal {
            let mut map: BTreeMap<String, Expr> = BTreeMap::new();
            for (name, sort) in &binders {
                let mut cand = format!("__ind_goal_{name}");
                let mut k = 0usize;
                while taken.contains(&cand) {
                    k += 1;
                    cand = format!("__ind_goal_{name}_{k}");
                }
                taken.push(cand.clone());
                map.insert(name.clone(), Expr::var(cand, *sort));
            }
            goal = body.subst(&map);
        }
        // Instantiate quantified hypotheses at the terms
        // the goal mentions (skolem variables, fields,
        // parameters): a generalized motive's hypothesis
        // is `forall ys, P(tail, ys)` and solvers do not
        // reliably instantiate it at the goal's `ys`
        // themselves (measured timeout). Instances are
        // logical consequences of the hypothesis, so this
        // only strengthens the solver's view, never the
        // obligation. Capped per hypothesis.
        {
            let mut candidates: Vec<(String, Sort)> = Vec::new();
            let mut free = BTreeMap::new();
            goal.free_vars(&mut free);
            candidates.extend(free.into_iter());
            for f in &ob.fields {
                if !candidates.contains(f) {
                    candidates.push(f.clone());
                }
            }
            let mut instances: Vec<Expr> = Vec::new();
            for hyp in &ob.hypotheses {
                let mut work = vec![hyp.clone()];
                while let Some(h) = work.pop() {
                    if let Expr::Forall(binders, body) = h {
                        let mut combos: Vec<BTreeMap<String, Expr>> = vec![BTreeMap::new()];
                        for (name, sort) in &binders {
                            let terms: Vec<Expr> = candidates
                                .iter()
                                .filter(|(_, s)| s == sort)
                                .map(|(n, s)| Expr::var(n.clone(), *s))
                                .collect();
                            if terms.is_empty() {
                                combos.clear();
                                break;
                            }
                            let mut next = Vec::new();
                            for base in &combos {
                                for t in &terms {
                                    let mut m = base.clone();
                                    m.insert(name.clone(), t.clone());
                                    next.push(m);
                                    if next.len() >= 64 {
                                        break;
                                    }
                                }
                                if next.len() >= 64 {
                                    break;
                                }
                            }
                            combos = next;
                        }
                        for m in combos {
                            work.push(body.subst(&m));
                        }
                    } else if h != *hyp {
                        instances.push(h);
                    }
                    if instances.len() >= 256 {
                        break;
                    }
                }
            }
            // Non-quantified hypotheses ride as-is;
            // quantified ones are replaced by their
            // instances when any were generated (kept
            // only when no candidate term exists).
            for hyp in &ob.hypotheses {
                if !matches!(hyp, Expr::Forall(..)) || instances.is_empty() {
                    extra.push(hyp.clone());
                }
            }
            extra.extend(instances);
        }
        extra.push(goal.not());
        let legs = cfg.check(&base_query(&extra))?;
        let (status, model) = match SolverConfig::agreed_verdict(&legs) {
            Some(false) => ("Proven", BTreeMap::new()),
            Some(true) => (
                "Refuted",
                legs.iter()
                    .find_map(|l| l.model().cloned())
                    .unwrap_or_default(),
            ),
            None => ("Unknown", BTreeMap::new()),
        };
        match status {
            "Refuted" if verdict == InductionVerdict::Proven => {
                verdict = InductionVerdict::NotProven(ob.name.clone());
            }
            "Unknown" if verdict == InductionVerdict::Proven => {
                verdict = InductionVerdict::Unknown(format!(
                    "case {}: no pair-required definite verdict",
                    ob.name
                ));
            }
            _ => {}
        }
        legs_out.push(InductionLeg {
            name: ob.name.clone(),
            status,
            legs,
            model,
        });
    }
    Ok(InductionReport {
        verdict,
        legs: legs_out,
        assumptions: assumption_names,
        solver: cfg.describe(),
    })
}

/// Prove `forall var, motive` by structural induction
/// over one datatype, pair-required, default solver
/// configuration. `defs` are the spec definitions the
/// motive references (recursive specs over the datatype
/// unfold one constructor step per case).
pub fn prove_by_induction(
    datatypes: &[DataTypeDef],
    defs: &[FunDef],
    motive: InductionMotive,
) -> Result<InductionReport, String> {
    let cfg = SolverConfig::from_env()?;
    prove_by_induction_with(&cfg, datatypes, defs, motive, &[])
}

/// [`prove_by_induction`] with an explicit solver
/// configuration and named parameter assumptions.
pub fn prove_by_induction_with(
    cfg: &SolverConfig,
    datatypes: &[DataTypeDef],
    defs: &[FunDef],
    motive: InductionMotive,
    assumptions: &[(String, Expr)],
) -> Result<InductionReport, String> {
    discharge(cfg, datatypes, defs, &[motive], assumptions)
}

/// Mutual structural induction: one motive per datatype
/// sort in the group; every case of every motive is an
/// obligation, and a field whose sort carries a motive
/// contributes that motive as its induction hypothesis.
/// Proves the conjunction of the motives.
pub fn prove_by_mutual_induction(
    datatypes: &[DataTypeDef],
    defs: &[FunDef],
    motives: &[InductionMotive],
) -> Result<InductionReport, String> {
    let cfg = SolverConfig::from_env()?;
    prove_by_mutual_induction_with(&cfg, datatypes, defs, motives, &[])
}

/// [`prove_by_mutual_induction`] with an explicit solver
/// configuration and named parameter assumptions.
pub fn prove_by_mutual_induction_with(
    cfg: &SolverConfig,
    datatypes: &[DataTypeDef],
    defs: &[FunDef],
    motives: &[InductionMotive],
    assumptions: &[(String, Expr)],
) -> Result<InductionReport, String> {
    discharge(cfg, datatypes, defs, motives, assumptions)
}

/// Prove a universally quantified theorem by induction on
/// one named binder: `theorem` is `forall (.., var, ..),
/// body` (nested single-binder quantifiers flatten); the
/// other binders become fixed parameters of the motive.
/// When the step needs the hypothesis at other parameter
/// values this form is too weak by construction -- state
/// the motive directly with the parameter quantifier
/// inside it ([`prove_by_induction`]).
pub fn prove_forall_by_induction(
    datatypes: &[DataTypeDef],
    defs: &[FunDef],
    theorem: &Expr,
    var: &str,
) -> Result<InductionReport, String> {
    let cfg = SolverConfig::from_env()?;
    prove_forall_by_induction_with(&cfg, datatypes, defs, theorem, var, &[])
}

/// [`prove_forall_by_induction`] with an explicit solver
/// configuration and named parameter assumptions.
pub fn prove_forall_by_induction_with(
    cfg: &SolverConfig,
    datatypes: &[DataTypeDef],
    defs: &[FunDef],
    theorem: &Expr,
    var: &str,
    assumptions: &[(String, Expr)],
) -> Result<InductionReport, String> {
    let mut binders: Vec<(String, Sort)> = Vec::new();
    let mut body = theorem;
    while let Expr::Forall(bs, inner) = body {
        binders.extend(bs.iter().cloned());
        body = inner;
    }
    let (name, sort) = binders.iter().find(|(n, _)| n == var).ok_or_else(|| {
        format!(
            "datatype induction: theorem has no forall binder `{var}` to induct on (named refusal)"
        )
    })?;
    let datatype = match sort {
        Sort::Data(d) => *d,
        s => {
            return Err(format!(
                "datatype induction: binder `{name}` has sort {s:?}, not a datatype (named refusal)"
            ))
        }
    };
    // Parameters shadowed by a later binder of the same
    // name are not the induction variable; a duplicate
    // binder name makes the motive ambiguous.
    if binders.iter().filter(|(n, _)| n == var).count() > 1 {
        return Err(format!(
            "datatype induction: duplicate forall binder `{var}` (named refusal)"
        ));
    }
    discharge(
        cfg,
        datatypes,
        defs,
        &[InductionMotive::new(var, datatype, body.clone())],
        assumptions,
    )
}
