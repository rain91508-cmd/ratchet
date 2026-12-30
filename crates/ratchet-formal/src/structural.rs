//! Structural (`∀N`) safety proofs: family length as a
//! theorem variable (2026-12-30).
//!
//! [`crate::parametric`] proves a template for every
//! *value* of a scalar parameter (capacity, threshold).
//! It named the boundary this module crosses: a
//! parameter that changes the *shape* of the system --
//! a family length that unrolls slots / lanes / entries
//! into the state census -- was encoder specialization,
//! proved one instantiation at a time (4 lanes, then 8,
//! then 16, no theorem about the family).
//!
//! A [`StructuralSystem`] is a replicated-cell family:
//! a structural size parameter `N` (an `Int` length,
//! `N >= 0` by definition, further restricted by a
//! domain predicate), optional scalar value parameters,
//! shared scalar state and inputs (control), per-cell
//! family inputs, and per-cell state fields. Cell
//! templates (`init`, `next`, legality constraints,
//! invariant, bad) are ordinary expressions over the
//! cell index `i`, `N`, the parameters, the shared
//! scalar state/inputs, and the cell's own field and
//! family-input values. One induction then proves
//! safety for *every* family length in the domain at
//! once. The encoding is exact in both of its forms:
//! index-independent cells (no template reads `i`,
//! the replicated-lane common case) discharge
//! quantifier-free at a distinguished witness cell --
//! a family violation restricts to that cell, and a
//! witness-cell violation extends to a constant
//! family -- while index-dependent templates encode
//! the family as SMT-LIB arrays indexed by `Int`
//! with per-cell statements quantified over
//! `0 <= i < N`:
//!
//! - `domain`: the domain (with `N >= 0`) is
//!   satisfiable. An empty domain reports
//!   `VacuousDomain`, never a vacuous proof.
//! - `base`: scalar init and every cell's init imply
//!   the scalar invariant and every cell's invariant.
//! - `safety`: invariant (scalar + every cell) and a
//!   legal tick imply neither scalar bad nor any
//!   cell's bad.
//! - `step`: invariant, a legal tick, and no bad imply
//!   the invariant at the next boundary, for the
//!   scalar state and every cell.
//!
//! Negations are stated at a distinguished witness
//! index `w` (in range whenever `N >= 1`), with probe
//! variables equated to the array selects at `w`, so a
//! SAT leg names `N`, the parameters, the witness
//! cell, and that cell's values. The witness is
//! replayed concretely against the cell templates
//! before `NotProven` is reported; it is an induction
//! witness, not a reachable counterexample (a weak
//! invariant fails on a family state no instantiation
//! reaches). Solver Unknowns report `Unknown`, never
//! a proof. Discharge is pair-required by default
//! through the same solver configuration / capability
//! gate / proof cache as every other formal query;
//! the queries are quantified array theory (`ALL`),
//! and an engine without that capability is refused
//! by name at the gate.
//!
//! [`check_structural_bmc`] is the bounded companion:
//! unroll `depth` ticks of the family and ask for a
//! bad tick (scalar, or one cell) at any length in
//! the domain. UNSAT is `NoBadWithinBound` (bounded,
//! not unbounded safety); SAT returns a replayed
//! counterexample naming `N` and the bad cell.
//!
//! [`StructuralSystem::instantiate`] expands a
//! concrete length into an ordinary transition system
//! (per-cell state `field[i]`, per-cell inputs
//! `input[i]`), and
//! [`StructuralSystem::instantiated_property`] expands
//! the invariant/bad pair with it, so a structural
//! theorem differential-checks against its instances
//! and each instance keeps every existing discharge
//! route.
//!
//! Boundaries, named rather than silent: a cell reads
//! its own fields/inputs, the shared scalar
//! state/inputs, its index, `N`, and the parameters.
//! Neighbour reads (`field[i-1]`, shift/pipeline
//! coupling), aggregate reductions over the family
//! (a scalar next-state or invariant reading a sum /
//! count over cells), and a second structural
//! dimension are not in this fragment; they refuse by
//! name at validation (an out-of-scope variable) or
//! are simply not expressible in the template scopes.
//! A bit *width* that changes a sort remains encoder
//! specialization, proved per instantiation -- this
//! module makes family *length* structural, not
//! width. Quantifiers, spec applications, and
//! datatype applications in templates refuse by name.
//! Expansion (`instantiate`) caps the length at 1024;
//! the proof itself has no length cap.

use crate::smt::{smt_name, Expr, SolverResult, Sort};
use crate::solver::{AgreementPolicy, QueryNeeds, SolverConfig};
use crate::ts::{TransitionSystem, Var};
use std::collections::{BTreeMap, BTreeSet};

/// The cell-index variable name in cell templates.
pub const STRUCTURAL_INDEX: &str = "i";

/// Expansion cap for [`StructuralSystem::instantiate`].
/// The proof route has no length cap; this bounds the
/// concrete per-cell census an instantiation builds.
pub const STRUCTURAL_INSTANTIATE_CAP: u128 = 1024;

/// One per-cell state field: element sort, init
/// template (over `i`, `N`, parameters), and next
/// template (over the cell scope).
#[derive(Clone, Debug)]
pub struct FamilyField {
    pub name: String,
    pub sort: Sort,
    pub init: Expr,
    pub next: Expr,
}

/// A replicated-cell family template. Construct with
/// [`StructuralSystem::new`], which validates the
/// whole census; fields stay public for inspection,
/// and every discharge re-validates, so a
/// hand-assembled value cannot smuggle an unvalidated
/// template past a proof.
#[derive(Clone, Debug)]
pub struct StructuralSystem {
    pub name: String,
    /// Structural size parameter name (an `Int` length).
    pub size_param: String,
    /// Scalar value parameters (capacity-style values
    /// riding beside the structural length).
    pub params: Vec<Var>,
    /// Bool predicate over `size_param` and `params`.
    /// `N >= 0` is asserted separately by definition.
    pub domain: Expr,
    pub scalar_state: Vec<Var>,
    /// Init per scalar state variable, over `N`/params.
    pub scalar_init: Vec<(String, Expr)>,
    /// Next per scalar state variable, over `N`/params,
    /// scalar state, and shared inputs. A scalar next
    /// reading the family would be an aggregate
    /// reduction; it is out of scope by construction.
    pub scalar_next: Vec<(String, Expr)>,
    pub shared_inputs: Vec<Var>,
    /// Per-cell inputs (one value per cell per tick).
    pub family_inputs: Vec<Var>,
    pub fields: Vec<FamilyField>,
    /// Legality constraints over the scalar tick scope.
    pub scalar_constraints: Vec<Expr>,
    /// Legality constraints over the cell scope,
    /// required of every cell on a legal tick.
    pub cell_constraints: Vec<Expr>,
    pub assumptions: Vec<String>,
}

/// The property pair: scalar + per-cell invariant and
/// bad. The family invariant is the scalar invariant
/// and every cell's invariant; bad is scalar bad or
/// any cell's bad.
#[derive(Clone, Debug)]
pub struct StructuralProperty {
    /// Over `N`, params, scalar state.
    pub scalar_invariant: Expr,
    /// Over `i`, `N`, params, scalar state, cell fields.
    pub cell_invariant: Expr,
    /// Over `N`, params, scalar state, shared inputs.
    pub scalar_bad: Expr,
    /// Over the cell scope (fields + family inputs).
    pub cell_bad: Expr,
}

impl StructuralProperty {
    /// The common shape: no scalar invariant/bad.
    pub fn cell_only(cell_invariant: Expr, cell_bad: Expr) -> StructuralProperty {
        StructuralProperty {
            scalar_invariant: Expr::Bool(true),
            cell_invariant,
            scalar_bad: Expr::Bool(false),
            cell_bad,
        }
    }
}

/// Discharge options: solver configuration only. The
/// default is the standing z3+cvc5 pair; the
/// convenience entry points read the environment.
#[derive(Clone, Debug)]
pub struct StructuralOptions {
    pub solver: SolverConfig,
}

impl Default for StructuralOptions {
    fn default() -> Self {
        StructuralOptions {
            solver: SolverConfig::default_pair(),
        }
    }
}

/// One discharged leg (`domain` / `base` / `safety` /
/// `step` / `bmc`) with its solver results.
#[derive(Clone, Debug)]
pub struct StructuralObligation {
    pub name: &'static str,
    pub results: Vec<SolverResult>,
}

/// A concretely replayed induction witness: a family
/// length and parameters in the domain, the witness
/// cell index (`None` when the violation is scalar
/// and the family is empty), and the scalar/cell
/// values breaking `leg`. Not a reachable
/// counterexample -- see the module docs.
#[derive(Clone, Debug)]
pub struct StructuralWitness {
    pub leg: &'static str,
    pub size: i128,
    pub parameters: BTreeMap<String, u128>,
    pub index: Option<i128>,
    pub scalar_state: BTreeMap<String, u128>,
    pub shared_inputs: BTreeMap<String, u128>,
    pub cell_state: BTreeMap<String, u128>,
    pub cell_inputs: BTreeMap<String, u128>,
    pub cell_next: BTreeMap<String, u128>,
    pub model: BTreeMap<String, u128>,
}

impl StructuralWitness {
    pub fn summary(&self) -> String {
        let params = self
            .parameters
            .iter()
            .map(|(n, v)| format!("{n}={v}"))
            .collect::<Vec<_>>()
            .join(", ");
        let cell = match self.index {
            Some(i) => format!("cell {i}"),
            None => "scalar state".to_string(),
        };
        format!(
            "induction witness on leg `{}` at length {} ({params}), {cell} \
             (not a reachable counterexample)",
            self.leg, self.size
        )
    }
}

#[derive(Clone, Debug)]
pub enum StructuralVerdict {
    /// Base / safety / step discharged for every
    /// family length and parameter value in a
    /// satisfiable domain.
    Proven,
    NotProven(StructuralWitness),
    /// The domain has no length: nothing was proved,
    /// and the report says so instead of claiming a
    /// vacuous proof.
    VacuousDomain,
    /// Solver Unknown, or a SAT witness that did not
    /// replay; reason named. Never a proof.
    Unknown(String),
}

/// Structural safety result: verdict, every discharged
/// leg, and the assumptions the verdict is modulo.
#[derive(Clone, Debug)]
pub struct StructuralReport {
    pub verdict: StructuralVerdict,
    pub size_param: String,
    pub parameters: Vec<Var>,
    pub obligations: Vec<StructuralObligation>,
    pub assumptions: Vec<String>,
    pub solver_description: String,
}

impl StructuralReport {
    pub fn proven(&self) -> bool {
        matches!(self.verdict, StructuralVerdict::Proven)
    }
    pub fn summary(&self) -> String {
        let head = match &self.verdict {
            StructuralVerdict::Proven => format!(
                "structural safety proven for every family length {} in domain",
                self.size_param
            ),
            StructuralVerdict::NotProven(w) => {
                format!("structural safety not proven: {}", w.summary())
            }
            StructuralVerdict::VacuousDomain => format!(
                "structural domain over {} is empty: nothing proven",
                self.size_param
            ),
            StructuralVerdict::Unknown(why) => {
                format!("structural safety unknown: {why}")
            }
        };
        format!("{head}; {}", self.solver_description)
    }
}

/// A concretely replayed bounded counterexample: a
/// family length in the domain, the bad cell (`None`
/// for a scalar bad in an empty family), scalar and
/// distinguished-cell traces, and the first bad tick.
/// The distinguished cell's trace replays exactly
/// (a cell reads only itself and the shared scalar
/// state/inputs); other cells are not reconstructed.
#[derive(Clone, Debug)]
pub struct StructuralCounterexample {
    pub size: i128,
    pub parameters: BTreeMap<String, u128>,
    pub index: Option<i128>,
    pub scalar_states: Vec<BTreeMap<String, u128>>,
    pub shared_inputs: Vec<BTreeMap<String, u128>>,
    pub cell_states: Vec<BTreeMap<String, u128>>,
    pub cell_inputs: Vec<BTreeMap<String, u128>>,
    pub bad_cycle: usize,
}

impl StructuralCounterexample {
    pub fn summary(&self) -> String {
        let cell = match self.index {
            Some(i) => format!("cell {i}"),
            None => "scalar state".to_string(),
        };
        format!(
            "counterexample at length {}: bad on tick {} ({cell})",
            self.size, self.bad_cycle
        )
    }
}

#[derive(Clone, Debug)]
pub enum StructuralBmcVerdict {
    /// No bad tick within the depth, for any family
    /// length in the domain. Bounded, not unbounded
    /// safety.
    NoBadWithinBound,
    Counterexample(StructuralCounterexample),
    VacuousDomain,
    Unknown(String),
}

#[derive(Clone, Debug)]
pub struct StructuralBmcReport {
    pub verdict: StructuralBmcVerdict,
    pub depth: usize,
    pub size_param: String,
    pub parameters: Vec<Var>,
    pub obligations: Vec<StructuralObligation>,
    pub assumptions: Vec<String>,
    pub solver_description: String,
}

impl StructuralBmcReport {
    pub fn summary(&self) -> String {
        let head = match &self.verdict {
            StructuralBmcVerdict::NoBadWithinBound => format!(
                "structural BMC: no bad tick within {} ticks for any family length in domain",
                self.depth
            ),
            StructuralBmcVerdict::Counterexample(cex) => {
                format!("structural BMC {}", cex.summary())
            }
            StructuralBmcVerdict::VacuousDomain => {
                "structural BMC: domain is empty: nothing checked".to_string()
            }
            StructuralBmcVerdict::Unknown(why) => {
                format!("structural BMC unknown: {why}")
            }
        };
        format!("{head}; {}", self.solver_description)
    }
}

fn refuse(msg: String) -> String {
    format!("structural: {msg} (refused by name)")
}

fn scalar_sort(sort: Sort, what: &str) -> Result<(), String> {
    match sort {
        Sort::Bool | Sort::Int => Ok(()),
        Sort::Bv(w) if (1..=128).contains(&w) => Ok(()),
        Sort::Bv(w) => Err(refuse(format!(
            "{what} has bit width {w} outside 1..=128; a width is encoder \
             specialization, not a structural parameter here"
        ))),
        Sort::Data(name) => Err(refuse(format!(
            "{what} has datatype sort `{name}`; family fields and parameters are scalar"
        ))),
    }
}

fn collect_vars(e: &Expr, out: &mut BTreeMap<String, Sort>) -> Result<(), String> {
    match e {
        Expr::Bool(_) | Expr::Bv(..) => Ok(()),
        Expr::Var(n, s) => match out.get(n) {
            Some(prev) if prev != s => Err(refuse(format!(
                "variable `{n}` used at sorts {prev:?} and {s:?}"
            ))),
            _ => {
                out.insert(n.clone(), *s);
                Ok(())
            }
        },
        Expr::Not(a)
        | Expr::BvNot(a)
        | Expr::BvNeg(a)
        | Expr::ZExt(a, _)
        | Expr::SExt(a, _)
        | Expr::Extract(a, ..) => collect_vars(a, out),
        Expr::And(v) | Expr::Or(v) => v.iter().try_for_each(|e| collect_vars(e, out)),
        Expr::Implies(a, b)
        | Expr::Eq(a, b)
        | Expr::BvBin(_, a, b)
        | Expr::BvCmp(_, a, b)
        | Expr::Concat(a, b) => {
            collect_vars(a, out)?;
            collect_vars(b, out)
        }
        Expr::Ite(c, a, b) => {
            collect_vars(c, out)?;
            collect_vars(a, out)?;
            collect_vars(b, out)
        }
        Expr::App(name, _, _) => Err(refuse(format!(
            "spec application `{name}` in a structural template; \
             no definition environment rides on these queries"
        ))),
        Expr::DataApp(name, _, _) => Err(refuse(format!(
            "datatype application `{name}` in a structural template"
        ))),
        Expr::Forall(..) | Expr::Exists(..) => Err(refuse(
            "quantifier in a structural template; the family quantifier is \
             supplied by the discharge, templates are per-cell"
                .into(),
        )),
    }
}

fn validate_expr(
    e: &Expr,
    allowed: &BTreeMap<String, Sort>,
    what: &str,
    expected: Option<Sort>,
) -> Result<(), String> {
    if let Some(sort) = expected {
        if e.sort() != sort {
            return Err(refuse(format!(
                "{what} has sort {:?}, expected {sort:?}",
                e.sort()
            )));
        }
    }
    scalar_sort(e.sort(), what)?;
    let mut vars = BTreeMap::new();
    collect_vars(e, &mut vars).map_err(|msg| format!("{what}: {msg}"))?;
    for (name, sort) in &vars {
        match allowed.get(name) {
            None => {
                return Err(refuse(format!(
                    "{what} reads `{name}`, which is not in scope there \
                     (neighbour reads and family aggregates are outside \
                     the structural fragment)"
                )))
            }
            Some(want) if want != sort => {
                return Err(refuse(format!(
                    "{what} reads `{name}` at sort {sort:?}, declared {want:?}"
                )))
            }
            _ => {}
        }
    }
    Ok(())
}

struct Census {
    params: BTreeMap<String, Sort>,
    scalar_state: BTreeMap<String, Sort>,
    shared_inputs: BTreeMap<String, Sort>,
    family_inputs: BTreeMap<String, Sort>,
    fields: BTreeMap<String, Sort>,
}

impl StructuralSystem {
    /// Validate the family census and build the system.
    pub fn new(sys: StructuralSystem) -> Result<StructuralSystem, String> {
        sys.validate()?;
        Ok(sys)
    }

    fn check_name(&self, name: &str, what: &str) -> Result<(), String> {
        if name.is_empty()
            || name == STRUCTURAL_INDEX
            || name.starts_with("__")
            || name.contains('@')
            || name.contains('#')
            || name.contains('[')
            || name.contains(']')
            || name.contains('|')
            || name.chars().any(|c| c.is_whitespace())
        {
            return Err(refuse(format!(
                "{what} name `{name}` is empty, reserved (`{STRUCTURAL_INDEX}` / \
                 `__` prefix), or carries a cycle/index marker"
            )));
        }
        Ok(())
    }

    fn census(&self) -> Result<Census, String> {
        self.check_name(&self.size_param, "size parameter")?;
        if self.fields.is_empty() {
            return Err(refuse(
                "no family fields; a structural family needs at least one \
                 per-cell state field"
                    .into(),
            ));
        }
        let mut seen: BTreeMap<String, &'static str> = BTreeMap::new();
        seen.insert(self.size_param.clone(), "size parameter");
        let mut take =
            |vars: &[Var], what: &'static str| -> Result<BTreeMap<String, Sort>, String> {
                let mut out = BTreeMap::new();
                for v in vars {
                    self.check_name(&v.name, what)?;
                    scalar_sort(v.sort, &format!("{what} `{}`", v.name))?;
                    if let Some(prev) = seen.insert(v.name.clone(), what) {
                        return Err(refuse(format!(
                            "{what} `{}` collides with the {prev} of the same name",
                            v.name
                        )));
                    }
                    out.insert(v.name.clone(), v.sort);
                }
                Ok(out)
            };
        let params = take(&self.params, "parameter")?;
        let scalar_state = take(&self.scalar_state, "scalar state variable")?;
        let shared_inputs = take(&self.shared_inputs, "shared input")?;
        let family_inputs = take(&self.family_inputs, "family input")?;
        let mut fields = BTreeMap::new();
        for f in &self.fields {
            self.check_name(&f.name, "family field")?;
            scalar_sort(f.sort, &format!("family field `{}`", f.name))?;
            if let Some(prev) = seen.insert(f.name.clone(), "family field") {
                return Err(refuse(format!(
                    "family field `{}` collides with the {prev} of the same name",
                    f.name
                )));
            }
            fields.insert(f.name.clone(), f.sort);
        }
        Ok(Census {
            params,
            scalar_state,
            shared_inputs,
            family_inputs,
            fields,
        })
    }

    fn size_scope(&self, census: &Census) -> BTreeMap<String, Sort> {
        let mut scope = census.params.clone();
        scope.insert(self.size_param.clone(), Sort::Int);
        scope
    }

    fn scalar_tick_scope(&self, census: &Census) -> BTreeMap<String, Sort> {
        let mut scope = self.size_scope(census);
        scope.extend(census.scalar_state.iter().map(|(n, s)| (n.clone(), *s)));
        scope.extend(census.shared_inputs.iter().map(|(n, s)| (n.clone(), *s)));
        scope
    }

    fn cell_scope(&self, census: &Census) -> BTreeMap<String, Sort> {
        let mut scope = self.scalar_tick_scope(census);
        scope.insert(STRUCTURAL_INDEX.to_string(), Sort::Int);
        scope.extend(census.family_inputs.iter().map(|(n, s)| (n.clone(), *s)));
        scope.extend(census.fields.iter().map(|(n, s)| (n.clone(), *s)));
        scope
    }

    /// Whole-template validation: census, scoping, and
    /// sorts of every expression the discharge touches.
    pub fn validate(&self) -> Result<(), String> {
        let census = self.census()?;
        let size_scope = self.size_scope(&census);
        validate_expr(&self.domain, &size_scope, "domain", Some(Sort::Bool))?;

        let mut seen = BTreeSet::new();
        for (name, expr) in &self.scalar_init {
            let sort = census.scalar_state.get(name).ok_or_else(|| {
                refuse(format!(
                    "scalar init entry `{name}` is not a scalar state variable"
                ))
            })?;
            if !seen.insert(name.clone()) {
                return Err(refuse(format!("duplicate scalar init entry `{name}`")));
            }
            validate_expr(
                expr,
                &size_scope,
                &format!("scalar init of `{name}`"),
                Some(*sort),
            )?;
        }
        if seen.len() != census.scalar_state.len() {
            return Err(refuse(
                "scalar init does not cover the whole scalar state census".into(),
            ));
        }
        let scalar_tick = self.scalar_tick_scope(&census);
        let mut seen = BTreeSet::new();
        for (name, expr) in &self.scalar_next {
            let sort = census.scalar_state.get(name).ok_or_else(|| {
                refuse(format!(
                    "scalar next entry `{name}` is not a scalar state variable"
                ))
            })?;
            if !seen.insert(name.clone()) {
                return Err(refuse(format!("duplicate scalar next entry `{name}`")));
            }
            validate_expr(
                expr,
                &scalar_tick,
                &format!("scalar next of `{name}`"),
                Some(*sort),
            )?;
        }
        if seen.len() != census.scalar_state.len() {
            return Err(refuse(
                "scalar next does not cover the whole scalar state census".into(),
            ));
        }
        for (i, c) in self.scalar_constraints.iter().enumerate() {
            validate_expr(
                c,
                &scalar_tick,
                &format!("scalar constraint[{i}]"),
                Some(Sort::Bool),
            )?;
        }
        let mut init_scope = size_scope.clone();
        init_scope.insert(STRUCTURAL_INDEX.to_string(), Sort::Int);
        let cell = self.cell_scope(&census);
        for f in &self.fields {
            validate_expr(
                &f.init,
                &init_scope,
                &format!("init of family field `{}`", f.name),
                Some(f.sort),
            )?;
            validate_expr(
                &f.next,
                &cell,
                &format!("next of family field `{}`", f.name),
                Some(f.sort),
            )?;
        }
        for (i, c) in self.cell_constraints.iter().enumerate() {
            validate_expr(c, &cell, &format!("cell constraint[{i}]"), Some(Sort::Bool))?;
        }
        Ok(())
    }

    fn validate_property(&self, prop: &StructuralProperty) -> Result<(), String> {
        let census = self.census()?;
        let mut inv_scope = self.size_scope(&census);
        inv_scope.extend(census.scalar_state.iter().map(|(n, s)| (n.clone(), *s)));
        validate_expr(
            &prop.scalar_invariant,
            &inv_scope,
            "scalar invariant",
            Some(Sort::Bool),
        )?;
        let mut cell_inv = inv_scope.clone();
        cell_inv.insert(STRUCTURAL_INDEX.to_string(), Sort::Int);
        cell_inv.extend(census.fields.iter().map(|(n, s)| (n.clone(), *s)));
        validate_expr(
            &prop.cell_invariant,
            &cell_inv,
            "cell invariant",
            Some(Sort::Bool),
        )?;
        validate_expr(
            &prop.scalar_bad,
            &self.scalar_tick_scope(&census),
            "scalar bad",
            Some(Sort::Bool),
        )?;
        validate_expr(
            &prop.cell_bad,
            &self.cell_scope(&census),
            "cell bad",
            Some(Sort::Bool),
        )
    }

    fn has_bv(&self) -> bool {
        let bv = |s: Sort| matches!(s, Sort::Bv(_));
        self.params.iter().any(|v| bv(v.sort))
            || self.scalar_state.iter().any(|v| bv(v.sort))
            || self.shared_inputs.iter().any(|v| bv(v.sort))
            || self.family_inputs.iter().any(|v| bv(v.sort))
            || self.fields.iter().any(|f| bv(f.sort))
    }

    fn needs(&self, ground: bool) -> QueryNeeds {
        QueryNeeds {
            lia: true,
            bv: self.has_bv(),
            quantified: !ground,
            mutual_rec: false,
            datatypes: false,
            fp: false,
            arrays: !ground,
        }
    }

    /// True when no cell template or property reads the
    /// cell index `i`. Index-independent cells (the
    /// replicated-lane common case) discharge
    /// quantifier-free at the distinguished cell: a
    /// family violation restricts to the witness cell,
    /// and a witness-cell violation extends to a
    /// constant family (every cell the witness values),
    /// so the ground encoding is equisatisfiable with
    /// the quantified one. Index-dependent templates
    /// use the quantified array encoding, where proof
    /// (UNSAT) legs discharge pair-required and witness
    /// (SAT) legs may report `Unknown` under an engine
    /// incomplete on quantified arrays -- named, never
    /// a false verdict either way.
    fn ground_for(&self, prop: &StructuralProperty) -> bool {
        let reads_index = |e: &Expr| {
            let mut vars = BTreeMap::new();
            // Templates are validated before discharge;
            // a collect error here means discharge
            // validation refuses first, so treat it as
            // index-dependent (the conservative encoding).
            if collect_vars(e, &mut vars).is_err() {
                return true;
            }
            vars.contains_key(STRUCTURAL_INDEX)
        };
        !self
            .fields
            .iter()
            .any(|f| reads_index(&f.init) || reads_index(&f.next))
            && !self.cell_constraints.iter().any(&reads_index)
            && !reads_index(&prop.cell_invariant)
            && !reads_index(&prop.cell_bad)
    }

    fn assumptions(&self) -> Vec<String> {
        let mut out = vec![format!(
            "structural family length {} >= 0 (a length, by definition)",
            self.size_param
        )];
        out.extend(self.assumptions.iter().cloned());
        out
    }

    /// Expand a concrete length (and parameter values)
    /// into an ordinary transition system: scalar state
    /// plus `field[i]` per cell, shared inputs plus
    /// `input[i]` per cell. Values must cover exactly
    /// the size parameter and parameters, fit their
    /// sorts, and lie in the domain; the length is
    /// capped at [`STRUCTURAL_INSTANTIATE_CAP`].
    pub fn instantiate(&self, values: &BTreeMap<String, u128>) -> Result<TransitionSystem, String> {
        let (size, map) = self.instantiation_map(values)?;
        let mut state: Vec<Var> = self.scalar_state.clone();
        let mut inputs: Vec<Var> = self.shared_inputs.clone();
        let mut init: Vec<(String, Expr)> = self
            .scalar_init
            .iter()
            .map(|(n, e)| (n.clone(), e.subst(&map)))
            .collect();
        let mut next_state: Vec<(String, Expr)> = self
            .scalar_next
            .iter()
            .map(|(n, e)| (n.clone(), e.subst(&map)))
            .collect();
        let mut constraints: Vec<Expr> = self
            .scalar_constraints
            .iter()
            .map(|e| e.subst(&map))
            .collect();
        for i in 0..size {
            let cell_map = self.cell_subst_map(&map, i);
            for f in &self.fields {
                state.push(Var {
                    name: format!("{}[{i}]", f.name),
                    sort: f.sort,
                });
                init.push((format!("{}[{i}]", f.name), f.init.subst(&cell_map)));
                next_state.push((format!("{}[{i}]", f.name), f.next.subst(&cell_map)));
            }
            for v in &self.family_inputs {
                inputs.push(Var {
                    name: format!("{}[{i}]", v.name),
                    sort: v.sort,
                });
            }
            for c in &self.cell_constraints {
                constraints.push(c.subst(&cell_map));
            }
        }
        let shown = self.shown_values(values);
        let mut assumptions = self.assumptions.clone();
        assumptions.push(format!("structural instantiation {shown}"));
        Ok(TransitionSystem {
            name: format!("{}[{shown}]", self.name),
            state,
            inputs,
            init,
            step: Vec::new(),
            constraints,
            next_state,
            post_commit: Vec::new(),
            outputs: Vec::new(),
            leaves: BTreeMap::new(),
            obligations: Vec::new(),
            auto_invariant: None,
            schedule: Vec::new(),
            assumptions,
            shapes: vec!["structural-instance".to_string()],
        })
    }

    /// Expand the property pair at a concrete length:
    /// invariant = scalar invariant and every cell's;
    /// bad = scalar bad or any cell's. Expressions are
    /// over the instantiated system's state/input names.
    pub fn instantiated_property(
        &self,
        values: &BTreeMap<String, u128>,
        prop: &StructuralProperty,
    ) -> Result<(Expr, Expr), String> {
        self.validate()?;
        self.validate_property(prop)?;
        let (size, map) = self.instantiation_map(values)?;
        let mut inv = vec![prop.scalar_invariant.subst(&map)];
        let mut bad = vec![prop.scalar_bad.subst(&map)];
        for i in 0..size {
            let cell_map = self.cell_subst_map(&map, i);
            inv.push(prop.cell_invariant.subst(&cell_map));
            bad.push(prop.cell_bad.subst(&cell_map));
        }
        Ok((Expr::and(inv), Expr::or(bad)))
    }

    fn shown_values(&self, values: &BTreeMap<String, u128>) -> String {
        let mut parts = vec![format!("{}={}", self.size_param, values[&self.size_param])];
        for p in &self.params {
            let v = values[&p.name];
            if p.sort == Sort::Int {
                parts.push(format!("{}={}", p.name, v as i128));
            } else {
                parts.push(format!("{}={v}", p.name));
            }
        }
        parts.join(", ")
    }

    /// Validate instantiation values; returns the size
    /// and the substitution map for size/params.
    fn instantiation_map(
        &self,
        values: &BTreeMap<String, u128>,
    ) -> Result<(u128, BTreeMap<String, Expr>), String> {
        self.validate()?;
        for name in values.keys() {
            if name != &self.size_param && !self.params.iter().any(|p| &p.name == name) {
                return Err(refuse(format!(
                    "instantiation value for `{name}`, which is not the size \
                     parameter or a parameter"
                )));
            }
        }
        let size = values.get(&self.size_param).copied().ok_or_else(|| {
            refuse(format!(
                "instantiation is missing size parameter `{}`",
                self.size_param
            ))
        })?;
        if size > STRUCTURAL_INSTANTIATE_CAP {
            return Err(refuse(format!(
                "instantiation length {size} exceeds the expansion cap \
                 {STRUCTURAL_INSTANTIATE_CAP} (the proof route has no length cap)"
            )));
        }
        let mut map: BTreeMap<String, Expr> = BTreeMap::new();
        map.insert(self.size_param.clone(), Expr::int(size as i128));
        for p in &self.params {
            let value = values.get(&p.name).copied().ok_or_else(|| {
                refuse(format!("instantiation is missing parameter `{}`", p.name))
            })?;
            let literal = match p.sort {
                Sort::Bool => {
                    if value > 1 {
                        return Err(refuse(format!(
                            "parameter `{}` is Bool, value {value} does not fit",
                            p.name
                        )));
                    }
                    Expr::Bool(value != 0)
                }
                Sort::Int => Expr::int(value as i128),
                Sort::Bv(w) => {
                    if w < 128 && value >= (1u128 << w) {
                        return Err(refuse(format!(
                            "parameter `{}` is {w}-bit, value {value} does not fit",
                            p.name
                        )));
                    }
                    Expr::bv(value, w)
                }
                Sort::Data(name) => {
                    return Err(refuse(format!(
                        "parameter `{}` has datatype sort `{name}`",
                        p.name
                    )))
                }
            };
            map.insert(p.name.clone(), literal);
        }
        if self.domain.eval(values) == 0 {
            return Err(refuse(format!(
                "instantiation {} lies outside the domain",
                self.shown_values(values)
            )));
        }
        Ok((size, map))
    }

    fn cell_subst_map(&self, base: &BTreeMap<String, Expr>, i: u128) -> BTreeMap<String, Expr> {
        let mut map = base.clone();
        map.insert(STRUCTURAL_INDEX.to_string(), Expr::int(i as i128));
        for f in &self.fields {
            map.insert(
                f.name.clone(),
                Expr::var(format!("{}[{i}]", f.name), f.sort),
            );
        }
        for v in &self.family_inputs {
            map.insert(
                v.name.clone(),
                Expr::var(format!("{}[{i}]", v.name), v.sort),
            );
        }
        map
    }
}

// ---- SMT-LIB emission ----

/// Emit a template expression with variable terms
/// supplied by `term` (name -> SMT-LIB term). Every
/// variable must be supplied; templates are validated
/// before emission, so a missing term is a named
/// refusal, never a silent free variable.
fn emit(e: &Expr, term: &dyn Fn(&str) -> Option<String>) -> Result<String, String> {
    match e {
        Expr::Bool(b) => Ok(if *b { "true" } else { "false" }.to_string()),
        Expr::Bv(v, 0) => {
            let v = *v as i128;
            Ok(if v < 0 {
                format!("(- {})", -v)
            } else {
                format!("{v}")
            })
        }
        Expr::Bv(v, w) => {
            let masked = if *w >= 128 {
                *v
            } else {
                v & ((1u128 << w) - 1)
            };
            Ok(format!("(_ bv{masked} {w})"))
        }
        Expr::Var(n, _) => term(n).ok_or_else(|| {
            refuse(format!(
                "template variable `{n}` has no term in this context"
            ))
        }),
        Expr::Not(a) => Ok(format!("(not {})", emit(a, term)?)),
        Expr::And(v) => {
            let parts: Result<Vec<String>, String> = v.iter().map(|e| emit(e, term)).collect();
            Ok(format!("(and {})", parts?.join(" ")))
        }
        Expr::Or(v) => {
            let parts: Result<Vec<String>, String> = v.iter().map(|e| emit(e, term)).collect();
            Ok(format!("(or {})", parts?.join(" ")))
        }
        Expr::Implies(a, b) => Ok(format!("(=> {} {})", emit(a, term)?, emit(b, term)?)),
        Expr::Eq(a, b) => Ok(format!("(= {} {})", emit(a, term)?, emit(b, term)?)),
        Expr::Ite(c, a, b) => Ok(format!(
            "(ite {} {} {})",
            emit(c, term)?,
            emit(a, term)?,
            emit(b, term)?
        )),
        Expr::BvBin(op, a, b) | Expr::BvCmp(op, a, b) => {
            Ok(format!("({op} {} {})", emit(a, term)?, emit(b, term)?))
        }
        Expr::BvNot(a) => Ok(format!("(bvnot {})", emit(a, term)?)),
        Expr::BvNeg(a) => Ok(format!("(bvneg {})", emit(a, term)?)),
        Expr::ZExt(a, w) => {
            let from = match a.sort() {
                Sort::Bv(x) => x,
                _ => return Err(refuse("zero-extend of a non-bitvector".into())),
            };
            Ok(format!("((_ zero_extend {}) {})", w - from, emit(a, term)?))
        }
        Expr::SExt(a, w) => {
            let from = match a.sort() {
                Sort::Bv(x) => x,
                _ => return Err(refuse("sign-extend of a non-bitvector".into())),
            };
            Ok(format!("((_ sign_extend {}) {})", w - from, emit(a, term)?))
        }
        Expr::Extract(a, hi, lo) => Ok(format!("((_ extract {hi} {lo}) {})", emit(a, term)?)),
        Expr::Concat(a, b) => Ok(format!("(concat {} {})", emit(a, term)?, emit(b, term)?)),
        Expr::App(name, _, _) => Err(refuse(format!(
            "spec application `{name}` in a structural template"
        ))),
        Expr::DataApp(name, _, _) => Err(refuse(format!(
            "datatype application `{name}` in a structural template"
        ))),
        Expr::Forall(..) | Expr::Exists(..) => {
            Err(refuse("quantifier in a structural template".into()))
        }
    }
}

impl StructuralSystem {
    fn size_term(&self) -> String {
        smt_name(&self.size_param)
    }

    /// Term for a variable in the scalar context at
    /// tick `t` (size/params unrenamed, scalar state
    /// and shared inputs at `@t`).
    fn scalar_term(&self, name: &str, t: usize) -> Option<String> {
        if name == self.size_param || self.params.iter().any(|p| p.name == name) {
            Some(smt_name(name))
        } else if self.scalar_state.iter().any(|v| v.name == name)
            || self.shared_inputs.iter().any(|v| v.name == name)
        {
            Some(smt_name(&format!("{name}@{t}")))
        } else {
            None
        }
    }

    /// Term for a variable in the cell context at tick
    /// `t` and index term `idx` (`i` under the family
    /// quantifier, `__w` at the witness cell).
    fn cell_term(&self, name: &str, t: usize, idx: &str, ground: bool) -> Option<String> {
        if name == STRUCTURAL_INDEX {
            Some(idx.to_string())
        } else if self.fields.iter().any(|f| f.name == name)
            || self.family_inputs.iter().any(|v| v.name == name)
        {
            if ground {
                Some(smt_name(&format!("{name}@{t}")))
            } else {
                Some(format!(
                    "(select {} {idx})",
                    smt_name(&format!("{name}@{t}"))
                ))
            }
        } else {
            self.scalar_term(name, t)
        }
    }

    fn emit_scalar(&self, e: &Expr, t: usize) -> Result<String, String> {
        emit(e, &|n| self.scalar_term(n, t))
    }

    fn emit_cell(&self, e: &Expr, t: usize, idx: &str, ground: bool) -> Result<String, String> {
        emit(e, &|n| self.cell_term(n, t, idx, ground))
    }

    fn range(&self, idx: &str) -> String {
        format!("(and (<= 0 {idx}) (< {idx} {}))", self.size_term())
    }

    /// `forall i in [0,N). body(i)` over a cell
    /// template; in ground mode the distinguished-cell
    /// instance, equisatisfiable by the constant-family
    /// argument on `ground_for`.
    fn forall_cell(&self, e: &Expr, t: usize, ground: bool) -> Result<String, String> {
        if ground {
            return self.cell_instance(e, t, ground);
        }
        Ok(format!(
            "(forall ((i Int)) (=> {} {}))",
            self.range("i"),
            self.emit_cell(e, t, "i", ground)?
        ))
    }

    /// The distinguished-cell instance of a cell
    /// template: a logical consequence of the family
    /// quantifier plus the witness range, asserted
    /// explicitly so quantified-array discharge has
    /// the ground instance the negation talks about
    /// (cvc5 is incomplete on the quantified SAT legs
    /// without it; the instance changes no verdict).
    fn cell_instance(&self, e: &Expr, t: usize, ground: bool) -> Result<String, String> {
        Ok(format!(
            "(=> {} {})",
            self.range("__w"),
            self.emit_cell(e, t, "__w", ground)?
        ))
    }

    /// Declarations for ticks `0..=last`: size, params,
    /// witness index, scalar state/inputs per tick,
    /// family arrays per tick, and probe scalars
    /// equated (in the asserts) to the selects at the
    /// witness index so models carry cell values.
    fn declarations(&self, last: usize, ground: bool) -> String {
        let mut out = format!("(set-logic {})\n", self.needs(ground).logic_name());
        out.push_str(&format!(
            "(declare-const {} Int)\n",
            smt_name(&self.size_param)
        ));
        for p in &self.params {
            out.push_str(&format!(
                "(declare-const {} {})\n",
                smt_name(&p.name),
                p.sort.smt()
            ));
        }
        out.push_str("(declare-const __w Int)\n");
        for t in 0..=last {
            for v in self.scalar_state.iter().chain(self.shared_inputs.iter()) {
                out.push_str(&format!(
                    "(declare-const {} {})\n",
                    smt_name(&format!("{}@{t}", v.name)),
                    v.sort.smt()
                ));
            }
            for f in &self.fields {
                if ground {
                    out.push_str(&format!(
                        "(declare-const {} {})\n",
                        smt_name(&format!("{}@{t}", f.name)),
                        f.sort.smt()
                    ));
                } else {
                    out.push_str(&format!(
                        "(declare-const {} (Array Int {}))\n",
                        smt_name(&format!("{}@{t}", f.name)),
                        f.sort.smt()
                    ));
                }
                out.push_str(&format!(
                    "(declare-const {} {})\n",
                    smt_name(&format!("__cell_{}@{t}", f.name)),
                    f.sort.smt()
                ));
            }
            for v in &self.family_inputs {
                if ground {
                    out.push_str(&format!(
                        "(declare-const {} {})\n",
                        smt_name(&format!("{}@{t}", v.name)),
                        v.sort.smt()
                    ));
                } else {
                    out.push_str(&format!(
                        "(declare-const {} (Array Int {}))\n",
                        smt_name(&format!("{}@{t}", v.name)),
                        v.sort.smt()
                    ));
                }
                out.push_str(&format!(
                    "(declare-const {} {})\n",
                    smt_name(&format!("__cellin_{}@{t}", v.name)),
                    v.sort.smt()
                ));
            }
        }
        out
    }

    fn probe_asserts(&self, last: usize, ground: bool) -> Vec<String> {
        let mut out = Vec::new();
        for t in 0..=last {
            for f in &self.fields {
                out.push(if ground {
                    format!(
                        "(= {} {})",
                        smt_name(&format!("__cell_{}@{t}", f.name)),
                        smt_name(&format!("{}@{t}", f.name))
                    )
                } else {
                    format!(
                        "(= {} (select {} __w))",
                        smt_name(&format!("__cell_{}@{t}", f.name)),
                        smt_name(&format!("{}@{t}", f.name))
                    )
                });
            }
            for v in &self.family_inputs {
                out.push(if ground {
                    format!(
                        "(= {} {})",
                        smt_name(&format!("__cellin_{}@{t}", v.name)),
                        smt_name(&format!("{}@{t}", v.name))
                    )
                } else {
                    format!(
                        "(= {} (select {} __w))",
                        smt_name(&format!("__cellin_{}@{t}", v.name)),
                        smt_name(&format!("{}@{t}", v.name))
                    )
                });
            }
        }
        out
    }

    fn query_text(&self, last: usize, asserts: &[String], ground: bool) -> String {
        let mut out = self.declarations(last, ground);
        for a in asserts {
            out.push_str(&format!("(assert {a})\n"));
        }
        out.push_str("(check-sat)\n(get-model)\n");
        out
    }

    /// Domain + length + witness-index range asserts
    /// shared by every leg.
    fn frame_asserts(&self, last: usize, ground: bool) -> Result<Vec<String>, String> {
        let mut out = vec![
            format!("(>= {} 0)", self.size_term()),
            self.emit_scalar(&self.domain, 0)?,
            format!("(=> (>= {} 1) {})", self.size_term(), self.range("__w")),
        ];
        out.extend(self.probe_asserts(last, ground));
        Ok(out)
    }

    fn init_asserts(&self, ground: bool) -> Result<Vec<String>, String> {
        let mut out = Vec::new();
        for (name, expr) in &self.scalar_init {
            out.push(format!(
                "(= {} {})",
                smt_name(&format!("{name}@0")),
                self.emit_scalar(expr, 0)?
            ));
        }
        for f in &self.fields {
            let eq = Expr::eq(Expr::var(&f.name, f.sort), f.init.clone());
            out.push(self.forall_cell(&eq, 0, ground)?);
            if !ground {
                out.push(self.cell_instance(&eq, 0, ground)?);
            }
        }
        Ok(out)
    }

    /// Legal tick `t` -> `t+1`: scalar/cell constraints,
    /// scalar next, per-cell next for every cell.
    fn tick_asserts(&self, t: usize, ground: bool) -> Result<Vec<String>, String> {
        let mut out = Vec::new();
        for c in &self.scalar_constraints {
            out.push(self.emit_scalar(c, t)?);
        }
        for c in &self.cell_constraints {
            out.push(self.forall_cell(c, t, ground)?);
            if !ground {
                out.push(self.cell_instance(c, t, ground)?);
            }
        }
        for (name, expr) in &self.scalar_next {
            out.push(format!(
                "(= {} {})",
                smt_name(&format!("{name}@{}", t + 1)),
                self.emit_scalar(expr, t)?
            ));
        }
        for f in &self.fields {
            // Next value of the field at cell i: the
            // template reads current fields at @t; the
            // left-hand select is at @t+1, spelled
            // directly rather than through the template.
            if ground {
                out.push(format!(
                    "(=> {} (= {} {}))",
                    self.range("__w"),
                    smt_name(&format!("{}@{}", f.name, t + 1)),
                    self.emit_cell(&f.next, t, "__w", ground)?
                ));
            } else {
                out.push(format!(
                    "(forall ((i Int)) (=> {} (= (select {} i) {})))",
                    self.range("i"),
                    smt_name(&format!("{}@{}", f.name, t + 1)),
                    self.emit_cell(&f.next, t, "i", ground)?
                ));
                out.push(format!(
                    "(=> {} (= (select {} __w) {}))",
                    self.range("__w"),
                    smt_name(&format!("{}@{}", f.name, t + 1)),
                    self.emit_cell(&f.next, t, "__w", ground)?
                ));
            }
        }
        Ok(out)
    }

    fn invariant_asserts(
        &self,
        prop: &StructuralProperty,
        t: usize,
        ground: bool,
    ) -> Result<Vec<String>, String> {
        let mut out = vec![
            self.emit_scalar(&prop.scalar_invariant, t)?,
            self.forall_cell(&prop.cell_invariant, t, ground)?,
        ];
        if !ground {
            out.push(self.cell_instance(&prop.cell_invariant, t, ground)?);
        }
        Ok(out)
    }

    /// Negated invariant at tick `t`, at the witness
    /// cell: scalar violation, or a cell violation at
    /// `__w` (range-guarded for the empty family).
    fn invariant_violation(
        &self,
        prop: &StructuralProperty,
        t: usize,
        ground: bool,
    ) -> Result<String, String> {
        Ok(format!(
            "(or (not {}) (and {} (not {})))",
            self.emit_scalar(&prop.scalar_invariant, t)?,
            self.range("__w"),
            self.emit_cell(&prop.cell_invariant, t, "__w", ground)?
        ))
    }

    fn bad_assert(
        &self,
        prop: &StructuralProperty,
        t: usize,
        ground: bool,
    ) -> Result<String, String> {
        Ok(format!(
            "(or {} (and {} {}))",
            self.emit_scalar(&prop.scalar_bad, t)?,
            self.range("__w"),
            self.emit_cell(&prop.cell_bad, t, "__w", ground)?
        ))
    }

    fn not_bad_asserts(
        &self,
        prop: &StructuralProperty,
        t: usize,
        ground: bool,
    ) -> Result<Vec<String>, String> {
        let mut out = vec![
            format!("(not {})", self.emit_scalar(&prop.scalar_bad, t)?),
            self.forall_cell(&prop.cell_bad.clone().not(), t, ground)?,
        ];
        if !ground {
            out.push(self.cell_instance(&prop.cell_bad.clone().not(), t, ground)?);
        }
        Ok(out)
    }
}

enum Discharge {
    Sat(BTreeMap<String, u128>),
    Unsat,
    Unknown,
}

fn discharge(
    sys: &StructuralSystem,
    options: &StructuralOptions,
    obligations: &mut Vec<StructuralObligation>,
    name: &'static str,
    last: usize,
    asserts: &[String],
    ground: bool,
) -> Result<Discharge, String> {
    let text = sys.query_text(last, asserts, ground);
    let results = options.solver.check_smtlib(&text, sys.needs(ground))?;
    let need = match options.solver.policy {
        AgreementPolicy::PairRequired => 2,
        AgreementPolicy::SingleEngine => 1,
    };
    let sat = results.iter().filter(|r| r.is_sat()).count();
    let unsat = results.iter().filter(|r| r.is_unsat()).count();
    let outcome = if sat >= need && unsat == 0 {
        Discharge::Sat(
            results
                .iter()
                .filter_map(|r| r.model().cloned())
                .next()
                .unwrap_or_default(),
        )
    } else if unsat >= need && sat == 0 {
        Discharge::Unsat
    } else {
        Discharge::Unknown
    };
    obligations.push(StructuralObligation { name, results });
    Ok(outcome)
}

fn domain_leg(
    sys: &StructuralSystem,
    options: &StructuralOptions,
    obligations: &mut Vec<StructuralObligation>,
) -> Result<Option<bool>, String> {
    let asserts = vec![
        format!("(>= {} 0)", sys.size_term()),
        sys.emit_scalar(&sys.domain, 0)?,
    ];
    match discharge(sys, options, obligations, "domain", 0, &asserts, true)? {
        Discharge::Sat(_) => Ok(Some(true)),
        Discharge::Unsat => Ok(Some(false)),
        Discharge::Unknown => Ok(None),
    }
}

// ---- concrete replay ----

struct ModelView {
    size: i128,
    parameters: BTreeMap<String, u128>,
    index: i128,
}

fn model_view(sys: &StructuralSystem, model: &BTreeMap<String, u128>) -> Result<ModelView, String> {
    let size = model.get(&sys.size_param).map(|v| *v as i128).unwrap_or(0);
    if size < 0 {
        return Err(format!("witness length {size} is negative"));
    }
    let parameters = sys
        .params
        .iter()
        .map(|p| (p.name.clone(), model.get(&p.name).copied().unwrap_or(0)))
        .collect::<BTreeMap<_, _>>();
    let mut env = parameters.clone();
    env.insert(sys.size_param.clone(), size as u128);
    if sys.domain.eval(&env) == 0 {
        return Err("witness length/parameters lie outside the domain".into());
    }
    let index = model.get("__w").map(|v| *v as i128).unwrap_or(0);
    if size >= 1 && !(0 <= index && index < size) {
        return Err(format!(
            "witness index {index} outside the family of length {size}"
        ));
    }
    Ok(ModelView {
        size,
        parameters,
        index,
    })
}

fn values_at(vars: &[Var], model: &BTreeMap<String, u128>, t: usize) -> BTreeMap<String, u128> {
    vars.iter()
        .map(|v| {
            (
                v.name.clone(),
                model.get(&format!("{}@{t}", v.name)).copied().unwrap_or(0),
            )
        })
        .collect()
}

fn cell_values_at(
    sys: &StructuralSystem,
    model: &BTreeMap<String, u128>,
    t: usize,
) -> (BTreeMap<String, u128>, BTreeMap<String, u128>) {
    let state = sys
        .fields
        .iter()
        .map(|f| {
            (
                f.name.clone(),
                model
                    .get(&format!("__cell_{}@{t}", f.name))
                    .copied()
                    .unwrap_or(0),
            )
        })
        .collect();
    let inputs = sys
        .family_inputs
        .iter()
        .map(|v| {
            (
                v.name.clone(),
                model
                    .get(&format!("__cellin_{}@{t}", v.name))
                    .copied()
                    .unwrap_or(0),
            )
        })
        .collect();
    (state, inputs)
}

/// Template evaluation environment: size, parameters,
/// index, scalar state/inputs, cell fields/inputs.
fn env_of(
    sys: &StructuralSystem,
    view: &ModelView,
    scalar_state: &BTreeMap<String, u128>,
    shared_inputs: &BTreeMap<String, u128>,
    cell_state: &BTreeMap<String, u128>,
    cell_inputs: &BTreeMap<String, u128>,
) -> BTreeMap<String, u128> {
    let mut env = view.parameters.clone();
    env.insert(sys.size_param.clone(), view.size as u128);
    env.insert(STRUCTURAL_INDEX.to_string(), view.index as u128);
    env.extend(scalar_state.iter().map(|(n, v)| (n.clone(), *v)));
    env.extend(shared_inputs.iter().map(|(n, v)| (n.clone(), *v)));
    env.extend(cell_state.iter().map(|(n, v)| (n.clone(), *v)));
    env.extend(cell_inputs.iter().map(|(n, v)| (n.clone(), *v)));
    env
}

fn replay_witness(
    sys: &StructuralSystem,
    leg: &'static str,
    prop: &StructuralProperty,
    model: &BTreeMap<String, u128>,
) -> Result<StructuralWitness, String> {
    let view = model_view(sys, model)?;
    let scalar_state = values_at(&sys.scalar_state, model, 0);
    let shared_inputs = values_at(&sys.shared_inputs, model, 0);
    let (cell_state, cell_inputs) = cell_values_at(sys, model, 0);
    let (cell_next, _) = cell_values_at(sys, model, 1);
    let scalar_next = values_at(&sys.scalar_state, model, 1);
    let env = env_of(
        sys,
        &view,
        &scalar_state,
        &shared_inputs,
        &cell_state,
        &cell_inputs,
    );
    let in_range = view.size >= 1;
    let witness = |index: Option<i128>| StructuralWitness {
        leg,
        size: view.size,
        parameters: view.parameters.clone(),
        index,
        scalar_state: scalar_state.clone(),
        shared_inputs: shared_inputs.clone(),
        cell_state: cell_state.clone(),
        cell_inputs: cell_inputs.clone(),
        cell_next: cell_next.clone(),
        model: model.clone(),
    };
    match leg {
        "base" => {
            for (name, expr) in &sys.scalar_init {
                if expr.eval(&env) != scalar_state[name] {
                    return Err(format!(
                        "base witness scalar init of `{name}` disagrees with the model"
                    ));
                }
            }
            let scalar_violated = prop.scalar_invariant.eval(&env) == 0;
            let mut cell_violated = false;
            if in_range {
                for f in &sys.fields {
                    if f.init.eval(&env) != cell_state[&f.name] {
                        return Err(format!(
                            "base witness cell init of `{}` disagrees with the model",
                            f.name
                        ));
                    }
                }
                cell_violated = prop.cell_invariant.eval(&env) == 0;
            }
            if !scalar_violated && !cell_violated {
                return Err("base witness satisfies the invariant".into());
            }
            Ok(witness(if cell_violated {
                Some(view.index)
            } else {
                None
            }))
        }
        "safety" | "step" => {
            if prop.scalar_invariant.eval(&env) == 0 {
                return Err("witness scalar state violates the invariant".into());
            }
            if in_range && prop.cell_invariant.eval(&env) == 0 {
                return Err("witness cell violates the invariant".into());
            }
            for c in &sys.scalar_constraints {
                if c.eval(&env) == 0 {
                    return Err("witness tick violates a scalar legality constraint".into());
                }
            }
            if in_range {
                for c in &sys.cell_constraints {
                    if c.eval(&env) == 0 {
                        return Err("witness cell violates a cell legality constraint".into());
                    }
                }
            }
            for (name, expr) in &sys.scalar_next {
                if expr.eval(&env) != scalar_next[name] {
                    return Err(format!(
                        "witness scalar next of `{name}` disagrees with the model"
                    ));
                }
            }
            if in_range {
                for f in &sys.fields {
                    if f.next.eval(&env) != cell_next[&f.name] {
                        return Err(format!(
                            "witness cell next of `{}` disagrees with the model",
                            f.name
                        ));
                    }
                }
            }
            let scalar_bad = prop.scalar_bad.eval(&env) != 0;
            let cell_bad = in_range && prop.cell_bad.eval(&env) != 0;
            if leg == "safety" {
                if !scalar_bad && !cell_bad {
                    return Err("safety witness tick is not bad".into());
                }
                return Ok(witness(if cell_bad { Some(view.index) } else { None }));
            }
            if scalar_bad || cell_bad {
                return Err("step witness tick is bad".into());
            }
            let next_env = env_of(
                sys,
                &view,
                &scalar_next,
                &shared_inputs,
                &cell_next,
                &cell_inputs,
            );
            let scalar_violated = prop.scalar_invariant.eval(&next_env) == 0;
            let cell_violated = in_range && prop.cell_invariant.eval(&next_env) == 0;
            if !scalar_violated && !cell_violated {
                return Err("step witness next state satisfies the invariant".into());
            }
            Ok(witness(if cell_violated {
                Some(view.index)
            } else {
                None
            }))
        }
        other => Err(format!("unknown leg `{other}`")),
    }
}

/// Prove safety for every family length in the domain
/// by induction. Solver configuration from the
/// environment; see [`prove_safety_structural_with`].
pub fn prove_safety_structural(
    sys: &StructuralSystem,
    prop: &StructuralProperty,
) -> Result<StructuralReport, String> {
    let mut options = StructuralOptions::default();
    options.solver = SolverConfig::from_env()?;
    prove_safety_structural_with(sys, prop, &options)
}

/// [`prove_safety_structural`] with explicit options.
pub fn prove_safety_structural_with(
    sys: &StructuralSystem,
    prop: &StructuralProperty,
    options: &StructuralOptions,
) -> Result<StructuralReport, String> {
    options.solver.check_shape()?;
    sys.validate()?;
    sys.validate_property(prop)?;
    let ground = sys.ground_for(prop);
    let mut obligations = Vec::new();
    let report =
        |verdict: StructuralVerdict, obligations: Vec<StructuralObligation>| StructuralReport {
            verdict,
            size_param: sys.size_param.clone(),
            parameters: sys.params.clone(),
            obligations,
            assumptions: sys.assumptions(),
            solver_description: options.solver.describe(),
        };
    match domain_leg(sys, options, &mut obligations)? {
        Some(true) => {}
        Some(false) => return Ok(report(StructuralVerdict::VacuousDomain, obligations)),
        None => {
            return Ok(report(
                StructuralVerdict::Unknown(
                    "domain leg undecided under the agreement policy".into(),
                ),
                obligations,
            ))
        }
    }
    // base: domain /\ init /\ !invariant(witness)
    let mut asserts = sys.frame_asserts(0, ground)?;
    asserts.extend(sys.init_asserts(ground)?);
    asserts.push(sys.invariant_violation(prop, 0, ground)?);
    match discharge(sys, options, &mut obligations, "base", 0, &asserts, ground)? {
        Discharge::Unsat => {}
        Discharge::Sat(model) => {
            let verdict = match replay_witness(sys, "base", prop, &model) {
                Ok(w) => StructuralVerdict::NotProven(w),
                Err(why) => StructuralVerdict::Unknown(format!(
                    "base leg SAT but witness did not replay: {why}"
                )),
            };
            return Ok(report(verdict, obligations));
        }
        Discharge::Unknown => {
            return Ok(report(
                StructuralVerdict::Unknown("base leg undecided under the agreement policy".into()),
                obligations,
            ))
        }
    }
    // safety: domain /\ invariant /\ tick /\ bad(witness)
    let mut asserts = sys.frame_asserts(1, ground)?;
    asserts.extend(sys.invariant_asserts(prop, 0, ground)?);
    asserts.extend(sys.tick_asserts(0, ground)?);
    asserts.push(sys.bad_assert(prop, 0, ground)?);
    match discharge(
        sys,
        options,
        &mut obligations,
        "safety",
        1,
        &asserts,
        ground,
    )? {
        Discharge::Unsat => {}
        Discharge::Sat(model) => {
            let verdict = match replay_witness(sys, "safety", prop, &model) {
                Ok(w) => StructuralVerdict::NotProven(w),
                Err(why) => StructuralVerdict::Unknown(format!(
                    "safety leg SAT but witness did not replay: {why}"
                )),
            };
            return Ok(report(verdict, obligations));
        }
        Discharge::Unknown => {
            return Ok(report(
                StructuralVerdict::Unknown(
                    "safety leg undecided under the agreement policy".into(),
                ),
                obligations,
            ))
        }
    }
    // step: domain /\ invariant /\ tick /\ !bad
    //       /\ !invariant-next(witness)
    let mut asserts = sys.frame_asserts(1, ground)?;
    asserts.extend(sys.invariant_asserts(prop, 0, ground)?);
    asserts.extend(sys.tick_asserts(0, ground)?);
    asserts.extend(sys.not_bad_asserts(prop, 0, ground)?);
    asserts.push(sys.invariant_violation(prop, 1, ground)?);
    match discharge(sys, options, &mut obligations, "step", 1, &asserts, ground)? {
        Discharge::Unsat => Ok(report(StructuralVerdict::Proven, obligations)),
        Discharge::Sat(model) => {
            let verdict = match replay_witness(sys, "step", prop, &model) {
                Ok(w) => StructuralVerdict::NotProven(w),
                Err(why) => StructuralVerdict::Unknown(format!(
                    "step leg SAT but witness did not replay: {why}"
                )),
            };
            Ok(report(verdict, obligations))
        }
        Discharge::Unknown => Ok(report(
            StructuralVerdict::Unknown("step leg undecided under the agreement policy".into()),
            obligations,
        )),
    }
}

/// Bounded structural check: no bad tick within
/// `depth` ticks for any family length in the domain,
/// or a replayed counterexample naming the length and
/// bad cell. Solver configuration from the
/// environment.
pub fn check_structural_bmc(
    sys: &StructuralSystem,
    depth: usize,
    prop: &StructuralProperty,
) -> Result<StructuralBmcReport, String> {
    let mut options = StructuralOptions::default();
    options.solver = SolverConfig::from_env()?;
    check_structural_bmc_with(sys, depth, prop, &options)
}

/// [`check_structural_bmc`] with explicit options.
pub fn check_structural_bmc_with(
    sys: &StructuralSystem,
    depth: usize,
    prop: &StructuralProperty,
    options: &StructuralOptions,
) -> Result<StructuralBmcReport, String> {
    if depth == 0 || depth > 128 {
        return Err(refuse(format!("BMC depth {depth} outside 1..=128")));
    }
    options.solver.check_shape()?;
    sys.validate()?;
    sys.validate_property(prop)?;
    let ground = sys.ground_for(prop);
    let mut obligations = Vec::new();
    let report = |verdict: StructuralBmcVerdict, obligations: Vec<StructuralObligation>| {
        StructuralBmcReport {
            verdict,
            depth,
            size_param: sys.size_param.clone(),
            parameters: sys.params.clone(),
            obligations,
            assumptions: sys.assumptions(),
            solver_description: options.solver.describe(),
        }
    };
    match domain_leg(sys, options, &mut obligations)? {
        Some(true) => {}
        Some(false) => return Ok(report(StructuralBmcVerdict::VacuousDomain, obligations)),
        None => {
            return Ok(report(
                StructuralBmcVerdict::Unknown(
                    "domain leg undecided under the agreement policy".into(),
                ),
                obligations,
            ))
        }
    }
    let mut asserts = sys.frame_asserts(depth, ground)?;
    asserts.extend(sys.init_asserts(ground)?);
    for t in 0..depth {
        asserts.extend(sys.tick_asserts(t, ground)?);
    }
    let bads: Result<Vec<String>, String> = (0..depth)
        .map(|t| sys.bad_assert(prop, t, ground))
        .collect();
    asserts.push(format!("(or {})", bads?.join(" ")));
    match discharge(
        sys,
        options,
        &mut obligations,
        "bmc",
        depth,
        &asserts,
        ground,
    )? {
        Discharge::Unsat => Ok(report(StructuralBmcVerdict::NoBadWithinBound, obligations)),
        Discharge::Unknown => Ok(report(
            StructuralBmcVerdict::Unknown("BMC leg undecided under the agreement policy".into()),
            obligations,
        )),
        Discharge::Sat(model) => {
            let verdict = match replay_counterexample(sys, depth, prop, &model) {
                Ok(cex) => StructuralBmcVerdict::Counterexample(cex),
                Err(why) => StructuralBmcVerdict::Unknown(format!(
                    "BMC leg SAT but counterexample did not replay: {why}"
                )),
            };
            Ok(report(verdict, obligations))
        }
    }
}

fn replay_counterexample(
    sys: &StructuralSystem,
    depth: usize,
    prop: &StructuralProperty,
    model: &BTreeMap<String, u128>,
) -> Result<StructuralCounterexample, String> {
    let view = model_view(sys, model)?;
    let in_range = view.size >= 1;
    let mut scalar_states = Vec::new();
    let mut shared_inputs = Vec::new();
    let mut cell_states = Vec::new();
    let mut cell_inputs = Vec::new();
    for t in 0..=depth {
        scalar_states.push(values_at(&sys.scalar_state, model, t));
        if t < depth {
            shared_inputs.push(values_at(&sys.shared_inputs, model, t));
            let (state, inputs) = cell_values_at(sys, model, t);
            cell_states.push(state);
            cell_inputs.push(inputs);
        }
    }
    let (last_cell, _) = cell_values_at(sys, model, depth);
    cell_states.push(last_cell);
    // Init replay.
    let env0 = env_of(
        sys,
        &view,
        &scalar_states[0],
        &shared_inputs[0],
        &cell_states[0],
        &cell_inputs[0],
    );
    for (name, expr) in &sys.scalar_init {
        if expr.eval(&env0) != scalar_states[0][name] {
            return Err(format!(
                "counterexample scalar init of `{name}` disagrees with the model"
            ));
        }
    }
    if in_range {
        for f in &sys.fields {
            if f.init.eval(&env0) != cell_states[0][&f.name] {
                return Err(format!(
                    "counterexample cell init of `{}` disagrees with the model",
                    f.name
                ));
            }
        }
    }
    let mut bad_cycle = None;
    let mut bad_cell = false;
    for t in 0..depth {
        let env = env_of(
            sys,
            &view,
            &scalar_states[t],
            &shared_inputs[t],
            &cell_states[t],
            &cell_inputs[t],
        );
        for c in &sys.scalar_constraints {
            if c.eval(&env) == 0 {
                return Err(format!(
                    "counterexample tick {t} violates a scalar legality constraint"
                ));
            }
        }
        if in_range {
            for c in &sys.cell_constraints {
                if c.eval(&env) == 0 {
                    return Err(format!(
                        "counterexample cell violates a cell legality constraint on tick {t}"
                    ));
                }
            }
        }
        for (name, expr) in &sys.scalar_next {
            if expr.eval(&env) != scalar_states[t + 1][name] {
                return Err(format!(
                    "counterexample scalar next of `{name}` disagrees on tick {t}"
                ));
            }
        }
        if in_range {
            for f in &sys.fields {
                if f.next.eval(&env) != cell_states[t + 1][&f.name] {
                    return Err(format!(
                        "counterexample cell next of `{}` disagrees on tick {t}",
                        f.name
                    ));
                }
            }
        }
        if bad_cycle.is_none() {
            let scalar_bad = prop.scalar_bad.eval(&env) != 0;
            let cell_bad = in_range && prop.cell_bad.eval(&env) != 0;
            if scalar_bad || cell_bad {
                bad_cycle = Some(t);
                bad_cell = cell_bad;
            }
        }
    }
    let bad_cycle =
        bad_cycle.ok_or_else(|| "counterexample trace is not bad on any tick".to_string())?;
    Ok(StructuralCounterexample {
        size: view.size,
        parameters: view.parameters,
        index: if bad_cell { Some(view.index) } else { None },
        scalar_states,
        shared_inputs,
        cell_states,
        cell_inputs,
        bad_cycle,
    })
}
