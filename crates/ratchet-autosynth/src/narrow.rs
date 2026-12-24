//! Auto-narrow (SPEC §13, v0.26): range analysis over
//! assignments + const-generic / plain-config relations +
//! `requires`/`ensures`/`invariant` contract carry-over, and
//! the obligation ladder that turns a proven or contracted
//! bound into a narrower `Bits<W>` carrier.
//!
//! Domain: interval `[lo, hi]` whose bounds are affine in
//! const-generic / config parameters (`a*PARAM + b`, sums of
//! such terms, `PARAM - 1`) or `clog2(PARAM)`-affine, plus a
//! known-bits mask (known-zero / known-one). Non-affine facts
//! degrade to top (keep wide), never to a guess.
//!
//! Obligation ladder, strongest first: **construction**
//! (assignment analysis proves the value fits; no runtime
//! check) -> **formal** (site named in
//! `NarrowConfig::formal_sites` as discharged by an external
//! formal run; the property text is ledgered, discharge is
//! not re-proven here) -> **runtime assert** (pre-narrow
//! check on the *wide* value, before any truncation;
//! bound-exceed faults) -> **keep wide** (named reason).
//! Saturate is opt-in per site and ledgered as a delta.
//!
//! Wrap-vs-fault trap: `Bits<W>` arithmetic wraps, plain
//! `usize`/`u64` arithmetic faults (overflow pin). Narrowing
//! therefore never rewrites arithmetic into `Bits<W>`
//! arithmetic: reads widen to `u64`, arithmetic stays wide
//! (faulting exactly where the original faults), and the
//! write crossing re-checks the wide result before
//! `Bits::from_u64` truncates it. A datapath result whose
//! interval cannot prove no wrap-or-fault divergence keeps
//! the wide carrier or the checked write form; it never
//! silently wraps.
//!
//! Width spelling: a literal `Bits<W>` when the bound is
//! constant (or every parameter has a configured value); a
//! symbolic width `clog2(PARAM)` is not spellable as a Rust
//! const-generic argument (`Bits<{clog2(DEPTH)}>` needs
//! unstable generic const expressions), so the spellable
//! form introduces a `W_<PARAM>` const generic on the owner
//! plus a construct-time capacity assert relating it to the
//! bound (generic propagation, design §2). Where neither
//! form is available the site keeps wide with a named
//! reason. Nested carriers (`Option<usize>`,
//! `[usize; N]`, enum payloads) are analyzed and reported
//! with their proven width but not rewritten in this phase.

use crate::{AutoError, BoundFact, BoundSource, Location, NarrowConfig};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt;
use syn::visit::{self, Visit};

// ---------- bound expressions ----------

/// An affine bound: `sum(coeff_i * PARAM_i) + offset`, or
/// the same over `clog2(PARAM)` when `clog2` is set (single
/// parameter only). `clog2(n)` is `ceil(log2(n))`, so a
/// value `< PARAM` needs `clog2(PARAM)` bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundExpr {
    pub terms: Vec<(String, i128)>,
    pub offset: i128,
    pub clog2: bool,
}

impl BoundExpr {
    pub fn constant(v: i128) -> Self {
        Self {
            terms: Vec::new(),
            offset: v,
            clog2: false,
        }
    }
    pub fn param(name: &str) -> Self {
        Self {
            terms: vec![(name.to_string(), 1)],
            offset: 0,
            clog2: false,
        }
    }
    pub fn clog2_param(name: &str) -> Self {
        Self {
            terms: vec![(name.to_string(), 1)],
            offset: 0,
            clog2: true,
        }
    }
    pub fn is_const(&self) -> bool {
        self.terms.iter().all(|(_, c)| *c == 0)
    }
    pub fn params(&self) -> Vec<String> {
        self.terms
            .iter()
            .filter(|(_, c)| *c != 0)
            .map(|(p, _)| p.clone())
            .collect()
    }
    fn normalized(mut self) -> Self {
        let mut map: BTreeMap<String, i128> = BTreeMap::new();
        for (p, c) in self.terms.drain(..) {
            *map.entry(p).or_insert(0) += c;
        }
        self.terms = map.into_iter().filter(|(_, c)| *c != 0).collect();
        if self.terms.is_empty() {
            self.clog2 = false;
        }
        self
    }
    pub fn add_const(&self, v: i128) -> Self {
        let mut out = self.clone();
        out.offset += v;
        out
    }
    pub fn add(&self, other: &BoundExpr) -> Option<BoundExpr> {
        if self.is_const() {
            return Some(other.add_const(self.offset));
        }
        if other.is_const() {
            return Some(self.add_const(other.offset));
        }
        if self.clog2 != other.clog2 {
            return None;
        }
        let mut terms = self.terms.clone();
        terms.extend(other.terms.iter().cloned());
        Some(
            BoundExpr {
                terms,
                offset: self.offset + other.offset,
                clog2: self.clog2,
            }
            .normalized(),
        )
    }
    pub fn sub(&self, other: &BoundExpr) -> Option<BoundExpr> {
        self.add(&other.mul_const(-1))
    }
    pub fn mul_const(&self, k: i128) -> BoundExpr {
        BoundExpr {
            terms: self.terms.iter().map(|(p, c)| (p.clone(), c * k)).collect(),
            offset: self.offset * k,
            clog2: self.clog2,
        }
        .normalized()
    }
    /// Evaluate with configured parameter values; `None`
    /// when a parameter has no value.
    pub fn eval(&self, values: &HashMap<String, u64>) -> Option<i128> {
        let mut acc = self.offset;
        for (p, c) in &self.terms {
            if *c == 0 {
                continue;
            }
            let v = *values.get(p)? as i128;
            let v = if self.clog2 { clog2_i128(v) } else { v };
            acc += c * v;
        }
        Some(acc)
    }
    /// Partial order: comparable when both sides share the
    /// same symbolic part (then offsets decide), or both are
    /// constant. Parameters are assumed `>= 1` when a
    /// construct/contract fact says so; without such a fact
    /// `PARAM - 1` vs `0` is still ordered here because a
    /// const-generic length parameter of `0` makes the
    /// indexed storage empty and every index obligation
    /// fault — the ordering is only used to pick the tighter
    /// of two upper bounds, and the runtime check (when the
    /// rung needs one) re-checks the actual bound.
    pub fn cmp_partial(&self, other: &BoundExpr) -> Option<std::cmp::Ordering> {
        let a = self.clone().normalized();
        let b = other.clone().normalized();
        if a.terms == b.terms && a.clog2 == b.clog2 {
            return Some(a.offset.cmp(&b.offset));
        }
        // `a*P + x` vs `a*P + y` handled above. A pure
        // constant vs `P + x` (coeff 1, P >= 0): only order
        // when the constant is <= x (then const <= P + x) —
        // not in general, so stay incomparable except the
        // nonnegativity corner used for lo joins.
        None
    }
    pub fn min_bound(&self, other: &BoundExpr) -> Option<BoundExpr> {
        match self.cmp_partial(other) {
            Some(std::cmp::Ordering::Greater) => Some(other.clone()),
            Some(_) => Some(self.clone()),
            None => None,
        }
    }
    /// Sound upper bound of max(self, other) for
    /// non-negative parameters, even when incomparable:
    /// positive terms of both plus the larger offset.
    /// Minimum value given parameter floors (default 0),
    /// when all coefficients are non-negative.
    pub fn min_value(&self, param_lo: &HashMap<String, i128>) -> Option<i128> {
        if self.terms.iter().any(|(_, c)| *c < 0) {
            return None;
        }
        let mut acc = self.offset;
        for (param, coeff) in &self.terms {
            let lo = param_lo.get(param).copied().unwrap_or(0);
            let v = if self.clog2 { clog2_i128(lo) } else { lo };
            acc += coeff * v;
        }
        Some(acc)
    }
    pub fn join_hi(&self, other: &BoundExpr) -> Option<BoundExpr> {
        self.join_hi_with_lo(other, &HashMap::new())
    }
    pub fn join_hi_with_lo(
        &self,
        other: &BoundExpr,
        param_lo: &HashMap<String, i128>,
    ) -> Option<BoundExpr> {
        if let Some(m) = self.max_bound(other) {
            return Some(m);
        }
        // Const vs affine: affine wins outright when its
        // floor already covers the constant (DEPTH >= 2
        // makes max(0, DEPTH - 1) = DEPTH - 1).
        for (c, aff) in [(self, other), (other, self)] {
            if c.is_const() {
                if let Some(min) = aff.min_value(param_lo) {
                    if min >= c.offset {
                        return Some(aff.clone());
                    }
                }
            }
        }
        if self.clog2 != other.clog2 {
            // clog2(P) <= P for P >= 1; mixing degrades to
            // the affine side plus a constant slack is not
            // sound in general, so stay incomparable.
            if self.is_const() || other.is_const() {
                let (c, aff) = if self.is_const() {
                    (self.offset, other)
                } else {
                    (other.offset, self)
                };
                if aff.terms.iter().all(|(_, coeff)| *coeff >= 0) {
                    return Some(aff.add_const((c - aff.offset).max(0)));
                }
            }
            return None;
        }
        let mut terms: Vec<(String, i128)> = Vec::new();
        for (param, coeff) in self.terms.iter().chain(other.terms.iter()) {
            if *coeff > 0 {
                if let Some(existing) = terms.iter_mut().find(|(p, _)| p == param) {
                    existing.1 = existing.1.max(*coeff);
                } else {
                    terms.push((param.clone(), *coeff));
                }
            }
        }
        Some(
            BoundExpr {
                terms,
                offset: self.offset.max(other.offset),
                clog2: self.clog2,
            }
            .normalized(),
        )
    }
    /// Sound lower bound of min(self, other).
    pub fn join_lo(&self, other: &BoundExpr) -> Option<BoundExpr> {
        if let Some(m) = self.min_bound(other) {
            return Some(m);
        }
        if self.clog2 != other.clog2 {
            if self.is_const() || other.is_const() {
                let (c, aff) = if self.is_const() {
                    (self.offset, other)
                } else {
                    (other.offset, self)
                };
                if aff.terms.iter().all(|(_, coeff)| *coeff >= 0) {
                    // min(c, aff) >= min(c, aff.offset)
                    return Some(BoundExpr::constant(c.min(aff.offset)));
                }
            }
            return None;
        }
        let mut terms: Vec<(String, i128)> = Vec::new();
        for (param, coeff) in self.terms.iter().chain(other.terms.iter()) {
            if *coeff < 0 {
                if let Some(existing) = terms.iter_mut().find(|(p, _)| p == param) {
                    existing.1 = existing.1.min(*coeff);
                } else {
                    terms.push((param.clone(), *coeff));
                }
            }
        }
        Some(
            BoundExpr {
                terms,
                offset: self.offset.min(other.offset),
                clog2: self.clog2,
            }
            .normalized(),
        )
    }
    pub fn max_bound(&self, other: &BoundExpr) -> Option<BoundExpr> {
        match self.cmp_partial(other) {
            Some(std::cmp::Ordering::Less) => Some(other.clone()),
            Some(_) => Some(self.clone()),
            None => None,
        }
    }
    /// True when this bound is provably `>= 0` for
    /// non-negative parameters (all coeffs non-negative and
    /// offset not below the parameter floor). Used only for
    /// the unsigned lo floor.
    pub fn provably_nonneg(&self) -> bool {
        if self.is_const() {
            return self.offset >= 0;
        }
        self.terms.iter().all(|(_, c)| *c >= 0) && self.offset >= -1
    }
    /// Rust expression (u64 domain) spelling this bound,
    /// for pre-narrow checks. Parameters cast from their
    /// const-generic `usize` spelling.
    pub fn to_rust_u64(&self) -> String {
        let mut parts: Vec<String> = Vec::new();
        for (p, c) in &self.terms {
            if *c == 0 {
                continue;
            }
            let base = if self.clog2 {
                format!(
                    "(if ({p} as u64) <= 1 {{ 0u64 }} else {{ (({p} as u64) - 1).ilog2() as u64 + 1 }})"
                )
            } else {
                format!("({p} as u64)")
            };
            if *c == 1 {
                parts.push(base);
            } else if *c > 1 {
                parts.push(format!("{c}u64 * {base}"));
            } else {
                // Negative coefficient: spell as subtraction
                // from the offset side by the caller shape;
                // here keep it explicit with wrapping-free
                // checked form via i128-free spelling.
                parts.push(format!("(0u64 - {}u64 * {base})", -c));
            }
        }
        if self.offset != 0 || parts.is_empty() {
            if self.offset >= 0 {
                parts.push(format!("{}u64", self.offset));
            } else if parts.is_empty() {
                return format!("(0u64 - {}u64)", -self.offset);
            } else {
                return format!("({} - {}u64)", parts.join(" + "), -self.offset);
            }
        }
        if parts.len() == 1 {
            parts.remove(0)
        } else {
            format!("({})", parts.join(" + "))
        }
    }
}

impl fmt::Display for BoundExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut parts: Vec<String> = Vec::new();
        for (p, c) in &self.terms {
            if *c == 0 {
                continue;
            }
            let base = if self.clog2 {
                format!("clog2({p})")
            } else {
                p.clone()
            };
            match c {
                1 => parts.push(base),
                -1 => parts.push(format!("-{base}")),
                _ => parts.push(format!("{c}*{base}")),
            }
        }
        if self.offset != 0 || parts.is_empty() {
            if parts.is_empty() {
                return write!(f, "{}", self.offset);
            }
            if self.offset > 0 {
                parts.push(format!("{}", self.offset));
                return write!(f, "{}", parts.join(" + "));
            }
            return write!(f, "{} - {}", parts.join(" + "), -self.offset);
        }
        write!(f, "{}", parts.join(" + "))
    }
}

pub fn clog2_i128(n: i128) -> i128 {
    if n <= 1 {
        0
    } else {
        (128 - (n - 1).leading_zeros()) as i128
    }
}

/// Bits needed to hold every value in `[0, hi]`.
pub fn bits_for_hi(hi: i128) -> u32 {
    if hi <= 0 {
        1
    } else {
        (128 - hi.leading_zeros()) as u32
    }
}

/// A narrowed width: literal, or symbolic `clog2(bound)`
/// over named parameters (spelled via a `W_<PARAM>` const
/// generic on the owner, never as a const expression).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WidthExpr {
    Literal(u32),
    Symbolic {
        /// Display form, e.g. `clog2(DEPTH)`.
        display: String,
        params: Vec<String>,
        /// Exclusive value bound the width must cover:
        /// width is sufficient iff `2^W >= bound`.
        bound: BoundExpr,
    },
}

impl WidthExpr {
    pub fn literal(&self) -> Option<u32> {
        match self {
            WidthExpr::Literal(w) => Some(*w),
            WidthExpr::Symbolic { .. } => None,
        }
    }
    pub fn params(&self) -> Vec<String> {
        match self {
            WidthExpr::Literal(_) => Vec::new(),
            WidthExpr::Symbolic { params, .. } => params.clone(),
        }
    }
}

impl fmt::Display for WidthExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            WidthExpr::Literal(w) => write!(f, "{w}"),
            WidthExpr::Symbolic { display, .. } => write!(f, "{display}"),
        }
    }
}

/// Width for an interval hi bound, when one exists.
/// `hi = PARAM - 1` gives `clog2(PARAM)`; `hi = PARAM`
/// gives `clog2(PARAM + 1)`; constant hi gives a literal.
/// A `clog2`-affine hi gives a nested symbolic width,
/// reported but not spellable (keep-wide at rewrite).
pub fn width_for_hi(hi: &BoundExpr, values: &HashMap<String, u64>) -> Option<WidthExpr> {
    if let Some(v) = hi.eval(values) {
        if v < 0 {
            return None;
        }
        return Some(WidthExpr::Literal(bits_for_hi(v)));
    }
    if hi.clog2 {
        // hi = a*clog2(P) + b: width = clog2(hi + 1), nested.
        return Some(WidthExpr::Symbolic {
            display: format!("clog2({} + 1)", hi),
            params: hi.params(),
            bound: hi.add_const(1),
        });
    }
    let bound = hi.add_const(1);
    Some(WidthExpr::Symbolic {
        display: format!("clog2({bound})"),
        params: bound.params(),
        bound,
    })
}

// ---------- interval + known-bits domain ----------

/// Abstract value: interval plus known-bits mask.
/// `hi = None` is top (unbounded above); `empty` is bottom
/// (diverging branch: panic/unreachable).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Interval {
    pub lo: BoundExpr,
    pub hi: Option<BoundExpr>,
    pub known_zero: u64,
    pub known_one: u64,
    pub empty: bool,
}

impl Interval {
    pub fn top() -> Self {
        Self {
            lo: BoundExpr::constant(0),
            hi: None,
            known_zero: 0,
            known_one: 0,
            empty: false,
        }
    }
    pub fn bottom() -> Self {
        Self {
            lo: BoundExpr::constant(0),
            hi: Some(BoundExpr::constant(-1)),
            known_zero: u64::MAX,
            known_one: 0,
            empty: true,
        }
    }
    pub fn exact(v: i128) -> Self {
        let mut out = Self::range(BoundExpr::constant(v), BoundExpr::constant(v));
        if (0..=u64::MAX as i128).contains(&v) {
            out.known_one = v as u64;
            out.known_zero = !(v as u64);
        }
        out
    }
    pub fn range(lo: BoundExpr, hi: BoundExpr) -> Self {
        Self {
            lo,
            hi: Some(hi),
            known_zero: 0,
            known_one: 0,
            empty: false,
        }
    }
    pub fn at_most(hi: BoundExpr) -> Self {
        Self::range(BoundExpr::constant(0), hi)
    }
    pub fn is_top(&self) -> bool {
        !self.empty && self.hi.is_none()
    }
    /// Effective hi, tightened by the known-zero mask when
    /// the mask alone bounds the value below the interval hi
    /// (or when the interval is top).
    pub fn effective_hi(&self) -> Option<BoundExpr> {
        let mask_hi = if self.known_zero != 0 {
            Some(BoundExpr::constant((!self.known_zero) as i128))
        } else {
            None
        };
        match (&self.hi, mask_hi) {
            (Some(h), Some(m)) => match h.min_bound(&m) {
                Some(v) => Some(v),
                None => {
                    // Incomparable symbolic vs mask: the mask
                    // bound is always sound on its own.
                    Some(m)
                }
            },
            (Some(h), None) => Some(h.clone()),
            (None, m) => m,
        }
    }
    pub fn join(&self, other: &Interval) -> Interval {
        self.join_with_lo(other, &HashMap::new())
    }
    pub fn join_with_lo(&self, other: &Interval, param_lo: &HashMap<String, i128>) -> Interval {
        if self.empty {
            return other.clone();
        }
        if other.empty {
            return self.clone();
        }
        let lo = match self.lo.join_lo(&other.lo) {
            Some(v) => {
                if v.provably_nonneg() || (self.lo.provably_nonneg() && other.lo.provably_nonneg())
                {
                    // Unsigned floor when both sides are.
                    if self.lo.provably_nonneg() && other.lo.provably_nonneg() {
                        BoundExpr::constant(0).max_bound(&v).unwrap_or(v)
                    } else {
                        v
                    }
                } else {
                    v
                }
            }
            None => {
                if self.lo.provably_nonneg() && other.lo.provably_nonneg() {
                    BoundExpr::constant(0)
                } else {
                    BoundExpr::constant(i128::MIN / 4)
                }
            }
        };
        let hi = match (&self.hi, &other.hi) {
            (Some(a), Some(b)) => a.join_hi_with_lo(b, param_lo),
            _ => None,
        };
        Interval {
            lo,
            hi,
            known_zero: self.known_zero & other.known_zero,
            known_one: self.known_one & other.known_one,
            empty: false,
        }
    }
    /// Widening: if `new` exceeds `old` on hi (or is
    /// incomparable), jump to the supplied ceiling (an
    /// obligation bound) or top. Lo widens to the unsigned
    /// floor. Guarantees fixpoint termination.
    pub fn widen(&self, new: &Interval, ceiling: Option<&BoundExpr>) -> Interval {
        if self.empty {
            return new.clone();
        }
        if new.empty {
            return self.clone();
        }
        let hi = match (&self.hi, &new.hi) {
            (Some(old), Some(n)) => match old.cmp_partial(n) {
                Some(std::cmp::Ordering::Less) | None => ceiling.cloned(),
                Some(_) => Some(old.clone()),
            },
            (Some(_), None) => ceiling.cloned(),
            (None, _) => None,
        };
        Interval {
            lo: if self.lo.provably_nonneg() && new.lo.provably_nonneg() {
                BoundExpr::constant(0)
            } else {
                self.lo.clone()
            },
            hi,
            known_zero: self.known_zero & new.known_zero,
            known_one: self.known_one & new.known_one,
            empty: false,
        }
    }
    /// Meet with an upper-bound obligation `value <= bound`.
    pub fn meet_hi(&self, bound: &BoundExpr) -> Interval {
        let mut out = self.clone();
        out.hi = match &self.hi {
            Some(h) => match h.min_bound(bound) {
                Some(v) => Some(v),
                None => Some(bound.clone()),
            },
            None => Some(bound.clone()),
        };
        out
    }
    pub fn meet_lo(&self, bound: &BoundExpr) -> Interval {
        let mut out = self.clone();
        if let Some(v) = self.lo.max_bound(bound) {
            out.lo = v;
        } else if bound.provably_nonneg() {
            out.lo = bound.clone();
        }
        out
    }
}

impl fmt::Display for Interval {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.empty {
            return write!(f, "bottom");
        }
        match &self.hi {
            Some(hi) => write!(f, "[{}, {}]", self.lo, hi),
            None => write!(f, "[{}, top]", self.lo),
        }?;
        if self.known_zero != 0 {
            write!(f, " known-zero=0x{:x}", self.known_zero)?;
        }
        Ok(())
    }
}

// ---------- sites, rungs, summaries ----------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SiteKind {
    StorageField,
    PayloadField,
    Param,
    Return,
    Local,
}

impl SiteKind {
    pub fn name(&self) -> &'static str {
        match self {
            SiteKind::StorageField => "storage-field",
            SiteKind::PayloadField => "payload-field",
            SiteKind::Param => "param",
            SiteKind::Return => "return",
            SiteKind::Local => "local",
        }
    }
}

/// Discharge rung on the obligation ladder.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rung {
    Construction,
    Formal,
    RuntimeAssert,
    Saturate,
    KeepWide,
}

impl Rung {
    pub fn name(&self) -> &'static str {
        match self {
            Rung::Construction => "construction",
            Rung::Formal => "formal",
            Rung::RuntimeAssert => "runtime-assert",
            Rung::Saturate => "saturate-opt-in",
            Rung::KeepWide => "keep-wide",
        }
    }
}

/// One analyzed `usize`/`u64` site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NarrowSite {
    /// Display name, e.g. `StorageManager.free_count`,
    /// `alloc.tid`, `commit.steps`.
    pub name: String,
    pub kind: SiteKind,
    pub location: Location,
    /// Proven interval from assignments alone.
    pub proven: Interval,
    /// Interval after meeting obligation bounds (index,
    /// contract, assert, config facts).
    pub obligated: Interval,
    pub width: Option<WidthExpr>,
    pub rung: Rung,
    /// Why this rung / why keep-wide, named.
    pub reason: String,
    /// Provenance chain for the bound.
    pub provenance: Vec<String>,
    /// Formal property text for the obligation, when the
    /// site has one (formal rung or runtime fallback).
    pub formal_obligation: Option<String>,
    /// Whether the transformer rewrites this site's carrier
    /// (plain field / annotated local, spellable width).
    pub rewritten: bool,
    /// Keep-wide rewrite reason when narrowable in
    /// principle but not rewritten.
    pub rewrite_reason: Option<String>,
}

/// Interprocedural summary range facts for one function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnSummary {
    pub name: String,
    /// `(param, precondition interval, source)`.
    pub param_preconditions: Vec<(String, Interval, BoundSource)>,
    pub return_bound: Option<Interval>,
    pub return_source: Option<BoundSource>,
}

#[derive(Clone, Debug, Default)]
pub struct NarrowAnalysis {
    pub sites: Vec<NarrowSite>,
    pub summaries: Vec<FnSummary>,
    pub param_facts: Vec<String>,
}

impl NarrowAnalysis {
    pub fn site(&self, name: &str) -> Option<&NarrowSite> {
        self.sites.iter().find(|s| s.name == name)
    }
    pub fn count_rung(&self, rung: Rung) -> usize {
        self.sites.iter().filter(|s| s.rung == rung).count()
    }
    pub fn narrowable(&self) -> usize {
        self.sites
            .iter()
            .filter(|s| s.rung != Rung::KeepWide)
            .count()
    }
    pub fn render_markdown(&self) -> String {
        let mut out = String::from("# Auto-narrow analysis\n\n");
        if !self.param_facts.is_empty() {
            out.push_str("## Parameter relations (construct/contract harvested)\n\n");
            for f in &self.param_facts {
                out.push_str(&format!("- {f}\n"));
            }
            out.push('\n');
        }
        out.push_str("## Sites\n\n");
        out.push_str("| site | kind | proven | obligated | width | rung | rewritten |\n");
        out.push_str("|---|---|---|---|---|---|---|\n");
        for s in &self.sites {
            out.push_str(&format!(
                "| `{}` | {} | {} | {} | {} | {} | {} |\n",
                s.name,
                s.kind.name(),
                s.proven,
                s.obligated,
                s.width
                    .as_ref()
                    .map(|w| format!("Bits<{w}>"))
                    .unwrap_or_else(|| "-".into()),
                s.rung.name(),
                if s.rewritten { "yes" } else { "no" },
            ));
        }
        out.push_str("\n## Reasons and provenance\n\n");
        for s in &self.sites {
            out.push_str(&format!("- `{}` [{}] {}", s.name, s.rung.name(), s.reason));
            if let Some(r) = &s.rewrite_reason {
                out.push_str(&format!("; rewrite: {r}"));
            }
            if !s.provenance.is_empty() {
                out.push_str(&format!("; provenance: {}", s.provenance.join(", ")));
            }
            out.push('\n');
        }
        if !self.summaries.is_empty() {
            out.push_str("\n## Summary range facts\n\n");
            for sum in &self.summaries {
                for (p, iv, src) in &sum.param_preconditions {
                    out.push_str(&format!(
                        "- `{}.{p}` precondition {iv} [{}]\n",
                        sum.name,
                        src.name()
                    ));
                }
                if let Some(iv) = &sum.return_bound {
                    let src = sum
                        .return_source
                        .map(|s| format!(" [{}]", s.name()))
                        .unwrap_or_default();
                    out.push_str(&format!("- `{}` return bound {iv}{src}\n", sum.name));
                }
            }
        }
        out.push_str(&format!(
            "\nTotals: {} sites, {} narrowable ({} construction, {} formal, {} runtime-assert, {} saturate), {} keep-wide, {} rewritten.\n",
            self.sites.len(),
            self.narrowable(),
            self.count_rung(Rung::Construction),
            self.count_rung(Rung::Formal),
            self.count_rung(Rung::RuntimeAssert),
            self.count_rung(Rung::Saturate),
            self.count_rung(Rung::KeepWide),
            self.sites.iter().filter(|s| s.rewritten).count(),
        ));
        out
    }
}

// ---------- collection ----------

#[derive(Clone, Debug, PartialEq, Eq)]
enum Shape {
    Plain,
    OptionPlain,
    ArrayPlain(BoundExpr),
    ArrayOption(BoundExpr),
    /// `PendingBatch<Req, MAX>` / `Pending<Req>`: payload
    /// struct name + capacity bound when known.
    Batch(Option<String>, Option<BoundExpr>),
    NextPlain,
    Other,
}

#[derive(Clone)]
#[allow(dead_code)]
struct FieldInfo {
    owner: String,
    name: String,
    shape: Shape,
    signed: bool,
    is_state: bool,
    default: Option<syn::Expr>,
    location: Location,
    owner_params: Vec<String>,
    /// Enum variant payload (`PeekCursor::At { idx }`).
    variant: Option<String>,
    /// Bottom-initialized in the fixpoint (state default
    /// present, or variant payload created only by
    /// collected constructions). Plain fields without a
    /// default are caller-supplied: top.
    init_bottom: bool,
}

#[derive(Clone, Debug)]
#[allow(dead_code)]
struct FnInfo {
    name: String,
    owner: Option<String>,
    params: Vec<(String, Shape, bool)>, // name, shape, signed
    return_shape: Shape,
    return_signed: bool,
    return_bool: bool,
    location: Location,
    owner_params: Vec<String>,
}

#[derive(Clone)]
struct Assign {
    target: String, // place key
    rhs: syn::Expr,
    fn_name: String,
    owner: Option<String>,
    guards: Vec<(syn::Expr, bool)>,
    provenance: String,
}

#[derive(Clone, Debug)]
struct Constraint {
    place: String,
    hi: BoundExpr,
    source: BoundSource,
    provenance: String,
}

#[derive(Default)]
struct Collector {
    file: String,
    fields: Vec<FieldInfo>,
    fns: Vec<FnInfo>,
    assigns: Vec<Assign>,
    constraints: Vec<Constraint>,
    param_facts: Vec<String>,
    /// place key -> display name / kind / location
    places: BTreeMap<String, (String, SiteKind, Location)>,
    /// local place -> struct type name (for `req.idx`)
    local_types: HashMap<String, String>,
    /// fn name -> local names that are plain-integer locals
    fn_locals: BTreeMap<String, Vec<String>>,
    /// counting-loop proven bounds: place -> (hi, provenance)
    counting_bounds: Vec<(String, CountingBound, String)>,
    /// locals with assignments other than init+counting inc
    local_other_writes: HashSet<String>,
    /// struct name -> const-generic usize params
    struct_params: HashMap<String, Vec<String>>,
    /// field (owner,name) -> array length / batch capacity
    field_len: HashMap<(String, String), BoundExpr>,
    /// all const-generic / config parameter names
    param_names: HashSet<String>,
    /// plain config fields: name -> owner (bound symbols)
    config_fields: HashSet<String>,
    bound_facts: Vec<BoundFact>,
    annotated_locals: HashSet<String>,
    signed_locals: HashSet<String>,
    /// (callee, arg places) for summary precondition
    /// propagation to call sites.
    calls: Vec<(String, Vec<Option<String>>)>,
    local_increment_writes: HashSet<String>,
    /// Parameter floors from construct/contract asserts
    /// (`DEPTH >= 2`, `NUM_THREADS >= 1`).
    param_lo: HashMap<String, i128>,
    /// Places whose proven hi came from widening to the
    /// obligation ceiling: not a construction proof.
    widened_to_ceiling: HashSet<String>,
}

fn type_head(ty: &syn::Type) -> Option<String> {
    if let syn::Type::Path(p) = ty {
        p.path.segments.last().map(|s| s.ident.to_string())
    } else {
        None
    }
}

fn is_plain_int(head: &str) -> bool {
    matches!(
        head,
        "usize" | "u64" | "u32" | "u16" | "u8" | "isize" | "i64" | "i32" | "i16" | "i8"
    )
}
fn is_signed(head: &str) -> bool {
    matches!(head, "isize" | "i64" | "i32" | "i16" | "i8")
}

/// Parse a bound expression over parameters: literals,
/// parameter paths, `+ - *` by constants, `clog2(P)` /
/// `P.ilog2()` shapes. `None` = non-affine.
fn parse_bound(expr: &syn::Expr, params: &HashSet<String>) -> Option<BoundExpr> {
    match expr {
        syn::Expr::Lit(l) => match &l.lit {
            syn::Lit::Int(i) => i.base10_parse::<i128>().ok().map(BoundExpr::constant),
            _ => None,
        },
        syn::Expr::Path(p) => {
            let name = p.path.segments.last()?.ident.to_string();
            if params.contains(&name) {
                Some(BoundExpr::param(&name))
            } else {
                None
            }
        }
        syn::Expr::Paren(p) => parse_bound(&p.expr, params),
        syn::Expr::Group(g) => parse_bound(&g.expr, params),
        syn::Expr::Binary(b) => {
            let l = parse_bound(&b.left, params)?;
            let r = parse_bound(&b.right, params)?;
            match b.op {
                syn::BinOp::Add(_) => l.add(&r),
                syn::BinOp::Sub(_) => l.sub(&r),
                syn::BinOp::Mul(_) => {
                    if l.is_const() {
                        Some(r.mul_const(l.offset))
                    } else if r.is_const() {
                        Some(l.mul_const(r.offset))
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
        syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Neg(_)) => {
            parse_bound(&u.expr, params).map(|b| b.mul_const(-1))
        }
        syn::Expr::Call(c) => {
            // clog2(PARAM)
            if let syn::Expr::Path(p) = &*c.func {
                if p.path.segments.last()?.ident == "clog2" && c.args.len() == 1 {
                    let inner = parse_bound(c.args.first()?, params)?;
                    if inner.terms.len() == 1 && inner.offset == 0 && !inner.clog2 {
                        let (name, coeff) = &inner.terms[0];
                        if *coeff == 1 {
                            return Some(BoundExpr::clog2_param(name));
                        }
                    }
                }
            }
            None
        }
        syn::Expr::Cast(c) => parse_bound(&c.expr, params),
        _ => None,
    }
}

/// Shape of a type for narrowing purposes. Array lengths
/// and batch capacities parse as bound expressions over
/// the owner's parameters.
fn shape_of(ty: &syn::Type, params: &HashSet<String>) -> (Shape, bool) {
    match ty {
        syn::Type::Array(a) => {
            let len = parse_bound(&a.len, params).unwrap_or(BoundExpr::constant(0));
            let (elem, signed) = shape_of(&a.elem, params);
            match elem {
                Shape::Plain => (Shape::ArrayPlain(len), signed),
                Shape::OptionPlain => (Shape::ArrayOption(len), signed),
                _ => (Shape::Other, signed),
            }
        }
        syn::Type::Path(p) => {
            let seg = match p.path.segments.last() {
                Some(s) => s,
                None => return (Shape::Other, false),
            };
            let head = seg.ident.to_string();
            if is_plain_int(&head) {
                return (Shape::Plain, is_signed(&head));
            }
            let args: Vec<&syn::GenericArgument> = match &seg.arguments {
                syn::PathArguments::AngleBracketed(ab) => ab.args.iter().collect(),
                _ => Vec::new(),
            };
            let first_ty = args.iter().find_map(|a| match a {
                syn::GenericArgument::Type(t) => Some(t),
                _ => None,
            });
            match head.as_str() {
                "Option" => match first_ty.map(|t| shape_of(t, params)) {
                    Some((Shape::Plain, s)) => (Shape::OptionPlain, s),
                    _ => (Shape::Other, false),
                },
                "Next" => match first_ty.map(|t| shape_of(t, params)) {
                    Some((Shape::Plain, s)) => (Shape::NextPlain, s),
                    _ => (Shape::Other, false),
                },
                "PendingBatch" | "Pending" => {
                    let req = first_ty.and_then(|t| type_head(t));
                    let cap = args.iter().find_map(|a| match a {
                        syn::GenericArgument::Const(e) => parse_bound(e, params),
                        // `PendingBatch<Req, MAX>`: syn parses
                        // the const-generic ident as a type.
                        syn::GenericArgument::Type(t) => type_head(t)
                            .filter(|h| params.contains(h))
                            .map(|h| BoundExpr::param(&h)),
                        _ => None,
                    });
                    (Shape::Batch(req, cap), false)
                }
                _ => (Shape::Other, false),
            }
        }
        syn::Type::Reference(r) => shape_of(&r.elem, params),
        _ => (Shape::Other, false),
    }
}

fn const_usize_params(generics: &syn::Generics) -> Vec<String> {
    generics
        .params
        .iter()
        .filter_map(|p| match p {
            syn::GenericParam::Const(c) if type_head(&c.ty).as_deref() == Some("usize") => {
                Some(c.ident.to_string())
            }
            _ => None,
        })
        .collect()
}

fn attr_exprs(attrs: &[syn::Attribute], names: &[&str]) -> Vec<(String, syn::Expr)> {
    let mut out = Vec::new();
    for attr in attrs {
        let name = attr
            .path()
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        if !names.contains(&name.as_str()) {
            continue;
        }
        if let syn::Meta::List(list) = &attr.meta {
            // invariant(prop) / requires(prop): first expr.
            // assert_prop(name, prop): last expr.
            if let Ok(expr) = syn::parse2::<syn::Expr>(list.tokens.clone()) {
                out.push((name, expr));
            } else {
                use syn::parse::Parser;
                if let Ok(exprs) =
                    syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated
                        .parse2(list.tokens.clone())
                {
                    if let Some(last) = exprs.into_iter().last() {
                        out.push((name, last));
                    }
                }
            }
        }
    }
    out
}

fn state_default(attrs: &[syn::Attribute]) -> (bool, Option<syn::Expr>) {
    let mut is_state = false;
    let mut default = None;
    for attr in attrs {
        let name = attr
            .path()
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        if name == "state" {
            is_state = true;
            if let syn::Meta::List(list) = &attr.meta {
                use syn::parse::Parser;
                if let Ok(metas) =
                    syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated
                        .parse2(list.tokens.clone())
                {
                    for meta in metas {
                        if let syn::Meta::NameValue(nv) = meta {
                            if nv.path.is_ident("default") {
                                default = Some(nv.value.clone());
                            }
                        }
                    }
                }
            }
        }
    }
    (is_state, default)
}

// ---------- body collection ----------

#[derive(Clone, Debug)]
enum CountingBound {
    Expr(BoundExpr),
    /// Bound is another place's hi (while counter < place).
    Place(String, i128),
}

#[derive(Clone, Default)]
struct Ctx {
    fn_name: String,
    owner: Option<String>,
    guards: Vec<(syn::Expr, bool)>,
}

impl Collector {
    fn loc(&self, span: proc_macro2::Span) -> Location {
        Location::from_span(&self.file, span)
    }
    fn register_place(&mut self, key: &str, display: String, kind: SiteKind, loc: Location) {
        self.places
            .entry(key.to_string())
            .or_insert((display, kind, loc));
    }
    fn field_key(owner: &str, name: &str) -> String {
        format!("field:{owner}.{name}")
    }
    fn local_key(fn_name: &str, name: &str) -> String {
        format!("local:{fn_name}.{name}")
    }
    fn param_key(fn_name: &str, name: &str) -> String {
        format!("param:{fn_name}.{name}")
    }
    fn ret_key(fn_name: &str) -> String {
        format!("ret:{fn_name}")
    }

    fn collect_file(&mut self, file: &syn::File) {
        // Pass 1: structs/enums/fn signatures + parameters.
        for item in &file.items {
            match item {
                syn::Item::Struct(s) => self.collect_struct(s),
                syn::Item::Enum(e) => self.collect_enum(e),
                syn::Item::Impl(im) => self.collect_impl(im),
                syn::Item::Fn(f) => self.collect_fn(None, &f.attrs, &f.sig, Some(&f.block), &[]),
                syn::Item::Mod(m) => {
                    if let Some((_, items)) = &m.content {
                        for it in items {
                            match it {
                                syn::Item::Struct(s) => self.collect_struct(s),
                                syn::Item::Enum(e) => self.collect_enum(e),
                                syn::Item::Impl(im) => self.collect_impl(im),
                                syn::Item::Fn(f) => {
                                    self.collect_fn(None, &f.attrs, &f.sig, Some(&f.block), &[])
                                }
                                _ => {}
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        // Config bound facts become constraints on matching
        // places (by display name or bare field/local name).
        let facts = self.bound_facts.clone();
        for fact in &facts {
            let bound = parse_bound_str(&fact.predicate, &self.param_names);
            for (key, (display, _, _)) in self.places.clone() {
                let bare = display.rsplit('.').next().unwrap_or(display.as_str());
                if *display == fact.target || bare == fact.target {
                    if let Some(hi) = &bound {
                        self.constraints.push(Constraint {
                            place: key,
                            hi: hi.clone(),
                            source: fact.source,
                            provenance: format!("bound fact `{}`", fact.predicate),
                        });
                    }
                }
            }
        }
    }

    fn collect_struct(&mut self, s: &syn::ItemStruct) {
        let owner = s.ident.to_string();
        let params = const_usize_params(&s.generics);
        for p in &params {
            self.param_names.insert(p.clone());
        }
        self.struct_params.insert(owner.clone(), params.clone());
        let param_set: HashSet<String> = params.iter().cloned().collect();
        let is_component = s.attrs.iter().any(|a| {
            a.path()
                .segments
                .last()
                .is_some_and(|x| x.ident == "cl_component")
        });
        if let syn::Fields::Named(named) = &s.fields {
            for f in &named.named {
                let name = f.ident.as_ref().unwrap().to_string();
                let (shape, signed) = shape_of(&f.ty, &param_set);
                let (is_state, default) = state_default(&f.attrs);
                if let syn::Type::Array(a) = &f.ty {
                    if let Some(len) = parse_bound(&a.len, &param_set) {
                        self.field_len.insert((owner.clone(), name.clone()), len);
                    }
                }
                match &shape {
                    Shape::ArrayPlain(len) | Shape::ArrayOption(len) => {
                        self.field_len
                            .insert((owner.clone(), name.clone()), len.clone());
                    }
                    Shape::Batch(_, Some(cap)) => {
                        self.field_len
                            .insert((owner.clone(), name.clone()), cap.clone());
                    }
                    _ => {}
                }
                if is_component && shape == Shape::Plain && !is_state {
                    // Plain config field: a bound symbol.
                    self.config_fields.insert(name.clone());
                    self.param_names.insert(name.clone());
                }
                let kind = match shape {
                    Shape::Plain => Some(SiteKind::StorageField),
                    Shape::OptionPlain
                    | Shape::ArrayPlain(_)
                    | Shape::ArrayOption(_)
                    | Shape::NextPlain => Some(SiteKind::PayloadField),
                    _ => None,
                };
                // Only wide unsigned / signed carriers are
                // narrowing sites; narrow plain ints already
                // have their width. Batch/other fields are
                // still recorded (payload type / capacity).
                let kind = if !signed
                    && !matches!(type_head(&f.ty).as_deref(), Some("usize" | "u64"))
                    && shape == Shape::Plain
                {
                    None
                } else {
                    kind
                };
                let key = Self::field_key(&owner, &name);
                if let Some(kind) = kind {
                    self.register_place(
                        &key,
                        format!("{owner}.{name}"),
                        kind,
                        self.loc(f.ident.as_ref().unwrap().span()),
                    );
                }
                if kind.is_some() {
                    if let Some(d) = &default {
                        // Default is an assignment from elaboration.
                        let rhs = match d {
                            syn::Expr::Repeat(r) => (*r.expr).clone(),
                            other => other.clone(),
                        };
                        if !matches!(rhs, syn::Expr::Path(ref p)
                        if p.path.segments.last().is_some_and(|x| x.ident=="None"))
                        {
                            self.assigns.push(Assign {
                                target: key.clone(),
                                rhs,
                                fn_name: String::new(),
                                owner: Some(owner.clone()),
                                guards: Vec::new(),
                                provenance: "state default".into(),
                            });
                        }
                    }
                }
                self.fields.push(FieldInfo {
                    owner: owner.clone(),
                    name,
                    shape,
                    signed,
                    is_state,
                    default,
                    location: self.loc(f.ident.as_ref().unwrap().span()),
                    owner_params: params.clone(),
                    variant: None,
                    init_bottom: is_state,
                });
            }
        }
        // Invariants after fields are registered, so bare
        // field names resolve.
        for (name, expr) in attr_exprs(&s.attrs, &["invariant"]) {
            let ctx = Ctx {
                fn_name: String::new(),
                owner: Some(owner.clone()),
                guards: Vec::new(),
            };
            self.harvest_predicate(&expr, &ctx, BoundSource::Invariant, &name);
        }
    }

    fn collect_enum(&mut self, e: &syn::ItemEnum) {
        let owner = e.ident.to_string();
        let params = const_usize_params(&e.generics);
        for p in &params {
            self.param_names.insert(p.clone());
        }
        self.struct_params.insert(owner.clone(), params.clone());
        let param_set: HashSet<String> = params.iter().cloned().collect();
        for v in &e.variants {
            if let syn::Fields::Named(named) = &v.fields {
                for f in &named.named {
                    let name = f.ident.as_ref().unwrap().to_string();
                    let (shape, signed) = shape_of(&f.ty, &param_set);
                    if shape != Shape::Plain {
                        continue;
                    }
                    let key = Self::field_key(&owner, &name);
                    self.register_place(
                        &key,
                        format!("{owner}::{}.{name}", v.ident),
                        SiteKind::PayloadField,
                        self.loc(f.ident.as_ref().unwrap().span()),
                    );
                    self.fields.push(FieldInfo {
                        owner: owner.clone(),
                        name,
                        shape,
                        signed,
                        is_state: false,
                        default: None,
                        location: self.loc(f.ident.as_ref().unwrap().span()),
                        owner_params: params.clone(),
                        variant: Some(v.ident.to_string()),
                        init_bottom: true,
                    });
                }
            }
        }
    }

    fn collect_impl(&mut self, im: &syn::ItemImpl) {
        let owner = type_head(&im.self_ty).unwrap_or_default();
        let impl_params = const_usize_params(&im.generics);
        for p in &impl_params {
            self.param_names.insert(p.clone());
        }
        for item in &im.items {
            if let syn::ImplItem::Fn(f) = item {
                self.collect_fn(
                    Some(owner.clone()),
                    &f.attrs,
                    &f.sig,
                    Some(&f.block),
                    &impl_params,
                );
            }
        }
    }

    fn collect_fn(
        &mut self,
        owner: Option<String>,
        attrs: &[syn::Attribute],
        sig: &syn::Signature,
        block: Option<&syn::Block>,
        impl_params: &[String],
    ) {
        let fn_name = sig.ident.to_string();
        let mut owner_params: Vec<String> = impl_params.to_vec();
        if let Some(o) = &owner {
            if let Some(ps) = self.struct_params.get(o) {
                for p in ps {
                    if !owner_params.contains(p) {
                        owner_params.push(p.clone());
                    }
                }
            }
        }
        for p in const_usize_params(&sig.generics) {
            self.param_names.insert(p.clone());
            if !owner_params.contains(&p) {
                owner_params.push(p);
            }
        }
        let param_set: HashSet<String> = owner_params.iter().cloned().collect();
        let mut params = Vec::new();
        for input in &sig.inputs {
            if let syn::FnArg::Typed(pt) = input {
                if let syn::Pat::Ident(pi) = &*pt.pat {
                    let name = pi.ident.to_string();
                    let (shape, signed) = shape_of(&pt.ty, &param_set);
                    if matches!(shape, Shape::Plain | Shape::OptionPlain | Shape::NextPlain) {
                        let key = Self::param_key(&fn_name, &name);
                        self.register_place(
                            &key,
                            format!("{fn_name}.{name}"),
                            SiteKind::Param,
                            self.loc(pi.ident.span()),
                        );
                    }
                    if let Some(head) = type_head(&pt.ty) {
                        if self.struct_params.contains_key(&head) {
                            self.local_types
                                .insert(Self::param_key(&fn_name, &name), head);
                        }
                    }
                    params.push((name, shape, signed));
                }
            }
        }
        let (return_shape, return_signed) = match &sig.output {
            syn::ReturnType::Type(_, ty) => shape_of(ty, &param_set),
            syn::ReturnType::Default => (Shape::Other, false),
        };
        if matches!(
            return_shape,
            Shape::Plain | Shape::OptionPlain | Shape::NextPlain
        ) {
            let key = Self::ret_key(&fn_name);
            self.register_place(
                &key,
                format!("{fn_name} -> ret"),
                SiteKind::Return,
                self.loc(sig.ident.span()),
            );
        }
        self.fns.push(FnInfo {
            name: fn_name.clone(),
            owner: owner.clone(),
            params,
            return_shape,
            return_signed,
            return_bool: matches!(&sig.output, syn::ReturnType::Type(_, ty)
                if type_head(ty).as_deref() == Some("bool")),
            location: self.loc(sig.ident.span()),
            owner_params,
        });
        let ctx = Ctx {
            fn_name: fn_name.clone(),
            owner: owner.clone(),
            guards: Vec::new(),
        };
        for (name, expr) in attr_exprs(attrs, &["requires", "ensures", "invariant"]) {
            let source = match name.as_str() {
                "requires" => BoundSource::Requires,
                "ensures" => BoundSource::Ensures,
                _ => BoundSource::Invariant,
            };
            self.harvest_predicate(&expr, &ctx, source, &name);
        }
        if let Some(block) = block {
            self.walk_block(block, &ctx);
            if let Some(syn::Stmt::Expr(tail, None)) = block.stmts.last() {
                let target = Self::ret_key(&fn_name);
                if self.places.contains_key(&target) {
                    self.record_assign(target, tail.clone(), &ctx, "return tail");
                }
            }
        }
    }

    /// Harvest `target < bound` / `target <= bound` facts
    /// from a contract/assert predicate (conjunctions).
    fn harvest_predicate(&mut self, expr: &syn::Expr, ctx: &Ctx, source: BoundSource, label: &str) {
        match expr {
            syn::Expr::Binary(b) if matches!(b.op, syn::BinOp::And(_)) => {
                self.harvest_predicate(&b.left, ctx, source, label);
                self.harvest_predicate(&b.right, ctx, source, label);
            }
            syn::Expr::Binary(b)
                if matches!(
                    b.op,
                    syn::BinOp::Lt(_) | syn::BinOp::Le(_) | syn::BinOp::Gt(_) | syn::BinOp::Ge(_)
                ) =>
            {
                // Normalize to target <= hi.
                let (target, bound_expr, strict) = match b.op {
                    syn::BinOp::Lt(_) => (&*b.left, &*b.right, true),
                    syn::BinOp::Le(_) => (&*b.left, &*b.right, false),
                    syn::BinOp::Gt(_) => (&*b.right, &*b.left, true),
                    _ => (&*b.right, &*b.left, false),
                };
                // Parameter relation, e.g. NUM_THREADS >= 1
                // (either side of the comparison).
                for side in [&*b.left, &*b.right] {
                    if let syn::Expr::Path(p) = side {
                        let name = p.path.segments.last().unwrap().ident.to_string();
                        let other = if std::ptr::eq(side, &*b.left) {
                            &*b.right
                        } else {
                            &*b.left
                        };
                        let other_const = matches!(other, syn::Expr::Lit(l)
                            if matches!(l.lit, syn::Lit::Int(_)));
                        if other_const
                            && self.param_names.contains(&name)
                            && !self
                                .places
                                .contains_key(&Self::param_key(&ctx.fn_name, &name))
                        {
                            self.param_facts.push(format!(
                                "{label}: {}",
                                quote::ToTokens::to_token_stream(expr)
                            ));
                            // Parameter floor: PARAM >= c /
                            // PARAM > c / c <= PARAM / c < PARAM.
                            let const_of = |e: &syn::Expr| match e {
                                syn::Expr::Lit(l) => match &l.lit {
                                    syn::Lit::Int(i) => i.base10_parse::<i128>().ok(),
                                    _ => None,
                                },
                                _ => None,
                            };
                            let floor = match b.op {
                                syn::BinOp::Ge(_) if std::ptr::eq(side, &*b.left) => {
                                    const_of(&b.right)
                                }
                                syn::BinOp::Gt(_) if std::ptr::eq(side, &*b.left) => {
                                    const_of(&b.right).map(|c| c + 1)
                                }
                                syn::BinOp::Le(_) if std::ptr::eq(side, &*b.right) => {
                                    const_of(&b.left)
                                }
                                syn::BinOp::Lt(_) if std::ptr::eq(side, &*b.right) => {
                                    const_of(&b.left).map(|c| c + 1)
                                }
                                _ => None,
                            };
                            if let Some(floor) = floor {
                                let entry = self.param_lo.entry(name.clone()).or_insert(floor);
                                *entry = (*entry).max(floor);
                            }
                            return;
                        }
                    }
                }
                if let syn::Expr::Path(p) = target {
                    let name = p.path.segments.last().unwrap().ident.to_string();
                    if self.param_names.contains(&name)
                        && !self
                            .places
                            .contains_key(&Self::param_key(&ctx.fn_name, &name))
                    {
                        self.param_facts.push(format!(
                            "{label}: {}",
                            quote::ToTokens::to_token_stream(expr)
                        ));
                        return;
                    }
                }
                if let (Some((place, offset)), Some(bound)) = (
                    self.place_affine(target, ctx),
                    parse_bound(bound_expr, &self.param_names),
                ) {
                    let bound = bound.add_const(-offset);
                    let hi = if strict { bound.add_const(-1) } else { bound };
                    self.constraints.push(Constraint {
                        place,
                        hi,
                        source,
                        provenance: format!("{label} `{}`", quote::ToTokens::to_token_stream(expr)),
                    });
                }
            }
            syn::Expr::MethodCall(m) => {
                // DEPTH.is_power_of_two() and friends.
                if let syn::Expr::Path(p) = &*m.receiver {
                    let name = p.path.segments.last().unwrap().ident.to_string();
                    if self.param_names.contains(&name) {
                        self.param_facts.push(format!(
                            "{label}: {}",
                            quote::ToTokens::to_token_stream(expr)
                        ));
                    }
                }
            }
            _ => {}
        }
    }

    /// Resolve an expression to a tracked place key.
    fn place_of(&self, expr: &syn::Expr, ctx: &Ctx) -> Option<String> {
        match expr {
            syn::Expr::Path(p) => {
                let name = p.path.segments.last()?.ident.to_string();
                if let Some(place) = decode_place(&name) {
                    return Some(place);
                }
                if name == "ret" || name == "result" {
                    return Some(Self::ret_key(&ctx.fn_name));
                }
                let local = Self::local_key(&ctx.fn_name, &name);
                if self.places.contains_key(&local) {
                    return Some(local);
                }
                let param = Self::param_key(&ctx.fn_name, &name);
                if self.places.contains_key(&param) {
                    return Some(param);
                }
                if let Some(owner) = &ctx.owner {
                    let field = Self::field_key(owner, &name);
                    if self.places.contains_key(&field) {
                        return Some(field);
                    }
                }
                None
            }
            syn::Expr::Field(f) => {
                let member = match &f.member {
                    syn::Member::Named(id) => id.to_string(),
                    syn::Member::Unnamed(_) => return None,
                };
                // self.field
                if let syn::Expr::Path(p) = &*f.base {
                    if p.path.is_ident("self") {
                        let owner = ctx.owner.as_ref()?;
                        let key = Self::field_key(owner, &member);
                        return self.places.contains_key(&key).then_some(key);
                    }
                }
                // req.field / expr.unwrap().field
                let owner = self.type_of_expr(&f.base, ctx)?;
                let key = Self::field_key(&owner, &member);
                self.places.contains_key(&key).then_some(key)
            }
            syn::Expr::Index(ix) => self.place_of(&ix.expr, ctx),
            syn::Expr::MethodCall(m)
                if matches!(m.method.to_string().as_str(), "unwrap" | "expect" | "take") =>
            {
                self.place_of(&m.receiver, ctx)
            }
            syn::Expr::Paren(p) => self.place_of(&p.expr, ctx),
            syn::Expr::Group(g) => self.place_of(&g.expr, ctx),
            syn::Expr::Reference(r) => self.place_of(&r.expr, ctx),
            syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => {
                self.place_of(&u.expr, ctx)
            }
            _ => None,
        }
    }

    /// `place`, `place + const`, `place - const`,
    /// `const + place` as (place, offset).
    fn place_affine(&self, expr: &syn::Expr, ctx: &Ctx) -> Option<(String, i128)> {
        if let Some(place) = self.place_of(expr, ctx) {
            return Some((place, 0));
        }
        if let syn::Expr::Binary(b) = expr {
            let const_of = |e: &syn::Expr| match e {
                syn::Expr::Lit(l) => match &l.lit {
                    syn::Lit::Int(i) => i.base10_parse::<i128>().ok(),
                    _ => None,
                },
                _ => None,
            };
            match b.op {
                syn::BinOp::Add(_) => {
                    if let (Some(p), Some(c)) = (self.place_of(&b.left, ctx), const_of(&b.right)) {
                        return Some((p, c));
                    }
                    if let (Some(c), Some(p)) = (const_of(&b.left), self.place_of(&b.right, ctx)) {
                        return Some((p, c));
                    }
                }
                syn::BinOp::Sub(_) => {
                    if let (Some(p), Some(c)) = (self.place_of(&b.left, ctx), const_of(&b.right)) {
                        return Some((p, -c));
                    }
                }
                _ => {}
            }
        }
        None
    }

    fn source_place(&self, expr: &syn::Expr, ctx: &Ctx) -> Option<String> {
        if let Some(place) = self.place_of(expr, ctx) {
            return Some(place);
        }
        match expr {
            syn::Expr::Try(t) => self.source_place(&t.expr, ctx),
            syn::Expr::Paren(p) => self.source_place(&p.expr, ctx),
            syn::Expr::Group(g) => self.source_place(&g.expr, ctx),
            syn::Expr::Call(c) => {
                if let syn::Expr::Path(p) = &*c.func {
                    let name = p.path.segments.last()?.ident.to_string();
                    if name == "Some" || name == "Ok" {
                        return c.args.first().and_then(|a| self.source_place(a, ctx));
                    }
                    let key = Self::ret_key(&name);
                    if self.places.contains_key(&key) {
                        return Some(key);
                    }
                }
                None
            }
            syn::Expr::MethodCall(m) => {
                let key = Self::ret_key(&m.method.to_string());
                if self.places.contains_key(&key) {
                    Some(key)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn type_of_expr(&self, expr: &syn::Expr, ctx: &Ctx) -> Option<String> {
        match expr {
            syn::Expr::Path(p) => {
                let name = p.path.segments.last()?.ident.to_string();
                self.local_types
                    .get(&Self::local_key(&ctx.fn_name, &name))
                    .or_else(|| self.local_types.get(&Self::param_key(&ctx.fn_name, &name)))
                    .cloned()
            }
            syn::Expr::MethodCall(m)
                if matches!(m.method.to_string().as_str(), "unwrap" | "expect") =>
            {
                self.type_of_expr(&m.receiver, ctx)
            }
            syn::Expr::Index(ix) => self.type_of_expr(&ix.expr, ctx),
            syn::Expr::Paren(p) => self.type_of_expr(&p.expr, ctx),
            syn::Expr::Group(g) => self.type_of_expr(&g.expr, ctx),
            _ => None,
        }
    }
}

fn encode_place(key: &str) -> syn::Ident {
    let mut out = String::from("__autosynth_place_");
    for c in key.chars() {
        match c {
            '_' => out.push_str("__"),
            ':' => out.push_str("_c"),
            '.' => out.push_str("_d"),
            c => out.push(c),
        }
    }
    syn::Ident::new(&out, proc_macro2::Span::call_site())
}

fn decode_place(name: &str) -> Option<String> {
    let rest = name.strip_prefix("__autosynth_place_")?;
    let mut out = String::new();
    let mut chars = rest.chars();
    while let Some(c) = chars.next() {
        if c == '_' {
            match chars.next() {
                Some('_') => out.push('_'),
                Some('c') => out.push(':'),
                Some('d') => out.push('.'),
                _ => return None,
            }
        } else {
            out.push(c);
        }
    }
    Some(out)
}

/// Parse a bound fact predicate string like `head < DEPTH`
/// or `free_count <= DEPTH` into a hi bound.
fn parse_bound_str(predicate: &str, params: &HashSet<String>) -> Option<BoundExpr> {
    let expr: syn::Expr = syn::parse_str(predicate).ok()?;
    if let syn::Expr::Binary(b) = &expr {
        let (bound_expr, strict) = match b.op {
            syn::BinOp::Lt(_) => (&*b.right, true),
            syn::BinOp::Le(_) => (&*b.right, false),
            syn::BinOp::Gt(_) => (&*b.left, true),
            syn::BinOp::Ge(_) => (&*b.left, false),
            _ => return None,
        };
        let bound = parse_bound(bound_expr, params)?;
        return Some(if strict { bound.add_const(-1) } else { bound });
    }
    None
}

impl Collector {
    fn register_local(&mut self, ctx: &Ctx, name: &str, span: proc_macro2::Span) {
        let key = Self::local_key(&ctx.fn_name, name);
        self.register_place(
            &key,
            format!("{}.{name}", ctx.fn_name),
            SiteKind::Local,
            self.loc(span),
        );
        let locals = self.fn_locals.entry(ctx.fn_name.clone()).or_default();
        if !locals.contains(&name.to_string()) {
            locals.push(name.to_string());
        }
    }

    fn record_assign(&mut self, target: String, rhs: syn::Expr, ctx: &Ctx, provenance: &str) {
        // Struct literal RHS: field inits assign payloads.
        if let syn::Expr::Struct(s) = &rhs {
            self.record_struct_literal(s, ctx);
        }
        // Some(e) into an Option place assigns the payload.
        // Place reads are encoded to their resolved place
        // key now, while local-type context is current:
        // `req.idx` must not re-resolve later under a
        // different binding of `req`.
        let rhs = self.rewrite_places(unwrap_some(rhs), ctx);
        let guards = ctx
            .guards
            .iter()
            .map(|(cond, truth)| (self.rewrite_places(cond.clone(), ctx), *truth))
            .collect();
        self.assigns.push(Assign {
            target,
            rhs,
            fn_name: ctx.fn_name.clone(),
            owner: ctx.owner.clone(),
            guards,
            provenance: provenance.to_string(),
        });
    }

    fn rewrite_places(&self, expr: syn::Expr, ctx: &Ctx) -> syn::Expr {
        struct Rewriter<'a> {
            collector: &'a Collector,
            ctx: Ctx,
        }
        impl VisitMut for Rewriter<'_> {
            fn visit_expr_mut(&mut self, node: &mut syn::Expr) {
                let is_place_form = matches!(
                    node,
                    syn::Expr::Field(_)
                        | syn::Expr::Index(_)
                        | syn::Expr::Path(_)
                        | syn::Expr::MethodCall(_)
                );
                if is_place_form {
                    if let Some(place) = self.collector.place_of(node, &self.ctx) {
                        let ident = encode_place(&place);
                        *node = syn::parse_quote!(#ident);
                        return;
                    }
                }
                visit_mut::visit_expr_mut(self, node);
            }
        }
        let mut expr = expr;
        let mut rewriter = Rewriter {
            collector: self,
            ctx: ctx.clone(),
        };
        rewriter.visit_expr_mut(&mut expr);
        expr
    }

    fn record_struct_literal(&mut self, s: &syn::ExprStruct, ctx: &Ctx) {
        // `PeekCursor::At { idx }`: owner is the enum, not
        // the variant segment. Pick the segment whose field
        // places exist.
        let owner = s
            .path
            .segments
            .iter()
            .map(|seg| seg.ident.to_string())
            .find(|candidate| {
                s.fields.iter().any(|f| match &f.member {
                    syn::Member::Named(id) => self
                        .places
                        .contains_key(&Self::field_key(candidate, &id.to_string())),
                    _ => false,
                })
            })
            .unwrap_or_else(|| {
                s.path
                    .segments
                    .last()
                    .map(|seg| seg.ident.to_string())
                    .unwrap_or_default()
            });
        for field in &s.fields {
            if let syn::Member::Named(id) = &field.member {
                let key = Self::field_key(&owner, &id.to_string());
                if self.places.contains_key(&key) {
                    self.walk_expr(&field.expr, ctx);
                    self.record_assign(key, field.expr.clone(), ctx, "struct-literal field init");
                } else {
                    self.walk_expr(&field.expr, ctx);
                }
            }
        }
    }

    fn walk_block(&mut self, block: &syn::Block, ctx: &Ctx) {
        for stmt in &block.stmts {
            match stmt {
                syn::Stmt::Local(local) => self.walk_local(local, ctx),
                syn::Stmt::Expr(expr, _) => self.walk_expr(expr, ctx),
                syn::Stmt::Macro(m) => self.walk_macro(&m.mac, ctx),
                syn::Stmt::Item(_) => {}
            }
        }
    }

    fn walk_local(&mut self, local: &syn::Local, ctx: &Ctx) {
        let annot_ty = match &local.pat {
            syn::Pat::Type(pt) => Some((*pt.ty).clone()),
            _ => None,
        };
        if let Some(init) = &local.init {
            self.walk_expr(&init.expr, ctx);
            if let Some((_, diverge)) = &init.diverge {
                self.walk_expr(diverge, ctx);
            }
        }
        self.bind_pat(
            &local.pat,
            local.init.as_ref().map(|i| &*i.expr),
            annot_ty.as_ref(),
            ctx,
        );
    }

    fn bind_pat(
        &mut self,
        pat: &syn::Pat,
        init: Option<&syn::Expr>,
        annot_ty: Option<&syn::Type>,
        ctx: &Ctx,
    ) {
        match pat {
            syn::Pat::Ident(pi) => {
                let name = pi.ident.to_string();
                if matches!(
                    name.as_str(),
                    "None" | "Some" | "Ok" | "Err" | "true" | "false"
                ) {
                    return;
                }
                // Local struct type from the initializer
                // (`let req = alloc_reqs[i].unwrap()`).
                if let Some(init_expr) = init {
                    let inferred = self
                        .type_of_expr(init_expr, ctx)
                        .or_else(|| match init_expr {
                            syn::Expr::Struct(s) => s
                                .path
                                .segments
                                .last()
                                .map(|seg| seg.ident.to_string())
                                .filter(|h| self.struct_params.contains_key(h)),
                            _ => None,
                        });
                    if let Some(head) = inferred {
                        self.local_types
                            .insert(Self::local_key(&ctx.fn_name, &name), head);
                        return;
                    }
                }
                let plain_annot = annot_ty
                    .and_then(|t| type_head(t))
                    .is_some_and(|h| is_plain_int(&h));
                let struct_annot = annot_ty
                    .and_then(|t| type_head(t))
                    .filter(|h| self.struct_params.contains_key(h));
                if let Some(head) = struct_annot {
                    self.local_types
                        .insert(Self::local_key(&ctx.fn_name, &name), head);
                    return;
                }
                // Array local: track element type/length.
                if let Some(syn::Type::Array(a)) = annot_ty {
                    if let Some(head) = type_head(&a.elem) {
                        if self.struct_params.contains_key(&head) {
                            self.local_types
                                .insert(Self::local_key(&ctx.fn_name, &name), head);
                        }
                    }
                    if let Some(len) = parse_bound(&a.len, &self.param_names) {
                        self.field_len
                            .insert((ctx.fn_name.clone(), name.clone()), len);
                    }
                    return;
                }
                if let Some(syn::Expr::Repeat(r)) = init {
                    if let Some(len) = parse_bound(&r.len, &self.param_names) {
                        self.field_len
                            .insert((ctx.fn_name.clone(), name.clone()), len);
                    }
                    // [None; MAX] of request payloads: element
                    // type unknown syntactically; assignments
                    // `arr[i] = Some(req)` teach it below.
                    return;
                }
                let bool_init = init.is_some_and(|e| self.expr_is_bool(e));
                if bool_init && !plain_annot {
                    return;
                }
                let tracked_init = init.is_some_and(|e| self.expr_is_tracked(e, ctx));
                if plain_annot || tracked_init {
                    self.register_local(ctx, &name, pi.ident.span());
                    if plain_annot {
                        let key = Self::local_key(&ctx.fn_name, &name);
                        self.annotated_locals.insert(key.clone());
                        if annot_ty
                            .and_then(|t| type_head(t))
                            .is_some_and(|h| is_signed(&h))
                        {
                            self.signed_locals.insert(key);
                        }
                    }
                    if let Some(e) = init {
                        let key = Self::local_key(&ctx.fn_name, &name);
                        self.record_assign(key, e.clone(), ctx, "let binding");
                    }
                }
            }
            syn::Pat::Type(pt) => self.bind_pat(&pt.pat, init, Some(&pt.ty), ctx),
            syn::Pat::TupleStruct(ts) => {
                // Some(c) / Ok(c): payload binding.
                for p in &ts.elems {
                    self.bind_pat(p, init, None, ctx);
                }
            }
            syn::Pat::Struct(ps) => {
                let owner = ps
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                for fp in &ps.fields {
                    if let syn::Member::Named(id) = &fp.member {
                        let field = id.to_string();
                        // Binding reads the variant/field payload.
                        if let syn::Pat::Ident(pi) = &*fp.pat {
                            let name = pi.ident.to_string();
                            let key = Self::field_key(&owner, &field);
                            if self.places.contains_key(&key) {
                                self.register_local(ctx, &name, pi.ident.span());
                                let rhs: syn::Expr = syn::parse_quote!(#pi);
                                let _ = rhs;
                                // Direct place-to-place assign via
                                // a synthetic field read is not
                                // spellable; record with the
                                // scrutinee init when present,
                                // else a place marker expr.
                                let local_key = Self::local_key(&ctx.fn_name, &name);
                                let encoded = encode_place(&key);
                                self.record_assign(
                                    local_key,
                                    syn::parse_quote!(#encoded),
                                    ctx,
                                    &format!("pattern binding from {owner}.{field}"),
                                );
                                let _ = init;
                                // The rhs above is the scrutinee;
                                // eval of a variant scrutinee
                                // yields the payload interval via
                                // place resolution when it is a
                                // field read. When it is not, the
                                // constraint below still bounds it.
                                if let Some(c) =
                                    self.constraints.iter().find(|c| c.place == key).cloned()
                                {
                                    self.constraints.push(Constraint {
                                        place: Self::local_key(&ctx.fn_name, &name),
                                        hi: c.hi,
                                        source: c.source,
                                        provenance: c.provenance,
                                    });
                                }
                            }
                        } else {
                            self.bind_pat(&fp.pat, init, None, ctx);
                        }
                    }
                }
            }
            syn::Pat::Tuple(t) => {
                for p in &t.elems {
                    self.bind_pat(p, init, None, ctx);
                }
            }
            syn::Pat::Or(o) => {
                for p in &o.cases {
                    self.bind_pat(p, init, None, ctx);
                }
            }
            _ => {}
        }
    }

    fn expr_is_bool(&self, expr: &syn::Expr) -> bool {
        match expr {
            syn::Expr::Lit(l) => matches!(l.lit, syn::Lit::Bool(_)),
            syn::Expr::Binary(b) => matches!(
                b.op,
                syn::BinOp::Eq(_)
                    | syn::BinOp::Ne(_)
                    | syn::BinOp::Lt(_)
                    | syn::BinOp::Le(_)
                    | syn::BinOp::Gt(_)
                    | syn::BinOp::Ge(_)
                    | syn::BinOp::And(_)
                    | syn::BinOp::Or(_)
            ),
            syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Not(_)) => self.expr_is_bool(&u.expr),
            syn::Expr::MethodCall(m) => {
                matches!(
                    m.method.to_string().as_str(),
                    "is_some" | "is_none" | "is_ok" | "is_err" | "contains" | "is_empty"
                ) || self
                    .fns
                    .iter()
                    .any(|f| f.name == m.method.to_string() && f.return_bool)
            }
            syn::Expr::Call(c) => {
                if let syn::Expr::Path(p) = &*c.func {
                    let name = p.path.segments.last().unwrap().ident.to_string();
                    return self.fns.iter().any(|f| f.name == name && f.return_bool);
                }
                false
            }
            syn::Expr::If(i) => {
                self.block_tail_is_bool(&i.then_branch)
                    && i.else_branch
                        .as_ref()
                        .is_some_and(|(_, e)| self.expr_is_bool(e))
            }
            syn::Expr::Match(m) => {
                !m.arms.is_empty() && m.arms.iter().all(|a| self.expr_is_bool(&a.body))
            }
            syn::Expr::Block(b) => self.block_tail_is_bool(&b.block),
            syn::Expr::Paren(p) => self.expr_is_bool(&p.expr),
            syn::Expr::Group(g) => self.expr_is_bool(&g.expr),
            _ => false,
        }
    }

    fn block_tail_is_bool(&self, block: &syn::Block) -> bool {
        matches!(block.stmts.last(), Some(syn::Stmt::Expr(e, None)) if self.expr_is_bool(e))
    }

    fn expr_is_tracked(&self, expr: &syn::Expr, ctx: &Ctx) -> bool {
        match expr {
            syn::Expr::Lit(l) => matches!(l.lit, syn::Lit::Int(_)),
            syn::Expr::Path(p) => {
                let name = p.path.segments.last().unwrap().ident.to_string();
                self.place_of(expr, ctx).is_some() || self.param_names.contains(&name)
            }
            syn::Expr::Field(_) | syn::Expr::Index(_) => self.place_of(expr, ctx).is_some(),
            syn::Expr::Binary(b) => {
                self.expr_is_tracked(&b.left, ctx) || self.expr_is_tracked(&b.right, ctx)
            }
            syn::Expr::MethodCall(m) => {
                matches!(
                    m.method.to_string().as_str(),
                    "unwrap" | "expect" | "len" | "min" | "max" | "clamp"
                ) || self.expr_is_tracked(&m.receiver, ctx)
                    || self.fns.iter().any(|f| f.name == m.method.to_string())
            }
            syn::Expr::Call(c) => {
                // Summary return or Some(..).
                if let syn::Expr::Path(p) = &*c.func {
                    let name = p.path.segments.last().unwrap().ident.to_string();
                    if name == "Some" || name == "Ok" {
                        return c.args.first().is_some_and(|a| self.expr_is_tracked(a, ctx));
                    }
                    return self.fns.iter().any(|f| f.name == name);
                }
                false
            }
            syn::Expr::Paren(p) => self.expr_is_tracked(&p.expr, ctx),
            syn::Expr::Group(g) => self.expr_is_tracked(&g.expr, ctx),
            syn::Expr::Cast(c) => self.expr_is_tracked(&c.expr, ctx),
            syn::Expr::If(_) | syn::Expr::Match(_) | syn::Expr::Block(_) => true,
            syn::Expr::Try(t) => self.expr_is_tracked(&t.expr, ctx),
            _ => false,
        }
    }

    fn walk_macro(&mut self, mac: &syn::Macro, ctx: &Ctx) {
        let name = mac
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        if matches!(name.as_str(), "assert" | "debug_assert") {
            use syn::parse::Parser;
            if let Ok(exprs) =
                syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated
                    .parse2(mac.tokens.clone())
            {
                if let Some(first) = exprs.into_iter().next() {
                    let label = if ctx.fn_name == "construct" {
                        "construct assert"
                    } else {
                        "assert"
                    };
                    self.harvest_predicate(&first, ctx, BoundSource::Assert, label);
                    self.walk_expr(&first, ctx);
                }
            }
        }
    }

    fn walk_expr(&mut self, expr: &syn::Expr, ctx: &Ctx) {
        match expr {
            syn::Expr::Assign(a) => {
                self.walk_expr(&a.right, ctx);
                // arr[i] = Some(req): learn element type.
                if let syn::Expr::Index(ix) = &*a.left {
                    if let (syn::Expr::Path(p), Some(ty)) = (
                        &*ix.expr,
                        self.type_of_expr(&unwrap_some((*a.right).clone()), ctx),
                    ) {
                        let arr = p.path.segments.last().unwrap().ident.to_string();
                        self.local_types
                            .insert(Self::local_key(&ctx.fn_name, &arr), ty);
                    }
                }
                self.walk_index_constraints(&a.left, ctx);
                if let Some(target) = self.place_of(&a.left, ctx) {
                    if target.starts_with("local:") {
                        self.local_other_writes.insert(target.clone());
                    }
                    self.record_assign(target, (*a.right).clone(), ctx, "assignment");
                }
            }
            syn::Expr::Binary(b) if is_compound_assign(b.op) => {
                self.walk_expr(&b.right, ctx);
                self.walk_index_constraints(&b.left, ctx);
                if let Some(target) = self.place_of(&b.left, ctx) {
                    if target.starts_with("local:") {
                        self.local_increment_writes.insert(target.clone());
                    }
                    let base_op = compound_base_op(b.op);
                    let rhs: syn::Expr = syn::Expr::Binary(syn::ExprBinary {
                        attrs: Vec::new(),
                        left: b.left.clone(),
                        op: base_op,
                        right: b.right.clone(),
                    });
                    self.record_assign(target, rhs, ctx, "compound assignment");
                }
            }
            syn::Expr::Binary(b) => {
                self.walk_expr(&b.left, ctx);
                self.walk_expr(&b.right, ctx);
            }
            syn::Expr::Index(ix) => {
                self.walk_index_constraints(expr, ctx);
                self.walk_expr(&ix.expr, ctx);
                self.walk_expr(&ix.index, ctx);
            }
            syn::Expr::If(i) => {
                self.walk_expr(&i.cond, ctx);
                let mut then_ctx = ctx.clone();
                then_ctx.guards.push(((*i.cond).clone(), true));
                self.walk_block(&i.then_branch, &then_ctx);
                if let Some((_, else_expr)) = &i.else_branch {
                    let mut else_ctx = ctx.clone();
                    else_ctx.guards.push(((*i.cond).clone(), false));
                    self.walk_expr(else_expr, &else_ctx);
                }
            }
            syn::Expr::Match(m) => {
                self.walk_expr(&m.expr, ctx);
                for arm in &m.arms {
                    let mut arm_ctx = ctx.clone();
                    if let Some((_, guard)) = &arm.guard {
                        self.walk_expr(guard, ctx);
                        arm_ctx.guards.push(((**guard).clone(), true));
                    }
                    self.bind_pat(&arm.pat, Some(&m.expr), None, &arm_ctx);
                    self.walk_expr(&arm.body, &arm_ctx);
                }
            }
            syn::Expr::While(w) => {
                self.walk_expr(&w.cond, ctx);
                self.record_counting_loop(&w.body, Some(&w.cond), None, ctx);
                let mut body_ctx = ctx.clone();
                body_ctx.guards.push(((*w.cond).clone(), true));
                self.walk_block(&w.body, &body_ctx);
            }
            syn::Expr::ForLoop(f) => {
                self.walk_expr(&f.expr, ctx);
                let iter_bound = self.iteration_bound(&f.expr, ctx);
                self.record_counting_loop(&f.body, None, iter_bound.clone(), ctx);
                // Range binding: for i in 0..B.
                if let syn::Expr::Range(_r) = &*f.expr {
                    if let syn::Pat::Ident(pi) = &*f.pat {
                        let name = pi.ident.to_string();
                        self.register_local(ctx, &name, pi.ident.span());
                        if let Some(hi) = iter_bound {
                            self.constraints.push(Constraint {
                                place: Self::local_key(&ctx.fn_name, &name),
                                hi: hi.add_const(-1),
                                source: BoundSource::Assert,
                                provenance: "for-range bound".into(),
                            });
                            self.assigns.push(Assign {
                                target: Self::local_key(&ctx.fn_name, &name),
                                rhs: syn::parse_quote!(0),
                                fn_name: ctx.fn_name.clone(),
                                owner: ctx.owner.clone(),
                                guards: ctx.guards.clone(),
                                provenance: "for-range binding".into(),
                            });
                        }
                    }
                } else if let syn::Pat::Ident(pi) = &*f.pat {
                    // for req in batch.as_slice()/drain()
                    if let Some(req_ty) = self.batch_payload_type(&f.expr, ctx) {
                        self.local_types
                            .insert(Self::local_key(&ctx.fn_name, &pi.ident.to_string()), req_ty);
                    }
                }
                self.walk_block(&f.body, ctx);
            }
            syn::Expr::Block(b) => self.walk_block(&b.block, ctx),
            syn::Expr::Return(r) => {
                if let Some(e) = &r.expr {
                    self.walk_expr(e, ctx);
                    let target = Self::ret_key(&ctx.fn_name);
                    if self.places.contains_key(&target) {
                        self.record_assign(target, (**e).clone(), ctx, "return");
                    }
                }
            }
            syn::Expr::Call(c) => {
                if let syn::Expr::Path(p) = &*c.func {
                    let callee = p.path.segments.last().unwrap().ident.to_string();
                    let arg_places = c.args.iter().map(|a| self.place_of(a, ctx)).collect();
                    self.calls.push((callee, arg_places));
                }
                for arg in &c.args {
                    if let syn::Expr::Struct(s) = arg {
                        self.record_struct_literal(s, ctx);
                    } else {
                        self.walk_expr(arg, ctx);
                    }
                }
                self.walk_expr(&c.func, ctx);
            }
            syn::Expr::MethodCall(m) => {
                let arg_places = m.args.iter().map(|a| self.place_of(a, ctx)).collect();
                self.calls.push((m.method.to_string(), arg_places));
                self.walk_expr(&m.receiver, ctx);
                for arg in &m.args {
                    if let syn::Expr::Struct(s) = arg {
                        self.record_struct_literal(s, ctx);
                    } else {
                        self.walk_expr(arg, ctx);
                    }
                }
            }
            syn::Expr::Struct(s) => self.record_struct_literal(s, ctx),
            syn::Expr::Macro(m) => self.walk_macro(&m.mac, ctx),
            syn::Expr::Closure(c) => self.walk_expr(&c.body, ctx),
            syn::Expr::Let(l) => {
                self.walk_expr(&l.expr, ctx);
                self.bind_pat(&l.pat, Some(&l.expr), None, ctx);
            }
            _ => {
                // Generic recursion for the remaining forms.
                struct Walker<'a> {
                    collector: &'a mut Collector,
                    ctx: Ctx,
                }
                impl<'ast> Visit<'ast> for Walker<'_> {
                    fn visit_expr(&mut self, node: &'ast syn::Expr) {
                        // Only descend one level generically;
                        // nested assigns are handled by the
                        // main walker when reached as children
                        // of known forms. To avoid missing
                        // assigns in exotic positions, route
                        // assign/index/macro nodes back.
                        match node {
                            syn::Expr::Assign(_)
                            | syn::Expr::Index(_)
                            | syn::Expr::Macro(_)
                            | syn::Expr::If(_)
                            | syn::Expr::Match(_)
                            | syn::Expr::While(_)
                            | syn::Expr::ForLoop(_)
                            | syn::Expr::Return(_) => {
                                self.collector.walk_expr(node, &self.ctx.clone());
                            }
                            _ => visit::visit_expr(self, node),
                        }
                    }
                }
                let mut walker = Walker {
                    collector: self,
                    ctx: ctx.clone(),
                };
                // Visit children, not the node itself.
                match expr {
                    syn::Expr::Unary(u) => walker.visit_expr(&u.expr),
                    syn::Expr::Paren(p) => walker.visit_expr(&p.expr),
                    syn::Expr::Group(g) => walker.visit_expr(&g.expr),
                    syn::Expr::Reference(r) => walker.visit_expr(&r.expr),
                    syn::Expr::Cast(c) => walker.visit_expr(&c.expr),
                    syn::Expr::Try(t) => walker.visit_expr(&t.expr),
                    syn::Expr::Field(f) => walker.visit_expr(&f.base),
                    syn::Expr::Tuple(t) => {
                        for e in &t.elems {
                            walker.visit_expr(e);
                        }
                    }
                    syn::Expr::Array(a) => {
                        for e in &a.elems {
                            walker.visit_expr(e);
                        }
                    }
                    syn::Expr::Repeat(r) => walker.visit_expr(&r.expr),
                    _ => {}
                }
            }
        }
    }

    fn walk_index_constraints(&mut self, expr: &syn::Expr, ctx: &Ctx) {
        if let syn::Expr::Index(ix) = expr {
            if let Some(len) = self.base_len(&ix.expr, ctx) {
                if let Some(place) = self.place_of(&ix.index, ctx) {
                    let provenance = format!(
                        "index into length-{len} storage (out-of-range faults in the original)"
                    );
                    self.constraints.push(Constraint {
                        place: place.clone(),
                        hi: len.add_const(-1),
                        source: BoundSource::Index,
                        provenance: provenance.clone(),
                    });
                    // `let tid = req.tid; head[tid]`: the
                    // obligation belongs to the source field
                    // as well, resolved now while the local
                    // binding context is current.
                    if place.starts_with("local:") {
                        let sources: Vec<String> = self
                            .assigns
                            .iter()
                            .filter(|a| a.target == place)
                            .filter_map(|a| {
                                let actx = Ctx {
                                    fn_name: a.fn_name.clone(),
                                    owner: a.owner.clone(),
                                    guards: Vec::new(),
                                };
                                self.place_of(&a.rhs, &actx)
                            })
                            .filter(|src| src.starts_with("field:") || src.starts_with("param:"))
                            .collect();
                        for src in sources {
                            self.constraints.push(Constraint {
                                place: src,
                                hi: len.add_const(-1),
                                source: BoundSource::Index,
                                provenance: provenance.clone(),
                            });
                        }
                    }
                }
            }
            self.walk_index_constraints(&ix.expr, ctx);
        }
    }

    fn base_len(&self, base: &syn::Expr, ctx: &Ctx) -> Option<BoundExpr> {
        match base {
            syn::Expr::Field(f) => {
                if let syn::Member::Named(id) = &f.member {
                    if let syn::Expr::Path(p) = &*f.base {
                        if p.path.is_ident("self") {
                            let owner = ctx.owner.as_ref()?;
                            return self
                                .field_len
                                .get(&(owner.clone(), id.to_string()))
                                .cloned();
                        }
                    }
                }
                None
            }
            syn::Expr::Path(p) => {
                let name = p.path.segments.last()?.ident.to_string();
                self.field_len.get(&(ctx.fn_name.clone(), name)).cloned()
            }
            syn::Expr::Paren(p) => self.base_len(&p.expr, ctx),
            _ => None,
        }
    }

    fn batch_payload_type(&self, expr: &syn::Expr, ctx: &Ctx) -> Option<String> {
        // self.<batch>.as_slice() / .drain()
        if let syn::Expr::MethodCall(m) = expr {
            if let syn::Expr::Field(f) = &*m.receiver {
                if let syn::Member::Named(id) = &f.member {
                    let owner = ctx.owner.as_ref()?;
                    for field in &self.fields {
                        if &field.owner == owner && field.name == id.to_string() {
                            if let Shape::Batch(req, _) = &field.shape {
                                return req.clone();
                            }
                        }
                    }
                    // Batch fields are not narrowing sites, so
                    // they may not be in `fields`; fall back
                    // to the field_len table + name heuristic
                    // is not sound — return None.
                }
            }
        }
        None
    }

    fn iteration_bound(&self, expr: &syn::Expr, ctx: &Ctx) -> Option<BoundExpr> {
        match expr {
            syn::Expr::Range(r) => r
                .end
                .as_ref()
                .and_then(|e| parse_bound(e, &self.param_names)),
            syn::Expr::MethodCall(m) => {
                // batch.as_slice()/drain(): capacity bound.
                if let syn::Expr::Field(f) = &*m.receiver {
                    if let syn::Member::Named(id) = &f.member {
                        let owner = ctx.owner.as_ref()?;
                        return self
                            .field_len
                            .get(&(owner.clone(), id.to_string()))
                            .cloned();
                    }
                }
                None
            }
            _ => None,
        }
    }

    /// Counting-loop rule: a local initialized to 0 and
    /// incremented by exactly 1 at exactly one site inside a
    /// loop with a proven iteration bound `B` (while-guard
    /// counter `< B`, for-range, batch capacity) satisfies
    /// `local <= B`. Validated against all writes later.
    fn record_counting_loop(
        &mut self,
        body: &syn::Block,
        while_cond: Option<&syn::Expr>,
        iter_bound: Option<BoundExpr>,
        ctx: &Ctx,
    ) {
        let bound = match (while_cond, iter_bound) {
            (_, Some(b)) => Some(CountingBound::Expr(b)),
            (Some(cond), None) => {
                // counter + off < B (or <= B): final counter
                // <= B - off (resp. B - off + 1).
                if let syn::Expr::Binary(b) = cond {
                    let strict = matches!(b.op, syn::BinOp::Lt(_));
                    if strict || matches!(b.op, syn::BinOp::Le(_)) {
                        let off = self.place_affine(&b.left, ctx).map(|(_, o)| o).unwrap_or(0);
                        let adjust = if strict { -off } else { 1 - off };
                        if let Some(bound) = parse_bound(&b.right, &self.param_names) {
                            Some(CountingBound::Expr(bound.add_const(adjust)))
                        } else {
                            self.place_of(&b.right, ctx)
                                .map(|place| CountingBound::Place(place, adjust))
                        }
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            _ => None,
        };
        let Some(bound) = bound else { return };
        let mut increments: HashMap<String, usize> = HashMap::new();
        count_increments_block(body, &mut increments);
        for (name, count) in increments {
            if count == 1 {
                let key = Self::local_key(&ctx.fn_name, &name);
                if self.places.contains_key(&key) {
                    let bound_text = match &bound {
                        CountingBound::Expr(b) => format!("{b}"),
                        CountingBound::Place(place, _) => place.clone(),
                    };
                    self.counting_bounds.push((
                        key,
                        bound.clone(),
                        format!(
                            "counting loop (init 0, +1 per iteration, <= {bound_text} iterations)"
                        ),
                    ));
                }
            }
        }
    }
}

fn is_compound_assign(op: syn::BinOp) -> bool {
    matches!(
        op,
        syn::BinOp::AddAssign(_)
            | syn::BinOp::SubAssign(_)
            | syn::BinOp::MulAssign(_)
            | syn::BinOp::DivAssign(_)
            | syn::BinOp::RemAssign(_)
            | syn::BinOp::BitAndAssign(_)
            | syn::BinOp::BitOrAssign(_)
            | syn::BinOp::BitXorAssign(_)
            | syn::BinOp::ShlAssign(_)
            | syn::BinOp::ShrAssign(_)
    )
}

fn compound_base_op(op: syn::BinOp) -> syn::BinOp {
    match op {
        syn::BinOp::AddAssign(t) => syn::BinOp::Add(syn::token::Plus(t.spans[0])),
        syn::BinOp::SubAssign(t) => syn::BinOp::Sub(syn::token::Minus(t.spans[0])),
        syn::BinOp::MulAssign(t) => syn::BinOp::Mul(syn::token::Star(t.spans[0])),
        syn::BinOp::DivAssign(t) => syn::BinOp::Div(syn::token::Slash(t.spans[0])),
        syn::BinOp::RemAssign(t) => syn::BinOp::Rem(syn::token::Percent(t.spans[0])),
        syn::BinOp::BitAndAssign(t) => syn::BinOp::BitAnd(syn::token::And(t.spans[0])),
        syn::BinOp::BitOrAssign(t) => syn::BinOp::BitOr(syn::token::Or(t.spans[0])),
        syn::BinOp::BitXorAssign(t) => syn::BinOp::BitXor(syn::token::Caret(t.spans[0])),
        syn::BinOp::ShlAssign(t) => syn::BinOp::Shl(syn::token::Shl([t.spans[0], t.spans[1]])),
        syn::BinOp::ShrAssign(t) => syn::BinOp::Shr(syn::token::Shr([t.spans[0], t.spans[1]])),
        other => other,
    }
}

fn unwrap_some(expr: syn::Expr) -> syn::Expr {
    if let syn::Expr::Call(c) = &expr {
        if let syn::Expr::Path(p) = &*c.func {
            let name = p.path.segments.last().unwrap().ident.to_string();
            if (name == "Some" || name == "Ok") && c.args.len() == 1 {
                return c.args.first().unwrap().clone();
            }
        }
    }
    expr
}

fn count_increments_block(block: &syn::Block, out: &mut HashMap<String, usize>) {
    for stmt in &block.stmts {
        match stmt {
            syn::Stmt::Expr(e, _) => count_increments_expr(e, out),
            syn::Stmt::Local(l) => {
                if let Some(init) = &l.init {
                    count_increments_expr(&init.expr, out);
                }
            }
            _ => {}
        }
    }
}

fn count_increments_expr(expr: &syn::Expr, out: &mut HashMap<String, usize>) {
    match expr {
        syn::Expr::Binary(b) if matches!(b.op, syn::BinOp::AddAssign(_)) => {
            if let (syn::Expr::Path(p), syn::Expr::Lit(l)) = (&*b.left, &*b.right) {
                if matches!(&l.lit, syn::Lit::Int(i) if i.base10_digits() == "1") {
                    *out.entry(p.path.segments.last().unwrap().ident.to_string())
                        .or_insert(0) += 1;
                }
            }
        }
        syn::Expr::Assign(a) => {
            // x = x + 1
            if let (syn::Expr::Path(p), syn::Expr::Binary(b)) = (&*a.left, &*a.right) {
                let name = p.path.segments.last().unwrap().ident.to_string();
                if matches!(b.op, syn::BinOp::Add(_)) {
                    if let syn::Expr::Path(lp) = &*b.left {
                        if lp.path.segments.last().unwrap().ident == name {
                            *out.entry(name).or_insert(0) += 1;
                        }
                    }
                }
            }
            count_increments_expr(&a.right, out);
        }
        syn::Expr::If(i) => {
            count_increments_block(&i.then_branch, out);
            if let Some((_, e)) = &i.else_branch {
                count_increments_expr(e, out);
            }
        }
        syn::Expr::Match(m) => {
            for arm in &m.arms {
                count_increments_expr(&arm.body, out);
            }
        }
        syn::Expr::Block(b) => count_increments_block(&b.block, out),
        _ => {}
    }
}

// ---------- transfer functions ----------

type Env = HashMap<String, Interval>;

impl Collector {
    fn eval(&self, expr: &syn::Expr, ctx: &Ctx, env: &Env) -> Interval {
        match expr {
            syn::Expr::Lit(l) => match &l.lit {
                syn::Lit::Int(i) => i
                    .base10_parse::<i128>()
                    .map(Interval::exact)
                    .unwrap_or_else(|_| Interval::top()),
                syn::Lit::Bool(_) => {
                    Interval::range(BoundExpr::constant(0), BoundExpr::constant(1))
                }
                _ => Interval::top(),
            },
            syn::Expr::Path(p) => {
                let name = p.path.segments.last().unwrap().ident.to_string();
                if name == "None" {
                    return Interval::bottom();
                }
                if let Some(place) = self.place_of(expr, ctx) {
                    return env.get(&place).cloned().unwrap_or_else(Interval::top);
                }
                if self.param_names.contains(&name) {
                    // Const-generic / config parameter value.
                    return Interval::range(BoundExpr::param(&name), BoundExpr::param(&name));
                }
                Interval::top()
            }
            syn::Expr::Field(f) => {
                // Config field read: bound symbol.
                if let syn::Member::Named(id) = &f.member {
                    if self.config_fields.contains(&id.to_string()) {
                        let name = id.to_string();
                        return Interval::range(BoundExpr::param(&name), BoundExpr::param(&name));
                    }
                }
                match self.place_of(expr, ctx) {
                    Some(place) => env.get(&place).cloned().unwrap_or_else(Interval::top),
                    None => Interval::top(),
                }
            }
            syn::Expr::Index(ix) => match self.place_of(expr, ctx) {
                Some(place) => env.get(&place).cloned().unwrap_or_else(Interval::top),
                None => {
                    let _ = ix;
                    Interval::top()
                }
            },
            syn::Expr::Binary(b) => self.eval_binary(b, ctx, env),
            syn::Expr::Unary(u) => match u.op {
                syn::UnOp::Neg(_) => {
                    let v = self.eval(&u.expr, ctx, env);
                    if v.empty {
                        return v;
                    }
                    match (&v.lo, &v.hi) {
                        (lo, Some(hi)) if lo.is_const() && hi.is_const() => {
                            Interval::range(hi.mul_const(-1), lo.mul_const(-1))
                        }
                        _ => Interval::top(),
                    }
                }
                syn::UnOp::Not(_) => {
                    let v = self.eval(&u.expr, ctx, env);
                    Interval {
                        lo: BoundExpr::constant(0),
                        hi: None,
                        known_zero: v.known_one,
                        known_one: v.known_zero,
                        empty: v.empty,
                    }
                }
                syn::UnOp::Deref(_) => self.eval(&u.expr, ctx, env),
                _ => Interval::top(),
            },
            syn::Expr::Paren(p) => self.eval(&p.expr, ctx, env),
            syn::Expr::Group(g) => self.eval(&g.expr, ctx, env),
            syn::Expr::Reference(r) => self.eval(&r.expr, ctx, env),
            syn::Expr::Try(t) => self.eval(&t.expr, ctx, env),
            syn::Expr::Cast(c) => {
                let v = self.eval(&c.expr, ctx, env);
                match type_head(&c.ty).as_deref() {
                    Some("u8") => v.meet_hi(&BoundExpr::constant(0xFF)),
                    Some("u16") => v.meet_hi(&BoundExpr::constant(0xFFFF)),
                    Some("u32") => v.meet_hi(&BoundExpr::constant(0xFFFF_FFFF)),
                    Some("usize" | "u64") => v,
                    _ => Interval::top(),
                }
            }
            syn::Expr::Call(c) => {
                if let syn::Expr::Path(p) = &*c.func {
                    let name = p.path.segments.last().unwrap().ident.to_string();
                    match name.as_str() {
                        "Some" | "Ok" => {
                            return c
                                .args
                                .first()
                                .map(|a| self.eval(a, ctx, env))
                                .unwrap_or_else(Interval::top);
                        }
                        "clog2" => {
                            if let Some(arg) = c.args.first() {
                                if let Some(bound) = parse_bound(arg, &self.param_names) {
                                    if bound.terms.len() == 1 && bound.offset == 0 {
                                        let hi = BoundExpr::clog2_param(&bound.terms[0].0);
                                        return Interval::range(BoundExpr::constant(0), hi);
                                    }
                                }
                            }
                            return Interval::top();
                        }
                        "min" | "max" if c.args.len() == 2 => {
                            let a = self.eval(&c.args[0], ctx, env);
                            let b = self.eval(&c.args[1], ctx, env);
                            return if name == "min" {
                                interval_min(&a, &b)
                            } else {
                                interval_max(&a, &b)
                            };
                        }
                        _ => {
                            // Summary return bound.
                            let key = Self::ret_key(&name);
                            if self.places.contains_key(&key) {
                                return env.get(&key).cloned().unwrap_or_else(Interval::top);
                            }
                        }
                    }
                }
                Interval::top()
            }
            syn::Expr::MethodCall(m) => self.eval_method(m, ctx, env),
            syn::Expr::If(i) => {
                let then_env = self.refine_env(env, &i.cond, true, ctx);
                let then_v = self.eval_block(&i.then_branch, ctx, &then_env);
                let else_v = match &i.else_branch {
                    Some((_, e)) => {
                        let else_env = self.refine_env(env, &i.cond, false, ctx);
                        self.eval(e, ctx, &else_env)
                    }
                    None => Interval::bottom(),
                };
                then_v.join_with_lo(&else_v, &self.param_lo)
            }
            syn::Expr::Match(m) => {
                let scrut = self.eval(&m.expr, ctx, env);
                let mut out = Interval::bottom();
                for arm in &m.arms {
                    let mut arm_env = env.clone();
                    // Bind pattern locals to the scrutinee
                    // payload interval.
                    let mut bound_names = Vec::new();
                    collect_pat_idents(&arm.pat, &mut bound_names);
                    for name in bound_names {
                        arm_env.insert(Self::local_key(&ctx.fn_name, &name), scrut.clone());
                    }
                    if let Some((_, guard)) = &arm.guard {
                        arm_env = self.refine_env(&arm_env, guard, true, ctx);
                    }
                    out = out.join_with_lo(&self.eval(&arm.body, ctx, &arm_env), &self.param_lo);
                }
                out
            }
            syn::Expr::Block(b) => self.eval_block(&b.block, ctx, env),
            syn::Expr::Macro(m) => {
                let name = m
                    .mac
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                match name.as_str() {
                    "panic" | "unreachable" | "todo" | "unimplemented" => Interval::bottom(),
                    _ => Interval::top(),
                }
            }
            syn::Expr::Let(l) => self.eval(&l.expr, ctx, env),
            _ => Interval::top(),
        }
    }

    fn eval_block(&self, block: &syn::Block, ctx: &Ctx, env: &Env) -> Interval {
        let mut env = env.clone();
        let mut tail = Interval::bottom();
        for stmt in &block.stmts {
            match stmt {
                syn::Stmt::Local(local) => {
                    if let Some(init) = &local.init {
                        let v = self.eval(&init.expr, ctx, &env);
                        let mut names = Vec::new();
                        collect_pat_idents(&local.pat, &mut names);
                        for name in names {
                            env.insert(Self::local_key(&ctx.fn_name, &name), v.clone());
                        }
                    }
                }
                syn::Stmt::Expr(e, semi) => {
                    if let syn::Expr::Assign(a) = e {
                        let v = self.eval(&a.right, ctx, &env);
                        if let Some(place) = self.place_of(&a.left, ctx) {
                            env.insert(place, v);
                        }
                        tail = Interval::bottom();
                    } else if semi.is_none() {
                        tail = self.eval(e, ctx, &env);
                    } else {
                        tail = Interval::bottom();
                    }
                }
                _ => {}
            }
        }
        tail
    }

    fn eval_binary(&self, b: &syn::ExprBinary, ctx: &Ctx, env: &Env) -> Interval {
        // Comparisons / logic: boolean interval.
        if matches!(
            b.op,
            syn::BinOp::Eq(_)
                | syn::BinOp::Ne(_)
                | syn::BinOp::Lt(_)
                | syn::BinOp::Le(_)
                | syn::BinOp::Gt(_)
                | syn::BinOp::Ge(_)
                | syn::BinOp::And(_)
                | syn::BinOp::Or(_)
        ) {
            return Interval::range(BoundExpr::constant(0), BoundExpr::constant(1));
        }
        let l = self.eval(&b.left, ctx, env);
        let r = self.eval(&b.right, ctx, env);
        if l.empty || r.empty {
            return Interval::bottom();
        }
        // Overflow pin: plain-int arithmetic faults on
        // overflow, so surviving results are exact interval
        // arithmetic — no wraparound case. A hi beyond
        // u64::MAX simply fails to narrow (width >= 64).
        match b.op {
            syn::BinOp::Add(_) => {
                let lo = l.lo.add(&r.lo).unwrap_or(BoundExpr::constant(0));
                let hi = match (&l.hi, &r.hi) {
                    (Some(a), Some(b2)) => a.add(b2),
                    _ => None,
                };
                Interval {
                    lo,
                    hi,
                    known_zero: 0,
                    known_one: 0,
                    empty: false,
                }
            }
            syn::BinOp::Sub(_) => {
                // Plain-unsigned subtraction faults below
                // zero, so surviving results have lo >= 0
                // when the lhs is non-negative.
                let lo = if l.lo.provably_nonneg() {
                    BoundExpr::constant(0)
                } else {
                    match &r.hi {
                        Some(rh) => l.lo.sub(rh).unwrap_or(BoundExpr::constant(i128::MIN / 4)),
                        None => BoundExpr::constant(i128::MIN / 4),
                    }
                };
                let hi = l.hi.as_ref().and_then(|lh| lh.sub(&r.lo));
                Interval {
                    lo,
                    hi,
                    known_zero: 0,
                    known_one: 0,
                    empty: false,
                }
            }
            syn::BinOp::Mul(_) => {
                if r.lo.is_const()
                    && r.hi.as_ref().is_some_and(|h| h.is_const())
                    && r.lo.offset == r.hi.as_ref().unwrap().offset
                {
                    let k = r.lo.offset;
                    return Interval {
                        lo: l.lo.mul_const(k),
                        hi: l.hi.as_ref().map(|h| h.mul_const(k)),
                        known_zero: if k == 0 { u64::MAX } else { 0 },
                        known_one: 0,
                        empty: false,
                    };
                }
                if l.lo.is_const()
                    && l.hi.as_ref().is_some_and(|h| h.is_const())
                    && l.lo.offset == l.hi.as_ref().unwrap().offset
                {
                    let k = l.lo.offset;
                    return Interval {
                        lo: r.lo.mul_const(k),
                        hi: r.hi.as_ref().map(|h| h.mul_const(k)),
                        known_zero: if k == 0 { u64::MAX } else { 0 },
                        known_one: 0,
                        empty: false,
                    };
                }
                Interval::top()
            }
            syn::BinOp::Div(_) => {
                if r.lo.is_const() && r.lo.offset > 0 {
                    let k = r.lo.offset;
                    Interval {
                        lo: BoundExpr::constant(0),
                        hi: l.hi.as_ref().and_then(|h| {
                            if h.is_const() {
                                Some(BoundExpr::constant(h.offset / k))
                            } else if k == 1 {
                                Some(h.clone())
                            } else {
                                None
                            }
                        }),
                        known_zero: 0,
                        known_one: 0,
                        empty: false,
                    }
                } else {
                    Interval::top()
                }
            }
            syn::BinOp::Rem(_) => {
                // x % C <= C - 1; x % PARAM <= PARAM - 1.
                let bound = parse_bound(&b.right, &self.param_names).or_else(|| r.hi.clone());
                match bound {
                    Some(bound) => {
                        let mut out = Interval::at_most(bound.add_const(-1));
                        if bound.is_const() && bound.offset > 0 {
                            let c = bound.offset as u64;
                            if c.is_power_of_two() {
                                out.known_zero = !(c - 1);
                            }
                        }
                        if let Some(lh) = &l.hi {
                            if let Some(m) = lh.min_bound(&out.hi.clone().unwrap()) {
                                out.hi = Some(m);
                            }
                        }
                        out
                    }
                    None => Interval::top(),
                }
            }
            syn::BinOp::BitAnd(_) => {
                // x & mask: known-zero bits + hi <= mask.
                let mask = const_u64(&b.right).or_else(|| const_u64(&b.left));
                match mask {
                    Some(mask) => {
                        let mut out = l.clone();
                        if const_u64(&b.left).is_some() {
                            out = r.clone();
                        }
                        out.known_zero |= !mask;
                        out = out.meet_hi(&BoundExpr::constant(mask as i128));
                        out.lo = BoundExpr::constant(0);
                        out
                    }
                    None => Interval {
                        lo: BoundExpr::constant(0),
                        hi: match (&l.hi, &r.hi) {
                            (Some(a), Some(b2)) => a.min_bound(b2).or_else(|| Some(a.clone())),
                            (Some(a), None) => Some(a.clone()),
                            (None, Some(b2)) => Some(b2.clone()),
                            _ => None,
                        },
                        known_zero: l.known_zero | r.known_zero,
                        known_one: l.known_one & r.known_one,
                        empty: false,
                    },
                }
            }
            syn::BinOp::BitOr(_) => Interval {
                lo: BoundExpr::constant(0),
                hi: match (&l.hi, &r.hi) {
                    (Some(a), Some(b2)) if a.is_const() && b2.is_const() => {
                        Some(BoundExpr::constant(a.offset | b2.offset))
                    }
                    _ => None,
                },
                known_zero: l.known_zero & r.known_zero,
                known_one: l.known_one | r.known_one,
                empty: false,
            },
            syn::BinOp::BitXor(_) => Interval {
                lo: BoundExpr::constant(0),
                hi: None,
                known_zero: l.known_zero & r.known_zero & !(l.known_one | r.known_one),
                known_one: 0,
                empty: false,
            },
            syn::BinOp::Shl(_) => {
                if let Some(k) = const_u64(&b.right) {
                    if k < 64 {
                        return Interval {
                            lo: l.lo.mul_const(1i128 << k),
                            hi: l.hi.as_ref().map(|h| h.mul_const(1i128 << k)),
                            known_zero: (l.known_zero << k) | ((1u64 << k) - 1),
                            known_one: l.known_one << k,
                            empty: false,
                        };
                    }
                }
                Interval::top()
            }
            syn::BinOp::Shr(_) => {
                if let Some(k) = const_u64(&b.right) {
                    if k < 64 {
                        return Interval {
                            lo: BoundExpr::constant(0),
                            hi: l.hi.as_ref().and_then(|h| {
                                if h.is_const() {
                                    Some(BoundExpr::constant(h.offset >> k))
                                } else {
                                    None
                                }
                            }),
                            known_zero: (l.known_zero >> k) | (u64::MAX << (64 - k)),
                            known_one: l.known_one >> k,
                            empty: false,
                        };
                    }
                }
                Interval::top()
            }
            _ => Interval::top(),
        }
    }

    fn eval_method(&self, m: &syn::ExprMethodCall, ctx: &Ctx, env: &Env) -> Interval {
        let method = m.method.to_string();
        match method.as_str() {
            "unwrap" | "expect" | "take" => self.eval(&m.receiver, ctx, env),
            "is_some" | "is_none" | "is_ok" | "is_err" => {
                Interval::range(BoundExpr::constant(0), BoundExpr::constant(1))
            }
            "len" => {
                if let Some(len) = self.base_len(&m.receiver, ctx) {
                    // Batch occupancy <= capacity; array len
                    // is exact but <= is the sound join form.
                    return Interval::at_most(len);
                }
                Interval::top()
            }
            "min" | "max" if m.args.len() == 1 => {
                let a = self.eval(&m.receiver, ctx, env);
                let b = self.eval(&m.args[0], ctx, env);
                if method == "min" {
                    interval_min(&a, &b)
                } else {
                    interval_max(&a, &b)
                }
            }
            "clamp" if m.args.len() == 2 => {
                let a = self.eval(&m.receiver, ctx, env);
                let hi = self.eval(&m.args[1], ctx, env);
                interval_min(&a, &hi)
            }
            "saturating_add" if m.args.len() == 1 => {
                let a = self.eval(&m.receiver, ctx, env);
                let b = self.eval(&m.args[0], ctx, env);
                Interval {
                    lo: a.lo.add(&b.lo).unwrap_or(BoundExpr::constant(0)),
                    hi: match (&a.hi, &b.hi) {
                        (Some(x), Some(y)) => x.add(y),
                        _ => None,
                    },
                    known_zero: 0,
                    known_one: 0,
                    empty: false,
                }
            }
            "saturating_sub" if m.args.len() == 1 => {
                let a = self.eval(&m.receiver, ctx, env);
                Interval {
                    lo: BoundExpr::constant(0),
                    hi: a.hi.clone(),
                    known_zero: 0,
                    known_one: 0,
                    empty: a.empty,
                }
            }
            "wrapping_add" | "wrapping_sub" | "wrapping_mul" => {
                // Already-wrapping datapath: no interval
                // proof; keep wide (named at the site).
                Interval::top()
            }
            "ilog2" => {
                let a = self.eval(&m.receiver, ctx, env);
                match &a.hi {
                    Some(h) if h.is_const() => Interval::at_most(BoundExpr::constant(
                        clog2_i128(h.offset + 1).saturating_sub(1).max(0),
                    )),
                    Some(h) if !h.clog2 && h.terms.len() == 1 => {
                        Interval::at_most(BoundExpr::clog2_param(&h.terms[0].0))
                    }
                    _ => Interval::at_most(BoundExpr::constant(63)),
                }
            }
            "count_ones" | "count_zeros" | "leading_zeros" | "trailing_zeros" => {
                Interval::at_most(BoundExpr::constant(64))
            }
            _ => {
                // Summary return bound by method name.
                let key = Self::ret_key(&method);
                if self.places.contains_key(&key) {
                    return env.get(&key).cloned().unwrap_or_else(Interval::top);
                }
                Interval::top()
            }
        }
    }

    /// Branch refinement: `if x < B` refines x in the arm.
    fn refine_env(&self, env: &Env, cond: &syn::Expr, truth: bool, ctx: &Ctx) -> Env {
        let mut env = env.clone();
        self.refine_into(&mut env, cond, truth, ctx);
        env
    }

    fn refine_into(&self, env: &mut Env, cond: &syn::Expr, truth: bool, ctx: &Ctx) {
        match cond {
            syn::Expr::Binary(b) if matches!(b.op, syn::BinOp::And(_)) && truth => {
                self.refine_into(env, &b.left, true, ctx);
                self.refine_into(env, &b.right, true, ctx);
            }
            syn::Expr::Binary(b) if matches!(b.op, syn::BinOp::Or(_)) && !truth => {
                self.refine_into(env, &b.left, false, ctx);
                self.refine_into(env, &b.right, false, ctx);
            }
            syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Not(_)) => {
                self.refine_into(env, &u.expr, !truth, ctx);
            }
            syn::Expr::Binary(b)
                if matches!(
                    b.op,
                    syn::BinOp::Lt(_)
                        | syn::BinOp::Le(_)
                        | syn::BinOp::Gt(_)
                        | syn::BinOp::Ge(_)
                        | syn::BinOp::Eq(_)
                ) =>
            {
                // place <op> bound, or bound <op> place.
                let (place, bound, op) = if let (Some((p, offset)), Some(bound)) = (
                    self.place_affine(&b.left, ctx),
                    parse_bound(&b.right, &self.param_names),
                ) {
                    (p, bound.add_const(-offset), b.op)
                } else if let (Some((p, offset)), Some(bound)) = (
                    self.place_affine(&b.right, ctx),
                    parse_bound(&b.left, &self.param_names),
                ) {
                    let bound = bound.add_const(-offset);
                    let flipped = match b.op {
                        syn::BinOp::Lt(t) => syn::BinOp::Gt(syn::token::Gt(t.spans)),
                        syn::BinOp::Le(t) => syn::BinOp::Ge(syn::token::Ge(t.spans)),
                        syn::BinOp::Gt(t) => syn::BinOp::Lt(syn::token::Lt(t.spans)),
                        syn::BinOp::Ge(t) => syn::BinOp::Le(syn::token::Le(t.spans)),
                        other => other,
                    };
                    (p, bound, flipped)
                } else {
                    return;
                };
                let cur = env.get(&place).cloned().unwrap_or_else(Interval::top);
                let refined = match (op, truth) {
                    (syn::BinOp::Lt(_), true) => cur.meet_hi(&bound.add_const(-1)),
                    (syn::BinOp::Le(_), true) => cur.meet_hi(&bound),
                    (syn::BinOp::Gt(_), true) => cur.meet_lo(&bound.add_const(1)),
                    (syn::BinOp::Ge(_), true) => cur.meet_lo(&bound),
                    (syn::BinOp::Eq(_), true) => cur.meet_hi(&bound).meet_lo(&bound),
                    (syn::BinOp::Lt(_), false) => cur.meet_lo(&bound),
                    (syn::BinOp::Le(_), false) => cur.meet_lo(&bound.add_const(1)),
                    (syn::BinOp::Gt(_), false) => cur.meet_hi(&bound),
                    (syn::BinOp::Ge(_), false) => cur.meet_hi(&bound.add_const(-1)),
                    _ => cur,
                };
                env.insert(place, refined);
            }
            syn::Expr::Paren(p) => self.refine_into(env, &p.expr, truth, ctx),
            _ => {}
        }
    }
}

fn interval_min(a: &Interval, b: &Interval) -> Interval {
    if a.empty {
        return a.clone();
    }
    if b.empty {
        return b.clone();
    }
    let hi = match (&a.hi, &b.hi) {
        (Some(x), Some(y)) => x.min_bound(y).or_else(|| Some(x.clone())),
        (Some(x), None) => Some(x.clone()),
        (None, Some(y)) => Some(y.clone()),
        _ => None,
    };
    Interval {
        lo: BoundExpr::constant(0),
        hi,
        known_zero: a.known_zero | b.known_zero,
        known_one: 0,
        empty: false,
    }
}

fn interval_max(a: &Interval, b: &Interval) -> Interval {
    if a.empty {
        return a.clone();
    }
    if b.empty {
        return b.clone();
    }
    let hi = match (&a.hi, &b.hi) {
        (Some(x), Some(y)) => x.join_hi(y),
        _ => None,
    };
    Interval {
        lo: a.lo.max_bound(&b.lo).unwrap_or(BoundExpr::constant(0)),
        hi,
        known_zero: a.known_zero & b.known_zero,
        known_one: 0,
        empty: false,
    }
}

fn const_u64(expr: &syn::Expr) -> Option<u64> {
    match expr {
        syn::Expr::Lit(l) => match &l.lit {
            syn::Lit::Int(i) => i.base10_parse::<u64>().ok(),
            _ => None,
        },
        syn::Expr::Paren(p) => const_u64(&p.expr),
        syn::Expr::Binary(b) if matches!(b.op, syn::BinOp::Shl(_)) => {
            let base = const_u64(&b.left)?;
            let shift = const_u64(&b.right)?;
            base.checked_shl(shift as u32)
        }
        syn::Expr::Binary(b) if matches!(b.op, syn::BinOp::Sub(_)) => {
            const_u64(&b.left)?.checked_sub(const_u64(&b.right)?)
        }
        _ => None,
    }
}

fn collect_pat_idents(pat: &syn::Pat, out: &mut Vec<String>) {
    match pat {
        syn::Pat::Ident(pi) => out.push(pi.ident.to_string()),
        syn::Pat::Type(pt) => collect_pat_idents(&pt.pat, out),
        syn::Pat::TupleStruct(ts) => {
            for p in &ts.elems {
                collect_pat_idents(p, out);
            }
        }
        syn::Pat::Struct(ps) => {
            for fp in &ps.fields {
                collect_pat_idents(&fp.pat, out);
            }
        }
        syn::Pat::Tuple(t) => {
            for p in &t.elems {
                collect_pat_idents(p, out);
            }
        }
        syn::Pat::Or(o) => {
            for p in &o.cases {
                collect_pat_idents(p, out);
            }
        }
        _ => {}
    }
}

// ---------- analysis driver ----------

/// Analyze one source file for narrowing sites. Pure
/// analysis: no rewriting (the transformer decides from
/// this). `config` supplies parameter values, bound facts,
/// saturate/formal site names.
pub fn analyze_source(
    file_name: &str,
    source: &str,
    config: &NarrowConfig,
) -> Result<NarrowAnalysis, AutoError> {
    let file = syn::parse_file(source)
        .map_err(|e| AutoError::new("ParseError", e.to_string(), Location::new(file_name, 0, 0)))?;
    Ok(analyze_file(file_name, &file, config))
}

pub(crate) fn analyze_file(
    file_name: &str,
    file: &syn::File,
    config: &NarrowConfig,
) -> NarrowAnalysis {
    let mut collector = Collector {
        file: file_name.to_string(),
        bound_facts: config.bound_facts.clone(),
        ..Collector::default()
    };
    collector.collect_file(file);
    collector.finish(config)
}

impl Collector {
    fn finish(mut self, config: &NarrowConfig) -> NarrowAnalysis {
        // Dedup identical constraints (many index sites
        // state the same obligation).
        let mut seen: HashSet<String> = HashSet::new();
        self.constraints.retain(|c| {
            seen.insert(format!(
                "{}|{}|{}|{}",
                c.place,
                c.hi,
                c.source.name(),
                c.provenance
            ))
        });
        // Drop index constraints on locals that are written
        // after the index site (counting counters): an index
        // obligation bounds the value *at the site*, not the
        // variable invariant. Params/fields keep theirs.
        let written_locals: HashSet<String> = self
            .assigns
            .iter()
            .filter(|a| a.target.starts_with("local:"))
            .map(|a| a.target.clone())
            .collect();
        let assign_counts: HashMap<String, usize> = {
            let mut counts: HashMap<String, usize> = HashMap::new();
            for a in &self.assigns {
                *counts.entry(a.target.clone()).or_insert(0) += 1;
            }
            counts
        };
        self.constraints.retain(|c| {
            !(c.source == BoundSource::Index
                && c.place.starts_with("local:")
                && (self.local_other_writes.contains(&c.place)
                    || self.local_increment_writes.contains(&c.place)
                    || assign_counts.get(&c.place).copied().unwrap_or(0) != 1))
        });
        let _ = written_locals;

        // Constraint propagation through simple assignments
        // and call arguments: a constrained field assigned
        // from a param gives the param a precondition.
        for _ in 0..4 {
            let mut added = Vec::new();
            for assign in &self.assigns {
                let ctx = Ctx {
                    fn_name: assign.fn_name.clone(),
                    owner: assign.owner.clone(),
                    guards: Vec::new(),
                };
                if let Some(src) = self.place_of(&assign.rhs, &ctx) {
                    if src != assign.target {
                        for c in self.constraints.iter().filter(|c| c.place == assign.target) {
                            if !self
                                .constraints
                                .iter()
                                .any(|x| x.place == src && x.hi == c.hi)
                            {
                                added.push(Constraint {
                                    place: src.clone(),
                                    hi: c.hi.clone(),
                                    source: c.source,
                                    provenance: format!(
                                        "{} (propagated through assignment to {})",
                                        c.provenance,
                                        self.places
                                            .get(&assign.target)
                                            .map(|(d, _, _)| d.clone())
                                            .unwrap_or_else(|| assign.target.clone())
                                    ),
                                });
                            }
                        }
                    }
                }
            }
            // Forward: single-assign local / return whose
            // every source is constrained inherits the bound.
            for assign in &self.assigns {
                let target = &assign.target;
                let _ = &assign_counts;
                let ctx = Ctx {
                    fn_name: assign.fn_name.clone(),
                    owner: assign.owner.clone(),
                    guards: Vec::new(),
                };
                if let Some(src) = self.source_place(&assign.rhs, &ctx) {
                    for c in self.constraints.iter().filter(|c| c.place == src) {
                        let all_bounded = self
                            .assigns
                            .iter()
                            .filter(|a| &a.target == target)
                            .all(|a| {
                                let actx = Ctx {
                                    fn_name: a.fn_name.clone(),
                                    owner: a.owner.clone(),
                                    guards: Vec::new(),
                                };
                                match self.source_place(&a.rhs, &actx) {
                                    Some(s) => self.constraints.iter().any(|x| {
                                        x.place == s
                                            && x.hi.cmp_partial(&c.hi)
                                                != Some(std::cmp::Ordering::Greater)
                                            && x.hi.cmp_partial(&c.hi).is_some()
                                    }),
                                    None => {
                                        matches!(&a.rhs, syn::Expr::Path(p)
                                            if p.path.segments.last().is_some_and(|x| x.ident == "None"))
                                            || matches!(&a.rhs, syn::Expr::Lit(l)
                                                if matches!(&l.lit, syn::Lit::Int(i)
                                                    if i.base10_digits() == "0")
                                                && c.hi.provably_nonneg())
                                    }
                                }
                            });
                        if all_bounded
                            && !self
                                .constraints
                                .iter()
                                .any(|x| &x.place == target && x.hi == c.hi)
                        {
                            added.push(Constraint {
                                place: target.clone(),
                                hi: c.hi.clone(),
                                source: c.source,
                                provenance: format!(
                                    "{} (propagated through assignment from {})",
                                    c.provenance,
                                    self.places
                                        .get(&src)
                                        .map(|(d, _, _)| d.clone())
                                        .unwrap_or_else(|| src.clone())
                                ),
                            });
                        }
                    }
                }
            }
            // Call sites: callee param precondition becomes
            // an obligation on the argument place.
            for (callee, arg_places) in &self.calls {
                if let Some(f) = self.fns.iter().find(|f| &f.name == callee) {
                    for (i, (pname, _, _)) in f.params.iter().enumerate() {
                        let param_key = Self::param_key(callee, pname);
                        if let Some(Some(arg_place)) = arg_places.get(i) {
                            let eligible = arg_place.starts_with("param:")
                                || arg_place.starts_with("field:")
                                || (arg_place.starts_with("local:")
                                    && assign_counts.get(arg_place).copied().unwrap_or(0) == 1);
                            if !eligible {
                                continue;
                            }
                            for c in self.constraints.iter().filter(|c| c.place == param_key) {
                                if !self
                                    .constraints
                                    .iter()
                                    .any(|x| &x.place == arg_place && x.hi == c.hi)
                                {
                                    added.push(Constraint {
                                        place: arg_place.clone(),
                                        hi: c.hi.clone(),
                                        source: c.source,
                                        provenance: format!(
                                            "{} (callee {callee}.{pname} precondition)",
                                            c.provenance
                                        ),
                                    });
                                }
                            }
                        }
                    }
                }
            }
            if added.is_empty() {
                break;
            }
            self.constraints.extend(added);
        }

        // Fixpoint over assignments. Params start top,
        // everything else bottom; widen after 3 rounds to
        // the obligation ceiling or top.
        let mut env: Env = HashMap::new();
        for key in self.places.keys() {
            let bottom = if key.starts_with("param:") {
                false
            } else if key.starts_with("field:") {
                self.fields
                    .iter()
                    .find(|f| Self::field_key(&f.owner, &f.name) == *key)
                    .is_some_and(|f| f.init_bottom)
            } else {
                true
            };
            env.insert(
                key.clone(),
                if bottom {
                    Interval::bottom()
                } else {
                    Interval::top()
                },
            );
        }
        let ceiling: HashMap<String, BoundExpr> = self
            .constraints
            .iter()
            .map(|c| (c.place.clone(), c.hi.clone()))
            .collect();
        for round in 0..16 {
            let mut changed = false;
            for assign in &self.assigns {
                let ctx = Ctx {
                    fn_name: assign.fn_name.clone(),
                    owner: assign.owner.clone(),
                    guards: assign.guards.clone(),
                };
                let mut eval_env = env.clone();
                for (cond, truth) in &assign.guards {
                    eval_env = self.refine_env(&eval_env, cond, *truth, &ctx);
                }
                let value = self.eval(&assign.rhs, &ctx, &eval_env);
                if value.empty {
                    continue;
                }
                let cur = env
                    .get(&assign.target)
                    .cloned()
                    .unwrap_or_else(Interval::bottom);
                let joined = cur.join_with_lo(&value, &self.param_lo);
                let next = if round >= 3 && joined != cur {
                    let widened = cur.widen(&joined, ceiling.get(&assign.target));
                    if ceiling.contains_key(&assign.target)
                        && widened.hi == ceiling.get(&assign.target).cloned()
                    {
                        self.widened_to_ceiling.insert(assign.target.clone());
                    }
                    widened
                } else {
                    joined
                };
                if next != cur {
                    env.insert(assign.target.clone(), next);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        // Counting-loop bounds: validated (init 0, only +1
        // writes), summed across loops, met into proven.
        let mut counting: HashMap<String, (BoundExpr, Vec<String>)> = HashMap::new();
        let mut counting_by_place: HashMap<String, Vec<(CountingBound, String)>> = HashMap::new();
        for (place, bound, provenance) in &self.counting_bounds {
            if self.counting_valid(place) {
                counting_by_place
                    .entry(place.clone())
                    .or_default()
                    .push((bound.clone(), provenance.clone()));
            }
        }
        for _round in 0..3 {
            for (place, bounds) in &counting_by_place {
                let inits = self
                    .assigns
                    .iter()
                    .filter(|a| &a.target == place)
                    .filter(|a| {
                        matches!(&a.rhs, syn::Expr::Lit(l)
                        if matches!(&l.lit, syn::Lit::Int(i) if i.base10_digits() == "0"))
                    })
                    .count();
                let expr_bounds: Vec<BoundExpr> = bounds
                    .iter()
                    .filter_map(|(b, _)| match b {
                        CountingBound::Expr(e) => Some(e.clone()),
                        CountingBound::Place(bound_place, adjust) => env
                            .get(bound_place)
                            .and_then(|iv| iv.effective_hi())
                            .map(|hi| hi.add_const(*adjust)),
                    })
                    .collect();
                if expr_bounds.is_empty() {
                    continue;
                }
                // Re-initialized in each loop: max. Accumulating
                // across loops from one init: sum.
                let combined = if inits >= bounds.len() {
                    let mut acc = expr_bounds[0].clone();
                    for b in &expr_bounds[1..] {
                        acc = acc
                            .max_bound(b)
                            .unwrap_or_else(|| acc.add(b).unwrap_or_else(|| acc.clone()));
                    }
                    acc
                } else {
                    let mut acc = BoundExpr::constant(0);
                    for b in &expr_bounds {
                        if let Some(sum) = acc.add(b) {
                            acc = sum;
                        }
                    }
                    acc
                };
                counting.insert(
                    place.clone(),
                    (
                        combined.clone(),
                        bounds.iter().map(|(_, p)| p.clone()).collect(),
                    ),
                );
                if let Some(cur) = env.get(place).cloned() {
                    if !cur.empty {
                        env.insert(place.clone(), cur.meet_hi(&combined));
                    }
                }
            }
        }
        // Propagate counting-proven bounds through
        // assignments (return tails, copies).
        for _ in 0..4 {
            let mut changed = false;
            for assign in &self.assigns {
                if assign_counts.get(&assign.target).copied().unwrap_or(0) != 1 {
                    continue;
                }
                let ctx = Ctx {
                    fn_name: assign.fn_name.clone(),
                    owner: assign.owner.clone(),
                    guards: assign.guards.clone(),
                };
                let mut eval_env = env.clone();
                for (cond, truth) in &assign.guards {
                    eval_env = self.refine_env(&eval_env, cond, *truth, &ctx);
                }
                let value = self.eval(&assign.rhs, &ctx, &eval_env);
                if value.empty {
                    continue;
                }
                let cur = env
                    .get(&assign.target)
                    .cloned()
                    .unwrap_or_else(Interval::bottom);
                // Only tighten: meet with the new value when
                // it is bounded, else keep current.
                if let Some(hi) = value.effective_hi() {
                    let next = cur.meet_hi(&hi);
                    if next != cur && !next.empty {
                        env.insert(assign.target.clone(), next);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }

        let values: HashMap<String, u64> = config.param_values.iter().cloned().collect();
        let mut sites = Vec::new();
        for (key, (display, kind, location)) in &self.places {
            let proven = env.get(key).cloned().unwrap_or_else(Interval::top);
            let site_constraints: Vec<&Constraint> = self
                .constraints
                .iter()
                .filter(|c| &c.place == key)
                .collect();
            let mut obligated = if proven.empty && !site_constraints.is_empty() {
                // Caller-supplied value with an obligation
                // but no collected assignments: obligated
                // interval is the obligation itself.
                Interval::top()
            } else {
                proven.clone()
            };
            for c in &site_constraints {
                obligated = obligated.meet_hi(&c.hi);
            }
            let mut provenance: Vec<String> = site_constraints
                .iter()
                .map(|c| format!("[{}] {}", c.source.name(), c.provenance))
                .collect();
            if let Some((_, prov)) = counting.get(key) {
                provenance.extend(prov.iter().cloned());
            }
            for assign in self.assigns.iter().filter(|a| &a.target == key) {
                let p = assign.provenance.clone();
                if !provenance.contains(&p) {
                    provenance.push(p);
                }
            }
            let mut seen_prov: HashSet<String> = HashSet::new();
            provenance.retain(|p| seen_prov.insert(p.clone()));
            sites.push(self.decide(
                key,
                display,
                *kind,
                location.clone(),
                proven,
                obligated,
                provenance,
                &values,
                config,
            ));
        }
        sites.sort_by(|a, b| a.name.cmp(&b.name));

        // Summary range facts.
        let mut summaries = Vec::new();
        for f in &self.fns {
            let mut preconditions = Vec::new();
            for (pname, shape, _) in &f.params {
                if !matches!(shape, Shape::Plain | Shape::OptionPlain | Shape::NextPlain) {
                    continue;
                }
                let key = Self::param_key(&f.name, pname);
                if let Some(c) = self.constraints.iter().find(|c| c.place == key) {
                    preconditions.push((pname.clone(), Interval::at_most(c.hi.clone()), c.source));
                }
            }
            let ret_key = Self::ret_key(&f.name);
            let (return_bound, return_source) = if self.places.contains_key(&ret_key) {
                let proven = env.get(&ret_key).cloned().unwrap_or_else(Interval::top);
                let mut obligated = proven.clone();
                let mut source = None;
                for c in self.constraints.iter().filter(|c| c.place == ret_key) {
                    obligated = obligated.meet_hi(&c.hi);
                    source = Some(c.source);
                }
                if obligated.effective_hi().is_some() && !obligated.empty {
                    (Some(obligated), source)
                } else {
                    (None, None)
                }
            } else {
                (None, None)
            };
            if !preconditions.is_empty() || return_bound.is_some() {
                summaries.push(FnSummary {
                    name: f.name.clone(),
                    param_preconditions: preconditions,
                    return_bound,
                    return_source,
                });
            }
        }

        NarrowAnalysis {
            sites,
            summaries,
            param_facts: self.param_facts.clone(),
        }
    }

    fn counting_valid(&self, place: &str) -> bool {
        // Init to literal 0 somewhere, and every other write
        // is +1 (compound or x = x + 1).
        let mut saw_init_zero = false;
        for assign in self.assigns.iter().filter(|a| a.target == place) {
            match &assign.rhs {
                syn::Expr::Lit(l) if matches!(&l.lit, syn::Lit::Int(i) if i.base10_digits() == "0") =>
                {
                    saw_init_zero = true;
                }
                syn::Expr::Binary(b) if matches!(b.op, syn::BinOp::Add(_)) => {
                    // compound assignment desugared to lhs + rhs
                    let rhs_one = matches!(&*b.right, syn::Expr::Lit(l)
                        if matches!(&l.lit, syn::Lit::Int(i) if i.base10_digits() == "1"));
                    if !rhs_one {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        saw_init_zero && !self.local_other_writes.contains(place)
    }

    #[allow(clippy::too_many_arguments)]
    fn decide(
        &self,
        key: &str,
        display: &str,
        kind: SiteKind,
        location: Location,
        proven: Interval,
        obligated: Interval,
        provenance: Vec<String>,
        values: &HashMap<String, u64>,
        config: &NarrowConfig,
    ) -> NarrowSite {
        let bare = display.rsplit('.').next().unwrap_or(display);
        let named = |list: &[String]| {
            list.iter()
                .any(|n| n == display || n == bare || display.ends_with(n.as_str()))
        };
        let signed = self.site_signed(key, kind);
        let mut site = NarrowSite {
            name: display.to_string(),
            kind,
            location,
            proven: proven.clone(),
            obligated: obligated.clone(),
            width: None,
            rung: Rung::KeepWide,
            reason: String::new(),
            provenance,
            formal_obligation: None,
            rewritten: false,
            rewrite_reason: None,
        };
        if signed {
            site.reason = "signed-carrier: isize/i64 narrowing needs both bounds; \
                           exact carrier kept"
                .into();
            return site;
        }
        if obligated.empty {
            site.reason = "no assignments reach this site (bottom); nothing to narrow".into();
            return site;
        }
        let _ = &proven;
        if obligated.lo.is_const() && obligated.lo.offset < 0 {
            site.reason = format!(
                "negative-lo: proven lo {} can go below zero; unsigned Bits<W> would wrap",
                obligated.lo
            );
            return site;
        }
        let Some(hi) = obligated.effective_hi() else {
            site.reason = if proven.is_top() {
                "unbounded: no assignment, contract, assert, or index bound limits this value"
                    .into()
            } else {
                "unbounded: interval join/widening reached top (self-referential or \
                 non-affine flow)"
                    .into()
            };
            return site;
        };
        let Some(width) = width_for_hi(&hi, values) else {
            site.reason = format!("negative-hi: bound {hi} is below zero");
            return site;
        };
        if let WidthExpr::Literal(w) = width {
            if w >= 64 {
                site.reason = format!("no-saving: bound {hi} needs {w} bits (>= 64)");
                return site;
            }
            if w > config.max_width {
                site.reason = format!(
                    "width-cap: bound {hi} needs {w} bits, above configured max {}",
                    config.max_width
                );
                return site;
            }
        }
        if hi.clog2 {
            site.width = Some(width);
            site.reason = format!(
                "nested-symbolic-width: hi {hi} needs clog2(clog2(..)) width, \
                 not spellable; keep wide"
            );
            return site;
        }
        site.width = Some(width.clone());
        // Rung: construction when assignments alone prove
        // the obligated hi; else the obligation must be
        // discharged formally, by runtime assert, or by
        // opt-in saturate.
        let proven_hi = proven.effective_hi();
        let construction = !self.widened_to_ceiling.contains(key)
            && match &proven_hi {
                Some(ph) => match ph.cmp_partial(&hi) {
                    Some(std::cmp::Ordering::Less) | Some(std::cmp::Ordering::Equal) => true,
                    _ => {
                        hi.sub(ph)
                            .and_then(|diff| diff.min_value(&self.param_lo))
                            .is_some_and(|min| min >= 0)
                            || (width_for_hi(ph, values) == Some(width.clone())
                                && ph.eval(values).is_some())
                    }
                },
                None => false,
            };
        site.formal_obligation = Some(format!(
            "forall executions: {display} <= {hi} (fits Bits<{width}>); \
             bound-exceed faults before truncation"
        ));
        if named(&config.saturate_sites) {
            site.rung = Rung::Saturate;
            site.reason = format!(
                "saturate opt-in per site: writes clamp to Bits<{width}> max; \
                 ledgered delta vs fault default"
            );
        } else if construction {
            site.rung = Rung::Construction;
            site.reason = format!("assignment analysis proves {display} <= {hi}; no runtime check");
        } else if named(&config.formal_sites) {
            site.rung = Rung::Formal;
            site.reason = format!(
                "obligation {display} <= {hi} named as formally discharged \
                 (external solver run; property ledgered, not re-proven here)"
            );
        } else {
            site.rung = Rung::RuntimeAssert;
            site.reason = format!(
                "obligation {display} <= {hi} not proven by construction; \
                 pre-narrow check on the wide value faults on exceed"
            );
        }
        // Rewrite eligibility.
        let (rewritten, rewrite_reason) = self.rewrite_eligibility(key, kind, &width, config);
        site.rewritten = rewritten;
        site.rewrite_reason = rewrite_reason;
        site
    }

    fn site_signed(&self, key: &str, kind: SiteKind) -> bool {
        match kind {
            SiteKind::StorageField | SiteKind::PayloadField => self
                .fields
                .iter()
                .any(|f| Self::field_key(&f.owner, &f.name) == key && f.signed),
            SiteKind::Param => self.fns.iter().any(|f| {
                f.params
                    .iter()
                    .any(|(n, _, s)| Self::param_key(&f.name, n) == key && *s)
            }),
            SiteKind::Return => self
                .fns
                .iter()
                .any(|f| Self::ret_key(&f.name) == key && f.return_signed),
            SiteKind::Local => self.signed_locals.contains(key),
        }
    }

    fn rewrite_eligibility(
        &self,
        key: &str,
        kind: SiteKind,
        width: &WidthExpr,
        _config: &NarrowConfig,
    ) -> (bool, Option<String>) {
        match kind {
            SiteKind::PayloadField => (
                false,
                Some(
                    "nested-carrier-not-rewritten: Option/array/enum payload analyzed \
                     with proven width; carrier rewrite is a later phase"
                        .into(),
                ),
            ),
            SiteKind::Param => (
                false,
                Some(
                    "port-carrier-kept-wide: precondition checked at the crossing; \
                     caller-side narrowing needs both sides transformed"
                        .into(),
                ),
            ),
            SiteKind::Return => (
                false,
                Some(
                    "port-carrier-kept-wide: return bound checked at the crossing; \
                     caller-side narrowing needs both sides transformed"
                        .into(),
                ),
            ),
            SiteKind::Local => {
                if self.annotated_locals.contains(key) {
                    // Symbolic width needs the parameters in
                    // the owning impl's generics.
                    let fn_name = key
                        .strip_prefix("local:")
                        .and_then(|s| s.rsplit_once('.'))
                        .map(|(f, _)| f.to_string())
                        .unwrap_or_default();
                    let owner_params = self
                        .fns
                        .iter()
                        .find(|f| f.name == fn_name)
                        .map(|f| f.owner_params.clone())
                        .unwrap_or_default();
                    for p in width.params() {
                        if !owner_params.contains(&p) {
                            return (
                                false,
                                Some(format!(
                                    "symbolic-width-not-spellable: width {width} mentions {p},                                      not a const generic in scope for {fn_name}"
                                )),
                            );
                        }
                    }
                    (true, None)
                } else {
                    (
                        false,
                        Some(
                            "local-annotation-required: only `let x: usize/u64` locals \
                             are rewritten; unannotated local analyzed only"
                                .into(),
                        ),
                    )
                }
            }
            SiteKind::StorageField => {
                let Some(field) = self
                    .fields
                    .iter()
                    .find(|f| Self::field_key(&f.owner, &f.name) == key)
                else {
                    return (false, Some("field-not-found".into()));
                };
                if field.variant.is_some() {
                    return (
                        false,
                        Some("nested-carrier-not-rewritten: enum payload".into()),
                    );
                }
                // Symbolic width: every parameter must be in
                // the owner's generics (W_<PARAM> propagation).
                for p in width.params() {
                    if !field.owner_params.contains(&p) {
                        return (
                            false,
                            Some(format!(
                                "symbolic-width-not-spellable: width {width} mentions {p}, \
                                 which is not a const generic of {}; Bits<{{clog2({p})}}> \
                                 is not stable Rust",
                                field.owner
                            )),
                        );
                    }
                }
                // State default must spell as a Bits value.
                if field.is_state {
                    match &field.default {
                        None => {
                            return (
                                false,
                                Some(
                                    "state-default-absent: no default to respell as Bits<W>".into(),
                                ),
                            )
                        }
                        Some(d) if !default_spellable(d) => {
                            return (
                                false,
                                Some(format!(
                                    "state-default-not-spellable: default `{}` has no \
                                     call-free Bits<W> spelling",
                                    quote::ToTokens::to_token_stream(d)
                                )),
                            )
                        }
                        _ => {}
                    }
                }
                (true, None)
            }
        }
    }
}

/// Call-free Bits default spellings: literal 0 (`ZERO`) and
/// small literals (bit decomposition over `ONES` shifts).
fn default_spellable(expr: &syn::Expr) -> bool {
    matches!(expr, syn::Expr::Lit(l) if matches!(&l.lit, syn::Lit::Int(_)))
}

// ---------- transformer integration ----------

use quote::{format_ident, ToTokens};
use syn::visit_mut::{self, VisitMut};

#[derive(Clone, Debug, Default)]
pub(crate) struct NarrowOutcome {
    pub checks_inserted: usize,
    pub construct_asserts: Vec<String>,
    pub w_generics: Vec<String>,
}

#[derive(Clone, Debug)]
struct Decision {
    site_name: String,
    width_spelling: String, // literal or W ident
    width: WidthExpr,
    rung: Rung,
    hi: BoundExpr,
    owner: Option<String>,
}

fn width_ident_for(site: &NarrowSite, groups: &HashMap<String, String>) -> String {
    match &site.width {
        Some(WidthExpr::Literal(w)) => w.to_string(),
        Some(WidthExpr::Symbolic { bound, params, .. }) => {
            let key = format!("{bound}");
            if let Some(existing) = groups.get(&key) {
                return existing.clone();
            }
            if params.len() == 1 {
                format!("W_{}", params[0])
            } else {
                let bare = site
                    .name
                    .rsplit('.')
                    .next()
                    .unwrap_or("FIELD")
                    .to_uppercase();
                format!("W_{bare}")
            }
        }
        None => "64".into(),
    }
}

/// Rewrite narrowed plain fields / annotated locals to
/// `Bits<W>`, widen reads to `u64`, and insert pre-narrow
/// checks on the wide value at write crossings. Arithmetic
/// stays wide (overflow pin); `Bits<W>` arithmetic is never
/// emitted, so wrap-vs-fault cannot diverge silently.
pub(crate) fn apply_narrow(
    file: &mut syn::File,
    analysis: &NarrowAnalysis,
    _config: &NarrowConfig,
) -> NarrowOutcome {
    let mut outcome = NarrowOutcome::default();
    // Group symbolic widths by bound so equal bounds share
    // one W generic; different bounds over the same
    // parameter get per-field W generics (no conflict).
    let mut groups: HashMap<String, String> = HashMap::new();
    let mut bound_counts: HashMap<String, usize> = HashMap::new();
    for site in analysis.sites.iter().filter(|s| s.rewritten) {
        if let Some(WidthExpr::Symbolic { bound, .. }) = &site.width {
            *bound_counts.entry(format!("{bound}")).or_insert(0) += 1;
        }
    }
    let mut field_decisions: HashMap<(String, String), Decision> = HashMap::new();
    let mut local_decisions: HashMap<(String, String), Decision> = HashMap::new();
    // W generics per owner: ident -> bound to assert.
    let mut owner_ws: HashMap<String, Vec<(String, BoundExpr)>> = HashMap::new();
    for site in analysis.sites.iter().filter(|s| s.rewritten) {
        let Some(width) = site.width.clone() else {
            continue;
        };
        let Some(hi) = site.obligated.effective_hi() else {
            continue;
        };
        let spelling = match &width {
            WidthExpr::Literal(w) => w.to_string(),
            WidthExpr::Symbolic { bound, params, .. } => {
                let key = format!("{bound}");
                if let Some(existing) = groups.get(&key) {
                    existing.clone()
                } else {
                    // Same parameter, different bound already
                    // claimed W_<PARAM>: use per-field name.
                    let candidate = if params.len() == 1 {
                        format!("W_{}", params[0])
                    } else {
                        let bare = site
                            .name
                            .rsplit('.')
                            .next()
                            .unwrap_or("FIELD")
                            .to_uppercase();
                        format!("W_{bare}")
                    };
                    let taken = groups.values().any(|v| v == &candidate);
                    let ident = if taken {
                        let bare = site
                            .name
                            .rsplit('.')
                            .next()
                            .unwrap_or("FIELD")
                            .to_uppercase();
                        format!("W_{bare}")
                    } else {
                        candidate
                    };
                    groups.insert(key, ident.clone());
                    ident
                }
            }
        };
        let _ = width_ident_for(site, &groups);
        let decision = Decision {
            site_name: site.name.clone(),
            width_spelling: spelling.clone(),
            width: width.clone(),
            rung: site.rung,
            hi,
            owner: None,
        };
        match site.kind {
            SiteKind::StorageField => {
                if let Some((owner, field)) = site.name.rsplit_once('.') {
                    let mut d = decision;
                    d.owner = Some(owner.to_string());
                    if matches!(width, WidthExpr::Symbolic { .. }) {
                        let entry = owner_ws.entry(owner.to_string()).or_default();
                        if !entry.iter().any(|(i, _)| i == &spelling) {
                            if let WidthExpr::Symbolic { bound, .. } = &width {
                                entry.push((spelling.clone(), bound.clone()));
                            }
                        }
                    }
                    field_decisions.insert((owner.to_string(), field.to_string()), d);
                }
            }
            SiteKind::Local => {
                if let Some((fn_name, local)) = site.name.rsplit_once('.') {
                    // Owner (for W generics) from the fn table
                    // is not in the analysis; the body pass
                    // resolves it from the impl context. W
                    // generics for locals are added when the
                    // impl is visited, via `local_ws` below.
                    local_decisions.insert((fn_name.to_string(), local.to_string()), decision);
                }
            }
            _ => {}
        }
    }

    // Struct generics + field types + defaults.
    for item in file.items.iter_mut() {
        if let syn::Item::Struct(s) = item {
            let owner = s.ident.to_string();
            if let Some(ws) = owner_ws.get(&owner) {
                for (ident, _) in ws {
                    add_const_generic(&mut s.generics, ident);
                    outcome.w_generics.push(format!("{owner}::{ident}"));
                }
            }
            if let syn::Fields::Named(named) = &mut s.fields {
                for f in named.named.iter_mut() {
                    let fname = f.ident.as_ref().unwrap().to_string();
                    if let Some(d) = field_decisions.get(&(owner.clone(), fname)) {
                        let spelling = &d.width_spelling;
                        f.ty = syn::parse_str(&format!("Bits<{spelling}>"))
                            .expect("Bits width spelling parses");
                        rewrite_state_default(f, spelling);
                    }
                }
            }
        }
    }
    // Impl generics + self-type args for field W generics.
    // Local symbolic widths add their W generic to the
    // owning impl/struct as encountered below; collect them
    // first by scanning impls for the fn names.
    let mut local_owner_ws: HashMap<String, Vec<(String, BoundExpr)>> = HashMap::new();
    for item in file.items.iter() {
        if let syn::Item::Impl(im) = item {
            let owner = type_head(&im.self_ty).unwrap_or_default();
            for impl_item in &im.items {
                if let syn::ImplItem::Fn(f) = impl_item {
                    let fn_name = f.sig.ident.to_string();
                    for ((dfn, _), d) in &local_decisions {
                        if dfn == &fn_name {
                            if let WidthExpr::Symbolic { bound, .. } = &d.width {
                                let entry = local_owner_ws.entry(owner.clone()).or_default();
                                if !entry.iter().any(|(i, _)| i == &d.width_spelling) {
                                    entry.push((d.width_spelling.clone(), bound.clone()));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    for (owner, ws) in &local_owner_ws {
        let entry = owner_ws.entry(owner.clone()).or_default();
        for (ident, bound) in ws {
            if !entry.iter().any(|(i, _)| i == ident) {
                entry.push((ident.clone(), bound.clone()));
            }
        }
    }
    // Re-run struct generics for local-only W generics.
    for item in file.items.iter_mut() {
        if let syn::Item::Struct(s) = item {
            let owner = s.ident.to_string();
            if let Some(ws) = owner_ws.get(&owner) {
                for (ident, _) in ws {
                    if add_const_generic(&mut s.generics, ident) {
                        outcome.w_generics.push(format!("{owner}::{ident}"));
                    }
                }
            }
        }
        if let syn::Item::Impl(im) = item {
            let owner = type_head(&im.self_ty).unwrap_or_default();
            if let Some(ws) = owner_ws.get(&owner) {
                for (ident, _) in ws {
                    add_const_generic(&mut im.generics, ident);
                    add_self_ty_arg(&mut im.self_ty, ident);
                }
            }
        }
    }

    // Construct capacity asserts.
    let mut owners_with_construct: HashSet<String> = HashSet::new();
    for item in file.items.iter_mut() {
        if let syn::Item::Impl(im) = item {
            let owner = type_head(&im.self_ty).unwrap_or_default();
            let Some(ws) = owner_ws.get(&owner).cloned() else {
                continue;
            };
            for impl_item in im.items.iter_mut() {
                if let syn::ImplItem::Fn(f) = impl_item {
                    if f.sig.ident == "construct" {
                        owners_with_construct.insert(owner.clone());
                        let mut asserts: Vec<syn::Stmt> = Vec::new();
                        for (ident, bound) in &ws {
                            let bound_rust = bound.to_rust_u64();
                            let stmt: syn::Stmt = syn::parse_str(&format!(
                                "assert!({ident} >= 1 && {ident} < 64 && ({bound_rust}) <= (1u64 << {ident}), \
                                 \"autosynth width fault: {ident} does not cover bound {bound} for {owner}\");"
                            ))
                            .expect("construct assert parses");
                            asserts.push(stmt);
                            outcome
                                .construct_asserts
                                .push(format!("{owner}::construct asserts {ident} covers {bound}"));
                        }
                        asserts.append(&mut f.block.stmts);
                        f.block.stmts = asserts;
                    }
                }
            }
        }
    }

    let mut pass = NarrowPass {
        field_decisions,
        local_decisions,
        owners_with_construct,
        owner: None,
        fn_name: String::new(),
        active_locals: Vec::new(),
        checks_inserted: 0,
    };
    pass.visit_file_mut(file);
    outcome.checks_inserted = pass.checks_inserted;
    outcome
}

fn add_const_generic(generics: &mut syn::Generics, ident: &str) -> bool {
    let exists = generics.params.iter().any(|p| match p {
        syn::GenericParam::Const(c) => c.ident == ident,
        _ => false,
    });
    if exists {
        return false;
    }
    let param: syn::GenericParam =
        syn::parse_str(&format!("const {ident}: usize")).expect("const generic parses");
    generics.params.push(param);
    true
}

fn add_self_ty_arg(ty: &mut syn::Type, ident: &str) {
    if let syn::Type::Path(p) = ty {
        if let Some(seg) = p.path.segments.last_mut() {
            let arg: syn::GenericArgument = syn::parse_str(ident).expect("generic argument parses");
            match &mut seg.arguments {
                syn::PathArguments::AngleBracketed(ab) => ab.args.push(arg),
                syn::PathArguments::None => {
                    seg.arguments = syn::PathArguments::AngleBracketed(syn::parse_quote!(<#ident>));
                    let _ = arg;
                }
                _ => {}
            }
        }
    }
}

fn rewrite_state_default(field: &mut syn::Field, spelling: &str) {
    for attr in field.attrs.iter_mut() {
        let is_state = attr
            .path()
            .segments
            .last()
            .is_some_and(|s| s.ident == "state");
        if !is_state {
            continue;
        }
        if let syn::Meta::List(list) = &mut attr.meta {
            use syn::parse::Parser;
            if let Ok(mut metas) =
                syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated
                    .parse2(list.tokens.clone())
            {
                for meta in metas.iter_mut() {
                    if let syn::Meta::NameValue(nv) = meta {
                        if nv.path.is_ident("default") {
                            if let syn::Expr::Lit(l) = &nv.value {
                                if let syn::Lit::Int(i) = &l.lit {
                                    if let Ok(v) = i.base10_parse::<u64>() {
                                        nv.value = bits_default_expr(v, spelling);
                                    }
                                }
                            }
                        }
                    }
                }
                list.tokens = metas.to_token_stream();
            }
        }
    }
}

/// Call-free Bits literal: `ZERO`, or bit decomposition
/// over `ONES` shifts (state defaults reject calls).
fn bits_default_expr(v: u64, spelling: &str) -> syn::Expr {
    if v == 0 {
        return syn::parse_str(&format!("Bits::<{spelling}>::ZERO")).unwrap();
    }
    let mut terms: Vec<String> = Vec::new();
    for i in 0..64 {
        if v & (1u64 << i) != 0 {
            if i == 0 {
                terms.push(format!("(Bits::<{spelling}>::ONES >> ({spelling} - 1))"));
            } else {
                terms.push(format!(
                    "((Bits::<{spelling}>::ONES >> ({spelling} - 1)) << {i}usize)"
                ));
            }
        }
    }
    syn::parse_str(&format!("({})", terms.join(" | "))).unwrap()
}

struct NarrowPass {
    field_decisions: HashMap<(String, String), Decision>,
    local_decisions: HashMap<(String, String), Decision>,
    owners_with_construct: HashSet<String>,
    owner: Option<String>,
    fn_name: String,
    /// Stack of narrowed-local name sets (block scopes).
    active_locals: Vec<HashSet<String>>,
    checks_inserted: usize,
}

impl NarrowPass {
    fn field_decision(&self, receiver: &syn::Expr, field: &str) -> Option<Decision> {
        if let syn::Expr::Path(p) = receiver {
            if p.path.is_ident("self") {
                if let Some(owner) = &self.owner {
                    return self
                        .field_decisions
                        .get(&(owner.clone(), field.to_string()))
                        .cloned();
                }
            }
        }
        // Non-self receiver: apply only when the field name
        // is unambiguous among rewritten fields.
        let mut matches = self
            .field_decisions
            .iter()
            .filter(|((_, f), _)| f == field)
            .map(|(_, d)| d.clone());
        let first = matches.next()?;
        if matches.next().is_some() {
            return None;
        }
        Some(first)
    }

    fn local_active(&self, name: &str) -> Option<Decision> {
        if self.active_locals.iter().any(|s| s.contains(name)) {
            self.local_decisions
                .get(&(self.fn_name.clone(), name.to_string()))
                .cloned()
        } else {
            None
        }
    }

    /// Conversion of a wide value into the narrowed
    /// carrier, with the pre-narrow check on the wide
    /// value before truncation (fault default), saturate
    /// clamp (opt-in), or no check (construction/formal).
    fn convert(&mut self, wide: syn::Expr, d: &Decision) -> syn::Expr {
        let spelling = &d.width_spelling;
        let hi_rust = d.hi.to_rust_u64();
        let symbolic = matches!(d.width, WidthExpr::Symbolic { .. });
        let capacity_check = symbolic
            && !d
                .owner
                .as_ref()
                .is_some_and(|o| self.owners_with_construct.contains(o))
            && self
                .owner
                .as_ref()
                .is_none_or(|o| !self.owners_with_construct.contains(o));
        match d.rung {
            Rung::Saturate => {
                self.checks_inserted += 1;
                syn::parse_str(&format!(
                    "{{ let __autosynth_narrow_v = ({} as u64).min({hi_rust}); \
                       Bits::<{spelling}>::from_u64(__autosynth_narrow_v) }}",
                    wide.to_token_stream()
                ))
                .expect("saturate conversion parses")
            }
            Rung::Construction | Rung::Formal if !capacity_check => syn::parse_str(&format!(
                "Bits::<{spelling}>::from_u64({} as u64)",
                wide.to_token_stream()
            ))
            .expect("narrow conversion parses"),
            _ => {
                self.checks_inserted += 1;
                let capacity = if capacity_check {
                    format!(
                        "assert!({spelling} >= 1 && {spelling} < 64 && \
                         __autosynth_narrow_v < (1u64 << {spelling}), \
                         \"autosynth bound-exceed fault: {} does not fit Bits<{spelling}>\"); ",
                        d.site_name
                    )
                } else {
                    String::new()
                };
                let bound_assert = if matches!(d.rung, Rung::RuntimeAssert) {
                    format!(
                        "assert!(__autosynth_narrow_v <= {hi_rust}, \
                         \"autosynth bound-exceed fault: {} exceeds its bound {}\"); ",
                        d.site_name, d.hi
                    )
                } else {
                    String::new()
                };
                syn::parse_str(&format!(
                    "{{ let __autosynth_narrow_v = {} as u64; {bound_assert}{capacity}\
                       Bits::<{spelling}>::from_u64(__autosynth_narrow_v) }}",
                    wide.to_token_stream()
                ))
                .expect("checked narrow conversion parses")
            }
        }
    }
}

impl VisitMut for NarrowPass {
    fn visit_item_impl_mut(&mut self, node: &mut syn::ItemImpl) {
        let prev = self
            .owner
            .replace(type_head(&node.self_ty).unwrap_or_default());
        visit_mut::visit_item_impl_mut(self, node);
        self.owner = prev;
    }

    fn visit_impl_item_fn_mut(&mut self, node: &mut syn::ImplItemFn) {
        let prev = std::mem::replace(&mut self.fn_name, node.sig.ident.to_string());
        self.active_locals.push(HashSet::new());
        visit_mut::visit_impl_item_fn_mut(self, node);
        self.active_locals.pop();
        self.fn_name = prev;
    }

    fn visit_item_fn_mut(&mut self, node: &mut syn::ItemFn) {
        let prev = std::mem::replace(&mut self.fn_name, node.sig.ident.to_string());
        self.active_locals.push(HashSet::new());
        visit_mut::visit_item_fn_mut(self, node);
        self.active_locals.pop();
        self.fn_name = prev;
    }

    fn visit_block_mut(&mut self, node: &mut syn::Block) {
        self.active_locals.push(HashSet::new());
        visit_mut::visit_block_mut(self, node);
        self.active_locals.pop();
    }

    fn visit_local_mut(&mut self, node: &mut syn::Local) {
        // Annotated narrowed local?
        let decision = match &node.pat {
            syn::Pat::Type(pt) => match &*pt.pat {
                syn::Pat::Ident(pi) => self
                    .local_decisions
                    .get(&(self.fn_name.clone(), pi.ident.to_string()))
                    .cloned()
                    .map(|d| (pi.ident.to_string(), d)),
                _ => None,
            },
            _ => None,
        };
        if let Some(init) = &mut node.init {
            self.visit_expr_mut(&mut init.expr);
        }
        if let Some((name, d)) = decision {
            if let syn::Pat::Type(pt) = &mut node.pat {
                pt.ty = syn::parse_str(&format!("Bits<{}>", d.width_spelling))
                    .expect("Bits local type parses");
            }
            if let Some(init) = &mut node.init {
                let wide = std::mem::replace(&mut *init.expr, syn::parse_quote!(()));
                *init.expr = self.convert(wide, &d);
            }
            if let Some(scope) = self.active_locals.last_mut() {
                scope.insert(name);
            }
        } else {
            // Shadowing let of a narrowed name: deactivate.
            let mut names = Vec::new();
            collect_pat_idents(&node.pat, &mut names);
            for name in names {
                for scope in self.active_locals.iter_mut() {
                    scope.remove(&name);
                }
            }
            // Init already visited above; do not re-visit
            // (would double-apply read widening).
        }
    }

    fn visit_expr_mut(&mut self, node: &mut syn::Expr) {
        match node {
            syn::Expr::Assign(a) => {
                // Narrowed target?
                let target_decision = match &*a.left {
                    syn::Expr::Field(f) => match &f.member {
                        syn::Member::Named(id) => self.field_decision(&f.base, &id.to_string()),
                        _ => None,
                    },
                    syn::Expr::Path(p) => {
                        let name = p.path.segments.last().unwrap().ident.to_string();
                        self.local_active(&name)
                    }
                    _ => None,
                };
                self.visit_expr_mut(&mut a.right);
                if let Some(d) = target_decision {
                    let wide = std::mem::replace(&mut *a.right, syn::parse_quote!(()));
                    *a.right = self.convert(wide, &d);
                } else {
                    self.visit_expr_mut(&mut a.left);
                }
            }
            syn::Expr::Binary(b) if is_compound_assign(b.op) => {
                let target_decision = match &*b.left {
                    syn::Expr::Field(f) => match &f.member {
                        syn::Member::Named(id) => self.field_decision(&f.base, &id.to_string()),
                        _ => None,
                    },
                    syn::Expr::Path(p) => {
                        let name = p.path.segments.last().unwrap().ident.to_string();
                        self.local_active(&name)
                    }
                    _ => None,
                };
                self.visit_expr_mut(&mut b.right);
                if let Some(d) = target_decision {
                    // Wide arithmetic (faults on overflow,
                    // never wraps), then checked conversion.
                    let lhs_wide: syn::Expr = match &*b.left {
                        syn::Expr::Field(f) => {
                            let base = (*f.base).clone();
                            let member = f.member.clone();
                            syn::parse_quote!(#base.#member.to_u64())
                        }
                        syn::Expr::Path(p) => {
                            let ident = &p.path.segments.last().unwrap().ident;
                            syn::parse_quote!(#ident.to_u64())
                        }
                        _ => unreachable!(),
                    };
                    let base_op = compound_base_op(b.op);
                    let wide = syn::Expr::Binary(syn::ExprBinary {
                        attrs: Vec::new(),
                        left: Box::new(lhs_wide),
                        op: base_op,
                        right: b.right.clone(),
                    });
                    let converted = self.convert(wide, &d);
                    let lhs = (*b.left).clone();
                    *node = syn::parse_quote!(#lhs = #converted);
                } else {
                    self.visit_expr_mut(&mut b.left);
                }
            }
            syn::Expr::Field(f) => {
                self.visit_expr_mut(&mut f.base);
                if let syn::Member::Named(id) = &f.member {
                    if self.field_decision(&f.base, &id.to_string()).is_some() {
                        let base = (*f.base).clone();
                        let member = f.member.clone();
                        *node = syn::parse_quote!(#base.#member.to_u64());
                    }
                }
            }
            syn::Expr::Path(p) => {
                if p.path.segments.len() == 1 {
                    let name = p.path.segments[0].ident.to_string();
                    if self.local_active(&name).is_some() {
                        let ident = format_ident!("{name}");
                        *node = syn::parse_quote!(#ident.to_u64());
                    }
                }
            }
            syn::Expr::Match(m) => {
                self.visit_expr_mut(&mut m.expr);
                for arm in m.arms.iter_mut() {
                    let mut names = Vec::new();
                    collect_pat_idents(&arm.pat, &mut names);
                    let removed: Vec<String> = names
                        .into_iter()
                        .filter(|n| self.active_locals.iter().any(|s| s.contains(n)))
                        .collect();
                    for name in &removed {
                        for scope in self.active_locals.iter_mut() {
                            scope.remove(name);
                        }
                    }
                    if let Some((_, guard)) = &mut arm.guard {
                        self.visit_expr_mut(guard);
                    }
                    self.visit_expr_mut(&mut arm.body);
                    if let Some(scope) = self.active_locals.last_mut() {
                        for name in removed {
                            scope.insert(name);
                        }
                    }
                }
            }
            syn::Expr::ForLoop(f) => {
                self.visit_expr_mut(&mut f.expr);
                let mut names = Vec::new();
                collect_pat_idents(&f.pat, &mut names);
                for name in &names {
                    for scope in self.active_locals.iter_mut() {
                        scope.remove(name);
                    }
                }
                self.visit_block_mut(&mut f.body);
            }
            syn::Expr::Struct(s) => {
                let owner = s
                    .path
                    .segments
                    .last()
                    .map(|seg| seg.ident.to_string())
                    .unwrap_or_default();
                for field in s.fields.iter_mut() {
                    self.visit_expr_mut(&mut field.expr);
                    if let syn::Member::Named(id) = &field.member {
                        if let Some(d) = self
                            .field_decisions
                            .get(&(owner.clone(), id.to_string()))
                            .cloned()
                        {
                            let wide = std::mem::replace(&mut field.expr, syn::parse_quote!(()));
                            field.expr = self.convert(wide, &d);
                        }
                    }
                }
                if let Some(rest) = &mut s.rest {
                    self.visit_expr_mut(rest);
                }
            }
            _ => visit_mut::visit_expr_mut(self, node),
        }
    }

    fn visit_attribute_mut(&mut self, node: &mut syn::Attribute) {
        // Contract / rdy predicates mentioning narrowed
        // fields respell reads as .to_u64(). State defaults
        // already rewritten; skip them.
        let name = node
            .path()
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        if name == "state" || name == "cl_component" || name == "doc" {
            return;
        }
        if let syn::Meta::List(list) = &mut node.meta {
            let tokens = list.tokens.clone();
            use syn::parse::Parser;
            if let Ok(mut metas) =
                syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated
                    .parse2(tokens.clone())
            {
                let mut changed = false;
                for meta in metas.iter_mut() {
                    if let syn::Meta::NameValue(nv) = meta {
                        self.visit_expr_mut(&mut nv.value);
                        changed = true;
                    }
                }
                if changed {
                    list.tokens = metas.to_token_stream();
                    return;
                }
            }
            if let Ok(mut expr) = syn::parse2::<syn::Expr>(tokens) {
                self.visit_expr_mut(&mut expr);
                list.tokens = expr.to_token_stream();
            }
        }
    }
}
