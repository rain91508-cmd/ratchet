//! Tier 3 corpus instantiation generator: encoder transition
//! system -> Lean instantiation over the general CL semantics
//! census/schedule types (`Cl.Leaf`, `Cl.Summary`, schedule
//! edges/order), with the tick step as chunked SSA functions
//! mirroring `Expr::eval` semantics exactly (Bool / BV width /
//! Int sort, SMT totalization of div/rem by zero).
//!
//! Classification honesty: these instantiations are
//! encoder-derived. The differential gate therefore proves
//! Lean = encoder on every encoded component (translation
//! gate), and simulator = encoder = Lean only where a
//! simulator harness drives the component (see
//! `docs/FORMAL_TIER3_CORPUS.md` ledger: gated vs
//! abstracted-gated vs refused-named). Hand-written
//! instantiations (BypassQueue/CcFifo/Arbiter/Top) remain
//! the independent-semantics exemplars; this generator is
//! the breadth mechanism, differentially gated per component
//! and byte-compared against regeneration in the suite.
//! Out-of-fragment constructs (spec `App` in a step) refuse
//! by name; nothing is silently abstracted.

use crate::corpus::{encode_corpus_entry, STDLIB_CORPUS};
use crate::encode::Encoded;
use crate::smt::{Expr, Sort};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;

const CHUNK: usize = 64;

fn esc(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

fn pow2(w: u32) -> String {
    if w >= 128 {
        "340282366920938463463374607431768211456".to_string()
    } else {
        (1u128 << w).to_string()
    }
}

struct Ctx {
    index: BTreeMap<String, usize>,
    sorts: BTreeMap<String, Sort>,
    locals: BTreeSet<String>,
    global_cse: BTreeMap<String, (usize, Sort)>,
}

impl Ctx {
    fn var(&self, name: &str, sort: Sort) -> String {
        if let Some((i, s)) = self.global_cse.get(name) {
            return match s {
                Sort::Bool => format!("(cseEnv[{i}]! != 0)"),
                Sort::Bv(w) => format!("(cseEnv[{i}]! % {})", pow2(*w)),
                Sort::Int => format!("(toSigned128 cseEnv[{i}]!)"),
            };
        }
        if name.starts_with("cse") || name.starts_with("gcse") {
            return name.to_string();
        }
        if self.locals.contains(name) {
            return format!("x{}", self.index[name]);
        }
        let i = self.index[name];
        match sort {
            Sort::Bool => format!("(env[{i}]! != 0)"),
            Sort::Bv(w) => format!("(env[{i}]! % {})", pow2(w)),
            Sort::Int => format!("(toSigned128 env[{i}]!)"),
        }
    }

    fn expr(&self, e: &Expr) -> Result<String, String> {
        Ok(match e {
            Expr::Bool(b) => b.to_string(),
            Expr::Bv(v, 0) => {
                let v = *v as i128;
                if v < 0 {
                    format!("(- {})", -v)
                } else {
                    v.to_string()
                }
            }
            Expr::Bv(v, w) => {
                let m = if *w >= 128 { u128::MAX } else { (1u128 << w) - 1 };
                (v & m).to_string()
            }
            Expr::Var(n, s) => self.var(n, *s),
            Expr::Not(a) => format!("(!{})", self.expr(a)?),
            Expr::And(v) => {
                if v.is_empty() {
                    "true".into()
                } else {
                    let parts: Result<Vec<_>, _> = v.iter().map(|e| self.expr(e)).collect();
                    format!("({})", parts?.join(" && "))
                }
            }
            Expr::Or(v) => {
                if v.is_empty() {
                    "false".into()
                } else {
                    let parts: Result<Vec<_>, _> = v.iter().map(|e| self.expr(e)).collect();
                    format!("({})", parts?.join(" || "))
                }
            }
            Expr::Implies(a, b) => format!("(!{} || {})", self.expr(a)?, self.expr(b)?),
            Expr::Eq(a, b) => format!("({} == {})", self.expr(a)?, self.expr(b)?),
            Expr::Ite(c, a, b) => format!(
                "(if {} then {} else {})",
                self.expr(c)?,
                self.expr(a)?,
                self.expr(b)?
            ),
            Expr::BvBin(op, a, b) => {
                let (x, y) = (self.expr(a)?, self.expr(b)?);
                if a.sort() == Sort::Int {
                    match *op {
                        "+" => format!("({x} + {y})"),
                        "-" => format!("({x} - {y})"),
                        "*" => format!("({x} * {y})"),
                        "div" => format!("(Int.ediv {x} {y})"),
                        "mod" => format!("(Int.emod {x} {y})"),
                        other => return Err(format!("Int op {other} outside Lean corpus fragment")),
                    }
                } else {
                    let w = match a.sort() {
                        Sort::Bv(w) => w,
                        _ => return Err("BV op on non-BV sort".into()),
                    };
                    let p = pow2(w);
                    match *op {
                        "bvadd" => format!("(({x} + {y}) % {p})"),
                        "bvsub" => format!("(({x} + {p} - {y}) % {p})"),
                        "bvmul" => format!("(({x} * {y}) % {p})"),
                        "bvudiv" => format!("(if {y} = 0 then {} else {x} / {y})", {
                            if w >= 128 { u128::MAX.to_string() } else { ((1u128 << w) - 1).to_string() }
                        }),
                        "bvurem" => format!("(if {y} = 0 then {x} else {x} % {y})"),
                        "bvsdiv" => format!("(sdivW {w} {x} {y})"),
                        "bvsrem" => format!("(sremW {w} {x} {y})"),
                        "bvand" => format!("(Nat.land {x} {y})"),
                        "bvor" => format!("(Nat.lor {x} {y})"),
                        "bvxor" => format!("(Nat.xor {x} {y})"),
                        "bvshl" => format!("(if {y} >= {w} then 0 else ({x} * 2 ^ {y}) % {p})"),
                        "bvlshr" => format!("(if {y} >= {w} then 0 else {x} / 2 ^ {y})"),
                        "bvashr" => format!("(ashrW {w} {x} {y})"),
                        other => return Err(format!("BV op {other} outside Lean corpus fragment")),
                    }
                }
            }
            Expr::BvCmp(op, a, b) => {
                let (x, y) = (self.expr(a)?, self.expr(b)?);
                if a.sort() == Sort::Int {
                    match *op {
                        "<" => format!("({x} < {y})"),
                        "<=" => format!("({x} <= {y})"),
                        ">" => format!("({x} > {y})"),
                        ">=" => format!("({x} >= {y})"),
                        other => return Err(format!("Int cmp {other} outside Lean corpus fragment")),
                    }
                } else {
                    let w = match a.sort() {
                        Sort::Bv(w) => w,
                        _ => return Err("BV cmp on non-BV sort".into()),
                    };
                    match *op {
                        "bvult" => format!("({x} < {y})"),
                        "bvule" => format!("({x} <= {y})"),
                        "bvugt" => format!("({x} > {y})"),
                        "bvuge" => format!("({x} >= {y})"),
                        "bvslt" => format!("(toSignedW {w} {x} < toSignedW {w} {y})"),
                        "bvsle" => format!("(toSignedW {w} {x} <= toSignedW {w} {y})"),
                        "bvsgt" => format!("(toSignedW {w} {x} > toSignedW {w} {y})"),
                        "bvsge" => format!("(toSignedW {w} {x} >= toSignedW {w} {y})"),
                        other => return Err(format!("BV cmp {other} outside Lean corpus fragment")),
                    }
                }
            }
            Expr::BvNot(a) => {
                let w = match a.sort() {
                    Sort::Bv(w) => w,
                    _ => return Err("bvnot on non-BV sort".into()),
                };
                let mask = if w >= 128 { u128::MAX.to_string() } else { ((1u128 << w) - 1).to_string() };
                format!("({mask} - {})", self.expr(a)?)
            }
            Expr::BvNeg(a) => {
                let w = match a.sort() {
                    Sort::Bv(w) => w,
                    _ => return Err("bvneg on non-BV sort".into()),
                };
                format!("(({} - {}) % {})", pow2(w), self.expr(a)?, pow2(w))
            }
            Expr::ZExt(a, _) => self.expr(a)?,
            Expr::SExt(a, w) => {
                let from = match a.sort() {
                    Sort::Bv(x) => x,
                    _ => return Err("sext on non-BV sort".into()),
                };
                format!("(sextW {from} {w} {})", self.expr(a)?)
            }
            Expr::Extract(a, hi, lo) => {
                format!("(({} / {}) % {})", self.expr(a)?, pow2(*lo), pow2(hi - lo + 1))
            }
            Expr::Concat(a, b) => {
                let bw = match b.sort() {
                    Sort::Bv(w) => w,
                    _ => return Err("concat on non-BV sort".into()),
                };
                format!("({} * {} + {})", self.expr(a)?, pow2(bw), self.expr(b)?)
            }
            Expr::App(name, _, _) => {
                return Err(format!(
                    "spec application `{name}` in tick step outside Lean corpus fragment (expand first)"
                ))
            }
        })
    }

    fn to_nat(&self, e: &Expr) -> Result<String, String> {
        let x = self.expr(e)?;
        Ok(match e.sort() {
            Sort::Bool => format!("(if {x} then 1 else 0)"),
            Sort::Bv(_) => x,
            Sort::Int => format!("(Int.emod {x} {}).toNat", pow2(128)),
        })
    }
}


// ---------- Common-subexpression extraction ----------
// Encoder SSA expressions repeat large mux/compare trees
// (LRU/multiplier/divider shapes); extracting shared
// subexpressions into lets keeps generated Lean compile
// time bounded. Structural hashing, equality-verified.

fn mix(h: u64, x: u64) -> u64 {
    (h ^ x).wrapping_mul(0x100000001b3)
}

fn expr_hash(e: &Expr) -> (u64, usize) {
    let (tag, kids): (u64, Vec<&Expr>) = match e {
        Expr::Bool(b) => (1 + *b as u64, vec![]),
        Expr::Bv(v, w) => (mix(3, *v as u64) ^ mix(4, *w as u64) ^ (*v >> 64) as u64, vec![]),
        Expr::Var(n, s) => {
            let mut h = 5u64;
            for b in n.bytes() { h = mix(h, b as u64); }
            (mix(h, format!("{s:?}").len() as u64), vec![])
        }
        Expr::Not(a) => (6, vec![a]),
        Expr::And(v) => (7, v.iter().collect()),
        Expr::Or(v) => (8, v.iter().collect()),
        Expr::Implies(a, b) => (9, vec![a, b]),
        Expr::Eq(a, b) => (10, vec![a, b]),
        Expr::Ite(c, a, b) => (11, vec![c, a, b]),
        Expr::BvBin(op, a, b) => (op.bytes().fold(12u64, |h, b| mix(h, b as u64)), vec![a, b]),
        Expr::BvCmp(op, a, b) => (op.bytes().fold(13u64, |h, b| mix(h, b as u64)), vec![a, b]),
        Expr::BvNot(a) => (14, vec![a]),
        Expr::BvNeg(a) => (15, vec![a]),
        Expr::ZExt(a, w) => (mix(16, *w as u64), vec![a]),
        Expr::SExt(a, w) => (mix(17, *w as u64), vec![a]),
        Expr::Extract(a, hi, lo) => (mix(mix(18, *hi as u64), *lo as u64), vec![a]),
        Expr::Concat(a, b) => (19, vec![a, b]),
        Expr::App(n, args, _) => (mix(20, n.len() as u64), args.iter().collect()),
    };
    let mut h = tag;
    let mut size = 1usize;
    for k in kids {
        let (kh, ks) = expr_hash(k);
        h = mix(h, kh);
        size += ks;
    }
    (h, size)
}

fn collect_cse(e: &Expr, map: &mut HashMap<u64, (usize, Expr, usize, usize)>, at: usize) {
    let (h, size) = expr_hash(e);
    if size >= 5 {
        match map.get_mut(&h) {
            Some((_, ex, count, _)) if *ex == *e => *count += 1,
            Some(_) => {}
            None => { map.insert(h, (size, e.clone(), 1, at)); }
        }
    }
    match e {
        Expr::Not(a) | Expr::BvNot(a) | Expr::BvNeg(a)
        | Expr::ZExt(a, _) | Expr::SExt(a, _) | Expr::Extract(a, _, _) => collect_cse(a, map, at),
        Expr::And(v) | Expr::Or(v) => v.iter().for_each(|x| collect_cse(x, map, at)),
        Expr::Implies(a, b) | Expr::Eq(a, b) | Expr::Concat(a, b)
        | Expr::BvBin(_, a, b) | Expr::BvCmp(_, a, b) => {
            collect_cse(a, map, at); collect_cse(b, map, at);
        }
        Expr::Ite(c, a, b) => { collect_cse(c, map, at); collect_cse(a, map, at); collect_cse(b, map, at); }
        Expr::App(_, args, _) => args.iter().for_each(|x| collect_cse(x, map, at)),
        _ => {}
    }
}

fn refs_any(e: &Expr, names: &BTreeSet<String>) -> bool {
    match e {
        Expr::Var(n, _) => names.contains(n),
        Expr::Not(a) | Expr::BvNot(a) | Expr::BvNeg(a)
        | Expr::ZExt(a, _) | Expr::SExt(a, _) | Expr::Extract(a, _, _) => refs_any(a, names),
        Expr::And(v) | Expr::Or(v) => v.iter().any(|x| refs_any(x, names)),
        Expr::Implies(a, b) | Expr::Eq(a, b) | Expr::Concat(a, b)
        | Expr::BvBin(_, a, b) | Expr::BvCmp(_, a, b) => refs_any(a, names) || refs_any(b, names),
        Expr::Ite(c, a, b) => refs_any(c, names) || refs_any(a, names) || refs_any(b, names),
        Expr::App(_, args, _) => args.iter().any(|x| refs_any(x, names)),
        _ => false,
    }
}

fn replace_cse(e: &Expr, selected: &HashMap<u64, (String, Expr)>) -> Expr {
    let (h, size) = expr_hash(e);
    if size >= 5 {
        if let Some((name, ex)) = selected.get(&h) {
            if *ex == *e {
                return Expr::Var(name.clone(), e.sort());
            }
        }
    }
    match e {
        Expr::Not(a) => Expr::Not(Box::new(replace_cse(a, selected))),
        Expr::And(v) => Expr::And(v.iter().map(|x| replace_cse(x, selected)).collect()),
        Expr::Or(v) => Expr::Or(v.iter().map(|x| replace_cse(x, selected)).collect()),
        Expr::Implies(a, b) => Expr::Implies(Box::new(replace_cse(a, selected)), Box::new(replace_cse(b, selected))),
        Expr::Eq(a, b) => Expr::Eq(Box::new(replace_cse(a, selected)), Box::new(replace_cse(b, selected))),
        Expr::Ite(c, a, b) => Expr::Ite(Box::new(replace_cse(c, selected)), Box::new(replace_cse(a, selected)), Box::new(replace_cse(b, selected))),
        Expr::BvBin(op, a, b) => Expr::BvBin(op, Box::new(replace_cse(a, selected)), Box::new(replace_cse(b, selected))),
        Expr::BvCmp(op, a, b) => Expr::BvCmp(op, Box::new(replace_cse(a, selected)), Box::new(replace_cse(b, selected))),
        Expr::BvNot(a) => Expr::BvNot(Box::new(replace_cse(a, selected))),
        Expr::BvNeg(a) => Expr::BvNeg(Box::new(replace_cse(a, selected))),
        Expr::ZExt(a, w) => Expr::ZExt(Box::new(replace_cse(a, selected)), *w),
        Expr::SExt(a, w) => Expr::SExt(Box::new(replace_cse(a, selected)), *w),
        Expr::Extract(a, hi, lo) => Expr::Extract(Box::new(replace_cse(a, selected)), *hi, *lo),
        Expr::Concat(a, b) => Expr::Concat(Box::new(replace_cse(a, selected)), Box::new(replace_cse(b, selected))),
        Expr::App(n, args, s) => Expr::App(n.clone(), args.iter().map(|x| replace_cse(x, selected)).collect(), *s),
        other => other.clone(),
    }
}

/// Select shared subexpressions over `exprs` (excluding any
/// referencing `forbidden` locals), emit their lets via
/// `emit(name, lean_expr)`, return replacement map.
fn cse_lets(
    ctx: &Ctx,
    exprs: &[&Expr],
    forbidden: &BTreeSet<String>,
    prefix: &str,
    min_size: usize,
    min_count: usize,
    out: &mut String,
) -> Result<(HashMap<u64, (String, Expr)>, Vec<(String, Sort)>), String> {
    let mut map: HashMap<u64, (usize, Expr, usize, usize)> = HashMap::new();
    for e in exprs { collect_cse(e, &mut map, 0); }
    let mut cand: Vec<(usize, u64, Expr)> = map.into_iter()
        .filter(|(_, (size, e, count, _))| *count >= min_count && *size >= min_size && !refs_any(e, forbidden))
        .map(|(h, (size, e, _, _))| (size, h, e))
        .collect();
    cand.sort_by_key(|(size, h, _)| (*size, *h));
    let mut selected: HashMap<u64, (String, Expr)> = HashMap::new();
    let mut names = Vec::new();
    for (i, (_, h, e)) in cand.into_iter().enumerate() {
        let name = format!("{prefix}{i}");
        let body = replace_cse(&e, &selected);
        writeln!(out, "  let {name} := {}", ctx.expr(&body)?).unwrap();
        names.push((name.clone(), e.sort()));
        selected.insert(h, (name, e));
    }
    Ok((selected, names))
}


/// Program-level CSE over the SSA step: shared subexpressions
/// become extra assigns inserted before their first use, so
/// repeated trees over SSA versions are computed once.
fn augment_step(step: &[crate::ts::Assign]) -> Vec<crate::ts::Assign> {
    let mut map: HashMap<u64, (usize, Expr, usize, usize)> = HashMap::new();
    for (i, a) in step.iter().enumerate() {
        collect_cse(&a.expr, &mut map, i);
    }
    let mut cand: Vec<(usize, usize, u64, Expr)> = map.into_iter()
        .filter(|(_, (size, _, count, _))| *count >= 2 && *size >= 5)
        .map(|(h, (size, e, _, first))| (first, size, h, e))
        .collect();
    cand.sort_by_key(|(first, size, h, _)| (*first, *size, *h));
    let mut selected: HashMap<u64, (String, Expr)> = HashMap::new();
    let mut inserts: BTreeMap<usize, Vec<crate::ts::Assign>> = BTreeMap::new();
    for (i, (first, _, h, e)) in cand.into_iter().enumerate() {
        let name = format!("pcse{i}");
        let body = replace_cse(&e, &selected);
        inserts.entry(first).or_default().push(crate::ts::Assign {
            target: name.clone(),
            sort: e.sort(),
            expr: body,
        });
        selected.insert(h, (name, e));
    }
    let mut out = Vec::new();
    for (i, a) in step.iter().enumerate() {
        if let Some(ins) = inserts.remove(&i) {
            out.extend(ins);
        }
        out.push(crate::ts::Assign {
            target: a.target.clone(),
            sort: a.sort,
            expr: replace_cse(&a.expr, &selected),
        });
    }
    out
}

fn leaf_class(name: &str, ghost: &[String]) -> &'static str {
    if ghost.iter().any(|g| g == name) {
        ".ghost"
    } else if name.contains(".len") || name.contains(".entry[") {
        ".pendingBatch"
    } else if name.ends_with(".valid") || name.ends_with(".consumed") {
        ".pendingSlot"
    } else if name.contains("_next") {
        ".next"
    } else {
        ".state"
    }
}


/// Hand step for the two LRU components at corpus WAYS=4.
/// Their encoder SSA (4k/8k assigns from pure-helper
/// unrolling over the 32-bit state container) does not
/// compile in reasonable Lean time; the policy functions
/// below are the WAYS=4 specialization of the source
/// helpers, differentially gated by the same corpus trace
/// (Lean = encoder) as every generated step.
fn gen_lru_step(name: &str, out: &mut String) {
    let (way, next, n_oblig) = if name == "PseudoLruCL" {
        ("plruWay4", "plruNext4", 2)
    } else {
        ("lruWay4", "lruNext4", 3)
    };
    writeln!(out, "private def bitAt (s i : Nat) : Nat := (s / 2 ^ i) % 2").unwrap();
    writeln!(out, "private def setBit (s i : Nat) (v : Bool) : Nat :=").unwrap();
    writeln!(out, "  if v then Nat.lor s (2 ^ i) else s - Nat.land s (2 ^ i)").unwrap();
    if name == "PseudoLruCL" {
        writeln!(out, "private def plruWay4 (s : Nat) : Nat :=").unwrap();
        writeln!(out, "  (if bitAt s 2 = 1 then 2 + bitAt s 1 else bitAt s 0)").unwrap();
        writeln!(out, "private def plruNext4 (s touch : Nat) : Nat :=").unwrap();
        writeln!(out, "  let t := touch % 4").unwrap();
        writeln!(out, "  let r := setBit (s % 8) 2 (t < 2)").unwrap();
        writeln!(out, "  if t < 2 then setBit r 0 (t % 2 = 0)").unwrap();
        writeln!(out, "  else setBit r 1 ((t - 2) % 2 = 0)").unwrap();
    } else {
        writeln!(out, "private def pairBit (i j : Nat) : Nat :=").unwrap();
        writeln!(out, "  match i, j with").unwrap();
        writeln!(out, "  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2").unwrap();
        writeln!(out, "  | 1, 2 => 3 | 1, 3 => 4 | 2, 3 => 5").unwrap();
        writeln!(out, "  | _, _ => 0").unwrap();
        writeln!(out, "private def lruWay4 (s : Nat) : Nat :=").unwrap();
        writeln!(out, "  (List.range 4).foldl (fun acc i =>").unwrap();
        writeln!(out, "    let isLru := (List.range 4).all fun j =>").unwrap();
        writeln!(out, "      if j > i then bitAt s (pairBit i j) = 1").unwrap();
        writeln!(out, "      else if j < i then bitAt s (pairBit j i) = 0").unwrap();
        writeln!(out, "      else true").unwrap();
        writeln!(out, "    if isLru then Nat.lor acc i else acc) 0").unwrap();
        writeln!(out, "private def lruNext4 (s touch : Nat) : Nat :=").unwrap();
        writeln!(out, "  let t := touch % 4").unwrap();
        writeln!(out, "  (List.range 4).foldl (fun r j =>").unwrap();
        writeln!(out, "    if j > t then setBit r (pairBit t j) false").unwrap();
        writeln!(out, "    else if j < t then setBit r (pairBit j t) true").unwrap();
        writeln!(out, "    else r) (s % 64)").unwrap();
    }
    writeln!(out, "def {name}_step (state inputs : List Nat) :").unwrap();
    writeln!(out, "    List Nat × List Nat × List Nat × Bool :=").unwrap();
    writeln!(out, "  match state, inputs with").unwrap();
    writeln!(out, "  | [st, rv, _rc, rp], [ac, arg, src, wc] =>").unwrap();
    writeln!(out, "    let committed := if rv != 0 then {next} st rp else st").unwrap();
    writeln!(out, "    ([committed, ac % 2, 0, if ac != 0 then arg else rp],").unwrap();
    writeln!(out, "     [if src != 0 then committed else 0, if wc != 0 then {way} committed else 0],").unwrap();
    writeln!(out, "     [{}], true)", vec!["0"; n_oblig].join(", ")).unwrap();
    writeln!(out, "  | _, _ => ([], [], [], false)").unwrap();
}


/// Hand steps for the set-indexed LRU wrappers admitted
/// 2026-12-24 (SeqPlruCL SETS=4/WAYS=4, SetAssocLruCL
/// SETS=2/WAYS=4/PLRU=false/LANES=3): encoder SSA is
/// 6,530 / 16,850 assigns from pure-helper unrolling, the
/// same Lean-compile class as PseudoLruCL/TrueLruCL above.
/// Policy functions are the WAYS=4 specializations; the
/// wrapper timing is the source commit/once structure
/// (SeqPlruCL: capture pre-write state, update writes
/// plru_next(cur_state, ..) to the named set only;
/// SetAssocLruCL: per-set fold, single access then lanes
/// in order, untouched sets retain full state). Obligation
/// flags: assert = caller set index out of range (the
/// documented caller precondition), oob = pending/commit
/// or query set index out of range (SeqPlruCL oob capture
/// reads 0 and oob write is dropped; SetAssocLruCL oob
/// query reads the else-branch set, matching the encoder
/// array-read form), slot-lifecycle = call on a slot whose
/// boundary state is valid+consumed (unreachable from
/// init: boundary consumed is always 0), div-zero = the
/// helper shape that never fires. All differentially gated
/// by the corpus trace (Lean = encoder), obligation flags
/// included, as every generated step.
fn gen_seq_plru_step(out: &mut String) {
    writeln!(out, "private def bitAt (s i : Nat) : Nat := (s / 2 ^ i) % 2").unwrap();
    writeln!(out, "private def setBit (s i : Nat) (v : Bool) : Nat :=").unwrap();
    writeln!(out, "  if v then Nat.lor s (2 ^ i) else s - Nat.land s (2 ^ i)").unwrap();
    writeln!(out, "private def plruWay4 (s : Nat) : Nat :=").unwrap();
    writeln!(out, "  (if bitAt s 2 = 1 then 2 + bitAt s 1 else bitAt s 0)").unwrap();
    writeln!(out, "private def plruNext4 (s touch : Nat) : Nat :=").unwrap();
    writeln!(out, "  let t := touch % 4").unwrap();
    writeln!(out, "  let r := setBit (s % 8) 2 (t < 2)").unwrap();
    writeln!(out, "  if t < 2 then setBit r 0 (t % 2 = 0)").unwrap();
    writeln!(out, "  else setBit r 1 ((t - 2) % 2 = 0)").unwrap();
    writeln!(out, "def SeqPlruCL_step (state inputs : List Nat) :").unwrap();
    writeln!(out, "    List Nat × List Nat × List Nat × Bool :=").unwrap();
    writeln!(out, "  match state, inputs with").unwrap();
    writeln!(out, "  | [s0, s1, s2, s3, cur, av, ac, ap, uv, uc, upv, uph, ups, upw],").unwrap();
    writeln!(out, "    [acc, arg, csC, upd, uvalid, uhit, uset, uway, wayC] =>").unwrap();
    writeln!(out, "    let captured := if av != 0 then").unwrap();
    writeln!(out, "      (if ap = 0 then s0 else if ap = 1 then s1").unwrap();
    writeln!(out, "       else if ap = 2 then s2 else if ap = 3 then s3 else 0)").unwrap();
    writeln!(out, "      else cur").unwrap();
    writeln!(out, "    let touch := if uph != 0 then upw else plruWay4 cur").unwrap();
    writeln!(out, "    let written := plruNext4 cur touch").unwrap();
    for i in 0..4 {
        writeln!(out, "    let w{i} := if uv != 0 && upv != 0 && ups = {i} then written else s{i}").unwrap();
    }
    writeln!(out, "    let assertFlag := if (acc != 0 && arg >= 4) ||").unwrap();
    writeln!(out, "        (upd != 0 && uvalid != 0 && uset >= 4) then 1 else 0").unwrap();
    writeln!(out, "    let oobFlag := if (av != 0 && ap >= 4) ||").unwrap();
    writeln!(out, "        (uv != 0 && upv != 0 && ups >= 4) then 1 else 0").unwrap();
    writeln!(out, "    let slotFlag := if (acc != 0 && av != 0 && ac != 0) ||").unwrap();
    writeln!(out, "        (upd != 0 && uv != 0 && uc != 0) then 1 else 0").unwrap();
    writeln!(out, "    ([w0, w1, w2, w3, captured,").unwrap();
    writeln!(out, "      if acc != 0 then 1 else 0, 0, if acc != 0 then arg else ap,").unwrap();
    writeln!(out, "      if upd != 0 then 1 else 0, 0,").unwrap();
    writeln!(out, "      if upd != 0 then (if uvalid != 0 then 1 else 0) else upv,").unwrap();
    writeln!(out, "      if upd != 0 then (if uhit != 0 then 1 else 0) else uph,").unwrap();
    writeln!(out, "      if upd != 0 then uset else ups,").unwrap();
    writeln!(out, "      if upd != 0 then uway else upw],").unwrap();
    writeln!(out, "     [if csC != 0 then captured else 0,").unwrap();
    writeln!(out, "      if wayC != 0 then plruWay4 captured else 0],").unwrap();
    writeln!(out, "     [assertFlag, oobFlag, slotFlag], true)").unwrap();
    writeln!(out, "  | _, _ => ([], [], [], false)").unwrap();
}

fn gen_set_assoc_step(out: &mut String) {
    writeln!(out, "private def bitAt (s i : Nat) : Nat := (s / 2 ^ i) % 2").unwrap();
    writeln!(out, "private def setBit (s i : Nat) (v : Bool) : Nat :=").unwrap();
    writeln!(out, "  if v then Nat.lor s (2 ^ i) else s - Nat.land s (2 ^ i)").unwrap();
    writeln!(out, "private def pairBit (i j : Nat) : Nat :=").unwrap();
    writeln!(out, "  match i, j with").unwrap();
    writeln!(out, "  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2").unwrap();
    writeln!(out, "  | 1, 2 => 3 | 1, 3 => 4 | 2, 3 => 5").unwrap();
    writeln!(out, "  | _, _ => 0").unwrap();
    writeln!(out, "private def lruWay4 (s : Nat) : Nat :=").unwrap();
    writeln!(out, "  (List.range 4).foldl (fun acc i =>").unwrap();
    writeln!(out, "    let isLru := (List.range 4).all fun j =>").unwrap();
    writeln!(out, "      if j > i then bitAt s (pairBit i j) = 1").unwrap();
    writeln!(out, "      else if j < i then bitAt s (pairBit j i) = 0").unwrap();
    writeln!(out, "      else true").unwrap();
    writeln!(out, "    if isLru then Nat.lor acc i else acc) 0").unwrap();
    writeln!(out, "private def lruNext4 (s touch : Nat) : Nat :=").unwrap();
    writeln!(out, "  let t := touch % 4").unwrap();
    writeln!(out, "  (List.range 4).foldl (fun r j =>").unwrap();
    writeln!(out, "    if j > t then setBit r (pairBit t j) false").unwrap();
    writeln!(out, "    else if j < t then setBit r (pairBit j t) true").unwrap();
    writeln!(out, "    else r) (s % 64)").unwrap();
    writeln!(out, "def SetAssocLruCL_step (state inputs : List Nat) :").unwrap();
    writeln!(out, "    List Nat × List Nat × List Nat × Bool :=").unwrap();
    writeln!(out, "  match state, inputs with").unwrap();
    writeln!(out, "  | [s0, s1, av, ac, aset, atouch,").unwrap();
    writeln!(out, "     l0v, l0c, l0s, l0set, l0touch,").unwrap();
    writeln!(out, "     l1v, l1c, l1s, l1set, l1touch,").unwrap();
    writeln!(out, "     l2v, l2c, l2s, l2set, l2touch],").unwrap();
    writeln!(out, "    [acc, asetI, atouchI,").unwrap();
    writeln!(out, "     lc0, ls0, lset0, ltouch0,").unwrap();
    writeln!(out, "     lc1, ls1, lset1, ltouch1,").unwrap();
    writeln!(out, "     lc2, ls2, lset2, ltouch2,").unwrap();
    writeln!(out, "     srcC, srArg, wayC, wayArg] =>").unwrap();
    for set in 0..2 {
        writeln!(out, "    let a{set} := if av != 0 && aset = {set} then lruNext4 s{set} atouch else s{set}").unwrap();
        writeln!(out, "    let b{set} := if l0v != 0 && l0s != 0 && l0set = {set} then lruNext4 a{set} l0touch else a{set}").unwrap();
        writeln!(out, "    let c{set} := if l1v != 0 && l1s != 0 && l1set = {set} then lruNext4 b{set} l1touch else b{set}").unwrap();
        writeln!(out, "    let w{set} := if l2v != 0 && l2s != 0 && l2set = {set} then lruNext4 c{set} l2touch else c{set}").unwrap();
    }
    writeln!(out, "    let assertFlag := if (acc != 0 && asetI >= 2) ||").unwrap();
    writeln!(out, "        (lc0 != 0 && ls0 != 0 && lset0 >= 2) ||").unwrap();
    writeln!(out, "        (lc1 != 0 && ls1 != 0 && lset1 >= 2) ||").unwrap();
    writeln!(out, "        (lc2 != 0 && ls2 != 0 && lset2 >= 2) ||").unwrap();
    writeln!(out, "        (wayC != 0 && wayArg >= 2) ||").unwrap();
    writeln!(out, "        (srcC != 0 && srArg >= 2) then 1 else 0").unwrap();
    writeln!(out, "    let oobFlag := if (wayC != 0 && wayArg >= 2) ||").unwrap();
    writeln!(out, "        (srcC != 0 && srArg >= 2) then 1 else 0").unwrap();
    writeln!(out, "    let slotFlag := if (acc != 0 && av != 0 && ac != 0) ||").unwrap();
    writeln!(out, "        (lc0 != 0 && l0v != 0 && l0c != 0) ||").unwrap();
    writeln!(out, "        (lc1 != 0 && l1v != 0 && l1c != 0) ||").unwrap();
    writeln!(out, "        (lc2 != 0 && l2v != 0 && l2c != 0) then 1 else 0").unwrap();
    writeln!(out, "    ([w0, w1,").unwrap();
    writeln!(out, "      if acc != 0 then 1 else 0, 0,").unwrap();
    writeln!(out, "      if acc != 0 then asetI else aset,").unwrap();
    writeln!(out, "      if acc != 0 then atouchI else atouch,").unwrap();
    for i in 0..3 {
        writeln!(out, "      if lc{i} != 0 then 1 else 0, 0,").unwrap();
        writeln!(out, "      if lc{i} != 0 then (if ls{i} != 0 then 1 else 0) else l{i}s,").unwrap();
        writeln!(out, "      if lc{i} != 0 then lset{i} else l{i}set,").unwrap();
        let comma = if i < 2 { "," } else { "" };
        writeln!(out, "      if lc{i} != 0 then ltouch{i} else l{i}touch{comma}").unwrap();
    }
    writeln!(out, "     ],").unwrap();
    writeln!(out, "     [if srcC != 0 then (if srArg = 0 then w0 else w1) else 0,").unwrap();
    writeln!(out, "      if wayC != 0 then lruWay4 (if wayArg = 0 then w0 else w1) else 0],").unwrap();
    writeln!(out, "     [assertFlag, 0, oobFlag, slotFlag], true)").unwrap();
    writeln!(out, "  | _, _ => ([], [], [], false)").unwrap();
}

fn gen_component(name: &str, enc: &Encoded, out: &mut String) -> Result<(), String> {
    let ts = &enc.ts;
    let mut ctx = Ctx {
        index: BTreeMap::new(),
        sorts: BTreeMap::new(),
        locals: BTreeSet::new(),
        global_cse: BTreeMap::new(),
    };
    for v in ts.state.iter().chain(ts.inputs.iter()) {
        ctx.index.insert(v.name.clone(), ctx.index.len());
        ctx.sorts.insert(v.name.clone(), v.sort);
    }
    let step = augment_step(&ts.step);
    for a in &step {
        ctx.index.insert(a.target.clone(), ctx.index.len());
        ctx.sorts.insert(a.target.clone(), a.sort);
    }
    writeln!(out, "/-! ## {name}: state={} inputs={} step={} schedule={:?} -/",
        ts.state.len(), ts.inputs.len(), ts.step.len(), ts.schedule).unwrap();
    // Census leaves (boundary state leaves, classified by
    // encoder leaf naming; ghost leaves exact from Encoded).
    writeln!(out, "def {name}_leaves : List Leaf := [").unwrap();
    for (i, v) in ts.state.iter().enumerate() {
        writeln!(out, "  ⟨{i}, \"{}\", {}, none⟩,", esc(&v.name), leaf_class(&v.name, &enc.ghost_leaves)).unwrap();
    }
    writeln!(out, "]").unwrap();
    // Summaries from method pre/post snapshots.
    let state_id: BTreeMap<&str, usize> = ts.state.iter().enumerate().map(|(i, v)| (v.name.as_str(), i)).collect();
    writeln!(out, "def {name}_summaries : List (String × Summary) := [").unwrap();
    for m in &enc.methods {
        let reads: Vec<String> = m.pre.keys().filter_map(|k| state_id.get(k.as_str()).map(|i| format!("({i}, .stateRead)"))).collect();
        let writes: Vec<String> = m.post.keys().filter_map(|k| state_id.get(k.as_str()).map(|i| format!("({i}, .setWrite)"))).collect();
        writeln!(out, "  (\"{}\", {{ reads := [{}], writes := [{}] }}),",
            esc(&m.name), reads.join(", "), writes.join(", ")).unwrap();
    }
    writeln!(out, "]").unwrap();
    writeln!(out, "def {name}_actions : List String := [{}]",
        enc.schedule_dag.actions.iter().map(|a| format!("\"{}\"", esc(&a.display))).collect::<Vec<_>>().join(", ")).unwrap();
    writeln!(out, "def {name}_edges : List Edge := [{}]",
        enc.schedule_dag.edges.iter().map(|(a, b)| format!("({a}, {b})")).collect::<Vec<_>>().join(", ")).unwrap();
    writeln!(out, "def {name}_order : List Nat := [{}]",
        enc.schedule_dag.order.iter().map(|i| i.to_string()).collect::<Vec<_>>().join(", ")).unwrap();
    // Init.
    let init_map: BTreeMap<&str, &Expr> = ts.init.iter().map(|(n, e)| (n.as_str(), e)).collect();
    let mut init_vals = Vec::new();
    for v in &ts.state {
        let e = init_map.get(v.name.as_str()).ok_or_else(|| format!("{name}: no init for {}", v.name))?;
        init_vals.push(ctx.to_nat(e)?);
    }
    writeln!(out, "def {name}_init : List Nat := [{}]", init_vals.join(", ")).unwrap();
    if name == "PseudoLruCL" || name == "TrueLruCL" || name == "SeqPlruCL" || name == "SetAssocLruCL" {
        match name {
            "SeqPlruCL" => gen_seq_plru_step(out),
            "SetAssocLruCL" => gen_set_assoc_step(out),
            _ => gen_lru_step(name, out),
        }
        // Registry entry (shared tail below via early return
        // is not possible; fall through with step defined).
        let names = |v: &[String]| v.iter().map(|n| format!("\"{}\"", esc(n))).collect::<Vec<_>>().join(", ");
        writeln!(out, "def comp_{name} : CorpusComp where").unwrap();
        writeln!(out, "  name := \"{name}\"").unwrap();
        writeln!(out, "  init := {name}_init").unwrap();
        writeln!(out, "  step := {name}_step").unwrap();
        writeln!(out, "  stateNames := [{}]", names(&ts.state.iter().map(|v| v.name.clone()).collect::<Vec<_>>())).unwrap();
        writeln!(out, "  inputNames := [{}]", names(&ts.inputs.iter().map(|v| v.name.clone()).collect::<Vec<_>>())).unwrap();
        writeln!(out, "  outputNames := [{}]", names(&ts.outputs.iter().map(|(n, _)| n.clone()).collect::<Vec<_>>())).unwrap();
        writeln!(out, "  obligationNames := [{}]", names(&ts.obligation_classes())).unwrap();
        writeln!(out, "  leaves := {name}_leaves").unwrap();
        writeln!(out, "  summaries := {name}_summaries").unwrap();
        writeln!(out, "  actions := {name}_actions").unwrap();
        writeln!(out, "  edges := {name}_edges").unwrap();
        writeln!(out, "  order := {name}_order").unwrap();
        writeln!(out).unwrap();
        return Ok(());
    }
    // Global CSE prelude: shared subexpressions over
    // boundary state/inputs only, computed once per tick.
    let all_exprs: Vec<&Expr> = step.iter().map(|a| &a.expr)
        .chain(ts.next_state.iter().map(|(_, e)| e))
        .chain(ts.outputs.iter().map(|(_, e)| e))
        .chain(ts.obligations.iter().map(|(_, e)| e))
        .chain(ts.constraints.iter()).collect();
    let step_targets: BTreeSet<String> = step.iter().map(|a| a.target.clone()).collect();
    writeln!(out, "private def {name}_cse (env : Array Nat) : Array Nat :=").unwrap();
    let (global_selected, global_names) =
        cse_lets(&ctx, &all_exprs, &step_targets, "gcse", 8, 3, out)?;
    let convs: Vec<String> = global_names.iter().map(|(n, sort)| match sort {
        Sort::Bool => format!("(if {n} then 1 else 0)"),
        Sort::Bv(_) => n.clone(),
        Sort::Int => format!("(Int.emod {n} {}).toNat", pow2(128)),
    }).collect();
    writeln!(out, "  #[{}]", convs.join(", ")).unwrap();
    for (i, (n, sort)) in global_names.iter().enumerate() {
        ctx.global_cse.insert(n.clone(), (i, *sort));
    }
    // Chunked SSA step.
    let nchunks = (step.len() + CHUNK - 1) / CHUNK;
    for (ci, chunk) in step.chunks(CHUNK).enumerate() {
        writeln!(out, "private def {name}_chunk{ci} (env cseEnv : Array Nat) : Array Nat :=").unwrap();
        ctx.locals.clear();
        let forbidden: BTreeSet<String> = chunk.iter().map(|a| a.target.clone()).collect();
        let owned: Vec<Expr> = chunk.iter().map(|a| replace_cse(&a.expr, &global_selected)).collect();
        let exprs: Vec<&Expr> = owned.iter().collect();
        let (selected, _) = cse_lets(&ctx, &exprs, &forbidden, "cse", 5, 2, out)?;
        for (a, e) in chunk.iter().zip(owned.iter()) {
            let idx = ctx.index[&a.target];
            writeln!(out, "  let x{idx} := {}", ctx.expr(&replace_cse(e, &selected))?).unwrap();
            ctx.locals.insert(a.target.clone());
        }
        write!(out, "  env").unwrap();
        for a in chunk {
            // Push the typed local converted back to Nat env form.
            let idx = ctx.index[&a.target];
            let conv = match a.sort {
                Sort::Bool => format!("(if x{idx} then 1 else 0)"),
                Sort::Bv(_) => format!("x{idx}"),
                Sort::Int => format!("(Int.emod x{idx} {}).toNat", pow2(128)),
            };
            write!(out, " |>.push {conv}").unwrap();
        }
        writeln!(out).unwrap();
    }
    ctx.locals.clear();
    writeln!(out, "def {name}_step (state inputs : List Nat) :").unwrap();
    writeln!(out, "    List Nat × List Nat × List Nat × Bool :=").unwrap();
    writeln!(out, "  let env := (state ++ inputs).toArray").unwrap();
    writeln!(out, "  let cseEnv := {name}_cse env").unwrap();
    for ci in 0..nchunks {
        writeln!(out, "  let env := {name}_chunk{ci} env cseEnv").unwrap();
    }
    let final_owned: Vec<Expr> = ts.next_state.iter().map(|(_, e)| e)
        .chain(ts.outputs.iter().map(|(_, e)| e))
        .chain(ts.obligations.iter().map(|(_, e)| e))
        .chain(ts.constraints.iter())
        .map(|e| replace_cse(e, &global_selected)).collect();
    let final_exprs: Vec<&Expr> = final_owned.iter().collect();
    let (selected, _) = cse_lets(&ctx, &final_exprs, &BTreeSet::new(), "cse", 5, 2, out)?;
    let (n_next, n_out, n_ob) = (ts.next_state.len(), ts.outputs.len(), ts.obligations.len());
    let next: Result<Vec<_>, _> = final_owned[..n_next].iter().map(|e| ctx.to_nat(&replace_cse(e, &selected))).collect();
    let outputs: Result<Vec<_>, _> = final_owned[n_next..n_next + n_out].iter().map(|e| ctx.to_nat(&replace_cse(e, &selected))).collect();
    let oblig: Result<Vec<_>, _> = final_owned[n_next + n_out..n_next + n_out + n_ob].iter().map(|e| ctx.to_nat(&replace_cse(e, &selected))).collect();
    let legal = if ts.constraints.is_empty() {
        "true".to_string()
    } else {
        let parts: Result<Vec<_>, _> = final_owned[n_next + n_out + n_ob..].iter().map(|e| ctx.expr(&replace_cse(e, &selected))).collect();
        format!("({})", parts?.join(" && "))
    };
    writeln!(out, "  ([{}], [{}], [{}], {legal})",
        next?.join(", "), outputs?.join(", "), oblig?.join(", ")).unwrap();
    // Registry entry.
    let names = |v: &[String]| v.iter().map(|n| format!("\"{}\"", esc(n))).collect::<Vec<_>>().join(", ");
    writeln!(out, "def comp_{name} : CorpusComp where").unwrap();
    writeln!(out, "  name := \"{name}\"").unwrap();
    writeln!(out, "  init := {name}_init").unwrap();
    writeln!(out, "  step := {name}_step").unwrap();
    writeln!(out, "  stateNames := [{}]", names(&ts.state.iter().map(|v| v.name.clone()).collect::<Vec<_>>())).unwrap();
    writeln!(out, "  inputNames := [{}]", names(&ts.inputs.iter().map(|v| v.name.clone()).collect::<Vec<_>>())).unwrap();
    writeln!(out, "  outputNames := [{}]", names(&ts.outputs.iter().map(|(n, _)| n.clone()).collect::<Vec<_>>())).unwrap();
    writeln!(out, "  obligationNames := [{}]", names(&ts.obligation_classes())).unwrap();
    writeln!(out, "  leaves := {name}_leaves").unwrap();
    writeln!(out, "  summaries := {name}_summaries").unwrap();
    writeln!(out, "  actions := {name}_actions").unwrap();
    writeln!(out, "  edges := {name}_edges").unwrap();
    writeln!(out, "  order := {name}_order").unwrap();
    writeln!(out).unwrap();
    Ok(())
}

const COMMON: &str = r#"import RatchetFormalLean.ClSemantics

/-!
Tier 3 corpus instantiation (generated; do not edit —
regenerate via `cargo test -p ratchet-formal --test
tier3_corpus -- --nocapture`, byte-compared in the suite).

Every encoded corpus component instantiated over the
general CL semantics census/schedule types: boundary leaf
census (`Cl.Leaf`), method summaries (`Cl.Summary` from
encoder pre/post snapshots), schedule actions/edges/order
(derived DAG inputs), and the tick step as chunked SSA
functions mirroring encoder `Expr::eval` semantics
(Bool/BV-width/Int, SMT div/rem totalization).

Encoder-derived breadth mechanism: the gate proves
Lean = encoder per component; simulator leg only where
the ledger in `docs/FORMAL_TIER3_CORPUS.md` says gated.
FpDivSqrtCL encodes since the bounded-unroll loop-bound
obligation (2026-12-24) and is instantiated like every
other corpus component.
-/

namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl

def toSignedW (w : Nat) (v : Nat) : Int :=
  if w > 0 && v >= 2 ^ (w - 1) then (v : Int) - 2 ^ w else v

def toSigned128 (v : Nat) : Int := toSignedW 128 v

def sdivW (w : Nat) (x y : Nat) : Nat :=
  let sx := toSignedW w x
  let sy := toSignedW w y
  if sy = 0 then (if sx < 0 then 1 else 2 ^ w - 1)
  else (Int.emod (sx / sy) (2 ^ w)).toNat

def sremW (w : Nat) (x y : Nat) : Nat :=
  let sx := toSignedW w x
  let sy := toSignedW w y
  if sy = 0 then x
  else (Int.emod (sx % sy) (2 ^ w)).toNat

def ashrW (w : Nat) (x y : Nat) : Nat :=
  let sx := toSignedW w x
  if y >= w then (if sx < 0 then 2 ^ w - 1 else 0)
  else (Int.emod (Int.ediv sx (2 ^ y)) (2 ^ w)).toNat

def sextW (fromW toW : Nat) (v : Nat) : Nat :=
  if fromW > 0 && v >= 2 ^ (fromW - 1)
  then v + (2 ^ toW - 2 ^ fromW) else v

/-- One corpus instantiation: census + schedule inputs +
tick step (next state, outputs, obligation flags, legal). -/
structure CorpusComp where
  name : String
  init : List Nat
  step : List Nat → List Nat →
    List Nat × List Nat × List Nat × Bool
  stateNames : List String
  inputNames : List String
  outputNames : List String
  obligationNames : List String
  leaves : List Leaf
  summaries : List (String × Summary)
  actions : List String
  edges : List Edge
  order : List Nat

"#;

/// Generate Lean corpus modules: (relative path, content)
/// for the common helpers, one module per encoded component,
/// and the registry. Refused entries are named in the
/// registry, never omitted silently.
pub fn generate_corpus_files() -> Result<Vec<(String, String)>, String> {
    let mut files = vec![(
        "RatchetFormalLean/CorpusCommon.lean".to_string(),
        format!("{COMMON}\nend RatchetFormalLean.Corpus\n"),
    )];
    let mut comps = Vec::new();
    let mut refused = Vec::new();
    for entry in STDLIB_CORPUS {
        match encode_corpus_entry(entry) {
            Ok(enc) => {
                let mut out = String::from(
                    "import RatchetFormalLean.CorpusCommon\n\nset_option maxHeartbeats 1000000\nset_option maxRecDepth 10000\nset_option linter.unusedVariables false\nnamespace RatchetFormalLean.Corpus\n\nopen RatchetFormalLean.Cl\n\n",
                );
                gen_component(entry.name, &enc, &mut out)
                    .map_err(|e| format!("{}: {e}", entry.name))?;
                out.push_str("end RatchetFormalLean.Corpus\n");
                files.push((format!("RatchetFormalLean/Corpus/{}.lean", entry.name), out));
                comps.push(entry.name);
            }
            Err(e) => refused.push(format!("{}: {e}", entry.name)),
        }
    }
    let mut reg = String::new();
    for n in &comps {
        writeln!(reg, "import RatchetFormalLean.Corpus.{n}").unwrap();
    }
    reg.push_str("\nnamespace RatchetFormalLean.Corpus\n\n");
    writeln!(reg, "def components : List CorpusComp := [{}]",
        comps.iter().map(|n| format!("comp_{n}")).collect::<Vec<_>>().join(", ")).unwrap();
    for r in &refused {
        writeln!(reg, "-- refused-named: {r}").unwrap();
    }
    reg.push_str("\nend RatchetFormalLean.Corpus\n");
    files.push(("RatchetFormalLean/Corpus.lean".to_string(), reg));
    Ok(files)
}
