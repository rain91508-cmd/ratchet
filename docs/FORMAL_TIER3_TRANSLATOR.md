# Formal Tier 3 step 5 — Lean-spec fragment translator

2026-12-24. DIY translator for the defined spec fragment,
per the lean-smt probe verdict
(`docs/FORMAL_TIER3_LEANSMT_PROBE.md`): lean-smt covers
Int-class leaf-abstracted goals with reconstruction, but
VC-shaped goals fail translation and the BV64 fragment is
unsolved there. This translator covers the fragment below
and discharges pair-required; trust is named, no proof
reconstruction is claimed.

## Shape

- `formal-lean-xlate/` — separate Lake package (opt-in;
  Lean core only, no Mathlib, no lean-smt dependency, so
  the probe's 602-job/811 MB weight stays out of every
  default build). Depends only on `formal-lean/`.
- `Xlate/Translate.lean` — elaborator command
  `#smt_query "queries/<name>" <theorem>`. It translates
  the theorem *statement* (proof term never inspected)
  to SMT-LIB asserting the negated goal
  (`queries/<name>.smt2`, goal as `define-fun lean_goal`),
  plus one obligation query per named side condition
  (`queries/<name>.obl<i>.smt2`: hypotheses asserted,
  guard negated). Out-of-fragment constructs are an
  elaboration error naming the exact construct.
- Discharge: `SolverConfig::check_smtlib` in
  `ratchet-formal` — same capability gate, pair-required
  z3+cvc5 agreement, absent-solver skip discipline, and
  timeout-as-Unknown as encoder queries. Acceptance test:
  `crates/ratchet-formal/tests/tier3_translator.rs`
  (regenerates queries + refusal gates when a Lean
  toolchain is present, skip-with-lines otherwise;
  committed queries discharge either way).
- CI: the `lean` job runs `formal-lean-xlate/check.sh`
  (build + refusal gates). Solver discharge runs in the
  formal suite where solvers are configured.

Choice of elaborator over Rust-over-spec-IR: the Lean
statement is the single source of truth, so there is no
hand-mirrored IR to drift from the spec as written. The
trusted base is this elaborator (statement fidelity), the
solver pair, and the leaf-binding discipline of whoever
states the goal (step 3 VC generation owns producing
leaf-abstracted goals from contracts; until then goals
are hand-stated and the verdict record says so).

## Fragment

- Leaf binders `Nat` / `Int` / `Bool` / `BitVec w`
  (literal `w`); hypothesis binders `Prop`. `Nat` encodes
  as SMT `Int` + `>= 0`; truncated subtraction as `ite`.
- `+ - *`, unary `- ~ !`, `&& || ^^^` on `BitVec`/`Bool`,
  ordered/equality comparisons incl. `BitVec.ult/ule/
  slt/sle`, `ite`/`cond`, `And/Or/Not/Iff`, implication,
  `decide`, `==`/`!=`, literal-amount shifts,
  `signExtend`/`zeroExtend` to literal width, casts
  `Int.ofNat`, `Nat.cast` to `Int`, `Int.toNat`,
  `Int.natAbs`, `abs`.
- Division/modulo with exact Lean total semantics:
  `x / 0 = 0`, `x % 0 = x` (SMT `bvudiv` by zero is
  all-ones and Int `div` by zero is unspecified, so the
  zero guard is load-bearing); `Int` division is
  Euclidean, matching SMT `div`/`mod` directly. A
  non-literal divisor additionally generates a named
  `divisor-nonzero` obligation (plus `sdiv-no-overflow`
  for signed `BitVec` division, the Tier 2 side
  condition). Obligations are proven under the goal's
  hypotheses, never assumed; a verdict is claimed only
  when main query and every obligation discharge.
- Bounded quantification unrolled, cap 1024 (Tier 2
  discipline): `∀ i, i < k → P i`,
  `∀ i, lo ≤ i ∧ i < hi → P i`, `∃` duals, literal bounds.
- Named spec definitions: fully applied, non-recursive
  `def`s over leaf parameters emit `define-fun`
  `spec__<source>__<body-hash>`, mirroring the Tier 2
  encoder. Division obligations inside a spec body are
  instantiated at the call site with actual arguments.
- Logic selection mirrors the encoder (`QF_BV`, `QF_LIA`,
  `QF_NIA`, `QF_AUFBVLIA/NIA`).

Refused by name (never silently abstracted): state/record
binders (`State`, `Option`, any non-leaf type), function
binders, dependent/universe binders, unbounded
quantifiers, recursive definitions (incl. `brecOn`-
compiled), structure projections, partial application,
symbolic shift amounts/widths, `Nat` bitwise ops,
theorems used as terms, metavariables.

## Verdict class and trust accounting

Every discharge through this translator is `lean+smt`
per `docs/FORMAL_TIER3_WORKFLOW.md`, in the specific
sense: Lean-stated spec, SMT-trusted discharge. It is
not a `lean` verdict (no kernel-checked proof term is
produced or checked; the goal theorem may even be
`sorry`-proved without affecting translation, which is
why the axiom gate remains the discipline for `lean`
claims), and not an `smt` verdict (the spec source is
the Lean definition, not the Rust contract encoding).
Counts keep the class separate. Where the same contract
also has a kernel-checked Lean proof and an encoder SMT
discharge, the record names all three legs.

## Acceptance evidence (2026-12-24, pair-required)

All queries UNSAT on both solvers, each leg ≤ 0.15 s:

1. Probe failure set: BV8 add commutativity, BV32 mux,
   BV64 overflow (`x ult 100 → x+1 ult 101`),
   tail-relation mod with `QueueInvariant` bound
   conjuncts + divisor-nonzero obligation.
2. Spike conjuncts leaf-abstracted: enq room
   (`queueHasRoom → queueRoom ≥ 1`, spec define-fun),
   deq hist equation, deq nonempty. Full `enq_vc` /
   `deq_vc` / `step_inv` / commit-conjunct goals refuse
   by name: binder `s` of non-leaf type
   `RatchetFormalLean.BypassQueue.State` — the exact
   construct lean-smt failed on (`Option` universe
   error), named here instead of mistranslated.
3. Differential vs encoder: xor-UNSAT for enq_room
   (encoder `Expr`/`FunDef` spec over Int leaves) and
   BV8 commutativity; planted mutations (bound 1→2,
   addend replaced) xor-SAT on both solvers.
4. Negative controls: weakened room spec SAT with
   witness on both solvers; unguarded division main
   query UNSAT but obligation SAT, so no verdict claimed.
   Refusal set (9 goals: State ×4, Option, unbounded
   quantifier, recursive spec, dependent binder,
   function binder) each refuses with its named message,
   gated in `check.sh`.
5. Fragment coverage beyond the gates: bounded
   forall/exists unrolled through a lane spec, guarded
   Nat/Int division obligations, signed BV division
   with both obligations.

Named limitation, measured: the tail-relation mod
*without* the invariant bound conjuncts is
solver-Unknown (z3 timeout at 120 s, cvc5 at 15 s,
both with direct `mod` encoding and with a
quotient/remainder encoding). With bounds it discharges
in ~0.06–0.14 s. Unbounded symbolic-mod goals therefore
need either the bounds in the statement (the invariant
provides them) or a Lean proof; the translator does not
invent bounds.

## Remaining price

The +2–4 pw estimate is spent on the fragment above.
Remaining, separable:

- Leaf-binding integration with step 3 VC generation
  (goals generated from contracts instead of hand-stated;
  the `lean_goal` define-fun shape is the interface).
- Wider fragment on demand: `BitVec.extract`/concat,
  `BitVec.toNat` (bv2nat logic support varies), symbolic
  shifts via BV amount conversion, array/family leaves
  as bounded-quantifier bodies over leaf families.
- Corpus verdicts: none changed by this landing; the
  acceptance goals are new `lean+smt` entries only.
  Applying the translator to corpus contracts waits on
  step 3/4 (VC generation + spec surface).
