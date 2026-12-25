# Tier 3 step 1 — lean-smt probe

2026-12-24. Probe code: `formal-lean-probe/` (separate Lake
package; spike `formal-lean/` untouched, build re-verified).
Question: can existing Lean→SMT translation discharge our
goals, making a DIY translator unnecessary?

## Setup measured

- lean-smt `no_mathlib` branch rev `0f95973` (main is
  `412049c`, "Update to v4.37.0"); deps lean-auto v4.37.0,
  lean-cvc5 `25ee3a8`, quote4 v4.37.0. **No Mathlib pull**
  on `no_mathlib`.
- Builds and runs on pinned spike toolchain **v4.37.1**
  (upstream pins v4.37.0; patch delta compatible).
- Dependency weight: 602 build jobs, ~7 min wall cold,
  811 MB `.lake`. Solver: cvc5 via lean-cvc5 FFI for
  `smt`; z3 4.15.5 external for lean-auto trusted mode.
- Hypotheses must be passed explicitly (`smt [h]`);
  bare `smt` does not use local hypotheses.

## Results (reconstruction = cvc5 CPC replayed in Lean)

| Goal | `smt` (reconstructed) | Axioms |
|---|---|---|
| Int/Nat arithmetic (3 goals) | PASS | clean |
| queueRoom conjunct, leaves abstracted | PASS | clean |
| BV concrete negated add | PASS | clean |
| BV `smtUDiv` ule | PASS | clean |
| BV64 `ult` bound | PASS | clean |
| BV8 add commutativity (also negated form) | FAIL, unsolved goals left | sorryAx in failed term |
| BV32 mux (if-then-else) disjunction | FAIL, unsolved goals | — |
| BV64 overflow `x+1 ≠ 0` under ult | FAIL, unsolved goals | — |
| Tail relation with `% n` (mod) | FAIL, reconstruction error (real-arithmetic term) | — |
| Full `enq_vc` / `deq_vc` / `step_inv` | FAIL, translation error: incorrect number of universe levels `Option` | — |
| enq_vc arithmetic conjunct mentioning `commit n s` | FAIL, same Option translation error | — |
| Full enq_vc with `smt +mono` | FAIL, INCOMPLETE | — |

lean-auto + z3 trusted mode (`auto.smt.trust`): Int goal,
BV commutativity, and the commit-mentioning conjunct all
discharge, with warning and `autoSMTSorry` in the axiom
list — trust is named, never silent, but it is trust.

## Verdict

**Adopt for Int-class leaf-abstracted goals only;
trusted-oracle-only beyond that; DIY translator still
needed for our fragment.** Reasoning:

1. Reconstruction works and axioms are clean exactly where
   goals are first-order arithmetic over abstract leaves —
   the queue-count class. That is real, usable capability.
2. It does not reach our actual VC shape: any goal
   mentioning `State`/`commit`/`step` (Option-carrying
   semantics terms) fails translation before solving.
   VC generation would have to abstract leaves first —
   which is precisely the leaf-binding machinery of
   Tier 3 step 3, after which goals look like row 1–2.
3. BV reconstruction is partial in the exact places corpus
   contracts live: commutativity, mux, overflow fail;
   concrete/ult/div-ule pass. Our BV64-leaf fragment is
   not covered.
4. Trusted mode covers more (incl. BV comm, commit terms)
   at `autoSMTSorry` cost — acceptable only as a named
   oracle verdict class, never counted as proven, same
   discipline as `#[axiom]`.

Revised translator price: unchanged **+2–4 pw** for a
fragment translator (BV + leaf-bound VC goals → SMT-LIB,
pair-required, refuse-by-name). lean-smt adoption does
not retire it; it gives an Int-class reconstructed path
and a trusted-oracle path in the interim. Dependency
cost (602 jobs / 811 MB / ~7 min cold) argues against
putting lean-smt in the default build; keep probe package
separate, opt-in.

No corpus verdict changes. Spike proofs untouched.

## Addendum 2026-12-24 — adoption landed

The adopt-for-Int-class verdict is implemented in
`formal-lean-adopt/` (opt-in package, same pinned
lean-smt rev `0f95973`, toolchain v4.37.1): fragment
checker `#adopt_check` refusing BV/VC-shaped/modulo
goals by name, 10 generated-VC leaf conjuncts discharged
with reconstruction and clean axioms, differential
pair-required discharge of the same statements through
the DIY translator. Trusted-oracle mode remains
unadopted. See workflow/translator addenda.
