# Formal Tier 3 — Lean proof workflow

How a contract gets a Lean-discharged verdict, how it is
reviewed, and how it appears in verdict records alongside
SMT-discharged verdicts. Companion to
`docs/FORMAL_TIER3_SPIKE.md` (spike verdict/measurement) and
`docs/FORMAL_C2.md` (contract surface, composition theorem).
CI wiring for this workflow landed with this document.

## Discharge classes

Every formal verdict names exactly one discharge class:

| Class | Meaning | Trusted base |
|---|---|---|
| `smt` | SMT-LIB query, pair-required agreement (any two independent engines, ruling 2026-12-25; default z3+cvc5) | encoder, agreeing engines |
| `lean` | Lean proof term, kernel-checked | Lean kernel, semantics encoding, listed axioms |
| `axiom` | assumed, not discharged (`#[axiom]`) | the axiom itself, listed |
| `lean+smt` | same contract discharged both ways, agreement recorded | union of both |

A `lean` verdict is never counted as SMT-proven, and vice
versa. Summary counts keep classes separate; a combined
"proven" count must name its classes.

## Workflow: contract to Lean verdict

1. **Spec definition.** The property is a named Lean
   definition in `formal-lean/RatchetFormalLean/`, mirroring
   the contract as written in Rust. If the Rust contract and
   the Lean spec can drift, the differential gate (step 3)
   is what catches it; hand-mirroring without a gate is not
   a verdict.
2. **VC statement.** The proof obligation is stated in C2
   composition form, `I ∧ R ⇒ E`, with pre/post snapshots at
   the callee's schedule point and `ok` = derived readiness,
   so Lean- and SMT-discharged contracts compose identically.
   VC generation machinery landed 2026-12-24
   (`docs/FORMAL_TIER3_VCGEN.md`): generated VCs come
   from the same `Contract` object as the SMT discharge plus a reviewed
   census leaf binding table; hand-written VCs remain legal
   and the verdict record says which form was used.
3. **Differential gate before proof counts.** The Lean
   semantics slice is executed against simulator + encoder
   traces for the component; disagreement stops the verdict.
   A proof about a semantics that disagrees with the model
   is worse than no proof.
4. **Proof script.** In `formal-lean/`, built by
   `lake build`. No `sorry`: the axiom gate
   (`formal-lean/check_axioms.sh`, run in CI) fails on
   `sorryAx` or any axiom outside
   `{propext, Classical.choice, Quot.sound}`. A genuinely
   needed new axiom is a ruling, recorded in the verdict,
   and added to the allowlist in the same change — never
   silently.
5. **Axiom listing.** One `#print axioms` line per verdict
   theorem in `formal-lean/AxiomGate.lean`; CI output shows
   the list. The verdict record copies it.
6. **Budget naming.** Proof build time is part of the
   verdict record. A proof that exceeds its stated budget
   (default: clean `lake build` of `formal-lean/` under
   120 s in CI) is tabled by name like an SMT Unknown, not
   merged as a slow green.

## Review discipline

Contracts and spec definitions are reviewed; proofs are
kernel-checked, not reviewed line by line. Review therefore
concentrates on: spec definition vs Rust contract fidelity,
VC statement form (schedule point, readiness, projection),
differential gate coverage, and axiom list. A change to any
of those is a verdict change and re-runs the gates.

## Verdict record shape

In verdict docs and the ledger, a Lean-discharged entry
records:

```
<Component>.<contract>: lean-proven
  spec: <Lean definition name>
  vc: hand-written | generated
  axioms: [propext, Classical.choice, Quot.sound]
  differential: <cycles/traces, agreement>
  build: <clean lake build time>
  smt: also proven (pair-required) | not attempted | Unknown
```

Assumed (`axiom` class) entries keep the existing
`axioms [...]` listing discipline from Tier 2 and never
count as proven in any class.

## CI

The `lean` CI job installs the pinned toolchain
(`formal-lean/lean-toolchain`, cached), runs `lake build`,
the axiom gate, and the differential replay against the
committed trace. It is required-green: measured clean build
is seconds, so skip-with-lines applies only to local runs
without a toolchain (`formal-lean/check.sh`), not to CI.

## Addendum 2026-12-24 — lean-smt adoption

lean-smt is adopted for Int-class leaf-abstracted goals
only (probe verdict, `docs/FORMAL_TIER3_LEANSMT_PROBE.md`),
in the opt-in package `formal-lean-adopt/` — deliberately
not in the default build or the CI `lean` job
(dependency weight 602 jobs / ~811 MB / ~7 min cold,
measured in the probe). Run
`formal-lean-adopt/check.sh` explicitly, or the formal
suite with `RATCHET_FORMAL_LEAN_ADOPT=1`.

Discharge class: `lean`. The `smt` tactic reconstructs
the cvc5 CPC proof into a Lean proof term; the kernel
checks it and the axiom gate enforces the same allowlist
`{propext, Classical.choice, Quot.sound}` — no
`autoSMTSorry` trusted-oracle mode is adopted, and a
reconstructed conjunct is never counted as a corpus
verdict (the full generated VCs already carry `lean`
verdicts in `formal-lean/`; adoption discharges their
leaf-abstracted conjuncts as an additional path).

Fragment boundary is enforced before discharge by
`#adopt_check` (`Adopt/Fragment.lean`): `Nat`/`Int`/`Bool`
leaf binders only; BitVec, State/Option/function/dependent
binders, and division/modulo refuse by name. Those goals
belong to the DIY translator (`lean+smt`) or a Lean proof.
