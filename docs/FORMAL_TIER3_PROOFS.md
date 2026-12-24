# Formal Tier 3 step 7 — corpus proof coverage (start tranche)

Landed 2026-12-24. Lean proofs for the generated VCs that
were statement-only after step 3, generic in the component
parameters. Proofs: `formal-lean/RatchetFormalLean/Proofs.lean`;
generated specializations in `GeneratedVc.lean` are theorems
discharged from them. Discharge class `lean`, never counted
as SMT-proven; the same contracts remain SMT-proven
pair-required (differential test `vcgen_differential_smt_vs_generated`).

## Binding correction found by proof attempt

The step-3 CcFifo VC was false as stated: `attempt = true`
was not bound to the enq input (`inEnq = none` instance:
post = pre, ensures false), and the push-batch capacity was
unconstrained (`cap = 0` instance: not ready, ensures
false). The binding table now binds `inEnq := some v` and
carries `pre.pushBatch.cap = 1` (the init capacity) in the
invariant. Contract, requires, and ensures are unchanged;
this is a leaf-binding fix, not a weakening. It is exactly
the failure mode the step-3 doc named for statement-only
VCs: a wrong binding is caught where the VC is discharged.

## Ledger

```text
BypassQueueCL.enq   lean-proven (step 3, generated VC, N=4;
                    hand VC generic in n)
BypassQueueCL.deq   lean-proven (step 3, generated VC, N=4;
                    hand VC generic in n)
CcFifoCL.enq        lean-proven (step 7)
  generic: Proofs.ccfifo_enq_vc_generic, any depth,
           count < depth, batch len + 1 <= cap
  vc: GeneratedVc.CcFifo.enq_vc_generated (depth 4)
  axioms: [propext, Classical.choice, Quot.sound]
  smt: also proven (pair-required, non-vacuous)
ArbiterCL.recv      lean-proven (step 7)
  generic: Proofs.arbiter_recv_vc_generic, any n and idx
           (idx < n), slot free; frame for all j != idx
  vc: GeneratedVc.Arbiter.recv_vc_generated (N = 4,
      frame conjuncts 0..3 from the generic frame)
  axioms: [propext, Quot.sound]
  smt: also proven (pair-required, non-vacuous)
TopCL (hierarchy)   tabled by name: semantics instantiated
  and differential-gated (step 2), but no contract binding
  table yet; hierarchy VC needs snapshot bindings across
  flattened actions (forwarded deq / bypass enq schedule
  points). Obstacle is binding-table design, not proof.
Remaining corpus    tabled by name: no semantics
  instantiation yet (corpus instantiation stream); no VC
  can be stated over real tick behavior until then.
```

## Negative controls

- `Proofs.ccfifo_enq_mutated_ensures_false`: mutated
  ensures (batch grows by two) is false for an accepted
  enq from init.
- `Proofs.arbiter_recv_mutated_ensures_false`: mutated
  ensures (slot stays invalid) is false for an accepted
  recv from init.
- Existing step-3 mutation control (BypassQueue hist + 2)
  unchanged. Axiom gate extended with all six new verdict
  theorems; allowlist `{propext, Classical.choice,
  Quot.sound}`.

## Remaining

TopCL binding table + VC; per-component binding tables as
corpus instantiation lands; generic-parameter proofs where
SMT discharge is per-instance (the two generic theorems
here already cover depth/N variation the SMT side checks
at the corpus specialization only).
