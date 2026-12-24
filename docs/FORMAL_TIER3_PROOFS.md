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
TopCL.send          lean-proven (addendum below)
  generic: Proofs.top_send_vc_generic, any base/limit
  vc: GeneratedVc.Top.send_vc_generated
  smt: callee contract also proven (pair-required)
Remaining corpus    tabled by name at this tranche;
  closed by the breadth addendum below (11/11).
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

Per-component binding tables + proofs over the landed
corpus instantiations (done, breadth addendum below);
generic-parameter proofs where
SMT discharge is per-instance (the generic theorems here
cover depth/N/base/limit variation the SMT side checks
at the corpus specialization only).

## Addendum 2026-12-24: TopCL hierarchy binding + proof

Hierarchy snapshot binding design: the forwarded `send`
interface's callee is BypassQueueCL.deq, but its schedule
point is inside the flattened tick. `Top.preSend s` is
the snapshot after COMMIT + source.send_once +
stage.up_process + stage.up_send (bypass enq), before the
external deq pseudo-action; `pre` binds that snapshot,
`post` the tick boundary, and `attempt` binds the
external input through `Top.step s attempt` (not a free
Bool — the CcFifo binding-defect shape).
`Top.step_deq_decomp` proves the tick is exactly
snapshot-then-deq; `Top.preSend_preserves` carries
attempt/base/limit through the snapshot (generic in
base/limit); `Top.preSend_queueInvariant` transports the
boundary queue invariant to the snapshot with
pop/bypassed clear (COMMIT clears, source/stage do not
touch the queue, up_send is the enq phase), so the VC
invariant is reachable, not vacuous.

Verdict: `GeneratedVc.Top.send_vc_generated` lean-proven
from `Proofs.top_send_vc_generic` (any base/limit),
axiom gate extended (allowlist unchanged). SMT
differential: same callee Contract object discharges
pair-required proven + non-vacuous in
`vcgen_differential_smt_vs_generated` (Top case); counts
never conflated. Negative controls:
`Proofs.top_send_mutated_ensures_false` (hist - 2) and
the generated-goal mutation assertion in
`vcgen_mutation_negative_control`.

## Addendum 2026-12-24: binding/proofs breadth (remaining contracts)

All remaining corpus contracts now have census-computed
binding tables, generated VCs, and Lean proofs.
Binding tables live in `crates/ratchet-formal/tests/tier3_breadth.rs`:
leaf indices are computed from the encoder
state/input/output census (extended-census order), the
action-body index from the encoder action programs, and
the transcribed readiness (`ok`) formula is gated
against the encoder method-summary readiness string
exactly (drift fails the suite naming the contract).
Generated VCs: `formal-lean/RatchetFormalLean/GeneratedBreadthVc.lean`
(byte-compared); proofs: `BreadthProofs.lean` (generic
readiness algebra over snapshot leaves — generic in
count/capacity/slot bits — plus per-component
action-body post lemmas over the differential-gated
per-action corpus bodies). Snapshot `s` is the
extended-census state at the callee schedule point,
`post` immediately after the callee action body;
`called` binds through the callee input leaf, never a
free Bool (the CcFifo binding-defect shape).

```text
PipeValidCL.enq     lean-proven (generated VC)
PipeValidCL.deq     lean-proven (generated VC, ret = payload)
PipeReadyCL.enq     lean-proven (generated VC)
PipeReadyCL.deq     lean-proven (generated VC, ret = payload)
PipeQueueCL.deq     lean-proven (generated VC, ok ↔ count > 0)
NormalQueueCL.enq   lean-proven (generated VC, ok ↔ count < 4 ∨ pop valid)
NormalQueueCL.deq   lean-proven (generated VC, ok ↔ count > 0)
IncrStage.recv_req  lean-proven (generated VC, ok ↔ req free)
SinkCL.recv         lean-proven (generated VC, ok under ready + req free)
FetchCL.redirect    lean-proven (generated VC, ok under redir free)
RetireSinkCL.recv   lean-proven (generated VC, ok under req free)
```

Ledger reconciles: 15 contracts on the
contract-carrying corpus components = 4 previously
lean-proven (BypassQueue enq/deq, CcFifo enq, Arbiter
recv; TopCL.send is the forwarded BypassQueue deq
contract, not a sixteenth) + 11 breadth. No contract
tabled. Discharge class `lean`, axiom gate extended
(generic theorems, negative controls, and all 11
generated VCs; allowlist unchanged). Same contracts
SMT-proven pair-required + non-vacuous in
`breadth_differential_smt_vs_generated`; counts never
conflated.

Schedule-point invariants are VC hypotheses, with
reachability discharged SMT-side in the differential
leg: queue pop/push slot-free and sink/retire req-free
follow from auto-invariant + COMMIT snapshot equations
(discharge with no extra invariant), sink `ready` is
the named invariant, fetch redir coherence
(`valid → consumed`) is inductive (C2 gate). The Lean
VCs are conditional on exactly those facts, as the
CcFifo batch-capacity and Top snapshot invariants are.

Machinery fix en route: vcgen refused Bool/Prop
equality ensures (`ok == (count > 0)`) as a type
mismatch; it now emits the iff form
`(ok = true) ↔ prop`, asserted in the differential
test for the four readiness-characterization contracts.

Negative controls: mutated ensures false in Lean
(slot-set post-invalid, consume ret payload+1, queue
deq ok ↔ count = 0, sink ok = false) and mutated
PipeValid enq ensures SAT SMT-side with the generated
goal changed.
