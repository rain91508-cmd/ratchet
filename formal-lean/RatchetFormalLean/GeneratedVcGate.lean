import RatchetFormalLean.GeneratedVc

/-!
Tier 3 step 3 gate theorems for VC generation
(`docs/FORMAL_TIER3_VCGEN.md`): generated spec
definitions are equivalent to the hand-written spike
spec definitions, and the mutated enq ensures
(`hist + 2`) is false on a concrete reachable instance,
so the generated VC is not vacuously dischargeable.
-/

namespace RatchetFormalLean.GeneratedVcGate

open RatchetFormalLean

theorem queueHasRoomSpec_iff (count cap : Nat) :
    GeneratedVc.queueHasRoomSpec count cap ↔
      BypassQueue.queueHasRoom count cap :=
  Iff.rfl

theorem queueRoomSpec_eq (count cap : Nat) :
    GeneratedVc.queueRoomSpec count cap =
      BypassQueue.queueRoom count cap :=
  rfl

theorem queueNonemptySpec_iff (count : Nat) :
    GeneratedVc.queueNonemptySpec count ↔
      BypassQueue.queueNonempty count :=
  Iff.rfl

/-- Negative control: with the ghost conjunct mutated to
`post(hist) = hist + 2`, the enq ensures fails on the
initial state with an accepted enq. The unmutated
generated VC is `GeneratedVc.BypassQueue.enq_vc_generated`. -/
theorem enq_mutated_ensures_false :
    ¬ ((BypassQueue.enqPhase 4
          (BypassQueue.commit 4 BypassQueue.init)
          (some 0)).1.hist =
        (BypassQueue.commit 4 BypassQueue.init).hist + 2) := by
  simp [BypassQueue.enqPhase, BypassQueue.commit,
    BypassQueue.init]

end RatchetFormalLean.GeneratedVcGate
