import Smt
import Adopt.Fragment
import RatchetFormalLean.GeneratedVc

/-!
lean-smt adoption: generated-VC leaf-abstracted conjuncts
discharged by lean-smt `smt` (cvc5 CPC reconstruction,
kernel-checked proof term, axiom gate in `check.sh`).

Each goal is one arithmetic/Bool conjunct of a generated
VC (`formal-lean/RatchetFormalLean/GeneratedVc.lean`,
breadth VCs in `GeneratedBreadthVc.lean`) with state
leaves abstracted to `Nat`/`Int`/`Bool` binders — exactly
the probe's adopted class. The full VCs remain
`lean`-proven in `formal-lean/`; these are additional
reconstructed discharges of their leaf conjuncts, never a
replacement verdict and never counted separately in
corpus counts. Differential: the same statements are
discharged pair-required through the DIY translator
(`formal-lean-xlate/Xlate/Goals.lean`, `lean+smt` class);
agreement of the two paths is the gate, recorded in
`docs/FORMAL_TIER3_TRANSLATOR.md` adoption addendum.

Spec definitions are the generated ones
(`GeneratedVc.queueHasRoomSpec` etc.), proved equivalent
to the hand-written spike definitions in
`GeneratedVcGate.lean`, so no hand-mirrored statement can
drift from the generated VC.
-/

open RatchetFormalLean.GeneratedVc

namespace RatchetFormalLean.Adopt.Conjuncts

/-- BypassQueue enq VC, room conjunct: requires
`queueHasRoomSpec count cap`, ensures `queueRoomSpec ≥ 1`.
DIY differential: `enq_room`. -/
theorem enq_room (count cap : Nat)
    (h : queueHasRoomSpec count cap) :
    1 ≤ queueRoomSpec count cap := by
  unfold queueHasRoomSpec queueRoomSpec at *
  smt [h]

/-- BypassQueue deq VC, nonempty conjunct.
DIY differential: `deq_nonempty`. -/
theorem deq_nonempty (count : Nat)
    (h : queueNonemptySpec count) :
    count - 1 < count := by
  unfold queueNonemptySpec at h
  smt [h]

/-- BypassQueue enq/deq VC, ghost hist conjunct
(`post = pre + 1` enq / `post = pre - 1` deq), Int leaves.
DIY differential: `deq_hist`. -/
theorem hist_step (pre post : Int) (h : post = pre + 1) :
    post - 1 = pre := by
  smt [h]

/-- CcFifo enq VC, fifo-room conjunct at corpus depth 4.
DIY differential: `ccfifo_fifo_room`. -/
theorem ccfifo_fifo_room (count : Nat)
    (h : fifoHasRoom count 4) :
    count + 1 ≤ 4 := by
  unfold fifoHasRoom at h
  smt [h]

/-- CcFifo enq VC, batch conjunct: `batchHasRoom` +
`batchGrew` bounds the post batch length.
DIY differential: `ccfifo_batch`. -/
theorem ccfifo_batch (pre post : Int)
    (hroom : batchHasRoom pre) (hgrew : batchGrew pre post) :
    post ≤ 1 := by
  unfold batchHasRoom batchGrew at *
  smt [hroom, hgrew]

/-- Arbiter recv VC, index conjunct at corpus N=4.
DIY differential: `arbiter_index`. -/
theorem arbiter_index (idx : Nat)
    (h : indexInRange idx 4) :
    idx + 1 ≤ 4 := by
  unfold indexInRange at h
  smt [h]

/-- Arbiter recv VC, slot-free conjunct, Bool leaves.
DIY differential: `arbiter_slot_free`. -/
theorem arbiter_slot_free (valid consumed : Bool)
    (h : slotFree valid consumed) :
    (!valid || consumed) = true := by
  unfold slotFree at h
  smt [h]

/-- Breadth queue deq VC (PipeQueue/NormalQueue) readiness
conjunct, leaves abstracted from census slots
(count = s 10, pop valid/consumed = s 14/s 15 ≠ 0) under
the schedule-point slot-free invariant.
DIY differential: `breadth_queue_deq_ready`. -/
theorem breadth_queue_deq_ready (count : Nat)
    (popValid popConsumed : Bool)
    (hfree : popValid = false ∨ popConsumed = true) :
    (((count != 0) && (!popValid || popConsumed)) = true) ↔
      count > 0 := by
  smt [hfree]

/-- Breadth NormalQueue enq VC readiness conjunct
(count = s 10, push valid/consumed = s 11/s 12 ≠ 0,
pop valid = s 14 ≠ 0) under slot-free invariant.
DIY differential: `breadth_normal_enq_ready`. -/
theorem breadth_normal_enq_ready (count : Nat)
    (pushValid pushConsumed popValid : Bool)
    (hfree : pushValid = false ∨ pushConsumed = true) :
    (((decide (count < 4) || popValid) &&
        (!pushValid || pushConsumed)) = true) ↔
      (count < 4 ∨ popValid = true) := by
  smt [hfree]

/-- Breadth Sink/RetireSink recv VC requires conjunct
(count = s 4 / s 5, bound 64).
DIY differential: `breadth_sink_room`. -/
theorem breadth_sink_room (count : Nat) (h : count < 64) :
    count + 1 ≤ 64 := by
  smt [h]

end RatchetFormalLean.Adopt.Conjuncts

open RatchetFormalLean.Adopt.Conjuncts

#adopt_check enq_room
#adopt_check deq_nonempty
#adopt_check hist_step
#adopt_check ccfifo_fifo_room
#adopt_check ccfifo_batch
#adopt_check arbiter_index
#adopt_check arbiter_slot_free
#adopt_check breadth_queue_deq_ready
#adopt_check breadth_normal_enq_ready
#adopt_check breadth_sink_room
