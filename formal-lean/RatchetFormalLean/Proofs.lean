import RatchetFormalLean.CcFifo
import RatchetFormalLean.Arbiter

/-!
Tier 3 step 7: Lean proofs of generated VCs, generic in
the component parameters (CcFifo depth, Arbiter requester
count/index). The generated VCs in `GeneratedVc.lean` are
the corpus specializations (depth 4, N = 4) discharged
from these theorems. See `docs/FORMAL_TIER3_PROOFS.md`.
-/

namespace RatchetFormalLean.Proofs

open RatchetFormalLean.Cl

/-- CcFifo enq, generic depth: room in the FIFO and room
in the push batch imply acceptance and batch growth by
one. -/
theorem ccfifo_enq_vc_generic (depth : Nat)
    (pre post : CcFifo.State) (v : Nat)
    (hcount : pre.count < depth)
    (hroom : pre.pushBatch.len + 1 ≤ pre.pushBatch.cap)
    (hstep : (CcFifo.enqAction depth).run
      { pre with inEnq := some v } = .ok post) :
    post.outEnqOk = true ∧
      post.pushBatch.len = pre.pushBatch.len + 1 := by
  obtain ⟨b, hb⟩ := Batch.push_ok_of_room (b := pre.pushBatch)
    (v := v) (by simp [Batch.roomFor, hroom])
  have hrun : (CcFifo.enqAction depth).run
        { pre with inEnq := some v } =
      .ok { { pre with inEnq := some v, pushBatch := b }
              with outEnqOk := true } := by
    simp [CcFifo.enqAction, tryCall, derivedRdy, Except.map, hb, hcount,
      Batch.roomFor, hroom]
  rw [hrun] at hstep
  obtain rfl := Except.ok.inj hstep
  exact ⟨rfl, Batch.push_len hb⟩

/-- Arbiter recv, generic requester count/index: a free
slot accepts, becomes valid, and every other slot is
framed. -/
theorem arbiter_recv_vc_generic (n idx : Nat)
    (pre post : Arbiter.State) (v : Nat)
    (_hidx : idx < n)
    (hfree : (pre.req idx).valid = false ∨
      (pre.req idx).consumed = true)
    (hstep : (Arbiter.recvAction idx).run
      { pre with inRecv := fun i =>
          if i = idx then some v else none } = .ok post) :
    post.outRecvOk idx = true ∧
      (post.req idx).valid = true ∧
      ∀ j, j ≠ idx →
        (post.req j).valid = (pre.req j).valid ∧
        (post.req j).consumed = (pre.req j).consumed := by
  have hfreeB : (pre.req idx).freeForSet = true := by
    cases hv : (pre.req idx).valid <;>
      cases hc : (pre.req idx).consumed <;>
      simp [Slot.freeForSet, hv, hc] at hfree ⊢
  obtain ⟨slot, hset, hvalid, _hcons, _hpay⟩ :=
    Slot.set_ok_of_free (s := pre.req idx) (v := v) hfreeB
  have hrun : (Arbiter.recvAction idx).run
        { pre with inRecv := fun i =>
            if i = idx then some v else none } =
      .ok { { pre with
              inRecv := fun i =>
                if i = idx then some v else none,
              req := Arbiter.updateReq pre.req idx slot }
              with outRecvOk := fun j =>
                if j = idx then true else pre.outRecvOk j } := by
    simp [Arbiter.recvAction, tryCall, derivedRdy, Except.map, hset,
      hfreeB]
  rw [hrun] at hstep
  obtain rfl := Except.ok.inj hstep
  refine ⟨by simp, ?_, ?_⟩
  · simp [Arbiter.updateReq, hvalid]
  · intro j hj
    simp [Arbiter.updateReq, hj]

/-! Negative controls: mutated ensures are false on the
initial-state instance, so the proofs above are not
vacuous and a contract mutation breaks discharge. -/

/-- Mutated CcFifo ensures (batch grows by two) is false
for an accepted enq from init. -/
theorem ccfifo_enq_mutated_ensures_false (v : Nat) :
    ¬ ∃ post,
      (CcFifo.enqAction 4).run
          { CcFifo.init 4 with inEnq := some v } =
        .ok post ∧
      post.pushBatch.len =
        (CcFifo.init 4).pushBatch.len + 2 := by
  rintro ⟨post, hstep, hmut⟩
  have h := ccfifo_enq_vc_generic 4 (CcFifo.init 4) post v
    (by simp [CcFifo.init])
    (by simp [CcFifo.init, Batch.len])
    hstep
  simp [CcFifo.init, Batch.len] at h hmut
  omega

/-- Mutated Arbiter ensures (slot stays invalid) is false
for an accepted recv from init. -/
theorem arbiter_recv_mutated_ensures_false (v : Nat) :
    ¬ ∃ post,
      (Arbiter.recvAction 0).run
          { Arbiter.init .fixedPriority with
            inRecv := fun i =>
              if i = 0 then some v else none } =
        .ok post ∧
      (post.req 0).valid = false := by
  rintro ⟨post, hstep, hmut⟩
  have h := arbiter_recv_vc_generic 4 0
    (Arbiter.init .fixedPriority) post v (by omega)
    (by simp [Arbiter.init]) hstep
  simp [hmut] at h

end RatchetFormalLean.Proofs
