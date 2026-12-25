import RatchetFormalLean.Corpus.PipeValidCL
import RatchetFormalLean.Corpus.PipeReadyCL
import RatchetFormalLean.Corpus.PipeQueueCL
import RatchetFormalLean.Corpus.NormalQueueCL
import RatchetFormalLean.Corpus.IncrStage
import RatchetFormalLean.Corpus.SinkCL
import RatchetFormalLean.Corpus.FetchCL
import RatchetFormalLean.Corpus.RetireSinkCL

/-!
Tier 3 binding/proofs breadth: Lean proofs for the
remaining corpus contracts, bound to the per-action
corpus bodies (the differential-gated instantiations).
`s post : Nat → Nat` is the extended-census snapshot at
the callee schedule point / immediately after the callee
action body; leaf indices are census-computed in the
Rust binding table (`tier3_breadth.rs`), which also gates
the transcribed readiness (`ok`) formula against the
encoder method summary string exactly.

Generic readiness algebra is stated over snapshot leaves
(generic in count/capacity and slot bits); the generated
VCs are the corpus specializations (queue depth 4, sink
capacity 64 in the contract literals). Schedule-point
invariants (slot-free after COMMIT, sink ready, fetch
redir coherence) are hypotheses of the generated VCs;
their reachability is discharged SMT-side in the
differential leg (auto-invariant + commit snapshot
equations; fetch coherence inductive, sink ready
invariant), named in `docs/FORMAL_TIER3_PROOFS.md`.
-/

namespace RatchetFormalLean.BreadthProofs

open RatchetFormalLean.Corpus

/-! ## Generic readiness algebra -/

/-- Slot-set readiness: invalid-or-consumed. -/
theorem slot_free_iff (valid consumed : Bool) :
    ((!valid) || consumed) = true ↔
      (¬ valid = true ∨ consumed = true) := by
  cases valid <;> cases consumed <;> simp

/-- Slot-consume readiness: valid and unconsumed. -/
theorem slot_consume_iff (valid consumed : Bool) :
    (valid && (!consumed)) = true ↔
      (valid = true ∧ ¬ consumed = true) := by
  cases valid <;> cases consumed <;> simp

/-- Queue deq readiness under a free pop slot, generic
in the count: `ok` is exactly `count > 0`. -/
theorem queue_deq_ready_iff (count : Nat)
    (popValid popConsumed : Bool)
    (hfree : popValid = false ∨ popConsumed = true) :
    ((count != 0) && ((!popValid) || popConsumed)) = true ↔
      count > 0 := by
  cases hfree with
  | inl h => simp [h]; omega
  | inr h => simp [h]; omega

/-- NormalQueue enq readiness under a free push slot,
generic in count/capacity/pop-valid. -/
theorem normal_enq_ready_iff (count cap : Nat)
    (popValid pushValid pushConsumed : Bool)
    (hfree : pushValid = false ∨ pushConsumed = true) :
    ((decide (count < cap) || popValid) &&
      ((!pushValid) || pushConsumed)) = true ↔
      (count < cap ∨ popValid = true) := by
  cases hfree with
  | inl h => simp [h]
  | inr h => simp [h]

/-- Sink recv readiness under ready + non-full log
(capacity readiness, D1 decision 2026-12-25) + free
req slot. -/
theorem sink_ready (ready : Bool) (count : Nat)
    (reqValid reqConsumed : Bool)
    (hready : ready = true)
    (hcount : count < 64)
    (hfree : reqValid = false ∨ reqConsumed = true) :
    (ready && decide (count < 64) &&
      ((!reqValid) || reqConsumed)) = true := by
  cases hfree with
  | inl h => simp [hready, hcount, h]
  | inr h => simp [hready, hcount, h]

/-! ## Per-component action-body post lemmas

Each lemma extracts the setter/consume effect from the
generated per-action corpus body at the called input;
the generated VC proof scripts consume these so the
step equation is never vacuous, even where the ensures
mentions only `ok`. -/

theorem pipeValid_enq_post_valid (s post : Nat → Nat)
    (h : s 5 = 1)
    (hstep : (PipeValidCL_actionBodies.get ⟨0, by decide⟩).toAction.run s
      = .ok post) :
    post 0 = 1 := by
  simp [PipeValidCL_actionBodies, ActionBody.toAction, h] at hstep
  rw [← hstep]; simp [ActionBody.applyWrites]

theorem pipeValid_deq_ret (s post : Nat → Nat)
    (h : s 3 = 1)
    (hstep : (PipeValidCL_actionBodies.get ⟨1, by decide⟩).toAction.run s
      = .ok post) :
    post 7 = s 2 % 18446744073709551616 := by
  simp [PipeValidCL_actionBodies, ActionBody.toAction, h] at hstep
  rw [← hstep]; simp [ActionBody.applyWrites]

theorem pipeReady_enq_post_valid (s post : Nat → Nat)
    (h : s 3 = 1)
    (hstep : (PipeReadyCL_actionBodies.get ⟨0, by decide⟩).toAction.run s
      = .ok post) :
    post 0 = 1 := by
  simp [PipeReadyCL_actionBodies, ActionBody.toAction, h] at hstep
  rw [← hstep]; simp [ActionBody.applyWrites]

theorem pipeReady_deq_ret (s post : Nat → Nat)
    (h : s 5 = 1)
    (hstep : (PipeReadyCL_actionBodies.get ⟨1, by decide⟩).toAction.run s
      = .ok post) :
    post 7 = s 2 % 18446744073709551616 := by
  simp [PipeReadyCL_actionBodies, ActionBody.toAction, h] at hstep
  rw [← hstep]; simp [ActionBody.applyWrites]

theorem pipeQueue_deq_post_pop_valid (s post : Nat → Nat)
    (h : s 18 = 1)
    (hstep : (PipeQueueCL_actionBodies.get ⟨1, by decide⟩).toAction.run s
      = .ok post) :
    post 14 = 1 := by
  simp [PipeQueueCL_actionBodies, ActionBody.toAction, h] at hstep
  rw [← hstep]; simp [ActionBody.applyWrites]

theorem normalQueue_enq_post_push_valid (s post : Nat → Nat)
    (h : s 19 = 1)
    (hstep : (NormalQueueCL_actionBodies.get ⟨0, by decide⟩).toAction.run s
      = .ok post) :
    post 11 = 1 := by
  simp [NormalQueueCL_actionBodies, ActionBody.toAction, h] at hstep
  rw [← hstep]; simp [ActionBody.applyWrites]

theorem normalQueue_deq_post_pop_valid (s post : Nat → Nat)
    (h : s 18 = 1)
    (hstep : (NormalQueueCL_actionBodies.get ⟨1, by decide⟩).toAction.run s
      = .ok post) :
    post 14 = 1 := by
  simp [NormalQueueCL_actionBodies, ActionBody.toAction, h] at hstep
  rw [← hstep]; simp [ActionBody.applyWrites]

theorem incrStage_recv_post_valid (s post : Nat → Nat)
    (h : s 9 = 1)
    (hstep : (IncrStage_actionBodies.get ⟨0, by decide⟩).toAction.run s
      = .ok post) :
    post 1 = 1 := by
  simp [IncrStage_actionBodies, ActionBody.toAction, h] at hstep
  rw [← hstep]; simp [ActionBody.applyWrites]

theorem sink_recv_post_valid (s post : Nat → Nat)
    (h : s 71 = 1)
    (hstep : (SinkCL_actionBodies.get ⟨0, by decide⟩).toAction.run s
      = .ok post) :
    post 0 = 1 := by
  simp [SinkCL_actionBodies, ActionBody.toAction, h] at hstep
  rw [← hstep]; simp [ActionBody.applyWrites]

theorem fetch_redirect_post_valid (s post : Nat → Nat)
    (h : s 18 = 1)
    (hstep : (FetchCL_actionBodies.get ⟨0, by decide⟩).toAction.run s
      = .ok post) :
    post 15 = 1 := by
  simp [FetchCL_actionBodies, ActionBody.toAction, h] at hstep
  rw [← hstep]; simp [ActionBody.applyWrites]

theorem retireSink_recv_post_valid (s post : Nat → Nat)
    (h : s 135 = 1)
    (hstep : (RetireSinkCL_actionBodies.get ⟨0, by decide⟩).toAction.run s
      = .ok post) :
    post 0 = 1 := by
  simp [RetireSinkCL_actionBodies, ActionBody.toAction, h] at hstep
  rw [← hstep]; simp [ActionBody.applyWrites]

/-! ## Negative controls (mutated ensures are false) -/

/-- Mutated PipeValid enq ensures (post slot invalid). -/
theorem pipeValid_enq_mutated_ensures_false
    (s post : Nat → Nat) (h : s 5 = 1)
    (hstep : (PipeValidCL_actionBodies.get ⟨0, by decide⟩).toAction.run s
      = .ok post) :
    ¬ post 0 = 0 := by
  have h1 := pipeValid_enq_post_valid s post h hstep
  omega

/-- Mutated PipeValid deq ensures (ret is payload + 1
modulo the payload width). -/
theorem pipeValid_deq_mutated_ensures_false
    (s post : Nat → Nat) (h : s 3 = 1)
    (hstep : (PipeValidCL_actionBodies.get ⟨1, by decide⟩).toAction.run s
      = .ok post) :
    ¬ post 7 = (s 2 + 1) % 18446744073709551616 := by
  have h1 := pipeValid_deq_ret s post h hstep
  rw [h1]
  have hlt : s 2 % 18446744073709551616
      < 18446744073709551616 :=
    Nat.mod_lt _ (by omega)
  by_cases hc : s 2 % 18446744073709551616
      = 18446744073709551615
  · have h2 : (s 2 + 1) % 18446744073709551616 = 0 := by
      have h3 : s 2 % 18446744073709551616 + 1
          = 18446744073709551616 := by omega
      rw [Nat.add_mod, h3]
    rw [h2, hc]
    omega
  · have h2 : (s 2 + 1) % 18446744073709551616
        = s 2 % 18446744073709551616 + 1 := by
      rw [Nat.add_mod]
      have h3 : (s 2 % 18446744073709551616 + 1)
          % 18446744073709551616
          = s 2 % 18446744073709551616 + 1 :=
        Nat.mod_eq_of_lt (by omega)
      simpa using h3
    rw [h2]
    omega

/-- Mutated queue deq ensures (ok is count = 0) under a
free pop slot. -/
theorem queue_deq_mutated_ensures_false (count : Nat)
    (popValid popConsumed : Bool)
    (hfree : popValid = false ∨ popConsumed = true)
    (hpos : count > 0) :
    ¬ (((count != 0) && ((!popValid) || popConsumed)) = true ↔
      count = 0) := by
  have h := (queue_deq_ready_iff count popValid popConsumed
    hfree).mpr hpos
  intro hmut
  have h0 : count = 0 := hmut.mp h
  omega

/-- Mutated sink ensures (ok is false) under ready +
free req slot. -/
theorem sink_mutated_ensures_false
    (ready : Bool) (count : Nat)
    (reqValid reqConsumed : Bool)
    (hready : ready = true)
    (hcount : count < 64)
    (hfree : reqValid = false ∨ reqConsumed = true) :
    ¬ (ready && decide (count < 64) &&
      ((!reqValid) || reqConsumed)) = false := by
  have h := sink_ready ready count reqValid reqConsumed
    hready hcount hfree
  simp [h]

end RatchetFormalLean.BreadthProofs
