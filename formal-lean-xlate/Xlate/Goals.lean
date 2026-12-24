import Xlate.Translate
import RatchetFormalLean.BypassQueue

/-!
Acceptance goals for the Tier 3 step 5 translator. Each
theorem statement is translated by `#smt_query` into
`queries/<name>.smt2` (negated goal; UNSAT = holds) plus
named obligation queries. The proofs here are irrelevant to
the translator (statement only) and exist so the goals are
honest theorems, not `sorry` placeholders. Discharge is
pair-required z3+cvc5 via the Rust formal layer
(`crates/ratchet-formal/tests/tier3_translator.rs`).

Groups:
1. lean-smt probe failure set (BV commutativity, BV mux,
   BV64 overflow, tail-relation mod).
2. Spike arithmetic conjuncts, leaf-abstracted (enq room,
   deq hist), through the Tier 1/2 spec definitions as
   `define-fun`.
3. Fragment coverage: bounded quantification unrolled,
   guarded division obligations, signed BV division.
4. Negative controls: weakened spec (SAT witness),
   unguarded division (obligation SAT, verdict not claimed).
-/

open RatchetFormalLean.BypassQueue

namespace RatchetFormalLean.Xlate.Goals

/-! ## 1. Probe failure set -/

theorem bv8_add_comm (x y : BitVec 8) : x + y = y + x := by
  exact BitVec.add_comm x y

theorem bv32_mux (c : Bool) (x y : BitVec 32) :
    (if c then x else y) = x ∨ (if c then x else y) = y := by
  cases c <;> simp

theorem bv64_overflow (x : BitVec 64) (h : x.ult 100) :
    (x + 1).ult 101 = true := by
  have h' : x.toNat < 100 := by
    simpa [BitVec.ult] using h
  have : (x + 1).toNat < 101 := by
    rw [BitVec.toNat_add]
    simp [Nat.mod_eq_of_lt (show x.toNat + 1 < 2 ^ 64 by omega)]
    omega
  simpa [BitVec.ult] using this

/-- Tail-relation mod shape from `QueueInvariant` (with its
bound conjuncts `head < n`, `count ≤ n`, `tail < n`): the
probe's reconstruction failure. Obligation: `n ≠ 0`.
Without the bounds the SMT query is solver-Unknown
(measured: z3 timeout at 120 s, cvc5 timeout at 15 s);
with them it discharges in milliseconds. See
docs/FORMAL_TIER3_TRANSLATOR.md. -/
theorem tail_mod (n head count tail : Nat) (_hn : 0 < n)
    (_hhead : head < n) (_hcount : count ≤ n) (_htail : tail < n)
    (hrel : tail = (head + count) % n) :
    (tail + 1) % n = (head + (count + 1)) % n :=
  tail_push hrel

/-! ## 2. Spike conjuncts, leaf-abstracted -/

/-- enq_vc arithmetic conjunct: `queueHasRoom` requires,
`queueRoom ≥ 1` ensures, spec definitions as define-fun. -/
theorem enq_room (count cap : Nat) (h : queueHasRoom count cap) :
    1 ≤ queueRoom count cap := by
  unfold queueHasRoom queueRoom at *
  omega

/-- deq_vc ghost conjunct, leaf-abstracted: hist equation
through the pop adjustment. -/
theorem deq_hist (count : Nat) (hist : Int)
    (h : hist = (count : Int) + 1) : hist - 1 = (count : Int) := by
  omega

/-- deq nonempty conjunct, leaf-abstracted. -/
theorem deq_nonempty (count : Nat) (h : queueNonempty count) :
    count - 1 < count := by
  unfold queueNonempty at h
  omega

/-! ## 3. Fragment coverage -/

/-- A lane-indexed spec, for bounded quantification. -/
def laneRoom (i count cap : Nat) : Prop := count + i < cap

theorem bounded_forall (count cap : Nat)
    (h : ∀ i, i < 4 → laneRoom i count cap) :
    count + 3 < cap := h 3 (by decide)

theorem bounded_exists (count : Nat)
    (h : ∃ i, i < 4 ∧ i = count) : count < 4 := by
  obtain ⟨i, hi, rfl⟩ := h
  exact hi

theorem guarded_div_nat (a d : Nat) (hd : 0 < d) : a % d < d :=
  Nat.mod_lt a hd

theorem guarded_div_int (a b : Int) (hb : b ≠ 0) : 0 ≤ a % b :=
  Int.emod_nonneg a hb

/-- Signed BV division: divisor-nonzero and sdiv-no-overflow
obligations, both discharged under the hypotheses. -/
theorem bv_sdiv_guard (x y : BitVec 64) (_hy : y ≠ 0)
    (_hovf : ¬ (x = 9223372036854775808#64 ∧
               y = 18446744073709551615#64)) :
    x.sdiv y = x.sdiv y := rfl

/-! ## 4. Negative controls -/

/-- Weakened spec: must come back SAT with a witness. Stated
as a proposition definition (it is false, so it cannot be a
theorem); the translator reads the statement either way. -/
def weakened_room : Prop :=
  ∀ count cap : Nat, queueHasRoom count cap → 2 ≤ queueRoom count cap

/-- Unguarded division: the goal holds under Lean total
semantics, but the divisor-nonzero obligation is SAT, so no
verdict is claimed for it. -/
def unguarded_div : Prop :=
  ∀ a d : Nat, a % d ≤ a

#smt_query "queries/bv8_add_comm" bv8_add_comm
#smt_query "queries/bv32_mux" bv32_mux
#smt_query "queries/bv64_overflow" bv64_overflow
#smt_query "queries/tail_mod" tail_mod
#smt_query "queries/enq_room" enq_room
#smt_query "queries/deq_hist" deq_hist
#smt_query "queries/deq_nonempty" deq_nonempty
#smt_query "queries/bounded_forall" bounded_forall
#smt_query "queries/bounded_exists" bounded_exists
#smt_query "queries/guarded_div_nat" guarded_div_nat
#smt_query "queries/guarded_div_int" guarded_div_int
#smt_query "queries/bv_sdiv_guard" bv_sdiv_guard
#smt_query "queries/weakened_room" weakened_room
#smt_query "queries/unguarded_div" unguarded_div

end RatchetFormalLean.Xlate.Goals
