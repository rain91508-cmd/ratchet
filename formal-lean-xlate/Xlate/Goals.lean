import Xlate.Translate
import RatchetFormalLean.BypassQueue
import RatchetFormalLean.GeneratedVc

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
5. Widening (2026-12-24): extract/concat, `toNat`/`toInt`
   bit-sum, `setWidth`, symbolic-`Nat`/`BitVec` shifts,
   plus weakened controls and equality-pinning proposition
   definitions for the encoder xor-differential.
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

/-! ## 5. Widening: extract/concat, toNat/toInt, shifts -/

theorem bv_extract_concat (x y : BitVec 8) :
    (x ++ y).extractLsb 15 8 = x ∧ (x ++ y).extractLsb 7 0 = y := by
  constructor <;> grind

theorem bv_concat_extract (x : BitVec 16) :
    x.extractLsb 15 8 ++ x.extractLsb 7 0 = x := by grind

/-- Out-of-range extract bits read zero (full Lean
semantics, not the SMT extract domain). -/
theorem bv_extract_oob (x : BitVec 8) :
    x.extractLsb 11 4 = BitVec.zeroExtend 8 (x.extractLsb 7 4) := by
  symm; grind

theorem bv_toNat_lt (x : BitVec 8) : x.toNat < 256 := x.isLt

theorem bv_toNat_inj (x y : BitVec 8) (h : x.toNat = y.toNat) :
    x = y := BitVec.eq_of_toNat_eq h

theorem bv_toInt_range (x : BitVec 8) :
    -128 ≤ x.toInt ∧ x.toInt < 128 :=
  ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩

theorem bv_setWidth (x : BitVec 8) :
    BitVec.setWidth 4 x = x.extractLsb 3 0 ∧
    BitVec.setWidth 16 x = BitVec.zeroExtend 16 x := by
  constructor <;> grind

/-- Symbolic `Nat` shift amounts past the width fill zero. -/
theorem bv_shift_nat_ge (x : BitVec 8) (n : Nat) (h : 8 ≤ n) :
    x <<< n = 0 ∧ x >>> n = 0 := by
  constructor <;> grind

theorem bv_shift_nat_add (x : BitVec 8) (n m : Nat) :
    x <<< (n + m) = (x <<< n) <<< m := BitVec.shiftLeft_add x n m

/-- Symbolic `BitVec` shift amount, and its `toNat` form
(the amount conversion the widening encodes). -/
theorem bv_shift_bv_amount (x n : BitVec 8) :
    x <<< n = x <<< n.toNat := rfl

/-- Arithmetic shift past the width fills with the sign. -/
theorem bv_sshiftRight_ge (x : BitVec 8) (n : Nat) (h : 8 ≤ n) :
    x.sshiftRight n = 0 ∨ x.sshiftRight n = -1 := by
  cases hm : x.msb with
  | false =>
    left
    rw [BitVec.sshiftRight_eq_of_msb_false hm]
    grind
  | true =>
    right
    rw [BitVec.sshiftRight_eq_of_msb_true hm]
    have hz : (~~~x) >>> n = 0 := by grind
    rw [hz]
    decide

/-- Equality-pinning proposition definitions for the
encoder xor-differential (false as stated, so the xor
pins the encoding value, not just a bound). -/
def toNat_eq_prop : Prop := ∀ (x : BitVec 8) (n : Nat), x.toNat = n

def shift_bv_eq_zero_prop : Prop :=
  ∀ x n : BitVec 8, x <<< n = 0

def shift_nat_eq_zero_prop : Prop :=
  ∀ (x : BitVec 8) (n : Nat), x <<< n = 0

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

/-- Weakened extract: high half claimed to be the low
operand; must come back SAT. -/
def weakened_extract : Prop :=
  ∀ x y : BitVec 8, (x ++ y).extractLsb 15 8 = y

/-- Weakened toNat bound; SAT with witness `x = 255`. -/
def weakened_toNat : Prop := ∀ x : BitVec 8, x.toNat < 255

/-- Weakened shift: claimed never zero; SAT at `n ≥ 8`. -/
def weakened_shift : Prop :=
  ∀ (x : BitVec 8) (n : Nat), x <<< n ≠ 0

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
#smt_query "queries/bv_extract_concat" bv_extract_concat
#smt_query "queries/bv_concat_extract" bv_concat_extract
#smt_query "queries/bv_extract_oob" bv_extract_oob
#smt_query "queries/bv_toNat_lt" bv_toNat_lt
#smt_query "queries/bv_toNat_inj" bv_toNat_inj
#smt_query "queries/bv_toInt_range" bv_toInt_range
#smt_query "queries/bv_setWidth" bv_setWidth
#smt_query "queries/bv_shift_nat_ge" bv_shift_nat_ge
#smt_query "queries/bv_shift_nat_add" bv_shift_nat_add
#smt_query "queries/bv_shift_bv_amount" bv_shift_bv_amount
#smt_query "queries/bv_sshiftRight_ge" bv_sshiftRight_ge
#smt_query "queries/toNat_eq_prop" toNat_eq_prop
#smt_query "queries/shift_bv_eq_zero_prop" shift_bv_eq_zero_prop
#smt_query "queries/shift_nat_eq_zero_prop" shift_nat_eq_zero_prop
#smt_query "queries/weakened_extract" weakened_extract
#smt_query "queries/weakened_toNat" weakened_toNat
#smt_query "queries/weakened_shift" weakened_shift

end RatchetFormalLean.Xlate.Goals

/-! ## 6. lean-smt adoption differential (2026-12-24)

Same generated-VC leaf-abstracted conjuncts discharged by
lean-smt reconstruction in formal-lean-adopt/; here the
DIY translator discharges them pair-required (lean+smt).
Agreement of the two paths is the adoption gate. -/

open RatchetFormalLean.GeneratedVc in
theorem ccfifo_fifo_room (count : Nat)
    (h : fifoHasRoom count 4) : count + 1 ≤ 4 := by
  unfold fifoHasRoom at h; omega

open RatchetFormalLean.GeneratedVc in
theorem ccfifo_batch (pre post : Int)
    (hroom : batchHasRoom pre) (hgrew : batchGrew pre post) :
    post ≤ 1 := by
  unfold batchHasRoom batchGrew at *; omega

open RatchetFormalLean.GeneratedVc in
theorem arbiter_index (idx : Nat)
    (h : indexInRange idx 4) : idx + 1 ≤ 4 := by
  unfold indexInRange at h; omega

open RatchetFormalLean.GeneratedVc in
theorem arbiter_slot_free (valid consumed : Bool)
    (h : slotFree valid consumed) :
    (!valid || consumed) = true := by
  unfold slotFree at h
  cases valid <;> cases consumed <;> simp_all

theorem breadth_queue_deq_ready (count : Nat)
    (popValid popConsumed : Bool)
    (hfree : popValid = false ∨ popConsumed = true) :
    (((count != 0) && (!popValid || popConsumed)) = true) ↔
      count > 0 := by
  cases popValid <;> cases popConsumed <;> simp_all <;> omega

theorem breadth_normal_enq_ready (count : Nat)
    (pushValid pushConsumed popValid : Bool)
    (hfree : pushValid = false ∨ pushConsumed = true) :
    (((decide (count < 4) || popValid) &&
        (!pushValid || pushConsumed)) = true) ↔
      (count < 4 ∨ popValid = true) := by
  cases pushValid <;> cases pushConsumed <;> cases popValid <;>
    simp_all <;> omega

theorem breadth_sink_room (count : Nat) (h : count < 64) :
    count + 1 ≤ 64 := by omega

#smt_query "queries/ccfifo_fifo_room" ccfifo_fifo_room
#smt_query "queries/ccfifo_batch" ccfifo_batch
#smt_query "queries/arbiter_index" arbiter_index
#smt_query "queries/arbiter_slot_free" arbiter_slot_free
#smt_query "queries/breadth_queue_deq_ready" breadth_queue_deq_ready
#smt_query "queries/breadth_normal_enq_ready" breadth_normal_enq_ready
#smt_query "queries/breadth_sink_room" breadth_sink_room
