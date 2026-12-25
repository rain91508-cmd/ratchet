import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## TrueLruCL: state=4 inputs=4 step=3149 schedule=["testbench(TrueLruCL.access)", "testbench(TrueLruCL.state_read)", "testbench(TrueLruCL.way)"] -/
def TrueLruCL_leaves : List Leaf := [
  ⟨0, "state", .state, none⟩,
  ⟨1, "req.valid", .pendingSlot, none⟩,
  ⟨2, "req.consumed", .pendingSlot, none⟩,
  ⟨3, "req.payload", .state, none⟩,
]
def TrueLruCL_actions : List String := ["testbench(TrueLruCL.access)", "testbench(TrueLruCL.way)", "testbench(TrueLruCL.state_read)"]
def TrueLruCL_edges : List Edge := []
def TrueLruCL_order : List Nat := [0, 2, 1]
def TrueLruCL_init : List Nat := [0, (if false then 1 else 0), (if false then 1 else 0), 0]
private def bitAt (s i : Nat) : Nat := (s / 2 ^ i) % 2
private def setBit (s i : Nat) (v : Bool) : Nat :=
  if v then Nat.lor s (2 ^ i) else s - Nat.land s (2 ^ i)
private def pairBit (i j : Nat) : Nat :=
  match i, j with
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2
  | 1, 2 => 3 | 1, 3 => 4 | 2, 3 => 5
  | _, _ => 0
private def lruWay4 (s : Nat) : Nat :=
  (List.range 4).foldl (fun acc i =>
    let isLru := (List.range 4).all fun j =>
      if j > i then bitAt s (pairBit i j) = 1
      else if j < i then bitAt s (pairBit j i) = 0
      else true
    if isLru then Nat.lor acc i else acc) 0
private def lruNext4 (s touch : Nat) : Nat :=
  let t := touch % 4
  (List.range 4).foldl (fun r j =>
    if j > t then setBit r (pairBit t j) false
    else if j < t then setBit r (pairBit j t) true
    else r) (s % 64)
def TrueLruCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  match state, inputs with
  | [st, rv, _rc, rp], [ac, arg, src, wc] =>
    let committed := if rv != 0 then lruNext4 st rp else st
    ([committed, ac % 2, 0, if ac != 0 then arg else rp],
     [if src != 0 then committed else 0, if wc != 0 then lruWay4 committed else 0],
     [0, 0, 0], true)
  | _, _ => ([], [], [], false)
def TrueLruCL_commitBody : ActionBody where
  name := "TrueLruCL.commit"
  reads := [0, 1, 2, 3]
  writes := [0, 1, 2]
  runReads := (fun reads => [if reads[1]! != 0 then lruNext4 reads[0]! reads[3]! else reads[0]!, if reads[2]! != 0 then 0 else reads[1]! % 2, 0])
def TrueLruCL_actionBodies : List ActionBody := [
  { name := "testbench(TrueLruCL.access)",
    reads := [3, 4, 5],
    writes := [1, 2, 3],
    runReads := (fun reads => [reads[1]! % 2, 0, if reads[1]! != 0 then reads[2]! else reads[0]!]) },
  { name := "testbench(TrueLruCL.way)",
    reads := [0, 7],
    writes := [9],
    runReads := (fun reads => [if reads[1]! != 0 then lruWay4 reads[0]! else 0]) },
  { name := "testbench(TrueLruCL.state_read)",
    reads := [0, 6],
    writes := [8],
    runReads := (fun reads => [if reads[1]! != 0 then reads[0]! else 0]) },
]
def TrueLruCL_summaries : List (String × Summary) :=
  TrueLruCL_actionBodies.map fun b => (b.name, b.summary)
def TrueLruCL_edgeComplete : Bool :=
  edgeCompleteBool TrueLruCL_actionBodies TrueLruCL_edges
theorem TrueLruCL_edgeComplete_true : TrueLruCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem TrueLruCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (TrueLruCL_actionBodies.map ActionBody.toAction) TrueLruCL_edges o₁)
    (h₂ : isLinearExtension (TrueLruCL_actionBodies.map ActionBody.toAction) TrueLruCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match TrueLruCL_commitBody.toAction.run s with | .ok s' => execSchedule (TrueLruCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match TrueLruCL_commitBody.toAction.run s with | .ok s' => execSchedule (TrueLruCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant TrueLruCL_commitBody TrueLruCL_actionBodies TrueLruCL_edges TrueLruCL_edgeComplete_true h₁ h₂ s
def comp_TrueLruCL : CorpusComp where
  name := "TrueLruCL"
  init := TrueLruCL_init
  step := TrueLruCL_step
  stateNames := ["state", "req.valid", "req.consumed", "req.payload"]
  inputNames := ["access_called", "access_arg0", "state_read_called", "way_called"]
  outputNames := ["state_read_ret", "way_ret"]
  obligationNames := ["div-zero", "oob", "slot-lifecycle"]
  leaves := TrueLruCL_leaves
  summaries := TrueLruCL_summaries
  actions := TrueLruCL_actions
  edges := TrueLruCL_edges
  order := TrueLruCL_order
  commitBody := TrueLruCL_commitBody
  actionBodies := TrueLruCL_actionBodies
  extSize := 10
  scheduleTabled := none

end RatchetFormalLean.Corpus
