import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## SourceCL: state=3 inputs=1 step=4 schedule=["SourceCL.send_once"] -/
def SourceCL_leaves : List Leaf := [
  ⟨0, "cur", .state, none⟩,
  ⟨1, "cur_next.valid", .pendingSlot, none⟩,
  ⟨2, "cur_next.value", .next, none⟩,
]
def SourceCL_actions : List String := ["SourceCL.send_once"]
def SourceCL_edges : List Edge := []
def SourceCL_order : List Nat := [0]
def SourceCL_init : List Nat := [0, (if false then 1 else 0), 0]
private def SourceCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def SourceCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x4 := (if (env[1]! != 0) then (env[2]! % 18446744073709551616) else (env[0]! % 18446744073709551616))
  let x5 := false
  let x6 := ((x4 < 16) && (env[3]! != 0))
  let x7 := (if x6 then ((x4 + 1) % 18446744073709551616) else (env[2]! % 18446744073709551616))
  let x8 := (if x6 then true else x5)
  env |>.push x4 |>.push (if x5 then 1 else 0) |>.push (if x6 then 1 else 0) |>.push x7 |>.push (if x8 then 1 else 0)
def SourceCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := SourceCL_cse env
  let env := SourceCL_chunk0 env cseEnv
  ([(env[4]! % 18446744073709551616), (if (env[8]! != 0) then 1 else 0), (env[7]! % 18446744073709551616)], [], [(if ((((env[4]! % 18446744073709551616) < 16) && (((0 + (env[4]! % 18446744073709551616)) % 18446744073709551616) < 0)) || (((env[4]! % 18446744073709551616) < 16) && (env[3]! != 0) && ((((env[4]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[4]! % 18446744073709551616)))) then 1 else 0)], true)
def SourceCL_commitBody : ActionBody where
  name := "SourceCL.commit"
  reads := [0, 1, 2]
  writes := [0, 1]
  runReads := (fun reads =>
    let x4 := (if (reads[1]! != 0) then (reads[2]! % 18446744073709551616) else (reads[0]! % 18446744073709551616))
    let x5 := false
    [x4, (if x5 then 1 else 0)])
def SourceCL_actionBodies : List ActionBody := [
  { name := "SourceCL.send_once",
    reads := [0, 1, 2, 3],
    writes := [1, 2],
    runReads := (fun reads =>
    let x6 := (((reads[0]! % 18446744073709551616) < 16) && (reads[3]! != 0))
    let x7 := (if x6 then (((reads[0]! % 18446744073709551616) + 1) % 18446744073709551616) else (reads[2]! % 18446744073709551616))
    let x8 := (if x6 then true else (reads[1]! != 0))
    [(if x8 then 1 else 0), x7]) },
]
def SourceCL_summaries : List (String × Summary) :=
  SourceCL_actionBodies.map fun b => (b.name, b.summary)
def SourceCL_edgeComplete : Bool :=
  edgeCompleteBool SourceCL_actionBodies SourceCL_edges
theorem SourceCL_edgeComplete_true : SourceCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem SourceCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (SourceCL_actionBodies.map ActionBody.toAction) SourceCL_edges o₁)
    (h₂ : isLinearExtension (SourceCL_actionBodies.map ActionBody.toAction) SourceCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match SourceCL_commitBody.toAction.run s with | .ok s' => execSchedule (SourceCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match SourceCL_commitBody.toAction.run s with | .ok s' => execSchedule (SourceCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant SourceCL_commitBody SourceCL_actionBodies SourceCL_edges SourceCL_edgeComplete_true h₁ h₂ s
def comp_SourceCL : CorpusComp where
  name := "SourceCL"
  init := SourceCL_init
  step := SourceCL_step
  stateNames := ["cur", "cur_next.valid", "cur_next.value"]
  inputNames := ["out_site0_ok"]
  outputNames := []
  obligationNames := ["overflow"]
  leaves := SourceCL_leaves
  summaries := SourceCL_summaries
  actions := SourceCL_actions
  edges := SourceCL_edges
  order := SourceCL_order
  commitBody := SourceCL_commitBody
  actionBodies := SourceCL_actionBodies
  extSize := 4
  scheduleTabled := none

end RatchetFormalLean.Corpus
