import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## PipeReadyCL: state=3 inputs=4 step=7 schedule=["testbench(PipeReadyCL.enq)", "testbench(PipeReadyCL.deq)", "testbench(PipeReadyCL.peek)"] -/
def PipeReadyCL_leaves : List Leaf := [
  ⟨0, "out.valid", .pendingSlot, none⟩,
  ⟨1, "out.consumed", .pendingSlot, none⟩,
  ⟨2, "out.payload", .state, none⟩,
]
def PipeReadyCL_actions : List String := ["testbench(PipeReadyCL.enq)", "testbench(PipeReadyCL.deq)", "testbench(PipeReadyCL.peek)"]
def PipeReadyCL_edges : List Edge := [(0, 1), (0, 2)]
def PipeReadyCL_order : List Nat := [0, 1, 2]
def PipeReadyCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0]
private def PipeReadyCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def PipeReadyCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x7 := (if (env[1]! != 0) then false else (env[0]! != 0))
  let x8 := (if (env[1]! != 0) then false else (env[1]! != 0))
  let x9 := (env[4]! % 18446744073709551616)
  let x10 := (if (env[3]! != 0) then true else x7)
  let x11 := (if (env[3]! != 0) then false else x8)
  let x12 := (if (env[3]! != 0) then x9 else (env[2]! % 18446744073709551616))
  let x13 := (if (env[5]! != 0) then true else x11)
  env |>.push (if x7 then 1 else 0) |>.push (if x8 then 1 else 0) |>.push x9 |>.push (if x10 then 1 else 0) |>.push (if x11 then 1 else 0) |>.push x12 |>.push (if x13 then 1 else 0)
def PipeReadyCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := PipeReadyCL_cse env
  let env := PipeReadyCL_chunk0 env cseEnv
  ([(if (env[10]! != 0) then 1 else 0), (if (env[13]! != 0) then 1 else 0), (env[12]! % 18446744073709551616)], [(if (env[5]! != 0) then (env[12]! % 18446744073709551616) else 0), (if (env[6]! != 0) then (env[12]! % 18446744073709551616) else 0)], [(if (((env[3]! != 0) && (env[7]! != 0) && (!(env[8]! != 0))) || ((env[5]! != 0) && ((!(env[10]! != 0)) || (env[11]! != 0))) || ((env[6]! != 0) && (!(env[10]! != 0)))) then 1 else 0)], (((!(env[3]! != 0)) || (!(env[7]! != 0)) || (env[8]! != 0)) && ((!(env[5]! != 0)) || ((env[10]! != 0) && (!(env[11]! != 0)))) && ((!(env[6]! != 0)) || (env[10]! != 0))))
def PipeReadyCL_commitBody : ActionBody where
  name := "PipeReadyCL.commit"
  reads := [0, 1]
  writes := [0, 1]
  runReads := (fun reads =>
    let x7 := (if (reads[1]! != 0) then false else (reads[0]! != 0))
    let x8 := (if (reads[1]! != 0) then false else (reads[1]! != 0))
    [(if x7 then 1 else 0), (if x8 then 1 else 0)])
def PipeReadyCL_actionBodies : List ActionBody := [
  { name := "testbench(PipeReadyCL.enq)",
    reads := [0, 1, 2, 3, 4],
    writes := [0, 1, 2],
    runReads := (fun reads =>
    let x9 := (reads[4]! % 18446744073709551616)
    let x10 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x11 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x12 := (if (reads[3]! != 0) then x9 else (reads[2]! % 18446744073709551616))
    [(if x10 then 1 else 0), (if x11 then 1 else 0), x12]) },
  { name := "testbench(PipeReadyCL.deq)",
    reads := [1, 2, 5],
    writes := [1, 7],
    runReads := (fun reads =>
    let x13 := (if (reads[2]! != 0) then true else (reads[0]! != 0))
    [(if x13 then 1 else 0), (if (reads[2]! != 0) then (reads[1]! % 18446744073709551616) else 0)]) },
  { name := "testbench(PipeReadyCL.peek)",
    reads := [2, 6],
    writes := [8],
    runReads := (fun reads =>
    [(if (reads[1]! != 0) then (reads[0]! % 18446744073709551616) else 0)]) },
]
def PipeReadyCL_summaries : List (String × Summary) :=
  PipeReadyCL_actionBodies.map fun b => (b.name, b.summary)
def PipeReadyCL_edgeComplete : Bool :=
  edgeCompleteBool PipeReadyCL_actionBodies PipeReadyCL_edges
theorem PipeReadyCL_edgeComplete_true : PipeReadyCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem PipeReadyCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (PipeReadyCL_actionBodies.map ActionBody.toAction) PipeReadyCL_edges o₁)
    (h₂ : isLinearExtension (PipeReadyCL_actionBodies.map ActionBody.toAction) PipeReadyCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match PipeReadyCL_commitBody.toAction.run s with | .ok s' => execSchedule (PipeReadyCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match PipeReadyCL_commitBody.toAction.run s with | .ok s' => execSchedule (PipeReadyCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant PipeReadyCL_commitBody PipeReadyCL_actionBodies PipeReadyCL_edges PipeReadyCL_edgeComplete_true h₁ h₂ s
def comp_PipeReadyCL : CorpusComp where
  name := "PipeReadyCL"
  init := PipeReadyCL_init
  step := PipeReadyCL_step
  stateNames := ["out.valid", "out.consumed", "out.payload"]
  inputNames := ["enq_called", "enq_arg0", "deq_called", "peek_called"]
  outputNames := ["deq_ret", "peek_ret"]
  obligationNames := ["slot-lifecycle"]
  leaves := PipeReadyCL_leaves
  summaries := PipeReadyCL_summaries
  actions := PipeReadyCL_actions
  edges := PipeReadyCL_edges
  order := PipeReadyCL_order
  commitBody := PipeReadyCL_commitBody
  actionBodies := PipeReadyCL_actionBodies
  extSize := 9
  scheduleTabled := none

end RatchetFormalLean.Corpus
