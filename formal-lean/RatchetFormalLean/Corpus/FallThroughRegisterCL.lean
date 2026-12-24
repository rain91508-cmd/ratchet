import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## FallThroughRegisterCL: state=3 inputs=4 step=7 schedule=["testbench(FallThroughRegisterCL.enq)", "testbench(FallThroughRegisterCL.deq)", "testbench(FallThroughRegisterCL.peek)"] -/
def FallThroughRegisterCL_leaves : List Leaf := [
  ⟨0, "out.valid", .pendingSlot, none⟩,
  ⟨1, "out.consumed", .pendingSlot, none⟩,
  ⟨2, "out.payload", .state, none⟩,
]
def FallThroughRegisterCL_actions : List String := ["testbench(FallThroughRegisterCL.enq)", "testbench(FallThroughRegisterCL.deq)", "testbench(FallThroughRegisterCL.peek)"]
def FallThroughRegisterCL_edges : List Edge := [(0, 1), (0, 2)]
def FallThroughRegisterCL_order : List Nat := [0, 1, 2]
def FallThroughRegisterCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0]
private def FallThroughRegisterCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def FallThroughRegisterCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x7 := (if (env[1]! != 0) then false else (env[0]! != 0))
  let x8 := (if (env[1]! != 0) then false else (env[1]! != 0))
  let x9 := (env[4]! % 18446744073709551616)
  let x10 := (if (env[3]! != 0) then true else x7)
  let x11 := (if (env[3]! != 0) then false else x8)
  let x12 := (if (env[3]! != 0) then x9 else (env[2]! % 18446744073709551616))
  let x13 := (if (env[5]! != 0) then true else x11)
  env |>.push (if x7 then 1 else 0) |>.push (if x8 then 1 else 0) |>.push x9 |>.push (if x10 then 1 else 0) |>.push (if x11 then 1 else 0) |>.push x12 |>.push (if x13 then 1 else 0)
def FallThroughRegisterCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := FallThroughRegisterCL_cse env
  let env := FallThroughRegisterCL_chunk0 env cseEnv
  ([(if (env[10]! != 0) then 1 else 0), (if (env[13]! != 0) then 1 else 0), (env[12]! % 18446744073709551616)], [(if (env[5]! != 0) then (env[12]! % 18446744073709551616) else 0), (if (env[6]! != 0) then (env[12]! % 18446744073709551616) else 0)], [(if (((env[3]! != 0) && (env[7]! != 0) && (!(env[8]! != 0))) || ((env[5]! != 0) && ((!(env[10]! != 0)) || (env[11]! != 0))) || ((env[6]! != 0) && (!(env[10]! != 0)))) then 1 else 0)], (((!(env[3]! != 0)) || (!(env[7]! != 0)) || (env[8]! != 0)) && ((!(env[5]! != 0)) || ((env[10]! != 0) && (!(env[11]! != 0)))) && ((!(env[6]! != 0)) || (env[10]! != 0))))
def FallThroughRegisterCL_commitBody : ActionBody where
  name := "FallThroughRegisterCL.commit"
  reads := [0, 1]
  writes := [0, 1]
  runReads := (fun reads =>
    let x7 := (if (reads[1]! != 0) then false else (reads[0]! != 0))
    let x8 := (if (reads[1]! != 0) then false else (reads[1]! != 0))
    [(if x7 then 1 else 0), (if x8 then 1 else 0)])
def FallThroughRegisterCL_actionBodies : List ActionBody := [
  { name := "testbench(FallThroughRegisterCL.enq)",
    reads := [0, 1, 2, 3, 4],
    writes := [0, 1, 2],
    runReads := (fun reads =>
    let x9 := (reads[4]! % 18446744073709551616)
    let x10 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x11 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x12 := (if (reads[3]! != 0) then x9 else (reads[2]! % 18446744073709551616))
    [(if x10 then 1 else 0), (if x11 then 1 else 0), x12]) },
  { name := "testbench(FallThroughRegisterCL.deq)",
    reads := [1, 2, 5],
    writes := [1, 7],
    runReads := (fun reads =>
    let x13 := (if (reads[2]! != 0) then true else (reads[0]! != 0))
    [(if x13 then 1 else 0), (if (reads[2]! != 0) then (reads[1]! % 18446744073709551616) else 0)]) },
  { name := "testbench(FallThroughRegisterCL.peek)",
    reads := [2, 6],
    writes := [8],
    runReads := (fun reads =>
    [(if (reads[1]! != 0) then (reads[0]! % 18446744073709551616) else 0)]) },
]
def FallThroughRegisterCL_summaries : List (String × Summary) :=
  FallThroughRegisterCL_actionBodies.map fun b => (b.name, b.summary)
def FallThroughRegisterCL_edgeComplete : Bool :=
  edgeCompleteBool FallThroughRegisterCL_actionBodies FallThroughRegisterCL_edges
theorem FallThroughRegisterCL_edgeComplete_true : FallThroughRegisterCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem FallThroughRegisterCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (FallThroughRegisterCL_actionBodies.map ActionBody.toAction) FallThroughRegisterCL_edges o₁)
    (h₂ : isLinearExtension (FallThroughRegisterCL_actionBodies.map ActionBody.toAction) FallThroughRegisterCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match FallThroughRegisterCL_commitBody.toAction.run s with | .ok s' => execSchedule (FallThroughRegisterCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match FallThroughRegisterCL_commitBody.toAction.run s with | .ok s' => execSchedule (FallThroughRegisterCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant FallThroughRegisterCL_commitBody FallThroughRegisterCL_actionBodies FallThroughRegisterCL_edges FallThroughRegisterCL_edgeComplete_true h₁ h₂ s
def comp_FallThroughRegisterCL : CorpusComp where
  name := "FallThroughRegisterCL"
  init := FallThroughRegisterCL_init
  step := FallThroughRegisterCL_step
  stateNames := ["out.valid", "out.consumed", "out.payload"]
  inputNames := ["enq_called", "enq_arg0", "deq_called", "peek_called"]
  outputNames := ["deq_ret", "peek_ret"]
  obligationNames := ["slot-lifecycle"]
  leaves := FallThroughRegisterCL_leaves
  summaries := FallThroughRegisterCL_summaries
  actions := FallThroughRegisterCL_actions
  edges := FallThroughRegisterCL_edges
  order := FallThroughRegisterCL_order
  commitBody := FallThroughRegisterCL_commitBody
  actionBodies := FallThroughRegisterCL_actionBodies
  extSize := 9
  scheduleTabled := none

end RatchetFormalLean.Corpus
