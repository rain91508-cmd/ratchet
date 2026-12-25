import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## PipeValidCL: state=3 inputs=4 step=7 schedule=["testbench(PipeValidCL.deq)", "testbench(PipeValidCL.peek)", "testbench(PipeValidCL.enq)"] -/
def PipeValidCL_leaves : List Leaf := [
  ⟨0, "out.valid", .pendingSlot, none⟩,
  ⟨1, "out.consumed", .pendingSlot, none⟩,
  ⟨2, "out.payload", .state, none⟩,
]
def PipeValidCL_actions : List String := ["testbench(PipeValidCL.enq)", "testbench(PipeValidCL.deq)", "testbench(PipeValidCL.peek)"]
def PipeValidCL_edges : List Edge := [(1, 0), (2, 0)]
def PipeValidCL_order : List Nat := [1, 2, 0]
def PipeValidCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0]
private def PipeValidCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def PipeValidCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x7 := (if (env[1]! != 0) then false else (env[0]! != 0))
  let x8 := (if (env[1]! != 0) then false else (env[1]! != 0))
  let x9 := (if (env[3]! != 0) then true else x8)
  let x10 := (env[6]! % 18446744073709551616)
  let x11 := (if (env[5]! != 0) then true else x7)
  let x12 := (if (env[5]! != 0) then false else x9)
  let x13 := (if (env[5]! != 0) then x10 else (env[2]! % 18446744073709551616))
  env |>.push (if x7 then 1 else 0) |>.push (if x8 then 1 else 0) |>.push (if x9 then 1 else 0) |>.push x10 |>.push (if x11 then 1 else 0) |>.push (if x12 then 1 else 0) |>.push x13
def PipeValidCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := PipeValidCL_cse env
  let env := PipeValidCL_chunk0 env cseEnv
  ([(if (env[11]! != 0) then 1 else 0), (if (env[12]! != 0) then 1 else 0), (env[13]! % 18446744073709551616)], [(if (env[3]! != 0) then (env[2]! % 18446744073709551616) else 0), (if (env[4]! != 0) then (env[2]! % 18446744073709551616) else 0)], [(if (((env[3]! != 0) && ((!(env[7]! != 0)) || (env[8]! != 0))) || ((env[4]! != 0) && (!(env[7]! != 0))) || ((env[5]! != 0) && (env[7]! != 0) && (!(env[9]! != 0)))) then 1 else 0)], (((!(env[3]! != 0)) || ((env[7]! != 0) && (!(env[8]! != 0)))) && ((!(env[4]! != 0)) || (env[7]! != 0)) && ((!(env[5]! != 0)) || (!(env[7]! != 0)) || (env[9]! != 0))))
def PipeValidCL_commitBody : ActionBody where
  name := "PipeValidCL.commit"
  reads := [0, 1]
  writes := [0, 1]
  runReads := (fun reads =>
    let x7 := (if (reads[1]! != 0) then false else (reads[0]! != 0))
    let x8 := (if (reads[1]! != 0) then false else (reads[1]! != 0))
    [(if x7 then 1 else 0), (if x8 then 1 else 0)])
def PipeValidCL_actionBodies : List ActionBody := [
  { name := "testbench(PipeValidCL.enq)",
    reads := [0, 1, 2, 5, 6],
    writes := [0, 1, 2],
    runReads := (fun reads =>
    let x10 := (reads[4]! % 18446744073709551616)
    let x11 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x12 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x13 := (if (reads[3]! != 0) then x10 else (reads[2]! % 18446744073709551616))
    [(if x11 then 1 else 0), (if x12 then 1 else 0), x13]) },
  { name := "testbench(PipeValidCL.deq)",
    reads := [1, 2, 3],
    writes := [1, 7],
    runReads := (fun reads =>
    let x9 := (if (reads[2]! != 0) then true else (reads[0]! != 0))
    [(if x9 then 1 else 0), (if (reads[2]! != 0) then (reads[1]! % 18446744073709551616) else 0)]) },
  { name := "testbench(PipeValidCL.peek)",
    reads := [2, 4],
    writes := [8],
    runReads := (fun reads =>
    [(if (reads[1]! != 0) then (reads[0]! % 18446744073709551616) else 0)]) },
]
def PipeValidCL_summaries : List (String × Summary) :=
  PipeValidCL_actionBodies.map fun b => (b.name, b.summary)
def PipeValidCL_edgeComplete : Bool :=
  edgeCompleteBool PipeValidCL_actionBodies PipeValidCL_edges
theorem PipeValidCL_edgeComplete_true : PipeValidCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem PipeValidCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (PipeValidCL_actionBodies.map ActionBody.toAction) PipeValidCL_edges o₁)
    (h₂ : isLinearExtension (PipeValidCL_actionBodies.map ActionBody.toAction) PipeValidCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match PipeValidCL_commitBody.toAction.run s with | .ok s' => execSchedule (PipeValidCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match PipeValidCL_commitBody.toAction.run s with | .ok s' => execSchedule (PipeValidCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant PipeValidCL_commitBody PipeValidCL_actionBodies PipeValidCL_edges PipeValidCL_edgeComplete_true h₁ h₂ s
def comp_PipeValidCL : CorpusComp where
  name := "PipeValidCL"
  init := PipeValidCL_init
  step := PipeValidCL_step
  stateNames := ["out.valid", "out.consumed", "out.payload"]
  inputNames := ["deq_called", "peek_called", "enq_called", "enq_arg0"]
  outputNames := ["deq_ret", "peek_ret"]
  obligationNames := ["slot-lifecycle"]
  leaves := PipeValidCL_leaves
  summaries := PipeValidCL_summaries
  actions := PipeValidCL_actions
  edges := PipeValidCL_edges
  order := PipeValidCL_order
  commitBody := PipeValidCL_commitBody
  actionBodies := PipeValidCL_actionBodies
  extSize := 9
  scheduleTabled := none

end RatchetFormalLean.Corpus
