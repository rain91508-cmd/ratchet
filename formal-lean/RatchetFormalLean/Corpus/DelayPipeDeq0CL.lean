import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## DelayPipeDeq0CL: state=5 inputs=4 step=12 schedule=["testbench(DelayPipeDeq0CL.enq)", "testbench(DelayPipeDeq0CL.peek)", "testbench(DelayPipeDeq0CL.deq)"] -/
def DelayPipeDeq0CL_leaves : List Leaf := [
  ⟨0, "push_req.valid", .pendingSlot, none⟩,
  ⟨1, "push_req.consumed", .pendingSlot, none⟩,
  ⟨2, "push_req.payload", .state, none⟩,
  ⟨3, "taken.valid", .pendingSlot, none⟩,
  ⟨4, "taken.consumed", .pendingSlot, none⟩,
]
def DelayPipeDeq0CL_actions : List String := ["testbench(DelayPipeDeq0CL.enq)", "testbench(DelayPipeDeq0CL.deq)", "testbench(DelayPipeDeq0CL.peek)"]
def DelayPipeDeq0CL_edges : List Edge := [(0, 1), (0, 2), (2, 1)]
def DelayPipeDeq0CL_order : List Nat := [0, 2, 1]
def DelayPipeDeq0CL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0)]
private def DelayPipeDeq0CL_cse (env : Array Nat) : Array Nat :=
  #[]
private def DelayPipeDeq0CL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x9 := (if (env[3]! != 0) then true else (env[4]! != 0))
  let x10 := (if (env[3]! != 0) then true else (env[1]! != 0))
  let x11 := (if x10 then false else (env[0]! != 0))
  let x12 := (if x10 then false else x10)
  let x13 := (if x9 then false else (env[3]! != 0))
  let x14 := (if x9 then false else x9)
  let x15 := (env[6]! % 18446744073709551616)
  let x16 := (if (env[5]! != 0) then true else x11)
  let x17 := (if (env[5]! != 0) then false else x12)
  let x18 := (if (env[5]! != 0) then x15 else (env[2]! % 18446744073709551616))
  let x19 := (if (env[8]! != 0) then true else x13)
  let x20 := (if (env[8]! != 0) then false else x14)
  env |>.push (if x9 then 1 else 0) |>.push (if x10 then 1 else 0) |>.push (if x11 then 1 else 0) |>.push (if x12 then 1 else 0) |>.push (if x13 then 1 else 0) |>.push (if x14 then 1 else 0) |>.push x15 |>.push (if x16 then 1 else 0) |>.push (if x17 then 1 else 0) |>.push x18 |>.push (if x19 then 1 else 0) |>.push (if x20 then 1 else 0)
def DelayPipeDeq0CL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := DelayPipeDeq0CL_cse env
  let env := DelayPipeDeq0CL_chunk0 env cseEnv
  ([(if (env[16]! != 0) then 1 else 0), (if (env[17]! != 0) then 1 else 0), (env[18]! % 18446744073709551616), (if (env[19]! != 0) then 1 else 0), (if (env[20]! != 0) then 1 else 0)], [(if (env[7]! != 0) then (env[18]! % 18446744073709551616) else 0), (if (env[8]! != 0) then (env[18]! % 18446744073709551616) else 0)], [(if (((env[3]! != 0) && ((!(env[3]! != 0)) || (env[4]! != 0))) || ((env[3]! != 0) && ((!(env[0]! != 0)) || (env[1]! != 0))) || ((env[5]! != 0) && (env[11]! != 0) && (!(env[12]! != 0))) || ((env[7]! != 0) && (!(env[16]! != 0))) || ((env[8]! != 0) && (env[13]! != 0) && (!(env[14]! != 0))) || ((env[8]! != 0) && (!(env[16]! != 0)))) then 1 else 0)], (((!(env[5]! != 0)) || (!(env[11]! != 0)) || (env[12]! != 0)) && ((!(env[7]! != 0)) || ((env[16]! != 0) && (!(env[13]! != 0)))) && ((!(env[8]! != 0)) || ((env[16]! != 0) && (!(env[13]! != 0)) && ((!(env[13]! != 0)) || (env[14]! != 0))))))
def DelayPipeDeq0CL_commitBody : ActionBody where
  name := "DelayPipeDeq0CL.commit"
  reads := [0, 1, 3, 4]
  writes := [0, 1, 3, 4]
  runReads := (fun reads =>
    let x9 := (if (reads[2]! != 0) then true else (reads[3]! != 0))
    let x10 := (if (reads[2]! != 0) then true else (reads[1]! != 0))
    let x11 := (if x10 then false else (reads[0]! != 0))
    let x12 := (if x10 then false else x10)
    let x13 := (if x9 then false else (reads[2]! != 0))
    let x14 := (if x9 then false else x9)
    [(if x11 then 1 else 0), (if x12 then 1 else 0), (if x13 then 1 else 0), (if x14 then 1 else 0)])
def DelayPipeDeq0CL_actionBodies : List ActionBody := [
  { name := "testbench(DelayPipeDeq0CL.enq)",
    reads := [0, 1, 2, 5, 6],
    writes := [0, 1, 2],
    runReads := (fun reads =>
    let x15 := (reads[4]! % 18446744073709551616)
    let x16 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x17 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x18 := (if (reads[3]! != 0) then x15 else (reads[2]! % 18446744073709551616))
    [(if x16 then 1 else 0), (if x17 then 1 else 0), x18]) },
  { name := "testbench(DelayPipeDeq0CL.deq)",
    reads := [2, 3, 4, 8],
    writes := [3, 4, 10],
    runReads := (fun reads =>
    let x19 := (if (reads[3]! != 0) then true else (reads[1]! != 0))
    let x20 := (if (reads[3]! != 0) then false else (reads[2]! != 0))
    [(if x19 then 1 else 0), (if x20 then 1 else 0), (if (reads[3]! != 0) then (reads[0]! % 18446744073709551616) else 0)]) },
  { name := "testbench(DelayPipeDeq0CL.peek)",
    reads := [2, 7],
    writes := [9],
    runReads := (fun reads =>
    [(if (reads[1]! != 0) then (reads[0]! % 18446744073709551616) else 0)]) },
]
def DelayPipeDeq0CL_summaries : List (String × Summary) :=
  DelayPipeDeq0CL_actionBodies.map fun b => (b.name, b.summary)
def DelayPipeDeq0CL_edgeComplete : Bool :=
  edgeCompleteBool DelayPipeDeq0CL_actionBodies DelayPipeDeq0CL_edges
theorem DelayPipeDeq0CL_edgeComplete_true : DelayPipeDeq0CL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem DelayPipeDeq0CL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (DelayPipeDeq0CL_actionBodies.map ActionBody.toAction) DelayPipeDeq0CL_edges o₁)
    (h₂ : isLinearExtension (DelayPipeDeq0CL_actionBodies.map ActionBody.toAction) DelayPipeDeq0CL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match DelayPipeDeq0CL_commitBody.toAction.run s with | .ok s' => execSchedule (DelayPipeDeq0CL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match DelayPipeDeq0CL_commitBody.toAction.run s with | .ok s' => execSchedule (DelayPipeDeq0CL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant DelayPipeDeq0CL_commitBody DelayPipeDeq0CL_actionBodies DelayPipeDeq0CL_edges DelayPipeDeq0CL_edgeComplete_true h₁ h₂ s
def comp_DelayPipeDeq0CL : CorpusComp where
  name := "DelayPipeDeq0CL"
  init := DelayPipeDeq0CL_init
  step := DelayPipeDeq0CL_step
  stateNames := ["push_req.valid", "push_req.consumed", "push_req.payload", "taken.valid", "taken.consumed"]
  inputNames := ["enq_called", "enq_arg0", "peek_called", "deq_called"]
  outputNames := ["peek_ret", "deq_ret"]
  obligationNames := ["slot-lifecycle"]
  leaves := DelayPipeDeq0CL_leaves
  summaries := DelayPipeDeq0CL_summaries
  actions := DelayPipeDeq0CL_actions
  edges := DelayPipeDeq0CL_edges
  order := DelayPipeDeq0CL_order
  commitBody := DelayPipeDeq0CL_commitBody
  actionBodies := DelayPipeDeq0CL_actionBodies
  extSize := 11
  scheduleTabled := none

end RatchetFormalLean.Corpus
