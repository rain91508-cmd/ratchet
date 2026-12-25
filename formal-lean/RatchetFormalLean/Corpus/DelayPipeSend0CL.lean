import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## DelayPipeSend0CL: state=5 inputs=3 step=12 schedule=["testbench(DelayPipeSend0CL.enq)", "DelayPipeSend0CL.forward"] -/
def DelayPipeSend0CL_leaves : List Leaf := [
  ⟨0, "push_req.valid", .pendingSlot, none⟩,
  ⟨1, "push_req.consumed", .pendingSlot, none⟩,
  ⟨2, "push_req.payload", .state, none⟩,
  ⟨3, "taken.valid", .pendingSlot, none⟩,
  ⟨4, "taken.consumed", .pendingSlot, none⟩,
]
def DelayPipeSend0CL_actions : List String := ["testbench(DelayPipeSend0CL.enq)", "DelayPipeSend0CL.forward"]
def DelayPipeSend0CL_edges : List Edge := [(0, 1)]
def DelayPipeSend0CL_order : List Nat := [0, 1]
def DelayPipeSend0CL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0)]
private def DelayPipeSend0CL_cse (env : Array Nat) : Array Nat :=
  #[]
private def DelayPipeSend0CL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x8 := (if (env[3]! != 0) then true else (env[4]! != 0))
  let x9 := (if (env[3]! != 0) then true else (env[1]! != 0))
  let x10 := (if x9 then false else (env[0]! != 0))
  let x11 := (if x9 then false else x9)
  let x12 := (if x8 then false else (env[3]! != 0))
  let x13 := (if x8 then false else x8)
  let x14 := (env[6]! % 18446744073709551616)
  let x15 := (if (env[5]! != 0) then true else x10)
  let x16 := (if (env[5]! != 0) then false else x11)
  let x17 := (if (env[5]! != 0) then x14 else (env[2]! % 18446744073709551616))
  let x18 := (x15 && (!x12) && (env[7]! != 0))
  let x19 := (if x18 then true else x12)
  let x20 := (if x18 then false else x13)
  env |>.push (if x8 then 1 else 0) |>.push (if x9 then 1 else 0) |>.push (if x10 then 1 else 0) |>.push (if x11 then 1 else 0) |>.push (if x12 then 1 else 0) |>.push (if x13 then 1 else 0) |>.push x14 |>.push (if x15 then 1 else 0) |>.push (if x16 then 1 else 0) |>.push x17 |>.push (if x18 then 1 else 0) |>.push (if x19 then 1 else 0) |>.push (if x20 then 1 else 0)
def DelayPipeSend0CL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := DelayPipeSend0CL_cse env
  let env := DelayPipeSend0CL_chunk0 env cseEnv
  ([(if (env[15]! != 0) then 1 else 0), (if (env[16]! != 0) then 1 else 0), (env[17]! % 18446744073709551616), (if (env[19]! != 0) then 1 else 0), (if (env[20]! != 0) then 1 else 0)], [], [(if (((env[3]! != 0) && ((!(env[3]! != 0)) || (env[4]! != 0))) || ((env[3]! != 0) && ((!(env[0]! != 0)) || (env[1]! != 0))) || ((env[5]! != 0) && (env[10]! != 0) && (!(env[11]! != 0))) || ((env[15]! != 0) && (!(env[12]! != 0)) && (!(env[15]! != 0))) || ((env[15]! != 0) && (!(env[12]! != 0)) && (env[7]! != 0) && (env[12]! != 0) && (!(env[13]! != 0)))) then 1 else 0)], (((!(env[5]! != 0)) || (!(env[10]! != 0)) || (env[11]! != 0))))
def DelayPipeSend0CL_commitBody : ActionBody where
  name := "DelayPipeSend0CL.commit"
  reads := [0, 1, 3, 4]
  writes := [0, 1, 3, 4]
  runReads := (fun reads =>
    let x8 := (if (reads[2]! != 0) then true else (reads[3]! != 0))
    let x9 := (if (reads[2]! != 0) then true else (reads[1]! != 0))
    let x10 := (if x9 then false else (reads[0]! != 0))
    let x11 := (if x9 then false else x9)
    let x12 := (if x8 then false else (reads[2]! != 0))
    let x13 := (if x8 then false else x8)
    [(if x10 then 1 else 0), (if x11 then 1 else 0), (if x12 then 1 else 0), (if x13 then 1 else 0)])
def DelayPipeSend0CL_actionBodies : List ActionBody := [
  { name := "testbench(DelayPipeSend0CL.enq)",
    reads := [0, 1, 2, 5, 6],
    writes := [0, 1, 2],
    runReads := (fun reads =>
    let x14 := (reads[4]! % 18446744073709551616)
    let x15 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x16 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x17 := (if (reads[3]! != 0) then x14 else (reads[2]! % 18446744073709551616))
    [(if x15 then 1 else 0), (if x16 then 1 else 0), x17]) },
  { name := "DelayPipeSend0CL.forward",
    reads := [0, 3, 4, 7],
    writes := [3, 4],
    runReads := (fun reads =>
    let x18 := ((reads[0]! != 0) && (!(reads[1]! != 0)) && (reads[3]! != 0))
    let x19 := (if x18 then true else (reads[1]! != 0))
    let x20 := (if x18 then false else (reads[2]! != 0))
    [(if x19 then 1 else 0), (if x20 then 1 else 0)]) },
]
def DelayPipeSend0CL_summaries : List (String × Summary) :=
  DelayPipeSend0CL_actionBodies.map fun b => (b.name, b.summary)
def DelayPipeSend0CL_edgeComplete : Bool :=
  edgeCompleteBool DelayPipeSend0CL_actionBodies DelayPipeSend0CL_edges
theorem DelayPipeSend0CL_edgeComplete_true : DelayPipeSend0CL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem DelayPipeSend0CL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (DelayPipeSend0CL_actionBodies.map ActionBody.toAction) DelayPipeSend0CL_edges o₁)
    (h₂ : isLinearExtension (DelayPipeSend0CL_actionBodies.map ActionBody.toAction) DelayPipeSend0CL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match DelayPipeSend0CL_commitBody.toAction.run s with | .ok s' => execSchedule (DelayPipeSend0CL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match DelayPipeSend0CL_commitBody.toAction.run s with | .ok s' => execSchedule (DelayPipeSend0CL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant DelayPipeSend0CL_commitBody DelayPipeSend0CL_actionBodies DelayPipeSend0CL_edges DelayPipeSend0CL_edgeComplete_true h₁ h₂ s
def comp_DelayPipeSend0CL : CorpusComp where
  name := "DelayPipeSend0CL"
  init := DelayPipeSend0CL_init
  step := DelayPipeSend0CL_step
  stateNames := ["push_req.valid", "push_req.consumed", "push_req.payload", "taken.valid", "taken.consumed"]
  inputNames := ["enq_called", "enq_arg0", "send_site0_ok"]
  outputNames := []
  obligationNames := ["slot-lifecycle"]
  leaves := DelayPipeSend0CL_leaves
  summaries := DelayPipeSend0CL_summaries
  actions := DelayPipeSend0CL_actions
  edges := DelayPipeSend0CL_edges
  order := DelayPipeSend0CL_order
  commitBody := DelayPipeSend0CL_commitBody
  actionBodies := DelayPipeSend0CL_actionBodies
  extSize := 8
  scheduleTabled := none

end RatchetFormalLean.Corpus
