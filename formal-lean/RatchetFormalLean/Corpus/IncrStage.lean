import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## IncrStage: state=9 inputs=3 step=18 schedule=["testbench(IncrStage.recv_req)", "IncrStage.up_process", "IncrStage.up_send"] -/
def IncrStage_leaves : List Leaf := [
  ⟨0, "val", .state, none⟩,
  ⟨1, "req.valid", .pendingSlot, none⟩,
  ⟨2, "req.consumed", .pendingSlot, none⟩,
  ⟨3, "req.payload", .state, none⟩,
  ⟨4, "out.valid", .pendingSlot, none⟩,
  ⟨5, "out.consumed", .pendingSlot, none⟩,
  ⟨6, "out.payload", .state, none⟩,
  ⟨7, "val_next.valid", .pendingSlot, none⟩,
  ⟨8, "val_next.value", .next, none⟩,
]
def IncrStage_actions : List String := ["testbench(IncrStage.recv_req)", "IncrStage.up_process", "IncrStage.up_send"]
def IncrStage_edges : List Edge := [(0, 1), (1, 2)]
def IncrStage_order : List Nat := [0, 1, 2]
def IncrStage_init : List Nat := [0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), 0]
private def IncrStage_cse (env : Array Nat) : Array Nat :=
  #[]
private def IncrStage_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x12 := (if (env[7]! != 0) then (env[8]! % 18446744073709551616) else (env[0]! % 18446744073709551616))
  let x13 := false
  let x14 := (if (env[2]! != 0) then false else (env[1]! != 0))
  let x15 := (if (env[2]! != 0) then false else (env[2]! != 0))
  let x16 := (if (env[5]! != 0) then false else (env[4]! != 0))
  let x17 := (if (env[5]! != 0) then false else (env[5]! != 0))
  let x18 := (env[10]! % 18446744073709551616)
  let x19 := (if (env[9]! != 0) then true else x14)
  let x20 := (if (env[9]! != 0) then false else x15)
  let x21 := (if (env[9]! != 0) then x18 else (env[3]! % 18446744073709551616))
  let x22 := (if (x19 && (!x16)) then true else x20)
  let x23 := ((x21 + 1) % 18446744073709551616)
  let x24 := (if (x19 && (!x16)) then true else x16)
  let x25 := (if (x19 && (!x16)) then false else x17)
  let x26 := (if (x19 && (!x16)) then x23 else (env[6]! % 18446744073709551616))
  let x27 := (if (x19 && (!x16)) then x23 else (env[8]! % 18446744073709551616))
  let x28 := (if (x19 && (!x16)) then true else x13)
  let x29 := (if (x24 && (env[11]! != 0)) then true else x25)
  env |>.push x12 |>.push (if x13 then 1 else 0) |>.push (if x14 then 1 else 0) |>.push (if x15 then 1 else 0) |>.push (if x16 then 1 else 0) |>.push (if x17 then 1 else 0) |>.push x18 |>.push (if x19 then 1 else 0) |>.push (if x20 then 1 else 0) |>.push x21 |>.push (if x22 then 1 else 0) |>.push x23 |>.push (if x24 then 1 else 0) |>.push (if x25 then 1 else 0) |>.push x26 |>.push x27 |>.push (if x28 then 1 else 0) |>.push (if x29 then 1 else 0)
def IncrStage_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := IncrStage_cse env
  let env := IncrStage_chunk0 env cseEnv
  ([(env[12]! % 18446744073709551616), (if (env[19]! != 0) then 1 else 0), (if (env[22]! != 0) then 1 else 0), (env[21]! % 18446744073709551616), (if (env[24]! != 0) then 1 else 0), (if (env[29]! != 0) then 1 else 0), (env[26]! % 18446744073709551616), (if (env[28]! != 0) then 1 else 0), (env[27]! % 18446744073709551616)], [], [(if ((env[19]! != 0) && (!(env[16]! != 0)) && ((((env[21]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[21]! % 18446744073709551616))) then 1 else 0), (if (((env[9]! != 0) && (env[14]! != 0) && (!(env[15]! != 0))) || ((env[19]! != 0) && (!(env[16]! != 0)) && ((!(env[19]! != 0)) || (env[20]! != 0))) || ((env[19]! != 0) && (!(env[16]! != 0)) && (env[16]! != 0) && (!(env[17]! != 0))) || ((env[24]! != 0) && (!(env[24]! != 0))) || ((env[24]! != 0) && (env[11]! != 0) && ((!(env[24]! != 0)) || (env[25]! != 0)))) then 1 else 0)], (((!(env[9]! != 0)) || (!(env[14]! != 0)) || (env[15]! != 0))))
def IncrStage_commitBody : ActionBody where
  name := "IncrStage.commit"
  reads := [0, 1, 2, 4, 5, 7, 8]
  writes := [0, 1, 2, 4, 5, 7]
  runReads := (fun reads =>
    let x12 := (if (reads[5]! != 0) then (reads[6]! % 18446744073709551616) else (reads[0]! % 18446744073709551616))
    let x13 := false
    let x14 := (if (reads[2]! != 0) then false else (reads[1]! != 0))
    let x15 := (if (reads[2]! != 0) then false else (reads[2]! != 0))
    let x16 := (if (reads[4]! != 0) then false else (reads[3]! != 0))
    let x17 := (if (reads[4]! != 0) then false else (reads[4]! != 0))
    [x12, (if x14 then 1 else 0), (if x15 then 1 else 0), (if x16 then 1 else 0), (if x17 then 1 else 0), (if x13 then 1 else 0)])
def IncrStage_actionBodies : List ActionBody := [
  { name := "testbench(IncrStage.recv_req)",
    reads := [1, 2, 3, 9, 10],
    writes := [1, 2, 3],
    runReads := (fun reads =>
    let x18 := (reads[4]! % 18446744073709551616)
    let x19 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x20 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x21 := (if (reads[3]! != 0) then x18 else (reads[2]! % 18446744073709551616))
    [(if x19 then 1 else 0), (if x20 then 1 else 0), x21]) },
  { name := "IncrStage.up_process",
    reads := [1, 2, 3, 4, 5, 6, 7, 8],
    writes := [2, 4, 5, 6, 7, 8],
    runReads := (fun reads =>
    let x22 := (if ((reads[0]! != 0) && (!(reads[3]! != 0))) then true else (reads[1]! != 0))
    let x23 := (((reads[2]! % 18446744073709551616) + 1) % 18446744073709551616)
    let x24 := (if ((reads[0]! != 0) && (!(reads[3]! != 0))) then true else (reads[3]! != 0))
    let x25 := (if ((reads[0]! != 0) && (!(reads[3]! != 0))) then false else (reads[4]! != 0))
    let x26 := (if ((reads[0]! != 0) && (!(reads[3]! != 0))) then x23 else (reads[5]! % 18446744073709551616))
    let x27 := (if ((reads[0]! != 0) && (!(reads[3]! != 0))) then x23 else (reads[7]! % 18446744073709551616))
    let x28 := (if ((reads[0]! != 0) && (!(reads[3]! != 0))) then true else (reads[6]! != 0))
    [(if x22 then 1 else 0), (if x24 then 1 else 0), (if x25 then 1 else 0), x26, (if x28 then 1 else 0), x27]) },
  { name := "IncrStage.up_send",
    reads := [4, 5, 11],
    writes := [5],
    runReads := (fun reads =>
    let x29 := (if ((reads[0]! != 0) && (reads[2]! != 0)) then true else (reads[1]! != 0))
    [(if x29 then 1 else 0)]) },
]
def IncrStage_summaries : List (String × Summary) :=
  IncrStage_actionBodies.map fun b => (b.name, b.summary)
def IncrStage_edgeComplete : Bool :=
  edgeCompleteBool IncrStage_actionBodies IncrStage_edges
theorem IncrStage_edgeComplete_true : IncrStage_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem IncrStage_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (IncrStage_actionBodies.map ActionBody.toAction) IncrStage_edges o₁)
    (h₂ : isLinearExtension (IncrStage_actionBodies.map ActionBody.toAction) IncrStage_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match IncrStage_commitBody.toAction.run s with | .ok s' => execSchedule (IncrStage_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match IncrStage_commitBody.toAction.run s with | .ok s' => execSchedule (IncrStage_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant IncrStage_commitBody IncrStage_actionBodies IncrStage_edges IncrStage_edgeComplete_true h₁ h₂ s
def comp_IncrStage : CorpusComp where
  name := "IncrStage"
  init := IncrStage_init
  step := IncrStage_step
  stateNames := ["val", "req.valid", "req.consumed", "req.payload", "out.valid", "out.consumed", "out.payload", "val_next.valid", "val_next.value"]
  inputNames := ["recv_req_called", "recv_req_arg0", "send_site0_ok"]
  outputNames := []
  obligationNames := ["overflow", "slot-lifecycle"]
  leaves := IncrStage_leaves
  summaries := IncrStage_summaries
  actions := IncrStage_actions
  edges := IncrStage_edges
  order := IncrStage_order
  commitBody := IncrStage_commitBody
  actionBodies := IncrStage_actionBodies
  extSize := 12
  scheduleTabled := none

end RatchetFormalLean.Corpus
