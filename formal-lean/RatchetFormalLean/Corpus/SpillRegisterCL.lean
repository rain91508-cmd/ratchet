import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## SpillRegisterCL: state=11 inputs=4 step=23 schedule=["testbench(SpillRegisterCL.deq)", "testbench(SpillRegisterCL.enq)", "testbench(SpillRegisterCL.peek)"] -/
def SpillRegisterCL_leaves : List Leaf := [
  ⟨0, "a_data", .state, none⟩,
  ⟨1, "a_data.init", .state, none⟩,
  ⟨2, "a_valid", .state, none⟩,
  ⟨3, "b_data", .state, none⟩,
  ⟨4, "b_data.init", .state, none⟩,
  ⟨5, "b_valid", .state, none⟩,
  ⟨6, "in_req.valid", .pendingSlot, none⟩,
  ⟨7, "in_req.consumed", .pendingSlot, none⟩,
  ⟨8, "in_req.payload", .state, none⟩,
  ⟨9, "taken.valid", .pendingSlot, none⟩,
  ⟨10, "taken.consumed", .pendingSlot, none⟩,
]
def SpillRegisterCL_actions : List String := ["testbench(SpillRegisterCL.enq)", "testbench(SpillRegisterCL.deq)", "testbench(SpillRegisterCL.peek)"]
def SpillRegisterCL_edges : List Edge := []
def SpillRegisterCL_order : List Nat := [1, 0, 2]
def SpillRegisterCL_init : List Nat := [0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0)]
private def SpillRegisterCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def SpillRegisterCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x15 := (if (env[9]! != 0) then true else (env[10]! != 0))
  let x16 := (if ((env[9]! != 0) && (env[5]! != 0)) then (env[3]! % 18446744073709551616) else (env[0]! % 18446744073709551616))
  let x17 := (if ((env[9]! != 0) && (env[5]! != 0)) then true else (env[1]! != 0))
  let x18 := (if ((env[9]! != 0) && (env[5]! != 0)) then false else (env[5]! != 0))
  let x19 := (if ((env[9]! != 0) && (!(env[5]! != 0))) then false else (env[2]! != 0))
  let x20 := (if (env[6]! != 0) then true else (env[7]! != 0))
  let x21 := (env[8]! % 18446744073709551616)
  let x22 := (if ((env[6]! != 0) && (!x19)) then x21 else x16)
  let x23 := (if ((env[6]! != 0) && (!x19)) then true else x17)
  let x24 := (if ((env[6]! != 0) && (!x19)) then true else x19)
  let x25 := ((env[6]! != 0) && (!(!x19)))
  let x26 := (if x25 then x21 else (env[3]! % 18446744073709551616))
  let x27 := (if x25 then true else (env[4]! != 0))
  let x28 := (if x25 then true else x18)
  let x29 := (if x20 then false else (env[6]! != 0))
  let x30 := (if x20 then false else x20)
  let x31 := (if x15 then false else (env[9]! != 0))
  let x32 := (if x15 then false else x15)
  let x33 := (if (env[11]! != 0) then true else x31)
  let x34 := (if (env[11]! != 0) then false else x32)
  let x35 := (env[13]! % 18446744073709551616)
  let x36 := (if (env[12]! != 0) then true else x29)
  let x37 := (if (env[12]! != 0) then false else x30)
  let x38 := (if (env[12]! != 0) then x35 else (env[8]! % 18446744073709551616))
  env |>.push (if x15 then 1 else 0) |>.push x16 |>.push (if x17 then 1 else 0) |>.push (if x18 then 1 else 0) |>.push (if x19 then 1 else 0) |>.push (if x20 then 1 else 0) |>.push x21 |>.push x22 |>.push (if x23 then 1 else 0) |>.push (if x24 then 1 else 0) |>.push (if x25 then 1 else 0) |>.push x26 |>.push (if x27 then 1 else 0) |>.push (if x28 then 1 else 0) |>.push (if x29 then 1 else 0) |>.push (if x30 then 1 else 0) |>.push (if x31 then 1 else 0) |>.push (if x32 then 1 else 0) |>.push (if x33 then 1 else 0) |>.push (if x34 then 1 else 0) |>.push x35 |>.push (if x36 then 1 else 0) |>.push (if x37 then 1 else 0) |>.push x38
def SpillRegisterCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := SpillRegisterCL_cse env
  let env := SpillRegisterCL_chunk0 env cseEnv
  ([(env[22]! % 18446744073709551616), (if (env[23]! != 0) then 1 else 0), (if (env[24]! != 0) then 1 else 0), (env[26]! % 18446744073709551616), (if (env[27]! != 0) then 1 else 0), (if (env[28]! != 0) then 1 else 0), (if (env[36]! != 0) then 1 else 0), (if (env[37]! != 0) then 1 else 0), (env[38]! % 18446744073709551616), (if (env[33]! != 0) then 1 else 0), (if (env[34]! != 0) then 1 else 0)], [(if (env[11]! != 0) then (env[22]! % 18446744073709551616) else 0), (if (env[14]! != 0) then (env[22]! % 18446744073709551616) else 0)], [(if (((env[9]! != 0) && (env[5]! != 0) && (!(env[4]! != 0))) || ((env[11]! != 0) && (!(env[23]! != 0))) || ((env[14]! != 0) && (!(env[23]! != 0)))) then 1 else 0), (if (((env[9]! != 0) && ((!(env[9]! != 0)) || (env[10]! != 0))) || ((env[6]! != 0) && ((!(env[6]! != 0)) || (env[7]! != 0))) || ((env[11]! != 0) && (env[31]! != 0) && (!(env[32]! != 0))) || ((env[12]! != 0) && (env[29]! != 0) && (!(env[30]! != 0)))) then 1 else 0)], (((!(env[11]! != 0)) || ((env[24]! != 0) && (!(env[31]! != 0)) && ((!(env[31]! != 0)) || (env[32]! != 0)))) && ((!(env[12]! != 0)) || (((!(env[24]! != 0)) || (!(env[28]! != 0))) && ((!(env[29]! != 0)) || (env[30]! != 0)))) && ((!(env[14]! != 0)) || (env[24]! != 0))))
def SpillRegisterCL_commitBody : ActionBody where
  name := "SpillRegisterCL.commit"
  reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  writes := [0, 1, 2, 3, 4, 5, 6, 7, 9, 10]
  runReads := (fun reads =>
    let x15 := (if (reads[9]! != 0) then true else (reads[10]! != 0))
    let x16 := (if ((reads[9]! != 0) && (reads[5]! != 0)) then (reads[3]! % 18446744073709551616) else (reads[0]! % 18446744073709551616))
    let x17 := (if ((reads[9]! != 0) && (reads[5]! != 0)) then true else (reads[1]! != 0))
    let x18 := (if ((reads[9]! != 0) && (reads[5]! != 0)) then false else (reads[5]! != 0))
    let x19 := (if ((reads[9]! != 0) && (!(reads[5]! != 0))) then false else (reads[2]! != 0))
    let x20 := (if (reads[6]! != 0) then true else (reads[7]! != 0))
    let x21 := (reads[8]! % 18446744073709551616)
    let x22 := (if ((reads[6]! != 0) && (!x19)) then x21 else x16)
    let x23 := (if ((reads[6]! != 0) && (!x19)) then true else x17)
    let x24 := (if ((reads[6]! != 0) && (!x19)) then true else x19)
    let x25 := ((reads[6]! != 0) && (!(!x19)))
    let x26 := (if x25 then x21 else (reads[3]! % 18446744073709551616))
    let x27 := (if x25 then true else (reads[4]! != 0))
    let x28 := (if x25 then true else x18)
    let x29 := (if x20 then false else (reads[6]! != 0))
    let x30 := (if x20 then false else x20)
    let x31 := (if x15 then false else (reads[9]! != 0))
    let x32 := (if x15 then false else x15)
    [x22, (if x23 then 1 else 0), (if x24 then 1 else 0), x26, (if x27 then 1 else 0), (if x28 then 1 else 0), (if x29 then 1 else 0), (if x30 then 1 else 0), (if x31 then 1 else 0), (if x32 then 1 else 0)])
def SpillRegisterCL_actionBodies : List ActionBody := [
  { name := "testbench(SpillRegisterCL.enq)",
    reads := [6, 7, 8, 12, 13],
    writes := [6, 7, 8],
    runReads := (fun reads =>
    let x35 := (reads[4]! % 18446744073709551616)
    let x36 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x37 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x38 := (if (reads[3]! != 0) then x35 else (reads[2]! % 18446744073709551616))
    [(if x36 then 1 else 0), (if x37 then 1 else 0), x38]) },
  { name := "testbench(SpillRegisterCL.deq)",
    reads := [0, 9, 10, 11],
    writes := [9, 10, 15],
    runReads := (fun reads =>
    let x33 := (if (reads[3]! != 0) then true else (reads[1]! != 0))
    let x34 := (if (reads[3]! != 0) then false else (reads[2]! != 0))
    [(if x33 then 1 else 0), (if x34 then 1 else 0), (if (reads[3]! != 0) then (reads[0]! % 18446744073709551616) else 0)]) },
  { name := "testbench(SpillRegisterCL.peek)",
    reads := [0, 14],
    writes := [16],
    runReads := (fun reads =>
    [(if (reads[1]! != 0) then (reads[0]! % 18446744073709551616) else 0)]) },
]
def SpillRegisterCL_summaries : List (String × Summary) :=
  SpillRegisterCL_actionBodies.map fun b => (b.name, b.summary)
def SpillRegisterCL_edgeComplete : Bool :=
  edgeCompleteBool SpillRegisterCL_actionBodies SpillRegisterCL_edges
theorem SpillRegisterCL_edgeComplete_true : SpillRegisterCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem SpillRegisterCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (SpillRegisterCL_actionBodies.map ActionBody.toAction) SpillRegisterCL_edges o₁)
    (h₂ : isLinearExtension (SpillRegisterCL_actionBodies.map ActionBody.toAction) SpillRegisterCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match SpillRegisterCL_commitBody.toAction.run s with | .ok s' => execSchedule (SpillRegisterCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match SpillRegisterCL_commitBody.toAction.run s with | .ok s' => execSchedule (SpillRegisterCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant SpillRegisterCL_commitBody SpillRegisterCL_actionBodies SpillRegisterCL_edges SpillRegisterCL_edgeComplete_true h₁ h₂ s
def comp_SpillRegisterCL : CorpusComp where
  name := "SpillRegisterCL"
  init := SpillRegisterCL_init
  step := SpillRegisterCL_step
  stateNames := ["a_data", "a_data.init", "a_valid", "b_data", "b_data.init", "b_valid", "in_req.valid", "in_req.consumed", "in_req.payload", "taken.valid", "taken.consumed"]
  inputNames := ["deq_called", "enq_called", "enq_arg0", "peek_called"]
  outputNames := ["deq_ret", "peek_ret"]
  obligationNames := ["poison", "slot-lifecycle"]
  leaves := SpillRegisterCL_leaves
  summaries := SpillRegisterCL_summaries
  actions := SpillRegisterCL_actions
  edges := SpillRegisterCL_edges
  order := SpillRegisterCL_order
  commitBody := SpillRegisterCL_commitBody
  actionBodies := SpillRegisterCL_actionBodies
  extSize := 17
  scheduleTabled := none

end RatchetFormalLean.Corpus
