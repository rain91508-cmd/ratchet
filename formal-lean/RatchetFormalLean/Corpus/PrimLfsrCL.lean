import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## PrimLfsrCL: state=7 inputs=7 step=26 schedule=["testbench(PrimLfsrCL.full_state)", "testbench(PrimLfsrCL.state_out)", "testbench(PrimLfsrCL.step)"] -/
def PrimLfsrCL_leaves : List Leaf := [
  ⟨0, "state", .state, none⟩,
  ⟨1, "req.valid", .pendingSlot, none⟩,
  ⟨2, "req.consumed", .pendingSlot, none⟩,
  ⟨3, "req.payload.seed_en", .state, none⟩,
  ⟨4, "req.payload.seed", .state, none⟩,
  ⟨5, "req.payload.en", .state, none⟩,
  ⟨6, "req.payload.entropy", .state, none⟩,
]
def PrimLfsrCL_actions : List String := ["testbench(PrimLfsrCL.step)", "testbench(PrimLfsrCL.state_out)", "testbench(PrimLfsrCL.full_state)"]
def PrimLfsrCL_edges : List Edge := []
def PrimLfsrCL_order : List Nat := [2, 1, 0]
def PrimLfsrCL_init : List Nat := [1, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), 0]
private def PrimLfsrCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def PrimLfsrCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x14 := (if (env[1]! != 0) then true else (env[2]! != 0))
  let x15 := (env[5]! != 0)
  let x16 := (env[6]! % 16)
  let x17 := (env[4]! % 256)
  let x18 := (env[3]! != 0)
  let x19 := (if ((env[1]! != 0) && x18) then x17 else (env[0]! % 256))
  let x20 := x18
  let x21 := x19
  let x22 := (if ((env[1]! != 0) && (!x18) && x15 && (x21 == 0)) then ((1 / 1) % 256) else x19)
  let x23 := x22
  let x24 := ((184 / 1) % 256)
  let x25 := x16
  let x26 := (if ((env[1]! != 0) && (!x18) && (!(x15 && (x21 == 0))) && x15) then (if ((Nat.land (if ((0 / 1) % 256) >= 8 then 0 else x23 / 2 ^ ((0 / 1) % 256)) 1) == 1) then (Nat.xor (Nat.xor x25 x24) (if 1 >= 8 then 0 else x23 / 2 ^ 1)) else (Nat.xor x25 (if 1 >= 8 then 0 else x23 / 2 ^ 1))) else x22)
  let x27 := (if x14 then false else (env[1]! != 0))
  let x28 := (if x14 then false else x14)
  let x29 := x26
  let x30 := (env[12]! != 0)
  let x31 := (env[13]! % 16)
  let x32 := (env[11]! % 256)
  let x33 := (env[10]! != 0)
  let x34 := (if (env[9]! != 0) then true else x27)
  let x35 := (if (env[9]! != 0) then false else x28)
  let x36 := (if (env[9]! != 0) then x30 else (env[5]! != 0))
  let x37 := (if (env[9]! != 0) then x31 else (env[6]! % 16))
  let x38 := (if (env[9]! != 0) then x32 else (env[4]! % 256))
  let x39 := (if (env[9]! != 0) then x33 else (env[3]! != 0))
  env |>.push (if x14 then 1 else 0) |>.push (if x15 then 1 else 0) |>.push x16 |>.push x17 |>.push (if x18 then 1 else 0) |>.push x19 |>.push (if x20 then 1 else 0) |>.push x21 |>.push x22 |>.push x23 |>.push x24 |>.push x25 |>.push x26 |>.push (if x27 then 1 else 0) |>.push (if x28 then 1 else 0) |>.push x29 |>.push (if x30 then 1 else 0) |>.push x31 |>.push x32 |>.push (if x33 then 1 else 0) |>.push (if x34 then 1 else 0) |>.push (if x35 then 1 else 0) |>.push (if x36 then 1 else 0) |>.push x37 |>.push x38 |>.push (if x39 then 1 else 0)
def PrimLfsrCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := PrimLfsrCL_cse env
  let env := PrimLfsrCL_chunk0 env cseEnv
  ([(env[26]! % 256), (if (env[34]! != 0) then 1 else 0), (if (env[35]! != 0) then 1 else 0), (if (env[39]! != 0) then 1 else 0), (env[38]! % 256), (if (env[36]! != 0) then 1 else 0), (env[37]! % 16)], [(if (env[7]! != 0) then (env[26]! % 256) else 0), (if (env[8]! != 0) then (((env[29]! % 256) / 1) % 16) else 0)], [(if (((env[1]! != 0) && (!(env[18]! != 0)) && (!((env[15]! != 0) && ((env[21]! % 256) == 0))) && (env[15]! != 0) && (0 >= 8)) || ((env[8]! != 0) && (0 > 4))) then 1 else 0), (if (((env[1]! != 0) && ((!(env[1]! != 0)) || (env[2]! != 0))) || ((env[9]! != 0) && (env[27]! != 0) && (!(env[28]! != 0)))) then 1 else 0)], (((!(env[9]! != 0)) || (!(env[27]! != 0)) || (env[28]! != 0))))
def PrimLfsrCL_commitBody : ActionBody where
  name := "PrimLfsrCL.commit"
  reads := [0, 1, 2, 3, 4, 5, 6]
  writes := [0, 1, 2]
  runReads := (fun reads =>
    let x14 := (if (reads[1]! != 0) then true else (reads[2]! != 0))
    let x15 := (reads[5]! != 0)
    let x16 := (reads[6]! % 16)
    let x17 := (reads[4]! % 256)
    let x18 := (reads[3]! != 0)
    let x19 := (if ((reads[1]! != 0) && x18) then x17 else (reads[0]! % 256))
    let x21 := x19
    let x22 := (if ((reads[1]! != 0) && (!x18) && x15 && (x21 == 0)) then ((1 / 1) % 256) else x19)
    let x23 := x22
    let x24 := ((184 / 1) % 256)
    let x25 := x16
    let x26 := (if ((reads[1]! != 0) && (!x18) && (!(x15 && (x21 == 0))) && x15) then (if ((Nat.land (if ((0 / 1) % 256) >= 8 then 0 else x23 / 2 ^ ((0 / 1) % 256)) 1) == 1) then (Nat.xor (Nat.xor x25 x24) (if 1 >= 8 then 0 else x23 / 2 ^ 1)) else (Nat.xor x25 (if 1 >= 8 then 0 else x23 / 2 ^ 1))) else x22)
    let x27 := (if x14 then false else (reads[1]! != 0))
    let x28 := (if x14 then false else x14)
    [x26, (if x27 then 1 else 0), (if x28 then 1 else 0)])
def PrimLfsrCL_actionBodies : List ActionBody := [
  { name := "testbench(PrimLfsrCL.step)",
    reads := [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13],
    writes := [1, 2, 3, 4, 5, 6],
    runReads := (fun reads =>
    let x30 := (reads[9]! != 0)
    let x31 := (reads[10]! % 16)
    let x32 := (reads[8]! % 256)
    let x33 := (reads[7]! != 0)
    let x34 := (if (reads[6]! != 0) then true else (reads[0]! != 0))
    let x35 := (if (reads[6]! != 0) then false else (reads[1]! != 0))
    let x36 := (if (reads[6]! != 0) then x30 else (reads[4]! != 0))
    let x37 := (if (reads[6]! != 0) then x31 else (reads[5]! % 16))
    let x38 := (if (reads[6]! != 0) then x32 else (reads[3]! % 256))
    let x39 := (if (reads[6]! != 0) then x33 else (reads[2]! != 0))
    [(if x34 then 1 else 0), (if x35 then 1 else 0), (if x39 then 1 else 0), x38, (if x36 then 1 else 0), x37]) },
  { name := "testbench(PrimLfsrCL.state_out)",
    reads := [0, 8],
    writes := [15],
    runReads := (fun reads =>
    let x29 := (reads[0]! % 256)
    [(if (reads[1]! != 0) then ((x29 / 1) % 16) else 0)]) },
  { name := "testbench(PrimLfsrCL.full_state)",
    reads := [0, 7],
    writes := [14],
    runReads := (fun reads =>
    [(if (reads[1]! != 0) then (reads[0]! % 256) else 0)]) },
]
def PrimLfsrCL_summaries : List (String × Summary) :=
  PrimLfsrCL_actionBodies.map fun b => (b.name, b.summary)
def PrimLfsrCL_edgeComplete : Bool :=
  edgeCompleteBool PrimLfsrCL_actionBodies PrimLfsrCL_edges
theorem PrimLfsrCL_edgeComplete_true : PrimLfsrCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem PrimLfsrCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (PrimLfsrCL_actionBodies.map ActionBody.toAction) PrimLfsrCL_edges o₁)
    (h₂ : isLinearExtension (PrimLfsrCL_actionBodies.map ActionBody.toAction) PrimLfsrCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match PrimLfsrCL_commitBody.toAction.run s with | .ok s' => execSchedule (PrimLfsrCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match PrimLfsrCL_commitBody.toAction.run s with | .ok s' => execSchedule (PrimLfsrCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant PrimLfsrCL_commitBody PrimLfsrCL_actionBodies PrimLfsrCL_edges PrimLfsrCL_edgeComplete_true h₁ h₂ s
def comp_PrimLfsrCL : CorpusComp where
  name := "PrimLfsrCL"
  init := PrimLfsrCL_init
  step := PrimLfsrCL_step
  stateNames := ["state", "req.valid", "req.consumed", "req.payload.seed_en", "req.payload.seed", "req.payload.en", "req.payload.entropy"]
  inputNames := ["full_state_called", "state_out_called", "step_called", "step_arg0.seed_en", "step_arg0.seed", "step_arg0.en", "step_arg0.entropy"]
  outputNames := ["full_state_ret", "state_out_ret"]
  obligationNames := ["oob", "slot-lifecycle"]
  leaves := PrimLfsrCL_leaves
  summaries := PrimLfsrCL_summaries
  actions := PrimLfsrCL_actions
  edges := PrimLfsrCL_edges
  order := PrimLfsrCL_order
  commitBody := PrimLfsrCL_commitBody
  actionBodies := PrimLfsrCL_actionBodies
  extSize := 16
  scheduleTabled := none

end RatchetFormalLean.Corpus
