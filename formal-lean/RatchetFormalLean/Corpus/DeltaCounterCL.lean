import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## DeltaCounterCL: state=11 inputs=9 step=42 schedule=["testbench(DeltaCounterCL.overflow)", "testbench(DeltaCounterCL.q)", "testbench(DeltaCounterCL.step)"] -/
def DeltaCounterCL_leaves : List Leaf := [
  ⟨0, "q", .state, none⟩,
  ⟨1, "ext", .state, none⟩,
  ⟨2, "sticky", .state, none⟩,
  ⟨3, "req.valid", .pendingSlot, none⟩,
  ⟨4, "req.consumed", .pendingSlot, none⟩,
  ⟨5, "req.payload.clr", .state, none⟩,
  ⟨6, "req.payload.en", .state, none⟩,
  ⟨7, "req.payload.load", .state, none⟩,
  ⟨8, "req.payload.down", .state, none⟩,
  ⟨9, "req.payload.delta", .state, none⟩,
  ⟨10, "req.payload.d", .state, none⟩,
]
def DeltaCounterCL_actions : List String := ["testbench(DeltaCounterCL.step)", "testbench(DeltaCounterCL.q)", "testbench(DeltaCounterCL.overflow)"]
def DeltaCounterCL_edges : List Edge := []
def DeltaCounterCL_order : List Nat := [2, 1, 0]
def DeltaCounterCL_init : List Nat := [0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0]
private def DeltaCounterCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def DeltaCounterCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x20 := (if (env[3]! != 0) then true else (env[4]! != 0))
  let x21 := (env[5]! != 0)
  let x22 := (env[10]! % 256)
  let x23 := (env[9]! % 256)
  let x24 := (env[8]! != 0)
  let x25 := (env[6]! != 0)
  let x26 := (env[7]! != 0)
  let x27 := (env[1]! != 0)
  let x28 := (env[0]! % 256)
  let x29 := (env[2]! != 0)
  let x30 := x21
  let x31 := x22
  let x32 := x23
  let x33 := x24
  let x34 := x25
  let x35 := x26
  let x36 := ((env[3]! != 0) && (!((env[3]! != 0) && x30)) && x35 && (!((env[3]! != 0) && x30)))
  let x37 := (((env[3]! != 0) && x30) || x36)
  let x38 := ((env[3]! != 0) && (!x37) && (!x34) && (!x37))
  let x39 := (x37 || x38)
  let x40 := (if x33 then (x32 > x28) else (x28 > ((255 + 256 - x32) % 256)))
  let x41 := (x29 || x40)
  let x42 := (if ((env[3]! != 0) && x30) then false else false)
  let x43 := (if x36 then false else x42)
  let x44 := (if (!x39) then (if x33 then (!(x27 == x40)) else (!(x27 == x40))) else (if x38 then x27 else x43))
  let x45 := (if (!x39) then (if x33 then ((x28 + 256 - x32) % 256) else ((x28 + x32) % 256)) else (if x38 then x28 else (if x36 then x31 else (if ((env[3]! != 0) && x30) then 0 else 0))))
  let x46 := (if (!x39) then (if x33 then x41 else x41) else (if x38 then x29 else x43))
  let x47 := (if (env[3]! != 0) then x45 else (env[0]! % 256))
  let x48 := (if (env[3]! != 0) then x44 else (env[1]! != 0))
  let x49 := (if (env[3]! != 0) then x46 else (env[2]! != 0))
  let x50 := (if x20 then false else (env[3]! != 0))
  let x51 := (if x20 then false else x20)
  let x52 := (env[14]! != 0)
  let x53 := (env[19]! % 256)
  let x54 := (env[18]! % 256)
  let x55 := (env[17]! != 0)
  let x56 := (env[15]! != 0)
  let x57 := (env[16]! != 0)
  let x58 := (if (env[13]! != 0) then true else x50)
  let x59 := (if (env[13]! != 0) then false else x51)
  let x60 := (if (env[13]! != 0) then x52 else (env[5]! != 0))
  let x61 := (if (env[13]! != 0) then x53 else (env[10]! % 256))
  let x62 := (if (env[13]! != 0) then x54 else (env[9]! % 256))
  let x63 := (if (env[13]! != 0) then x55 else (env[8]! != 0))
  let x64 := (if (env[13]! != 0) then x56 else (env[6]! != 0))
  let x65 := (if (env[13]! != 0) then x57 else (env[7]! != 0))
  env |>.push (if x20 then 1 else 0) |>.push (if x21 then 1 else 0) |>.push x22 |>.push x23 |>.push (if x24 then 1 else 0) |>.push (if x25 then 1 else 0) |>.push (if x26 then 1 else 0) |>.push (if x27 then 1 else 0) |>.push x28 |>.push (if x29 then 1 else 0) |>.push (if x30 then 1 else 0) |>.push x31 |>.push x32 |>.push (if x33 then 1 else 0) |>.push (if x34 then 1 else 0) |>.push (if x35 then 1 else 0) |>.push (if x36 then 1 else 0) |>.push (if x37 then 1 else 0) |>.push (if x38 then 1 else 0) |>.push (if x39 then 1 else 0) |>.push (if x40 then 1 else 0) |>.push (if x41 then 1 else 0) |>.push (if x42 then 1 else 0) |>.push (if x43 then 1 else 0) |>.push (if x44 then 1 else 0) |>.push x45 |>.push (if x46 then 1 else 0) |>.push x47 |>.push (if x48 then 1 else 0) |>.push (if x49 then 1 else 0) |>.push (if x50 then 1 else 0) |>.push (if x51 then 1 else 0) |>.push (if x52 then 1 else 0) |>.push x53 |>.push x54 |>.push (if x55 then 1 else 0) |>.push (if x56 then 1 else 0) |>.push (if x57 then 1 else 0) |>.push (if x58 then 1 else 0) |>.push (if x59 then 1 else 0) |>.push (if x60 then 1 else 0) |>.push x61 |>.push x62 |>.push (if x63 then 1 else 0) |>.push (if x64 then 1 else 0) |>.push (if x65 then 1 else 0)
def DeltaCounterCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := DeltaCounterCL_cse env
  let env := DeltaCounterCL_chunk0 env cseEnv
  ([(env[47]! % 256), (if (env[48]! != 0) then 1 else 0), (if (env[49]! != 0) then 1 else 0), (if (env[58]! != 0) then 1 else 0), (if (env[59]! != 0) then 1 else 0), (if (env[60]! != 0) then 1 else 0), (if (env[64]! != 0) then 1 else 0), (if (env[65]! != 0) then 1 else 0), (if (env[63]! != 0) then 1 else 0), (env[62]! % 256), (env[61]! % 256)], [(if (if (env[11]! != 0) then (env[48]! != 0) else false) then 1 else 0), (if (env[12]! != 0) then (env[47]! % 256) else 0)], [(if (((env[3]! != 0) && ((!(env[3]! != 0)) || (env[4]! != 0))) || ((env[13]! != 0) && (env[50]! != 0) && (!(env[51]! != 0)))) then 1 else 0)], (((!(env[13]! != 0)) || (!(env[50]! != 0)) || (env[51]! != 0))))
def DeltaCounterCL_commitBody : ActionBody where
  name := "DeltaCounterCL.commit"
  reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  writes := [0, 1, 2, 3, 4]
  runReads := (fun reads =>
    let x20 := (if (reads[3]! != 0) then true else (reads[4]! != 0))
    let x21 := (reads[5]! != 0)
    let x22 := (reads[10]! % 256)
    let x23 := (reads[9]! % 256)
    let x24 := (reads[8]! != 0)
    let x25 := (reads[6]! != 0)
    let x26 := (reads[7]! != 0)
    let x27 := (reads[1]! != 0)
    let x28 := (reads[0]! % 256)
    let x29 := (reads[2]! != 0)
    let x30 := x21
    let x31 := x22
    let x32 := x23
    let x33 := x24
    let x34 := x25
    let x35 := x26
    let x36 := ((reads[3]! != 0) && (!((reads[3]! != 0) && x30)) && x35 && (!((reads[3]! != 0) && x30)))
    let x37 := (((reads[3]! != 0) && x30) || x36)
    let x38 := ((reads[3]! != 0) && (!x37) && (!x34) && (!x37))
    let x39 := (x37 || x38)
    let x40 := (if x33 then (x32 > x28) else (x28 > ((255 + 256 - x32) % 256)))
    let x41 := (x29 || x40)
    let x42 := (if ((reads[3]! != 0) && x30) then false else false)
    let x43 := (if x36 then false else x42)
    let x44 := (if (!x39) then (if x33 then (!(x27 == x40)) else (!(x27 == x40))) else (if x38 then x27 else x43))
    let x45 := (if (!x39) then (if x33 then ((x28 + 256 - x32) % 256) else ((x28 + x32) % 256)) else (if x38 then x28 else (if x36 then x31 else (if ((reads[3]! != 0) && x30) then 0 else 0))))
    let x46 := (if (!x39) then (if x33 then x41 else x41) else (if x38 then x29 else x43))
    let x47 := (if (reads[3]! != 0) then x45 else (reads[0]! % 256))
    let x48 := (if (reads[3]! != 0) then x44 else (reads[1]! != 0))
    let x49 := (if (reads[3]! != 0) then x46 else (reads[2]! != 0))
    let x50 := (if x20 then false else (reads[3]! != 0))
    let x51 := (if x20 then false else x20)
    [x47, (if x48 then 1 else 0), (if x49 then 1 else 0), (if x50 then 1 else 0), (if x51 then 1 else 0)])
def DeltaCounterCL_actionBodies : List ActionBody := [
  { name := "testbench(DeltaCounterCL.step)",
    reads := [3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19],
    writes := [3, 4, 5, 6, 7, 8, 9, 10],
    runReads := (fun reads =>
    let x52 := (reads[9]! != 0)
    let x53 := (reads[14]! % 256)
    let x54 := (reads[13]! % 256)
    let x55 := (reads[12]! != 0)
    let x56 := (reads[10]! != 0)
    let x57 := (reads[11]! != 0)
    let x58 := (if (reads[8]! != 0) then true else (reads[0]! != 0))
    let x59 := (if (reads[8]! != 0) then false else (reads[1]! != 0))
    let x60 := (if (reads[8]! != 0) then x52 else (reads[2]! != 0))
    let x61 := (if (reads[8]! != 0) then x53 else (reads[7]! % 256))
    let x62 := (if (reads[8]! != 0) then x54 else (reads[6]! % 256))
    let x63 := (if (reads[8]! != 0) then x55 else (reads[5]! != 0))
    let x64 := (if (reads[8]! != 0) then x56 else (reads[3]! != 0))
    let x65 := (if (reads[8]! != 0) then x57 else (reads[4]! != 0))
    [(if x58 then 1 else 0), (if x59 then 1 else 0), (if x60 then 1 else 0), (if x64 then 1 else 0), (if x65 then 1 else 0), (if x63 then 1 else 0), x62, x61]) },
  { name := "testbench(DeltaCounterCL.q)",
    reads := [0, 12],
    writes := [21],
    runReads := (fun reads =>
    [(if (reads[1]! != 0) then (reads[0]! % 256) else 0)]) },
  { name := "testbench(DeltaCounterCL.overflow)",
    reads := [1, 11],
    writes := [20],
    runReads := (fun reads =>
    [(if (if (reads[1]! != 0) then (reads[0]! != 0) else false) then 1 else 0)]) },
]
def DeltaCounterCL_summaries : List (String × Summary) :=
  DeltaCounterCL_actionBodies.map fun b => (b.name, b.summary)
def DeltaCounterCL_edgeComplete : Bool :=
  edgeCompleteBool DeltaCounterCL_actionBodies DeltaCounterCL_edges
theorem DeltaCounterCL_edgeComplete_true : DeltaCounterCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem DeltaCounterCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (DeltaCounterCL_actionBodies.map ActionBody.toAction) DeltaCounterCL_edges o₁)
    (h₂ : isLinearExtension (DeltaCounterCL_actionBodies.map ActionBody.toAction) DeltaCounterCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match DeltaCounterCL_commitBody.toAction.run s with | .ok s' => execSchedule (DeltaCounterCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match DeltaCounterCL_commitBody.toAction.run s with | .ok s' => execSchedule (DeltaCounterCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant DeltaCounterCL_commitBody DeltaCounterCL_actionBodies DeltaCounterCL_edges DeltaCounterCL_edgeComplete_true h₁ h₂ s
def comp_DeltaCounterCL : CorpusComp where
  name := "DeltaCounterCL"
  init := DeltaCounterCL_init
  step := DeltaCounterCL_step
  stateNames := ["q", "ext", "sticky", "req.valid", "req.consumed", "req.payload.clr", "req.payload.en", "req.payload.load", "req.payload.down", "req.payload.delta", "req.payload.d"]
  inputNames := ["overflow_called", "q_called", "step_called", "step_arg0.clr", "step_arg0.en", "step_arg0.load", "step_arg0.down", "step_arg0.delta", "step_arg0.d"]
  outputNames := ["overflow_ret", "q_ret"]
  obligationNames := ["slot-lifecycle"]
  leaves := DeltaCounterCL_leaves
  summaries := DeltaCounterCL_summaries
  actions := DeltaCounterCL_actions
  edges := DeltaCounterCL_edges
  order := DeltaCounterCL_order
  commitBody := DeltaCounterCL_commitBody
  actionBodies := DeltaCounterCL_actionBodies
  extSize := 22
  scheduleTabled := none

end RatchetFormalLean.Corpus
