import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## CounterCL: state=10 inputs=8 step=47 schedule=["testbench(CounterCL.overflow)", "testbench(CounterCL.q)", "testbench(CounterCL.step)"] -/
def CounterCL_leaves : List Leaf := [
  ⟨0, "q", .state, none⟩,
  ⟨1, "ext", .state, none⟩,
  ⟨2, "sticky", .state, none⟩,
  ⟨3, "req.valid", .pendingSlot, none⟩,
  ⟨4, "req.consumed", .pendingSlot, none⟩,
  ⟨5, "req.payload.clr", .state, none⟩,
  ⟨6, "req.payload.en", .state, none⟩,
  ⟨7, "req.payload.load", .state, none⟩,
  ⟨8, "req.payload.down", .state, none⟩,
  ⟨9, "req.payload.d", .state, none⟩,
]
def CounterCL_actions : List String := ["testbench(CounterCL.step)", "testbench(CounterCL.q)", "testbench(CounterCL.overflow)"]
def CounterCL_edges : List Edge := []
def CounterCL_order : List Nat := [2, 1, 0]
def CounterCL_init : List Nat := [0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0]
private def CounterCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def CounterCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x18 := (if (env[3]! != 0) then true else (env[4]! != 0))
  let x19 := (env[5]! != 0)
  let x20 := (env[9]! % 256)
  let x21 := (env[8]! != 0)
  let x22 := (env[6]! != 0)
  let x23 := (env[7]! != 0)
  let x24 := (env[1]! != 0)
  let x25 := (env[0]! % 256)
  let x26 := (env[2]! != 0)
  let x27 := x19
  let x28 := x20
  let x29 := x21
  let x30 := x22
  let x31 := x23
  let x32 := x24
  let x33 := x25
  let x34 := x26
  let x35 := x27
  let x36 := x28
  let x37 := ((1 / 1) % 256)
  let x38 := x29
  let x39 := x30
  let x40 := x31
  let x41 := ((env[3]! != 0) && (!((env[3]! != 0) && x35)) && x40 && (!((env[3]! != 0) && x35)))
  let x42 := (((env[3]! != 0) && x35) || x41)
  let x43 := ((env[3]! != 0) && (!x42) && (!x39) && (!x42))
  let x44 := (x42 || x43)
  let x45 := (if x38 then (x37 > x33) else (x33 > ((255 + 256 - x37) % 256)))
  let x46 := (x34 || x45)
  let x47 := (if ((env[3]! != 0) && x35) then false else false)
  let x48 := (if x41 then false else x47)
  let x49 := (if (!x44) then (if x38 then (!(x32 == x45)) else (!(x32 == x45))) else (if x43 then x32 else x48))
  let x50 := (if (!x44) then (if x38 then ((x33 + 256 - x37) % 256) else ((x33 + x37) % 256)) else (if x43 then x33 else (if x41 then x36 else (if ((env[3]! != 0) && x35) then 0 else 0))))
  let x51 := (if (!x44) then (if x38 then x46 else x46) else (if x43 then x34 else x48))
  let x52 := (if (env[3]! != 0) then x50 else (env[0]! % 256))
  let x53 := (if (env[3]! != 0) then x49 else (env[1]! != 0))
  let x54 := (if (env[3]! != 0) then x51 else (env[2]! != 0))
  let x55 := (if x18 then false else (env[3]! != 0))
  let x56 := (if x18 then false else x18)
  let x57 := (env[13]! != 0)
  let x58 := (env[17]! % 256)
  let x59 := (env[16]! != 0)
  let x60 := (env[14]! != 0)
  let x61 := (env[15]! != 0)
  let x62 := (if (env[12]! != 0) then true else x55)
  let x63 := (if (env[12]! != 0) then false else x56)
  let x64 := (if (env[12]! != 0) then x57 else (env[5]! != 0))
  let x65 := (if (env[12]! != 0) then x58 else (env[9]! % 256))
  let x66 := (if (env[12]! != 0) then x59 else (env[8]! != 0))
  let x67 := (if (env[12]! != 0) then x60 else (env[6]! != 0))
  let x68 := (if (env[12]! != 0) then x61 else (env[7]! != 0))
  env |>.push (if x18 then 1 else 0) |>.push (if x19 then 1 else 0) |>.push x20 |>.push (if x21 then 1 else 0) |>.push (if x22 then 1 else 0) |>.push (if x23 then 1 else 0) |>.push (if x24 then 1 else 0) |>.push x25 |>.push (if x26 then 1 else 0) |>.push (if x27 then 1 else 0) |>.push x28 |>.push (if x29 then 1 else 0) |>.push (if x30 then 1 else 0) |>.push (if x31 then 1 else 0) |>.push (if x32 then 1 else 0) |>.push x33 |>.push (if x34 then 1 else 0) |>.push (if x35 then 1 else 0) |>.push x36 |>.push x37 |>.push (if x38 then 1 else 0) |>.push (if x39 then 1 else 0) |>.push (if x40 then 1 else 0) |>.push (if x41 then 1 else 0) |>.push (if x42 then 1 else 0) |>.push (if x43 then 1 else 0) |>.push (if x44 then 1 else 0) |>.push (if x45 then 1 else 0) |>.push (if x46 then 1 else 0) |>.push (if x47 then 1 else 0) |>.push (if x48 then 1 else 0) |>.push (if x49 then 1 else 0) |>.push x50 |>.push (if x51 then 1 else 0) |>.push x52 |>.push (if x53 then 1 else 0) |>.push (if x54 then 1 else 0) |>.push (if x55 then 1 else 0) |>.push (if x56 then 1 else 0) |>.push (if x57 then 1 else 0) |>.push x58 |>.push (if x59 then 1 else 0) |>.push (if x60 then 1 else 0) |>.push (if x61 then 1 else 0) |>.push (if x62 then 1 else 0) |>.push (if x63 then 1 else 0) |>.push (if x64 then 1 else 0) |>.push x65 |>.push (if x66 then 1 else 0) |>.push (if x67 then 1 else 0) |>.push (if x68 then 1 else 0)
def CounterCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := CounterCL_cse env
  let env := CounterCL_chunk0 env cseEnv
  ([(env[52]! % 256), (if (env[53]! != 0) then 1 else 0), (if (env[54]! != 0) then 1 else 0), (if (env[62]! != 0) then 1 else 0), (if (env[63]! != 0) then 1 else 0), (if (env[64]! != 0) then 1 else 0), (if (env[67]! != 0) then 1 else 0), (if (env[68]! != 0) then 1 else 0), (if (env[66]! != 0) then 1 else 0), (env[65]! % 256)], [(if (if (env[10]! != 0) then (env[53]! != 0) else false) then 1 else 0), (if (env[11]! != 0) then (env[52]! % 256) else 0)], [(if (((env[3]! != 0) && ((!(env[3]! != 0)) || (env[4]! != 0))) || ((env[12]! != 0) && (env[55]! != 0) && (!(env[56]! != 0)))) then 1 else 0)], (((!(env[12]! != 0)) || (!(env[55]! != 0)) || (env[56]! != 0))))
def CounterCL_commitBody : ActionBody where
  name := "CounterCL.commit"
  reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  writes := [0, 1, 2, 3, 4]
  runReads := (fun reads =>
    let x18 := (if (reads[3]! != 0) then true else (reads[4]! != 0))
    let x19 := (reads[5]! != 0)
    let x20 := (reads[9]! % 256)
    let x21 := (reads[8]! != 0)
    let x22 := (reads[6]! != 0)
    let x23 := (reads[7]! != 0)
    let x24 := (reads[1]! != 0)
    let x25 := (reads[0]! % 256)
    let x26 := (reads[2]! != 0)
    let x27 := x19
    let x28 := x20
    let x29 := x21
    let x30 := x22
    let x31 := x23
    let x32 := x24
    let x33 := x25
    let x34 := x26
    let x35 := x27
    let x36 := x28
    let x37 := ((1 / 1) % 256)
    let x38 := x29
    let x39 := x30
    let x40 := x31
    let x41 := ((reads[3]! != 0) && (!((reads[3]! != 0) && x35)) && x40 && (!((reads[3]! != 0) && x35)))
    let x42 := (((reads[3]! != 0) && x35) || x41)
    let x43 := ((reads[3]! != 0) && (!x42) && (!x39) && (!x42))
    let x44 := (x42 || x43)
    let x45 := (if x38 then (x37 > x33) else (x33 > ((255 + 256 - x37) % 256)))
    let x46 := (x34 || x45)
    let x47 := (if ((reads[3]! != 0) && x35) then false else false)
    let x48 := (if x41 then false else x47)
    let x49 := (if (!x44) then (if x38 then (!(x32 == x45)) else (!(x32 == x45))) else (if x43 then x32 else x48))
    let x50 := (if (!x44) then (if x38 then ((x33 + 256 - x37) % 256) else ((x33 + x37) % 256)) else (if x43 then x33 else (if x41 then x36 else (if ((reads[3]! != 0) && x35) then 0 else 0))))
    let x51 := (if (!x44) then (if x38 then x46 else x46) else (if x43 then x34 else x48))
    let x52 := (if (reads[3]! != 0) then x50 else (reads[0]! % 256))
    let x53 := (if (reads[3]! != 0) then x49 else (reads[1]! != 0))
    let x54 := (if (reads[3]! != 0) then x51 else (reads[2]! != 0))
    let x55 := (if x18 then false else (reads[3]! != 0))
    let x56 := (if x18 then false else x18)
    [x52, (if x53 then 1 else 0), (if x54 then 1 else 0), (if x55 then 1 else 0), (if x56 then 1 else 0)])
def CounterCL_actionBodies : List ActionBody := [
  { name := "testbench(CounterCL.step)",
    reads := [3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17],
    writes := [3, 4, 5, 6, 7, 8, 9],
    runReads := (fun reads =>
    let x57 := (reads[8]! != 0)
    let x58 := (reads[12]! % 256)
    let x59 := (reads[11]! != 0)
    let x60 := (reads[9]! != 0)
    let x61 := (reads[10]! != 0)
    let x62 := (if (reads[7]! != 0) then true else (reads[0]! != 0))
    let x63 := (if (reads[7]! != 0) then false else (reads[1]! != 0))
    let x64 := (if (reads[7]! != 0) then x57 else (reads[2]! != 0))
    let x65 := (if (reads[7]! != 0) then x58 else (reads[6]! % 256))
    let x66 := (if (reads[7]! != 0) then x59 else (reads[5]! != 0))
    let x67 := (if (reads[7]! != 0) then x60 else (reads[3]! != 0))
    let x68 := (if (reads[7]! != 0) then x61 else (reads[4]! != 0))
    [(if x62 then 1 else 0), (if x63 then 1 else 0), (if x64 then 1 else 0), (if x67 then 1 else 0), (if x68 then 1 else 0), (if x66 then 1 else 0), x65]) },
  { name := "testbench(CounterCL.q)",
    reads := [0, 11],
    writes := [19],
    runReads := (fun reads =>
    [(if (reads[1]! != 0) then (reads[0]! % 256) else 0)]) },
  { name := "testbench(CounterCL.overflow)",
    reads := [1, 10],
    writes := [18],
    runReads := (fun reads =>
    [(if (if (reads[1]! != 0) then (reads[0]! != 0) else false) then 1 else 0)]) },
]
def CounterCL_summaries : List (String × Summary) :=
  CounterCL_actionBodies.map fun b => (b.name, b.summary)
def CounterCL_edgeComplete : Bool :=
  edgeCompleteBool CounterCL_actionBodies CounterCL_edges
theorem CounterCL_edgeComplete_true : CounterCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem CounterCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (CounterCL_actionBodies.map ActionBody.toAction) CounterCL_edges o₁)
    (h₂ : isLinearExtension (CounterCL_actionBodies.map ActionBody.toAction) CounterCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match CounterCL_commitBody.toAction.run s with | .ok s' => execSchedule (CounterCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match CounterCL_commitBody.toAction.run s with | .ok s' => execSchedule (CounterCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant CounterCL_commitBody CounterCL_actionBodies CounterCL_edges CounterCL_edgeComplete_true h₁ h₂ s
def comp_CounterCL : CorpusComp where
  name := "CounterCL"
  init := CounterCL_init
  step := CounterCL_step
  stateNames := ["q", "ext", "sticky", "req.valid", "req.consumed", "req.payload.clr", "req.payload.en", "req.payload.load", "req.payload.down", "req.payload.d"]
  inputNames := ["overflow_called", "q_called", "step_called", "step_arg0.clr", "step_arg0.en", "step_arg0.load", "step_arg0.down", "step_arg0.d"]
  outputNames := ["overflow_ret", "q_ret"]
  obligationNames := ["slot-lifecycle"]
  leaves := CounterCL_leaves
  summaries := CounterCL_summaries
  actions := CounterCL_actions
  edges := CounterCL_edges
  order := CounterCL_order
  commitBody := CounterCL_commitBody
  actionBodies := CounterCL_actionBodies
  extSize := 20
  scheduleTabled := none

end RatchetFormalLean.Corpus
