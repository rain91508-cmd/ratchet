import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## UnpackCL: state=12 inputs=10 step=42 schedule=["testbench(UnpackCL.enq)", "testbench(UnpackCL.deq)", "testbench(UnpackCL.peek)"] -/
def UnpackCL_leaves : List Leaf := [
  ⟨0, "mux", .state, none⟩,
  ⟨1, "in_req.valid", .pendingSlot, none⟩,
  ⟨2, "in_req.consumed", .pendingSlot, none⟩,
  ⟨3, "in_req.payload.first", .state, none⟩,
  ⟨4, "in_req.payload.last", .state, none⟩,
  ⟨5, "in_req.payload.payload[0]", .state, none⟩,
  ⟨6, "in_req.payload.payload[1]", .state, none⟩,
  ⟨7, "in_req.payload.payload[2]", .state, none⟩,
  ⟨8, "in_req.payload.payload[3]", .state, none⟩,
  ⟨9, "in_req.payload.param", .state, none⟩,
  ⟨10, "taken.valid", .pendingSlot, none⟩,
  ⟨11, "taken.consumed", .pendingSlot, none⟩,
]
def UnpackCL_actions : List String := ["testbench(UnpackCL.enq)", "testbench(UnpackCL.deq)", "testbench(UnpackCL.peek)"]
def UnpackCL_edges : List Edge := [(0, 1), (0, 2)]
def UnpackCL_order : List Nat := [0, 1, 2]
def UnpackCL_init : List Nat := [0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, 0, 0, 0, (if false then 1 else 0), (if false then 1 else 0)]
private def UnpackCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def UnpackCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x22 := (if (env[10]! != 0) then true else (env[11]! != 0))
  let x23 := ((env[0]! % 4294967296) == ((4 + 18446744073709551616 - 1) % 18446744073709551616))
  let x24 := ((env[10]! != 0) && x23)
  let x25 := (if x24 then ((0 / 1) % 4294967296) else (env[0]! % 4294967296))
  let x26 := (if x24 then true else (env[2]! != 0))
  let x27 := (if ((env[10]! != 0) && (!x23)) then ((x25 + 1) % 4294967296) else x25)
  let x28 := (if x26 then false else (env[1]! != 0))
  let x29 := (if x26 then false else x26)
  let x30 := (if x22 then false else (env[10]! != 0))
  let x31 := (if x22 then false else x22)
  let x32 := (env[13]! != 0)
  let x33 := (env[14]! != 0)
  let x34 := (env[19]! % 18446744073709551616)
  let x35 := (env[15]! % 18446744073709551616)
  let x36 := (env[16]! % 18446744073709551616)
  let x37 := (env[17]! % 18446744073709551616)
  let x38 := (env[18]! % 18446744073709551616)
  let x39 := (if (env[12]! != 0) then true else x28)
  let x40 := (if (env[12]! != 0) then false else x29)
  let x41 := (if (env[12]! != 0) then x32 else (env[3]! != 0))
  let x42 := (if (env[12]! != 0) then x33 else (env[4]! != 0))
  let x43 := (if (env[12]! != 0) then x34 else (env[9]! % 18446744073709551616))
  let x44 := (if (env[12]! != 0) then x35 else (env[5]! % 18446744073709551616))
  let x45 := (if (env[12]! != 0) then x36 else (env[6]! % 18446744073709551616))
  let x46 := (if (env[12]! != 0) then x37 else (env[7]! % 18446744073709551616))
  let x47 := (if (env[12]! != 0) then x38 else (env[8]! % 18446744073709551616))
  let x48 := x41
  let x49 := x42
  let x50 := x43
  let x51 := x44
  let x52 := x45
  let x53 := x46
  let x54 := x47
  let x55 := x27
  let x56 := (if (env[20]! != 0) then true else x30)
  let x57 := (if (env[20]! != 0) then false else x31)
  let x58 := x41
  let x59 := x42
  let x60 := x43
  let x61 := x44
  let x62 := x45
  let x63 := x46
  let x64 := x47
  let x65 := x27
  env |>.push (if x22 then 1 else 0) |>.push (if x23 then 1 else 0) |>.push (if x24 then 1 else 0) |>.push x25 |>.push (if x26 then 1 else 0) |>.push x27 |>.push (if x28 then 1 else 0) |>.push (if x29 then 1 else 0) |>.push (if x30 then 1 else 0) |>.push (if x31 then 1 else 0) |>.push (if x32 then 1 else 0) |>.push (if x33 then 1 else 0) |>.push x34 |>.push x35 |>.push x36 |>.push x37 |>.push x38 |>.push (if x39 then 1 else 0) |>.push (if x40 then 1 else 0) |>.push (if x41 then 1 else 0) |>.push (if x42 then 1 else 0) |>.push x43 |>.push x44 |>.push x45 |>.push x46 |>.push x47 |>.push (if x48 then 1 else 0) |>.push (if x49 then 1 else 0) |>.push x50 |>.push x51 |>.push x52 |>.push x53 |>.push x54 |>.push x55 |>.push (if x56 then 1 else 0) |>.push (if x57 then 1 else 0) |>.push (if x58 then 1 else 0) |>.push (if x59 then 1 else 0) |>.push x60 |>.push x61 |>.push x62 |>.push x63 |>.push x64 |>.push x65
def UnpackCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := UnpackCL_cse env
  let env := UnpackCL_chunk0 env cseEnv
  let cse0 := ((env[27]! % 4294967296) == ((4 + 18446744073709551616 - 1) % 18446744073709551616))
  let cse1 := ((env[0]! % 4294967296) == ((4 + 18446744073709551616 - 1) % 18446744073709551616))
  ([(env[27]! % 4294967296), (if (env[39]! != 0) then 1 else 0), (if (env[40]! != 0) then 1 else 0), (if (env[41]! != 0) then 1 else 0), (if (env[42]! != 0) then 1 else 0), (env[44]! % 18446744073709551616), (env[45]! % 18446744073709551616), (env[46]! % 18446744073709551616), (env[47]! % 18446744073709551616), (env[43]! % 18446744073709551616), (if (env[56]! != 0) then 1 else 0), (if (env[57]! != 0) then 1 else 0)], [(if (if (env[20]! != 0) then ((env[48]! != 0) && ((env[27]! % 4294967296) == 0)) else false) then 1 else 0), (if (if (env[20]! != 0) then ((env[49]! != 0) && cse0) else false) then 1 else 0), (if (env[20]! != 0) then (if ((env[55]! % 18446744073709551616) == 0) then (env[51]! % 18446744073709551616) else (if ((env[55]! % 18446744073709551616) == 1) then (env[52]! % 18446744073709551616) else (if ((env[55]! % 18446744073709551616) == 2) then (env[53]! % 18446744073709551616) else (env[54]! % 18446744073709551616)))) else 0), (if (env[20]! != 0) then (env[50]! % 18446744073709551616) else 0), (if (if (env[21]! != 0) then ((env[58]! != 0) && ((env[27]! % 4294967296) == 0)) else false) then 1 else 0), (if (if (env[21]! != 0) then ((env[59]! != 0) && cse0) else false) then 1 else 0), (if (env[21]! != 0) then (if ((env[65]! % 18446744073709551616) == 0) then (env[61]! % 18446744073709551616) else (if ((env[65]! % 18446744073709551616) == 1) then (env[62]! % 18446744073709551616) else (if ((env[65]! % 18446744073709551616) == 2) then (env[63]! % 18446744073709551616) else (env[64]! % 18446744073709551616)))) else 0), (if (env[21]! != 0) then (env[60]! % 18446744073709551616) else 0)], [(if (((env[20]! != 0) && ((env[55]! % 18446744073709551616) >= 4)) || ((env[21]! != 0) && ((env[65]! % 18446744073709551616) >= 4))) then 1 else 0), (if ((env[10]! != 0) && (!cse1) && ((((env[25]! % 4294967296) + 1) % 4294967296) < (env[25]! % 4294967296))) then 1 else 0), (if (((env[10]! != 0) && ((!(env[10]! != 0)) || (env[11]! != 0))) || ((env[10]! != 0) && cse1 && ((!(env[1]! != 0)) || (env[2]! != 0))) || ((env[12]! != 0) && (env[28]! != 0) && (!(env[29]! != 0))) || ((env[20]! != 0) && (!(env[39]! != 0))) || ((env[20]! != 0) && (env[30]! != 0) && (!(env[31]! != 0))) || ((env[21]! != 0) && (!(env[39]! != 0)))) then 1 else 0)], (((!(env[12]! != 0)) || (!(env[28]! != 0)) || (env[29]! != 0)) && ((!(env[20]! != 0)) || ((env[39]! != 0) && (!(env[30]! != 0)) && ((!(env[30]! != 0)) || (env[31]! != 0)))) && ((!(env[21]! != 0)) || (env[39]! != 0))))
def UnpackCL_commitBody : ActionBody where
  name := "UnpackCL.commit"
  reads := [0, 1, 2, 10, 11]
  writes := [0, 1, 2, 10, 11]
  runReads := (fun reads =>
    let x22 := (if (reads[3]! != 0) then true else (reads[4]! != 0))
    let x23 := ((reads[0]! % 4294967296) == ((4 + 18446744073709551616 - 1) % 18446744073709551616))
    let x24 := ((reads[3]! != 0) && x23)
    let x25 := (if x24 then ((0 / 1) % 4294967296) else (reads[0]! % 4294967296))
    let x26 := (if x24 then true else (reads[2]! != 0))
    let x27 := (if ((reads[3]! != 0) && (!x23)) then ((x25 + 1) % 4294967296) else x25)
    let x28 := (if x26 then false else (reads[1]! != 0))
    let x29 := (if x26 then false else x26)
    let x30 := (if x22 then false else (reads[3]! != 0))
    let x31 := (if x22 then false else x22)
    [x27, (if x28 then 1 else 0), (if x29 then 1 else 0), (if x30 then 1 else 0), (if x31 then 1 else 0)])
def UnpackCL_actionBodies : List ActionBody := [
  { name := "testbench(UnpackCL.enq)",
    reads := [1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19],
    writes := [1, 2, 3, 4, 5, 6, 7, 8, 9],
    runReads := (fun reads =>
    let x32 := (reads[10]! != 0)
    let x33 := (reads[11]! != 0)
    let x34 := (reads[16]! % 18446744073709551616)
    let x35 := (reads[12]! % 18446744073709551616)
    let x36 := (reads[13]! % 18446744073709551616)
    let x37 := (reads[14]! % 18446744073709551616)
    let x38 := (reads[15]! % 18446744073709551616)
    let x39 := (if (reads[9]! != 0) then true else (reads[0]! != 0))
    let x40 := (if (reads[9]! != 0) then false else (reads[1]! != 0))
    let x41 := (if (reads[9]! != 0) then x32 else (reads[2]! != 0))
    let x42 := (if (reads[9]! != 0) then x33 else (reads[3]! != 0))
    let x43 := (if (reads[9]! != 0) then x34 else (reads[8]! % 18446744073709551616))
    let x44 := (if (reads[9]! != 0) then x35 else (reads[4]! % 18446744073709551616))
    let x45 := (if (reads[9]! != 0) then x36 else (reads[5]! % 18446744073709551616))
    let x46 := (if (reads[9]! != 0) then x37 else (reads[6]! % 18446744073709551616))
    let x47 := (if (reads[9]! != 0) then x38 else (reads[7]! % 18446744073709551616))
    [(if x39 then 1 else 0), (if x40 then 1 else 0), (if x41 then 1 else 0), (if x42 then 1 else 0), x44, x45, x46, x47, x43]) },
  { name := "testbench(UnpackCL.deq)",
    reads := [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20],
    writes := [10, 11, 22, 23, 24, 25],
    runReads := (fun reads =>
    let x48 := (reads[1]! != 0)
    let x49 := (reads[2]! != 0)
    let x50 := (reads[7]! % 18446744073709551616)
    let x51 := (reads[3]! % 18446744073709551616)
    let x52 := (reads[4]! % 18446744073709551616)
    let x53 := (reads[5]! % 18446744073709551616)
    let x54 := (reads[6]! % 18446744073709551616)
    let x55 := (reads[0]! % 4294967296)
    let x56 := (if (reads[10]! != 0) then true else (reads[8]! != 0))
    let x57 := (if (reads[10]! != 0) then false else (reads[9]! != 0))
    [(if x56 then 1 else 0), (if x57 then 1 else 0), (if (if (reads[10]! != 0) then (x48 && ((reads[0]! % 4294967296) == 0)) else false) then 1 else 0), (if (if (reads[10]! != 0) then (x49 && ((reads[0]! % 4294967296) == ((4 + 18446744073709551616 - 1) % 18446744073709551616))) else false) then 1 else 0), (if (reads[10]! != 0) then (if (x55 == 0) then x51 else (if (x55 == 1) then x52 else (if (x55 == 2) then x53 else x54))) else 0), (if (reads[10]! != 0) then x50 else 0)]) },
  { name := "testbench(UnpackCL.peek)",
    reads := [0, 3, 4, 5, 6, 7, 8, 9, 21],
    writes := [26, 27, 28, 29],
    runReads := (fun reads =>
    let x58 := (reads[1]! != 0)
    let x59 := (reads[2]! != 0)
    let x60 := (reads[7]! % 18446744073709551616)
    let x61 := (reads[3]! % 18446744073709551616)
    let x62 := (reads[4]! % 18446744073709551616)
    let x63 := (reads[5]! % 18446744073709551616)
    let x64 := (reads[6]! % 18446744073709551616)
    let x65 := (reads[0]! % 4294967296)
    [(if (if (reads[8]! != 0) then (x58 && ((reads[0]! % 4294967296) == 0)) else false) then 1 else 0), (if (if (reads[8]! != 0) then (x59 && ((reads[0]! % 4294967296) == ((4 + 18446744073709551616 - 1) % 18446744073709551616))) else false) then 1 else 0), (if (reads[8]! != 0) then (if (x65 == 0) then x61 else (if (x65 == 1) then x62 else (if (x65 == 2) then x63 else x64))) else 0), (if (reads[8]! != 0) then x60 else 0)]) },
]
def UnpackCL_summaries : List (String × Summary) :=
  UnpackCL_actionBodies.map fun b => (b.name, b.summary)
def UnpackCL_edgeComplete : Bool :=
  edgeCompleteBool UnpackCL_actionBodies UnpackCL_edges
theorem UnpackCL_edgeComplete_true : UnpackCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem UnpackCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (UnpackCL_actionBodies.map ActionBody.toAction) UnpackCL_edges o₁)
    (h₂ : isLinearExtension (UnpackCL_actionBodies.map ActionBody.toAction) UnpackCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match UnpackCL_commitBody.toAction.run s with | .ok s' => execSchedule (UnpackCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match UnpackCL_commitBody.toAction.run s with | .ok s' => execSchedule (UnpackCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant UnpackCL_commitBody UnpackCL_actionBodies UnpackCL_edges UnpackCL_edgeComplete_true h₁ h₂ s
def comp_UnpackCL : CorpusComp where
  name := "UnpackCL"
  init := UnpackCL_init
  step := UnpackCL_step
  stateNames := ["mux", "in_req.valid", "in_req.consumed", "in_req.payload.first", "in_req.payload.last", "in_req.payload.payload[0]", "in_req.payload.payload[1]", "in_req.payload.payload[2]", "in_req.payload.payload[3]", "in_req.payload.param", "taken.valid", "taken.consumed"]
  inputNames := ["enq_called", "enq_arg0.first", "enq_arg0.last", "enq_arg0.payload[0]", "enq_arg0.payload[1]", "enq_arg0.payload[2]", "enq_arg0.payload[3]", "enq_arg0.param", "deq_called", "peek_called"]
  outputNames := ["deq_ret.first", "deq_ret.last", "deq_ret.payload", "deq_ret.param", "peek_ret.first", "peek_ret.last", "peek_ret.payload", "peek_ret.param"]
  obligationNames := ["oob", "overflow", "slot-lifecycle"]
  leaves := UnpackCL_leaves
  summaries := UnpackCL_summaries
  actions := UnpackCL_actions
  edges := UnpackCL_edges
  order := UnpackCL_order
  commitBody := UnpackCL_commitBody
  actionBodies := UnpackCL_actionBodies
  extSize := 30
  scheduleTabled := none

end RatchetFormalLean.Corpus
