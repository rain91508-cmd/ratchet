import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## SyncFifoCL: state=16 inputs=7 step=25 schedule=["testbench(SyncFifoCL.deq)", "testbench(SyncFifoCL.enq)", "testbench(SyncFifoCL.level)", "testbench(SyncFifoCL.peek)", "testbench(SyncFifoCL.readable)", "testbench(SyncFifoCL.writable)"] -/
def SyncFifoCL_leaves : List Leaf := [
  ⟨0, "data[0]", .state, none⟩,
  ⟨1, "data[1]", .state, none⟩,
  ⟨2, "data[2]", .state, none⟩,
  ⟨3, "data[3]", .state, none⟩,
  ⟨4, "data.init[0]", .state, none⟩,
  ⟨5, "data.init[1]", .state, none⟩,
  ⟨6, "data.init[2]", .state, none⟩,
  ⟨7, "data.init[3]", .state, none⟩,
  ⟨8, "head", .state, none⟩,
  ⟨9, "tail", .state, none⟩,
  ⟨10, "level_state", .state, none⟩,
  ⟨11, "push_req.valid", .pendingSlot, none⟩,
  ⟨12, "push_req.consumed", .pendingSlot, none⟩,
  ⟨13, "push_req.payload", .state, none⟩,
  ⟨14, "pop_req.valid", .pendingSlot, none⟩,
  ⟨15, "pop_req.consumed", .pendingSlot, none⟩,
]
def SyncFifoCL_actions : List String := ["testbench(SyncFifoCL.enq)", "testbench(SyncFifoCL.deq)", "testbench(SyncFifoCL.peek)", "testbench(SyncFifoCL.level)", "testbench(SyncFifoCL.writable)", "testbench(SyncFifoCL.readable)"]
def SyncFifoCL_edges : List Edge := []
def SyncFifoCL_order : List Nat := [1, 0, 3, 2, 5, 4]
def SyncFifoCL_init : List Nat := [0, 0, 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0)]
private def SyncFifoCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def SyncFifoCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x23 := (if (env[14]! != 0) then true else (env[15]! != 0))
  let x24 := (if (env[14]! != 0) then (((if ((((env[8]! % 4294967296) + 1) % 4294967296) == ((4 / 1) % 4294967296)) then 0 else (((env[8]! % 4294967296) + 1) % 4294967296)) / 1) % 4294967296) else (env[8]! % 4294967296))
  let x25 := (if (env[14]! != 0) then (((env[10]! % 4294967296) + 4294967296 - 1) % 4294967296) else (env[10]! % 4294967296))
  let x26 := (if (env[11]! != 0) then true else (env[12]! != 0))
  let x27 := (env[13]! % 18446744073709551616)
  let x28 := ((env[11]! != 0) && ((env[9]! % 4294967296) == 0))
  let x29 := (if x28 then x27 else (env[0]! % 18446744073709551616))
  let x30 := (if x28 then true else (env[4]! != 0))
  let x31 := ((env[11]! != 0) && ((env[9]! % 4294967296) == 1))
  let x32 := (if x31 then x27 else (env[1]! % 18446744073709551616))
  let x33 := (if x31 then true else (env[5]! != 0))
  let x34 := ((env[11]! != 0) && ((env[9]! % 4294967296) == 2))
  let x35 := (if x34 then x27 else (env[2]! % 18446744073709551616))
  let x36 := (if x34 then true else (env[6]! != 0))
  let x37 := ((env[11]! != 0) && ((env[9]! % 4294967296) == 3))
  let x38 := (if x37 then x27 else (env[3]! % 18446744073709551616))
  let x39 := (if x37 then true else (env[7]! != 0))
  let x40 := (if (env[11]! != 0) then (((if ((((env[9]! % 4294967296) + 1) % 4294967296) == ((4 / 1) % 4294967296)) then 0 else (((env[9]! % 4294967296) + 1) % 4294967296)) / 1) % 4294967296) else (env[9]! % 4294967296))
  let x41 := (if (env[11]! != 0) then ((x25 + 1) % 4294967296) else x25)
  let x42 := (if x26 then false else (env[11]! != 0))
  let x43 := (if x26 then false else x26)
  let x44 := (if x23 then false else (env[14]! != 0))
  let x45 := (if x23 then false else x23)
  let x46 := (if (env[16]! != 0) then true else x44)
  let x47 := (if (env[16]! != 0) then false else x45)
  let x48 := (env[18]! % 18446744073709551616)
  let x49 := (if (env[17]! != 0) then true else x42)
  let x50 := (if (env[17]! != 0) then false else x43)
  let x51 := (if (env[17]! != 0) then x48 else (env[13]! % 18446744073709551616))
  env |>.push (if x23 then 1 else 0) |>.push x24 |>.push x25 |>.push (if x26 then 1 else 0) |>.push x27 |>.push (if x28 then 1 else 0) |>.push x29 |>.push (if x30 then 1 else 0) |>.push (if x31 then 1 else 0) |>.push x32 |>.push (if x33 then 1 else 0) |>.push (if x34 then 1 else 0) |>.push x35 |>.push (if x36 then 1 else 0) |>.push (if x37 then 1 else 0) |>.push x38 |>.push (if x39 then 1 else 0) |>.push x40 |>.push x41 |>.push (if x42 then 1 else 0) |>.push (if x43 then 1 else 0) |>.push (if x44 then 1 else 0) |>.push (if x45 then 1 else 0) |>.push (if x46 then 1 else 0) |>.push (if x47 then 1 else 0) |>.push x48 |>.push (if x49 then 1 else 0) |>.push (if x50 then 1 else 0) |>.push x51
def SyncFifoCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := SyncFifoCL_cse env
  let env := SyncFifoCL_chunk0 env cseEnv
  let cse0 := ((((env[9]! % 4294967296) + 1) % 4294967296) < (env[9]! % 4294967296))
  let cse1 := ((((env[8]! % 4294967296) + 1) % 4294967296) < (env[8]! % 4294967296))
  let cse2 := (if ((env[24]! % 4294967296) == 2) then (env[35]! % 18446744073709551616) else (env[38]! % 18446744073709551616))
  let cse3 := (if ((env[24]! % 4294967296) == 2) then (env[36]! != 0) else (env[39]! != 0))
  let cse4 := (if ((env[24]! % 4294967296) == 1) then (env[32]! % 18446744073709551616) else cse2)
  let cse5 := (if ((env[24]! % 4294967296) == 1) then (env[33]! != 0) else cse3)
  let cse6 := (if ((env[24]! % 4294967296) == 0) then (env[30]! != 0) else cse5)
  let cse7 := (if ((env[24]! % 4294967296) == 0) then (env[29]! % 18446744073709551616) else cse4)
  let cse8 := (!cse6)
  ([(env[29]! % 18446744073709551616), (env[32]! % 18446744073709551616), (env[35]! % 18446744073709551616), (env[38]! % 18446744073709551616), (if (env[30]! != 0) then 1 else 0), (if (env[33]! != 0) then 1 else 0), (if (env[36]! != 0) then 1 else 0), (if (env[39]! != 0) then 1 else 0), (env[24]! % 4294967296), (env[40]! % 4294967296), (env[41]! % 4294967296), (if (env[49]! != 0) then 1 else 0), (if (env[50]! != 0) then 1 else 0), (env[51]! % 18446744073709551616), (if (env[46]! != 0) then 1 else 0), (if (env[47]! != 0) then 1 else 0)], [(if (env[16]! != 0) then cse7 else 0), (if (env[19]! != 0) then (env[41]! % 4294967296) else 0), (if (env[20]! != 0) then cse7 else 0), (if (if (env[21]! != 0) then ((env[41]! % 4294967296) > 0) else false) then 1 else 0), (if (if (env[22]! != 0) then ((env[41]! % 4294967296) < ((4 / 1) % 4294967296)) else false) then 1 else 0)], [(if (((env[14]! != 0) && cse1) || ((env[14]! != 0) && (!((((env[8]! % 4294967296) + 1) % 4294967296) == ((4 / 1) % 4294967296))) && cse1) || ((env[14]! != 0) && ((env[10]! % 4294967296) < 1)) || ((env[11]! != 0) && cse0) || ((env[11]! != 0) && (!((((env[9]! % 4294967296) + 1) % 4294967296) == ((4 / 1) % 4294967296))) && cse0) || ((env[11]! != 0) && ((((env[25]! % 4294967296) + 1) % 4294967296) < (env[25]! % 4294967296)))) then 1 else 0), (if (((env[16]! != 0) && cse8) || ((env[20]! != 0) && cse8)) then 1 else 0), (if (((env[14]! != 0) && ((!(env[14]! != 0)) || (env[15]! != 0))) || ((env[11]! != 0) && ((!(env[11]! != 0)) || (env[12]! != 0))) || ((env[16]! != 0) && (env[44]! != 0) && (!(env[45]! != 0))) || ((env[17]! != 0) && (env[42]! != 0) && (!(env[43]! != 0)))) then 1 else 0)], (((!(env[16]! != 0)) || (((env[41]! % 4294967296) > 0) && ((!(env[44]! != 0)) || (env[45]! != 0)))) && ((!(env[17]! != 0)) || (((env[41]! % 4294967296) < ((4 / 1) % 4294967296)) && ((!(env[42]! != 0)) || (env[43]! != 0)))) && ((!(env[20]! != 0)) || ((env[41]! % 4294967296) > 0))))
def SyncFifoCL_commitBody : ActionBody where
  name := "SyncFifoCL.commit"
  reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  writes := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15]
  runReads := (fun reads =>
    let x23 := (if (reads[14]! != 0) then true else (reads[15]! != 0))
    let x24 := (if (reads[14]! != 0) then (((if ((((reads[8]! % 4294967296) + 1) % 4294967296) == ((4 / 1) % 4294967296)) then 0 else (((reads[8]! % 4294967296) + 1) % 4294967296)) / 1) % 4294967296) else (reads[8]! % 4294967296))
    let x25 := (if (reads[14]! != 0) then (((reads[10]! % 4294967296) + 4294967296 - 1) % 4294967296) else (reads[10]! % 4294967296))
    let x26 := (if (reads[11]! != 0) then true else (reads[12]! != 0))
    let x27 := (reads[13]! % 18446744073709551616)
    let x28 := ((reads[11]! != 0) && ((reads[9]! % 4294967296) == 0))
    let x29 := (if x28 then x27 else (reads[0]! % 18446744073709551616))
    let x30 := (if x28 then true else (reads[4]! != 0))
    let x31 := ((reads[11]! != 0) && ((reads[9]! % 4294967296) == 1))
    let x32 := (if x31 then x27 else (reads[1]! % 18446744073709551616))
    let x33 := (if x31 then true else (reads[5]! != 0))
    let x34 := ((reads[11]! != 0) && ((reads[9]! % 4294967296) == 2))
    let x35 := (if x34 then x27 else (reads[2]! % 18446744073709551616))
    let x36 := (if x34 then true else (reads[6]! != 0))
    let x37 := ((reads[11]! != 0) && ((reads[9]! % 4294967296) == 3))
    let x38 := (if x37 then x27 else (reads[3]! % 18446744073709551616))
    let x39 := (if x37 then true else (reads[7]! != 0))
    let x40 := (if (reads[11]! != 0) then (((if ((((reads[9]! % 4294967296) + 1) % 4294967296) == ((4 / 1) % 4294967296)) then 0 else (((reads[9]! % 4294967296) + 1) % 4294967296)) / 1) % 4294967296) else (reads[9]! % 4294967296))
    let x41 := (if (reads[11]! != 0) then ((x25 + 1) % 4294967296) else x25)
    let x42 := (if x26 then false else (reads[11]! != 0))
    let x43 := (if x26 then false else x26)
    let x44 := (if x23 then false else (reads[14]! != 0))
    let x45 := (if x23 then false else x23)
    [x29, x32, x35, x38, (if x30 then 1 else 0), (if x33 then 1 else 0), (if x36 then 1 else 0), (if x39 then 1 else 0), x24, x40, x41, (if x42 then 1 else 0), (if x43 then 1 else 0), (if x44 then 1 else 0), (if x45 then 1 else 0)])
def SyncFifoCL_actionBodies : List ActionBody := [
  { name := "testbench(SyncFifoCL.enq)",
    reads := [11, 12, 13, 17, 18],
    writes := [11, 12, 13],
    runReads := (fun reads =>
    let x48 := (reads[4]! % 18446744073709551616)
    let x49 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x50 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x51 := (if (reads[3]! != 0) then x48 else (reads[2]! % 18446744073709551616))
    [(if x49 then 1 else 0), (if x50 then 1 else 0), x51]) },
  { name := "testbench(SyncFifoCL.deq)",
    reads := [0, 1, 2, 3, 8, 14, 15, 16],
    writes := [14, 15, 23],
    runReads := (fun reads =>
    let x46 := (if (reads[7]! != 0) then true else (reads[5]! != 0))
    let x47 := (if (reads[7]! != 0) then false else (reads[6]! != 0))
    [(if x46 then 1 else 0), (if x47 then 1 else 0), (if (reads[7]! != 0) then (if ((reads[4]! % 4294967296) == 0) then (reads[0]! % 18446744073709551616) else (if ((reads[4]! % 4294967296) == 1) then (reads[1]! % 18446744073709551616) else (if ((reads[4]! % 4294967296) == 2) then (reads[2]! % 18446744073709551616) else (reads[3]! % 18446744073709551616)))) else 0)]) },
  { name := "testbench(SyncFifoCL.peek)",
    reads := [0, 1, 2, 3, 8, 20],
    writes := [25],
    runReads := (fun reads =>
    [(if (reads[5]! != 0) then (if ((reads[4]! % 4294967296) == 0) then (reads[0]! % 18446744073709551616) else (if ((reads[4]! % 4294967296) == 1) then (reads[1]! % 18446744073709551616) else (if ((reads[4]! % 4294967296) == 2) then (reads[2]! % 18446744073709551616) else (reads[3]! % 18446744073709551616)))) else 0)]) },
  { name := "testbench(SyncFifoCL.level)",
    reads := [10, 19],
    writes := [24],
    runReads := (fun reads =>
    [(if (reads[1]! != 0) then (reads[0]! % 4294967296) else 0)]) },
  { name := "testbench(SyncFifoCL.writable)",
    reads := [10, 22],
    writes := [27],
    runReads := (fun reads =>
    [(if (if (reads[1]! != 0) then ((reads[0]! % 4294967296) < ((4 / 1) % 4294967296)) else false) then 1 else 0)]) },
  { name := "testbench(SyncFifoCL.readable)",
    reads := [10, 21],
    writes := [26],
    runReads := (fun reads =>
    [(if (if (reads[1]! != 0) then ((reads[0]! % 4294967296) > 0) else false) then 1 else 0)]) },
]
def SyncFifoCL_summaries : List (String × Summary) :=
  SyncFifoCL_actionBodies.map fun b => (b.name, b.summary)
def SyncFifoCL_edgeComplete : Bool :=
  edgeCompleteBool SyncFifoCL_actionBodies SyncFifoCL_edges
theorem SyncFifoCL_edgeComplete_true : SyncFifoCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem SyncFifoCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (SyncFifoCL_actionBodies.map ActionBody.toAction) SyncFifoCL_edges o₁)
    (h₂ : isLinearExtension (SyncFifoCL_actionBodies.map ActionBody.toAction) SyncFifoCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match SyncFifoCL_commitBody.toAction.run s with | .ok s' => execSchedule (SyncFifoCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match SyncFifoCL_commitBody.toAction.run s with | .ok s' => execSchedule (SyncFifoCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant SyncFifoCL_commitBody SyncFifoCL_actionBodies SyncFifoCL_edges SyncFifoCL_edgeComplete_true h₁ h₂ s
def comp_SyncFifoCL : CorpusComp where
  name := "SyncFifoCL"
  init := SyncFifoCL_init
  step := SyncFifoCL_step
  stateNames := ["data[0]", "data[1]", "data[2]", "data[3]", "data.init[0]", "data.init[1]", "data.init[2]", "data.init[3]", "head", "tail", "level_state", "push_req.valid", "push_req.consumed", "push_req.payload", "pop_req.valid", "pop_req.consumed"]
  inputNames := ["deq_called", "enq_called", "enq_arg0", "level_called", "peek_called", "readable_called", "writable_called"]
  outputNames := ["deq_ret", "level_ret", "peek_ret", "readable_ret", "writable_ret"]
  obligationNames := ["overflow", "poison", "slot-lifecycle"]
  leaves := SyncFifoCL_leaves
  summaries := SyncFifoCL_summaries
  actions := SyncFifoCL_actions
  edges := SyncFifoCL_edges
  order := SyncFifoCL_order
  commitBody := SyncFifoCL_commitBody
  actionBodies := SyncFifoCL_actionBodies
  extSize := 28
  scheduleTabled := none

end RatchetFormalLean.Corpus
