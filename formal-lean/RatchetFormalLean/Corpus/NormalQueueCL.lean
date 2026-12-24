import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## NormalQueueCL: state=18 inputs=4 step=28 schedule=["testbench(NormalQueueCL.deq)", "testbench(NormalQueueCL.enq)", "testbench(NormalQueueCL.peek)"] -/
def NormalQueueCL_leaves : List Leaf := [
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
  ⟨10, "count", .state, none⟩,
  ⟨11, "push_req.valid", .pendingSlot, none⟩,
  ⟨12, "push_req.consumed", .pendingSlot, none⟩,
  ⟨13, "push_req.payload", .state, none⟩,
  ⟨14, "pop_req.valid", .pendingSlot, none⟩,
  ⟨15, "pop_req.consumed", .pendingSlot, none⟩,
  ⟨16, "bypassed.valid", .pendingSlot, none⟩,
  ⟨17, "bypassed.consumed", .pendingSlot, none⟩,
]
def NormalQueueCL_actions : List String := ["testbench(NormalQueueCL.enq)", "testbench(NormalQueueCL.deq)", "testbench(NormalQueueCL.peek)"]
def NormalQueueCL_edges : List Edge := [(1, 0)]
def NormalQueueCL_order : List Nat := [1, 0, 2]
def NormalQueueCL_init : List Nat := [0, 0, 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0)]
private def NormalQueueCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def NormalQueueCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x22 := (if (env[14]! != 0) then true else (env[15]! != 0))
  let x23 := (if (env[14]! != 0) then (if ((4 / 1) % 4294967296) = 0 then (((env[8]! % 4294967296) + 1) % 4294967296) else (((env[8]! % 4294967296) + 1) % 4294967296) % ((4 / 1) % 4294967296)) else (env[8]! % 4294967296))
  let x24 := (if (env[14]! != 0) then (((env[10]! % 4294967296) + 4294967296 - 1) % 4294967296) else (env[10]! % 4294967296))
  let x25 := (if (env[11]! != 0) then true else (env[12]! != 0))
  let x26 := (env[13]! % 18446744073709551616)
  let x27 := (if ((env[11]! != 0) && (env[16]! != 0)) then true else (env[17]! != 0))
  let x28 := ((env[11]! != 0) && (!(env[16]! != 0)) && ((env[9]! % 4294967296) == 0))
  let x29 := (if x28 then x26 else (env[0]! % 18446744073709551616))
  let x30 := (if x28 then true else (env[4]! != 0))
  let x31 := ((env[11]! != 0) && (!(env[16]! != 0)) && ((env[9]! % 4294967296) == 1))
  let x32 := (if x31 then x26 else (env[1]! % 18446744073709551616))
  let x33 := (if x31 then true else (env[5]! != 0))
  let x34 := ((env[11]! != 0) && (!(env[16]! != 0)) && ((env[9]! % 4294967296) == 2))
  let x35 := (if x34 then x26 else (env[2]! % 18446744073709551616))
  let x36 := (if x34 then true else (env[6]! != 0))
  let x37 := ((env[11]! != 0) && (!(env[16]! != 0)) && ((env[9]! % 4294967296) == 3))
  let x38 := (if x37 then x26 else (env[3]! % 18446744073709551616))
  let x39 := (if x37 then true else (env[7]! != 0))
  let x40 := (if ((env[11]! != 0) && (!(env[16]! != 0))) then (if ((4 / 1) % 4294967296) = 0 then (((env[9]! % 4294967296) + 1) % 4294967296) else (((env[9]! % 4294967296) + 1) % 4294967296) % ((4 / 1) % 4294967296)) else (env[9]! % 4294967296))
  let x41 := (if ((env[11]! != 0) && (!(env[16]! != 0))) then ((x24 + 1) % 4294967296) else x24)
  let x42 := (if x25 then false else (env[11]! != 0))
  let x43 := (if x25 then false else x25)
  let x44 := (if x22 then false else (env[14]! != 0))
  let x45 := (if x22 then false else x22)
  let x46 := (if x27 then false else (env[16]! != 0))
  let x47 := (if x27 then false else x27)
  let x48 := (if (env[18]! != 0) then true else x44)
  let x49 := (if (env[18]! != 0) then false else x45)
  let x50 := (env[20]! % 18446744073709551616)
  let x51 := (if (env[19]! != 0) then true else x42)
  let x52 := (if (env[19]! != 0) then false else x43)
  let x53 := (if (env[19]! != 0) then x50 else (env[13]! % 18446744073709551616))
  env |>.push (if x22 then 1 else 0) |>.push x23 |>.push x24 |>.push (if x25 then 1 else 0) |>.push x26 |>.push (if x27 then 1 else 0) |>.push (if x28 then 1 else 0) |>.push x29 |>.push (if x30 then 1 else 0) |>.push (if x31 then 1 else 0) |>.push x32 |>.push (if x33 then 1 else 0) |>.push (if x34 then 1 else 0) |>.push x35 |>.push (if x36 then 1 else 0) |>.push (if x37 then 1 else 0) |>.push x38 |>.push (if x39 then 1 else 0) |>.push x40 |>.push x41 |>.push (if x42 then 1 else 0) |>.push (if x43 then 1 else 0) |>.push (if x44 then 1 else 0) |>.push (if x45 then 1 else 0) |>.push (if x46 then 1 else 0) |>.push (if x47 then 1 else 0) |>.push (if x48 then 1 else 0) |>.push (if x49 then 1 else 0) |>.push x50 |>.push (if x51 then 1 else 0) |>.push (if x52 then 1 else 0) |>.push x53
def NormalQueueCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := NormalQueueCL_cse env
  let env := NormalQueueCL_chunk0 env cseEnv
  let cse0 := (if ((env[23]! % 4294967296) == 2) then (env[35]! % 18446744073709551616) else (env[38]! % 18446744073709551616))
  let cse1 := (if ((env[23]! % 4294967296) == 2) then (env[36]! != 0) else (env[39]! != 0))
  let cse2 := (if ((env[23]! % 4294967296) == 1) then (env[33]! != 0) else cse1)
  let cse3 := (if ((env[23]! % 4294967296) == 1) then (env[32]! % 18446744073709551616) else cse0)
  let cse4 := (if ((env[23]! % 4294967296) == 0) then (env[30]! != 0) else cse2)
  let cse5 := (if ((env[23]! % 4294967296) == 0) then (env[29]! % 18446744073709551616) else cse3)
  let cse6 := (!cse4)
  ([(env[29]! % 18446744073709551616), (env[32]! % 18446744073709551616), (env[35]! % 18446744073709551616), (env[38]! % 18446744073709551616), (if (env[30]! != 0) then 1 else 0), (if (env[33]! != 0) then 1 else 0), (if (env[36]! != 0) then 1 else 0), (if (env[39]! != 0) then 1 else 0), (env[23]! % 4294967296), (env[40]! % 4294967296), (env[41]! % 4294967296), (if (env[51]! != 0) then 1 else 0), (if (env[52]! != 0) then 1 else 0), (env[53]! % 18446744073709551616), (if (env[48]! != 0) then 1 else 0), (if (env[49]! != 0) then 1 else 0), (if (env[46]! != 0) then 1 else 0), (if (env[47]! != 0) then 1 else 0)], [(if (env[18]! != 0) then cse5 else 0), (if (env[21]! != 0) then cse5 else 0)], [(if (((env[14]! != 0) && (((4 / 1) % 4294967296) == 0)) || ((env[11]! != 0) && (!(env[16]! != 0)) && (((4 / 1) % 4294967296) == 0))) then 1 else 0), (if (((env[14]! != 0) && ((((env[8]! % 4294967296) + 1) % 4294967296) < (env[8]! % 4294967296))) || ((env[14]! != 0) && ((env[10]! % 4294967296) < 1)) || ((env[11]! != 0) && (!(env[16]! != 0)) && ((((env[9]! % 4294967296) + 1) % 4294967296) < (env[9]! % 4294967296))) || ((env[11]! != 0) && (!(env[16]! != 0)) && ((((env[24]! % 4294967296) + 1) % 4294967296) < (env[24]! % 4294967296)))) then 1 else 0), (if (((env[18]! != 0) && cse6) || ((env[21]! != 0) && cse6)) then 1 else 0), (if (((env[14]! != 0) && ((!(env[14]! != 0)) || (env[15]! != 0))) || ((env[11]! != 0) && ((!(env[11]! != 0)) || (env[12]! != 0))) || ((env[11]! != 0) && (env[16]! != 0) && ((!(env[16]! != 0)) || (env[17]! != 0))) || ((env[18]! != 0) && (env[44]! != 0) && (!(env[45]! != 0))) || ((env[19]! != 0) && (env[42]! != 0) && (!(env[43]! != 0)))) then 1 else 0)], (((!(env[18]! != 0)) || (((env[41]! % 4294967296) > 0) && ((!(env[44]! != 0)) || (env[45]! != 0)))) && ((!(env[19]! != 0)) || ((((env[41]! % 4294967296) < ((4 / 1) % 4294967296)) || (env[48]! != 0)) && ((!(env[42]! != 0)) || (env[43]! != 0)))) && ((!(env[21]! != 0)) || ((env[41]! % 4294967296) > 0))))
def NormalQueueCL_commitBody : ActionBody where
  name := "NormalQueueCL.commit"
  reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
  writes := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17]
  runReads := (fun reads =>
    let x22 := (if (reads[14]! != 0) then true else (reads[15]! != 0))
    let x23 := (if (reads[14]! != 0) then (if ((4 / 1) % 4294967296) = 0 then (((reads[8]! % 4294967296) + 1) % 4294967296) else (((reads[8]! % 4294967296) + 1) % 4294967296) % ((4 / 1) % 4294967296)) else (reads[8]! % 4294967296))
    let x24 := (if (reads[14]! != 0) then (((reads[10]! % 4294967296) + 4294967296 - 1) % 4294967296) else (reads[10]! % 4294967296))
    let x25 := (if (reads[11]! != 0) then true else (reads[12]! != 0))
    let x26 := (reads[13]! % 18446744073709551616)
    let x27 := (if ((reads[11]! != 0) && (reads[16]! != 0)) then true else (reads[17]! != 0))
    let x28 := ((reads[11]! != 0) && (!(reads[16]! != 0)) && ((reads[9]! % 4294967296) == 0))
    let x29 := (if x28 then x26 else (reads[0]! % 18446744073709551616))
    let x30 := (if x28 then true else (reads[4]! != 0))
    let x31 := ((reads[11]! != 0) && (!(reads[16]! != 0)) && ((reads[9]! % 4294967296) == 1))
    let x32 := (if x31 then x26 else (reads[1]! % 18446744073709551616))
    let x33 := (if x31 then true else (reads[5]! != 0))
    let x34 := ((reads[11]! != 0) && (!(reads[16]! != 0)) && ((reads[9]! % 4294967296) == 2))
    let x35 := (if x34 then x26 else (reads[2]! % 18446744073709551616))
    let x36 := (if x34 then true else (reads[6]! != 0))
    let x37 := ((reads[11]! != 0) && (!(reads[16]! != 0)) && ((reads[9]! % 4294967296) == 3))
    let x38 := (if x37 then x26 else (reads[3]! % 18446744073709551616))
    let x39 := (if x37 then true else (reads[7]! != 0))
    let x40 := (if ((reads[11]! != 0) && (!(reads[16]! != 0))) then (if ((4 / 1) % 4294967296) = 0 then (((reads[9]! % 4294967296) + 1) % 4294967296) else (((reads[9]! % 4294967296) + 1) % 4294967296) % ((4 / 1) % 4294967296)) else (reads[9]! % 4294967296))
    let x41 := (if ((reads[11]! != 0) && (!(reads[16]! != 0))) then ((x24 + 1) % 4294967296) else x24)
    let x42 := (if x25 then false else (reads[11]! != 0))
    let x43 := (if x25 then false else x25)
    let x44 := (if x22 then false else (reads[14]! != 0))
    let x45 := (if x22 then false else x22)
    let x46 := (if x27 then false else (reads[16]! != 0))
    let x47 := (if x27 then false else x27)
    [x29, x32, x35, x38, (if x30 then 1 else 0), (if x33 then 1 else 0), (if x36 then 1 else 0), (if x39 then 1 else 0), x23, x40, x41, (if x42 then 1 else 0), (if x43 then 1 else 0), (if x44 then 1 else 0), (if x45 then 1 else 0), (if x46 then 1 else 0), (if x47 then 1 else 0)])
def NormalQueueCL_actionBodies : List ActionBody := [
  { name := "testbench(NormalQueueCL.enq)",
    reads := [11, 12, 13, 19, 20],
    writes := [11, 12, 13],
    runReads := (fun reads =>
    let x50 := (reads[4]! % 18446744073709551616)
    let x51 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x52 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x53 := (if (reads[3]! != 0) then x50 else (reads[2]! % 18446744073709551616))
    [(if x51 then 1 else 0), (if x52 then 1 else 0), x53]) },
  { name := "testbench(NormalQueueCL.deq)",
    reads := [0, 1, 2, 3, 8, 14, 15, 18],
    writes := [14, 15, 22],
    runReads := (fun reads =>
    let x48 := (if (reads[7]! != 0) then true else (reads[5]! != 0))
    let x49 := (if (reads[7]! != 0) then false else (reads[6]! != 0))
    [(if x48 then 1 else 0), (if x49 then 1 else 0), (if (reads[7]! != 0) then (if ((reads[4]! % 4294967296) == 0) then (reads[0]! % 18446744073709551616) else (if ((reads[4]! % 4294967296) == 1) then (reads[1]! % 18446744073709551616) else (if ((reads[4]! % 4294967296) == 2) then (reads[2]! % 18446744073709551616) else (reads[3]! % 18446744073709551616)))) else 0)]) },
  { name := "testbench(NormalQueueCL.peek)",
    reads := [0, 1, 2, 3, 8, 21],
    writes := [23],
    runReads := (fun reads =>
    [(if (reads[5]! != 0) then (if ((reads[4]! % 4294967296) == 0) then (reads[0]! % 18446744073709551616) else (if ((reads[4]! % 4294967296) == 1) then (reads[1]! % 18446744073709551616) else (if ((reads[4]! % 4294967296) == 2) then (reads[2]! % 18446744073709551616) else (reads[3]! % 18446744073709551616)))) else 0)]) },
]
def NormalQueueCL_summaries : List (String × Summary) :=
  NormalQueueCL_actionBodies.map fun b => (b.name, b.summary)
def NormalQueueCL_edgeComplete : Bool :=
  edgeCompleteBool NormalQueueCL_actionBodies NormalQueueCL_edges
theorem NormalQueueCL_edgeComplete_true : NormalQueueCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem NormalQueueCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (NormalQueueCL_actionBodies.map ActionBody.toAction) NormalQueueCL_edges o₁)
    (h₂ : isLinearExtension (NormalQueueCL_actionBodies.map ActionBody.toAction) NormalQueueCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match NormalQueueCL_commitBody.toAction.run s with | .ok s' => execSchedule (NormalQueueCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match NormalQueueCL_commitBody.toAction.run s with | .ok s' => execSchedule (NormalQueueCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant NormalQueueCL_commitBody NormalQueueCL_actionBodies NormalQueueCL_edges NormalQueueCL_edgeComplete_true h₁ h₂ s
def comp_NormalQueueCL : CorpusComp where
  name := "NormalQueueCL"
  init := NormalQueueCL_init
  step := NormalQueueCL_step
  stateNames := ["data[0]", "data[1]", "data[2]", "data[3]", "data.init[0]", "data.init[1]", "data.init[2]", "data.init[3]", "head", "tail", "count", "push_req.valid", "push_req.consumed", "push_req.payload", "pop_req.valid", "pop_req.consumed", "bypassed.valid", "bypassed.consumed"]
  inputNames := ["deq_called", "enq_called", "enq_arg0", "peek_called"]
  outputNames := ["deq_ret", "peek_ret"]
  obligationNames := ["div-zero", "overflow", "poison", "slot-lifecycle"]
  leaves := NormalQueueCL_leaves
  summaries := NormalQueueCL_summaries
  actions := NormalQueueCL_actions
  edges := NormalQueueCL_edges
  order := NormalQueueCL_order
  commitBody := NormalQueueCL_commitBody
  actionBodies := NormalQueueCL_actionBodies
  extSize := 24
  scheduleTabled := none

end RatchetFormalLean.Corpus
