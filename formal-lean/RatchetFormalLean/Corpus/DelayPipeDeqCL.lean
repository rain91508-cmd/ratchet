import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## DelayPipeDeqCL: state=14 inputs=4 step=36 schedule=["DelayPipeDeqCL.advance", "testbench(DelayPipeDeqCL.enq)", "testbench(DelayPipeDeqCL.peek)", "testbench(DelayPipeDeqCL.deq)"] -/
def DelayPipeDeqCL_leaves : List Leaf := [
  ⟨0, "push_req.valid", .pendingSlot, none⟩,
  ⟨1, "push_req.consumed", .pendingSlot, none⟩,
  ⟨2, "push_req.payload", .state, none⟩,
  ⟨3, "slots[0].valid", .pendingSlot, none⟩,
  ⟨4, "slots[0].consumed", .pendingSlot, none⟩,
  ⟨5, "slots[0].payload", .state, none⟩,
  ⟨6, "slots[1].valid", .pendingSlot, none⟩,
  ⟨7, "slots[1].consumed", .pendingSlot, none⟩,
  ⟨8, "slots[1].payload", .state, none⟩,
  ⟨9, "slots[2].valid", .pendingSlot, none⟩,
  ⟨10, "slots[2].consumed", .pendingSlot, none⟩,
  ⟨11, "slots[2].payload", .state, none⟩,
  ⟨12, "taken.valid", .pendingSlot, none⟩,
  ⟨13, "taken.consumed", .pendingSlot, none⟩,
]
def DelayPipeDeqCL_actions : List String := ["testbench(DelayPipeDeqCL.enq)", "testbench(DelayPipeDeqCL.deq)", "testbench(DelayPipeDeqCL.peek)", "DelayPipeDeqCL.advance"]
def DelayPipeDeqCL_edges : List Edge := [(2, 1), (3, 0), (3, 1), (3, 2)]
def DelayPipeDeqCL_order : List Nat := [3, 0, 2, 1]
def DelayPipeDeqCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0)]
private def DelayPipeDeqCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def DelayPipeDeqCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x18 := (if (env[1]! != 0) then false else (env[0]! != 0))
  let x19 := (if (env[1]! != 0) then false else (env[1]! != 0))
  let x20 := (if (env[4]! != 0) then false else (env[3]! != 0))
  let x21 := (if (env[4]! != 0) then false else (env[4]! != 0))
  let x22 := (if (env[7]! != 0) then false else (env[6]! != 0))
  let x23 := (if (env[7]! != 0) then false else (env[7]! != 0))
  let x24 := (if (env[10]! != 0) then false else (env[9]! != 0))
  let x25 := (if (env[10]! != 0) then false else (env[10]! != 0))
  let x26 := (if (env[13]! != 0) then false else (env[12]! != 0))
  let x27 := (if (env[13]! != 0) then false else (env[13]! != 0))
  let x28 := (if x26 then true else x27)
  let x29 := (if x26 then true else x23)
  let x30 := ((2 + 18446744073709551616 - 1) % 18446744073709551616)
  let x31 := ((x30 + 18446744073709551616 - 1) % 18446744073709551616)
  let x32 := (((x31 + 1) % 18446744073709551616) == 1)
  let x33 := (((x31 + 1) % 18446744073709551616) == 0)
  let x34 := (if x32 then x22 else x24)
  let x35 := (if x33 then x20 else x34)
  let x36 := (!x35)
  let x37 := (if (x20 && x36) then true else x21)
  let x38 := (env[5]! % 18446744073709551616)
  let x39 := (x20 && x36 && x33)
  let x40 := (if x39 then true else x20)
  let x41 := (if x39 then false else x37)
  let x42 := (if x39 then x38 else (env[5]! % 18446744073709551616))
  let x43 := (x20 && x36 && x32)
  let x44 := (if x43 then true else x22)
  let x45 := (if x43 then false else x29)
  let x46 := (if x43 then x38 else (env[8]! % 18446744073709551616))
  let x47 := (((x31 + 1) % 18446744073709551616) == 2)
  let x48 := (x20 && x36 && x47)
  let x49 := (if x48 then true else x24)
  let x50 := (if x48 then false else x25)
  let x51 := (if x48 then x38 else (env[11]! % 18446744073709551616))
  let x52 := (if (x18 && (!x40)) then true else x19)
  let x53 := (if (x18 && (!x40)) then (env[2]! % 18446744073709551616) else x38)
  let x54 := (if (x18 && (!x40)) then true else x40)
  let x55 := (if (x18 && (!x40)) then false else x41)
  let x56 := (if (x18 && (!x40)) then x53 else x42)
  let x57 := (env[15]! % 18446744073709551616)
  let x58 := (if (env[14]! != 0) then true else x18)
  let x59 := (if (env[14]! != 0) then false else x52)
  let x60 := (if (env[14]! != 0) then x57 else (env[2]! % 18446744073709551616))
  let x61 := (if (env[17]! != 0) then true else x26)
  let x62 := (if (env[17]! != 0) then false else x28)
  env |>.push (if x18 then 1 else 0) |>.push (if x19 then 1 else 0) |>.push (if x20 then 1 else 0) |>.push (if x21 then 1 else 0) |>.push (if x22 then 1 else 0) |>.push (if x23 then 1 else 0) |>.push (if x24 then 1 else 0) |>.push (if x25 then 1 else 0) |>.push (if x26 then 1 else 0) |>.push (if x27 then 1 else 0) |>.push (if x28 then 1 else 0) |>.push (if x29 then 1 else 0) |>.push x30 |>.push x31 |>.push (if x32 then 1 else 0) |>.push (if x33 then 1 else 0) |>.push (if x34 then 1 else 0) |>.push (if x35 then 1 else 0) |>.push (if x36 then 1 else 0) |>.push (if x37 then 1 else 0) |>.push x38 |>.push (if x39 then 1 else 0) |>.push (if x40 then 1 else 0) |>.push (if x41 then 1 else 0) |>.push x42 |>.push (if x43 then 1 else 0) |>.push (if x44 then 1 else 0) |>.push (if x45 then 1 else 0) |>.push x46 |>.push (if x47 then 1 else 0) |>.push (if x48 then 1 else 0) |>.push (if x49 then 1 else 0) |>.push (if x50 then 1 else 0) |>.push x51 |>.push (if x52 then 1 else 0) |>.push x53 |>.push (if x54 then 1 else 0) |>.push (if x55 then 1 else 0) |>.push x56 |>.push x57 |>.push (if x58 then 1 else 0) |>.push (if x59 then 1 else 0) |>.push x60 |>.push (if x61 then 1 else 0) |>.push (if x62 then 1 else 0)
def DelayPipeDeqCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := DelayPipeDeqCL_cse env
  let env := DelayPipeDeqCL_chunk0 env cseEnv
  let cse0 := ((((env[31]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[31]! % 18446744073709551616))
  let cse1 := ((((env[31]! % 18446744073709551616) + 1) % 18446744073709551616) == 1)
  let cse2 := ((((env[31]! % 18446744073709551616) + 1) % 18446744073709551616) == 0)
  let cse3 := ((((env[31]! % 18446744073709551616) + 1) % 18446744073709551616) >= 3)
  let cse4 := (if cse1 then (env[22]! != 0) else (env[24]! != 0))
  let cse5 := (if cse2 then (env[20]! != 0) else cse4)
  let cse6 := (!cse5)
  ([(if (env[58]! != 0) then 1 else 0), (if (env[59]! != 0) then 1 else 0), (env[60]! % 18446744073709551616), (if (env[54]! != 0) then 1 else 0), (if (env[55]! != 0) then 1 else 0), (env[56]! % 18446744073709551616), (if (env[44]! != 0) then 1 else 0), (if (env[45]! != 0) then 1 else 0), (env[46]! % 18446744073709551616), (if (env[49]! != 0) then 1 else 0), (if (env[50]! != 0) then 1 else 0), (env[51]! % 18446744073709551616), (if (env[61]! != 0) then 1 else 0), (if (env[62]! != 0) then 1 else 0)], [(if (env[16]! != 0) then (env[46]! % 18446744073709551616) else 0), (if (env[17]! != 0) then (env[46]! % 18446744073709551616) else 0)], [(if ((1 >= 3) || (1 >= 3)) then 1 else 0), (if (((env[26]! != 0) && (1 >= 3)) || (0 >= 3) || ((env[20]! != 0) && cse3) || ((env[20]! != 0) && cse6 && (0 >= 3)) || ((env[20]! != 0) && cse6 && cse3) || ((env[18]! != 0) && (0 >= 3)) || ((env[18]! != 0) && (!(env[40]! != 0)) && (0 >= 3)) || ((env[16]! != 0) && (1 >= 3)) || ((env[17]! != 0) && (1 >= 3))) then 1 else 0), (if (((env[30]! % 18446744073709551616) < 1) || ((env[20]! != 0) && cse0) || ((env[20]! != 0) && cse6 && cse0)) then 1 else 0), (if (((env[26]! != 0) && ((!(env[26]! != 0)) || (env[27]! != 0))) || ((env[26]! != 0) && ((!(env[22]! != 0)) || (env[23]! != 0))) || ((env[20]! != 0) && cse6 && ((!(env[20]! != 0)) || (env[21]! != 0))) || ((env[20]! != 0) && cse6 && cse5 && (!(if cse2 then (env[37]! != 0) else (if cse1 then (env[29]! != 0) else (env[25]! != 0))))) || ((env[18]! != 0) && (!(env[40]! != 0)) && ((!(env[18]! != 0)) || (env[19]! != 0))) || ((env[18]! != 0) && (!(env[40]! != 0)) && (env[40]! != 0) && (!(env[41]! != 0))) || ((env[14]! != 0) && (env[18]! != 0) && (!(env[52]! != 0))) || ((env[16]! != 0) && (!(env[44]! != 0))) || ((env[17]! != 0) && (env[26]! != 0) && (!(env[28]! != 0))) || ((env[17]! != 0) && (!(env[44]! != 0)))) then 1 else 0)], (((!(env[14]! != 0)) || (!(env[18]! != 0)) || (env[52]! != 0)) && ((!(env[16]! != 0)) || ((env[44]! != 0) && (!(env[26]! != 0)))) && ((!(env[17]! != 0)) || ((env[44]! != 0) && (!(env[26]! != 0)) && ((!(env[26]! != 0)) || (env[28]! != 0))))))
def DelayPipeDeqCL_commitBody : ActionBody where
  name := "DelayPipeDeqCL.commit"
  reads := [0, 1, 3, 4, 6, 7, 9, 10, 12, 13]
  writes := [0, 1, 3, 4, 6, 7, 9, 10, 12, 13]
  runReads := (fun reads =>
    let x18 := (if (reads[1]! != 0) then false else (reads[0]! != 0))
    let x19 := (if (reads[1]! != 0) then false else (reads[1]! != 0))
    let x20 := (if (reads[3]! != 0) then false else (reads[2]! != 0))
    let x21 := (if (reads[3]! != 0) then false else (reads[3]! != 0))
    let x22 := (if (reads[5]! != 0) then false else (reads[4]! != 0))
    let x23 := (if (reads[5]! != 0) then false else (reads[5]! != 0))
    let x24 := (if (reads[7]! != 0) then false else (reads[6]! != 0))
    let x25 := (if (reads[7]! != 0) then false else (reads[7]! != 0))
    let x26 := (if (reads[9]! != 0) then false else (reads[8]! != 0))
    let x27 := (if (reads[9]! != 0) then false else (reads[9]! != 0))
    [(if x18 then 1 else 0), (if x19 then 1 else 0), (if x20 then 1 else 0), (if x21 then 1 else 0), (if x22 then 1 else 0), (if x23 then 1 else 0), (if x24 then 1 else 0), (if x25 then 1 else 0), (if x26 then 1 else 0), (if x27 then 1 else 0)])
def DelayPipeDeqCL_actionBodies : List ActionBody := [
  { name := "testbench(DelayPipeDeqCL.enq)",
    reads := [0, 1, 2, 14, 15],
    writes := [0, 1, 2],
    runReads := (fun reads =>
    let x57 := (reads[4]! % 18446744073709551616)
    let x58 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x59 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x60 := (if (reads[3]! != 0) then x57 else (reads[2]! % 18446744073709551616))
    [(if x58 then 1 else 0), (if x59 then 1 else 0), x60]) },
  { name := "testbench(DelayPipeDeqCL.deq)",
    reads := [8, 12, 13, 17],
    writes := [12, 13, 19],
    runReads := (fun reads =>
    let x61 := (if (reads[3]! != 0) then true else (reads[1]! != 0))
    let x62 := (if (reads[3]! != 0) then false else (reads[2]! != 0))
    [(if x61 then 1 else 0), (if x62 then 1 else 0), (if (reads[3]! != 0) then (reads[0]! % 18446744073709551616) else 0)]) },
  { name := "testbench(DelayPipeDeqCL.peek)",
    reads := [8, 16],
    writes := [18],
    runReads := (fun reads =>
    [(if (reads[1]! != 0) then (reads[0]! % 18446744073709551616) else 0)]) },
  { name := "DelayPipeDeqCL.advance",
    reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
    writes := [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13],
    runReads := (fun reads =>
    let x28 := (if (reads[12]! != 0) then true else (reads[13]! != 0))
    let x29 := (if (reads[12]! != 0) then true else (reads[7]! != 0))
    let x30 := ((2 + 18446744073709551616 - 1) % 18446744073709551616)
    let x31 := ((x30 + 18446744073709551616 - 1) % 18446744073709551616)
    let x32 := (((x31 + 1) % 18446744073709551616) == 1)
    let x33 := (((x31 + 1) % 18446744073709551616) == 0)
    let x34 := (if x32 then (reads[6]! != 0) else (reads[9]! != 0))
    let x35 := (if x33 then (reads[3]! != 0) else x34)
    let x36 := (!x35)
    let x37 := (if ((reads[3]! != 0) && x36) then true else (reads[4]! != 0))
    let x38 := (reads[5]! % 18446744073709551616)
    let x39 := ((reads[3]! != 0) && x36 && x33)
    let x40 := (if x39 then true else (reads[3]! != 0))
    let x41 := (if x39 then false else x37)
    let x42 := (if x39 then x38 else (reads[5]! % 18446744073709551616))
    let x43 := ((reads[3]! != 0) && x36 && x32)
    let x44 := (if x43 then true else (reads[6]! != 0))
    let x45 := (if x43 then false else x29)
    let x46 := (if x43 then x38 else (reads[8]! % 18446744073709551616))
    let x47 := (((x31 + 1) % 18446744073709551616) == 2)
    let x48 := ((reads[3]! != 0) && x36 && x47)
    let x49 := (if x48 then true else (reads[9]! != 0))
    let x50 := (if x48 then false else (reads[10]! != 0))
    let x51 := (if x48 then x38 else (reads[11]! % 18446744073709551616))
    let x52 := (if ((reads[0]! != 0) && (!x40)) then true else (reads[1]! != 0))
    let x53 := (if ((reads[0]! != 0) && (!x40)) then (reads[2]! % 18446744073709551616) else x38)
    let x54 := (if ((reads[0]! != 0) && (!x40)) then true else x40)
    let x55 := (if ((reads[0]! != 0) && (!x40)) then false else x41)
    let x56 := (if ((reads[0]! != 0) && (!x40)) then x53 else x42)
    [(if x52 then 1 else 0), (if x54 then 1 else 0), (if x55 then 1 else 0), x56, (if x44 then 1 else 0), (if x45 then 1 else 0), x46, (if x49 then 1 else 0), (if x50 then 1 else 0), x51, (if x28 then 1 else 0)]) },
]
def DelayPipeDeqCL_summaries : List (String × Summary) :=
  DelayPipeDeqCL_actionBodies.map fun b => (b.name, b.summary)
def DelayPipeDeqCL_edgeComplete : Bool :=
  edgeCompleteBool DelayPipeDeqCL_actionBodies DelayPipeDeqCL_edges
theorem DelayPipeDeqCL_edgeComplete_true : DelayPipeDeqCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem DelayPipeDeqCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (DelayPipeDeqCL_actionBodies.map ActionBody.toAction) DelayPipeDeqCL_edges o₁)
    (h₂ : isLinearExtension (DelayPipeDeqCL_actionBodies.map ActionBody.toAction) DelayPipeDeqCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match DelayPipeDeqCL_commitBody.toAction.run s with | .ok s' => execSchedule (DelayPipeDeqCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match DelayPipeDeqCL_commitBody.toAction.run s with | .ok s' => execSchedule (DelayPipeDeqCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant DelayPipeDeqCL_commitBody DelayPipeDeqCL_actionBodies DelayPipeDeqCL_edges DelayPipeDeqCL_edgeComplete_true h₁ h₂ s
def comp_DelayPipeDeqCL : CorpusComp where
  name := "DelayPipeDeqCL"
  init := DelayPipeDeqCL_init
  step := DelayPipeDeqCL_step
  stateNames := ["push_req.valid", "push_req.consumed", "push_req.payload", "slots[0].valid", "slots[0].consumed", "slots[0].payload", "slots[1].valid", "slots[1].consumed", "slots[1].payload", "slots[2].valid", "slots[2].consumed", "slots[2].payload", "taken.valid", "taken.consumed"]
  inputNames := ["enq_called", "enq_arg0", "peek_called", "deq_called"]
  outputNames := ["peek_ret", "deq_ret"]
  obligationNames := ["guard-oob", "oob", "overflow", "slot-lifecycle"]
  leaves := DelayPipeDeqCL_leaves
  summaries := DelayPipeDeqCL_summaries
  actions := DelayPipeDeqCL_actions
  edges := DelayPipeDeqCL_edges
  order := DelayPipeDeqCL_order
  commitBody := DelayPipeDeqCL_commitBody
  actionBodies := DelayPipeDeqCL_actionBodies
  extSize := 20
  scheduleTabled := none

end RatchetFormalLean.Corpus
