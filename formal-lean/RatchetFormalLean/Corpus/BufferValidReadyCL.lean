import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## BufferValidReadyCL: state=6 inputs=4 step=15 schedule=["BufferValidReadyCL.forward", "testbench(BufferValidReadyCL.deq)", "testbench(BufferValidReadyCL.enq)", "testbench(BufferValidReadyCL.peek)"] -/
def BufferValidReadyCL_leaves : List Leaf := [
  ⟨0, "pipe_valid.out.valid", .pendingSlot, none⟩,
  ⟨1, "pipe_valid.out.consumed", .pendingSlot, none⟩,
  ⟨2, "pipe_valid.out.payload", .state, none⟩,
  ⟨3, "pipe_ready.out.valid", .pendingSlot, none⟩,
  ⟨4, "pipe_ready.out.consumed", .pendingSlot, none⟩,
  ⟨5, "pipe_ready.out.payload", .state, none⟩,
]
def BufferValidReadyCL_actions : List String := ["BufferValidReadyCL.forward", "testbench(BufferValidReadyCL.deq)", "testbench(BufferValidReadyCL.enq)", "testbench(BufferValidReadyCL.peek)"]
def BufferValidReadyCL_edges : List Edge := [(0, 1), (0, 2), (0, 3)]
def BufferValidReadyCL_order : List Nat := [0, 1, 2, 3]
def BufferValidReadyCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0]
private def BufferValidReadyCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def BufferValidReadyCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x10 := (if (env[1]! != 0) then false else (env[0]! != 0))
  let x11 := (if (env[1]! != 0) then false else (env[1]! != 0))
  let x12 := (if (env[4]! != 0) then false else (env[3]! != 0))
  let x13 := (if (env[4]! != 0) then false else (env[4]! != 0))
  let x14 := (((!x12) || x13) && x10 && (!x11))
  let x15 := (if x14 then true else x11)
  let x16 := (env[2]! % 18446744073709551616)
  let x17 := x16
  let x18 := (if x14 then true else x12)
  let x19 := (if x14 then false else x13)
  let x20 := (if x14 then x17 else (env[5]! % 18446744073709551616))
  let x21 := (if (env[6]! != 0) then true else x19)
  let x22 := (env[8]! % 18446744073709551616)
  let x23 := (if (env[7]! != 0) then true else x10)
  let x24 := (if (env[7]! != 0) then false else x15)
  let x25 := (if (env[7]! != 0) then x22 else (env[2]! % 18446744073709551616))
  env |>.push (if x10 then 1 else 0) |>.push (if x11 then 1 else 0) |>.push (if x12 then 1 else 0) |>.push (if x13 then 1 else 0) |>.push (if x14 then 1 else 0) |>.push (if x15 then 1 else 0) |>.push x16 |>.push x17 |>.push (if x18 then 1 else 0) |>.push (if x19 then 1 else 0) |>.push x20 |>.push (if x21 then 1 else 0) |>.push x22 |>.push (if x23 then 1 else 0) |>.push (if x24 then 1 else 0) |>.push x25
def BufferValidReadyCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := BufferValidReadyCL_cse env
  let env := BufferValidReadyCL_chunk0 env cseEnv
  ([(if (env[23]! != 0) then 1 else 0), (if (env[24]! != 0) then 1 else 0), (env[25]! % 18446744073709551616), (if (env[18]! != 0) then 1 else 0), (if (env[21]! != 0) then 1 else 0), (env[20]! % 18446744073709551616)], [(if (env[6]! != 0) then (env[20]! % 18446744073709551616) else 0), (if (env[9]! != 0) then (env[20]! % 18446744073709551616) else 0)], [(if ((((!(env[12]! != 0)) || (env[13]! != 0)) && (env[10]! != 0) && (!(env[11]! != 0)) && ((!(env[10]! != 0)) || (env[11]! != 0))) || (((!(env[12]! != 0)) || (env[13]! != 0)) && (env[10]! != 0) && (!(env[11]! != 0)) && (env[12]! != 0) && (!(env[13]! != 0))) || ((env[6]! != 0) && ((!(env[18]! != 0)) || (env[19]! != 0))) || ((env[7]! != 0) && (env[10]! != 0) && (!(env[15]! != 0))) || ((env[9]! != 0) && (!(env[18]! != 0)))) then 1 else 0)], (((!(((!(env[12]! != 0)) || (env[13]! != 0)) && (env[10]! != 0) && (!(env[11]! != 0)))) || (!(env[12]! != 0)) || (env[13]! != 0)) && ((!(env[6]! != 0)) || ((env[18]! != 0) && (!(env[19]! != 0)))) && ((!(env[7]! != 0)) || (!(env[10]! != 0)) || (env[15]! != 0)) && ((!(env[9]! != 0)) || (env[18]! != 0))))
def BufferValidReadyCL_commitBody : ActionBody where
  name := "BufferValidReadyCL.commit"
  reads := [0, 1, 3, 4]
  writes := [0, 1, 3, 4]
  runReads := (fun reads =>
    let x10 := (if (reads[1]! != 0) then false else (reads[0]! != 0))
    let x11 := (if (reads[1]! != 0) then false else (reads[1]! != 0))
    let x12 := (if (reads[3]! != 0) then false else (reads[2]! != 0))
    let x13 := (if (reads[3]! != 0) then false else (reads[3]! != 0))
    [(if x10 then 1 else 0), (if x11 then 1 else 0), (if x12 then 1 else 0), (if x13 then 1 else 0)])
def BufferValidReadyCL_actionBodies : List ActionBody := [
  { name := "BufferValidReadyCL.forward",
    reads := [0, 1, 2, 3, 4, 5],
    writes := [1, 3, 4, 5],
    runReads := (fun reads =>
    let x14 := (((!(reads[3]! != 0)) || (reads[4]! != 0)) && (reads[0]! != 0) && (!(reads[1]! != 0)))
    let x15 := (if x14 then true else (reads[1]! != 0))
    let x16 := (reads[2]! % 18446744073709551616)
    let x17 := x16
    let x18 := (if x14 then true else (reads[3]! != 0))
    let x19 := (if x14 then false else (reads[4]! != 0))
    let x20 := (if x14 then x17 else (reads[5]! % 18446744073709551616))
    [(if x15 then 1 else 0), (if x18 then 1 else 0), (if x19 then 1 else 0), x20]) },
  { name := "testbench(BufferValidReadyCL.deq)",
    reads := [4, 5, 6],
    writes := [4, 10],
    runReads := (fun reads =>
    let x21 := (if (reads[2]! != 0) then true else (reads[0]! != 0))
    [(if x21 then 1 else 0), (if (reads[2]! != 0) then (reads[1]! % 18446744073709551616) else 0)]) },
  { name := "testbench(BufferValidReadyCL.enq)",
    reads := [0, 1, 2, 7, 8],
    writes := [0, 1, 2],
    runReads := (fun reads =>
    let x22 := (reads[4]! % 18446744073709551616)
    let x23 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x24 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x25 := (if (reads[3]! != 0) then x22 else (reads[2]! % 18446744073709551616))
    [(if x23 then 1 else 0), (if x24 then 1 else 0), x25]) },
  { name := "testbench(BufferValidReadyCL.peek)",
    reads := [5, 9],
    writes := [11],
    runReads := (fun reads =>
    [(if (reads[1]! != 0) then (reads[0]! % 18446744073709551616) else 0)]) },
]
def BufferValidReadyCL_summaries : List (String × Summary) :=
  BufferValidReadyCL_actionBodies.map fun b => (b.name, b.summary)
def BufferValidReadyCL_edgeComplete : Bool :=
  edgeCompleteBool BufferValidReadyCL_actionBodies BufferValidReadyCL_edges
theorem BufferValidReadyCL_edgeComplete_true : BufferValidReadyCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem BufferValidReadyCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (BufferValidReadyCL_actionBodies.map ActionBody.toAction) BufferValidReadyCL_edges o₁)
    (h₂ : isLinearExtension (BufferValidReadyCL_actionBodies.map ActionBody.toAction) BufferValidReadyCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match BufferValidReadyCL_commitBody.toAction.run s with | .ok s' => execSchedule (BufferValidReadyCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match BufferValidReadyCL_commitBody.toAction.run s with | .ok s' => execSchedule (BufferValidReadyCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant BufferValidReadyCL_commitBody BufferValidReadyCL_actionBodies BufferValidReadyCL_edges BufferValidReadyCL_edgeComplete_true h₁ h₂ s
def comp_BufferValidReadyCL : CorpusComp where
  name := "BufferValidReadyCL"
  init := BufferValidReadyCL_init
  step := BufferValidReadyCL_step
  stateNames := ["pipe_valid.out.valid", "pipe_valid.out.consumed", "pipe_valid.out.payload", "pipe_ready.out.valid", "pipe_ready.out.consumed", "pipe_ready.out.payload"]
  inputNames := ["deq_called", "enq_called", "enq_arg0", "peek_called"]
  outputNames := ["deq_ret", "peek_ret"]
  obligationNames := ["slot-lifecycle"]
  leaves := BufferValidReadyCL_leaves
  summaries := BufferValidReadyCL_summaries
  actions := BufferValidReadyCL_actions
  edges := BufferValidReadyCL_edges
  order := BufferValidReadyCL_order
  commitBody := BufferValidReadyCL_commitBody
  actionBodies := BufferValidReadyCL_actionBodies
  extSize := 12
  scheduleTabled := none

end RatchetFormalLean.Corpus
