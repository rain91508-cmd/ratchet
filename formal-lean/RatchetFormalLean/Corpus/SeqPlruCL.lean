import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## SeqPlruCL: state=14 inputs=9 step=4442 schedule=["testbench(SeqPlruCL.access)", "testbench(SeqPlruCL.current_state)", "testbench(SeqPlruCL.update)", "testbench(SeqPlruCL.way)"] -/
def SeqPlruCL_leaves : List Leaf := [
  ⟨0, "state[0]", .state, none⟩,
  ⟨1, "state[1]", .state, none⟩,
  ⟨2, "state[2]", .state, none⟩,
  ⟨3, "state[3]", .state, none⟩,
  ⟨4, "cur_state", .state, none⟩,
  ⟨5, "access_req.valid", .pendingSlot, none⟩,
  ⟨6, "access_req.consumed", .pendingSlot, none⟩,
  ⟨7, "access_req.payload", .state, none⟩,
  ⟨8, "update_req.valid", .pendingSlot, none⟩,
  ⟨9, "update_req.consumed", .pendingSlot, none⟩,
  ⟨10, "update_req.payload.valid", .pendingSlot, none⟩,
  ⟨11, "update_req.payload.hit", .state, none⟩,
  ⟨12, "update_req.payload.set", .state, none⟩,
  ⟨13, "update_req.payload.way", .state, none⟩,
]
def SeqPlruCL_actions : List String := ["testbench(SeqPlruCL.access)", "testbench(SeqPlruCL.update)", "testbench(SeqPlruCL.way)", "testbench(SeqPlruCL.current_state)"]
def SeqPlruCL_edges : List Edge := []
def SeqPlruCL_order : List Nat := [0, 3, 1, 2]
def SeqPlruCL_init : List Nat := [0, 0, 0, 0, 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0]
private def bitAt (s i : Nat) : Nat := (s / 2 ^ i) % 2
private def setBit (s i : Nat) (v : Bool) : Nat :=
  if v then Nat.lor s (2 ^ i) else s - Nat.land s (2 ^ i)
private def plruWay4 (s : Nat) : Nat :=
  (if bitAt s 2 = 1 then 2 + bitAt s 1 else bitAt s 0)
private def plruNext4 (s touch : Nat) : Nat :=
  let t := touch % 4
  let r := setBit (s % 8) 2 (t < 2)
  if t < 2 then setBit r 0 (t % 2 = 0)
  else setBit r 1 ((t - 2) % 2 = 0)
def SeqPlruCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  match state, inputs with
  | [s0, s1, s2, s3, cur, av, ac, ap, uv, uc, upv, uph, ups, upw],
    [acc, arg, csC, upd, uvalid, uhit, uset, uway, wayC] =>
    let captured := if av != 0 then
      (if ap = 0 then s0 else if ap = 1 then s1
       else if ap = 2 then s2 else if ap = 3 then s3 else 0)
      else cur
    let touch := if uph != 0 then upw else plruWay4 cur
    let written := plruNext4 cur touch
    let w0 := if uv != 0 && upv != 0 && ups = 0 then written else s0
    let w1 := if uv != 0 && upv != 0 && ups = 1 then written else s1
    let w2 := if uv != 0 && upv != 0 && ups = 2 then written else s2
    let w3 := if uv != 0 && upv != 0 && ups = 3 then written else s3
    let assertFlag := if (acc != 0 && arg >= 4) ||
        (upd != 0 && uvalid != 0 && uset >= 4) then 1 else 0
    let oobFlag := if (av != 0 && ap >= 4) ||
        (uv != 0 && upv != 0 && ups >= 4) then 1 else 0
    let slotFlag := if (acc != 0 && av != 0 && ac != 0) ||
        (upd != 0 && uv != 0 && uc != 0) then 1 else 0
    ([w0, w1, w2, w3, captured,
      if acc != 0 then 1 else 0, 0, if acc != 0 then arg else ap,
      if upd != 0 then 1 else 0, 0,
      if upd != 0 then (if uvalid != 0 then 1 else 0) else upv,
      if upd != 0 then (if uhit != 0 then 1 else 0) else uph,
      if upd != 0 then uset else ups,
      if upd != 0 then uway else upw],
     [if csC != 0 then captured else 0,
      if wayC != 0 then plruWay4 captured else 0],
     [assertFlag, oobFlag, slotFlag], true)
  | _, _ => ([], [], [], false)
def SeqPlruCL_commitBody : ActionBody where
  name := "SeqPlruCL.commit"
  reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  writes := [0, 1, 2, 3, 4, 5, 6, 8, 9]
  runReads := (fun reads =>
    let captured := if reads[5]! != 0 then (if reads[7]! = 0 then reads[0]! else if reads[7]! = 1 then reads[1]! else if reads[7]! = 2 then reads[2]! else if reads[7]! = 3 then reads[3]! else 0) else reads[4]!
    let touch := if reads[11]! != 0 then reads[13]! else plruWay4 reads[4]!
    let written := plruNext4 reads[4]! touch
    [if reads[8]! != 0 && reads[10]! != 0 && reads[12]! = 0 then written else reads[0]!, if reads[8]! != 0 && reads[10]! != 0 && reads[12]! = 1 then written else reads[1]!, if reads[8]! != 0 && reads[10]! != 0 && reads[12]! = 2 then written else reads[2]!, if reads[8]! != 0 && reads[10]! != 0 && reads[12]! = 3 then written else reads[3]!, captured, if reads[6]! != 0 then 0 else reads[5]! % 2, 0, if reads[9]! != 0 then 0 else reads[8]! % 2, 0])
def SeqPlruCL_actionBodies : List ActionBody := [
  { name := "testbench(SeqPlruCL.access)",
    reads := [7, 14, 15],
    writes := [5, 6, 7],
    runReads := (fun reads => [reads[1]! % 2, 0, if reads[1]! != 0 then reads[2]! else reads[0]!]) },
  { name := "testbench(SeqPlruCL.update)",
    reads := [10, 11, 12, 13, 17, 18, 19, 20, 21],
    writes := [8, 9, 10, 11, 12, 13],
    runReads := (fun reads => [reads[4]! % 2, 0, if reads[4]! != 0 then reads[5]! % 2 else reads[0]!, if reads[4]! != 0 then reads[6]! % 2 else reads[1]!, if reads[4]! != 0 then reads[7]! else reads[2]!, if reads[4]! != 0 then reads[8]! else reads[3]!]) },
  { name := "testbench(SeqPlruCL.way)",
    reads := [4, 22],
    writes := [24],
    runReads := (fun reads => [if reads[1]! != 0 then plruWay4 reads[0]! else 0]) },
  { name := "testbench(SeqPlruCL.current_state)",
    reads := [4, 16],
    writes := [23],
    runReads := (fun reads => [if reads[1]! != 0 then reads[0]! else 0]) },
]
def SeqPlruCL_summaries : List (String × Summary) :=
  SeqPlruCL_actionBodies.map fun b => (b.name, b.summary)
def SeqPlruCL_edgeComplete : Bool :=
  edgeCompleteBool SeqPlruCL_actionBodies SeqPlruCL_edges
theorem SeqPlruCL_edgeComplete_true : SeqPlruCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem SeqPlruCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (SeqPlruCL_actionBodies.map ActionBody.toAction) SeqPlruCL_edges o₁)
    (h₂ : isLinearExtension (SeqPlruCL_actionBodies.map ActionBody.toAction) SeqPlruCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match SeqPlruCL_commitBody.toAction.run s with | .ok s' => execSchedule (SeqPlruCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match SeqPlruCL_commitBody.toAction.run s with | .ok s' => execSchedule (SeqPlruCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant SeqPlruCL_commitBody SeqPlruCL_actionBodies SeqPlruCL_edges SeqPlruCL_edgeComplete_true h₁ h₂ s
def comp_SeqPlruCL : CorpusComp where
  name := "SeqPlruCL"
  init := SeqPlruCL_init
  step := SeqPlruCL_step
  stateNames := ["state[0]", "state[1]", "state[2]", "state[3]", "cur_state", "access_req.valid", "access_req.consumed", "access_req.payload", "update_req.valid", "update_req.consumed", "update_req.payload.valid", "update_req.payload.hit", "update_req.payload.set", "update_req.payload.way"]
  inputNames := ["access_called", "access_arg0", "current_state_called", "update_called", "update_arg0.valid", "update_arg0.hit", "update_arg0.set", "update_arg0.way", "way_called"]
  outputNames := ["current_state_ret", "way_ret"]
  obligationNames := ["assert", "oob", "slot-lifecycle"]
  leaves := SeqPlruCL_leaves
  summaries := SeqPlruCL_summaries
  actions := SeqPlruCL_actions
  edges := SeqPlruCL_edges
  order := SeqPlruCL_order
  commitBody := SeqPlruCL_commitBody
  actionBodies := SeqPlruCL_actionBodies
  extSize := 25
  scheduleTabled := none

end RatchetFormalLean.Corpus
