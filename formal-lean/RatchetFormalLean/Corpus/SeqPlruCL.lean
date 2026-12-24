import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl

/-! ## SeqPlruCL: state=14 inputs=9 step=6530 schedule=["testbench(SeqPlruCL.access)", "testbench(SeqPlruCL.current_state)", "testbench(SeqPlruCL.update)", "testbench(SeqPlruCL.way)"] -/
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
def SeqPlruCL_summaries : List (String × Summary) := [
  ("access", { reads := [(6, .stateRead), (7, .stateRead), (5, .stateRead), (4, .stateRead), (0, .stateRead), (1, .stateRead), (2, .stateRead), (3, .stateRead), (9, .stateRead), (11, .stateRead), (12, .stateRead), (10, .stateRead), (13, .stateRead), (8, .stateRead)], writes := [(6, .setWrite), (7, .setWrite), (5, .setWrite), (4, .setWrite), (0, .setWrite), (1, .setWrite), (2, .setWrite), (3, .setWrite), (9, .setWrite), (11, .setWrite), (12, .setWrite), (10, .setWrite), (13, .setWrite), (8, .setWrite)] }),
  ("current_state", { reads := [(6, .stateRead), (7, .stateRead), (5, .stateRead), (4, .stateRead), (0, .stateRead), (1, .stateRead), (2, .stateRead), (3, .stateRead), (9, .stateRead), (11, .stateRead), (12, .stateRead), (10, .stateRead), (13, .stateRead), (8, .stateRead)], writes := [(6, .setWrite), (7, .setWrite), (5, .setWrite), (4, .setWrite), (0, .setWrite), (1, .setWrite), (2, .setWrite), (3, .setWrite), (9, .setWrite), (11, .setWrite), (12, .setWrite), (10, .setWrite), (13, .setWrite), (8, .setWrite)] }),
  ("update", { reads := [(6, .stateRead), (7, .stateRead), (5, .stateRead), (4, .stateRead), (0, .stateRead), (1, .stateRead), (2, .stateRead), (3, .stateRead), (9, .stateRead), (11, .stateRead), (12, .stateRead), (10, .stateRead), (13, .stateRead), (8, .stateRead)], writes := [(6, .setWrite), (7, .setWrite), (5, .setWrite), (4, .setWrite), (0, .setWrite), (1, .setWrite), (2, .setWrite), (3, .setWrite), (9, .setWrite), (11, .setWrite), (12, .setWrite), (10, .setWrite), (13, .setWrite), (8, .setWrite)] }),
  ("way", { reads := [(6, .stateRead), (7, .stateRead), (5, .stateRead), (4, .stateRead), (0, .stateRead), (1, .stateRead), (2, .stateRead), (3, .stateRead), (9, .stateRead), (11, .stateRead), (12, .stateRead), (10, .stateRead), (13, .stateRead), (8, .stateRead)], writes := [(6, .setWrite), (7, .setWrite), (5, .setWrite), (4, .setWrite), (0, .setWrite), (1, .setWrite), (2, .setWrite), (3, .setWrite), (9, .setWrite), (11, .setWrite), (12, .setWrite), (10, .setWrite), (13, .setWrite), (8, .setWrite)] }),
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

end RatchetFormalLean.Corpus
