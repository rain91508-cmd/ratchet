import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl

/-! ## SetAssocLruCL: state=21 inputs=19 step=16850 schedule=["testbench(SetAssocLruCL.access)", "testbench(SetAssocLruCL.access_lane[0])", "testbench(SetAssocLruCL.access_lane[1])", "testbench(SetAssocLruCL.access_lane[2])", "testbench(SetAssocLruCL.state_read)", "testbench(SetAssocLruCL.way)"] -/
def SetAssocLruCL_leaves : List Leaf := [
  ⟨0, "state[0]", .state, none⟩,
  ⟨1, "state[1]", .state, none⟩,
  ⟨2, "access_req.valid", .pendingSlot, none⟩,
  ⟨3, "access_req.consumed", .pendingSlot, none⟩,
  ⟨4, "access_req.payload.set", .state, none⟩,
  ⟨5, "access_req.payload.touch_way", .state, none⟩,
  ⟨6, "lane_req[0].valid", .pendingSlot, none⟩,
  ⟨7, "lane_req[0].consumed", .pendingSlot, none⟩,
  ⟨8, "lane_req[0].payload.is_some", .state, none⟩,
  ⟨9, "lane_req[0].payload.value.set", .state, none⟩,
  ⟨10, "lane_req[0].payload.value.touch_way", .state, none⟩,
  ⟨11, "lane_req[1].valid", .pendingSlot, none⟩,
  ⟨12, "lane_req[1].consumed", .pendingSlot, none⟩,
  ⟨13, "lane_req[1].payload.is_some", .state, none⟩,
  ⟨14, "lane_req[1].payload.value.set", .state, none⟩,
  ⟨15, "lane_req[1].payload.value.touch_way", .state, none⟩,
  ⟨16, "lane_req[2].valid", .pendingSlot, none⟩,
  ⟨17, "lane_req[2].consumed", .pendingSlot, none⟩,
  ⟨18, "lane_req[2].payload.is_some", .state, none⟩,
  ⟨19, "lane_req[2].payload.value.set", .state, none⟩,
  ⟨20, "lane_req[2].payload.value.touch_way", .state, none⟩,
]
def SetAssocLruCL_summaries : List (String × Summary) := [
  ("access", { reads := [(3, .stateRead), (4, .stateRead), (5, .stateRead), (2, .stateRead), (7, .stateRead), (8, .stateRead), (9, .stateRead), (10, .stateRead), (6, .stateRead), (12, .stateRead), (13, .stateRead), (14, .stateRead), (15, .stateRead), (11, .stateRead), (17, .stateRead), (18, .stateRead), (19, .stateRead), (20, .stateRead), (16, .stateRead), (0, .stateRead), (1, .stateRead)], writes := [(3, .setWrite), (4, .setWrite), (5, .setWrite), (2, .setWrite), (7, .setWrite), (8, .setWrite), (9, .setWrite), (10, .setWrite), (6, .setWrite), (12, .setWrite), (13, .setWrite), (14, .setWrite), (15, .setWrite), (11, .setWrite), (17, .setWrite), (18, .setWrite), (19, .setWrite), (20, .setWrite), (16, .setWrite), (0, .setWrite), (1, .setWrite)] }),
  ("access_lane", { reads := [(3, .stateRead), (4, .stateRead), (5, .stateRead), (2, .stateRead), (7, .stateRead), (8, .stateRead), (9, .stateRead), (10, .stateRead), (6, .stateRead), (12, .stateRead), (13, .stateRead), (14, .stateRead), (15, .stateRead), (11, .stateRead), (17, .stateRead), (18, .stateRead), (19, .stateRead), (20, .stateRead), (16, .stateRead), (0, .stateRead), (1, .stateRead)], writes := [(3, .setWrite), (4, .setWrite), (5, .setWrite), (2, .setWrite), (7, .setWrite), (8, .setWrite), (9, .setWrite), (10, .setWrite), (6, .setWrite), (12, .setWrite), (13, .setWrite), (14, .setWrite), (15, .setWrite), (11, .setWrite), (17, .setWrite), (18, .setWrite), (19, .setWrite), (20, .setWrite), (16, .setWrite), (0, .setWrite), (1, .setWrite)] }),
  ("access_lane", { reads := [(3, .stateRead), (4, .stateRead), (5, .stateRead), (2, .stateRead), (7, .stateRead), (8, .stateRead), (9, .stateRead), (10, .stateRead), (6, .stateRead), (12, .stateRead), (13, .stateRead), (14, .stateRead), (15, .stateRead), (11, .stateRead), (17, .stateRead), (18, .stateRead), (19, .stateRead), (20, .stateRead), (16, .stateRead), (0, .stateRead), (1, .stateRead)], writes := [(3, .setWrite), (4, .setWrite), (5, .setWrite), (2, .setWrite), (7, .setWrite), (8, .setWrite), (9, .setWrite), (10, .setWrite), (6, .setWrite), (12, .setWrite), (13, .setWrite), (14, .setWrite), (15, .setWrite), (11, .setWrite), (17, .setWrite), (18, .setWrite), (19, .setWrite), (20, .setWrite), (16, .setWrite), (0, .setWrite), (1, .setWrite)] }),
  ("access_lane", { reads := [(3, .stateRead), (4, .stateRead), (5, .stateRead), (2, .stateRead), (7, .stateRead), (8, .stateRead), (9, .stateRead), (10, .stateRead), (6, .stateRead), (12, .stateRead), (13, .stateRead), (14, .stateRead), (15, .stateRead), (11, .stateRead), (17, .stateRead), (18, .stateRead), (19, .stateRead), (20, .stateRead), (16, .stateRead), (0, .stateRead), (1, .stateRead)], writes := [(3, .setWrite), (4, .setWrite), (5, .setWrite), (2, .setWrite), (7, .setWrite), (8, .setWrite), (9, .setWrite), (10, .setWrite), (6, .setWrite), (12, .setWrite), (13, .setWrite), (14, .setWrite), (15, .setWrite), (11, .setWrite), (17, .setWrite), (18, .setWrite), (19, .setWrite), (20, .setWrite), (16, .setWrite), (0, .setWrite), (1, .setWrite)] }),
  ("state_read", { reads := [(3, .stateRead), (4, .stateRead), (5, .stateRead), (2, .stateRead), (7, .stateRead), (8, .stateRead), (9, .stateRead), (10, .stateRead), (6, .stateRead), (12, .stateRead), (13, .stateRead), (14, .stateRead), (15, .stateRead), (11, .stateRead), (17, .stateRead), (18, .stateRead), (19, .stateRead), (20, .stateRead), (16, .stateRead), (0, .stateRead), (1, .stateRead)], writes := [(3, .setWrite), (4, .setWrite), (5, .setWrite), (2, .setWrite), (7, .setWrite), (8, .setWrite), (9, .setWrite), (10, .setWrite), (6, .setWrite), (12, .setWrite), (13, .setWrite), (14, .setWrite), (15, .setWrite), (11, .setWrite), (17, .setWrite), (18, .setWrite), (19, .setWrite), (20, .setWrite), (16, .setWrite), (0, .setWrite), (1, .setWrite)] }),
  ("way", { reads := [(3, .stateRead), (4, .stateRead), (5, .stateRead), (2, .stateRead), (7, .stateRead), (8, .stateRead), (9, .stateRead), (10, .stateRead), (6, .stateRead), (12, .stateRead), (13, .stateRead), (14, .stateRead), (15, .stateRead), (11, .stateRead), (17, .stateRead), (18, .stateRead), (19, .stateRead), (20, .stateRead), (16, .stateRead), (0, .stateRead), (1, .stateRead)], writes := [(3, .setWrite), (4, .setWrite), (5, .setWrite), (2, .setWrite), (7, .setWrite), (8, .setWrite), (9, .setWrite), (10, .setWrite), (6, .setWrite), (12, .setWrite), (13, .setWrite), (14, .setWrite), (15, .setWrite), (11, .setWrite), (17, .setWrite), (18, .setWrite), (19, .setWrite), (20, .setWrite), (16, .setWrite), (0, .setWrite), (1, .setWrite)] }),
]
def SetAssocLruCL_actions : List String := ["testbench(SetAssocLruCL.access)", "testbench(SetAssocLruCL.access_lane[0])", "testbench(SetAssocLruCL.access_lane[1])", "testbench(SetAssocLruCL.access_lane[2])", "testbench(SetAssocLruCL.way)", "testbench(SetAssocLruCL.state_read)"]
def SetAssocLruCL_edges : List Edge := []
def SetAssocLruCL_order : List Nat := [0, 1, 2, 3, 5, 4]
def SetAssocLruCL_init : List Nat := [0, 0, (if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0]
private def bitAt (s i : Nat) : Nat := (s / 2 ^ i) % 2
private def setBit (s i : Nat) (v : Bool) : Nat :=
  if v then Nat.lor s (2 ^ i) else s - Nat.land s (2 ^ i)
private def pairBit (i j : Nat) : Nat :=
  match i, j with
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2
  | 1, 2 => 3 | 1, 3 => 4 | 2, 3 => 5
  | _, _ => 0
private def lruWay4 (s : Nat) : Nat :=
  (List.range 4).foldl (fun acc i =>
    let isLru := (List.range 4).all fun j =>
      if j > i then bitAt s (pairBit i j) = 1
      else if j < i then bitAt s (pairBit j i) = 0
      else true
    if isLru then Nat.lor acc i else acc) 0
private def lruNext4 (s touch : Nat) : Nat :=
  let t := touch % 4
  (List.range 4).foldl (fun r j =>
    if j > t then setBit r (pairBit t j) false
    else if j < t then setBit r (pairBit j t) true
    else r) (s % 64)
def SetAssocLruCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  match state, inputs with
  | [s0, s1, av, ac, aset, atouch,
     l0v, l0c, l0s, l0set, l0touch,
     l1v, l1c, l1s, l1set, l1touch,
     l2v, l2c, l2s, l2set, l2touch],
    [acc, asetI, atouchI,
     lc0, ls0, lset0, ltouch0,
     lc1, ls1, lset1, ltouch1,
     lc2, ls2, lset2, ltouch2,
     srcC, srArg, wayC, wayArg] =>
    let a0 := if av != 0 && aset = 0 then lruNext4 s0 atouch else s0
    let b0 := if l0v != 0 && l0s != 0 && l0set = 0 then lruNext4 a0 l0touch else a0
    let c0 := if l1v != 0 && l1s != 0 && l1set = 0 then lruNext4 b0 l1touch else b0
    let w0 := if l2v != 0 && l2s != 0 && l2set = 0 then lruNext4 c0 l2touch else c0
    let a1 := if av != 0 && aset = 1 then lruNext4 s1 atouch else s1
    let b1 := if l0v != 0 && l0s != 0 && l0set = 1 then lruNext4 a1 l0touch else a1
    let c1 := if l1v != 0 && l1s != 0 && l1set = 1 then lruNext4 b1 l1touch else b1
    let w1 := if l2v != 0 && l2s != 0 && l2set = 1 then lruNext4 c1 l2touch else c1
    let assertFlag := if (acc != 0 && asetI >= 2) ||
        (lc0 != 0 && ls0 != 0 && lset0 >= 2) ||
        (lc1 != 0 && ls1 != 0 && lset1 >= 2) ||
        (lc2 != 0 && ls2 != 0 && lset2 >= 2) ||
        (wayC != 0 && wayArg >= 2) ||
        (srcC != 0 && srArg >= 2) then 1 else 0
    let oobFlag := if (wayC != 0 && wayArg >= 2) ||
        (srcC != 0 && srArg >= 2) then 1 else 0
    let slotFlag := if (acc != 0 && av != 0 && ac != 0) ||
        (lc0 != 0 && l0v != 0 && l0c != 0) ||
        (lc1 != 0 && l1v != 0 && l1c != 0) ||
        (lc2 != 0 && l2v != 0 && l2c != 0) then 1 else 0
    ([w0, w1,
      if acc != 0 then 1 else 0, 0,
      if acc != 0 then asetI else aset,
      if acc != 0 then atouchI else atouch,
      if lc0 != 0 then 1 else 0, 0,
      if lc0 != 0 then (if ls0 != 0 then 1 else 0) else l0s,
      if lc0 != 0 then lset0 else l0set,
      if lc0 != 0 then ltouch0 else l0touch,
      if lc1 != 0 then 1 else 0, 0,
      if lc1 != 0 then (if ls1 != 0 then 1 else 0) else l1s,
      if lc1 != 0 then lset1 else l1set,
      if lc1 != 0 then ltouch1 else l1touch,
      if lc2 != 0 then 1 else 0, 0,
      if lc2 != 0 then (if ls2 != 0 then 1 else 0) else l2s,
      if lc2 != 0 then lset2 else l2set,
      if lc2 != 0 then ltouch2 else l2touch
     ],
     [if srcC != 0 then (if srArg = 0 then w0 else w1) else 0,
      if wayC != 0 then lruWay4 (if wayArg = 0 then w0 else w1) else 0],
     [assertFlag, 0, oobFlag, slotFlag], true)
  | _, _ => ([], [], [], false)
def comp_SetAssocLruCL : CorpusComp where
  name := "SetAssocLruCL"
  init := SetAssocLruCL_init
  step := SetAssocLruCL_step
  stateNames := ["state[0]", "state[1]", "access_req.valid", "access_req.consumed", "access_req.payload.set", "access_req.payload.touch_way", "lane_req[0].valid", "lane_req[0].consumed", "lane_req[0].payload.is_some", "lane_req[0].payload.value.set", "lane_req[0].payload.value.touch_way", "lane_req[1].valid", "lane_req[1].consumed", "lane_req[1].payload.is_some", "lane_req[1].payload.value.set", "lane_req[1].payload.value.touch_way", "lane_req[2].valid", "lane_req[2].consumed", "lane_req[2].payload.is_some", "lane_req[2].payload.value.set", "lane_req[2].payload.value.touch_way"]
  inputNames := ["access_called", "access_arg0.set", "access_arg0.touch_way", "access_lane_0_called", "access_lane_0_arg0.is_some", "access_lane_0_arg0.value.set", "access_lane_0_arg0.value.touch_way", "access_lane_1_called", "access_lane_1_arg0.is_some", "access_lane_1_arg0.value.set", "access_lane_1_arg0.value.touch_way", "access_lane_2_called", "access_lane_2_arg0.is_some", "access_lane_2_arg0.value.set", "access_lane_2_arg0.value.touch_way", "state_read_called", "state_read_arg0", "way_called", "way_arg0"]
  outputNames := ["state_read_ret", "way_ret"]
  obligationNames := ["assert", "div-zero", "oob", "slot-lifecycle"]
  leaves := SetAssocLruCL_leaves
  summaries := SetAssocLruCL_summaries
  actions := SetAssocLruCL_actions
  edges := SetAssocLruCL_edges
  order := SetAssocLruCL_order

end RatchetFormalLean.Corpus
