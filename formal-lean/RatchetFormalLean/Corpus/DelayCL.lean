import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl

/-! ## DelayCL: state=14 inputs=4 step=40 schedule=["testbench(DelayCL.deq)", "testbench(DelayCL.peek)", "DelayCL.advance", "testbench(DelayCL.enq)"] -/
def DelayCL_leaves : List Leaf := [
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
def DelayCL_summaries : List (String × Summary) := [
  ("deq", { reads := [(1, .stateRead), (2, .stateRead), (0, .stateRead), (4, .stateRead), (5, .stateRead), (3, .stateRead), (7, .stateRead), (8, .stateRead), (6, .stateRead), (10, .stateRead), (11, .stateRead), (9, .stateRead), (13, .stateRead), (12, .stateRead)], writes := [(1, .setWrite), (2, .setWrite), (0, .setWrite), (4, .setWrite), (5, .setWrite), (3, .setWrite), (7, .setWrite), (8, .setWrite), (6, .setWrite), (10, .setWrite), (11, .setWrite), (9, .setWrite), (13, .setWrite), (12, .setWrite)] }),
  ("peek", { reads := [(1, .stateRead), (2, .stateRead), (0, .stateRead), (4, .stateRead), (5, .stateRead), (3, .stateRead), (7, .stateRead), (8, .stateRead), (6, .stateRead), (10, .stateRead), (11, .stateRead), (9, .stateRead), (13, .stateRead), (12, .stateRead)], writes := [(1, .setWrite), (2, .setWrite), (0, .setWrite), (4, .setWrite), (5, .setWrite), (3, .setWrite), (7, .setWrite), (8, .setWrite), (6, .setWrite), (10, .setWrite), (11, .setWrite), (9, .setWrite), (13, .setWrite), (12, .setWrite)] }),
  ("enq", { reads := [(1, .stateRead), (2, .stateRead), (0, .stateRead), (4, .stateRead), (5, .stateRead), (3, .stateRead), (7, .stateRead), (8, .stateRead), (6, .stateRead), (10, .stateRead), (11, .stateRead), (9, .stateRead), (13, .stateRead), (12, .stateRead)], writes := [(1, .setWrite), (2, .setWrite), (0, .setWrite), (4, .setWrite), (5, .setWrite), (3, .setWrite), (7, .setWrite), (8, .setWrite), (6, .setWrite), (10, .setWrite), (11, .setWrite), (9, .setWrite), (13, .setWrite), (12, .setWrite)] }),
]
def DelayCL_actions : List String := ["testbench(DelayCL.enq)", "testbench(DelayCL.deq)", "testbench(DelayCL.peek)", "DelayCL.advance"]
def DelayCL_edges : List Edge := [(1, 3), (2, 3), (3, 0)]
def DelayCL_order : List Nat := [1, 2, 3, 0]
def DelayCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0)]
private def DelayCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def DelayCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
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
  let x28 := (if (env[14]! != 0) then true else x26)
  let x29 := (if (env[14]! != 0) then false else x27)
  let x30 := (if x28 then true else x29)
  let x31 := (if x28 then true else x25)
  let x32 := ((4 + 18446744073709551616 - 2) % 18446744073709551616)
  let x33 := (((x32 + 18446744073709551616 - 1) % 18446744073709551616) == 0)
  let x34 := (((x32 + 18446744073709551616 - 1) % 18446744073709551616) == 1)
  let x35 := (if x34 then x22 else x24)
  let x36 := (if x34 then x23 else x31)
  let x37 := (if x33 then x21 else x36)
  let x38 := (if x33 then x20 else x35)
  let x39 := (!x37)
  let x40 := (if (x38 && x39 && ((!x24) || x31) && x33) then true else x21)
  let x41 := (if (x38 && x39 && ((!x24) || x31) && x34) then true else x23)
  let x42 := (if (x38 && x39 && ((!x24) || x31) && (((x32 + 18446744073709551616 - 1) % 18446744073709551616) == 2)) then true else x31)
  let x43 := (if x33 then (env[5]! % 18446744073709551616) else (if x34 then (env[8]! % 18446744073709551616) else (env[11]! % 18446744073709551616)))
  let x44 := (x38 && x39 && ((!x24) || x31))
  let x45 := (if x44 then true else x24)
  let x46 := (if x44 then false else x42)
  let x47 := (if x44 then x43 else (env[11]! % 18446744073709551616))
  let x48 := ((x32 + 18446744073709551616 - 1) % 18446744073709551616)
  let x49 := (((x48 + 18446744073709551616 - 1) % 18446744073709551616) == 1)
  let x50 := (((x48 + 18446744073709551616 - 1) % 18446744073709551616) == 0)
  let x51 := (if x49 then x41 else x46)
  let x52 := (if x49 then x22 else x45)
  let x53 := (if x50 then x20 else x52)
  let x54 := (if x50 then x40 else x51)
  let x55 := (!x54)
  let x56 := (if (x53 && x55 && ((!x22) || x41) && x50) then true else x40)
  let x57 := (if (x53 && x55 && ((!x22) || x41) && x49) then true else x41)
  let x58 := (if (x53 && x55 && ((!x22) || x41) && (((x48 + 18446744073709551616 - 1) % 18446744073709551616) == 2)) then true else x46)
  let x59 := (x53 && x55 && ((!x22) || x41))
  let x60 := (if x59 then (if x50 then (env[5]! % 18446744073709551616) else (if x49 then (env[8]! % 18446744073709551616) else x47)) else x43)
  let x61 := (if x59 then true else x22)
  let x62 := (if x59 then false else x57)
  let x63 := (if x59 then x60 else (env[8]! % 18446744073709551616))
  let x64 := ((x48 + 18446744073709551616 - 1) % 18446744073709551616)
  let x65 := (x18 && (!x19) && ((!x20) || x56))
  let x66 := (if x65 then true else x19)
  let x67 := (if x65 then (env[2]! % 18446744073709551616) else x60)
  let x68 := (if x65 then true else x20)
  let x69 := (if x65 then false else x56)
  let x70 := (if x65 then x67 else (env[5]! % 18446744073709551616))
  let x71 := (env[17]! % 18446744073709551616)
  let x72 := (if (env[16]! != 0) then true else x18)
  let x73 := (if (env[16]! != 0) then false else x66)
  let x74 := (if (env[16]! != 0) then x71 else (env[2]! % 18446744073709551616))
  env |>.push (if x18 then 1 else 0) |>.push (if x19 then 1 else 0) |>.push (if x20 then 1 else 0) |>.push (if x21 then 1 else 0) |>.push (if x22 then 1 else 0) |>.push (if x23 then 1 else 0) |>.push (if x24 then 1 else 0) |>.push (if x25 then 1 else 0) |>.push (if x26 then 1 else 0) |>.push (if x27 then 1 else 0) |>.push (if x28 then 1 else 0) |>.push (if x29 then 1 else 0) |>.push (if x30 then 1 else 0) |>.push (if x31 then 1 else 0) |>.push x32 |>.push (if x33 then 1 else 0) |>.push (if x34 then 1 else 0) |>.push (if x35 then 1 else 0) |>.push (if x36 then 1 else 0) |>.push (if x37 then 1 else 0) |>.push (if x38 then 1 else 0) |>.push (if x39 then 1 else 0) |>.push (if x40 then 1 else 0) |>.push (if x41 then 1 else 0) |>.push (if x42 then 1 else 0) |>.push x43 |>.push (if x44 then 1 else 0) |>.push (if x45 then 1 else 0) |>.push (if x46 then 1 else 0) |>.push x47 |>.push x48 |>.push (if x49 then 1 else 0) |>.push (if x50 then 1 else 0) |>.push (if x51 then 1 else 0) |>.push (if x52 then 1 else 0) |>.push (if x53 then 1 else 0) |>.push (if x54 then 1 else 0) |>.push (if x55 then 1 else 0) |>.push (if x56 then 1 else 0) |>.push (if x57 then 1 else 0) |>.push (if x58 then 1 else 0) |>.push (if x59 then 1 else 0) |>.push x60 |>.push (if x61 then 1 else 0) |>.push (if x62 then 1 else 0) |>.push x63 |>.push x64 |>.push (if x65 then 1 else 0) |>.push (if x66 then 1 else 0) |>.push x67 |>.push (if x68 then 1 else 0) |>.push (if x69 then 1 else 0) |>.push x70 |>.push x71 |>.push (if x72 then 1 else 0) |>.push (if x73 then 1 else 0) |>.push x74
def DelayCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := DelayCL_cse env
  let env := DelayCL_chunk0 env cseEnv
  let cse0 := ((((env[32]! % 18446744073709551616) + 18446744073709551616 - 1) % 18446744073709551616) >= 3)
  let cse1 := ((((env[48]! % 18446744073709551616) + 18446744073709551616 - 1) % 18446744073709551616) == 1)
  let cse2 := ((((env[48]! % 18446744073709551616) + 18446744073709551616 - 1) % 18446744073709551616) == 0)
  let cse3 := ((((env[48]! % 18446744073709551616) + 18446744073709551616 - 1) % 18446744073709551616) >= 3)
  let cse4 := ((((env[32]! % 18446744073709551616) + 18446744073709551616 - 1) % 18446744073709551616) == 0)
  let cse5 := ((((env[32]! % 18446744073709551616) + 18446744073709551616 - 1) % 18446744073709551616) == 1)
  let cse6 := (if cse5 then (env[22]! != 0) else (env[24]! != 0))
  let cse7 := (if cse1 then (env[41]! != 0) else (env[46]! != 0))
  let cse8 := (if cse1 then (env[22]! != 0) else (env[45]! != 0))
  let cse9 := (if cse5 then (env[23]! != 0) else (env[31]! != 0))
  let cse10 := (if cse4 then (env[21]! != 0) else cse9)
  let cse11 := (if cse2 then (env[20]! != 0) else cse8)
  let cse12 := (if cse2 then (env[40]! != 0) else cse7)
  let cse13 := (if cse4 then (env[20]! != 0) else cse6)
  let cse14 := (!cse12)
  let cse15 := (!cse10)
  ([(if (env[72]! != 0) then 1 else 0), (if (env[73]! != 0) then 1 else 0), (env[74]! % 18446744073709551616), (if (env[68]! != 0) then 1 else 0), (if (env[69]! != 0) then 1 else 0), (env[70]! % 18446744073709551616), (if (env[61]! != 0) then 1 else 0), (if (env[62]! != 0) then 1 else 0), (env[63]! % 18446744073709551616), (if (env[45]! != 0) then 1 else 0), (if (env[58]! != 0) then 1 else 0), (env[47]! % 18446744073709551616), (if (env[28]! != 0) then 1 else 0), (if (env[30]! != 0) then 1 else 0)], [(if (env[14]! != 0) then (env[11]! % 18446744073709551616) else 0), (if (env[15]! != 0) then (env[11]! % 18446744073709551616) else 0)], [(if ((2 >= 3) || (2 >= 3)) then 1 else 0), (if (((env[14]! != 0) && (2 >= 3)) || ((env[15]! != 0) && (2 >= 3)) || ((env[28]! != 0) && (2 >= 3)) || cse0 || (cse13 && cse0) || (cse13 && cse15 && (2 >= 3)) || (cse13 && cse15 && (!(!(env[24]! != 0))) && (2 >= 3)) || (cse13 && cse15 && ((!(env[24]! != 0)) || (env[31]! != 0)) && cse0) || (cse13 && cse15 && ((!(env[24]! != 0)) || (env[31]! != 0)) && (2 >= 3)) || cse3 || (cse11 && cse3) || (cse11 && cse14 && (1 >= 3)) || (cse11 && cse14 && (!(!(env[22]! != 0))) && (1 >= 3)) || (cse11 && cse14 && ((!(env[22]! != 0)) || (env[41]! != 0)) && cse3) || (cse11 && cse14 && ((!(env[22]! != 0)) || (env[41]! != 0)) && (1 >= 3)) || ((env[18]! != 0) && (!(env[19]! != 0)) && (0 >= 3)) || ((env[18]! != 0) && (!(env[19]! != 0)) && (!(!(env[20]! != 0))) && (0 >= 3)) || ((env[18]! != 0) && (!(env[19]! != 0)) && ((!(env[20]! != 0)) || (env[56]! != 0)) && (0 >= 3))) then 1 else 0), (if (((env[32]! % 18446744073709551616) < 1) || (cse13 && ((env[32]! % 18446744073709551616) < 1)) || (cse13 && cse15 && ((!(env[24]! != 0)) || (env[31]! != 0)) && ((env[32]! % 18446744073709551616) < 1)) || ((env[32]! % 18446744073709551616) < 1) || ((env[48]! % 18446744073709551616) < 1) || (cse11 && ((env[48]! % 18446744073709551616) < 1)) || (cse11 && cse14 && ((!(env[22]! != 0)) || (env[41]! != 0)) && ((env[48]! % 18446744073709551616) < 1)) || ((env[48]! % 18446744073709551616) < 1)) then 1 else 0), (if (((env[14]! != 0) && (env[26]! != 0) && (!(env[27]! != 0))) || ((env[14]! != 0) && (!(env[24]! != 0))) || ((env[15]! != 0) && (!(env[24]! != 0))) || ((env[28]! != 0) && ((!(env[28]! != 0)) || (env[29]! != 0))) || ((env[28]! != 0) && ((!(env[24]! != 0)) || (env[25]! != 0))) || (cse13 && cse15 && ((!(env[24]! != 0)) || (env[31]! != 0)) && ((!cse13) || cse10)) || (cse13 && cse15 && ((!(env[24]! != 0)) || (env[31]! != 0)) && (env[24]! != 0) && (!(env[42]! != 0))) || (cse11 && cse14 && ((!(env[22]! != 0)) || (env[41]! != 0)) && ((!cse11) || cse12)) || (cse11 && cse14 && ((!(env[22]! != 0)) || (env[41]! != 0)) && (env[22]! != 0) && (!(env[57]! != 0))) || ((env[18]! != 0) && (!(env[19]! != 0)) && ((!(env[20]! != 0)) || (env[56]! != 0)) && ((!(env[18]! != 0)) || (env[19]! != 0))) || ((env[18]! != 0) && (!(env[19]! != 0)) && ((!(env[20]! != 0)) || (env[56]! != 0)) && (env[20]! != 0) && (!(env[56]! != 0))) || ((env[16]! != 0) && (env[18]! != 0) && (!(env[66]! != 0)))) then 1 else 0)], (((!(env[14]! != 0)) || ((env[24]! != 0) && (!(env[26]! != 0)) && ((!(env[26]! != 0)) || (env[27]! != 0)))) && ((!(env[15]! != 0)) || (env[24]! != 0)) && ((!(env[16]! != 0)) || (!(env[18]! != 0)) || (env[66]! != 0))))
def comp_DelayCL : CorpusComp where
  name := "DelayCL"
  init := DelayCL_init
  step := DelayCL_step
  stateNames := ["push_req.valid", "push_req.consumed", "push_req.payload", "slots[0].valid", "slots[0].consumed", "slots[0].payload", "slots[1].valid", "slots[1].consumed", "slots[1].payload", "slots[2].valid", "slots[2].consumed", "slots[2].payload", "taken.valid", "taken.consumed"]
  inputNames := ["deq_called", "peek_called", "enq_called", "enq_arg0"]
  outputNames := ["deq_ret", "peek_ret"]
  obligationNames := ["guard-oob", "oob", "overflow", "slot-lifecycle"]
  leaves := DelayCL_leaves
  summaries := DelayCL_summaries
  actions := DelayCL_actions
  edges := DelayCL_edges
  order := DelayCL_order

end RatchetFormalLean.Corpus
