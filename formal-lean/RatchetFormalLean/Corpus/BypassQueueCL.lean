import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl

/-! ## BypassQueueCL: state=19 inputs=4 step=32 schedule=["testbench(BypassQueueCL.enq)", "testbench(BypassQueueCL.deq)", "testbench(BypassQueueCL.peek)"] -/
def BypassQueueCL_leaves : List Leaf := [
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
  ⟨18, "hist", .ghost, none⟩,
]
def BypassQueueCL_summaries : List (String × Summary) := [
  ("enq", { reads := [(17, .stateRead), (16, .stateRead), (10, .stateRead), (4, .stateRead), (5, .stateRead), (6, .stateRead), (7, .stateRead), (0, .stateRead), (1, .stateRead), (2, .stateRead), (3, .stateRead), (8, .stateRead), (18, .stateRead), (15, .stateRead), (14, .stateRead), (12, .stateRead), (13, .stateRead), (11, .stateRead), (9, .stateRead)], writes := [(17, .setWrite), (16, .setWrite), (10, .setWrite), (4, .setWrite), (5, .setWrite), (6, .setWrite), (7, .setWrite), (0, .setWrite), (1, .setWrite), (2, .setWrite), (3, .setWrite), (8, .setWrite), (18, .setWrite), (15, .setWrite), (14, .setWrite), (12, .setWrite), (13, .setWrite), (11, .setWrite), (9, .setWrite)] }),
  ("deq", { reads := [(17, .stateRead), (16, .stateRead), (10, .stateRead), (4, .stateRead), (5, .stateRead), (6, .stateRead), (7, .stateRead), (0, .stateRead), (1, .stateRead), (2, .stateRead), (3, .stateRead), (8, .stateRead), (18, .stateRead), (15, .stateRead), (14, .stateRead), (12, .stateRead), (13, .stateRead), (11, .stateRead), (9, .stateRead)], writes := [(17, .setWrite), (16, .setWrite), (10, .setWrite), (4, .setWrite), (5, .setWrite), (6, .setWrite), (7, .setWrite), (0, .setWrite), (1, .setWrite), (2, .setWrite), (3, .setWrite), (8, .setWrite), (18, .setWrite), (15, .setWrite), (14, .setWrite), (12, .setWrite), (13, .setWrite), (11, .setWrite), (9, .setWrite)] }),
  ("peek", { reads := [(17, .stateRead), (16, .stateRead), (10, .stateRead), (4, .stateRead), (5, .stateRead), (6, .stateRead), (7, .stateRead), (0, .stateRead), (1, .stateRead), (2, .stateRead), (3, .stateRead), (8, .stateRead), (18, .stateRead), (15, .stateRead), (14, .stateRead), (12, .stateRead), (13, .stateRead), (11, .stateRead), (9, .stateRead)], writes := [(17, .setWrite), (16, .setWrite), (10, .setWrite), (4, .setWrite), (5, .setWrite), (6, .setWrite), (7, .setWrite), (0, .setWrite), (1, .setWrite), (2, .setWrite), (3, .setWrite), (8, .setWrite), (18, .setWrite), (15, .setWrite), (14, .setWrite), (12, .setWrite), (13, .setWrite), (11, .setWrite), (9, .setWrite)] }),
]
def BypassQueueCL_actions : List String := ["testbench(BypassQueueCL.enq)", "testbench(BypassQueueCL.deq)", "testbench(BypassQueueCL.peek)"]
def BypassQueueCL_edges : List Edge := [(0, 1), (0, 2), (1, 2)]
def BypassQueueCL_order : List Nat := [0, 1, 2]
def BypassQueueCL_init : List Nat := [0, 0, 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0]
private def BypassQueueCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def BypassQueueCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x23 := (if (env[14]! != 0) then true else (env[15]! != 0))
  let x24 := (if (env[14]! != 0) then (if ((4 / 1) % 4294967296) = 0 then (((env[8]! % 4294967296) + 1) % 4294967296) else (((env[8]! % 4294967296) + 1) % 4294967296) % ((4 / 1) % 4294967296)) else (env[8]! % 4294967296))
  let x25 := (if (env[14]! != 0) then (((env[10]! % 4294967296) + 4294967296 - 1) % 4294967296) else (env[10]! % 4294967296))
  let x26 := (if (env[11]! != 0) then true else (env[12]! != 0))
  let x27 := (env[13]! % 18446744073709551616)
  let x28 := (if ((env[11]! != 0) && (env[16]! != 0)) then true else (env[17]! != 0))
  let x29 := ((env[11]! != 0) && (!(env[16]! != 0)) && ((env[9]! % 4294967296) == 0))
  let x30 := (if x29 then x27 else (env[0]! % 18446744073709551616))
  let x31 := (if x29 then true else (env[4]! != 0))
  let x32 := ((env[11]! != 0) && (!(env[16]! != 0)) && ((env[9]! % 4294967296) == 1))
  let x33 := (if x32 then x27 else (env[1]! % 18446744073709551616))
  let x34 := (if x32 then true else (env[5]! != 0))
  let x35 := ((env[11]! != 0) && (!(env[16]! != 0)) && ((env[9]! % 4294967296) == 2))
  let x36 := (if x35 then x27 else (env[2]! % 18446744073709551616))
  let x37 := (if x35 then true else (env[6]! != 0))
  let x38 := ((env[11]! != 0) && (!(env[16]! != 0)) && ((env[9]! % 4294967296) == 3))
  let x39 := (if x38 then x27 else (env[3]! % 18446744073709551616))
  let x40 := (if x38 then true else (env[7]! != 0))
  let x41 := (if ((env[11]! != 0) && (!(env[16]! != 0))) then (if ((4 / 1) % 4294967296) = 0 then (((env[9]! % 4294967296) + 1) % 4294967296) else (((env[9]! % 4294967296) + 1) % 4294967296) % ((4 / 1) % 4294967296)) else (env[9]! % 4294967296))
  let x42 := (if ((env[11]! != 0) && (!(env[16]! != 0))) then ((x25 + 1) % 4294967296) else x25)
  let x43 := (if x26 then false else (env[11]! != 0))
  let x44 := (if x26 then false else x26)
  let x45 := (if x23 then false else (env[14]! != 0))
  let x46 := (if x23 then false else x23)
  let x47 := (if x28 then false else (env[16]! != 0))
  let x48 := (if x28 then false else x28)
  let x49 := (env[20]! % 18446744073709551616)
  let x50 := (if (env[19]! != 0) then true else x43)
  let x51 := (if (env[19]! != 0) then false else x44)
  let x52 := (if (env[19]! != 0) then x49 else (env[13]! % 18446744073709551616))
  let x53 := (if (env[19]! != 0) then (((env[18]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[18]! % 18446744073709551616))
  let x54 := (if (env[21]! != 0) then ((x53 + 18446744073709551616 - 1) % 18446744073709551616) else x53)
  let x55 := ((env[21]! != 0) && (x42 == 0))
  let x56 := (if x55 then true else x47)
  let x57 := (if x55 then false else x48)
  let x58 := ((env[21]! != 0) && (!(x42 == 0)))
  let x59 := (if x58 then true else x45)
  let x60 := (if x58 then false else x46)
  env |>.push (if x23 then 1 else 0) |>.push x24 |>.push x25 |>.push (if x26 then 1 else 0) |>.push x27 |>.push (if x28 then 1 else 0) |>.push (if x29 then 1 else 0) |>.push x30 |>.push (if x31 then 1 else 0) |>.push (if x32 then 1 else 0) |>.push x33 |>.push (if x34 then 1 else 0) |>.push (if x35 then 1 else 0) |>.push x36 |>.push (if x37 then 1 else 0) |>.push (if x38 then 1 else 0) |>.push x39 |>.push (if x40 then 1 else 0) |>.push x41 |>.push x42 |>.push (if x43 then 1 else 0) |>.push (if x44 then 1 else 0) |>.push (if x45 then 1 else 0) |>.push (if x46 then 1 else 0) |>.push (if x47 then 1 else 0) |>.push (if x48 then 1 else 0) |>.push x49 |>.push (if x50 then 1 else 0) |>.push (if x51 then 1 else 0) |>.push x52 |>.push x53 |>.push x54 |>.push (if x55 then 1 else 0) |>.push (if x56 then 1 else 0) |>.push (if x57 then 1 else 0) |>.push (if x58 then 1 else 0) |>.push (if x59 then 1 else 0) |>.push (if x60 then 1 else 0)
def BypassQueueCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := BypassQueueCL_cse env
  let env := BypassQueueCL_chunk0 env cseEnv
  let cse0 := (if ((env[24]! % 4294967296) == 2) then (env[36]! % 18446744073709551616) else (env[39]! % 18446744073709551616))
  let cse1 := (if ((env[24]! % 4294967296) == 2) then (env[37]! != 0) else (env[40]! != 0))
  let cse2 := (if ((env[24]! % 4294967296) == 1) then (env[34]! != 0) else cse1)
  let cse3 := (if ((env[24]! % 4294967296) == 1) then (env[33]! % 18446744073709551616) else cse0)
  let cse4 := (if ((env[24]! % 4294967296) == 0) then (env[31]! != 0) else cse2)
  let cse5 := (if ((env[24]! % 4294967296) == 0) then (env[30]! % 18446744073709551616) else cse3)
  let cse6 := (!cse4)
  let cse7 := (if ((env[42]! % 4294967296) == 0) then (env[52]! % 18446744073709551616) else cse5)
  ([(env[30]! % 18446744073709551616), (env[33]! % 18446744073709551616), (env[36]! % 18446744073709551616), (env[39]! % 18446744073709551616), (if (env[31]! != 0) then 1 else 0), (if (env[34]! != 0) then 1 else 0), (if (env[37]! != 0) then 1 else 0), (if (env[40]! != 0) then 1 else 0), (env[24]! % 4294967296), (env[41]! % 4294967296), (env[42]! % 4294967296), (if (env[50]! != 0) then 1 else 0), (if (env[51]! != 0) then 1 else 0), (env[52]! % 18446744073709551616), (if (env[59]! != 0) then 1 else 0), (if (env[60]! != 0) then 1 else 0), (if (env[56]! != 0) then 1 else 0), (if (env[57]! != 0) then 1 else 0), (env[54]! % 18446744073709551616)], [(if (env[21]! != 0) then cse7 else 0), (if (env[22]! != 0) then cse7 else 0)], [(if (((env[14]! != 0) && (((4 / 1) % 4294967296) == 0)) || ((env[11]! != 0) && (!(env[16]! != 0)) && (((4 / 1) % 4294967296) == 0))) then 1 else 0), (if (((env[14]! != 0) && ((((env[8]! % 4294967296) + 1) % 4294967296) < (env[8]! % 4294967296))) || ((env[14]! != 0) && ((env[10]! % 4294967296) < 1)) || ((env[11]! != 0) && (!(env[16]! != 0)) && ((((env[9]! % 4294967296) + 1) % 4294967296) < (env[9]! % 4294967296))) || ((env[11]! != 0) && (!(env[16]! != 0)) && ((((env[25]! % 4294967296) + 1) % 4294967296) < (env[25]! % 4294967296))) || ((env[19]! != 0) && ((toSignedW 65 (((sextW 64 65 (env[18]! % 18446744073709551616)) + 1) % 36893488147419103232) < toSignedW 65 27670116110564327424) || (toSignedW 65 (((sextW 64 65 (env[18]! % 18446744073709551616)) + 1) % 36893488147419103232) > toSignedW 65 9223372036854775807))) || ((env[21]! != 0) && ((toSignedW 65 (((sextW 64 65 (env[53]! % 18446744073709551616)) + 36893488147419103232 - 1) % 36893488147419103232) < toSignedW 65 27670116110564327424) || (toSignedW 65 (((sextW 64 65 (env[53]! % 18446744073709551616)) + 36893488147419103232 - 1) % 36893488147419103232) > toSignedW 65 9223372036854775807)))) then 1 else 0), (if (((env[21]! != 0) && (!((env[42]! % 4294967296) == 0)) && cse6) || ((env[22]! != 0) && (!((env[42]! % 4294967296) == 0)) && cse6)) then 1 else 0), (if (((env[14]! != 0) && ((!(env[14]! != 0)) || (env[15]! != 0))) || ((env[11]! != 0) && ((!(env[11]! != 0)) || (env[12]! != 0))) || ((env[11]! != 0) && (env[16]! != 0) && ((!(env[16]! != 0)) || (env[17]! != 0))) || ((env[19]! != 0) && (env[43]! != 0) && (!(env[44]! != 0))) || ((env[21]! != 0) && ((env[42]! % 4294967296) == 0) && (env[47]! != 0) && (!(env[48]! != 0))) || ((env[21]! != 0) && ((env[42]! % 4294967296) == 0) && (!(env[50]! != 0))) || ((env[21]! != 0) && (!((env[42]! % 4294967296) == 0)) && (env[45]! != 0) && (!(env[46]! != 0))) || ((env[22]! != 0) && ((env[42]! % 4294967296) == 0) && (!(env[50]! != 0)))) then 1 else 0)], (((!(env[19]! != 0)) || (((env[42]! % 4294967296) < ((4 / 1) % 4294967296)) && ((!(env[43]! != 0)) || (env[44]! != 0)))) && ((!(env[21]! != 0)) || ((((env[42]! % 4294967296) > 0) || ((env[50]! != 0) && (!(env[47]! != 0)))) && ((!(env[47]! != 0)) || (env[48]! != 0)) && ((!(env[45]! != 0)) || (env[46]! != 0)))) && ((!(env[22]! != 0)) || ((env[42]! % 4294967296) > 0) || ((env[50]! != 0) && (!(env[56]! != 0))))))
def comp_BypassQueueCL : CorpusComp where
  name := "BypassQueueCL"
  init := BypassQueueCL_init
  step := BypassQueueCL_step
  stateNames := ["data[0]", "data[1]", "data[2]", "data[3]", "data.init[0]", "data.init[1]", "data.init[2]", "data.init[3]", "head", "tail", "count", "push_req.valid", "push_req.consumed", "push_req.payload", "pop_req.valid", "pop_req.consumed", "bypassed.valid", "bypassed.consumed", "hist"]
  inputNames := ["enq_called", "enq_arg0", "deq_called", "peek_called"]
  outputNames := ["deq_ret", "peek_ret"]
  obligationNames := ["div-zero", "overflow", "poison", "slot-lifecycle"]
  leaves := BypassQueueCL_leaves
  summaries := BypassQueueCL_summaries
  actions := BypassQueueCL_actions
  edges := BypassQueueCL_edges
  order := BypassQueueCL_order

end RatchetFormalLean.Corpus
