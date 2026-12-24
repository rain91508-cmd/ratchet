import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl

/-! ## PackCL: state=22 inputs=7 step=60 schedule=["testbench(PackCL.deq)", "testbench(PackCL.enq)", "testbench(PackCL.peek)"] -/
def PackCL_leaves : List Leaf := [
  ⟨0, "chunks[0].is_some", .state, none⟩,
  ⟨1, "chunks[0].value", .state, none⟩,
  ⟨2, "chunks[1].is_some", .state, none⟩,
  ⟨3, "chunks[1].value", .state, none⟩,
  ⟨4, "chunks[2].is_some", .state, none⟩,
  ⟨5, "chunks[2].value", .state, none⟩,
  ⟨6, "chunks[3].is_some", .state, none⟩,
  ⟨7, "chunks[3].value", .state, none⟩,
  ⟨8, "demux", .state, none⟩,
  ⟨9, "strobe", .state, none⟩,
  ⟨10, "first_state", .state, none⟩,
  ⟨11, "last_state", .state, none⟩,
  ⟨12, "param_state", .state, none⟩,
  ⟨13, "param_state.init", .state, none⟩,
  ⟨14, "in_req.valid", .pendingSlot, none⟩,
  ⟨15, "in_req.consumed", .pendingSlot, none⟩,
  ⟨16, "in_req.payload.first", .state, none⟩,
  ⟨17, "in_req.payload.last", .state, none⟩,
  ⟨18, "in_req.payload.payload", .state, none⟩,
  ⟨19, "in_req.payload.param", .state, none⟩,
  ⟨20, "taken.valid", .pendingSlot, none⟩,
  ⟨21, "taken.consumed", .pendingSlot, none⟩,
]
def PackCL_summaries : List (String × Summary) := [
  ("deq", { reads := [(0, .stateRead), (1, .stateRead), (2, .stateRead), (3, .stateRead), (4, .stateRead), (5, .stateRead), (6, .stateRead), (7, .stateRead), (8, .stateRead), (10, .stateRead), (15, .stateRead), (16, .stateRead), (17, .stateRead), (19, .stateRead), (18, .stateRead), (14, .stateRead), (11, .stateRead), (12, .stateRead), (13, .stateRead), (9, .stateRead), (21, .stateRead), (20, .stateRead)], writes := [(0, .setWrite), (1, .setWrite), (2, .setWrite), (3, .setWrite), (4, .setWrite), (5, .setWrite), (6, .setWrite), (7, .setWrite), (8, .setWrite), (10, .setWrite), (15, .setWrite), (16, .setWrite), (17, .setWrite), (19, .setWrite), (18, .setWrite), (14, .setWrite), (11, .setWrite), (12, .setWrite), (13, .setWrite), (9, .setWrite), (21, .setWrite), (20, .setWrite)] }),
  ("enq", { reads := [(0, .stateRead), (1, .stateRead), (2, .stateRead), (3, .stateRead), (4, .stateRead), (5, .stateRead), (6, .stateRead), (7, .stateRead), (8, .stateRead), (10, .stateRead), (15, .stateRead), (16, .stateRead), (17, .stateRead), (19, .stateRead), (18, .stateRead), (14, .stateRead), (11, .stateRead), (12, .stateRead), (13, .stateRead), (9, .stateRead), (21, .stateRead), (20, .stateRead)], writes := [(0, .setWrite), (1, .setWrite), (2, .setWrite), (3, .setWrite), (4, .setWrite), (5, .setWrite), (6, .setWrite), (7, .setWrite), (8, .setWrite), (10, .setWrite), (15, .setWrite), (16, .setWrite), (17, .setWrite), (19, .setWrite), (18, .setWrite), (14, .setWrite), (11, .setWrite), (12, .setWrite), (13, .setWrite), (9, .setWrite), (21, .setWrite), (20, .setWrite)] }),
  ("peek", { reads := [(0, .stateRead), (1, .stateRead), (2, .stateRead), (3, .stateRead), (4, .stateRead), (5, .stateRead), (6, .stateRead), (7, .stateRead), (8, .stateRead), (10, .stateRead), (15, .stateRead), (16, .stateRead), (17, .stateRead), (19, .stateRead), (18, .stateRead), (14, .stateRead), (11, .stateRead), (12, .stateRead), (13, .stateRead), (9, .stateRead), (21, .stateRead), (20, .stateRead)], writes := [(0, .setWrite), (1, .setWrite), (2, .setWrite), (3, .setWrite), (4, .setWrite), (5, .setWrite), (6, .setWrite), (7, .setWrite), (8, .setWrite), (10, .setWrite), (15, .setWrite), (16, .setWrite), (17, .setWrite), (19, .setWrite), (18, .setWrite), (14, .setWrite), (11, .setWrite), (12, .setWrite), (13, .setWrite), (9, .setWrite), (21, .setWrite), (20, .setWrite)] }),
]
def PackCL_actions : List String := ["testbench(PackCL.enq)", "testbench(PackCL.deq)", "testbench(PackCL.peek)"]
def PackCL_edges : List Edge := [(1, 0)]
def PackCL_order : List Nat := [1, 0, 2]
def PackCL_init : List Nat := [(if false then 1 else 0), 0, (if false then 1 else 0), 0, (if false then 1 else 0), 0, (if false then 1 else 0), 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), (if false then 1 else 0)]
private def PackCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def PackCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x29 := (env[20]! != 0)
  let x30 := (if x29 then true else (env[21]! != 0))
  let x31 := false
  let x32 := false
  let x33 := false
  let x34 := (if (env[14]! != 0) then true else (env[15]! != 0))
  let x35 := (env[16]! != 0)
  let x36 := (env[17]! != 0)
  let x37 := (env[19]! % 18446744073709551616)
  let x38 := (env[18]! % 18446744073709551616)
  let x39 := (if (env[14]! != 0) then true else x31)
  let x40 := (if (env[14]! != 0) then x35 else x32)
  let x41 := (if (env[14]! != 0) then x36 else x33)
  let x42 := (env[8]! % 4294967296)
  let x43 := ((env[14]! != 0) && (x42 == 0))
  let x44 := (if x43 then true else (env[0]! != 0))
  let x45 := (if x43 then x38 else (env[1]! % 18446744073709551616))
  let x46 := ((env[14]! != 0) && (x42 == 1))
  let x47 := (if x46 then true else (env[2]! != 0))
  let x48 := (if x46 then x38 else (env[3]! % 18446744073709551616))
  let x49 := ((env[14]! != 0) && (x42 == 2))
  let x50 := (if x49 then true else (env[4]! != 0))
  let x51 := (if x49 then x38 else (env[5]! % 18446744073709551616))
  let x52 := ((env[14]! != 0) && (x42 == 3))
  let x53 := (if x52 then true else (env[6]! != 0))
  let x54 := (if x52 then x38 else (env[7]! % 18446744073709551616))
  let x55 := (if (env[14]! != 0) then x37 else (env[12]! % 18446744073709551616))
  let x56 := (if (env[14]! != 0) then true else (env[13]! != 0))
  let x57 := ((env[8]! % 4294967296) == ((4 + 18446744073709551616 - 1) % 18446744073709551616))
  let x58 := (x57 || x36)
  let x59 := ((env[14]! != 0) && x58)
  let x60 := (if x59 then ((0 / 1) % 4294967296) else (env[8]! % 4294967296))
  let x61 := (if x59 then true else (env[9]! != 0))
  let x62 := (!x58)
  let x63 := (if ((env[14]! != 0) && x62) then ((x60 + 1) % 4294967296) else x60)
  let x64 := (if ((env[14]! != 0) && x62 && x29) then false else x61)
  let x65 := (if ((!(env[14]! != 0)) && x29) then false else x64)
  let x66 := (if x29 then (x39 && x40) else (env[10]! != 0))
  let x67 := (if x29 then (x39 && x41) else (env[11]! != 0))
  let x68 := (if ((!x29) && x39) then (x66 || x40) else x66)
  let x69 := (if ((!x29) && x39) then (x67 || x41) else x67)
  let x70 := (if x34 then false else (env[14]! != 0))
  let x71 := (if x34 then false else x34)
  let x72 := (if x30 then false else (env[20]! != 0))
  let x73 := (if x30 then false else x30)
  let x74 := x68
  let x75 := x69
  let x76 := x55
  let x77 := x44
  let x78 := x45
  let x79 := x47
  let x80 := x48
  let x81 := x50
  let x82 := x51
  let x83 := x53
  let x84 := x54
  let x85 := (if (env[22]! != 0) then true else x72)
  let x86 := (if (env[22]! != 0) then false else x73)
  let x87 := (env[24]! != 0)
  let x88 := (env[25]! != 0)
  let x89 := (env[27]! % 18446744073709551616)
  let x90 := (env[26]! % 18446744073709551616)
  let x91 := (if (env[23]! != 0) then true else x70)
  let x92 := (if (env[23]! != 0) then false else x71)
  env |>.push (if x29 then 1 else 0) |>.push (if x30 then 1 else 0) |>.push (if x31 then 1 else 0) |>.push (if x32 then 1 else 0) |>.push (if x33 then 1 else 0) |>.push (if x34 then 1 else 0) |>.push (if x35 then 1 else 0) |>.push (if x36 then 1 else 0) |>.push x37 |>.push x38 |>.push (if x39 then 1 else 0) |>.push (if x40 then 1 else 0) |>.push (if x41 then 1 else 0) |>.push x42 |>.push (if x43 then 1 else 0) |>.push (if x44 then 1 else 0) |>.push x45 |>.push (if x46 then 1 else 0) |>.push (if x47 then 1 else 0) |>.push x48 |>.push (if x49 then 1 else 0) |>.push (if x50 then 1 else 0) |>.push x51 |>.push (if x52 then 1 else 0) |>.push (if x53 then 1 else 0) |>.push x54 |>.push x55 |>.push (if x56 then 1 else 0) |>.push (if x57 then 1 else 0) |>.push (if x58 then 1 else 0) |>.push (if x59 then 1 else 0) |>.push x60 |>.push (if x61 then 1 else 0) |>.push (if x62 then 1 else 0) |>.push x63 |>.push (if x64 then 1 else 0) |>.push (if x65 then 1 else 0) |>.push (if x66 then 1 else 0) |>.push (if x67 then 1 else 0) |>.push (if x68 then 1 else 0) |>.push (if x69 then 1 else 0) |>.push (if x70 then 1 else 0) |>.push (if x71 then 1 else 0) |>.push (if x72 then 1 else 0) |>.push (if x73 then 1 else 0) |>.push (if x74 then 1 else 0) |>.push (if x75 then 1 else 0) |>.push x76 |>.push (if x77 then 1 else 0) |>.push x78 |>.push (if x79 then 1 else 0) |>.push x80 |>.push (if x81 then 1 else 0) |>.push x82 |>.push (if x83 then 1 else 0) |>.push x84 |>.push (if x85 then 1 else 0) |>.push (if x86 then 1 else 0) |>.push (if x87 then 1 else 0) |>.push (if x88 then 1 else 0) |>.push x89 |>.push x90 |>.push (if x91 then 1 else 0) |>.push (if x92 then 1 else 0)
private def PackCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x93 := (if (env[23]! != 0) then (env[87]! != 0) else (env[16]! != 0))
  let x94 := (if (env[23]! != 0) then (env[88]! != 0) else (env[17]! != 0))
  let x95 := (if (env[23]! != 0) then (env[89]! % 18446744073709551616) else (env[19]! % 18446744073709551616))
  let x96 := (if (env[23]! != 0) then (env[90]! % 18446744073709551616) else (env[18]! % 18446744073709551616))
  env |>.push (if x93 then 1 else 0) |>.push (if x94 then 1 else 0) |>.push x95 |>.push x96
def PackCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := PackCL_cse env
  let env := PackCL_chunk0 env cseEnv
  let env := PackCL_chunk1 env cseEnv
  ([(if (env[44]! != 0) then 1 else 0), (env[45]! % 18446744073709551616), (if (env[47]! != 0) then 1 else 0), (env[48]! % 18446744073709551616), (if (env[50]! != 0) then 1 else 0), (env[51]! % 18446744073709551616), (if (env[53]! != 0) then 1 else 0), (env[54]! % 18446744073709551616), (env[63]! % 4294967296), (if (env[65]! != 0) then 1 else 0), (if (env[68]! != 0) then 1 else 0), (if (env[69]! != 0) then 1 else 0), (env[55]! % 18446744073709551616), (if (env[56]! != 0) then 1 else 0), (if (env[91]! != 0) then 1 else 0), (if (env[92]! != 0) then 1 else 0), (if (env[93]! != 0) then 1 else 0), (if (env[94]! != 0) then 1 else 0), (env[96]! % 18446744073709551616), (env[95]! % 18446744073709551616), (if (env[85]! != 0) then 1 else 0), (if (env[86]! != 0) then 1 else 0)], [(if (if (env[22]! != 0) then (env[74]! != 0) else false) then 1 else 0), (if (if (env[22]! != 0) then (env[75]! != 0) else false) then 1 else 0), (if (if (env[22]! != 0) then (env[77]! != 0) else false) then 1 else 0), (if (env[22]! != 0) then (env[78]! % 18446744073709551616) else 0), (if (if (env[22]! != 0) then (env[79]! != 0) else false) then 1 else 0), (if (env[22]! != 0) then (env[80]! % 18446744073709551616) else 0), (if (if (env[22]! != 0) then (env[81]! != 0) else false) then 1 else 0), (if (env[22]! != 0) then (env[82]! % 18446744073709551616) else 0), (if (if (env[22]! != 0) then (env[83]! != 0) else false) then 1 else 0), (if (env[22]! != 0) then (env[84]! % 18446744073709551616) else 0), (if (env[22]! != 0) then (env[76]! % 18446744073709551616) else 0), (if (if (env[28]! != 0) then (env[68]! != 0) else false) then 1 else 0), (if (if (env[28]! != 0) then (env[69]! != 0) else false) then 1 else 0), (if (if (env[28]! != 0) then (env[44]! != 0) else false) then 1 else 0), (if (env[28]! != 0) then (env[45]! % 18446744073709551616) else 0), (if (if (env[28]! != 0) then (env[47]! != 0) else false) then 1 else 0), (if (env[28]! != 0) then (env[48]! % 18446744073709551616) else 0), (if (if (env[28]! != 0) then (env[50]! != 0) else false) then 1 else 0), (if (env[28]! != 0) then (env[51]! % 18446744073709551616) else 0), (if (if (env[28]! != 0) then (env[53]! != 0) else false) then 1 else 0), (if (env[28]! != 0) then (env[54]! % 18446744073709551616) else 0), (if (env[28]! != 0) then (env[55]! % 18446744073709551616) else 0)], [(if ((env[14]! != 0) && ((env[42]! % 18446744073709551616) >= 4)) then 1 else 0), (if ((env[14]! != 0) && (!(((env[8]! % 4294967296) == ((4 + 18446744073709551616 - 1) % 18446744073709551616)) || (env[36]! != 0))) && ((((env[60]! % 4294967296) + 1) % 4294967296) < (env[60]! % 4294967296))) then 1 else 0), (if (((env[22]! != 0) && (!(env[56]! != 0))) || ((env[28]! != 0) && (!(env[56]! != 0)))) then 1 else 0), (if (((env[29]! != 0) && ((!(env[20]! != 0)) || (env[21]! != 0))) || ((env[14]! != 0) && ((!(env[14]! != 0)) || (env[15]! != 0))) || ((env[22]! != 0) && (env[72]! != 0) && (!(env[73]! != 0))) || ((env[23]! != 0) && (env[70]! != 0) && (!(env[71]! != 0)))) then 1 else 0)], (((!(env[22]! != 0)) || ((env[65]! != 0) && (!(env[72]! != 0)) && ((!(env[72]! != 0)) || (env[73]! != 0)))) && ((!(env[23]! != 0)) || (((!(env[65]! != 0)) || (env[85]! != 0)) && ((!(env[70]! != 0)) || (env[71]! != 0)))) && ((!(env[28]! != 0)) || (env[65]! != 0))))
def comp_PackCL : CorpusComp where
  name := "PackCL"
  init := PackCL_init
  step := PackCL_step
  stateNames := ["chunks[0].is_some", "chunks[0].value", "chunks[1].is_some", "chunks[1].value", "chunks[2].is_some", "chunks[2].value", "chunks[3].is_some", "chunks[3].value", "demux", "strobe", "first_state", "last_state", "param_state", "param_state.init", "in_req.valid", "in_req.consumed", "in_req.payload.first", "in_req.payload.last", "in_req.payload.payload", "in_req.payload.param", "taken.valid", "taken.consumed"]
  inputNames := ["deq_called", "enq_called", "enq_arg0.first", "enq_arg0.last", "enq_arg0.payload", "enq_arg0.param", "peek_called"]
  outputNames := ["deq_ret.first", "deq_ret.last", "deq_ret.payload[0].is_some", "deq_ret.payload[0].value", "deq_ret.payload[1].is_some", "deq_ret.payload[1].value", "deq_ret.payload[2].is_some", "deq_ret.payload[2].value", "deq_ret.payload[3].is_some", "deq_ret.payload[3].value", "deq_ret.param", "peek_ret.first", "peek_ret.last", "peek_ret.payload[0].is_some", "peek_ret.payload[0].value", "peek_ret.payload[1].is_some", "peek_ret.payload[1].value", "peek_ret.payload[2].is_some", "peek_ret.payload[2].value", "peek_ret.payload[3].is_some", "peek_ret.payload[3].value", "peek_ret.param"]
  obligationNames := ["oob", "overflow", "poison", "slot-lifecycle"]
  leaves := PackCL_leaves
  summaries := PackCL_summaries
  actions := PackCL_actions
  edges := PackCL_edges
  order := PackCL_order

end RatchetFormalLean.Corpus
