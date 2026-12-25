import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## ReorderQueueCamCL: state=23 inputs=7 step=105 schedule=["testbench(ReorderQueueCamCL.deq)", "testbench(ReorderQueueCamCL.enq)", "testbench(ReorderQueueCamCL.query)"] -/
def ReorderQueueCamCL_leaves : List Leaf := [
  ⟨0, "data[0]", .state, none⟩,
  ⟨1, "data[1]", .state, none⟩,
  ⟨2, "data[2]", .state, none⟩,
  ⟨3, "data[3]", .state, none⟩,
  ⟨4, "data.init[0]", .state, none⟩,
  ⟨5, "data.init[1]", .state, none⟩,
  ⟨6, "data.init[2]", .state, none⟩,
  ⟨7, "data.init[3]", .state, none⟩,
  ⟨8, "tags[0]", .state, none⟩,
  ⟨9, "tags[1]", .state, none⟩,
  ⟨10, "tags[2]", .state, none⟩,
  ⟨11, "tags[3]", .state, none⟩,
  ⟨12, "free[0]", .state, none⟩,
  ⟨13, "free[1]", .state, none⟩,
  ⟨14, "free[2]", .state, none⟩,
  ⟨15, "free[3]", .state, none⟩,
  ⟨16, "enq_req.valid", .pendingSlot, none⟩,
  ⟨17, "enq_req.consumed", .pendingSlot, none⟩,
  ⟨18, "enq_req.payload.tag", .state, none⟩,
  ⟨19, "enq_req.payload.data", .state, none⟩,
  ⟨20, "deq_req.valid", .pendingSlot, none⟩,
  ⟨21, "deq_req.consumed", .pendingSlot, none⟩,
  ⟨22, "deq_req.payload", .state, none⟩,
]
def ReorderQueueCamCL_actions : List String := ["testbench(ReorderQueueCamCL.enq)", "testbench(ReorderQueueCamCL.query)", "testbench(ReorderQueueCamCL.deq)"]
def ReorderQueueCamCL_edges : List Edge := []
def ReorderQueueCamCL_order : List Nat := [2, 0, 1]
def ReorderQueueCamCL_init : List Nat := [0, 0, 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, 0, 0, (if true then 1 else 0), (if true then 1 else 0), (if true then 1 else 0), (if true then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), (if false then 1 else 0), 0]
private def ReorderQueueCamCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def ReorderQueueCamCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x30 := 0
  let x31 := false
  let x32 := 4
  let x33 := ((x32 + 18446744073709551616 - 1) % 18446744073709551616)
  let x34 := (if (env[15]! != 0) then x33 else x30)
  let x35 := (if (env[15]! != 0) then true else x31)
  let x36 := ((x33 + 18446744073709551616 - 1) % 18446744073709551616)
  let x37 := (if (env[14]! != 0) then x36 else x34)
  let x38 := (if (env[14]! != 0) then true else x35)
  let x39 := ((x36 + 18446744073709551616 - 1) % 18446744073709551616)
  let x40 := (if (env[13]! != 0) then x39 else x37)
  let x41 := (if (env[13]! != 0) then true else x38)
  let x42 := ((x39 + 18446744073709551616 - 1) % 18446744073709551616)
  let x43 := (if (env[12]! != 0) then x42 else x40)
  let x44 := (if (env[12]! != 0) then true else x41)
  let x45 := 0
  let x46 := (env[22]! % 4294967296)
  let x47 := 4
  let x48 := (if (env[20]! != 0) then ((x47 + 18446744073709551616 - 1) % 18446744073709551616) else x47)
  let x49 := (if ((env[20]! != 0) && (!(env[15]! != 0)) && ((env[11]! % 4294967296) == x46)) then x48 else x45)
  let x50 := (if (env[20]! != 0) then ((x48 + 18446744073709551616 - 1) % 18446744073709551616) else x48)
  let x51 := (if ((env[20]! != 0) && (!(env[14]! != 0)) && ((env[10]! % 4294967296) == x46)) then x50 else x49)
  let x52 := (if (env[20]! != 0) then ((x50 + 18446744073709551616 - 1) % 18446744073709551616) else x50)
  let x53 := (if ((env[20]! != 0) && (!(env[13]! != 0)) && ((env[9]! % 4294967296) == x46)) then x52 else x51)
  let x54 := (if (env[20]! != 0) then ((x52 + 18446744073709551616 - 1) % 18446744073709551616) else x52)
  let x55 := (if ((env[20]! != 0) && (!(env[12]! != 0)) && ((env[8]! % 4294967296) == x46)) then x54 else x53)
  let x56 := (if (env[16]! != 0) then true else (env[17]! != 0))
  let x57 := (env[19]! % 18446744073709551616)
  let x58 := (env[18]! % 4294967296)
  let x59 := ((env[16]! != 0) && x44 && (x43 == 0))
  let x60 := (if x59 then x57 else (env[0]! % 18446744073709551616))
  let x61 := (if x59 then true else (env[4]! != 0))
  let x62 := ((env[16]! != 0) && x44 && (x43 == 1))
  let x63 := (if x62 then x57 else (env[1]! % 18446744073709551616))
  let x64 := (if x62 then true else (env[5]! != 0))
  let x65 := ((env[16]! != 0) && x44 && (x43 == 2))
  let x66 := (if x65 then x57 else (env[2]! % 18446744073709551616))
  let x67 := (if x65 then true else (env[6]! != 0))
  let x68 := ((env[16]! != 0) && x44 && (x43 == 3))
  let x69 := (if x68 then x57 else (env[3]! % 18446744073709551616))
  let x70 := (if x68 then true else (env[7]! != 0))
  let x71 := (if x59 then x58 else (env[8]! % 4294967296))
  let x72 := (if x62 then x58 else (env[9]! % 4294967296))
  let x73 := (if x65 then x58 else (env[10]! % 4294967296))
  let x74 := (if x68 then x58 else (env[11]! % 4294967296))
  let x75 := (if x59 then false else (env[12]! != 0))
  let x76 := (if x62 then false else (env[13]! != 0))
  let x77 := (if x65 then false else (env[14]! != 0))
  let x78 := (if x68 then false else (env[15]! != 0))
  let x79 := (if (env[20]! != 0) then true else (env[21]! != 0))
  let x80 := (if ((env[20]! != 0) && (x55 == 0)) then true else x75)
  let x81 := (if ((env[20]! != 0) && (x55 == 1)) then true else x76)
  let x82 := (if ((env[20]! != 0) && (x55 == 2)) then true else x77)
  let x83 := (if ((env[20]! != 0) && (x55 == 3)) then true else x78)
  let x84 := (if x56 then false else (env[16]! != 0))
  let x85 := (if x56 then false else x56)
  let x86 := (if x79 then false else (env[20]! != 0))
  let x87 := (if x79 then false else x79)
  let x88 := (env[24]! % 4294967296)
  let x89 := (if (env[23]! != 0) then true else x86)
  let x90 := (if (env[23]! != 0) then false else x87)
  let x91 := (if (env[23]! != 0) then x88 else (env[22]! % 4294967296))
  let x92 := false
  let x93 := 0
  env |>.push x30 |>.push (if x31 then 1 else 0) |>.push x32 |>.push x33 |>.push x34 |>.push (if x35 then 1 else 0) |>.push x36 |>.push x37 |>.push (if x38 then 1 else 0) |>.push x39 |>.push x40 |>.push (if x41 then 1 else 0) |>.push x42 |>.push x43 |>.push (if x44 then 1 else 0) |>.push x45 |>.push x46 |>.push x47 |>.push x48 |>.push x49 |>.push x50 |>.push x51 |>.push x52 |>.push x53 |>.push x54 |>.push x55 |>.push (if x56 then 1 else 0) |>.push x57 |>.push x58 |>.push (if x59 then 1 else 0) |>.push x60 |>.push (if x61 then 1 else 0) |>.push (if x62 then 1 else 0) |>.push x63 |>.push (if x64 then 1 else 0) |>.push (if x65 then 1 else 0) |>.push x66 |>.push (if x67 then 1 else 0) |>.push (if x68 then 1 else 0) |>.push x69 |>.push (if x70 then 1 else 0) |>.push x71 |>.push x72 |>.push x73 |>.push x74 |>.push (if x75 then 1 else 0) |>.push (if x76 then 1 else 0) |>.push (if x77 then 1 else 0) |>.push (if x78 then 1 else 0) |>.push (if x79 then 1 else 0) |>.push (if x80 then 1 else 0) |>.push (if x81 then 1 else 0) |>.push (if x82 then 1 else 0) |>.push (if x83 then 1 else 0) |>.push (if x84 then 1 else 0) |>.push (if x85 then 1 else 0) |>.push (if x86 then 1 else 0) |>.push (if x87 then 1 else 0) |>.push x88 |>.push (if x89 then 1 else 0) |>.push (if x90 then 1 else 0) |>.push x91 |>.push (if x92 then 1 else 0) |>.push x93
private def ReorderQueueCamCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x94 := 4
  let x95 := (if (env[23]! != 0) then ((x94 + 18446744073709551616 - 1) % 18446744073709551616) else x94)
  let x96 := ((env[23]! != 0) && (!(env[83]! != 0)) && ((env[74]! % 4294967296) == (env[88]! % 4294967296)))
  let x97 := (if x96 then true else (env[92]! != 0))
  let x98 := (if x96 then (env[69]! % 18446744073709551616) else (env[93]! % 18446744073709551616))
  let x99 := (if (env[23]! != 0) then ((x95 + 18446744073709551616 - 1) % 18446744073709551616) else x95)
  let x100 := ((env[23]! != 0) && (!(env[82]! != 0)) && ((env[73]! % 4294967296) == (env[88]! % 4294967296)))
  let x101 := (if x100 then true else x97)
  let x102 := (if x100 then (env[66]! % 18446744073709551616) else x98)
  let x103 := (if (env[23]! != 0) then ((x99 + 18446744073709551616 - 1) % 18446744073709551616) else x99)
  let x104 := ((env[23]! != 0) && (!(env[81]! != 0)) && ((env[72]! % 4294967296) == (env[88]! % 4294967296)))
  let x105 := (if x104 then true else x101)
  let x106 := (if x104 then (env[63]! % 18446744073709551616) else x102)
  let x107 := (if (env[23]! != 0) then ((x103 + 18446744073709551616 - 1) % 18446744073709551616) else x103)
  let x108 := ((env[23]! != 0) && (!(env[80]! != 0)) && ((env[71]! % 4294967296) == (env[88]! % 4294967296)))
  let x109 := (if x108 then true else x105)
  let x110 := (if x108 then (env[60]! % 18446744073709551616) else x106)
  let x111 := false
  let x112 := 0
  let x113 := (if (env[80]! != 0) then true else x111)
  let x114 := ((x112 + 1) % 18446744073709551616)
  let x115 := (if (env[81]! != 0) then true else x113)
  let x116 := ((x114 + 1) % 18446744073709551616)
  let x117 := (if (env[82]! != 0) then true else x115)
  let x118 := ((x116 + 1) % 18446744073709551616)
  let x119 := (if (env[83]! != 0) then true else x117)
  let x120 := ((x118 + 1) % 18446744073709551616)
  let x121 := (env[27]! % 18446744073709551616)
  let x122 := (env[26]! % 4294967296)
  let x123 := (if (env[25]! != 0) then true else (env[84]! != 0))
  let x124 := (if (env[25]! != 0) then false else (env[85]! != 0))
  let x125 := (if (env[25]! != 0) then x121 else (env[19]! % 18446744073709551616))
  let x126 := (if (env[25]! != 0) then x122 else (env[18]! % 4294967296))
  let x127 := (env[29]! % 4294967296)
  let x128 := false
  let x129 := 0
  let x130 := 4
  let x131 := (if (env[28]! != 0) then ((x130 + 18446744073709551616 - 1) % 18446744073709551616) else x130)
  let x132 := ((env[28]! != 0) && (!(env[83]! != 0)) && ((env[74]! % 4294967296) == x127))
  let x133 := (if x132 then true else x128)
  let x134 := (if x132 then (env[69]! % 18446744073709551616) else x129)
  let x135 := (if (env[28]! != 0) then ((x131 + 18446744073709551616 - 1) % 18446744073709551616) else x131)
  let x136 := ((env[28]! != 0) && (!(env[82]! != 0)) && ((env[73]! % 4294967296) == x127))
  let x137 := (if x136 then true else x133)
  let x138 := (if x136 then (env[66]! % 18446744073709551616) else x134)
  let x139 := (if (env[28]! != 0) then ((x135 + 18446744073709551616 - 1) % 18446744073709551616) else x135)
  let x140 := ((env[28]! != 0) && (!(env[81]! != 0)) && ((env[72]! % 4294967296) == x127))
  let x141 := (if x140 then true else x137)
  let x142 := (if x140 then (env[63]! % 18446744073709551616) else x138)
  let x143 := (if (env[28]! != 0) then ((x139 + 18446744073709551616 - 1) % 18446744073709551616) else x139)
  let x144 := ((env[28]! != 0) && (!(env[80]! != 0)) && ((env[71]! % 4294967296) == x127))
  let x145 := (if x144 then true else x141)
  let x146 := (if x144 then (env[60]! % 18446744073709551616) else x142)
  env |>.push x94 |>.push x95 |>.push (if x96 then 1 else 0) |>.push (if x97 then 1 else 0) |>.push x98 |>.push x99 |>.push (if x100 then 1 else 0) |>.push (if x101 then 1 else 0) |>.push x102 |>.push x103 |>.push (if x104 then 1 else 0) |>.push (if x105 then 1 else 0) |>.push x106 |>.push x107 |>.push (if x108 then 1 else 0) |>.push (if x109 then 1 else 0) |>.push x110 |>.push (if x111 then 1 else 0) |>.push x112 |>.push (if x113 then 1 else 0) |>.push x114 |>.push (if x115 then 1 else 0) |>.push x116 |>.push (if x117 then 1 else 0) |>.push x118 |>.push (if x119 then 1 else 0) |>.push x120 |>.push x121 |>.push x122 |>.push (if x123 then 1 else 0) |>.push (if x124 then 1 else 0) |>.push x125 |>.push x126 |>.push x127 |>.push (if x128 then 1 else 0) |>.push x129 |>.push x130 |>.push x131 |>.push (if x132 then 1 else 0) |>.push (if x133 then 1 else 0) |>.push x134 |>.push x135 |>.push (if x136 then 1 else 0) |>.push (if x137 then 1 else 0) |>.push x138 |>.push x139 |>.push (if x140 then 1 else 0) |>.push (if x141 then 1 else 0) |>.push x142 |>.push x143 |>.push (if x144 then 1 else 0) |>.push (if x145 then 1 else 0) |>.push x146
def ReorderQueueCamCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := ReorderQueueCamCL_cse env
  let env := ReorderQueueCamCL_chunk0 env cseEnv
  let env := ReorderQueueCamCL_chunk1 env cseEnv
  let cse0 := ((env[16]! != 0) && (env[44]! != 0) && ((env[43]! % 18446744073709551616) >= 4))
  ([(env[60]! % 18446744073709551616), (env[63]! % 18446744073709551616), (env[66]! % 18446744073709551616), (env[69]! % 18446744073709551616), (if (env[61]! != 0) then 1 else 0), (if (env[64]! != 0) then 1 else 0), (if (env[67]! != 0) then 1 else 0), (if (env[70]! != 0) then 1 else 0), (env[71]! % 4294967296), (env[72]! % 4294967296), (env[73]! % 4294967296), (env[74]! % 4294967296), (if (env[80]! != 0) then 1 else 0), (if (env[81]! != 0) then 1 else 0), (if (env[82]! != 0) then 1 else 0), (if (env[83]! != 0) then 1 else 0), (if (env[123]! != 0) then 1 else 0), (if (env[124]! != 0) then 1 else 0), (env[126]! % 4294967296), (env[125]! % 18446744073709551616), (if (env[89]! != 0) then 1 else 0), (if (env[90]! != 0) then 1 else 0), (env[91]! % 4294967296)], [(if (if (env[23]! != 0) then (env[109]! != 0) else false) then 1 else 0), (if (env[23]! != 0) then (env[110]! % 18446744073709551616) else 0), (if (if (env[28]! != 0) then (env[145]! != 0) else false) then 1 else 0), (if (env[28]! != 0) then (env[146]! % 18446744073709551616) else 0)], [(if ((0 >= 4) || (1 >= 4) || (2 >= 4) || (3 >= 4)) then 1 else 0), (if ((3 >= 4) || (2 >= 4) || (1 >= 4) || (0 >= 4) || ((env[20]! != 0) && (3 >= 4)) || ((env[20]! != 0) && (!(env[15]! != 0)) && (3 >= 4)) || ((env[20]! != 0) && (2 >= 4)) || ((env[20]! != 0) && (!(env[14]! != 0)) && (2 >= 4)) || ((env[20]! != 0) && (1 >= 4)) || ((env[20]! != 0) && (!(env[13]! != 0)) && (1 >= 4)) || ((env[20]! != 0) && (0 >= 4)) || ((env[20]! != 0) && (!(env[12]! != 0)) && (0 >= 4)) || cse0 || cse0 || ((env[20]! != 0) && ((env[55]! % 18446744073709551616) >= 4)) || ((env[23]! != 0) && (3 >= 4)) || ((env[23]! != 0) && (!(env[83]! != 0)) && (3 >= 4)) || ((env[23]! != 0) && (2 >= 4)) || ((env[23]! != 0) && (!(env[82]! != 0)) && (2 >= 4)) || ((env[23]! != 0) && (1 >= 4)) || ((env[23]! != 0) && (!(env[81]! != 0)) && (1 >= 4)) || ((env[23]! != 0) && (0 >= 4)) || ((env[23]! != 0) && (!(env[80]! != 0)) && (0 >= 4)) || ((env[28]! != 0) && (3 >= 4)) || ((env[28]! != 0) && (!(env[83]! != 0)) && (3 >= 4)) || ((env[28]! != 0) && (2 >= 4)) || ((env[28]! != 0) && (!(env[82]! != 0)) && (2 >= 4)) || ((env[28]! != 0) && (1 >= 4)) || ((env[28]! != 0) && (!(env[81]! != 0)) && (1 >= 4)) || ((env[28]! != 0) && (0 >= 4)) || ((env[28]! != 0) && (!(env[80]! != 0)) && (0 >= 4))) then 1 else 0), (if (((env[23]! != 0) && (!(env[83]! != 0)) && ((env[74]! % 4294967296) == (env[88]! % 4294967296)) && (!(env[70]! != 0))) || ((env[23]! != 0) && (!(env[82]! != 0)) && ((env[73]! % 4294967296) == (env[88]! % 4294967296)) && (!(env[67]! != 0))) || ((env[23]! != 0) && (!(env[81]! != 0)) && ((env[72]! % 4294967296) == (env[88]! % 4294967296)) && (!(env[64]! != 0))) || ((env[23]! != 0) && (!(env[80]! != 0)) && ((env[71]! % 4294967296) == (env[88]! % 4294967296)) && (!(env[61]! != 0))) || ((env[28]! != 0) && (!(env[83]! != 0)) && ((env[74]! % 4294967296) == (env[127]! % 4294967296)) && (!(env[70]! != 0))) || ((env[28]! != 0) && (!(env[82]! != 0)) && ((env[73]! % 4294967296) == (env[127]! % 4294967296)) && (!(env[67]! != 0))) || ((env[28]! != 0) && (!(env[81]! != 0)) && ((env[72]! % 4294967296) == (env[127]! % 4294967296)) && (!(env[64]! != 0))) || ((env[28]! != 0) && (!(env[80]! != 0)) && ((env[71]! % 4294967296) == (env[127]! % 4294967296)) && (!(env[61]! != 0)))) then 1 else 0), (if (((env[20]! != 0) && (!(env[20]! != 0))) || ((env[16]! != 0) && ((!(env[16]! != 0)) || (env[17]! != 0))) || ((env[20]! != 0) && ((!(env[20]! != 0)) || (env[21]! != 0))) || ((env[23]! != 0) && (env[86]! != 0) && (!(env[87]! != 0))) || ((env[25]! != 0) && (env[84]! != 0) && (!(env[85]! != 0)))) then 1 else 0)], (((!(env[23]! != 0)) || (!(env[86]! != 0)) || (env[87]! != 0)) && ((!(env[25]! != 0)) || ((env[119]! != 0) && ((!(env[84]! != 0)) || (env[85]! != 0))))))
private def ReorderQueueCamCL_commitBody_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x30 := 0
  let x31 := false
  let x32 := 4
  let x33 := ((x32 + 18446744073709551616 - 1) % 18446744073709551616)
  let x34 := (if (reads[15]! != 0) then x33 else x30)
  let x35 := (if (reads[15]! != 0) then true else x31)
  let x36 := ((x33 + 18446744073709551616 - 1) % 18446744073709551616)
  let x37 := (if (reads[14]! != 0) then x36 else x34)
  let x38 := (if (reads[14]! != 0) then true else x35)
  let x39 := ((x36 + 18446744073709551616 - 1) % 18446744073709551616)
  let x40 := (if (reads[13]! != 0) then x39 else x37)
  let x41 := (if (reads[13]! != 0) then true else x38)
  let x42 := ((x39 + 18446744073709551616 - 1) % 18446744073709551616)
  let x43 := (if (reads[12]! != 0) then x42 else x40)
  let x44 := (if (reads[12]! != 0) then true else x41)
  let x45 := 0
  let x46 := (reads[22]! % 4294967296)
  let x47 := 4
  let x48 := (if (reads[20]! != 0) then ((x47 + 18446744073709551616 - 1) % 18446744073709551616) else x47)
  let x49 := (if ((reads[20]! != 0) && (!(reads[15]! != 0)) && ((reads[11]! % 4294967296) == x46)) then x48 else x45)
  let x50 := (if (reads[20]! != 0) then ((x48 + 18446744073709551616 - 1) % 18446744073709551616) else x48)
  let x51 := (if ((reads[20]! != 0) && (!(reads[14]! != 0)) && ((reads[10]! % 4294967296) == x46)) then x50 else x49)
  let x52 := (if (reads[20]! != 0) then ((x50 + 18446744073709551616 - 1) % 18446744073709551616) else x50)
  let x53 := (if ((reads[20]! != 0) && (!(reads[13]! != 0)) && ((reads[9]! % 4294967296) == x46)) then x52 else x51)
  let x54 := (if (reads[20]! != 0) then ((x52 + 18446744073709551616 - 1) % 18446744073709551616) else x52)
  let x55 := (if ((reads[20]! != 0) && (!(reads[12]! != 0)) && ((reads[8]! % 4294967296) == x46)) then x54 else x53)
  let x56 := (if (reads[16]! != 0) then true else (reads[17]! != 0))
  let x57 := (reads[19]! % 18446744073709551616)
  let x58 := (reads[18]! % 4294967296)
  let x59 := ((reads[16]! != 0) && x44 && (x43 == 0))
  let x60 := (if x59 then x57 else (reads[0]! % 18446744073709551616))
  let x61 := (if x59 then true else (reads[4]! != 0))
  let x62 := ((reads[16]! != 0) && x44 && (x43 == 1))
  let x63 := (if x62 then x57 else (reads[1]! % 18446744073709551616))
  let x64 := (if x62 then true else (reads[5]! != 0))
  let x65 := ((reads[16]! != 0) && x44 && (x43 == 2))
  let x66 := (if x65 then x57 else (reads[2]! % 18446744073709551616))
  let x67 := (if x65 then true else (reads[6]! != 0))
  let x68 := ((reads[16]! != 0) && x44 && (x43 == 3))
  let x69 := (if x68 then x57 else (reads[3]! % 18446744073709551616))
  let x70 := (if x68 then true else (reads[7]! != 0))
  let x71 := (if x59 then x58 else (reads[8]! % 4294967296))
  let x72 := (if x62 then x58 else (reads[9]! % 4294967296))
  let x73 := (if x65 then x58 else (reads[10]! % 4294967296))
  let x74 := (if x68 then x58 else (reads[11]! % 4294967296))
  let x75 := (if x59 then false else (reads[12]! != 0))
  let x76 := (if x62 then false else (reads[13]! != 0))
  let x77 := (if x65 then false else (reads[14]! != 0))
  env |>.push x30 |>.push (if x31 then 1 else 0) |>.push x32 |>.push x33 |>.push x34 |>.push (if x35 then 1 else 0) |>.push x36 |>.push x37 |>.push (if x38 then 1 else 0) |>.push x39 |>.push x40 |>.push (if x41 then 1 else 0) |>.push x42 |>.push x43 |>.push (if x44 then 1 else 0) |>.push x45 |>.push x46 |>.push x47 |>.push x48 |>.push x49 |>.push x50 |>.push x51 |>.push x52 |>.push x53 |>.push x54 |>.push x55 |>.push (if x56 then 1 else 0) |>.push x57 |>.push x58 |>.push (if x59 then 1 else 0) |>.push x60 |>.push (if x61 then 1 else 0) |>.push (if x62 then 1 else 0) |>.push x63 |>.push (if x64 then 1 else 0) |>.push (if x65 then 1 else 0) |>.push x66 |>.push (if x67 then 1 else 0) |>.push (if x68 then 1 else 0) |>.push x69 |>.push (if x70 then 1 else 0) |>.push x71 |>.push x72 |>.push x73 |>.push x74 |>.push (if x75 then 1 else 0) |>.push (if x76 then 1 else 0) |>.push (if x77 then 1 else 0)
private def ReorderQueueCamCL_commitBody_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x78 := (if (env[38]! != 0) then false else (reads[15]! != 0))
  let x79 := (if (reads[20]! != 0) then true else (reads[21]! != 0))
  let x80 := (if ((reads[20]! != 0) && ((env[25]! % 18446744073709551616) == 0)) then true else (env[45]! != 0))
  let x81 := (if ((reads[20]! != 0) && ((env[25]! % 18446744073709551616) == 1)) then true else (env[46]! != 0))
  let x82 := (if ((reads[20]! != 0) && ((env[25]! % 18446744073709551616) == 2)) then true else (env[47]! != 0))
  let x83 := (if ((reads[20]! != 0) && ((env[25]! % 18446744073709551616) == 3)) then true else x78)
  let x84 := (if (env[26]! != 0) then false else (reads[16]! != 0))
  let x85 := (if (env[26]! != 0) then false else (env[26]! != 0))
  let x86 := (if x79 then false else (reads[20]! != 0))
  let x87 := (if x79 then false else x79)
  env |>.push (if x78 then 1 else 0) |>.push (if x79 then 1 else 0) |>.push (if x80 then 1 else 0) |>.push (if x81 then 1 else 0) |>.push (if x82 then 1 else 0) |>.push (if x83 then 1 else 0) |>.push (if x84 then 1 else 0) |>.push (if x85 then 1 else 0) |>.push (if x86 then 1 else 0) |>.push (if x87 then 1 else 0)
def ReorderQueueCamCL_commitBody : ActionBody where
  name := "ReorderQueueCamCL.commit"
  reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
  writes := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21]
  runReads := (fun reads =>
    let env := ReorderQueueCamCL_commitBody_chunk0 reads #[]
    let env := ReorderQueueCamCL_commitBody_chunk1 reads env
    [(env[30]! % 18446744073709551616), (env[33]! % 18446744073709551616), (env[36]! % 18446744073709551616), (env[39]! % 18446744073709551616), (if (env[31]! != 0) then 1 else 0), (if (env[34]! != 0) then 1 else 0), (if (env[37]! != 0) then 1 else 0), (if (env[40]! != 0) then 1 else 0), (env[41]! % 4294967296), (env[42]! % 4294967296), (env[43]! % 4294967296), (env[44]! % 4294967296), (if (env[50]! != 0) then 1 else 0), (if (env[51]! != 0) then 1 else 0), (if (env[52]! != 0) then 1 else 0), (if (env[53]! != 0) then 1 else 0), (if (env[54]! != 0) then 1 else 0), (if (env[55]! != 0) then 1 else 0), (if (env[56]! != 0) then 1 else 0), (if (env[57]! != 0) then 1 else 0)])
def ReorderQueueCamCL_actionBodies : List ActionBody := [
  { name := "testbench(ReorderQueueCamCL.enq)",
    reads := [16, 17, 18, 19, 25, 26, 27],
    writes := [16, 17, 18, 19],
    runReads := (fun reads =>
    let x121 := (reads[6]! % 18446744073709551616)
    let x122 := (reads[5]! % 4294967296)
    let x123 := (if (reads[4]! != 0) then true else (reads[0]! != 0))
    let x124 := (if (reads[4]! != 0) then false else (reads[1]! != 0))
    let x125 := (if (reads[4]! != 0) then x121 else (reads[3]! % 18446744073709551616))
    let x126 := (if (reads[4]! != 0) then x122 else (reads[2]! % 4294967296))
    [(if x123 then 1 else 0), (if x124 then 1 else 0), x126, x125]) },
  { name := "testbench(ReorderQueueCamCL.query)",
    reads := [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 28, 29],
    writes := [32, 33],
    runReads := (fun reads =>
    let x127 := (reads[13]! % 4294967296)
    let x128 := false
    let x129 := 0
    let x59 := ((reads[12]! != 0) && (!(reads[11]! != 0)) && ((reads[7]! % 4294967296) == x127))
    let x133 := (if x59 then true else x128)
    let x134 := (if x59 then (reads[3]! % 18446744073709551616) else x129)
    let x62 := ((reads[12]! != 0) && (!(reads[10]! != 0)) && ((reads[6]! % 4294967296) == x127))
    let x137 := (if x62 then true else x133)
    let x138 := (if x62 then (reads[2]! % 18446744073709551616) else x134)
    let x65 := ((reads[12]! != 0) && (!(reads[9]! != 0)) && ((reads[5]! % 4294967296) == x127))
    let x141 := (if x65 then true else x137)
    let x142 := (if x65 then (reads[1]! % 18446744073709551616) else x138)
    let x68 := ((reads[12]! != 0) && (!(reads[8]! != 0)) && ((reads[4]! % 4294967296) == x127))
    let x145 := (if x68 then true else x141)
    let x146 := (if x68 then (reads[0]! % 18446744073709551616) else x142)
    [(if (if (reads[12]! != 0) then x145 else false) then 1 else 0), (if (reads[12]! != 0) then x146 else 0)]) },
  { name := "testbench(ReorderQueueCamCL.deq)",
    reads := [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22, 23, 24],
    writes := [20, 21, 22, 30, 31],
    runReads := (fun reads =>
    let x88 := (reads[16]! % 4294967296)
    let x89 := (if (reads[15]! != 0) then true else (reads[12]! != 0))
    let x90 := (if (reads[15]! != 0) then false else (reads[13]! != 0))
    let x91 := (if (reads[15]! != 0) then x88 else (reads[14]! % 4294967296))
    let x92 := false
    let x93 := 0
    let x59 := ((reads[15]! != 0) && (!(reads[11]! != 0)) && ((reads[7]! % 4294967296) == x88))
    let x97 := (if x59 then true else x92)
    let x98 := (if x59 then (reads[3]! % 18446744073709551616) else x93)
    let x62 := ((reads[15]! != 0) && (!(reads[10]! != 0)) && ((reads[6]! % 4294967296) == x88))
    let x101 := (if x62 then true else x97)
    let x102 := (if x62 then (reads[2]! % 18446744073709551616) else x98)
    let x65 := ((reads[15]! != 0) && (!(reads[9]! != 0)) && ((reads[5]! % 4294967296) == x88))
    let x105 := (if x65 then true else x101)
    let x106 := (if x65 then (reads[1]! % 18446744073709551616) else x102)
    let x68 := ((reads[15]! != 0) && (!(reads[8]! != 0)) && ((reads[4]! % 4294967296) == x88))
    let x109 := (if x68 then true else x105)
    let x110 := (if x68 then (reads[0]! % 18446744073709551616) else x106)
    [(if x89 then 1 else 0), (if x90 then 1 else 0), x91, (if (if (reads[15]! != 0) then x109 else false) then 1 else 0), (if (reads[15]! != 0) then x110 else 0)]) },
]
def ReorderQueueCamCL_summaries : List (String × Summary) :=
  ReorderQueueCamCL_actionBodies.map fun b => (b.name, b.summary)
def ReorderQueueCamCL_edgeComplete : Bool :=
  edgeCompleteBool ReorderQueueCamCL_actionBodies ReorderQueueCamCL_edges
theorem ReorderQueueCamCL_edgeComplete_true : ReorderQueueCamCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem ReorderQueueCamCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (ReorderQueueCamCL_actionBodies.map ActionBody.toAction) ReorderQueueCamCL_edges o₁)
    (h₂ : isLinearExtension (ReorderQueueCamCL_actionBodies.map ActionBody.toAction) ReorderQueueCamCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match ReorderQueueCamCL_commitBody.toAction.run s with | .ok s' => execSchedule (ReorderQueueCamCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match ReorderQueueCamCL_commitBody.toAction.run s with | .ok s' => execSchedule (ReorderQueueCamCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant ReorderQueueCamCL_commitBody ReorderQueueCamCL_actionBodies ReorderQueueCamCL_edges ReorderQueueCamCL_edgeComplete_true h₁ h₂ s
def comp_ReorderQueueCamCL : CorpusComp where
  name := "ReorderQueueCamCL"
  init := ReorderQueueCamCL_init
  step := ReorderQueueCamCL_step
  stateNames := ["data[0]", "data[1]", "data[2]", "data[3]", "data.init[0]", "data.init[1]", "data.init[2]", "data.init[3]", "tags[0]", "tags[1]", "tags[2]", "tags[3]", "free[0]", "free[1]", "free[2]", "free[3]", "enq_req.valid", "enq_req.consumed", "enq_req.payload.tag", "enq_req.payload.data", "deq_req.valid", "deq_req.consumed", "deq_req.payload"]
  inputNames := ["deq_called", "deq_arg0", "enq_called", "enq_arg0.tag", "enq_arg0.data", "query_called", "query_arg0"]
  outputNames := ["deq_ret.is_some", "deq_ret.value", "query_ret.is_some", "query_ret.value"]
  obligationNames := ["guard-oob", "oob", "poison", "slot-lifecycle"]
  leaves := ReorderQueueCamCL_leaves
  summaries := ReorderQueueCamCL_summaries
  actions := ReorderQueueCamCL_actions
  edges := ReorderQueueCamCL_edges
  order := ReorderQueueCamCL_order
  commitBody := ReorderQueueCamCL_commitBody
  actionBodies := ReorderQueueCamCL_actionBodies
  extSize := 34
  scheduleTabled := none

end RatchetFormalLean.Corpus
