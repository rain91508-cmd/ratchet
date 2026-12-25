import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## PacketFifoCL: state=46 inputs=9 step=100 schedule=["testbench(PacketFifoCL.deq)", "testbench(PacketFifoCL.enq)", "testbench(PacketFifoCL.param_level_query)", "testbench(PacketFifoCL.payload_level)", "testbench(PacketFifoCL.peek)"] -/
def PacketFifoCL_leaves : List Leaf := [
  ⟨0, "pay_data[0].first", .state, none⟩,
  ⟨1, "pay_data[0].last", .state, none⟩,
  ⟨2, "pay_data[0].payload", .state, none⟩,
  ⟨3, "pay_data[1].first", .state, none⟩,
  ⟨4, "pay_data[1].last", .state, none⟩,
  ⟨5, "pay_data[1].payload", .state, none⟩,
  ⟨6, "pay_data[2].first", .state, none⟩,
  ⟨7, "pay_data[2].last", .state, none⟩,
  ⟨8, "pay_data[2].payload", .state, none⟩,
  ⟨9, "pay_data[3].first", .state, none⟩,
  ⟨10, "pay_data[3].last", .state, none⟩,
  ⟨11, "pay_data[3].payload", .state, none⟩,
  ⟨12, "pay_data.init[0]", .state, none⟩,
  ⟨13, "pay_data.init[1]", .state, none⟩,
  ⟨14, "pay_data.init[2]", .state, none⟩,
  ⟨15, "pay_data.init[3]", .state, none⟩,
  ⟨16, "pay_head", .state, none⟩,
  ⟨17, "pay_tail", .state, none⟩,
  ⟨18, "pay_level", .state, none⟩,
  ⟨19, "pay_out_data.first", .state, none⟩,
  ⟨20, "pay_out_data.last", .state, none⟩,
  ⟨21, "pay_out_data.payload", .state, none⟩,
  ⟨22, "pay_out_data.init", .state, none⟩,
  ⟨23, "pay_out_valid", .state, none⟩,
  ⟨24, "param_data[0]", .state, none⟩,
  ⟨25, "param_data[1]", .state, none⟩,
  ⟨26, "param_data.init[0]", .state, none⟩,
  ⟨27, "param_data.init[1]", .state, none⟩,
  ⟨28, "param_extra", .state, none⟩,
  ⟨29, "param_extra.init", .state, none⟩,
  ⟨30, "param_head", .state, none⟩,
  ⟨31, "param_tail", .state, none⟩,
  ⟨32, "param_level", .state, none⟩,
  ⟨33, "param_out_data", .state, none⟩,
  ⟨34, "param_out_data.init", .state, none⟩,
  ⟨35, "param_out_valid", .state, none⟩,
  ⟨36, "in_req.valid", .pendingSlot, none⟩,
  ⟨37, "in_req.consumed", .pendingSlot, none⟩,
  ⟨38, "in_req.payload.first", .state, none⟩,
  ⟨39, "in_req.payload.last", .state, none⟩,
  ⟨40, "in_req.payload.payload", .state, none⟩,
  ⟨41, "in_req.payload.param", .state, none⟩,
  ⟨42, "taken.valid", .pendingSlot, none⟩,
  ⟨43, "taken.consumed", .pendingSlot, none⟩,
  ⟨44, "taken_last.valid", .pendingSlot, none⟩,
  ⟨45, "taken_last.consumed", .pendingSlot, none⟩,
]
def PacketFifoCL_actions : List String := ["testbench(PacketFifoCL.enq)", "testbench(PacketFifoCL.deq)", "testbench(PacketFifoCL.peek)", "testbench(PacketFifoCL.payload_level)", "testbench(PacketFifoCL.param_level_query)"]
def PacketFifoCL_edges : List Edge := [(1, 0)]
def PacketFifoCL_order : List Nat := [1, 0, 4, 3, 2]
def PacketFifoCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), 0, 0, 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0)]
private def PacketFifoCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def PacketFifoCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x55 := (env[42]! != 0)
  let x56 := (env[44]! != 0)
  let x57 := (if x55 then true else (env[43]! != 0))
  let x58 := (if x56 then true else (env[45]! != 0))
  let x59 := false
  let x60 := false
  let x61 := false
  let x62 := false
  let x63 := false
  let x64 := 0
  let x65 := false
  let x66 := 0
  let x67 := (if (env[36]! != 0) then true else (env[37]! != 0))
  let x68 := (env[38]! != 0)
  let x69 := (env[39]! != 0)
  let x70 := (env[41]! % 18446744073709551616)
  let x71 := (env[40]! % 18446744073709551616)
  let x72 := (if (env[36]! != 0) then true else x59)
  let x73 := (if (env[36]! != 0) then true else x61)
  let x74 := (if (env[36]! != 0) then x68 else x62)
  let x75 := (if (env[36]! != 0) then x69 else x63)
  let x76 := (if (env[36]! != 0) then x71 else x64)
  let x77 := (if (env[36]! != 0) then x69 else x60)
  let x78 := (if (env[36]! != 0) then true else x65)
  let x79 := (if (env[36]! != 0) then x70 else x66)
  let x80 := (if ((!(4 == 0)) && (4 == 1) && ((!(env[23]! != 0)) || x55)) then x72 else (env[23]! != 0))
  let x81 := ((!(4 == 0)) && (4 == 1) && ((!(env[23]! != 0)) || x55) && x72)
  let x82 := (if x81 then x74 else (env[19]! != 0))
  let x83 := (if x81 then x75 else (env[20]! != 0))
  let x84 := (if x81 then x76 else (env[21]! % 18446744073709551616))
  let x85 := (if x81 then true else (env[22]! != 0))
  let x86 := ((!(4 == 0)) && (!(4 == 1)) && x55)
  let x87 := (if x86 then (((if ((((env[16]! % 4294967296) + 1) % 4294967296) == ((4 / 1) % 4294967296)) then 0 else (((env[16]! % 4294967296) + 1) % 4294967296)) / 1) % 4294967296) else (env[16]! % 4294967296))
  let x88 := (if x86 then (((env[18]! % 4294967296) + 4294967296 - 1) % 4294967296) else (env[18]! % 4294967296))
  let x89 := ((!(4 == 0)) && (!(4 == 1)) && x72 && ((env[17]! % 4294967296) == 0))
  let x90 := (if x89 then x74 else (env[0]! != 0))
  let x91 := (if x89 then x75 else (env[1]! != 0))
  let x92 := (if x89 then x76 else (env[2]! % 18446744073709551616))
  let x93 := (if x89 then true else (env[12]! != 0))
  let x94 := ((!(4 == 0)) && (!(4 == 1)) && x72 && ((env[17]! % 4294967296) == 1))
  let x95 := (if x94 then x74 else (env[3]! != 0))
  let x96 := (if x94 then x75 else (env[4]! != 0))
  let x97 := (if x94 then x76 else (env[5]! % 18446744073709551616))
  let x98 := (if x94 then true else (env[13]! != 0))
  let x99 := ((!(4 == 0)) && (!(4 == 1)) && x72 && ((env[17]! % 4294967296) == 2))
  let x100 := (if x99 then x74 else (env[6]! != 0))
  let x101 := (if x99 then x75 else (env[7]! != 0))
  let x102 := (if x99 then x76 else (env[8]! % 18446744073709551616))
  let x103 := (if x99 then true else (env[14]! != 0))
  let x104 := ((!(4 == 0)) && (!(4 == 1)) && x72 && ((env[17]! % 4294967296) == 3))
  let x105 := (if x104 then x74 else (env[9]! != 0))
  let x106 := (if x104 then x75 else (env[10]! != 0))
  let x107 := (if x104 then x76 else (env[11]! % 18446744073709551616))
  let x108 := (if x104 then true else (env[15]! != 0))
  let x109 := ((!(4 == 0)) && (!(4 == 1)) && x72)
  let x110 := (if x109 then (((if ((((env[17]! % 4294967296) + 1) % 4294967296) == ((4 / 1) % 4294967296)) then 0 else (((env[17]! % 4294967296) + 1) % 4294967296)) / 1) % 4294967296) else (env[17]! % 4294967296))
  let x111 := (if x109 then ((x88 + 1) % 4294967296) else x88)
  let x112 := ((((2 + 1) % 18446744073709551616) / 1) % 4294967296)
  let x113 := (if ((2 == 0) && ((!(env[35]! != 0)) || x56)) then x77 else (env[35]! != 0))
  let x114 := ((2 == 0) && ((!(env[35]! != 0)) || x56) && x77)
  let x115 := (if x114 then x79 else (env[33]! % 18446744073709551616))
  let x116 := (if x114 then true else (env[34]! != 0))
  let x117 := ((!(2 == 0)) && x56)
  let x118 := (if x117 then (((if ((((env[30]! % 4294967296) + 1) % 4294967296) == x112) then 0 else (((env[30]! % 4294967296) + 1) % 4294967296)) / 1) % 4294967296) else (env[30]! % 4294967296))
  env |>.push (if x55 then 1 else 0) |>.push (if x56 then 1 else 0) |>.push (if x57 then 1 else 0) |>.push (if x58 then 1 else 0) |>.push (if x59 then 1 else 0) |>.push (if x60 then 1 else 0) |>.push (if x61 then 1 else 0) |>.push (if x62 then 1 else 0) |>.push (if x63 then 1 else 0) |>.push x64 |>.push (if x65 then 1 else 0) |>.push x66 |>.push (if x67 then 1 else 0) |>.push (if x68 then 1 else 0) |>.push (if x69 then 1 else 0) |>.push x70 |>.push x71 |>.push (if x72 then 1 else 0) |>.push (if x73 then 1 else 0) |>.push (if x74 then 1 else 0) |>.push (if x75 then 1 else 0) |>.push x76 |>.push (if x77 then 1 else 0) |>.push (if x78 then 1 else 0) |>.push x79 |>.push (if x80 then 1 else 0) |>.push (if x81 then 1 else 0) |>.push (if x82 then 1 else 0) |>.push (if x83 then 1 else 0) |>.push x84 |>.push (if x85 then 1 else 0) |>.push (if x86 then 1 else 0) |>.push x87 |>.push x88 |>.push (if x89 then 1 else 0) |>.push (if x90 then 1 else 0) |>.push (if x91 then 1 else 0) |>.push x92 |>.push (if x93 then 1 else 0) |>.push (if x94 then 1 else 0) |>.push (if x95 then 1 else 0) |>.push (if x96 then 1 else 0) |>.push x97 |>.push (if x98 then 1 else 0) |>.push (if x99 then 1 else 0) |>.push (if x100 then 1 else 0) |>.push (if x101 then 1 else 0) |>.push x102 |>.push (if x103 then 1 else 0) |>.push (if x104 then 1 else 0) |>.push (if x105 then 1 else 0) |>.push (if x106 then 1 else 0) |>.push x107 |>.push (if x108 then 1 else 0) |>.push (if x109 then 1 else 0) |>.push x110 |>.push x111 |>.push x112 |>.push (if x113 then 1 else 0) |>.push (if x114 then 1 else 0) |>.push x115 |>.push (if x116 then 1 else 0) |>.push (if x117 then 1 else 0) |>.push x118
private def PacketFifoCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x119 := (if (env[117]! != 0) then (((env[32]! % 4294967296) + 4294967296 - 1) % 4294967296) else (env[32]! % 4294967296))
  let x120 := ((!(2 == 0)) && (env[77]! != 0) && ((env[31]! % 4294967296) < 2) && ((env[31]! % 4294967296) == 0))
  let x121 := (if x120 then (env[79]! % 18446744073709551616) else (env[24]! % 18446744073709551616))
  let x122 := (if x120 then true else (env[26]! != 0))
  let x123 := ((!(2 == 0)) && (env[77]! != 0) && ((env[31]! % 4294967296) < 2) && ((env[31]! % 4294967296) == 1))
  let x124 := (if x123 then (env[79]! % 18446744073709551616) else (env[25]! % 18446744073709551616))
  let x125 := (if x123 then true else (env[27]! != 0))
  let x126 := (!((env[31]! % 4294967296) < 2))
  let x127 := ((!(2 == 0)) && (env[77]! != 0) && x126)
  let x128 := (if x127 then (env[79]! % 18446744073709551616) else (env[28]! % 18446744073709551616))
  let x129 := (if x127 then true else (env[29]! != 0))
  let x130 := ((!(2 == 0)) && (env[77]! != 0))
  let x131 := (if x130 then (((if ((((env[31]! % 4294967296) + 1) % 4294967296) == (env[112]! % 4294967296)) then 0 else (((env[31]! % 4294967296) + 1) % 4294967296)) / 1) % 4294967296) else (env[31]! % 4294967296))
  let x132 := (if x130 then ((x119 + 1) % 4294967296) else x119)
  let x133 := (if (env[67]! != 0) then false else (env[36]! != 0))
  let x134 := (if (env[67]! != 0) then false else (env[67]! != 0))
  let x135 := (if (env[57]! != 0) then false else (env[42]! != 0))
  let x136 := (if (env[57]! != 0) then false else (env[57]! != 0))
  let x137 := (if (env[58]! != 0) then false else (env[44]! != 0))
  let x138 := (if (env[58]! != 0) then false else (env[58]! != 0))
  let x139 := (if ((env[87]! % 4294967296) == 2) then (env[100]! != 0) else (env[105]! != 0))
  let x140 := (if ((env[87]! % 4294967296) == 1) then (env[95]! != 0) else x139)
  let x141 := (if ((env[87]! % 4294967296) == 0) then (env[90]! != 0) else x140)
  let x142 := (if (4 <= 1) then (env[82]! != 0) else x141)
  let x143 := x142
  let x144 := (if ((env[87]! % 4294967296) == 2) then (env[101]! != 0) else (env[106]! != 0))
  let x145 := (if ((env[87]! % 4294967296) == 1) then (env[96]! != 0) else x144)
  let x146 := (if ((env[87]! % 4294967296) == 0) then (env[91]! != 0) else x145)
  let x147 := (if (4 <= 1) then (env[83]! != 0) else x146)
  let x148 := x147
  let x149 := (if ((env[87]! % 4294967296) == 2) then (env[102]! % 18446744073709551616) else (env[107]! % 18446744073709551616))
  let x150 := (if ((env[87]! % 4294967296) == 1) then (env[97]! % 18446744073709551616) else x149)
  let x151 := (if ((env[87]! % 4294967296) == 0) then (env[92]! % 18446744073709551616) else x150)
  let x152 := (if (4 <= 1) then (env[84]! % 18446744073709551616) else x151)
  let x153 := x152
  let x154 := (if ((env[118]! % 4294967296) == 0) then x121 else x124)
  let x155 := (if ((env[118]! % 4294967296) < 2) then x154 else x128)
  let x156 := (if (2 == 0) then (env[115]! % 18446744073709551616) else x155)
  let x157 := x156
  let x158 := x143
  let x159 := x148
  let x160 := x157
  let x161 := x153
  let x162 := (if (env[46]! != 0) then true else x135)
  let x163 := (if (env[46]! != 0) then false else x136)
  let x164 := (if ((env[46]! != 0) && x159) then true else x137)
  let x165 := (if ((env[46]! != 0) && x159) then false else x138)
  let x166 := (env[48]! != 0)
  let x167 := (env[49]! != 0)
  let x168 := (env[51]! % 18446744073709551616)
  let x169 := (env[50]! % 18446744073709551616)
  let x170 := (if (env[47]! != 0) then true else x133)
  let x171 := (if (env[47]! != 0) then false else x134)
  let x172 := (if (env[47]! != 0) then x166 else (env[38]! != 0))
  let x173 := (if (env[47]! != 0) then x167 else (env[39]! != 0))
  let x174 := (if (env[47]! != 0) then x168 else (env[41]! % 18446744073709551616))
  let x175 := (if (env[47]! != 0) then x169 else (env[40]! % 18446744073709551616))
  let x176 := x142
  let x177 := x147
  let x178 := x152
  let x179 := x156
  let x180 := x176
  let x181 := x177
  let x182 := x179
  env |>.push x119 |>.push (if x120 then 1 else 0) |>.push x121 |>.push (if x122 then 1 else 0) |>.push (if x123 then 1 else 0) |>.push x124 |>.push (if x125 then 1 else 0) |>.push (if x126 then 1 else 0) |>.push (if x127 then 1 else 0) |>.push x128 |>.push (if x129 then 1 else 0) |>.push (if x130 then 1 else 0) |>.push x131 |>.push x132 |>.push (if x133 then 1 else 0) |>.push (if x134 then 1 else 0) |>.push (if x135 then 1 else 0) |>.push (if x136 then 1 else 0) |>.push (if x137 then 1 else 0) |>.push (if x138 then 1 else 0) |>.push (if x139 then 1 else 0) |>.push (if x140 then 1 else 0) |>.push (if x141 then 1 else 0) |>.push (if x142 then 1 else 0) |>.push (if x143 then 1 else 0) |>.push (if x144 then 1 else 0) |>.push (if x145 then 1 else 0) |>.push (if x146 then 1 else 0) |>.push (if x147 then 1 else 0) |>.push (if x148 then 1 else 0) |>.push x149 |>.push x150 |>.push x151 |>.push x152 |>.push x153 |>.push x154 |>.push x155 |>.push x156 |>.push x157 |>.push (if x158 then 1 else 0) |>.push (if x159 then 1 else 0) |>.push x160 |>.push x161 |>.push (if x162 then 1 else 0) |>.push (if x163 then 1 else 0) |>.push (if x164 then 1 else 0) |>.push (if x165 then 1 else 0) |>.push (if x166 then 1 else 0) |>.push (if x167 then 1 else 0) |>.push x168 |>.push x169 |>.push (if x170 then 1 else 0) |>.push (if x171 then 1 else 0) |>.push (if x172 then 1 else 0) |>.push (if x173 then 1 else 0) |>.push x174 |>.push x175 |>.push (if x176 then 1 else 0) |>.push (if x177 then 1 else 0) |>.push x178 |>.push x179 |>.push (if x180 then 1 else 0) |>.push (if x181 then 1 else 0) |>.push x182
private def PacketFifoCL_chunk2 (env cseEnv : Array Nat) : Array Nat :=
  let x183 := (env[178]! % 18446744073709551616)
  env |>.push x183
def PacketFifoCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := PacketFifoCL_cse env
  let env := PacketFifoCL_chunk0 env cseEnv
  let env := PacketFifoCL_chunk1 env cseEnv
  let env := PacketFifoCL_chunk2 env cseEnv
  let cse0 := ((env[80]! != 0) && (4 == 1))
  let cse1 := ((((env[17]! % 4294967296) + 1) % 4294967296) < (env[17]! % 4294967296))
  let cse2 := ((env[113]! != 0) && (2 == 0))
  let cse3 := (!((env[118]! % 4294967296) < 2))
  let cse4 := ((((env[30]! % 4294967296) + 1) % 4294967296) < (env[30]! % 4294967296))
  let cse5 := ((((env[31]! % 4294967296) + 1) % 4294967296) < (env[31]! % 4294967296))
  let cse6 := ((((env[16]! % 4294967296) + 1) % 4294967296) < (env[16]! % 4294967296))
  let cse7 := ((4 >= 2) && ((env[111]! % 4294967296) > 0))
  let cse8 := (if ((env[87]! % 4294967296) == 2) then (env[103]! != 0) else (env[108]! != 0))
  let cse9 := (if ((env[118]! % 4294967296) == 0) then (env[122]! != 0) else (env[125]! != 0))
  let cse10 := ((2 >= 1) && ((env[132]! % 4294967296) > 0))
  let cse11 := (!cse9)
  let cse12 := (if ((env[87]! % 4294967296) == 1) then (env[98]! != 0) else cse8)
  let cse13 := (cse2 || cse10)
  let cse14 := (cse0 || cse7)
  let cse15 := (if ((env[87]! % 4294967296) == 0) then (env[93]! != 0) else cse12)
  let cse16 := (!cse15)
  ([(if (env[90]! != 0) then 1 else 0), (if (env[91]! != 0) then 1 else 0), (env[92]! % 18446744073709551616), (if (env[95]! != 0) then 1 else 0), (if (env[96]! != 0) then 1 else 0), (env[97]! % 18446744073709551616), (if (env[100]! != 0) then 1 else 0), (if (env[101]! != 0) then 1 else 0), (env[102]! % 18446744073709551616), (if (env[105]! != 0) then 1 else 0), (if (env[106]! != 0) then 1 else 0), (env[107]! % 18446744073709551616), (if (env[93]! != 0) then 1 else 0), (if (env[98]! != 0) then 1 else 0), (if (env[103]! != 0) then 1 else 0), (if (env[108]! != 0) then 1 else 0), (env[87]! % 4294967296), (env[110]! % 4294967296), (env[111]! % 4294967296), (if (env[82]! != 0) then 1 else 0), (if (env[83]! != 0) then 1 else 0), (env[84]! % 18446744073709551616), (if (env[85]! != 0) then 1 else 0), (if (env[80]! != 0) then 1 else 0), (env[121]! % 18446744073709551616), (env[124]! % 18446744073709551616), (if (env[122]! != 0) then 1 else 0), (if (env[125]! != 0) then 1 else 0), (env[128]! % 18446744073709551616), (if (env[129]! != 0) then 1 else 0), (env[118]! % 4294967296), (env[131]! % 4294967296), (env[132]! % 4294967296), (env[115]! % 18446744073709551616), (if (env[116]! != 0) then 1 else 0), (if (env[113]! != 0) then 1 else 0), (if (env[170]! != 0) then 1 else 0), (if (env[171]! != 0) then 1 else 0), (if (env[172]! != 0) then 1 else 0), (if (env[173]! != 0) then 1 else 0), (env[175]! % 18446744073709551616), (env[174]! % 18446744073709551616), (if (env[162]! != 0) then 1 else 0), (if (env[163]! != 0) then 1 else 0), (if (env[164]! != 0) then 1 else 0), (if (env[165]! != 0) then 1 else 0)], [(if (if (env[46]! != 0) then (env[158]! != 0) else false) then 1 else 0), (if (if (env[46]! != 0) then (env[159]! != 0) else false) then 1 else 0), (if (env[46]! != 0) then (env[161]! % 18446744073709551616) else 0), (if (env[46]! != 0) then (env[160]! % 18446744073709551616) else 0), (if (env[52]! != 0) then (if (2 == 0) then (if (env[113]! != 0) then 1 else 0) else (env[132]! % 4294967296)) else 0), (if (env[53]! != 0) then (((if (4 == 0) then 0 else (if (4 == 1) then (if (env[80]! != 0) then 1 else 0) else (env[111]! % 4294967296))) / 1) % 4294967296) else 0), (if (if (env[54]! != 0) then (env[180]! != 0) else false) then 1 else 0), (if (if (env[54]! != 0) then (env[181]! != 0) else false) then 1 else 0), (if (env[54]! != 0) then (env[183]! % 18446744073709551616) else 0), (if (env[54]! != 0) then (env[182]! % 18446744073709551616) else 0)], [(if (((!(4 == 0)) && (4 == 1) && ((!(env[23]! != 0)) || (env[55]! != 0)) && (env[72]! != 0) && (!(env[73]! != 0))) || ((!(4 == 0)) && (!(4 == 1)) && (env[72]! != 0) && (!(env[73]! != 0))) || ((2 == 0) && ((!(env[35]! != 0)) || (env[56]! != 0)) && (env[77]! != 0) && (!(env[78]! != 0))) || ((!(2 == 0)) && (env[77]! != 0) && ((env[31]! % 4294967296) < 2) && (!(env[78]! != 0))) || ((!(2 == 0)) && (env[77]! != 0) && (!((env[31]! % 4294967296) < 2)) && (!(env[78]! != 0)))) then 1 else 0), (if (((!(4 == 0)) && (!(4 == 1)) && (env[55]! != 0) && cse6) || ((!(4 == 0)) && (!(4 == 1)) && (env[55]! != 0) && (!((((env[16]! % 4294967296) + 1) % 4294967296) == ((4 / 1) % 4294967296))) && cse6) || ((!(4 == 0)) && (!(4 == 1)) && (env[55]! != 0) && ((env[18]! % 4294967296) < 1)) || ((!(4 == 0)) && (!(4 == 1)) && (env[72]! != 0) && cse1) || ((!(4 == 0)) && (!(4 == 1)) && (env[72]! != 0) && (!((((env[17]! % 4294967296) + 1) % 4294967296) == ((4 / 1) % 4294967296))) && cse1) || ((!(4 == 0)) && (!(4 == 1)) && (env[72]! != 0) && ((((env[88]! % 4294967296) + 1) % 4294967296) < (env[88]! % 4294967296))) || ((!(2 == 0)) && (env[56]! != 0) && cse4) || ((!(2 == 0)) && (env[56]! != 0) && (!((((env[30]! % 4294967296) + 1) % 4294967296) == (env[112]! % 4294967296))) && cse4) || ((!(2 == 0)) && (env[56]! != 0) && ((env[32]! % 4294967296) < 1)) || ((!(2 == 0)) && (env[77]! != 0) && cse5) || ((!(2 == 0)) && (env[77]! != 0) && (!((((env[31]! % 4294967296) + 1) % 4294967296) == (env[112]! % 4294967296))) && cse5) || ((!(2 == 0)) && (env[77]! != 0) && ((((env[119]! % 4294967296) + 1) % 4294967296) < (env[119]! % 4294967296)))) then 1 else 0), (if (((env[46]! != 0) && (4 <= 1) && (!(env[85]! != 0))) || ((env[46]! != 0) && (!(4 <= 1)) && cse16) || ((env[46]! != 0) && (2 == 0) && (!(env[116]! != 0))) || ((env[46]! != 0) && (!(2 == 0)) && ((env[118]! % 4294967296) < 2) && cse11) || ((env[46]! != 0) && (!(2 == 0)) && cse3 && (!(env[129]! != 0))) || ((env[54]! != 0) && (4 <= 1) && (!(env[85]! != 0))) || ((env[54]! != 0) && (!(4 <= 1)) && cse16) || ((env[54]! != 0) && (2 == 0) && (!(env[116]! != 0))) || ((env[54]! != 0) && (!(2 == 0)) && ((env[118]! % 4294967296) < 2) && cse11) || ((env[54]! != 0) && (!(2 == 0)) && cse3 && (!(env[129]! != 0)))) then 1 else 0), (if (((env[55]! != 0) && ((!(env[42]! != 0)) || (env[43]! != 0))) || ((env[56]! != 0) && ((!(env[44]! != 0)) || (env[45]! != 0))) || ((env[36]! != 0) && ((!(env[36]! != 0)) || (env[37]! != 0))) || ((env[46]! != 0) && (env[135]! != 0) && (!(env[136]! != 0))) || ((env[46]! != 0) && (env[159]! != 0) && (env[137]! != 0) && (!(env[138]! != 0))) || ((env[47]! != 0) && (env[133]! != 0) && (!(env[134]! != 0)))) then 1 else 0)], (((!(env[46]! != 0)) || (cse13 && cse14 && (!(env[135]! != 0)) && ((!(env[135]! != 0)) || (env[136]! != 0)) && ((!(env[137]! != 0)) || (env[138]! != 0)))) && ((!(env[47]! != 0)) || ((((4 == 1) && ((!(env[80]! != 0)) || (env[162]! != 0))) || ((4 >= 2) && ((env[111]! % 4294967296) < ((4 / 1) % 4294967296)))) && (((2 == 0) && ((!(env[113]! != 0)) || (env[164]! != 0))) || ((2 >= 1) && ((env[132]! % 4294967296) < ((((2 + 1) % 18446744073709551616) / 1) % 4294967296)))) && ((!(env[133]! != 0)) || (env[134]! != 0)))) && ((!(env[54]! != 0)) || (cse13 && cse14))))
private def PacketFifoCL_commitBody_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x55 := (reads[42]! != 0)
  let x56 := (reads[44]! != 0)
  let x57 := (if x55 then true else (reads[43]! != 0))
  let x58 := (if x56 then true else (reads[45]! != 0))
  let x59 := false
  let x60 := false
  let x62 := false
  let x63 := false
  let x64 := 0
  let x66 := 0
  let x67 := (if (reads[36]! != 0) then true else (reads[37]! != 0))
  let x68 := (reads[38]! != 0)
  let x69 := (reads[39]! != 0)
  let x70 := (reads[41]! % 18446744073709551616)
  let x71 := (reads[40]! % 18446744073709551616)
  let x72 := (if (reads[36]! != 0) then true else x59)
  let x74 := (if (reads[36]! != 0) then x68 else x62)
  let x75 := (if (reads[36]! != 0) then x69 else x63)
  let x76 := (if (reads[36]! != 0) then x71 else x64)
  let x77 := (if (reads[36]! != 0) then x69 else x60)
  let x79 := (if (reads[36]! != 0) then x70 else x66)
  let x80 := (if ((!(4 == 0)) && (4 == 1) && ((!(reads[23]! != 0)) || x55)) then x72 else (reads[23]! != 0))
  let x81 := ((!(4 == 0)) && (4 == 1) && ((!(reads[23]! != 0)) || x55) && x72)
  let x82 := (if x81 then x74 else (reads[19]! != 0))
  let x83 := (if x81 then x75 else (reads[20]! != 0))
  let x84 := (if x81 then x76 else (reads[21]! % 18446744073709551616))
  let x85 := (if x81 then true else (reads[22]! != 0))
  let x86 := ((!(4 == 0)) && (!(4 == 1)) && x55)
  let x87 := (if x86 then (((if ((((reads[16]! % 4294967296) + 1) % 4294967296) == ((4 / 1) % 4294967296)) then 0 else (((reads[16]! % 4294967296) + 1) % 4294967296)) / 1) % 4294967296) else (reads[16]! % 4294967296))
  let x88 := (if x86 then (((reads[18]! % 4294967296) + 4294967296 - 1) % 4294967296) else (reads[18]! % 4294967296))
  let x89 := ((!(4 == 0)) && (!(4 == 1)) && x72 && ((reads[17]! % 4294967296) == 0))
  let x90 := (if x89 then x74 else (reads[0]! != 0))
  let x91 := (if x89 then x75 else (reads[1]! != 0))
  let x92 := (if x89 then x76 else (reads[2]! % 18446744073709551616))
  let x93 := (if x89 then true else (reads[12]! != 0))
  let x94 := ((!(4 == 0)) && (!(4 == 1)) && x72 && ((reads[17]! % 4294967296) == 1))
  let x95 := (if x94 then x74 else (reads[3]! != 0))
  let x96 := (if x94 then x75 else (reads[4]! != 0))
  let x97 := (if x94 then x76 else (reads[5]! % 18446744073709551616))
  let x98 := (if x94 then true else (reads[13]! != 0))
  let x99 := ((!(4 == 0)) && (!(4 == 1)) && x72 && ((reads[17]! % 4294967296) == 2))
  let x100 := (if x99 then x74 else (reads[6]! != 0))
  let x101 := (if x99 then x75 else (reads[7]! != 0))
  let x102 := (if x99 then x76 else (reads[8]! % 18446744073709551616))
  let x103 := (if x99 then true else (reads[14]! != 0))
  let x104 := ((!(4 == 0)) && (!(4 == 1)) && x72 && ((reads[17]! % 4294967296) == 3))
  let x105 := (if x104 then x74 else (reads[9]! != 0))
  let x106 := (if x104 then x75 else (reads[10]! != 0))
  env |>.push (if x55 then 1 else 0) |>.push (if x56 then 1 else 0) |>.push (if x57 then 1 else 0) |>.push (if x58 then 1 else 0) |>.push (if x59 then 1 else 0) |>.push (if x60 then 1 else 0) |>.push (if x62 then 1 else 0) |>.push (if x63 then 1 else 0) |>.push x64 |>.push x66 |>.push (if x67 then 1 else 0) |>.push (if x68 then 1 else 0) |>.push (if x69 then 1 else 0) |>.push x70 |>.push x71 |>.push (if x72 then 1 else 0) |>.push (if x74 then 1 else 0) |>.push (if x75 then 1 else 0) |>.push x76 |>.push (if x77 then 1 else 0) |>.push x79 |>.push (if x80 then 1 else 0) |>.push (if x81 then 1 else 0) |>.push (if x82 then 1 else 0) |>.push (if x83 then 1 else 0) |>.push x84 |>.push (if x85 then 1 else 0) |>.push (if x86 then 1 else 0) |>.push x87 |>.push x88 |>.push (if x89 then 1 else 0) |>.push (if x90 then 1 else 0) |>.push (if x91 then 1 else 0) |>.push x92 |>.push (if x93 then 1 else 0) |>.push (if x94 then 1 else 0) |>.push (if x95 then 1 else 0) |>.push (if x96 then 1 else 0) |>.push x97 |>.push (if x98 then 1 else 0) |>.push (if x99 then 1 else 0) |>.push (if x100 then 1 else 0) |>.push (if x101 then 1 else 0) |>.push x102 |>.push (if x103 then 1 else 0) |>.push (if x104 then 1 else 0) |>.push (if x105 then 1 else 0) |>.push (if x106 then 1 else 0)
private def PacketFifoCL_commitBody_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x107 := (if (env[45]! != 0) then (env[18]! % 18446744073709551616) else (reads[11]! % 18446744073709551616))
  let x108 := (if (env[45]! != 0) then true else (reads[15]! != 0))
  let x109 := ((!(4 == 0)) && (!(4 == 1)) && (env[15]! != 0))
  let x110 := (if x109 then (((if ((((reads[17]! % 4294967296) + 1) % 4294967296) == ((4 / 1) % 4294967296)) then 0 else (((reads[17]! % 4294967296) + 1) % 4294967296)) / 1) % 4294967296) else (reads[17]! % 4294967296))
  let x111 := (if x109 then (((env[29]! % 4294967296) + 1) % 4294967296) else (env[29]! % 4294967296))
  let x112 := ((((2 + 1) % 18446744073709551616) / 1) % 4294967296)
  let x113 := (if ((2 == 0) && ((!(reads[35]! != 0)) || (env[1]! != 0))) then (env[19]! != 0) else (reads[35]! != 0))
  let x114 := ((2 == 0) && ((!(reads[35]! != 0)) || (env[1]! != 0)) && (env[19]! != 0))
  let x115 := (if x114 then (env[20]! % 18446744073709551616) else (reads[33]! % 18446744073709551616))
  let x116 := (if x114 then true else (reads[34]! != 0))
  let x117 := ((!(2 == 0)) && (env[1]! != 0))
  let x118 := (if x117 then (((if ((((reads[30]! % 4294967296) + 1) % 4294967296) == x112) then 0 else (((reads[30]! % 4294967296) + 1) % 4294967296)) / 1) % 4294967296) else (reads[30]! % 4294967296))
  let x119 := (if x117 then (((reads[32]! % 4294967296) + 4294967296 - 1) % 4294967296) else (reads[32]! % 4294967296))
  let x120 := ((!(2 == 0)) && (env[19]! != 0) && ((reads[31]! % 4294967296) < 2) && ((reads[31]! % 4294967296) == 0))
  let x121 := (if x120 then (env[20]! % 18446744073709551616) else (reads[24]! % 18446744073709551616))
  let x122 := (if x120 then true else (reads[26]! != 0))
  let x123 := ((!(2 == 0)) && (env[19]! != 0) && ((reads[31]! % 4294967296) < 2) && ((reads[31]! % 4294967296) == 1))
  let x124 := (if x123 then (env[20]! % 18446744073709551616) else (reads[25]! % 18446744073709551616))
  let x125 := (if x123 then true else (reads[27]! != 0))
  let x126 := (!((reads[31]! % 4294967296) < 2))
  let x127 := ((!(2 == 0)) && (env[19]! != 0) && x126)
  let x128 := (if x127 then (env[20]! % 18446744073709551616) else (reads[28]! % 18446744073709551616))
  let x129 := (if x127 then true else (reads[29]! != 0))
  let x130 := ((!(2 == 0)) && (env[19]! != 0))
  let x131 := (if x130 then (((if ((((reads[31]! % 4294967296) + 1) % 4294967296) == x112) then 0 else (((reads[31]! % 4294967296) + 1) % 4294967296)) / 1) % 4294967296) else (reads[31]! % 4294967296))
  let x132 := (if x130 then ((x119 + 1) % 4294967296) else x119)
  let x133 := (if (env[10]! != 0) then false else (reads[36]! != 0))
  let x134 := (if (env[10]! != 0) then false else (env[10]! != 0))
  let x135 := (if (env[2]! != 0) then false else (reads[42]! != 0))
  let x136 := (if (env[2]! != 0) then false else (env[2]! != 0))
  let x137 := (if (env[3]! != 0) then false else (reads[44]! != 0))
  let x138 := (if (env[3]! != 0) then false else (env[3]! != 0))
  env |>.push x107 |>.push (if x108 then 1 else 0) |>.push (if x109 then 1 else 0) |>.push x110 |>.push x111 |>.push x112 |>.push (if x113 then 1 else 0) |>.push (if x114 then 1 else 0) |>.push x115 |>.push (if x116 then 1 else 0) |>.push (if x117 then 1 else 0) |>.push x118 |>.push x119 |>.push (if x120 then 1 else 0) |>.push x121 |>.push (if x122 then 1 else 0) |>.push (if x123 then 1 else 0) |>.push x124 |>.push (if x125 then 1 else 0) |>.push (if x126 then 1 else 0) |>.push (if x127 then 1 else 0) |>.push x128 |>.push (if x129 then 1 else 0) |>.push (if x130 then 1 else 0) |>.push x131 |>.push x132 |>.push (if x133 then 1 else 0) |>.push (if x134 then 1 else 0) |>.push (if x135 then 1 else 0) |>.push (if x136 then 1 else 0) |>.push (if x137 then 1 else 0) |>.push (if x138 then 1 else 0)
def PacketFifoCL_commitBody : ActionBody where
  name := "PacketFifoCL.commit"
  reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45]
  writes := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 42, 43, 44, 45]
  runReads := (fun reads =>
    let env := PacketFifoCL_commitBody_chunk0 reads #[]
    let env := PacketFifoCL_commitBody_chunk1 reads env
    [(if (env[31]! != 0) then 1 else 0), (if (env[32]! != 0) then 1 else 0), (env[33]! % 18446744073709551616), (if (env[36]! != 0) then 1 else 0), (if (env[37]! != 0) then 1 else 0), (env[38]! % 18446744073709551616), (if (env[41]! != 0) then 1 else 0), (if (env[42]! != 0) then 1 else 0), (env[43]! % 18446744073709551616), (if (env[46]! != 0) then 1 else 0), (if (env[47]! != 0) then 1 else 0), (env[48]! % 18446744073709551616), (if (env[34]! != 0) then 1 else 0), (if (env[39]! != 0) then 1 else 0), (if (env[44]! != 0) then 1 else 0), (if (env[49]! != 0) then 1 else 0), (env[28]! % 4294967296), (env[51]! % 4294967296), (env[52]! % 4294967296), (if (env[23]! != 0) then 1 else 0), (if (env[24]! != 0) then 1 else 0), (env[25]! % 18446744073709551616), (if (env[26]! != 0) then 1 else 0), (if (env[21]! != 0) then 1 else 0), (env[62]! % 18446744073709551616), (env[65]! % 18446744073709551616), (if (env[63]! != 0) then 1 else 0), (if (env[66]! != 0) then 1 else 0), (env[69]! % 18446744073709551616), (if (env[70]! != 0) then 1 else 0), (env[59]! % 4294967296), (env[72]! % 4294967296), (env[73]! % 4294967296), (env[56]! % 18446744073709551616), (if (env[57]! != 0) then 1 else 0), (if (env[54]! != 0) then 1 else 0), (if (env[74]! != 0) then 1 else 0), (if (env[75]! != 0) then 1 else 0), (if (env[76]! != 0) then 1 else 0), (if (env[77]! != 0) then 1 else 0), (if (env[78]! != 0) then 1 else 0), (if (env[79]! != 0) then 1 else 0)])
def PacketFifoCL_actionBodies : List ActionBody := [
  { name := "testbench(PacketFifoCL.enq)",
    reads := [36, 37, 38, 39, 40, 41, 47, 48, 49, 50, 51],
    writes := [36, 37, 38, 39, 40, 41],
    runReads := (fun reads =>
    let x166 := (reads[7]! != 0)
    let x167 := (reads[8]! != 0)
    let x168 := (reads[10]! % 18446744073709551616)
    let x169 := (reads[9]! % 18446744073709551616)
    let x170 := (if (reads[6]! != 0) then true else (reads[0]! != 0))
    let x171 := (if (reads[6]! != 0) then false else (reads[1]! != 0))
    let x172 := (if (reads[6]! != 0) then x166 else (reads[2]! != 0))
    let x173 := (if (reads[6]! != 0) then x167 else (reads[3]! != 0))
    let x174 := (if (reads[6]! != 0) then x168 else (reads[5]! % 18446744073709551616))
    let x175 := (if (reads[6]! != 0) then x169 else (reads[4]! % 18446744073709551616))
    [(if x170 then 1 else 0), (if x171 then 1 else 0), (if x172 then 1 else 0), (if x173 then 1 else 0), x175, x174]) },
  { name := "testbench(PacketFifoCL.deq)",
    reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 19, 20, 21, 24, 25, 28, 30, 33, 42, 43, 44, 45, 46],
    writes := [42, 43, 44, 45, 55, 56, 57, 58],
    runReads := (fun reads =>
    let x143 := (if (4 <= 1) then (reads[13]! != 0) else (if ((reads[12]! % 4294967296) == 0) then (reads[0]! != 0) else (if ((reads[12]! % 4294967296) == 1) then (reads[3]! != 0) else (if ((reads[12]! % 4294967296) == 2) then (reads[6]! != 0) else (reads[9]! != 0)))))
    let x148 := (if (4 <= 1) then (reads[14]! != 0) else (if ((reads[12]! % 4294967296) == 0) then (reads[1]! != 0) else (if ((reads[12]! % 4294967296) == 1) then (reads[4]! != 0) else (if ((reads[12]! % 4294967296) == 2) then (reads[7]! != 0) else (reads[10]! != 0)))))
    let x153 := (if (4 <= 1) then (reads[15]! % 18446744073709551616) else (if ((reads[12]! % 4294967296) == 0) then (reads[2]! % 18446744073709551616) else (if ((reads[12]! % 4294967296) == 1) then (reads[5]! % 18446744073709551616) else (if ((reads[12]! % 4294967296) == 2) then (reads[8]! % 18446744073709551616) else (reads[11]! % 18446744073709551616)))))
    let x157 := (if (2 == 0) then (reads[20]! % 18446744073709551616) else (if ((reads[19]! % 4294967296) < 2) then (if ((reads[19]! % 4294967296) == 0) then (reads[16]! % 18446744073709551616) else (reads[17]! % 18446744073709551616)) else (reads[18]! % 18446744073709551616)))
    let x158 := x143
    let x159 := x148
    let x160 := x157
    let x161 := x153
    let x162 := (if (reads[25]! != 0) then true else (reads[21]! != 0))
    let x163 := (if (reads[25]! != 0) then false else (reads[22]! != 0))
    let x164 := (if ((reads[25]! != 0) && x159) then true else (reads[23]! != 0))
    let x165 := (if ((reads[25]! != 0) && x159) then false else (reads[24]! != 0))
    [(if x162 then 1 else 0), (if x163 then 1 else 0), (if x164 then 1 else 0), (if x165 then 1 else 0), (if (if (reads[25]! != 0) then x158 else false) then 1 else 0), (if (if (reads[25]! != 0) then x159 else false) then 1 else 0), (if (reads[25]! != 0) then x161 else 0), (if (reads[25]! != 0) then x160 else 0)]) },
  { name := "testbench(PacketFifoCL.peek)",
    reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 19, 20, 21, 24, 25, 28, 30, 33, 54],
    writes := [61, 62, 63, 64],
    runReads := (fun reads =>
    let x176 := (if (4 <= 1) then (reads[13]! != 0) else (if ((reads[12]! % 4294967296) == 0) then (reads[0]! != 0) else (if ((reads[12]! % 4294967296) == 1) then (reads[3]! != 0) else (if ((reads[12]! % 4294967296) == 2) then (reads[6]! != 0) else (reads[9]! != 0)))))
    let x177 := (if (4 <= 1) then (reads[14]! != 0) else (if ((reads[12]! % 4294967296) == 0) then (reads[1]! != 0) else (if ((reads[12]! % 4294967296) == 1) then (reads[4]! != 0) else (if ((reads[12]! % 4294967296) == 2) then (reads[7]! != 0) else (reads[10]! != 0)))))
    let x178 := (if (4 <= 1) then (reads[15]! % 18446744073709551616) else (if ((reads[12]! % 4294967296) == 0) then (reads[2]! % 18446744073709551616) else (if ((reads[12]! % 4294967296) == 1) then (reads[5]! % 18446744073709551616) else (if ((reads[12]! % 4294967296) == 2) then (reads[8]! % 18446744073709551616) else (reads[11]! % 18446744073709551616)))))
    let x179 := (if (2 == 0) then (reads[20]! % 18446744073709551616) else (if ((reads[19]! % 4294967296) < 2) then (if ((reads[19]! % 4294967296) == 0) then (reads[16]! % 18446744073709551616) else (reads[17]! % 18446744073709551616)) else (reads[18]! % 18446744073709551616)))
    let x180 := x176
    let x181 := x177
    let x182 := x179
    let x183 := x178
    [(if (if (reads[21]! != 0) then x180 else false) then 1 else 0), (if (if (reads[21]! != 0) then x181 else false) then 1 else 0), (if (reads[21]! != 0) then x183 else 0), (if (reads[21]! != 0) then x182 else 0)]) },
  { name := "testbench(PacketFifoCL.payload_level)",
    reads := [18, 23, 53],
    writes := [60],
    runReads := (fun reads =>
    [(if (reads[2]! != 0) then (((if (4 == 0) then 0 else (if (4 == 1) then (if (reads[1]! != 0) then 1 else 0) else (reads[0]! % 4294967296))) / 1) % 4294967296) else 0)]) },
  { name := "testbench(PacketFifoCL.param_level_query)",
    reads := [32, 35, 52],
    writes := [59],
    runReads := (fun reads =>
    [(if (reads[2]! != 0) then (if (2 == 0) then (if (reads[1]! != 0) then 1 else 0) else (reads[0]! % 4294967296)) else 0)]) },
]
def PacketFifoCL_summaries : List (String × Summary) :=
  PacketFifoCL_actionBodies.map fun b => (b.name, b.summary)
def PacketFifoCL_edgeComplete : Bool :=
  edgeCompleteBool PacketFifoCL_actionBodies PacketFifoCL_edges
theorem PacketFifoCL_edgeComplete_true : PacketFifoCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem PacketFifoCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (PacketFifoCL_actionBodies.map ActionBody.toAction) PacketFifoCL_edges o₁)
    (h₂ : isLinearExtension (PacketFifoCL_actionBodies.map ActionBody.toAction) PacketFifoCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match PacketFifoCL_commitBody.toAction.run s with | .ok s' => execSchedule (PacketFifoCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match PacketFifoCL_commitBody.toAction.run s with | .ok s' => execSchedule (PacketFifoCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant PacketFifoCL_commitBody PacketFifoCL_actionBodies PacketFifoCL_edges PacketFifoCL_edgeComplete_true h₁ h₂ s
def comp_PacketFifoCL : CorpusComp where
  name := "PacketFifoCL"
  init := PacketFifoCL_init
  step := PacketFifoCL_step
  stateNames := ["pay_data[0].first", "pay_data[0].last", "pay_data[0].payload", "pay_data[1].first", "pay_data[1].last", "pay_data[1].payload", "pay_data[2].first", "pay_data[2].last", "pay_data[2].payload", "pay_data[3].first", "pay_data[3].last", "pay_data[3].payload", "pay_data.init[0]", "pay_data.init[1]", "pay_data.init[2]", "pay_data.init[3]", "pay_head", "pay_tail", "pay_level", "pay_out_data.first", "pay_out_data.last", "pay_out_data.payload", "pay_out_data.init", "pay_out_valid", "param_data[0]", "param_data[1]", "param_data.init[0]", "param_data.init[1]", "param_extra", "param_extra.init", "param_head", "param_tail", "param_level", "param_out_data", "param_out_data.init", "param_out_valid", "in_req.valid", "in_req.consumed", "in_req.payload.first", "in_req.payload.last", "in_req.payload.payload", "in_req.payload.param", "taken.valid", "taken.consumed", "taken_last.valid", "taken_last.consumed"]
  inputNames := ["deq_called", "enq_called", "enq_arg0.first", "enq_arg0.last", "enq_arg0.payload", "enq_arg0.param", "param_level_query_called", "payload_level_called", "peek_called"]
  outputNames := ["deq_ret.first", "deq_ret.last", "deq_ret.payload", "deq_ret.param", "param_level_query_ret", "payload_level_ret", "peek_ret.first", "peek_ret.last", "peek_ret.payload", "peek_ret.param"]
  obligationNames := ["option-unwrap", "overflow", "poison", "slot-lifecycle"]
  leaves := PacketFifoCL_leaves
  summaries := PacketFifoCL_summaries
  actions := PacketFifoCL_actions
  edges := PacketFifoCL_edges
  order := PacketFifoCL_order
  commitBody := PacketFifoCL_commitBody
  actionBodies := PacketFifoCL_actionBodies
  extSize := 65
  scheduleTabled := none

end RatchetFormalLean.Corpus
