import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## PacketDispatcherCL: state=49 inputs=16 step=174 schedule=["testbench(PacketDispatcherCL.enq)", "testbench(PacketDispatcherCL.set_sel)", "PacketDispatcherCL.sink_invalid", "testbench(PacketDispatcherCL.deq[0])", "testbench(PacketDispatcherCL.deq[1])", "testbench(PacketDispatcherCL.deq[2])", "testbench(PacketDispatcherCL.deq[3])", "testbench(PacketDispatcherCL.peek[0])", "testbench(PacketDispatcherCL.peek[1])", "testbench(PacketDispatcherCL.peek[2])", "testbench(PacketDispatcherCL.peek[3])", "testbench(PacketDispatcherCL.route)"] -/
def PacketDispatcherCL_leaves : List Leaf := [
  ⟨0, "in_req.valid", .pendingSlot, none⟩,
  ⟨1, "in_req.consumed", .pendingSlot, none⟩,
  ⟨2, "in_req.payload.first", .state, none⟩,
  ⟨3, "in_req.payload.last", .state, none⟩,
  ⟨4, "in_req.payload.payload", .state, none⟩,
  ⟨5, "in_req.payload.param", .state, none⟩,
  ⟨6, "sel_mark[0].valid", .pendingSlot, none⟩,
  ⟨7, "sel_mark[0].consumed", .pendingSlot, none⟩,
  ⟨8, "sel_mark[1].valid", .pendingSlot, none⟩,
  ⟨9, "sel_mark[1].consumed", .pendingSlot, none⟩,
  ⟨10, "sel_mark[2].valid", .pendingSlot, none⟩,
  ⟨11, "sel_mark[2].consumed", .pendingSlot, none⟩,
  ⟨12, "sel_mark[3].valid", .pendingSlot, none⟩,
  ⟨13, "sel_mark[3].consumed", .pendingSlot, none⟩,
  ⟨14, "sel_invalid.valid", .pendingSlot, none⟩,
  ⟨15, "sel_invalid.consumed", .pendingSlot, none⟩,
  ⟨16, "first_state", .state, none⟩,
  ⟨17, "sel_ongoing", .state, none⟩,
  ⟨18, "sel_locked", .state, none⟩,
  ⟨19, "taken[0].valid", .pendingSlot, none⟩,
  ⟨20, "taken[0].consumed", .pendingSlot, none⟩,
  ⟨21, "taken[0].payload.first", .state, none⟩,
  ⟨22, "taken[0].payload.last", .state, none⟩,
  ⟨23, "taken[0].payload.payload", .state, none⟩,
  ⟨24, "taken[0].payload.param", .state, none⟩,
  ⟨25, "taken[1].valid", .pendingSlot, none⟩,
  ⟨26, "taken[1].consumed", .pendingSlot, none⟩,
  ⟨27, "taken[1].payload.first", .state, none⟩,
  ⟨28, "taken[1].payload.last", .state, none⟩,
  ⟨29, "taken[1].payload.payload", .state, none⟩,
  ⟨30, "taken[1].payload.param", .state, none⟩,
  ⟨31, "taken[2].valid", .pendingSlot, none⟩,
  ⟨32, "taken[2].consumed", .pendingSlot, none⟩,
  ⟨33, "taken[2].payload.first", .state, none⟩,
  ⟨34, "taken[2].payload.last", .state, none⟩,
  ⟨35, "taken[2].payload.payload", .state, none⟩,
  ⟨36, "taken[2].payload.param", .state, none⟩,
  ⟨37, "taken[3].valid", .pendingSlot, none⟩,
  ⟨38, "taken[3].consumed", .pendingSlot, none⟩,
  ⟨39, "taken[3].payload.first", .state, none⟩,
  ⟨40, "taken[3].payload.last", .state, none⟩,
  ⟨41, "taken[3].payload.payload", .state, none⟩,
  ⟨42, "taken[3].payload.param", .state, none⟩,
  ⟨43, "sunk.valid", .pendingSlot, none⟩,
  ⟨44, "sunk.consumed", .pendingSlot, none⟩,
  ⟨45, "sunk.payload.first", .state, none⟩,
  ⟨46, "sunk.payload.last", .state, none⟩,
  ⟨47, "sunk.payload.payload", .state, none⟩,
  ⟨48, "sunk.payload.param", .state, none⟩,
]
def PacketDispatcherCL_actions : List String := ["testbench(PacketDispatcherCL.set_sel)", "testbench(PacketDispatcherCL.enq)", "testbench(PacketDispatcherCL.deq[0])", "testbench(PacketDispatcherCL.deq[1])", "testbench(PacketDispatcherCL.deq[2])", "testbench(PacketDispatcherCL.deq[3])", "testbench(PacketDispatcherCL.peek[0])", "testbench(PacketDispatcherCL.peek[1])", "testbench(PacketDispatcherCL.peek[2])", "testbench(PacketDispatcherCL.peek[3])", "testbench(PacketDispatcherCL.route)", "PacketDispatcherCL.sink_invalid"]
def PacketDispatcherCL_edges : List Edge := [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 11), (11, 2), (11, 3), (11, 4), (11, 5)]
def PacketDispatcherCL_order : List Nat := [1, 0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10]
def PacketDispatcherCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if true then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0]
private def PacketDispatcherCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def PacketDispatcherCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x65 := (env[0]! != 0)
  let x66 := (env[43]! != 0)
  let x67 := ((env[43]! != 0) && (env[46]! != 0))
  let x68 := 0
  let x69 := (if (env[19]! != 0) then true else x66)
  let x70 := (if (env[19]! != 0) then (env[22]! != 0) else x67)
  let x71 := ((x68 + 1) % 18446744073709551616)
  let x72 := (if (env[25]! != 0) then true else x69)
  let x73 := (if (env[25]! != 0) then (env[28]! != 0) else x70)
  let x74 := ((x71 + 1) % 18446744073709551616)
  let x75 := (if (env[31]! != 0) then true else x72)
  let x76 := (if (env[31]! != 0) then (env[34]! != 0) else x73)
  let x77 := ((x74 + 1) % 18446744073709551616)
  let x78 := (if (env[37]! != 0) then true else x75)
  let x79 := (if (env[37]! != 0) then (env[40]! != 0) else x76)
  let x80 := ((x77 + 1) % 18446744073709551616)
  let x81 := ((4 / 1) % 4294967296)
  let x82 := (env[14]! != 0)
  let x83 := 0
  let x84 := (if (env[6]! != 0) then ((x83 / 1) % 4294967296) else x81)
  let x85 := (if (env[6]! != 0) then true else x82)
  let x86 := ((x83 + 1) % 18446744073709551616)
  let x87 := (if (env[8]! != 0) then ((x86 / 1) % 4294967296) else x84)
  let x88 := (if (env[8]! != 0) then true else x85)
  let x89 := ((x86 + 1) % 18446744073709551616)
  let x90 := (if (env[10]! != 0) then ((x89 / 1) % 4294967296) else x87)
  let x91 := (if (env[10]! != 0) then true else x88)
  let x92 := ((x89 + 1) % 18446744073709551616)
  let x93 := (if (env[12]! != 0) then ((x92 / 1) % 4294967296) else x90)
  let x94 := (if (env[12]! != 0) then true else x91)
  let x95 := ((x92 + 1) % 18446744073709551616)
  let x96 := (if (env[18]! != 0) then (env[17]! % 4294967296) else x93)
  let x97 := (if (env[18]! != 0) then true else x94)
  let x98 := (env[16]! != 0)
  let x99 := (if x79 then true else (env[16]! != 0))
  let x100 := (if ((!x79) && x78) then false else x99)
  let x101 := (if x79 then false else (env[18]! != 0))
  let x102 := ((!x79) && x98 && x65 && (!x101) && x97)
  let x103 := (if x102 then x96 else (env[17]! % 4294967296))
  let x104 := (if x102 then true else x101)
  let x105 := 0
  let x106 := (if (env[6]! != 0) then true else (env[7]! != 0))
  let x107 := ((x105 + 1) % 18446744073709551616)
  let x108 := (if (env[8]! != 0) then true else (env[9]! != 0))
  let x109 := ((x107 + 1) % 18446744073709551616)
  let x110 := (if (env[10]! != 0) then true else (env[11]! != 0))
  let x111 := ((x109 + 1) % 18446744073709551616)
  let x112 := (if (env[12]! != 0) then true else (env[13]! != 0))
  let x113 := ((x111 + 1) % 18446744073709551616)
  let x114 := (if (env[14]! != 0) then true else (env[15]! != 0))
  let x115 := 0
  let x116 := (if (env[19]! != 0) then true else (env[20]! != 0))
  let x117 := ((x115 + 1) % 18446744073709551616)
  let x118 := (if (env[25]! != 0) then true else (env[26]! != 0))
  let x119 := ((x117 + 1) % 18446744073709551616)
  let x120 := (if (env[31]! != 0) then true else (env[32]! != 0))
  let x121 := ((x119 + 1) % 18446744073709551616)
  let x122 := (if (env[37]! != 0) then true else (env[38]! != 0))
  let x123 := ((x121 + 1) % 18446744073709551616)
  let x124 := (if (env[43]! != 0) then true else (env[44]! != 0))
  let x125 := (if x78 then true else (env[1]! != 0))
  let x126 := (if x125 then false else (env[0]! != 0))
  let x127 := (if x125 then false else x125)
  let x128 := (if x106 then false else (env[6]! != 0))
  env |>.push (if x65 then 1 else 0) |>.push (if x66 then 1 else 0) |>.push (if x67 then 1 else 0) |>.push x68 |>.push (if x69 then 1 else 0) |>.push (if x70 then 1 else 0) |>.push x71 |>.push (if x72 then 1 else 0) |>.push (if x73 then 1 else 0) |>.push x74 |>.push (if x75 then 1 else 0) |>.push (if x76 then 1 else 0) |>.push x77 |>.push (if x78 then 1 else 0) |>.push (if x79 then 1 else 0) |>.push x80 |>.push x81 |>.push (if x82 then 1 else 0) |>.push x83 |>.push x84 |>.push (if x85 then 1 else 0) |>.push x86 |>.push x87 |>.push (if x88 then 1 else 0) |>.push x89 |>.push x90 |>.push (if x91 then 1 else 0) |>.push x92 |>.push x93 |>.push (if x94 then 1 else 0) |>.push x95 |>.push x96 |>.push (if x97 then 1 else 0) |>.push (if x98 then 1 else 0) |>.push (if x99 then 1 else 0) |>.push (if x100 then 1 else 0) |>.push (if x101 then 1 else 0) |>.push (if x102 then 1 else 0) |>.push x103 |>.push (if x104 then 1 else 0) |>.push x105 |>.push (if x106 then 1 else 0) |>.push x107 |>.push (if x108 then 1 else 0) |>.push x109 |>.push (if x110 then 1 else 0) |>.push x111 |>.push (if x112 then 1 else 0) |>.push x113 |>.push (if x114 then 1 else 0) |>.push x115 |>.push (if x116 then 1 else 0) |>.push x117 |>.push (if x118 then 1 else 0) |>.push x119 |>.push (if x120 then 1 else 0) |>.push x121 |>.push (if x122 then 1 else 0) |>.push x123 |>.push (if x124 then 1 else 0) |>.push (if x125 then 1 else 0) |>.push (if x126 then 1 else 0) |>.push (if x127 then 1 else 0) |>.push (if x128 then 1 else 0)
private def PacketDispatcherCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x129 := (if (env[106]! != 0) then false else (env[106]! != 0))
  let x130 := (if (env[108]! != 0) then false else (env[8]! != 0))
  let x131 := (if (env[108]! != 0) then false else (env[108]! != 0))
  let x132 := (if (env[110]! != 0) then false else (env[10]! != 0))
  let x133 := (if (env[110]! != 0) then false else (env[110]! != 0))
  let x134 := (if (env[112]! != 0) then false else (env[12]! != 0))
  let x135 := (if (env[112]! != 0) then false else (env[112]! != 0))
  let x136 := (if (env[114]! != 0) then false else (env[14]! != 0))
  let x137 := (if (env[114]! != 0) then false else (env[114]! != 0))
  let x138 := (if (env[116]! != 0) then false else (env[19]! != 0))
  let x139 := (if (env[116]! != 0) then false else (env[116]! != 0))
  let x140 := (if (env[118]! != 0) then false else (env[25]! != 0))
  let x141 := (if (env[118]! != 0) then false else (env[118]! != 0))
  let x142 := (if (env[120]! != 0) then false else (env[31]! != 0))
  let x143 := (if (env[120]! != 0) then false else (env[120]! != 0))
  let x144 := (if (env[122]! != 0) then false else (env[37]! != 0))
  let x145 := (if (env[122]! != 0) then false else (env[122]! != 0))
  let x146 := (if (env[124]! != 0) then false else (env[43]! != 0))
  let x147 := (if (env[124]! != 0) then false else (env[124]! != 0))
  let x148 := (env[50]! != 0)
  let x149 := (env[51]! != 0)
  let x150 := (env[53]! % 18446744073709551616)
  let x151 := (env[52]! % 18446744073709551616)
  let x152 := (if (env[49]! != 0) then true else (env[126]! != 0))
  let x153 := (if (env[49]! != 0) then false else (env[127]! != 0))
  let x154 := (if (env[49]! != 0) then x148 else (env[2]! != 0))
  let x155 := (if (env[49]! != 0) then x149 else (env[3]! != 0))
  let x156 := (if (env[49]! != 0) then x150 else (env[5]! % 18446744073709551616))
  let x157 := (if (env[49]! != 0) then x151 else (env[4]! % 18446744073709551616))
  let x158 := (env[55]! % 4294967296)
  let x159 := ((env[54]! != 0) && (4 == 1))
  let x160 := (if x159 then true else (env[128]! != 0))
  let x161 := (if x159 then false else x129)
  let x162 := ((env[54]! != 0) && (!(4 == 1)) && (x158 < 4) && (x158 == 0))
  let x163 := (if x162 then true else x160)
  let x164 := (if x162 then false else x161)
  let x165 := ((env[54]! != 0) && (!(4 == 1)) && (x158 < 4) && (x158 == 1))
  let x166 := (if x165 then true else x130)
  let x167 := (if x165 then false else x131)
  let x168 := ((env[54]! != 0) && (!(4 == 1)) && (x158 < 4) && (x158 == 2))
  let x169 := (if x168 then true else x132)
  let x170 := (if x168 then false else x133)
  let x171 := ((env[54]! != 0) && (!(4 == 1)) && (x158 < 4) && (x158 == 3))
  let x172 := (if x171 then true else x134)
  let x173 := (if x171 then false else x135)
  let x174 := (!(x158 < 4))
  let x175 := ((env[54]! != 0) && (!(4 == 1)) && x174)
  let x176 := (if x175 then true else x136)
  let x177 := (if x175 then false else x137)
  let x178 := (((env[104]! != 0) && ((env[103]! % 4294967296) >= 4)) || ((!(env[104]! != 0)) && x176))
  let x179 := x154
  let x180 := x155
  let x181 := x156
  let x182 := x157
  let x183 := (if (x178 && x152) then true else x146)
  let x184 := (if (x178 && x152) then false else x147)
  let x185 := (if (x178 && x152) then x179 else (env[45]! != 0))
  let x186 := (if (x178 && x152) then x180 else (env[46]! != 0))
  let x187 := (if (x178 && x152) then x181 else (env[48]! % 18446744073709551616))
  let x188 := (if (x178 && x152) then x182 else (env[47]! % 18446744073709551616))
  let x189 := 0
  let x190 := x154
  let x191 := x155
  let x192 := x156
  env |>.push (if x129 then 1 else 0) |>.push (if x130 then 1 else 0) |>.push (if x131 then 1 else 0) |>.push (if x132 then 1 else 0) |>.push (if x133 then 1 else 0) |>.push (if x134 then 1 else 0) |>.push (if x135 then 1 else 0) |>.push (if x136 then 1 else 0) |>.push (if x137 then 1 else 0) |>.push (if x138 then 1 else 0) |>.push (if x139 then 1 else 0) |>.push (if x140 then 1 else 0) |>.push (if x141 then 1 else 0) |>.push (if x142 then 1 else 0) |>.push (if x143 then 1 else 0) |>.push (if x144 then 1 else 0) |>.push (if x145 then 1 else 0) |>.push (if x146 then 1 else 0) |>.push (if x147 then 1 else 0) |>.push (if x148 then 1 else 0) |>.push (if x149 then 1 else 0) |>.push x150 |>.push x151 |>.push (if x152 then 1 else 0) |>.push (if x153 then 1 else 0) |>.push (if x154 then 1 else 0) |>.push (if x155 then 1 else 0) |>.push x156 |>.push x157 |>.push x158 |>.push (if x159 then 1 else 0) |>.push (if x160 then 1 else 0) |>.push (if x161 then 1 else 0) |>.push (if x162 then 1 else 0) |>.push (if x163 then 1 else 0) |>.push (if x164 then 1 else 0) |>.push (if x165 then 1 else 0) |>.push (if x166 then 1 else 0) |>.push (if x167 then 1 else 0) |>.push (if x168 then 1 else 0) |>.push (if x169 then 1 else 0) |>.push (if x170 then 1 else 0) |>.push (if x171 then 1 else 0) |>.push (if x172 then 1 else 0) |>.push (if x173 then 1 else 0) |>.push (if x174 then 1 else 0) |>.push (if x175 then 1 else 0) |>.push (if x176 then 1 else 0) |>.push (if x177 then 1 else 0) |>.push (if x178 then 1 else 0) |>.push (if x179 then 1 else 0) |>.push (if x180 then 1 else 0) |>.push x181 |>.push x182 |>.push (if x183 then 1 else 0) |>.push (if x184 then 1 else 0) |>.push (if x185 then 1 else 0) |>.push (if x186 then 1 else 0) |>.push x187 |>.push x188 |>.push x189 |>.push (if x190 then 1 else 0) |>.push (if x191 then 1 else 0) |>.push x192
private def PacketDispatcherCL_chunk2 (env cseEnv : Array Nat) : Array Nat :=
  let x193 := (env[157]! % 18446744073709551616)
  let x194 := (if (env[56]! != 0) then true else (env[138]! != 0))
  let x195 := (if (env[56]! != 0) then false else (env[139]! != 0))
  let x196 := (if (env[56]! != 0) then (env[190]! != 0) else (env[21]! != 0))
  let x197 := (if (env[56]! != 0) then (env[191]! != 0) else (env[22]! != 0))
  let x198 := (if (env[56]! != 0) then (env[192]! % 18446744073709551616) else (env[24]! % 18446744073709551616))
  let x199 := (if (env[56]! != 0) then x193 else (env[23]! % 18446744073709551616))
  let x200 := 1
  let x201 := (env[154]! != 0)
  let x202 := (env[155]! != 0)
  let x203 := (env[156]! % 18446744073709551616)
  let x204 := (env[157]! % 18446744073709551616)
  let x205 := (if (env[57]! != 0) then true else (env[140]! != 0))
  let x206 := (if (env[57]! != 0) then false else (env[141]! != 0))
  let x207 := (if (env[57]! != 0) then x201 else (env[27]! != 0))
  let x208 := (if (env[57]! != 0) then x202 else (env[28]! != 0))
  let x209 := (if (env[57]! != 0) then x203 else (env[30]! % 18446744073709551616))
  let x210 := (if (env[57]! != 0) then x204 else (env[29]! % 18446744073709551616))
  let x211 := 2
  let x212 := (env[154]! != 0)
  let x213 := (env[155]! != 0)
  let x214 := (env[156]! % 18446744073709551616)
  let x215 := (env[157]! % 18446744073709551616)
  let x216 := (if (env[58]! != 0) then true else (env[142]! != 0))
  let x217 := (if (env[58]! != 0) then false else (env[143]! != 0))
  let x218 := (if (env[58]! != 0) then x212 else (env[33]! != 0))
  let x219 := (if (env[58]! != 0) then x213 else (env[34]! != 0))
  let x220 := (if (env[58]! != 0) then x214 else (env[36]! % 18446744073709551616))
  let x221 := (if (env[58]! != 0) then x215 else (env[35]! % 18446744073709551616))
  let x222 := 3
  let x223 := (env[154]! != 0)
  let x224 := (env[155]! != 0)
  let x225 := (env[156]! % 18446744073709551616)
  let x226 := (env[157]! % 18446744073709551616)
  let x227 := (if (env[59]! != 0) then true else (env[144]! != 0))
  let x228 := (if (env[59]! != 0) then false else (env[145]! != 0))
  let x229 := (if (env[59]! != 0) then x223 else (env[39]! != 0))
  let x230 := (if (env[59]! != 0) then x224 else (env[40]! != 0))
  let x231 := (if (env[59]! != 0) then x225 else (env[42]! % 18446744073709551616))
  let x232 := (if (env[59]! != 0) then x226 else (env[41]! % 18446744073709551616))
  let x233 := 0
  let x234 := 1
  let x235 := 2
  let x236 := 3
  let x237 := ((4 / 1) % 4294967296)
  let x238 := 0
  let x239 := (if ((env[64]! != 0) && (!(env[104]! != 0)) && (env[163]! != 0)) then ((x238 / 1) % 4294967296) else x237)
  let x240 := (if ((env[64]! != 0) && (!(env[104]! != 0))) then ((x238 + 1) % 18446744073709551616) else x238)
  let x241 := (if ((env[64]! != 0) && (!(env[104]! != 0)) && (env[166]! != 0)) then ((x240 / 1) % 4294967296) else x239)
  let x242 := (if ((env[64]! != 0) && (!(env[104]! != 0))) then ((x240 + 1) % 18446744073709551616) else x240)
  let x243 := (if ((env[64]! != 0) && (!(env[104]! != 0)) && (env[169]! != 0)) then ((x242 / 1) % 4294967296) else x241)
  let x244 := (if ((env[64]! != 0) && (!(env[104]! != 0))) then ((x242 + 1) % 18446744073709551616) else x242)
  let x245 := (if ((env[64]! != 0) && (!(env[104]! != 0)) && (env[172]! != 0)) then ((x244 / 1) % 4294967296) else x243)
  let x246 := (if ((env[64]! != 0) && (!(env[104]! != 0))) then ((x244 + 1) % 18446744073709551616) else x244)
  env |>.push x193 |>.push (if x194 then 1 else 0) |>.push (if x195 then 1 else 0) |>.push (if x196 then 1 else 0) |>.push (if x197 then 1 else 0) |>.push x198 |>.push x199 |>.push x200 |>.push (if x201 then 1 else 0) |>.push (if x202 then 1 else 0) |>.push x203 |>.push x204 |>.push (if x205 then 1 else 0) |>.push (if x206 then 1 else 0) |>.push (if x207 then 1 else 0) |>.push (if x208 then 1 else 0) |>.push x209 |>.push x210 |>.push x211 |>.push (if x212 then 1 else 0) |>.push (if x213 then 1 else 0) |>.push x214 |>.push x215 |>.push (if x216 then 1 else 0) |>.push (if x217 then 1 else 0) |>.push (if x218 then 1 else 0) |>.push (if x219 then 1 else 0) |>.push x220 |>.push x221 |>.push x222 |>.push (if x223 then 1 else 0) |>.push (if x224 then 1 else 0) |>.push x225 |>.push x226 |>.push (if x227 then 1 else 0) |>.push (if x228 then 1 else 0) |>.push (if x229 then 1 else 0) |>.push (if x230 then 1 else 0) |>.push x231 |>.push x232 |>.push x233 |>.push x234 |>.push x235 |>.push x236 |>.push x237 |>.push x238 |>.push x239 |>.push x240 |>.push x241 |>.push x242 |>.push x243 |>.push x244 |>.push x245 |>.push x246
def PacketDispatcherCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := PacketDispatcherCL_cse env
  let env := PacketDispatcherCL_chunk0 env cseEnv
  let env := PacketDispatcherCL_chunk1 env cseEnv
  let env := PacketDispatcherCL_chunk2 env cseEnv
  let cse0 := ((env[19]! != 0) && (0 >= 4))
  let cse1 := ((env[31]! != 0) && (2 >= 4))
  let cse2 := ((env[37]! != 0) && (3 >= 4))
  let cse3 := ((env[25]! != 0) && (1 >= 4))
  let cse4 := ((env[104]! != 0) && ((env[103]! % 4294967296) == (((env[189]! % 18446744073709551616) / 1) % 4294967296)))
  let cse5 := ((env[104]! != 0) && ((env[103]! % 4294967296) == (((env[222]! % 18446744073709551616) / 1) % 4294967296)))
  let cse6 := ((env[104]! != 0) && ((env[103]! % 4294967296) == (((env[200]! % 18446744073709551616) / 1) % 4294967296)))
  let cse7 := ((env[104]! != 0) && ((env[103]! % 4294967296) == (((env[236]! % 18446744073709551616) / 1) % 4294967296)))
  let cse8 := ((env[104]! != 0) && ((env[103]! % 4294967296) == (((env[233]! % 18446744073709551616) / 1) % 4294967296)))
  let cse9 := ((env[104]! != 0) && ((env[103]! % 4294967296) == (((env[211]! % 18446744073709551616) / 1) % 4294967296)))
  let cse10 := ((env[104]! != 0) && ((env[103]! % 4294967296) == (((env[235]! % 18446744073709551616) / 1) % 4294967296)))
  let cse11 := ((env[104]! != 0) && ((env[103]! % 4294967296) == (((env[234]! % 18446744073709551616) / 1) % 4294967296)))
  ([(if (env[152]! != 0) then 1 else 0), (if (env[153]! != 0) then 1 else 0), (if (env[154]! != 0) then 1 else 0), (if (env[155]! != 0) then 1 else 0), (env[157]! % 18446744073709551616), (env[156]! % 18446744073709551616), (if (env[163]! != 0) then 1 else 0), (if (env[164]! != 0) then 1 else 0), (if (env[166]! != 0) then 1 else 0), (if (env[167]! != 0) then 1 else 0), (if (env[169]! != 0) then 1 else 0), (if (env[170]! != 0) then 1 else 0), (if (env[172]! != 0) then 1 else 0), (if (env[173]! != 0) then 1 else 0), (if (env[176]! != 0) then 1 else 0), (if (env[177]! != 0) then 1 else 0), (if (env[100]! != 0) then 1 else 0), (env[103]! % 4294967296), (if (env[104]! != 0) then 1 else 0), (if (env[194]! != 0) then 1 else 0), (if (env[195]! != 0) then 1 else 0), (if (env[196]! != 0) then 1 else 0), (if (env[197]! != 0) then 1 else 0), (env[199]! % 18446744073709551616), (env[198]! % 18446744073709551616), (if (env[205]! != 0) then 1 else 0), (if (env[206]! != 0) then 1 else 0), (if (env[207]! != 0) then 1 else 0), (if (env[208]! != 0) then 1 else 0), (env[210]! % 18446744073709551616), (env[209]! % 18446744073709551616), (if (env[216]! != 0) then 1 else 0), (if (env[217]! != 0) then 1 else 0), (if (env[218]! != 0) then 1 else 0), (if (env[219]! != 0) then 1 else 0), (env[221]! % 18446744073709551616), (env[220]! % 18446744073709551616), (if (env[227]! != 0) then 1 else 0), (if (env[228]! != 0) then 1 else 0), (if (env[229]! != 0) then 1 else 0), (if (env[230]! != 0) then 1 else 0), (env[232]! % 18446744073709551616), (env[231]! % 18446744073709551616), (if (env[183]! != 0) then 1 else 0), (if (env[184]! != 0) then 1 else 0), (if (env[185]! != 0) then 1 else 0), (if (env[186]! != 0) then 1 else 0), (env[188]! % 18446744073709551616), (env[187]! % 18446744073709551616)], [(if (if (env[56]! != 0) then (env[190]! != 0) else false) then 1 else 0), (if (if (env[56]! != 0) then (env[191]! != 0) else false) then 1 else 0), (if (env[56]! != 0) then (env[193]! % 18446744073709551616) else 0), (if (env[56]! != 0) then (env[192]! % 18446744073709551616) else 0), (if (if (env[57]! != 0) then (env[201]! != 0) else false) then 1 else 0), (if (if (env[57]! != 0) then (env[202]! != 0) else false) then 1 else 0), (if (env[57]! != 0) then (env[204]! % 18446744073709551616) else 0), (if (env[57]! != 0) then (env[203]! % 18446744073709551616) else 0), (if (if (env[58]! != 0) then (env[212]! != 0) else false) then 1 else 0), (if (if (env[58]! != 0) then (env[213]! != 0) else false) then 1 else 0), (if (env[58]! != 0) then (env[215]! % 18446744073709551616) else 0), (if (env[58]! != 0) then (env[214]! % 18446744073709551616) else 0), (if (if (env[59]! != 0) then (env[223]! != 0) else false) then 1 else 0), (if (if (env[59]! != 0) then (env[224]! != 0) else false) then 1 else 0), (if (env[59]! != 0) then (env[226]! % 18446744073709551616) else 0), (if (env[59]! != 0) then (env[225]! % 18446744073709551616) else 0), (if (if (env[60]! != 0) then (env[154]! != 0) else false) then 1 else 0), (if (if (env[60]! != 0) then (env[155]! != 0) else false) then 1 else 0), (if (env[60]! != 0) then (env[157]! % 18446744073709551616) else 0), (if (env[60]! != 0) then (env[156]! % 18446744073709551616) else 0), (if (if (env[61]! != 0) then (env[154]! != 0) else false) then 1 else 0), (if (if (env[61]! != 0) then (env[155]! != 0) else false) then 1 else 0), (if (env[61]! != 0) then (env[157]! % 18446744073709551616) else 0), (if (env[61]! != 0) then (env[156]! % 18446744073709551616) else 0), (if (if (env[62]! != 0) then (env[154]! != 0) else false) then 1 else 0), (if (if (env[62]! != 0) then (env[155]! != 0) else false) then 1 else 0), (if (env[62]! != 0) then (env[157]! % 18446744073709551616) else 0), (if (env[62]! != 0) then (env[156]! % 18446744073709551616) else 0), (if (if (env[63]! != 0) then (env[154]! != 0) else false) then 1 else 0), (if (if (env[63]! != 0) then (env[155]! != 0) else false) then 1 else 0), (if (env[63]! != 0) then (env[157]! % 18446744073709551616) else 0), (if (env[63]! != 0) then (env[156]! % 18446744073709551616) else 0), (if (env[64]! != 0) then (if (env[104]! != 0) then (env[103]! % 4294967296) else (env[245]! % 4294967296)) else 0)], [(if (((env[152]! != 0) && (!(env[183]! != 0)) && (!cse4) && (!(env[104]! != 0)) && ((env[189]! % 18446744073709551616) >= 4)) || ((env[152]! != 0) && (!(env[183]! != 0)) && (!cse6) && (!(env[104]! != 0)) && ((env[200]! % 18446744073709551616) >= 4)) || ((env[152]! != 0) && (!(env[183]! != 0)) && (!cse9) && (!(env[104]! != 0)) && ((env[211]! % 18446744073709551616) >= 4)) || ((env[152]! != 0) && (!(env[183]! != 0)) && (!cse5) && (!(env[104]! != 0)) && ((env[222]! % 18446744073709551616) >= 4)) || ((env[152]! != 0) && (!cse8) && (!(env[104]! != 0)) && ((env[233]! % 18446744073709551616) >= 4)) || ((env[152]! != 0) && (!cse11) && (!(env[104]! != 0)) && ((env[234]! % 18446744073709551616) >= 4)) || ((env[152]! != 0) && (!cse10) && (!(env[104]! != 0)) && ((env[235]! % 18446744073709551616) >= 4)) || ((env[152]! != 0) && (!cse7) && (!(env[104]! != 0)) && ((env[236]! % 18446744073709551616) >= 4))) then 1 else 0), (if ((0 >= 4) || cse0 || (1 >= 4) || cse3 || (2 >= 4) || cse1 || (3 >= 4) || cse2 || (0 >= 4) || (1 >= 4) || (2 >= 4) || (3 >= 4) || (0 >= 4) || ((env[6]! != 0) && (0 >= 4)) || (1 >= 4) || ((env[8]! != 0) && (1 >= 4)) || (2 >= 4) || ((env[10]! != 0) && (2 >= 4)) || (3 >= 4) || ((env[12]! != 0) && (3 >= 4)) || (0 >= 4) || cse0 || (1 >= 4) || cse3 || (2 >= 4) || cse1 || (3 >= 4) || cse2 || ((env[54]! != 0) && (4 == 1) && (0 >= 4)) || ((env[54]! != 0) && (!(4 == 1)) && ((env[158]! % 4294967296) < 4) && ((env[158]! % 4294967296) >= 4)) || ((env[56]! != 0) && (0 >= 4)) || ((env[57]! != 0) && (1 >= 4)) || ((env[58]! != 0) && (2 >= 4)) || ((env[59]! != 0) && (3 >= 4)) || ((env[64]! != 0) && (!(env[104]! != 0)) && (0 >= 4)) || ((env[64]! != 0) && (!(env[104]! != 0)) && (1 >= 4)) || ((env[64]! != 0) && (!(env[104]! != 0)) && (2 >= 4)) || ((env[64]! != 0) && (!(env[104]! != 0)) && (3 >= 4))) then 1 else 0), (if (((((env[68]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[68]! % 18446744073709551616)) || ((((env[71]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[71]! % 18446744073709551616)) || ((((env[74]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[74]! % 18446744073709551616)) || ((((env[77]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[77]! % 18446744073709551616)) || ((((env[83]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[83]! % 18446744073709551616)) || ((((env[86]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[86]! % 18446744073709551616)) || ((((env[89]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[89]! % 18446744073709551616)) || ((((env[92]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[92]! % 18446744073709551616)) || ((((env[105]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[105]! % 18446744073709551616)) || ((((env[107]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[107]! % 18446744073709551616)) || ((((env[109]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[109]! % 18446744073709551616)) || ((((env[111]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[111]! % 18446744073709551616)) || ((((env[115]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[115]! % 18446744073709551616)) || ((((env[117]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[117]! % 18446744073709551616)) || ((((env[119]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[119]! % 18446744073709551616)) || ((((env[121]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[121]! % 18446744073709551616)) || ((env[64]! != 0) && (!(env[104]! != 0)) && ((((env[238]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[238]! % 18446744073709551616))) || ((env[64]! != 0) && (!(env[104]! != 0)) && ((((env[240]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[240]! % 18446744073709551616))) || ((env[64]! != 0) && (!(env[104]! != 0)) && ((((env[242]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[242]! % 18446744073709551616))) || ((env[64]! != 0) && (!(env[104]! != 0)) && ((((env[244]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[244]! % 18446744073709551616)))) then 1 else 0), (if (((env[43]! != 0) && (!(env[43]! != 0))) || ((env[19]! != 0) && (!(env[19]! != 0))) || ((env[25]! != 0) && (!(env[25]! != 0))) || ((env[31]! != 0) && (!(env[31]! != 0))) || ((env[37]! != 0) && (!(env[37]! != 0))) || ((env[6]! != 0) && ((!(env[6]! != 0)) || (env[7]! != 0))) || ((env[8]! != 0) && ((!(env[8]! != 0)) || (env[9]! != 0))) || ((env[10]! != 0) && ((!(env[10]! != 0)) || (env[11]! != 0))) || ((env[12]! != 0) && ((!(env[12]! != 0)) || (env[13]! != 0))) || ((env[14]! != 0) && ((!(env[14]! != 0)) || (env[15]! != 0))) || ((env[19]! != 0) && ((!(env[19]! != 0)) || (env[20]! != 0))) || ((env[25]! != 0) && ((!(env[25]! != 0)) || (env[26]! != 0))) || ((env[31]! != 0) && ((!(env[31]! != 0)) || (env[32]! != 0))) || ((env[37]! != 0) && ((!(env[37]! != 0)) || (env[38]! != 0))) || ((env[43]! != 0) && ((!(env[43]! != 0)) || (env[44]! != 0))) || ((env[78]! != 0) && ((!(env[0]! != 0)) || (env[1]! != 0))) || ((env[49]! != 0) && (env[126]! != 0) && (!(env[127]! != 0))) || ((env[54]! != 0) && (4 == 1) && (env[128]! != 0) && (!(env[129]! != 0))) || ((env[54]! != 0) && (!(4 == 1)) && ((env[158]! % 4294967296) < 4) && (if ((env[158]! % 4294967296) == 0) then (env[160]! != 0) else (if ((env[158]! % 4294967296) == 1) then (env[130]! != 0) else (if ((env[158]! % 4294967296) == 2) then (env[132]! != 0) else (env[134]! != 0)))) && (!(if ((env[158]! % 4294967296) == 0) then (env[161]! != 0) else (if ((env[158]! % 4294967296) == 1) then (env[131]! != 0) else (if ((env[158]! % 4294967296) == 2) then (env[133]! != 0) else (env[135]! != 0)))))) || ((env[54]! != 0) && (!(4 == 1)) && (!((env[158]! % 4294967296) < 4)) && (env[136]! != 0) && (!(env[137]! != 0))) || ((env[178]! != 0) && (env[152]! != 0) && (!(env[152]! != 0))) || ((env[178]! != 0) && (env[152]! != 0) && (env[146]! != 0) && (!(env[147]! != 0))) || ((env[56]! != 0) && (!(env[152]! != 0))) || ((env[56]! != 0) && (env[138]! != 0) && (!(env[139]! != 0))) || ((env[57]! != 0) && (!(env[152]! != 0))) || ((env[57]! != 0) && (env[140]! != 0) && (!(env[141]! != 0))) || ((env[58]! != 0) && (!(env[152]! != 0))) || ((env[58]! != 0) && (env[142]! != 0) && (!(env[143]! != 0))) || ((env[59]! != 0) && (!(env[152]! != 0))) || ((env[59]! != 0) && (env[144]! != 0) && (!(env[145]! != 0))) || ((env[60]! != 0) && (!(env[152]! != 0))) || ((env[61]! != 0) && (!(env[152]! != 0))) || ((env[62]! != 0) && (!(env[152]! != 0))) || ((env[63]! != 0) && (!(env[152]! != 0)))) then 1 else 0)], (((!(env[49]! != 0)) || (!(env[126]! != 0)) || (env[127]! != 0)) && ((!(env[54]! != 0)) || (((!(env[128]! != 0)) || (env[129]! != 0)) && ((!(env[128]! != 0)) || (env[129]! != 0)) && ((!(env[130]! != 0)) || (env[131]! != 0)) && ((!(env[132]! != 0)) || (env[133]! != 0)) && ((!(env[134]! != 0)) || (env[135]! != 0)) && ((!(env[136]! != 0)) || (env[137]! != 0)))) && ((!(env[56]! != 0)) || ((env[152]! != 0) && (!(env[183]! != 0)) && (cse4 || ((!(env[104]! != 0)) && (if ((env[189]! % 18446744073709551616) == 0) then (env[163]! != 0) else (if ((env[189]! % 18446744073709551616) == 1) then (env[166]! != 0) else (if ((env[189]! % 18446744073709551616) == 2) then (env[169]! != 0) else (env[172]! != 0)))))) && ((!(env[138]! != 0)) || (env[139]! != 0)))) && ((!(env[57]! != 0)) || ((env[152]! != 0) && (!(env[183]! != 0)) && (cse6 || ((!(env[104]! != 0)) && (if ((env[200]! % 18446744073709551616) == 0) then (env[163]! != 0) else (if ((env[200]! % 18446744073709551616) == 1) then (env[166]! != 0) else (if ((env[200]! % 18446744073709551616) == 2) then (env[169]! != 0) else (env[172]! != 0)))))) && ((!(env[140]! != 0)) || (env[141]! != 0)))) && ((!(env[58]! != 0)) || ((env[152]! != 0) && (!(env[183]! != 0)) && (cse9 || ((!(env[104]! != 0)) && (if ((env[211]! % 18446744073709551616) == 0) then (env[163]! != 0) else (if ((env[211]! % 18446744073709551616) == 1) then (env[166]! != 0) else (if ((env[211]! % 18446744073709551616) == 2) then (env[169]! != 0) else (env[172]! != 0)))))) && ((!(env[142]! != 0)) || (env[143]! != 0)))) && ((!(env[59]! != 0)) || ((env[152]! != 0) && (!(env[183]! != 0)) && (cse5 || ((!(env[104]! != 0)) && (if ((env[222]! % 18446744073709551616) == 0) then (env[163]! != 0) else (if ((env[222]! % 18446744073709551616) == 1) then (env[166]! != 0) else (if ((env[222]! % 18446744073709551616) == 2) then (env[169]! != 0) else (env[172]! != 0)))))) && ((!(env[144]! != 0)) || (env[145]! != 0)))) && ((!(env[60]! != 0)) || ((env[152]! != 0) && (cse8 || ((!(env[104]! != 0)) && (if ((env[233]! % 18446744073709551616) == 0) then (env[163]! != 0) else (if ((env[233]! % 18446744073709551616) == 1) then (env[166]! != 0) else (if ((env[233]! % 18446744073709551616) == 2) then (env[169]! != 0) else (env[172]! != 0)))))))) && ((!(env[61]! != 0)) || ((env[152]! != 0) && (cse11 || ((!(env[104]! != 0)) && (if ((env[234]! % 18446744073709551616) == 0) then (env[163]! != 0) else (if ((env[234]! % 18446744073709551616) == 1) then (env[166]! != 0) else (if ((env[234]! % 18446744073709551616) == 2) then (env[169]! != 0) else (env[172]! != 0)))))))) && ((!(env[62]! != 0)) || ((env[152]! != 0) && (cse10 || ((!(env[104]! != 0)) && (if ((env[235]! % 18446744073709551616) == 0) then (env[163]! != 0) else (if ((env[235]! % 18446744073709551616) == 1) then (env[166]! != 0) else (if ((env[235]! % 18446744073709551616) == 2) then (env[169]! != 0) else (env[172]! != 0)))))))) && ((!(env[63]! != 0)) || ((env[152]! != 0) && (cse7 || ((!(env[104]! != 0)) && (if ((env[236]! % 18446744073709551616) == 0) then (env[163]! != 0) else (if ((env[236]! % 18446744073709551616) == 1) then (env[166]! != 0) else (if ((env[236]! % 18446744073709551616) == 2) then (env[169]! != 0) else (env[172]! != 0))))))))))
private def PacketDispatcherCL_commitBody_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x65 := (reads[0]! != 0)
  let x66 := (reads[27]! != 0)
  let x67 := ((reads[27]! != 0) && (reads[29]! != 0))
  let x69 := (if (reads[15]! != 0) then true else x66)
  let x70 := (if (reads[15]! != 0) then (reads[17]! != 0) else x67)
  let x72 := (if (reads[18]! != 0) then true else x69)
  let x73 := (if (reads[18]! != 0) then (reads[20]! != 0) else x70)
  let x75 := (if (reads[21]! != 0) then true else x72)
  let x76 := (if (reads[21]! != 0) then (reads[23]! != 0) else x73)
  let x78 := (if (reads[24]! != 0) then true else x75)
  let x79 := (if (reads[24]! != 0) then (reads[26]! != 0) else x76)
  let x81 := ((4 / 1) % 4294967296)
  let x82 := (reads[10]! != 0)
  let x83 := 0
  let x84 := (if (reads[2]! != 0) then ((x83 / 1) % 4294967296) else x81)
  let x85 := (if (reads[2]! != 0) then true else x82)
  let x86 := ((x83 + 1) % 18446744073709551616)
  let x87 := (if (reads[4]! != 0) then ((x86 / 1) % 4294967296) else x84)
  let x88 := (if (reads[4]! != 0) then true else x85)
  let x89 := ((x86 + 1) % 18446744073709551616)
  let x90 := (if (reads[6]! != 0) then ((x89 / 1) % 4294967296) else x87)
  let x91 := (if (reads[6]! != 0) then true else x88)
  let x92 := ((x89 + 1) % 18446744073709551616)
  let x93 := (if (reads[8]! != 0) then ((x92 / 1) % 4294967296) else x90)
  let x94 := (if (reads[8]! != 0) then true else x91)
  let x96 := (if (reads[14]! != 0) then (reads[13]! % 4294967296) else x93)
  let x97 := (if (reads[14]! != 0) then true else x94)
  let x98 := (reads[12]! != 0)
  let x99 := (if x79 then true else (reads[12]! != 0))
  let x100 := (if ((!x79) && x78) then false else x99)
  let x101 := (if x79 then false else (reads[14]! != 0))
  let x102 := ((!x79) && x98 && x65 && (!x101) && x97)
  let x103 := (if x102 then x96 else (reads[13]! % 4294967296))
  let x104 := (if x102 then true else x101)
  let x106 := (if (reads[2]! != 0) then true else (reads[3]! != 0))
  let x108 := (if (reads[4]! != 0) then true else (reads[5]! != 0))
  let x110 := (if (reads[6]! != 0) then true else (reads[7]! != 0))
  let x112 := (if (reads[8]! != 0) then true else (reads[9]! != 0))
  let x114 := (if (reads[10]! != 0) then true else (reads[11]! != 0))
  let x116 := (if (reads[15]! != 0) then true else (reads[16]! != 0))
  let x118 := (if (reads[18]! != 0) then true else (reads[19]! != 0))
  let x120 := (if (reads[21]! != 0) then true else (reads[22]! != 0))
  let x122 := (if (reads[24]! != 0) then true else (reads[25]! != 0))
  let x124 := (if (reads[27]! != 0) then true else (reads[28]! != 0))
  let x125 := (if x78 then true else (reads[1]! != 0))
  let x126 := (if x125 then false else (reads[0]! != 0))
  let x127 := (if x125 then false else x125)
  let x128 := (if x106 then false else (reads[2]! != 0))
  env |>.push (if x65 then 1 else 0) |>.push (if x66 then 1 else 0) |>.push (if x67 then 1 else 0) |>.push (if x69 then 1 else 0) |>.push (if x70 then 1 else 0) |>.push (if x72 then 1 else 0) |>.push (if x73 then 1 else 0) |>.push (if x75 then 1 else 0) |>.push (if x76 then 1 else 0) |>.push (if x78 then 1 else 0) |>.push (if x79 then 1 else 0) |>.push x81 |>.push (if x82 then 1 else 0) |>.push x83 |>.push x84 |>.push (if x85 then 1 else 0) |>.push x86 |>.push x87 |>.push (if x88 then 1 else 0) |>.push x89 |>.push x90 |>.push (if x91 then 1 else 0) |>.push x92 |>.push x93 |>.push (if x94 then 1 else 0) |>.push x96 |>.push (if x97 then 1 else 0) |>.push (if x98 then 1 else 0) |>.push (if x99 then 1 else 0) |>.push (if x100 then 1 else 0) |>.push (if x101 then 1 else 0) |>.push (if x102 then 1 else 0) |>.push x103 |>.push (if x104 then 1 else 0) |>.push (if x106 then 1 else 0) |>.push (if x108 then 1 else 0) |>.push (if x110 then 1 else 0) |>.push (if x112 then 1 else 0) |>.push (if x114 then 1 else 0) |>.push (if x116 then 1 else 0) |>.push (if x118 then 1 else 0) |>.push (if x120 then 1 else 0) |>.push (if x122 then 1 else 0) |>.push (if x124 then 1 else 0) |>.push (if x125 then 1 else 0) |>.push (if x126 then 1 else 0) |>.push (if x127 then 1 else 0) |>.push (if x128 then 1 else 0)
private def PacketDispatcherCL_commitBody_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x129 := (if (env[34]! != 0) then false else (env[34]! != 0))
  let x130 := (if (env[35]! != 0) then false else (reads[4]! != 0))
  let x131 := (if (env[35]! != 0) then false else (env[35]! != 0))
  let x132 := (if (env[36]! != 0) then false else (reads[6]! != 0))
  let x133 := (if (env[36]! != 0) then false else (env[36]! != 0))
  let x134 := (if (env[37]! != 0) then false else (reads[8]! != 0))
  let x135 := (if (env[37]! != 0) then false else (env[37]! != 0))
  let x136 := (if (env[38]! != 0) then false else (reads[10]! != 0))
  let x137 := (if (env[38]! != 0) then false else (env[38]! != 0))
  let x138 := (if (env[39]! != 0) then false else (reads[15]! != 0))
  let x139 := (if (env[39]! != 0) then false else (env[39]! != 0))
  let x140 := (if (env[40]! != 0) then false else (reads[18]! != 0))
  let x141 := (if (env[40]! != 0) then false else (env[40]! != 0))
  let x142 := (if (env[41]! != 0) then false else (reads[21]! != 0))
  let x143 := (if (env[41]! != 0) then false else (env[41]! != 0))
  let x144 := (if (env[42]! != 0) then false else (reads[24]! != 0))
  let x145 := (if (env[42]! != 0) then false else (env[42]! != 0))
  let x146 := (if (env[43]! != 0) then false else (reads[27]! != 0))
  let x147 := (if (env[43]! != 0) then false else (env[43]! != 0))
  env |>.push (if x129 then 1 else 0) |>.push (if x130 then 1 else 0) |>.push (if x131 then 1 else 0) |>.push (if x132 then 1 else 0) |>.push (if x133 then 1 else 0) |>.push (if x134 then 1 else 0) |>.push (if x135 then 1 else 0) |>.push (if x136 then 1 else 0) |>.push (if x137 then 1 else 0) |>.push (if x138 then 1 else 0) |>.push (if x139 then 1 else 0) |>.push (if x140 then 1 else 0) |>.push (if x141 then 1 else 0) |>.push (if x142 then 1 else 0) |>.push (if x143 then 1 else 0) |>.push (if x144 then 1 else 0) |>.push (if x145 then 1 else 0) |>.push (if x146 then 1 else 0) |>.push (if x147 then 1 else 0)
def PacketDispatcherCL_commitBody : ActionBody where
  name := "PacketDispatcherCL.commit"
  reads := [0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 25, 26, 28, 31, 32, 34, 37, 38, 40, 43, 44, 46]
  writes := [0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 25, 26, 31, 32, 37, 38, 43, 44]
  runReads := (fun reads =>
    let env := PacketDispatcherCL_commitBody_chunk0 reads #[]
    let env := PacketDispatcherCL_commitBody_chunk1 reads env
    [(if (env[45]! != 0) then 1 else 0), (if (env[46]! != 0) then 1 else 0), (if (env[47]! != 0) then 1 else 0), (if (env[48]! != 0) then 1 else 0), (if (env[49]! != 0) then 1 else 0), (if (env[50]! != 0) then 1 else 0), (if (env[51]! != 0) then 1 else 0), (if (env[52]! != 0) then 1 else 0), (if (env[53]! != 0) then 1 else 0), (if (env[54]! != 0) then 1 else 0), (if (env[55]! != 0) then 1 else 0), (if (env[56]! != 0) then 1 else 0), (if (env[29]! != 0) then 1 else 0), (env[32]! % 4294967296), (if (env[33]! != 0) then 1 else 0), (if (env[57]! != 0) then 1 else 0), (if (env[58]! != 0) then 1 else 0), (if (env[59]! != 0) then 1 else 0), (if (env[60]! != 0) then 1 else 0), (if (env[61]! != 0) then 1 else 0), (if (env[62]! != 0) then 1 else 0), (if (env[63]! != 0) then 1 else 0), (if (env[64]! != 0) then 1 else 0), (if (env[65]! != 0) then 1 else 0), (if (env[66]! != 0) then 1 else 0)])
def PacketDispatcherCL_actionBodies : List ActionBody := [
  { name := "testbench(PacketDispatcherCL.set_sel)",
    reads := [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 54, 55],
    writes := [6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    runReads := (fun reads =>
    let x158 := (reads[11]! % 4294967296)
    let x102 := ((reads[10]! != 0) && (4 == 1))
    let x160 := (if x102 then true else (reads[0]! != 0))
    let x161 := (if x102 then false else (reads[1]! != 0))
    let x159 := ((reads[10]! != 0) && (!(4 == 1)) && (x158 < 4) && (x158 == 0))
    let x163 := (if x159 then true else x160)
    let x164 := (if x159 then false else x161)
    let x162 := ((reads[10]! != 0) && (!(4 == 1)) && (x158 < 4) && (x158 == 1))
    let x166 := (if x162 then true else (reads[2]! != 0))
    let x167 := (if x162 then false else (reads[3]! != 0))
    let x165 := ((reads[10]! != 0) && (!(4 == 1)) && (x158 < 4) && (x158 == 2))
    let x169 := (if x165 then true else (reads[4]! != 0))
    let x170 := (if x165 then false else (reads[5]! != 0))
    let x168 := ((reads[10]! != 0) && (!(4 == 1)) && (x158 < 4) && (x158 == 3))
    let x172 := (if x168 then true else (reads[6]! != 0))
    let x173 := (if x168 then false else (reads[7]! != 0))
    let x171 := (!(x158 < 4))
    let x174 := ((reads[10]! != 0) && (!(4 == 1)) && x171)
    let x176 := (if x174 then true else (reads[8]! != 0))
    let x177 := (if x174 then false else (reads[9]! != 0))
    [(if x163 then 1 else 0), (if x164 then 1 else 0), (if x166 then 1 else 0), (if x167 then 1 else 0), (if x169 then 1 else 0), (if x170 then 1 else 0), (if x172 then 1 else 0), (if x173 then 1 else 0), (if x176 then 1 else 0), (if x177 then 1 else 0)]) },
  { name := "testbench(PacketDispatcherCL.enq)",
    reads := [0, 1, 2, 3, 4, 5, 49, 50, 51, 52, 53],
    writes := [0, 1, 2, 3, 4, 5],
    runReads := (fun reads =>
    let x148 := (reads[7]! != 0)
    let x149 := (reads[8]! != 0)
    let x150 := (reads[10]! % 18446744073709551616)
    let x151 := (reads[9]! % 18446744073709551616)
    let x152 := (if (reads[6]! != 0) then true else (reads[0]! != 0))
    let x153 := (if (reads[6]! != 0) then false else (reads[1]! != 0))
    let x154 := (if (reads[6]! != 0) then x148 else (reads[2]! != 0))
    let x155 := (if (reads[6]! != 0) then x149 else (reads[3]! != 0))
    let x156 := (if (reads[6]! != 0) then x150 else (reads[5]! % 18446744073709551616))
    let x157 := (if (reads[6]! != 0) then x151 else (reads[4]! % 18446744073709551616))
    [(if x152 then 1 else 0), (if x153 then 1 else 0), (if x154 then 1 else 0), (if x155 then 1 else 0), x157, x156]) },
  { name := "testbench(PacketDispatcherCL.deq[0])",
    reads := [2, 3, 4, 5, 19, 20, 21, 22, 23, 24, 56],
    writes := [19, 20, 21, 22, 23, 24, 65, 66, 67, 68],
    runReads := (fun reads =>
    let x190 := (reads[0]! != 0)
    let x191 := (reads[1]! != 0)
    let x192 := (reads[3]! % 18446744073709551616)
    let x193 := (reads[2]! % 18446744073709551616)
    let x194 := (if (reads[10]! != 0) then true else (reads[4]! != 0))
    let x195 := (if (reads[10]! != 0) then false else (reads[5]! != 0))
    let x196 := (if (reads[10]! != 0) then x190 else (reads[6]! != 0))
    let x197 := (if (reads[10]! != 0) then x191 else (reads[7]! != 0))
    let x198 := (if (reads[10]! != 0) then x192 else (reads[9]! % 18446744073709551616))
    let x199 := (if (reads[10]! != 0) then x193 else (reads[8]! % 18446744073709551616))
    [(if x194 then 1 else 0), (if x195 then 1 else 0), (if x196 then 1 else 0), (if x197 then 1 else 0), x199, x198, (if (if (reads[10]! != 0) then x190 else false) then 1 else 0), (if (if (reads[10]! != 0) then x191 else false) then 1 else 0), (if (reads[10]! != 0) then x193 else 0), (if (reads[10]! != 0) then x192 else 0)]) },
  { name := "testbench(PacketDispatcherCL.deq[1])",
    reads := [2, 3, 4, 5, 25, 26, 27, 28, 29, 30, 57],
    writes := [25, 26, 27, 28, 29, 30, 69, 70, 71, 72],
    runReads := (fun reads =>
    let x201 := (reads[0]! != 0)
    let x202 := (reads[1]! != 0)
    let x203 := (reads[3]! % 18446744073709551616)
    let x204 := (reads[2]! % 18446744073709551616)
    let x205 := (if (reads[10]! != 0) then true else (reads[4]! != 0))
    let x206 := (if (reads[10]! != 0) then false else (reads[5]! != 0))
    let x207 := (if (reads[10]! != 0) then x201 else (reads[6]! != 0))
    let x208 := (if (reads[10]! != 0) then x202 else (reads[7]! != 0))
    let x209 := (if (reads[10]! != 0) then x203 else (reads[9]! % 18446744073709551616))
    let x210 := (if (reads[10]! != 0) then x204 else (reads[8]! % 18446744073709551616))
    [(if x205 then 1 else 0), (if x206 then 1 else 0), (if x207 then 1 else 0), (if x208 then 1 else 0), x210, x209, (if (if (reads[10]! != 0) then x201 else false) then 1 else 0), (if (if (reads[10]! != 0) then x202 else false) then 1 else 0), (if (reads[10]! != 0) then x204 else 0), (if (reads[10]! != 0) then x203 else 0)]) },
  { name := "testbench(PacketDispatcherCL.deq[2])",
    reads := [2, 3, 4, 5, 31, 32, 33, 34, 35, 36, 58],
    writes := [31, 32, 33, 34, 35, 36, 73, 74, 75, 76],
    runReads := (fun reads =>
    let x212 := (reads[0]! != 0)
    let x213 := (reads[1]! != 0)
    let x214 := (reads[3]! % 18446744073709551616)
    let x215 := (reads[2]! % 18446744073709551616)
    let x216 := (if (reads[10]! != 0) then true else (reads[4]! != 0))
    let x217 := (if (reads[10]! != 0) then false else (reads[5]! != 0))
    let x218 := (if (reads[10]! != 0) then x212 else (reads[6]! != 0))
    let x219 := (if (reads[10]! != 0) then x213 else (reads[7]! != 0))
    let x220 := (if (reads[10]! != 0) then x214 else (reads[9]! % 18446744073709551616))
    let x221 := (if (reads[10]! != 0) then x215 else (reads[8]! % 18446744073709551616))
    [(if x216 then 1 else 0), (if x217 then 1 else 0), (if x218 then 1 else 0), (if x219 then 1 else 0), x221, x220, (if (if (reads[10]! != 0) then x212 else false) then 1 else 0), (if (if (reads[10]! != 0) then x213 else false) then 1 else 0), (if (reads[10]! != 0) then x215 else 0), (if (reads[10]! != 0) then x214 else 0)]) },
  { name := "testbench(PacketDispatcherCL.deq[3])",
    reads := [2, 3, 4, 5, 37, 38, 39, 40, 41, 42, 59],
    writes := [37, 38, 39, 40, 41, 42, 77, 78, 79, 80],
    runReads := (fun reads =>
    let x223 := (reads[0]! != 0)
    let x224 := (reads[1]! != 0)
    let x225 := (reads[3]! % 18446744073709551616)
    let x226 := (reads[2]! % 18446744073709551616)
    let x227 := (if (reads[10]! != 0) then true else (reads[4]! != 0))
    let x228 := (if (reads[10]! != 0) then false else (reads[5]! != 0))
    let x229 := (if (reads[10]! != 0) then x223 else (reads[6]! != 0))
    let x230 := (if (reads[10]! != 0) then x224 else (reads[7]! != 0))
    let x231 := (if (reads[10]! != 0) then x225 else (reads[9]! % 18446744073709551616))
    let x232 := (if (reads[10]! != 0) then x226 else (reads[8]! % 18446744073709551616))
    [(if x227 then 1 else 0), (if x228 then 1 else 0), (if x229 then 1 else 0), (if x230 then 1 else 0), x232, x231, (if (if (reads[10]! != 0) then x223 else false) then 1 else 0), (if (if (reads[10]! != 0) then x224 else false) then 1 else 0), (if (reads[10]! != 0) then x226 else 0), (if (reads[10]! != 0) then x225 else 0)]) },
  { name := "testbench(PacketDispatcherCL.peek[0])",
    reads := [2, 3, 4, 5, 60],
    writes := [81, 82, 83, 84],
    runReads := (fun reads =>
    [(if (if (reads[4]! != 0) then (reads[0]! != 0) else false) then 1 else 0), (if (if (reads[4]! != 0) then (reads[1]! != 0) else false) then 1 else 0), (if (reads[4]! != 0) then (reads[2]! % 18446744073709551616) else 0), (if (reads[4]! != 0) then (reads[3]! % 18446744073709551616) else 0)]) },
  { name := "testbench(PacketDispatcherCL.peek[1])",
    reads := [2, 3, 4, 5, 61],
    writes := [85, 86, 87, 88],
    runReads := (fun reads =>
    [(if (if (reads[4]! != 0) then (reads[0]! != 0) else false) then 1 else 0), (if (if (reads[4]! != 0) then (reads[1]! != 0) else false) then 1 else 0), (if (reads[4]! != 0) then (reads[2]! % 18446744073709551616) else 0), (if (reads[4]! != 0) then (reads[3]! % 18446744073709551616) else 0)]) },
  { name := "testbench(PacketDispatcherCL.peek[2])",
    reads := [2, 3, 4, 5, 62],
    writes := [89, 90, 91, 92],
    runReads := (fun reads =>
    [(if (if (reads[4]! != 0) then (reads[0]! != 0) else false) then 1 else 0), (if (if (reads[4]! != 0) then (reads[1]! != 0) else false) then 1 else 0), (if (reads[4]! != 0) then (reads[2]! % 18446744073709551616) else 0), (if (reads[4]! != 0) then (reads[3]! % 18446744073709551616) else 0)]) },
  { name := "testbench(PacketDispatcherCL.peek[3])",
    reads := [2, 3, 4, 5, 63],
    writes := [93, 94, 95, 96],
    runReads := (fun reads =>
    [(if (if (reads[4]! != 0) then (reads[0]! != 0) else false) then 1 else 0), (if (if (reads[4]! != 0) then (reads[1]! != 0) else false) then 1 else 0), (if (reads[4]! != 0) then (reads[2]! % 18446744073709551616) else 0), (if (reads[4]! != 0) then (reads[3]! % 18446744073709551616) else 0)]) },
  { name := "testbench(PacketDispatcherCL.route)",
    reads := [6, 8, 10, 12, 17, 18, 64],
    writes := [97],
    runReads := (fun reads =>
    let x237 := ((4 / 1) % 4294967296)
    let x238 := 0
    let x239 := (if ((reads[6]! != 0) && (!(reads[5]! != 0)) && (reads[0]! != 0)) then ((x238 / 1) % 4294967296) else x237)
    let x240 := (if ((reads[6]! != 0) && (!(reads[5]! != 0))) then ((x238 + 1) % 18446744073709551616) else x238)
    let x241 := (if ((reads[6]! != 0) && (!(reads[5]! != 0)) && (reads[1]! != 0)) then ((x240 / 1) % 4294967296) else x239)
    let x242 := (if ((reads[6]! != 0) && (!(reads[5]! != 0))) then ((x240 + 1) % 18446744073709551616) else x240)
    let x243 := (if ((reads[6]! != 0) && (!(reads[5]! != 0)) && (reads[2]! != 0)) then ((x242 / 1) % 4294967296) else x241)
    let x244 := (if ((reads[6]! != 0) && (!(reads[5]! != 0))) then ((x242 + 1) % 18446744073709551616) else x242)
    let x245 := (if ((reads[6]! != 0) && (!(reads[5]! != 0)) && (reads[3]! != 0)) then ((x244 / 1) % 4294967296) else x243)
    [(if (reads[6]! != 0) then (if (reads[5]! != 0) then (reads[4]! % 4294967296) else x245) else 0)]) },
  { name := "PacketDispatcherCL.sink_invalid",
    reads := [0, 2, 3, 4, 5, 14, 17, 18, 43, 44, 45, 46, 47, 48],
    writes := [43, 44, 45, 46, 47, 48],
    runReads := (fun reads =>
    let x178 := (((reads[7]! != 0) && ((reads[6]! % 4294967296) >= 4)) || ((!(reads[7]! != 0)) && (reads[5]! != 0)))
    let x179 := (reads[1]! != 0)
    let x180 := (reads[2]! != 0)
    let x181 := (reads[4]! % 18446744073709551616)
    let x182 := (reads[3]! % 18446744073709551616)
    let x183 := (if (x178 && (reads[0]! != 0)) then true else (reads[8]! != 0))
    let x184 := (if (x178 && (reads[0]! != 0)) then false else (reads[9]! != 0))
    let x185 := (if (x178 && (reads[0]! != 0)) then x179 else (reads[10]! != 0))
    let x186 := (if (x178 && (reads[0]! != 0)) then x180 else (reads[11]! != 0))
    let x187 := (if (x178 && (reads[0]! != 0)) then x181 else (reads[13]! % 18446744073709551616))
    let x188 := (if (x178 && (reads[0]! != 0)) then x182 else (reads[12]! % 18446744073709551616))
    [(if x183 then 1 else 0), (if x184 then 1 else 0), (if x185 then 1 else 0), (if x186 then 1 else 0), x188, x187]) },
]
def PacketDispatcherCL_summaries : List (String × Summary) :=
  PacketDispatcherCL_actionBodies.map fun b => (b.name, b.summary)
def PacketDispatcherCL_edgeComplete : Bool :=
  edgeCompleteBool PacketDispatcherCL_actionBodies PacketDispatcherCL_edges
theorem PacketDispatcherCL_edgeComplete_true : PacketDispatcherCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem PacketDispatcherCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (PacketDispatcherCL_actionBodies.map ActionBody.toAction) PacketDispatcherCL_edges o₁)
    (h₂ : isLinearExtension (PacketDispatcherCL_actionBodies.map ActionBody.toAction) PacketDispatcherCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match PacketDispatcherCL_commitBody.toAction.run s with | .ok s' => execSchedule (PacketDispatcherCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match PacketDispatcherCL_commitBody.toAction.run s with | .ok s' => execSchedule (PacketDispatcherCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant PacketDispatcherCL_commitBody PacketDispatcherCL_actionBodies PacketDispatcherCL_edges PacketDispatcherCL_edgeComplete_true h₁ h₂ s
def comp_PacketDispatcherCL : CorpusComp where
  name := "PacketDispatcherCL"
  init := PacketDispatcherCL_init
  step := PacketDispatcherCL_step
  stateNames := ["in_req.valid", "in_req.consumed", "in_req.payload.first", "in_req.payload.last", "in_req.payload.payload", "in_req.payload.param", "sel_mark[0].valid", "sel_mark[0].consumed", "sel_mark[1].valid", "sel_mark[1].consumed", "sel_mark[2].valid", "sel_mark[2].consumed", "sel_mark[3].valid", "sel_mark[3].consumed", "sel_invalid.valid", "sel_invalid.consumed", "first_state", "sel_ongoing", "sel_locked", "taken[0].valid", "taken[0].consumed", "taken[0].payload.first", "taken[0].payload.last", "taken[0].payload.payload", "taken[0].payload.param", "taken[1].valid", "taken[1].consumed", "taken[1].payload.first", "taken[1].payload.last", "taken[1].payload.payload", "taken[1].payload.param", "taken[2].valid", "taken[2].consumed", "taken[2].payload.first", "taken[2].payload.last", "taken[2].payload.payload", "taken[2].payload.param", "taken[3].valid", "taken[3].consumed", "taken[3].payload.first", "taken[3].payload.last", "taken[3].payload.payload", "taken[3].payload.param", "sunk.valid", "sunk.consumed", "sunk.payload.first", "sunk.payload.last", "sunk.payload.payload", "sunk.payload.param"]
  inputNames := ["enq_called", "enq_arg0.first", "enq_arg0.last", "enq_arg0.payload", "enq_arg0.param", "set_sel_called", "set_sel_arg0", "deq_0_called", "deq_1_called", "deq_2_called", "deq_3_called", "peek_0_called", "peek_1_called", "peek_2_called", "peek_3_called", "route_called"]
  outputNames := ["deq_0_ret.first", "deq_0_ret.last", "deq_0_ret.payload", "deq_0_ret.param", "deq_1_ret.first", "deq_1_ret.last", "deq_1_ret.payload", "deq_1_ret.param", "deq_2_ret.first", "deq_2_ret.last", "deq_2_ret.payload", "deq_2_ret.param", "deq_3_ret.first", "deq_3_ret.last", "deq_3_ret.payload", "deq_3_ret.param", "peek_0_ret.first", "peek_0_ret.last", "peek_0_ret.payload", "peek_0_ret.param", "peek_1_ret.first", "peek_1_ret.last", "peek_1_ret.payload", "peek_1_ret.param", "peek_2_ret.first", "peek_2_ret.last", "peek_2_ret.payload", "peek_2_ret.param", "peek_3_ret.first", "peek_3_ret.last", "peek_3_ret.payload", "peek_3_ret.param", "route_ret"]
  obligationNames := ["guard-oob", "oob", "overflow", "slot-lifecycle"]
  leaves := PacketDispatcherCL_leaves
  summaries := PacketDispatcherCL_summaries
  actions := PacketDispatcherCL_actions
  edges := PacketDispatcherCL_edges
  order := PacketDispatcherCL_order
  commitBody := PacketDispatcherCL_commitBody
  actionBodies := PacketDispatcherCL_actionBodies
  extSize := 98
  scheduleTabled := none

end RatchetFormalLean.Corpus
