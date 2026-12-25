import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## PacketArbiterCL: state=35 inputs=23 step=108 schedule=["testbench(PacketArbiterCL.enq[0])", "testbench(PacketArbiterCL.enq[1])", "testbench(PacketArbiterCL.enq[2])", "testbench(PacketArbiterCL.enq[3])", "testbench(PacketArbiterCL.deq)", "testbench(PacketArbiterCL.grant)", "testbench(PacketArbiterCL.peek)"] -/
def PacketArbiterCL_leaves : List Leaf := [
  ⟨0, "req[0].valid", .pendingSlot, none⟩,
  ⟨1, "req[0].consumed", .pendingSlot, none⟩,
  ⟨2, "req[0].payload.first", .state, none⟩,
  ⟨3, "req[0].payload.last", .state, none⟩,
  ⟨4, "req[0].payload.payload", .state, none⟩,
  ⟨5, "req[0].payload.param", .state, none⟩,
  ⟨6, "req[1].valid", .pendingSlot, none⟩,
  ⟨7, "req[1].consumed", .pendingSlot, none⟩,
  ⟨8, "req[1].payload.first", .state, none⟩,
  ⟨9, "req[1].payload.last", .state, none⟩,
  ⟨10, "req[1].payload.payload", .state, none⟩,
  ⟨11, "req[1].payload.param", .state, none⟩,
  ⟨12, "req[2].valid", .pendingSlot, none⟩,
  ⟨13, "req[2].consumed", .pendingSlot, none⟩,
  ⟨14, "req[2].payload.first", .state, none⟩,
  ⟨15, "req[2].payload.last", .state, none⟩,
  ⟨16, "req[2].payload.payload", .state, none⟩,
  ⟨17, "req[2].payload.param", .state, none⟩,
  ⟨18, "req[3].valid", .pendingSlot, none⟩,
  ⟨19, "req[3].consumed", .pendingSlot, none⟩,
  ⟨20, "req[3].payload.first", .state, none⟩,
  ⟨21, "req[3].payload.last", .state, none⟩,
  ⟨22, "req[3].payload.payload", .state, none⟩,
  ⟨23, "req[3].payload.param", .state, none⟩,
  ⟨24, "ongoing[0]", .state, none⟩,
  ⟨25, "ongoing[1]", .state, none⟩,
  ⟨26, "ongoing[2]", .state, none⟩,
  ⟨27, "ongoing[3]", .state, none⟩,
  ⟨28, "grant_state", .state, none⟩,
  ⟨29, "taken.valid", .pendingSlot, none⟩,
  ⟨30, "taken.consumed", .pendingSlot, none⟩,
  ⟨31, "taken.payload.first", .state, none⟩,
  ⟨32, "taken.payload.last", .state, none⟩,
  ⟨33, "taken.payload.payload", .state, none⟩,
  ⟨34, "taken.payload.param", .state, none⟩,
]
def PacketArbiterCL_actions : List String := ["testbench(PacketArbiterCL.enq[0])", "testbench(PacketArbiterCL.enq[1])", "testbench(PacketArbiterCL.enq[2])", "testbench(PacketArbiterCL.enq[3])", "testbench(PacketArbiterCL.deq)", "testbench(PacketArbiterCL.peek)", "testbench(PacketArbiterCL.grant)"]
def PacketArbiterCL_edges : List Edge := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)]
def PacketArbiterCL_order : List Nat := [0, 1, 2, 3, 4, 6, 5]
def PacketArbiterCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0]
private def PacketArbiterCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def PacketArbiterCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x58 := false
  let x59 := false
  let x60 := false
  let x61 := false
  let x62 := 0
  let x63 := ((env[29]! != 0) && ((env[28]! % 4294967296) == x62) && (env[32]! != 0))
  let x64 := (((env[0]! != 0) || (env[24]! != 0)) && (!x63))
  let x65 := ((x62 + 1) % 18446744073709551616)
  let x66 := ((env[29]! != 0) && ((env[28]! % 4294967296) == x65) && (env[32]! != 0))
  let x67 := (((env[6]! != 0) || (env[25]! != 0)) && (!x66))
  let x68 := ((x65 + 1) % 18446744073709551616)
  let x69 := ((env[29]! != 0) && ((env[28]! % 4294967296) == x68) && (env[32]! != 0))
  let x70 := (((env[12]! != 0) || (env[26]! != 0)) && (!x69))
  let x71 := ((x68 + 1) % 18446744073709551616)
  let x72 := ((env[29]! != 0) && ((env[28]! % 4294967296) == x71) && (env[32]! != 0))
  let x73 := (((env[18]! != 0) || (env[27]! != 0)) && (!x72))
  let x74 := ((x71 + 1) % 18446744073709551616)
  let x75 := 0
  let x76 := x64
  let x77 := ((x75 + 1) % 18446744073709551616)
  let x78 := x67
  let x79 := ((x77 + 1) % 18446744073709551616)
  let x80 := x70
  let x81 := ((x79 + 1) % 18446744073709551616)
  let x82 := x73
  let x83 := ((x81 + 1) % 18446744073709551616)
  let x84 := (env[28]! % 4294967296)
  let x85 := 1
  let x86 := (if 4 = 0 then ((x84 + x85) % 18446744073709551616) else ((x84 + x85) % 18446744073709551616) % 4)
  let x87 := (if (x86 == 2) then x70 else x73)
  let x88 := (if (x84 == 2) then x70 else x73)
  let x89 := (if (x86 == 1) then x67 else x87)
  let x90 := (if (x84 == 1) then x67 else x88)
  let x91 := (if (x84 == 0) then x64 else x90)
  let x92 := (if (x86 == 0) then x64 else x89)
  let x93 := (!x91)
  let x94 := (x93 && x92)
  let x95 := (if x94 then ((x86 / 1) % 4294967296) else (env[28]! % 4294967296))
  let x96 := (!x94)
  let x97 := (if (x93 && x96) then ((x85 + 1) % 18446744073709551616) else x85)
  let x98 := (if (x93 && x96 && (x97 < 4) && x96) then (if 4 = 0 then ((x84 + x97) % 18446744073709551616) else ((x84 + x97) % 18446744073709551616) % 4) else x86)
  let x99 := (if (x98 == 2) then x70 else x73)
  let x100 := (if (x98 == 1) then x67 else x99)
  let x101 := (if (x98 == 0) then x64 else x100)
  let x102 := (x93 && x96 && (x97 < 4) && x96 && x101 && x96)
  let x103 := (if x102 then ((x98 / 1) % 4294967296) else x95)
  let x104 := (x94 || x102)
  let x105 := (if (x93 && x96 && (x97 < 4) && (!x104)) then ((x97 + 1) % 18446744073709551616) else x97)
  let x106 := (if (x93 && (!x104) && (x105 < 4) && (!x104)) then (if 4 = 0 then ((x84 + x105) % 18446744073709551616) else ((x84 + x105) % 18446744073709551616) % 4) else x98)
  let x107 := (if (x106 == 2) then x70 else x73)
  let x108 := (if (x106 == 1) then x67 else x107)
  let x109 := (if (x106 == 0) then x64 else x108)
  let x110 := (x93 && (!x104) && (x105 < 4) && (!x104) && x109 && (!x104))
  let x111 := (if x110 then ((x106 / 1) % 4294967296) else x103)
  let x112 := (x104 || x110)
  let x113 := (if (x93 && (!x104) && (x105 < 4) && (!x112)) then ((x105 + 1) % 18446744073709551616) else x105)
  let x114 := (if (env[29]! != 0) then true else (env[30]! != 0))
  let x115 := (if ((env[29]! != 0) && (x84 == 0)) then true else (env[1]! != 0))
  let x116 := (if ((env[29]! != 0) && (x84 == 1)) then true else (env[7]! != 0))
  let x117 := (if ((env[29]! != 0) && (x84 == 2)) then true else (env[13]! != 0))
  let x118 := (if ((env[29]! != 0) && (x84 == 3)) then true else (env[19]! != 0))
  let x119 := (if x115 then false else (env[0]! != 0))
  let x120 := (if x115 then false else x115)
  let x121 := (if x116 then false else (env[6]! != 0))
  env |>.push (if x58 then 1 else 0) |>.push (if x59 then 1 else 0) |>.push (if x60 then 1 else 0) |>.push (if x61 then 1 else 0) |>.push x62 |>.push (if x63 then 1 else 0) |>.push (if x64 then 1 else 0) |>.push x65 |>.push (if x66 then 1 else 0) |>.push (if x67 then 1 else 0) |>.push x68 |>.push (if x69 then 1 else 0) |>.push (if x70 then 1 else 0) |>.push x71 |>.push (if x72 then 1 else 0) |>.push (if x73 then 1 else 0) |>.push x74 |>.push x75 |>.push (if x76 then 1 else 0) |>.push x77 |>.push (if x78 then 1 else 0) |>.push x79 |>.push (if x80 then 1 else 0) |>.push x81 |>.push (if x82 then 1 else 0) |>.push x83 |>.push x84 |>.push x85 |>.push x86 |>.push (if x87 then 1 else 0) |>.push (if x88 then 1 else 0) |>.push (if x89 then 1 else 0) |>.push (if x90 then 1 else 0) |>.push (if x91 then 1 else 0) |>.push (if x92 then 1 else 0) |>.push (if x93 then 1 else 0) |>.push (if x94 then 1 else 0) |>.push x95 |>.push (if x96 then 1 else 0) |>.push x97 |>.push x98 |>.push (if x99 then 1 else 0) |>.push (if x100 then 1 else 0) |>.push (if x101 then 1 else 0) |>.push (if x102 then 1 else 0) |>.push x103 |>.push (if x104 then 1 else 0) |>.push x105 |>.push x106 |>.push (if x107 then 1 else 0) |>.push (if x108 then 1 else 0) |>.push (if x109 then 1 else 0) |>.push (if x110 then 1 else 0) |>.push x111 |>.push (if x112 then 1 else 0) |>.push x113 |>.push (if x114 then 1 else 0) |>.push (if x115 then 1 else 0) |>.push (if x116 then 1 else 0) |>.push (if x117 then 1 else 0) |>.push (if x118 then 1 else 0) |>.push (if x119 then 1 else 0) |>.push (if x120 then 1 else 0) |>.push (if x121 then 1 else 0)
private def PacketArbiterCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x122 := (if (env[116]! != 0) then false else (env[116]! != 0))
  let x123 := (if (env[117]! != 0) then false else (env[12]! != 0))
  let x124 := (if (env[117]! != 0) then false else (env[117]! != 0))
  let x125 := (if (env[118]! != 0) then false else (env[18]! != 0))
  let x126 := (if (env[118]! != 0) then false else (env[118]! != 0))
  let x127 := (if (env[114]! != 0) then false else (env[29]! != 0))
  let x128 := (if (env[114]! != 0) then false else (env[114]! != 0))
  let x129 := 0
  let x130 := (env[36]! != 0)
  let x131 := (env[37]! != 0)
  let x132 := (env[39]! % 18446744073709551616)
  let x133 := (env[38]! % 18446744073709551616)
  let x134 := (if (env[35]! != 0) then true else (env[119]! != 0))
  let x135 := (if (env[35]! != 0) then false else (env[120]! != 0))
  let x136 := (if (env[35]! != 0) then x130 else (env[2]! != 0))
  let x137 := (if (env[35]! != 0) then x131 else (env[3]! != 0))
  let x138 := (if (env[35]! != 0) then x132 else (env[5]! % 18446744073709551616))
  let x139 := (if (env[35]! != 0) then x133 else (env[4]! % 18446744073709551616))
  let x140 := 1
  let x141 := (env[41]! != 0)
  let x142 := (env[42]! != 0)
  let x143 := (env[44]! % 18446744073709551616)
  let x144 := (env[43]! % 18446744073709551616)
  let x145 := (if (env[40]! != 0) then true else (env[121]! != 0))
  let x146 := (if (env[40]! != 0) then false else x122)
  let x147 := (if (env[40]! != 0) then x141 else (env[8]! != 0))
  let x148 := (if (env[40]! != 0) then x142 else (env[9]! != 0))
  let x149 := (if (env[40]! != 0) then x143 else (env[11]! % 18446744073709551616))
  let x150 := (if (env[40]! != 0) then x144 else (env[10]! % 18446744073709551616))
  let x151 := 2
  let x152 := (env[46]! != 0)
  let x153 := (env[47]! != 0)
  let x154 := (env[49]! % 18446744073709551616)
  let x155 := (env[48]! % 18446744073709551616)
  let x156 := (if (env[45]! != 0) then true else x123)
  let x157 := (if (env[45]! != 0) then false else x124)
  let x158 := (if (env[45]! != 0) then x152 else (env[14]! != 0))
  let x159 := (if (env[45]! != 0) then x153 else (env[15]! != 0))
  let x160 := (if (env[45]! != 0) then x154 else (env[17]! % 18446744073709551616))
  let x161 := (if (env[45]! != 0) then x155 else (env[16]! % 18446744073709551616))
  let x162 := 3
  let x163 := (env[51]! != 0)
  let x164 := (env[52]! != 0)
  let x165 := (env[54]! % 18446744073709551616)
  let x166 := (env[53]! % 18446744073709551616)
  let x167 := (if (env[50]! != 0) then true else x125)
  let x168 := (if (env[50]! != 0) then false else x126)
  let x169 := (if (env[50]! != 0) then x163 else (env[20]! != 0))
  let x170 := (if (env[50]! != 0) then x164 else (env[21]! != 0))
  let x171 := (if (env[50]! != 0) then x165 else (env[23]! % 18446744073709551616))
  let x172 := (if (env[50]! != 0) then x166 else (env[22]! % 18446744073709551616))
  let x173 := (if ((env[111]! % 4294967296) == 0) then x136 else (if ((env[111]! % 4294967296) == 1) then x147 else (if ((env[111]! % 4294967296) == 2) then x158 else x169)))
  let x174 := (if ((env[111]! % 4294967296) == 0) then x137 else (if ((env[111]! % 4294967296) == 1) then x148 else (if ((env[111]! % 4294967296) == 2) then x159 else x170)))
  let x175 := (if ((env[111]! % 4294967296) == 0) then x138 else (if ((env[111]! % 4294967296) == 1) then x149 else (if ((env[111]! % 4294967296) == 2) then x160 else x171)))
  let x176 := (if ((env[111]! % 4294967296) == 0) then x139 else (if ((env[111]! % 4294967296) == 1) then x150 else (if ((env[111]! % 4294967296) == 2) then x161 else x172)))
  let x177 := (if (env[55]! != 0) then true else x127)
  let x178 := (if (env[55]! != 0) then false else x128)
  let x179 := (if (env[55]! != 0) then x173 else (env[31]! != 0))
  let x180 := (if (env[55]! != 0) then x174 else (env[32]! != 0))
  let x181 := (if (env[55]! != 0) then x175 else (env[34]! % 18446744073709551616))
  let x182 := (if (env[55]! != 0) then x176 else (env[33]! % 18446744073709551616))
  env |>.push (if x122 then 1 else 0) |>.push (if x123 then 1 else 0) |>.push (if x124 then 1 else 0) |>.push (if x125 then 1 else 0) |>.push (if x126 then 1 else 0) |>.push (if x127 then 1 else 0) |>.push (if x128 then 1 else 0) |>.push x129 |>.push (if x130 then 1 else 0) |>.push (if x131 then 1 else 0) |>.push x132 |>.push x133 |>.push (if x134 then 1 else 0) |>.push (if x135 then 1 else 0) |>.push (if x136 then 1 else 0) |>.push (if x137 then 1 else 0) |>.push x138 |>.push x139 |>.push x140 |>.push (if x141 then 1 else 0) |>.push (if x142 then 1 else 0) |>.push x143 |>.push x144 |>.push (if x145 then 1 else 0) |>.push (if x146 then 1 else 0) |>.push (if x147 then 1 else 0) |>.push (if x148 then 1 else 0) |>.push x149 |>.push x150 |>.push x151 |>.push (if x152 then 1 else 0) |>.push (if x153 then 1 else 0) |>.push x154 |>.push x155 |>.push (if x156 then 1 else 0) |>.push (if x157 then 1 else 0) |>.push (if x158 then 1 else 0) |>.push (if x159 then 1 else 0) |>.push x160 |>.push x161 |>.push x162 |>.push (if x163 then 1 else 0) |>.push (if x164 then 1 else 0) |>.push x165 |>.push x166 |>.push (if x167 then 1 else 0) |>.push (if x168 then 1 else 0) |>.push (if x169 then 1 else 0) |>.push (if x170 then 1 else 0) |>.push x171 |>.push x172 |>.push (if x173 then 1 else 0) |>.push (if x174 then 1 else 0) |>.push x175 |>.push x176 |>.push (if x177 then 1 else 0) |>.push (if x178 then 1 else 0) |>.push (if x179 then 1 else 0) |>.push (if x180 then 1 else 0) |>.push x181 |>.push x182
def PacketArbiterCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := PacketArbiterCL_cse env
  let env := PacketArbiterCL_chunk0 env cseEnv
  let env := PacketArbiterCL_chunk1 env cseEnv
  let cse0 := (if ((env[86]! % 18446744073709551616) == 2) then (env[70]! != 0) else (env[73]! != 0))
  let cse1 := (if ((env[84]! % 18446744073709551616) == 2) then (env[70]! != 0) else (env[73]! != 0))
  let cse2 := (if ((env[111]! % 4294967296) == 2) then (env[156]! != 0) else (env[167]! != 0))
  let cse3 := (if ((env[86]! % 18446744073709551616) == 1) then (env[67]! != 0) else cse0)
  let cse4 := (if ((env[84]! % 18446744073709551616) == 1) then (env[67]! != 0) else cse1)
  let cse5 := (if ((env[111]! % 4294967296) == 1) then (env[145]! != 0) else cse2)
  let cse6 := (if ((env[84]! % 18446744073709551616) == 0) then (env[64]! != 0) else cse4)
  let cse7 := (if ((env[86]! % 18446744073709551616) == 0) then (env[64]! != 0) else cse3)
  let cse8 := (!cse6)
  let cse9 := (if ((env[111]! % 4294967296) == 0) then (env[134]! != 0) else cse5)
  let cse10 := (!cse9)
  let cse11 := (cse8 && cse7)
  let cse12 := (!cse11)
  ([(if (env[134]! != 0) then 1 else 0), (if (env[135]! != 0) then 1 else 0), (if (env[136]! != 0) then 1 else 0), (if (env[137]! != 0) then 1 else 0), (env[139]! % 18446744073709551616), (env[138]! % 18446744073709551616), (if (env[145]! != 0) then 1 else 0), (if (env[146]! != 0) then 1 else 0), (if (env[147]! != 0) then 1 else 0), (if (env[148]! != 0) then 1 else 0), (env[150]! % 18446744073709551616), (env[149]! % 18446744073709551616), (if (env[156]! != 0) then 1 else 0), (if (env[157]! != 0) then 1 else 0), (if (env[158]! != 0) then 1 else 0), (if (env[159]! != 0) then 1 else 0), (env[161]! % 18446744073709551616), (env[160]! % 18446744073709551616), (if (env[167]! != 0) then 1 else 0), (if (env[168]! != 0) then 1 else 0), (if (env[169]! != 0) then 1 else 0), (if (env[170]! != 0) then 1 else 0), (env[172]! % 18446744073709551616), (env[171]! % 18446744073709551616), (if (env[76]! != 0) then 1 else 0), (if (env[78]! != 0) then 1 else 0), (if (env[80]! != 0) then 1 else 0), (if (env[82]! != 0) then 1 else 0), (env[111]! % 4294967296), (if (env[177]! != 0) then 1 else 0), (if (env[178]! != 0) then 1 else 0), (if (env[179]! != 0) then 1 else 0), (if (env[180]! != 0) then 1 else 0), (env[182]! % 18446744073709551616), (env[181]! % 18446744073709551616)], [(if (if (env[55]! != 0) then (env[173]! != 0) else false) then 1 else 0), (if (if (env[55]! != 0) then (env[174]! != 0) else false) then 1 else 0), (if (env[55]! != 0) then (env[176]! % 18446744073709551616) else 0), (if (env[55]! != 0) then (env[175]! % 18446744073709551616) else 0), (if (env[56]! != 0) then (env[111]! % 4294967296) else 0), (if (if (env[57]! != 0) then (if ((env[111]! % 4294967296) == 0) then (env[136]! != 0) else (if ((env[111]! % 4294967296) == 1) then (env[147]! != 0) else (if ((env[111]! % 4294967296) == 2) then (env[158]! != 0) else (env[169]! != 0)))) else false) then 1 else 0), (if (if (env[57]! != 0) then (if ((env[111]! % 4294967296) == 0) then (env[137]! != 0) else (if ((env[111]! % 4294967296) == 1) then (env[148]! != 0) else (if ((env[111]! % 4294967296) == 2) then (env[159]! != 0) else (env[170]! != 0)))) else false) then 1 else 0), (if (env[57]! != 0) then (if ((env[111]! % 4294967296) == 0) then (env[139]! % 18446744073709551616) else (if ((env[111]! % 4294967296) == 1) then (env[150]! % 18446744073709551616) else (if ((env[111]! % 4294967296) == 2) then (env[161]! % 18446744073709551616) else (env[172]! % 18446744073709551616)))) else 0), (if (env[57]! != 0) then (if ((env[111]! % 4294967296) == 0) then (env[138]! % 18446744073709551616) else (if ((env[111]! % 4294967296) == 1) then (env[149]! % 18446744073709551616) else (if ((env[111]! % 4294967296) == 2) then (env[160]! % 18446744073709551616) else (env[171]! % 18446744073709551616)))) else 0)], [(if ((cse8 && (4 == 0)) || (cse8 && cse12 && ((env[97]! % 18446744073709551616) < 4) && cse12 && (4 == 0)) || (cse8 && (!(env[104]! != 0)) && ((env[105]! % 18446744073709551616) < 4) && (!(env[104]! != 0)) && (4 == 0))) then 1 else 0), (if (((env[111]! % 4294967296) >= 4) || ((env[111]! % 4294967296) >= 4)) then 1 else 0), (if ((0 >= 4) || ((!(env[0]! != 0)) && (0 >= 4)) || (0 >= 4) || (1 >= 4) || ((!(env[6]! != 0)) && (1 >= 4)) || (1 >= 4) || (2 >= 4) || ((!(env[12]! != 0)) && (2 >= 4)) || (2 >= 4) || (3 >= 4) || ((!(env[18]! != 0)) && (3 >= 4)) || (3 >= 4) || (0 >= 4) || (0 >= 4) || (1 >= 4) || (1 >= 4) || (2 >= 4) || (2 >= 4) || (3 >= 4) || (3 >= 4) || ((env[84]! % 18446744073709551616) >= 4) || (cse8 && ((env[86]! % 18446744073709551616) >= 4)) || (cse8 && cse12 && ((env[97]! % 18446744073709551616) < 4) && cse12 && ((env[98]! % 18446744073709551616) >= 4)) || (cse8 && (!(env[104]! != 0)) && ((env[105]! % 18446744073709551616) < 4) && (!(env[104]! != 0)) && ((env[106]! % 18446744073709551616) >= 4)) || ((env[29]! != 0) && ((env[84]! % 18446744073709551616) >= 4)) || ((env[35]! != 0) && (0 >= 4)) || ((env[40]! != 0) && (1 >= 4)) || ((env[45]! != 0) && (2 >= 4)) || ((env[50]! != 0) && (3 >= 4)) || ((env[55]! != 0) && ((env[111]! % 4294967296) >= 4)) || ((env[57]! != 0) && ((env[111]! % 4294967296) >= 4))) then 1 else 0), (if (((((env[62]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[62]! % 18446744073709551616)) || ((((env[65]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[65]! % 18446744073709551616)) || ((((env[68]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[68]! % 18446744073709551616)) || ((((env[71]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[71]! % 18446744073709551616)) || ((((env[75]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[75]! % 18446744073709551616)) || ((((env[77]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[77]! % 18446744073709551616)) || ((((env[79]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[79]! % 18446744073709551616)) || ((((env[81]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[81]! % 18446744073709551616)) || (cse8 && ((((env[84]! % 18446744073709551616) + (env[85]! % 18446744073709551616)) % 18446744073709551616) < (env[84]! % 18446744073709551616))) || (cse8 && cse12 && ((((env[85]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[85]! % 18446744073709551616))) || (cse8 && cse12 && ((env[97]! % 18446744073709551616) < 4) && cse12 && ((((env[84]! % 18446744073709551616) + (env[97]! % 18446744073709551616)) % 18446744073709551616) < (env[84]! % 18446744073709551616))) || (cse8 && cse12 && ((env[97]! % 18446744073709551616) < 4) && (!(env[104]! != 0)) && ((((env[97]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[97]! % 18446744073709551616))) || (cse8 && (!(env[104]! != 0)) && ((env[105]! % 18446744073709551616) < 4) && (!(env[104]! != 0)) && ((((env[84]! % 18446744073709551616) + (env[105]! % 18446744073709551616)) % 18446744073709551616) < (env[84]! % 18446744073709551616))) || (cse8 && (!(env[104]! != 0)) && ((env[105]! % 18446744073709551616) < 4) && (!(env[112]! != 0)) && ((((env[105]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[105]! % 18446744073709551616)))) then 1 else 0), (if (((env[29]! != 0) && ((env[28]! % 4294967296) == (env[62]! % 18446744073709551616)) && (!(env[29]! != 0))) || ((env[29]! != 0) && ((env[28]! % 4294967296) == (env[65]! % 18446744073709551616)) && (!(env[29]! != 0))) || ((env[29]! != 0) && ((env[28]! % 4294967296) == (env[68]! % 18446744073709551616)) && (!(env[29]! != 0))) || ((env[29]! != 0) && ((env[28]! % 4294967296) == (env[71]! % 18446744073709551616)) && (!(env[29]! != 0))) || ((env[29]! != 0) && ((!(env[29]! != 0)) || (env[30]! != 0))) || ((env[29]! != 0) && ((!(if ((env[84]! % 18446744073709551616) == 0) then (env[0]! != 0) else (if ((env[84]! % 18446744073709551616) == 1) then (env[6]! != 0) else (if ((env[84]! % 18446744073709551616) == 2) then (env[12]! != 0) else (env[18]! != 0))))) || (if ((env[84]! % 18446744073709551616) == 0) then (env[1]! != 0) else (if ((env[84]! % 18446744073709551616) == 1) then (env[7]! != 0) else (if ((env[84]! % 18446744073709551616) == 2) then (env[13]! != 0) else (env[19]! != 0)))))) || ((env[35]! != 0) && (env[119]! != 0) && (!(env[120]! != 0))) || ((env[40]! != 0) && (env[121]! != 0) && (!(env[122]! != 0))) || ((env[45]! != 0) && (env[123]! != 0) && (!(env[124]! != 0))) || ((env[50]! != 0) && (env[125]! != 0) && (!(env[126]! != 0))) || ((env[55]! != 0) && cse10) || ((env[55]! != 0) && (env[127]! != 0) && (!(env[128]! != 0))) || ((env[57]! != 0) && cse10)) then 1 else 0)], (((!(env[35]! != 0)) || (!(env[119]! != 0)) || (env[120]! != 0)) && ((!(env[40]! != 0)) || (!(env[121]! != 0)) || (env[122]! != 0)) && ((!(env[45]! != 0)) || (!(env[123]! != 0)) || (env[124]! != 0)) && ((!(env[50]! != 0)) || (!(env[125]! != 0)) || (env[126]! != 0)) && ((!(env[55]! != 0)) || (cse9 && (!(env[127]! != 0)) && ((!(env[127]! != 0)) || (env[128]! != 0)))) && ((!(env[57]! != 0)) || cse9)))
private def PacketArbiterCL_commitBody_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x62 := 0
  let x63 := ((reads[13]! != 0) && ((reads[12]! % 4294967296) == x62) && (reads[15]! != 0))
  let x64 := (((reads[0]! != 0) || (reads[8]! != 0)) && (!x63))
  let x65 := ((x62 + 1) % 18446744073709551616)
  let x66 := ((reads[13]! != 0) && ((reads[12]! % 4294967296) == x65) && (reads[15]! != 0))
  let x67 := (((reads[2]! != 0) || (reads[9]! != 0)) && (!x66))
  let x68 := ((x65 + 1) % 18446744073709551616)
  let x69 := ((reads[13]! != 0) && ((reads[12]! % 4294967296) == x68) && (reads[15]! != 0))
  let x70 := (((reads[4]! != 0) || (reads[10]! != 0)) && (!x69))
  let x71 := ((x68 + 1) % 18446744073709551616)
  let x72 := ((reads[13]! != 0) && ((reads[12]! % 4294967296) == x71) && (reads[15]! != 0))
  let x73 := (((reads[6]! != 0) || (reads[11]! != 0)) && (!x72))
  let x76 := x64
  let x78 := x67
  let x80 := x70
  let x82 := x73
  let x84 := (reads[12]! % 4294967296)
  let x85 := 1
  let x86 := (if 4 = 0 then ((x84 + x85) % 18446744073709551616) else ((x84 + x85) % 18446744073709551616) % 4)
  let x87 := (if (x86 == 2) then x70 else x73)
  let x88 := (if (x84 == 2) then x70 else x73)
  let x89 := (if (x86 == 1) then x67 else x87)
  let x90 := (if (x84 == 1) then x67 else x88)
  let x91 := (if (x84 == 0) then x64 else x90)
  let x92 := (if (x86 == 0) then x64 else x89)
  let x93 := (!x91)
  let x94 := (x93 && x92)
  let x95 := (if x94 then ((x86 / 1) % 4294967296) else (reads[12]! % 4294967296))
  let x96 := (!x94)
  let x97 := (if (x93 && x96) then ((x85 + 1) % 18446744073709551616) else x85)
  let x98 := (if (x93 && x96 && (x97 < 4) && x96) then (if 4 = 0 then ((x84 + x97) % 18446744073709551616) else ((x84 + x97) % 18446744073709551616) % 4) else x86)
  let x99 := (if (x98 == 2) then x70 else x73)
  let x100 := (if (x98 == 1) then x67 else x99)
  let x101 := (if (x98 == 0) then x64 else x100)
  let x102 := (x93 && x96 && (x97 < 4) && x96 && x101 && x96)
  let x103 := (if x102 then ((x98 / 1) % 4294967296) else x95)
  let x104 := (x94 || x102)
  let x105 := (if (x93 && x96 && (x97 < 4) && (!x104)) then ((x97 + 1) % 18446744073709551616) else x97)
  let x106 := (if (x93 && (!x104) && (x105 < 4) && (!x104)) then (if 4 = 0 then ((x84 + x105) % 18446744073709551616) else ((x84 + x105) % 18446744073709551616) % 4) else x98)
  let x111 := (if (x93 && (!x104) && (x105 < 4) && (!x104) && (if (x106 == 0) then x64 else (if (x106 == 1) then x67 else (if (x106 == 2) then x70 else x73))) && (!x104)) then ((x106 / 1) % 4294967296) else x103)
  let x114 := (if (reads[13]! != 0) then true else (reads[14]! != 0))
  let x115 := (if ((reads[13]! != 0) && (x84 == 0)) then true else (reads[1]! != 0))
  let x116 := (if ((reads[13]! != 0) && (x84 == 1)) then true else (reads[3]! != 0))
  let x117 := (if ((reads[13]! != 0) && (x84 == 2)) then true else (reads[5]! != 0))
  let x118 := (if ((reads[13]! != 0) && (x84 == 3)) then true else (reads[7]! != 0))
  let x119 := (if x115 then false else (reads[0]! != 0))
  let x120 := (if x115 then false else x115)
  let x121 := (if x116 then false else (reads[2]! != 0))
  env |>.push x62 |>.push (if x63 then 1 else 0) |>.push (if x64 then 1 else 0) |>.push x65 |>.push (if x66 then 1 else 0) |>.push (if x67 then 1 else 0) |>.push x68 |>.push (if x69 then 1 else 0) |>.push (if x70 then 1 else 0) |>.push x71 |>.push (if x72 then 1 else 0) |>.push (if x73 then 1 else 0) |>.push (if x76 then 1 else 0) |>.push (if x78 then 1 else 0) |>.push (if x80 then 1 else 0) |>.push (if x82 then 1 else 0) |>.push x84 |>.push x85 |>.push x86 |>.push (if x87 then 1 else 0) |>.push (if x88 then 1 else 0) |>.push (if x89 then 1 else 0) |>.push (if x90 then 1 else 0) |>.push (if x91 then 1 else 0) |>.push (if x92 then 1 else 0) |>.push (if x93 then 1 else 0) |>.push (if x94 then 1 else 0) |>.push x95 |>.push (if x96 then 1 else 0) |>.push x97 |>.push x98 |>.push (if x99 then 1 else 0) |>.push (if x100 then 1 else 0) |>.push (if x101 then 1 else 0) |>.push (if x102 then 1 else 0) |>.push x103 |>.push (if x104 then 1 else 0) |>.push x105 |>.push x106 |>.push x111 |>.push (if x114 then 1 else 0) |>.push (if x115 then 1 else 0) |>.push (if x116 then 1 else 0) |>.push (if x117 then 1 else 0) |>.push (if x118 then 1 else 0) |>.push (if x119 then 1 else 0) |>.push (if x120 then 1 else 0) |>.push (if x121 then 1 else 0)
private def PacketArbiterCL_commitBody_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x122 := (if (env[42]! != 0) then false else (env[42]! != 0))
  let x123 := (if (env[43]! != 0) then false else (reads[4]! != 0))
  let x124 := (if (env[43]! != 0) then false else (env[43]! != 0))
  let x125 := (if (env[44]! != 0) then false else (reads[6]! != 0))
  let x126 := (if (env[44]! != 0) then false else (env[44]! != 0))
  let x127 := (if (env[40]! != 0) then false else (reads[13]! != 0))
  let x128 := (if (env[40]! != 0) then false else (env[40]! != 0))
  env |>.push (if x122 then 1 else 0) |>.push (if x123 then 1 else 0) |>.push (if x124 then 1 else 0) |>.push (if x125 then 1 else 0) |>.push (if x126 then 1 else 0) |>.push (if x127 then 1 else 0) |>.push (if x128 then 1 else 0)
def PacketArbiterCL_commitBody : ActionBody where
  name := "PacketArbiterCL.commit"
  reads := [0, 1, 6, 7, 12, 13, 18, 19, 24, 25, 26, 27, 28, 29, 30, 32]
  writes := [0, 1, 6, 7, 12, 13, 18, 19, 24, 25, 26, 27, 28, 29, 30]
  runReads := (fun reads =>
    let env := PacketArbiterCL_commitBody_chunk0 reads #[]
    let env := PacketArbiterCL_commitBody_chunk1 reads env
    [(if (env[45]! != 0) then 1 else 0), (if (env[46]! != 0) then 1 else 0), (if (env[47]! != 0) then 1 else 0), (if (env[48]! != 0) then 1 else 0), (if (env[49]! != 0) then 1 else 0), (if (env[50]! != 0) then 1 else 0), (if (env[51]! != 0) then 1 else 0), (if (env[52]! != 0) then 1 else 0), (if (env[12]! != 0) then 1 else 0), (if (env[13]! != 0) then 1 else 0), (if (env[14]! != 0) then 1 else 0), (if (env[15]! != 0) then 1 else 0), (env[39]! % 4294967296), (if (env[53]! != 0) then 1 else 0), (if (env[54]! != 0) then 1 else 0)])
def PacketArbiterCL_actionBodies : List ActionBody := [
  { name := "testbench(PacketArbiterCL.enq[0])",
    reads := [0, 1, 2, 3, 4, 5, 35, 36, 37, 38, 39],
    writes := [0, 1, 2, 3, 4, 5],
    runReads := (fun reads =>
    let x130 := (reads[7]! != 0)
    let x131 := (reads[8]! != 0)
    let x132 := (reads[10]! % 18446744073709551616)
    let x133 := (reads[9]! % 18446744073709551616)
    let x134 := (if (reads[6]! != 0) then true else (reads[0]! != 0))
    let x135 := (if (reads[6]! != 0) then false else (reads[1]! != 0))
    let x136 := (if (reads[6]! != 0) then x130 else (reads[2]! != 0))
    let x137 := (if (reads[6]! != 0) then x131 else (reads[3]! != 0))
    let x138 := (if (reads[6]! != 0) then x132 else (reads[5]! % 18446744073709551616))
    let x139 := (if (reads[6]! != 0) then x133 else (reads[4]! % 18446744073709551616))
    [(if x134 then 1 else 0), (if x135 then 1 else 0), (if x136 then 1 else 0), (if x137 then 1 else 0), x139, x138]) },
  { name := "testbench(PacketArbiterCL.enq[1])",
    reads := [6, 7, 8, 9, 10, 11, 40, 41, 42, 43, 44],
    writes := [6, 7, 8, 9, 10, 11],
    runReads := (fun reads =>
    let x141 := (reads[7]! != 0)
    let x142 := (reads[8]! != 0)
    let x143 := (reads[10]! % 18446744073709551616)
    let x144 := (reads[9]! % 18446744073709551616)
    let x145 := (if (reads[6]! != 0) then true else (reads[0]! != 0))
    let x146 := (if (reads[6]! != 0) then false else (reads[1]! != 0))
    let x147 := (if (reads[6]! != 0) then x141 else (reads[2]! != 0))
    let x148 := (if (reads[6]! != 0) then x142 else (reads[3]! != 0))
    let x149 := (if (reads[6]! != 0) then x143 else (reads[5]! % 18446744073709551616))
    let x150 := (if (reads[6]! != 0) then x144 else (reads[4]! % 18446744073709551616))
    [(if x145 then 1 else 0), (if x146 then 1 else 0), (if x147 then 1 else 0), (if x148 then 1 else 0), x150, x149]) },
  { name := "testbench(PacketArbiterCL.enq[2])",
    reads := [12, 13, 14, 15, 16, 17, 45, 46, 47, 48, 49],
    writes := [12, 13, 14, 15, 16, 17],
    runReads := (fun reads =>
    let x152 := (reads[7]! != 0)
    let x153 := (reads[8]! != 0)
    let x154 := (reads[10]! % 18446744073709551616)
    let x155 := (reads[9]! % 18446744073709551616)
    let x156 := (if (reads[6]! != 0) then true else (reads[0]! != 0))
    let x157 := (if (reads[6]! != 0) then false else (reads[1]! != 0))
    let x158 := (if (reads[6]! != 0) then x152 else (reads[2]! != 0))
    let x159 := (if (reads[6]! != 0) then x153 else (reads[3]! != 0))
    let x160 := (if (reads[6]! != 0) then x154 else (reads[5]! % 18446744073709551616))
    let x161 := (if (reads[6]! != 0) then x155 else (reads[4]! % 18446744073709551616))
    [(if x156 then 1 else 0), (if x157 then 1 else 0), (if x158 then 1 else 0), (if x159 then 1 else 0), x161, x160]) },
  { name := "testbench(PacketArbiterCL.enq[3])",
    reads := [18, 19, 20, 21, 22, 23, 50, 51, 52, 53, 54],
    writes := [18, 19, 20, 21, 22, 23],
    runReads := (fun reads =>
    let x163 := (reads[7]! != 0)
    let x164 := (reads[8]! != 0)
    let x165 := (reads[10]! % 18446744073709551616)
    let x166 := (reads[9]! % 18446744073709551616)
    let x167 := (if (reads[6]! != 0) then true else (reads[0]! != 0))
    let x168 := (if (reads[6]! != 0) then false else (reads[1]! != 0))
    let x169 := (if (reads[6]! != 0) then x163 else (reads[2]! != 0))
    let x170 := (if (reads[6]! != 0) then x164 else (reads[3]! != 0))
    let x171 := (if (reads[6]! != 0) then x165 else (reads[5]! % 18446744073709551616))
    let x172 := (if (reads[6]! != 0) then x166 else (reads[4]! % 18446744073709551616))
    [(if x167 then 1 else 0), (if x168 then 1 else 0), (if x169 then 1 else 0), (if x170 then 1 else 0), x172, x171]) },
  { name := "testbench(PacketArbiterCL.deq)",
    reads := [2, 3, 4, 5, 8, 9, 10, 11, 14, 15, 16, 17, 20, 21, 22, 23, 28, 29, 30, 31, 32, 33, 34, 55],
    writes := [29, 30, 31, 32, 33, 34, 58, 59, 60, 61],
    runReads := (fun reads =>
    let x173 := (if ((reads[16]! % 4294967296) == 0) then (reads[0]! != 0) else (if ((reads[16]! % 4294967296) == 1) then (reads[4]! != 0) else (if ((reads[16]! % 4294967296) == 2) then (reads[8]! != 0) else (reads[12]! != 0))))
    let x174 := (if ((reads[16]! % 4294967296) == 0) then (reads[1]! != 0) else (if ((reads[16]! % 4294967296) == 1) then (reads[5]! != 0) else (if ((reads[16]! % 4294967296) == 2) then (reads[9]! != 0) else (reads[13]! != 0))))
    let x175 := (if ((reads[16]! % 4294967296) == 0) then (reads[3]! % 18446744073709551616) else (if ((reads[16]! % 4294967296) == 1) then (reads[7]! % 18446744073709551616) else (if ((reads[16]! % 4294967296) == 2) then (reads[11]! % 18446744073709551616) else (reads[15]! % 18446744073709551616))))
    let x176 := (if ((reads[16]! % 4294967296) == 0) then (reads[2]! % 18446744073709551616) else (if ((reads[16]! % 4294967296) == 1) then (reads[6]! % 18446744073709551616) else (if ((reads[16]! % 4294967296) == 2) then (reads[10]! % 18446744073709551616) else (reads[14]! % 18446744073709551616))))
    let x177 := (if (reads[23]! != 0) then true else (reads[17]! != 0))
    let x178 := (if (reads[23]! != 0) then false else (reads[18]! != 0))
    let x179 := (if (reads[23]! != 0) then x173 else (reads[19]! != 0))
    let x180 := (if (reads[23]! != 0) then x174 else (reads[20]! != 0))
    let x181 := (if (reads[23]! != 0) then x175 else (reads[22]! % 18446744073709551616))
    let x182 := (if (reads[23]! != 0) then x176 else (reads[21]! % 18446744073709551616))
    [(if x177 then 1 else 0), (if x178 then 1 else 0), (if x179 then 1 else 0), (if x180 then 1 else 0), x182, x181, (if (if (reads[23]! != 0) then x173 else false) then 1 else 0), (if (if (reads[23]! != 0) then x174 else false) then 1 else 0), (if (reads[23]! != 0) then x176 else 0), (if (reads[23]! != 0) then x175 else 0)]) },
  { name := "testbench(PacketArbiterCL.peek)",
    reads := [2, 3, 4, 5, 8, 9, 10, 11, 14, 15, 16, 17, 20, 21, 22, 23, 28, 57],
    writes := [63, 64, 65, 66],
    runReads := (fun reads =>
    [(if (if (reads[17]! != 0) then (if ((reads[16]! % 4294967296) == 0) then (reads[0]! != 0) else (if ((reads[16]! % 4294967296) == 1) then (reads[4]! != 0) else (if ((reads[16]! % 4294967296) == 2) then (reads[8]! != 0) else (reads[12]! != 0)))) else false) then 1 else 0), (if (if (reads[17]! != 0) then (if ((reads[16]! % 4294967296) == 0) then (reads[1]! != 0) else (if ((reads[16]! % 4294967296) == 1) then (reads[5]! != 0) else (if ((reads[16]! % 4294967296) == 2) then (reads[9]! != 0) else (reads[13]! != 0)))) else false) then 1 else 0), (if (reads[17]! != 0) then (if ((reads[16]! % 4294967296) == 0) then (reads[2]! % 18446744073709551616) else (if ((reads[16]! % 4294967296) == 1) then (reads[6]! % 18446744073709551616) else (if ((reads[16]! % 4294967296) == 2) then (reads[10]! % 18446744073709551616) else (reads[14]! % 18446744073709551616)))) else 0), (if (reads[17]! != 0) then (if ((reads[16]! % 4294967296) == 0) then (reads[3]! % 18446744073709551616) else (if ((reads[16]! % 4294967296) == 1) then (reads[7]! % 18446744073709551616) else (if ((reads[16]! % 4294967296) == 2) then (reads[11]! % 18446744073709551616) else (reads[15]! % 18446744073709551616)))) else 0)]) },
  { name := "testbench(PacketArbiterCL.grant)",
    reads := [28, 56],
    writes := [62],
    runReads := (fun reads =>
    [(if (reads[1]! != 0) then (reads[0]! % 4294967296) else 0)]) },
]
def PacketArbiterCL_summaries : List (String × Summary) :=
  PacketArbiterCL_actionBodies.map fun b => (b.name, b.summary)
def PacketArbiterCL_edgeComplete : Bool :=
  edgeCompleteBool PacketArbiterCL_actionBodies PacketArbiterCL_edges
theorem PacketArbiterCL_edgeComplete_true : PacketArbiterCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem PacketArbiterCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (PacketArbiterCL_actionBodies.map ActionBody.toAction) PacketArbiterCL_edges o₁)
    (h₂ : isLinearExtension (PacketArbiterCL_actionBodies.map ActionBody.toAction) PacketArbiterCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match PacketArbiterCL_commitBody.toAction.run s with | .ok s' => execSchedule (PacketArbiterCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match PacketArbiterCL_commitBody.toAction.run s with | .ok s' => execSchedule (PacketArbiterCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant PacketArbiterCL_commitBody PacketArbiterCL_actionBodies PacketArbiterCL_edges PacketArbiterCL_edgeComplete_true h₁ h₂ s
def comp_PacketArbiterCL : CorpusComp where
  name := "PacketArbiterCL"
  init := PacketArbiterCL_init
  step := PacketArbiterCL_step
  stateNames := ["req[0].valid", "req[0].consumed", "req[0].payload.first", "req[0].payload.last", "req[0].payload.payload", "req[0].payload.param", "req[1].valid", "req[1].consumed", "req[1].payload.first", "req[1].payload.last", "req[1].payload.payload", "req[1].payload.param", "req[2].valid", "req[2].consumed", "req[2].payload.first", "req[2].payload.last", "req[2].payload.payload", "req[2].payload.param", "req[3].valid", "req[3].consumed", "req[3].payload.first", "req[3].payload.last", "req[3].payload.payload", "req[3].payload.param", "ongoing[0]", "ongoing[1]", "ongoing[2]", "ongoing[3]", "grant_state", "taken.valid", "taken.consumed", "taken.payload.first", "taken.payload.last", "taken.payload.payload", "taken.payload.param"]
  inputNames := ["enq_0_called", "enq_0_arg0.first", "enq_0_arg0.last", "enq_0_arg0.payload", "enq_0_arg0.param", "enq_1_called", "enq_1_arg0.first", "enq_1_arg0.last", "enq_1_arg0.payload", "enq_1_arg0.param", "enq_2_called", "enq_2_arg0.first", "enq_2_arg0.last", "enq_2_arg0.payload", "enq_2_arg0.param", "enq_3_called", "enq_3_arg0.first", "enq_3_arg0.last", "enq_3_arg0.payload", "enq_3_arg0.param", "deq_called", "grant_called", "peek_called"]
  outputNames := ["deq_ret.first", "deq_ret.last", "deq_ret.payload", "deq_ret.param", "grant_ret", "peek_ret.first", "peek_ret.last", "peek_ret.payload", "peek_ret.param"]
  obligationNames := ["div-zero", "guard-oob", "oob", "overflow", "slot-lifecycle"]
  leaves := PacketArbiterCL_leaves
  summaries := PacketArbiterCL_summaries
  actions := PacketArbiterCL_actions
  edges := PacketArbiterCL_edges
  order := PacketArbiterCL_order
  commitBody := PacketArbiterCL_commitBody
  actionBodies := PacketArbiterCL_actionBodies
  extSize := 67
  scheduleTabled := none

end RatchetFormalLean.Corpus
