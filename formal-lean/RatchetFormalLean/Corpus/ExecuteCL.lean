import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## ExecuteCL: state=40 inputs=12 step=126 schedule=["ExecuteCL.up_exec"] -/
def ExecuteCL_leaves : List Leaf := [
  ⟨0, "regs[0]", .state, none⟩,
  ⟨1, "regs[1]", .state, none⟩,
  ⟨2, "regs[2]", .state, none⟩,
  ⟨3, "regs[3]", .state, none⟩,
  ⟨4, "regs[4]", .state, none⟩,
  ⟨5, "regs[5]", .state, none⟩,
  ⟨6, "regs[6]", .state, none⟩,
  ⟨7, "regs[7]", .state, none⟩,
  ⟨8, "regs_next.valid", .pendingSlot, none⟩,
  ⟨9, "regs_next.value[0]", .next, none⟩,
  ⟨10, "regs_next.value[1]", .next, none⟩,
  ⟨11, "regs_next.value[2]", .next, none⟩,
  ⟨12, "regs_next.value[3]", .next, none⟩,
  ⟨13, "regs_next.value[4]", .next, none⟩,
  ⟨14, "regs_next.value[5]", .next, none⟩,
  ⟨15, "regs_next.value[6]", .next, none⟩,
  ⟨16, "regs_next.value[7]", .next, none⟩,
  ⟨17, "cur.valid", .pendingSlot, none⟩,
  ⟨18, "cur.consumed", .pendingSlot, none⟩,
  ⟨19, "cur.payload.pc", .state, none⟩,
  ⟨20, "cur.payload.instr.op.tag", .state, none⟩,
  ⟨21, "cur.payload.instr.rd", .state, none⟩,
  ⟨22, "cur.payload.instr.rs1", .state, none⟩,
  ⟨23, "cur.payload.instr.rs2", .state, none⟩,
  ⟨24, "cur.payload.instr.imm", .state, none⟩,
  ⟨25, "cur.payload.instr.target", .state, none⟩,
  ⟨26, "cur.payload.fresh", .state, none⟩,
  ⟨27, "cur.payload.latency", .state, none⟩,
  ⟨28, "div_rem", .state, none⟩,
  ⟨29, "div_rem_next.valid", .pendingSlot, none⟩,
  ⟨30, "div_rem_next.value", .next, none⟩,
  ⟨31, "flushing", .state, none⟩,
  ⟨32, "flushing_next.valid", .pendingSlot, none⟩,
  ⟨33, "flushing_next.value", .next, none⟩,
  ⟨34, "dropped", .state, none⟩,
  ⟨35, "dropped_next.valid", .pendingSlot, none⟩,
  ⟨36, "dropped_next.value", .next, none⟩,
  ⟨37, "completed", .state, none⟩,
  ⟨38, "completed_next.valid", .pendingSlot, none⟩,
  ⟨39, "completed_next.value", .next, none⟩,
]
def ExecuteCL_actions : List String := ["ExecuteCL.up_exec"]
def ExecuteCL_edges : List Edge := []
def ExecuteCL_order : List Nat := [0]
def ExecuteCL_init : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, (if false then 1 else 0), 0, 0, 0, 0, 0, 0, 0, 0, (if false then 1 else 0), (if false then 1 else 0), 0, 0, 0, 0, 0, 0, 0, (if false then 1 else 0), 0, 0, (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), 0, 0, (if false then 1 else 0), 0]
private def ExecuteCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def ExecuteCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x52 := (if (env[8]! != 0) then (env[9]! % 18446744073709551616) else (env[0]! % 18446744073709551616))
  let x53 := (if (env[8]! != 0) then (env[10]! % 18446744073709551616) else (env[1]! % 18446744073709551616))
  let x54 := (if (env[8]! != 0) then (env[11]! % 18446744073709551616) else (env[2]! % 18446744073709551616))
  let x55 := (if (env[8]! != 0) then (env[12]! % 18446744073709551616) else (env[3]! % 18446744073709551616))
  let x56 := (if (env[8]! != 0) then (env[13]! % 18446744073709551616) else (env[4]! % 18446744073709551616))
  let x57 := (if (env[8]! != 0) then (env[14]! % 18446744073709551616) else (env[5]! % 18446744073709551616))
  let x58 := (if (env[8]! != 0) then (env[15]! % 18446744073709551616) else (env[6]! % 18446744073709551616))
  let x59 := (if (env[8]! != 0) then (env[16]! % 18446744073709551616) else (env[7]! % 18446744073709551616))
  let x60 := false
  let x61 := (if (env[29]! != 0) then (env[30]! % 4294967296) else (env[28]! % 4294967296))
  let x62 := false
  let x63 := (if (env[32]! != 0) then (env[33]! != 0) else (env[31]! != 0))
  let x64 := false
  let x65 := (if (env[35]! != 0) then (env[36]! % 18446744073709551616) else (env[34]! % 18446744073709551616))
  let x66 := false
  let x67 := (if (env[38]! != 0) then (env[39]! % 18446744073709551616) else (env[37]! % 18446744073709551616))
  let x68 := false
  let x69 := (if (env[18]! != 0) then false else (env[17]! != 0))
  let x70 := (if (env[18]! != 0) then false else (env[18]! != 0))
  let x71 := false
  let x72 := false
  let x73 := 0
  let x74 := 0
  let x75 := 0
  let x76 := 0
  let x77 := 0
  let x78 := 0
  let x79 := 0
  let x80 := 0
  let x81 := (x69 && (x61 > 1))
  let x82 := (if x81 then ((x61 + 4294967296 - 1) % 4294967296) else (env[30]! % 4294967296))
  let x83 := (if x81 then true else x62)
  let x84 := (x69 && (!(x61 > 1)))
  let x85 := (if x84 then true else x70)
  let x86 := (if x84 then true else x71)
  let x87 := (if x84 then (env[26]! != 0) else x72)
  let x88 := (if x84 then (env[24]! % 18446744073709551616) else x73)
  let x89 := (if x84 then (env[20]! % 256) else x74)
  let x90 := (if x84 then (env[21]! % 256) else x75)
  let x91 := (if x84 then (env[22]! % 256) else x76)
  let x92 := (if x84 then (env[23]! % 256) else x77)
  let x93 := (if x84 then (env[25]! % 4294967296) else x78)
  let x94 := (if x84 then (env[27]! % 4294967296) else x79)
  let x95 := (if x84 then (env[19]! % 4294967296) else x80)
  let x96 := (if x84 then ((0 / 1) % 4294967296) else x82)
  let x97 := (if x84 then true else x83)
  let x98 := (env[48]! != 0)
  let x99 := (env[46]! % 18446744073709551616)
  let x100 := (env[42]! % 256)
  let x101 := (env[43]! % 256)
  let x102 := (env[44]! % 256)
  let x103 := (env[45]! % 256)
  let x104 := (env[47]! % 4294967296)
  let x105 := (env[49]! % 4294967296)
  let x106 := (env[41]! % 4294967296)
  let x107 := ((!x69) && (env[40]! != 0) && x63 && (!x98))
  let x108 := (if x107 then ((x65 + 1) % 18446744073709551616) else (env[36]! % 18446744073709551616))
  let x109 := (if x107 then true else x66)
  let x110 := (!(x63 && (!x98)))
  let x111 := ((!x69) && (env[40]! != 0) && x110 && x63 && x98)
  let x112 := (if x111 then false else (env[33]! != 0))
  let x113 := (if x111 then true else x64)
  let x114 := ((!x69) && (env[40]! != 0) && x110 && (x105 > 1))
  let x115 := (if x114 then true else x69)
  env |>.push x52 |>.push x53 |>.push x54 |>.push x55 |>.push x56 |>.push x57 |>.push x58 |>.push x59 |>.push (if x60 then 1 else 0) |>.push x61 |>.push (if x62 then 1 else 0) |>.push (if x63 then 1 else 0) |>.push (if x64 then 1 else 0) |>.push x65 |>.push (if x66 then 1 else 0) |>.push x67 |>.push (if x68 then 1 else 0) |>.push (if x69 then 1 else 0) |>.push (if x70 then 1 else 0) |>.push (if x71 then 1 else 0) |>.push (if x72 then 1 else 0) |>.push x73 |>.push x74 |>.push x75 |>.push x76 |>.push x77 |>.push x78 |>.push x79 |>.push x80 |>.push (if x81 then 1 else 0) |>.push x82 |>.push (if x83 then 1 else 0) |>.push (if x84 then 1 else 0) |>.push (if x85 then 1 else 0) |>.push (if x86 then 1 else 0) |>.push (if x87 then 1 else 0) |>.push x88 |>.push x89 |>.push x90 |>.push x91 |>.push x92 |>.push x93 |>.push x94 |>.push x95 |>.push x96 |>.push (if x97 then 1 else 0) |>.push (if x98 then 1 else 0) |>.push x99 |>.push x100 |>.push x101 |>.push x102 |>.push x103 |>.push x104 |>.push x105 |>.push x106 |>.push (if x107 then 1 else 0) |>.push x108 |>.push (if x109 then 1 else 0) |>.push (if x110 then 1 else 0) |>.push (if x111 then 1 else 0) |>.push (if x112 then 1 else 0) |>.push (if x113 then 1 else 0) |>.push (if x114 then 1 else 0) |>.push (if x115 then 1 else 0)
private def ExecuteCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x116 := (if (env[114]! != 0) then false else (env[85]! != 0))
  let x117 := (if (env[114]! != 0) then (env[98]! != 0) else (env[26]! != 0))
  let x118 := (if (env[114]! != 0) then (env[99]! % 18446744073709551616) else (env[24]! % 18446744073709551616))
  let x119 := (if (env[114]! != 0) then (env[100]! % 256) else (env[20]! % 256))
  let x120 := (if (env[114]! != 0) then (env[101]! % 256) else (env[21]! % 256))
  let x121 := (if (env[114]! != 0) then (env[102]! % 256) else (env[22]! % 256))
  let x122 := (if (env[114]! != 0) then (env[103]! % 256) else (env[23]! % 256))
  let x123 := (if (env[114]! != 0) then (env[104]! % 4294967296) else (env[25]! % 4294967296))
  let x124 := (if (env[114]! != 0) then (env[105]! % 4294967296) else (env[27]! % 4294967296))
  let x125 := (if (env[114]! != 0) then (env[106]! % 4294967296) else (env[19]! % 4294967296))
  let x126 := (if (env[114]! != 0) then (((env[105]! % 4294967296) + 4294967296 - 1) % 4294967296) else (env[96]! % 4294967296))
  let x127 := (if (env[114]! != 0) then true else (env[97]! != 0))
  let x128 := ((!(env[69]! != 0)) && (env[40]! != 0) && (env[110]! != 0) && (!((env[105]! % 4294967296) > 1)))
  let x129 := (if x128 then true else (env[86]! != 0))
  let x130 := (if x128 then (env[98]! != 0) else (env[87]! != 0))
  let x131 := (if x128 then (env[99]! % 18446744073709551616) else (env[88]! % 18446744073709551616))
  let x132 := (if x128 then (env[100]! % 256) else (env[89]! % 256))
  let x133 := (if x128 then (env[101]! % 256) else (env[90]! % 256))
  let x134 := (if x128 then (env[102]! % 256) else (env[91]! % 256))
  let x135 := (if x128 then (env[103]! % 256) else (env[92]! % 256))
  let x136 := (if x128 then (env[104]! % 4294967296) else (env[93]! % 4294967296))
  let x137 := (if x128 then (env[105]! % 4294967296) else (env[94]! % 4294967296))
  let x138 := (if x128 then (env[106]! % 4294967296) else (env[95]! % 4294967296))
  let x139 := (if x129 then x130 else (env[98]! != 0))
  let x140 := (if x129 then x131 else (env[99]! % 18446744073709551616))
  let x141 := (if x129 then x132 else (env[100]! % 256))
  let x142 := (if x129 then x133 else (env[101]! % 256))
  let x143 := (if x129 then x134 else (env[102]! % 256))
  let x144 := (if x129 then x135 else (env[103]! % 256))
  let x145 := (if x129 then x136 else (env[104]! % 4294967296))
  let x146 := (if x129 then x137 else (env[105]! % 4294967296))
  let x147 := (if x129 then x138 else (env[106]! % 4294967296))
  let x148 := (if (x143 == 0) then (env[52]! % 18446744073709551616) else (if (x143 == 1) then (env[53]! % 18446744073709551616) else (if (x143 == 2) then (env[54]! % 18446744073709551616) else (if (x143 == 3) then (env[55]! % 18446744073709551616) else (if (x143 == 4) then (env[56]! % 18446744073709551616) else (if (x143 == 5) then (env[57]! % 18446744073709551616) else (if (x143 == 6) then (env[58]! % 18446744073709551616) else (env[59]! % 18446744073709551616))))))))
  let x149 := (if (x144 == 0) then (env[52]! % 18446744073709551616) else (if (x144 == 1) then (env[53]! % 18446744073709551616) else (if (x144 == 2) then (env[54]! % 18446744073709551616) else (if (x144 == 3) then (env[55]! % 18446744073709551616) else (if (x144 == 4) then (env[56]! % 18446744073709551616) else (if (x144 == 5) then (env[57]! % 18446744073709551616) else (if (x144 == 6) then (env[58]! % 18446744073709551616) else (env[59]! % 18446744073709551616))))))))
  let x150 := (x129 && (x141 == 0))
  let x151 := (x129 && (!(x141 == 0)) && (x141 == 1))
  let x152 := (x129 && (!(x141 == 0)) && (!(x141 == 1)) && (x141 == 2))
  let x153 := (x129 && (!(x141 == 0)) && (!(x141 == 1)) && (!(x141 == 2)) && (x141 == 3))
  let x154 := (x129 && (!(x141 == 0)) && (!(x141 == 1)) && (!(x141 == 2)) && (!(x141 == 3)) && (x141 == 4))
  let x155 := (x129 && (!(x141 == 0)) && (!(x141 == 1)) && (!(x141 == 2)) && (!(x141 == 3)) && (!(x141 == 4)) && (x141 == 5))
  let x156 := (x129 && (!(x141 == 0)) && (!(x141 == 1)) && (!(x141 == 2)) && (!(x141 == 3)) && (!(x141 == 4)) && (!(x141 == 5)) && (x141 == 6))
  let x157 := (if x156 then x148 else (if x155 then (if (!(x148 == x149)) then 1 else 0) else (if x154 then (if (x148 == x149) then 1 else 0) else (if x153 then (sdivW 64 x148 x149) else (if x152 then ((x148 + 18446744073709551616 - x149) % 18446744073709551616) else (if x151 then ((x148 + x149) % 18446744073709551616) else (if x150 then ((x148 + x140) % 18446744073709551616) else 0)))))))
  let x158 := (if x156 then false else (if x155 then false else (if x154 then false else (if x153 then true else (if x152 then true else (if x151 then true else (if x150 then true else false)))))))
  let x159 := (if x156 then false else (if x155 then (!(x148 == x149)) else (if x154 then (x148 == x149) else (if x153 then false else (if x152 then false else (if x151 then false else (if x150 then false else false)))))))
  let x160 := (env[52]! % 18446744073709551616)
  let x161 := (env[53]! % 18446744073709551616)
  let x162 := (env[54]! % 18446744073709551616)
  let x163 := (env[55]! % 18446744073709551616)
  let x164 := (env[56]! % 18446744073709551616)
  let x165 := (env[57]! % 18446744073709551616)
  let x166 := (env[58]! % 18446744073709551616)
  let x167 := (env[59]! % 18446744073709551616)
  let x168 := (if (x129 && x158 && (x142 == 0)) then x157 else x160)
  let x169 := (if (x129 && x158 && (x142 == 1)) then x157 else x161)
  let x170 := (if (x129 && x158 && (x142 == 2)) then x157 else x162)
  let x171 := (if (x129 && x158 && (x142 == 3)) then x157 else x163)
  let x172 := (if (x129 && x158 && (x142 == 4)) then x157 else x164)
  let x173 := (if (x129 && x158 && (x142 == 5)) then x157 else x165)
  let x174 := (if (x129 && x158 && (x142 == 6)) then x157 else x166)
  let x175 := (if (x129 && x158 && (x142 == 7)) then x157 else x167)
  let x176 := (if (x129 && x158) then x168 else (env[9]! % 18446744073709551616))
  let x177 := (if (x129 && x158) then x169 else (env[10]! % 18446744073709551616))
  let x178 := (if (x129 && x158) then x170 else (env[11]! % 18446744073709551616))
  let x179 := (if (x129 && x158) then x171 else (env[12]! % 18446744073709551616))
  env |>.push (if x116 then 1 else 0) |>.push (if x117 then 1 else 0) |>.push x118 |>.push x119 |>.push x120 |>.push x121 |>.push x122 |>.push x123 |>.push x124 |>.push x125 |>.push x126 |>.push (if x127 then 1 else 0) |>.push (if x128 then 1 else 0) |>.push (if x129 then 1 else 0) |>.push (if x130 then 1 else 0) |>.push x131 |>.push x132 |>.push x133 |>.push x134 |>.push x135 |>.push x136 |>.push x137 |>.push x138 |>.push (if x139 then 1 else 0) |>.push x140 |>.push x141 |>.push x142 |>.push x143 |>.push x144 |>.push x145 |>.push x146 |>.push x147 |>.push x148 |>.push x149 |>.push (if x150 then 1 else 0) |>.push (if x151 then 1 else 0) |>.push (if x152 then 1 else 0) |>.push (if x153 then 1 else 0) |>.push (if x154 then 1 else 0) |>.push (if x155 then 1 else 0) |>.push (if x156 then 1 else 0) |>.push x157 |>.push (if x158 then 1 else 0) |>.push (if x159 then 1 else 0) |>.push x160 |>.push x161 |>.push x162 |>.push x163 |>.push x164 |>.push x165 |>.push x166 |>.push x167 |>.push x168 |>.push x169 |>.push x170 |>.push x171 |>.push x172 |>.push x173 |>.push x174 |>.push x175 |>.push x176 |>.push x177 |>.push x178 |>.push x179
private def ExecuteCL_chunk2 (env cseEnv : Array Nat) : Array Nat :=
  let x180 := (if ((env[129]! != 0) && (env[158]! != 0)) then (env[172]! % 18446744073709551616) else (env[13]! % 18446744073709551616))
  let x181 := (if ((env[129]! != 0) && (env[158]! != 0)) then (env[173]! % 18446744073709551616) else (env[14]! % 18446744073709551616))
  let x182 := (if ((env[129]! != 0) && (env[158]! != 0)) then (env[174]! % 18446744073709551616) else (env[15]! % 18446744073709551616))
  let x183 := (if ((env[129]! != 0) && (env[158]! != 0)) then (env[175]! % 18446744073709551616) else (env[16]! % 18446744073709551616))
  let x184 := (if ((env[129]! != 0) && (env[158]! != 0)) then true else (env[60]! != 0))
  let x185 := ((env[141]! % 256) == 6)
  let x186 := (env[147]! % 4294967296)
  let x187 := (env[157]! % 18446744073709551616)
  let x188 := (if (env[129]! != 0) then (((env[67]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[39]! % 18446744073709551616))
  let x189 := (if (env[129]! != 0) then true else (env[68]! != 0))
  let x190 := (if ((env[129]! != 0) && (env[159]! != 0)) then true else (env[112]! != 0))
  let x191 := (if ((env[129]! != 0) && (env[159]! != 0)) then true else (env[113]! != 0))
  env |>.push x180 |>.push x181 |>.push x182 |>.push x183 |>.push (if x184 then 1 else 0) |>.push (if x185 then 1 else 0) |>.push x186 |>.push x187 |>.push x188 |>.push (if x189 then 1 else 0) |>.push (if x190 then 1 else 0) |>.push (if x191 then 1 else 0)
def ExecuteCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := ExecuteCL_cse env
  let env := ExecuteCL_chunk0 env cseEnv
  let env := ExecuteCL_chunk1 env cseEnv
  let env := ExecuteCL_chunk2 env cseEnv
  let cse0 := (((sextW 64 65 (env[148]! % 18446744073709551616)) + (sextW 64 65 (env[140]! % 18446744073709551616))) % 36893488147419103232)
  let cse1 := (((sextW 64 65 (env[148]! % 18446744073709551616)) + 36893488147419103232 - (sextW 64 65 (env[149]! % 18446744073709551616))) % 36893488147419103232)
  let cse2 := (((sextW 64 65 (env[148]! % 18446744073709551616)) + (sextW 64 65 (env[149]! % 18446744073709551616))) % 36893488147419103232)
  let cse3 := (!((env[63]! != 0) && (!(env[98]! != 0))))
  ([(env[52]! % 18446744073709551616), (env[53]! % 18446744073709551616), (env[54]! % 18446744073709551616), (env[55]! % 18446744073709551616), (env[56]! % 18446744073709551616), (env[57]! % 18446744073709551616), (env[58]! % 18446744073709551616), (env[59]! % 18446744073709551616), (if (env[184]! != 0) then 1 else 0), (env[176]! % 18446744073709551616), (env[177]! % 18446744073709551616), (env[178]! % 18446744073709551616), (env[179]! % 18446744073709551616), (env[180]! % 18446744073709551616), (env[181]! % 18446744073709551616), (env[182]! % 18446744073709551616), (env[183]! % 18446744073709551616), (if (env[115]! != 0) then 1 else 0), (if (env[116]! != 0) then 1 else 0), (env[125]! % 4294967296), (env[119]! % 256), (env[120]! % 256), (env[121]! % 256), (env[122]! % 256), (env[118]! % 18446744073709551616), (env[123]! % 4294967296), (if (env[117]! != 0) then 1 else 0), (env[124]! % 4294967296), (env[61]! % 4294967296), (if (env[127]! != 0) then 1 else 0), (env[126]! % 4294967296), (if (env[63]! != 0) then 1 else 0), (if (env[191]! != 0) then 1 else 0), (if (env[190]! != 0) then 1 else 0), (env[65]! % 18446744073709551616), (if (env[109]! != 0) then 1 else 0), (env[108]! % 18446744073709551616), (env[67]! % 18446744073709551616), (if (env[189]! != 0) then 1 else 0), (env[188]! % 18446744073709551616)], [], [(if (((env[129]! != 0) && (!(env[50]! != 0))) || ((env[129]! != 0) && (env[159]! != 0) && (!(env[51]! != 0)))) then 1 else 0), (if ((env[129]! != 0) && (!((env[141]! % 256) == 0)) && (!((env[141]! % 256) == 1)) && (!((env[141]! % 256) == 2)) && ((env[141]! % 256) == 3) && ((env[149]! % 18446744073709551616) == 0)) then 1 else 0), (if (((env[129]! != 0) && ((env[143]! % 256) >= 8)) || ((env[129]! != 0) && ((env[144]! % 256) >= 8)) || ((env[129]! != 0) && (env[158]! != 0) && ((env[142]! % 256) >= 8))) then 1 else 0), (if (((env[69]! != 0) && ((env[61]! % 4294967296) > 1) && ((env[61]! % 4294967296) < 1)) || ((!(env[69]! != 0)) && (env[40]! != 0) && (env[63]! != 0) && (!(env[98]! != 0)) && ((((env[65]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[65]! % 18446744073709551616))) || ((!(env[69]! != 0)) && (env[40]! != 0) && cse3 && ((env[105]! % 4294967296) > 1) && ((env[105]! % 4294967296) < 1)) || ((env[129]! != 0) && ((env[141]! % 256) == 0) && ((toSignedW 65 cse0 < toSignedW 65 27670116110564327424) || (toSignedW 65 cse0 > toSignedW 65 9223372036854775807))) || ((env[129]! != 0) && (!((env[141]! % 256) == 0)) && ((env[141]! % 256) == 1) && ((toSignedW 65 cse2 < toSignedW 65 27670116110564327424) || (toSignedW 65 cse2 > toSignedW 65 9223372036854775807))) || ((env[129]! != 0) && (!((env[141]! % 256) == 0)) && (!((env[141]! % 256) == 1)) && ((env[141]! % 256) == 2) && ((toSignedW 65 cse1 < toSignedW 65 27670116110564327424) || (toSignedW 65 cse1 > toSignedW 65 9223372036854775807))) || ((env[129]! != 0) && (!((env[141]! % 256) == 0)) && (!((env[141]! % 256) == 1)) && (!((env[141]! % 256) == 2)) && ((env[141]! % 256) == 3) && ((env[148]! % 18446744073709551616) == 9223372036854775808) && ((env[149]! % 18446744073709551616) == 18446744073709551615)) || ((env[129]! != 0) && ((((env[67]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[67]! % 18446744073709551616)))) then 1 else 0), (if (((env[69]! != 0) && (!((env[61]! % 4294967296) > 1)) && ((!(env[69]! != 0)) || (env[70]! != 0))) || ((!(env[69]! != 0)) && (env[40]! != 0) && cse3 && ((env[105]! % 4294967296) > 1) && (env[69]! != 0) && (!(env[85]! != 0)))) then 1 else 0)], true)
private def ExecuteCL_body0_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x71 := false
  let x73 := 0
  let x74 := 0
  let x75 := 0
  let x76 := 0
  let x77 := 0
  let x81 := ((reads[17]! != 0) && ((reads[28]! % 4294967296) > 1))
  let x82 := (if x81 then (((reads[28]! % 4294967296) + 4294967296 - 1) % 4294967296) else (reads[30]! % 4294967296))
  let x83 := (if x81 then true else (reads[29]! != 0))
  let x84 := ((reads[17]! != 0) && (!((reads[28]! % 4294967296) > 1)))
  let x85 := (if x84 then true else (reads[18]! != 0))
  let x86 := (if x84 then true else x71)
  let x88 := (if x84 then (reads[24]! % 18446744073709551616) else x73)
  let x89 := (if x84 then (reads[20]! % 256) else x74)
  let x90 := (if x84 then (reads[21]! % 256) else x75)
  let x91 := (if x84 then (reads[22]! % 256) else x76)
  let x92 := (if x84 then (reads[23]! % 256) else x77)
  let x96 := (if x84 then ((0 / 1) % 4294967296) else x82)
  let x97 := (if x84 then true else x83)
  let x98 := (reads[48]! != 0)
  let x99 := (reads[46]! % 18446744073709551616)
  let x100 := (reads[42]! % 256)
  let x101 := (reads[43]! % 256)
  let x102 := (reads[44]! % 256)
  let x103 := (reads[45]! % 256)
  let x104 := (reads[47]! % 4294967296)
  let x105 := (reads[49]! % 4294967296)
  let x106 := (reads[41]! % 4294967296)
  let x107 := ((!(reads[17]! != 0)) && (reads[40]! != 0) && (reads[31]! != 0) && (!x98))
  let x108 := (if x107 then (((reads[34]! % 18446744073709551616) + 1) % 18446744073709551616) else (reads[36]! % 18446744073709551616))
  let x109 := (if x107 then true else (reads[35]! != 0))
  let x110 := (!((reads[31]! != 0) && (!x98)))
  let x111 := ((!(reads[17]! != 0)) && (reads[40]! != 0) && x110 && (reads[31]! != 0) && x98)
  let x112 := (if x111 then false else (reads[33]! != 0))
  let x113 := (if x111 then true else (reads[32]! != 0))
  let x114 := ((!(reads[17]! != 0)) && (reads[40]! != 0) && x110 && (x105 > 1))
  let x115 := (if x114 then true else (reads[17]! != 0))
  let x116 := (if x114 then false else x85)
  let x117 := (if x114 then x98 else (reads[26]! != 0))
  let x118 := (if x114 then x99 else (reads[24]! % 18446744073709551616))
  let x119 := (if x114 then x100 else (reads[20]! % 256))
  let x120 := (if x114 then x101 else (reads[21]! % 256))
  let x121 := (if x114 then x102 else (reads[22]! % 256))
  let x122 := (if x114 then x103 else (reads[23]! % 256))
  let x123 := (if x114 then x104 else (reads[25]! % 4294967296))
  let x124 := (if x114 then x105 else (reads[27]! % 4294967296))
  let x125 := (if x114 then x106 else (reads[19]! % 4294967296))
  let x126 := (if x114 then ((x105 + 4294967296 - 1) % 4294967296) else x96)
  env |>.push (if x71 then 1 else 0) |>.push x73 |>.push x74 |>.push x75 |>.push x76 |>.push x77 |>.push (if x81 then 1 else 0) |>.push x82 |>.push (if x83 then 1 else 0) |>.push (if x84 then 1 else 0) |>.push (if x85 then 1 else 0) |>.push (if x86 then 1 else 0) |>.push x88 |>.push x89 |>.push x90 |>.push x91 |>.push x92 |>.push x96 |>.push (if x97 then 1 else 0) |>.push (if x98 then 1 else 0) |>.push x99 |>.push x100 |>.push x101 |>.push x102 |>.push x103 |>.push x104 |>.push x105 |>.push x106 |>.push (if x107 then 1 else 0) |>.push x108 |>.push (if x109 then 1 else 0) |>.push (if x110 then 1 else 0) |>.push (if x111 then 1 else 0) |>.push (if x112 then 1 else 0) |>.push (if x113 then 1 else 0) |>.push (if x114 then 1 else 0) |>.push (if x115 then 1 else 0) |>.push (if x116 then 1 else 0) |>.push (if x117 then 1 else 0) |>.push x118 |>.push x119 |>.push x120 |>.push x121 |>.push x122 |>.push x123 |>.push x124 |>.push x125 |>.push x126
private def ExecuteCL_body0_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x127 := (if (env[35]! != 0) then true else (env[18]! != 0))
  let x128 := ((!(reads[17]! != 0)) && (reads[40]! != 0) && (env[31]! != 0) && (!((env[26]! % 4294967296) > 1)))
  let x129 := (if x128 then true else (env[11]! != 0))
  let x131 := (if x128 then (env[20]! % 18446744073709551616) else (env[12]! % 18446744073709551616))
  let x132 := (if x128 then (env[21]! % 256) else (env[13]! % 256))
  let x133 := (if x128 then (env[22]! % 256) else (env[14]! % 256))
  let x134 := (if x128 then (env[23]! % 256) else (env[15]! % 256))
  let x135 := (if x128 then (env[24]! % 256) else (env[16]! % 256))
  let x140 := (if x129 then x131 else (env[20]! % 18446744073709551616))
  let x141 := (if x129 then x132 else (env[21]! % 256))
  let x142 := (if x129 then x133 else (env[22]! % 256))
  let x143 := (if x129 then x134 else (env[23]! % 256))
  let x144 := (if x129 then x135 else (env[24]! % 256))
  let x148 := (if (x143 == 0) then (reads[0]! % 18446744073709551616) else (if (x143 == 1) then (reads[1]! % 18446744073709551616) else (if (x143 == 2) then (reads[2]! % 18446744073709551616) else (if (x143 == 3) then (reads[3]! % 18446744073709551616) else (if (x143 == 4) then (reads[4]! % 18446744073709551616) else (if (x143 == 5) then (reads[5]! % 18446744073709551616) else (if (x143 == 6) then (reads[6]! % 18446744073709551616) else (reads[7]! % 18446744073709551616))))))))
  let x149 := (if (x144 == 0) then (reads[0]! % 18446744073709551616) else (if (x144 == 1) then (reads[1]! % 18446744073709551616) else (if (x144 == 2) then (reads[2]! % 18446744073709551616) else (if (x144 == 3) then (reads[3]! % 18446744073709551616) else (if (x144 == 4) then (reads[4]! % 18446744073709551616) else (if (x144 == 5) then (reads[5]! % 18446744073709551616) else (if (x144 == 6) then (reads[6]! % 18446744073709551616) else (reads[7]! % 18446744073709551616))))))))
  let x150 := (x129 && (x141 == 0))
  let x151 := (x129 && (!(x141 == 0)) && (x141 == 1))
  let x152 := (x129 && (!(x141 == 0)) && (!(x141 == 1)) && (x141 == 2))
  let x153 := (x129 && (!(x141 == 0)) && (!(x141 == 1)) && (!(x141 == 2)) && (x141 == 3))
  let x154 := (x129 && (!(x141 == 0)) && (!(x141 == 1)) && (!(x141 == 2)) && (!(x141 == 3)) && (x141 == 4))
  let x155 := (x129 && (!(x141 == 0)) && (!(x141 == 1)) && (!(x141 == 2)) && (!(x141 == 3)) && (!(x141 == 4)) && (x141 == 5))
  let x156 := (x129 && (!(x141 == 0)) && (!(x141 == 1)) && (!(x141 == 2)) && (!(x141 == 3)) && (!(x141 == 4)) && (!(x141 == 5)) && (x141 == 6))
  let x157 := (if x156 then x148 else (if x155 then (if (!(x148 == x149)) then 1 else 0) else (if x154 then (if (x148 == x149) then 1 else 0) else (if x153 then (sdivW 64 x148 x149) else (if x152 then ((x148 + 18446744073709551616 - x149) % 18446744073709551616) else (if x151 then ((x148 + x149) % 18446744073709551616) else (if x150 then ((x148 + x140) % 18446744073709551616) else 0)))))))
  let x158 := (if x156 then false else (if x155 then false else (if x154 then false else (if x153 then true else (if x152 then true else (if x151 then true else (if x150 then true else false)))))))
  let x159 := (if x156 then false else (if x155 then (!(x148 == x149)) else (if x154 then (x148 == x149) else (if x153 then false else (if x152 then false else (if x151 then false else (if x150 then false else false)))))))
  let x160 := (reads[0]! % 18446744073709551616)
  let x161 := (reads[1]! % 18446744073709551616)
  let x162 := (reads[2]! % 18446744073709551616)
  let x163 := (reads[3]! % 18446744073709551616)
  let x164 := (reads[4]! % 18446744073709551616)
  let x165 := (reads[5]! % 18446744073709551616)
  let x166 := (reads[6]! % 18446744073709551616)
  let x167 := (reads[7]! % 18446744073709551616)
  let x168 := (if (x129 && x158 && (x142 == 0)) then x157 else x160)
  let x169 := (if (x129 && x158 && (x142 == 1)) then x157 else x161)
  let x170 := (if (x129 && x158 && (x142 == 2)) then x157 else x162)
  let x171 := (if (x129 && x158 && (x142 == 3)) then x157 else x163)
  let x172 := (if (x129 && x158 && (x142 == 4)) then x157 else x164)
  let x173 := (if (x129 && x158 && (x142 == 5)) then x157 else x165)
  let x174 := (if (x129 && x158 && (x142 == 6)) then x157 else x166)
  let x175 := (if (x129 && x158 && (x142 == 7)) then x157 else x167)
  let x176 := (if (x129 && x158) then x168 else (reads[9]! % 18446744073709551616))
  let x177 := (if (x129 && x158) then x169 else (reads[10]! % 18446744073709551616))
  let x178 := (if (x129 && x158) then x170 else (reads[11]! % 18446744073709551616))
  let x179 := (if (x129 && x158) then x171 else (reads[12]! % 18446744073709551616))
  let x180 := (if (x129 && x158) then x172 else (reads[13]! % 18446744073709551616))
  let x181 := (if (x129 && x158) then x173 else (reads[14]! % 18446744073709551616))
  let x182 := (if (x129 && x158) then x174 else (reads[15]! % 18446744073709551616))
  env |>.push (if x127 then 1 else 0) |>.push (if x128 then 1 else 0) |>.push (if x129 then 1 else 0) |>.push x131 |>.push x132 |>.push x133 |>.push x134 |>.push x135 |>.push x140 |>.push x141 |>.push x142 |>.push x143 |>.push x144 |>.push x148 |>.push x149 |>.push (if x150 then 1 else 0) |>.push (if x151 then 1 else 0) |>.push (if x152 then 1 else 0) |>.push (if x153 then 1 else 0) |>.push (if x154 then 1 else 0) |>.push (if x155 then 1 else 0) |>.push (if x156 then 1 else 0) |>.push x157 |>.push (if x158 then 1 else 0) |>.push (if x159 then 1 else 0) |>.push x160 |>.push x161 |>.push x162 |>.push x163 |>.push x164 |>.push x165 |>.push x166 |>.push x167 |>.push x168 |>.push x169 |>.push x170 |>.push x171 |>.push x172 |>.push x173 |>.push x174 |>.push x175 |>.push x176 |>.push x177 |>.push x178 |>.push x179 |>.push x180 |>.push x181 |>.push x182
private def ExecuteCL_body0_chunk2 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x183 := (if ((env[50]! != 0) && (env[71]! != 0)) then (env[88]! % 18446744073709551616) else (reads[16]! % 18446744073709551616))
  let x184 := (if ((env[50]! != 0) && (env[71]! != 0)) then true else (reads[8]! != 0))
  let x188 := (if (env[50]! != 0) then (((reads[37]! % 18446744073709551616) + 1) % 18446744073709551616) else (reads[39]! % 18446744073709551616))
  let x189 := (if (env[50]! != 0) then true else (reads[38]! != 0))
  let x190 := (if ((env[50]! != 0) && (env[72]! != 0)) then true else (env[33]! != 0))
  let x191 := (if ((env[50]! != 0) && (env[72]! != 0)) then true else (env[34]! != 0))
  env |>.push x183 |>.push (if x184 then 1 else 0) |>.push x188 |>.push (if x189 then 1 else 0) |>.push (if x190 then 1 else 0) |>.push (if x191 then 1 else 0)
def ExecuteCL_commitBody : ActionBody where
  name := "ExecuteCL.commit"
  reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  writes := [0, 1, 2, 3, 4, 5, 6, 7, 8, 17, 18, 28, 29, 31, 32, 34, 35, 37, 38]
  runReads := (fun reads =>
    let x52 := (if (reads[8]! != 0) then (reads[9]! % 18446744073709551616) else (reads[0]! % 18446744073709551616))
    let x53 := (if (reads[8]! != 0) then (reads[10]! % 18446744073709551616) else (reads[1]! % 18446744073709551616))
    let x54 := (if (reads[8]! != 0) then (reads[11]! % 18446744073709551616) else (reads[2]! % 18446744073709551616))
    let x55 := (if (reads[8]! != 0) then (reads[12]! % 18446744073709551616) else (reads[3]! % 18446744073709551616))
    let x56 := (if (reads[8]! != 0) then (reads[13]! % 18446744073709551616) else (reads[4]! % 18446744073709551616))
    let x57 := (if (reads[8]! != 0) then (reads[14]! % 18446744073709551616) else (reads[5]! % 18446744073709551616))
    let x58 := (if (reads[8]! != 0) then (reads[15]! % 18446744073709551616) else (reads[6]! % 18446744073709551616))
    let x59 := (if (reads[8]! != 0) then (reads[16]! % 18446744073709551616) else (reads[7]! % 18446744073709551616))
    let x60 := false
    let x61 := (if (reads[20]! != 0) then (reads[21]! % 4294967296) else (reads[19]! % 4294967296))
    let x62 := false
    let x63 := (if (reads[23]! != 0) then (reads[24]! != 0) else (reads[22]! != 0))
    let x64 := false
    let x65 := (if (reads[26]! != 0) then (reads[27]! % 18446744073709551616) else (reads[25]! % 18446744073709551616))
    let x66 := false
    let x67 := (if (reads[29]! != 0) then (reads[30]! % 18446744073709551616) else (reads[28]! % 18446744073709551616))
    let x68 := false
    let x69 := (if (reads[18]! != 0) then false else (reads[17]! != 0))
    let x70 := (if (reads[18]! != 0) then false else (reads[18]! != 0))
    [x52, x53, x54, x55, x56, x57, x58, x59, (if x60 then 1 else 0), (if x69 then 1 else 0), (if x70 then 1 else 0), x61, (if x62 then 1 else 0), (if x63 then 1 else 0), (if x64 then 1 else 0), x65, (if x66 then 1 else 0), x67, (if x68 then 1 else 0)])
def ExecuteCL_actionBodies : List ActionBody := [
  { name := "ExecuteCL.up_exec",
    reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49],
    writes := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 35, 36, 38, 39],
    runReads := (fun reads =>
    let env := ExecuteCL_body0_chunk0 reads #[]
    let env := ExecuteCL_body0_chunk1 reads env
    let env := ExecuteCL_body0_chunk2 reads env
    [(if (env[97]! != 0) then 1 else 0), (env[89]! % 18446744073709551616), (env[90]! % 18446744073709551616), (env[91]! % 18446744073709551616), (env[92]! % 18446744073709551616), (env[93]! % 18446744073709551616), (env[94]! % 18446744073709551616), (env[95]! % 18446744073709551616), (env[96]! % 18446744073709551616), (if (env[36]! != 0) then 1 else 0), (if (env[37]! != 0) then 1 else 0), (env[46]! % 4294967296), (env[40]! % 256), (env[41]! % 256), (env[42]! % 256), (env[43]! % 256), (env[39]! % 18446744073709551616), (env[44]! % 4294967296), (if (env[38]! != 0) then 1 else 0), (env[45]! % 4294967296), (if (env[48]! != 0) then 1 else 0), (env[47]! % 4294967296), (if (env[101]! != 0) then 1 else 0), (if (env[100]! != 0) then 1 else 0), (if (env[30]! != 0) then 1 else 0), (env[29]! % 18446744073709551616), (if (env[99]! != 0) then 1 else 0), (env[98]! % 18446744073709551616)]) },
]
def ExecuteCL_summaries : List (String × Summary) :=
  ExecuteCL_actionBodies.map fun b => (b.name, b.summary)
def ExecuteCL_edgeComplete : Bool :=
  edgeCompleteBool ExecuteCL_actionBodies ExecuteCL_edges
theorem ExecuteCL_edgeComplete_true : ExecuteCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem ExecuteCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (ExecuteCL_actionBodies.map ActionBody.toAction) ExecuteCL_edges o₁)
    (h₂ : isLinearExtension (ExecuteCL_actionBodies.map ActionBody.toAction) ExecuteCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match ExecuteCL_commitBody.toAction.run s with | .ok s' => execSchedule (ExecuteCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match ExecuteCL_commitBody.toAction.run s with | .ok s' => execSchedule (ExecuteCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant ExecuteCL_commitBody ExecuteCL_actionBodies ExecuteCL_edges ExecuteCL_edgeComplete_true h₁ h₂ s
def comp_ExecuteCL : CorpusComp where
  name := "ExecuteCL"
  init := ExecuteCL_init
  step := ExecuteCL_step
  stateNames := ["regs[0]", "regs[1]", "regs[2]", "regs[3]", "regs[4]", "regs[5]", "regs[6]", "regs[7]", "regs_next.valid", "regs_next.value[0]", "regs_next.value[1]", "regs_next.value[2]", "regs_next.value[3]", "regs_next.value[4]", "regs_next.value[5]", "regs_next.value[6]", "regs_next.value[7]", "cur.valid", "cur.consumed", "cur.payload.pc", "cur.payload.instr.op.tag", "cur.payload.instr.rd", "cur.payload.instr.rs1", "cur.payload.instr.rs2", "cur.payload.instr.imm", "cur.payload.instr.target", "cur.payload.fresh", "cur.payload.latency", "div_rem", "div_rem_next.valid", "div_rem_next.value", "flushing", "flushing_next.valid", "flushing_next.value", "dropped", "dropped_next.valid", "dropped_next.value", "completed", "completed_next.valid", "completed_next.value"]
  inputNames := ["deq_in_site0_ok", "deq_in_site0_ret.pc", "deq_in_site0_ret.instr.op.tag", "deq_in_site0_ret.instr.rd", "deq_in_site0_ret.instr.rs1", "deq_in_site0_ret.instr.rs2", "deq_in_site0_ret.instr.imm", "deq_in_site0_ret.instr.target", "deq_in_site0_ret.fresh", "deq_in_site0_ret.latency", "retire_site0_ok", "redirect_site0_ok"]
  outputNames := []
  obligationNames := ["assert", "div-zero", "oob", "overflow", "slot-lifecycle"]
  leaves := ExecuteCL_leaves
  summaries := ExecuteCL_summaries
  actions := ExecuteCL_actions
  edges := ExecuteCL_edges
  order := ExecuteCL_order
  commitBody := ExecuteCL_commitBody
  actionBodies := ExecuteCL_actionBodies
  extSize := 52
  scheduleTabled := none

end RatchetFormalLean.Corpus
