import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## CcStreamArbiterCL: state=24 inputs=12 step=393 schedule=["testbench(CcStreamArbiterCL.recv[0])", "testbench(CcStreamArbiterCL.recv[1])", "testbench(CcStreamArbiterCL.recv[2])", "testbench(CcStreamArbiterCL.recv[3])", "CcStreamArbiterCL.arbitrate", "testbench(CcStreamArbiterCL.chosen)", "testbench(CcStreamArbiterCL.out_data)", "testbench(CcStreamArbiterCL.out_valid)"] -/
def CcStreamArbiterCL_leaves : List Leaf := [
  ⟨0, "req[0].valid", .pendingSlot, none⟩,
  ⟨1, "req[0].consumed", .pendingSlot, none⟩,
  ⟨2, "req[0].payload", .state, none⟩,
  ⟨3, "req[1].valid", .pendingSlot, none⟩,
  ⟨4, "req[1].consumed", .pendingSlot, none⟩,
  ⟨5, "req[1].payload", .state, none⟩,
  ⟨6, "req[2].valid", .pendingSlot, none⟩,
  ⟨7, "req[2].consumed", .pendingSlot, none⟩,
  ⟨8, "req[2].payload", .state, none⟩,
  ⟨9, "req[3].valid", .pendingSlot, none⟩,
  ⟨10, "req[3].consumed", .pendingSlot, none⟩,
  ⟨11, "req[3].payload", .state, none⟩,
  ⟨12, "rr_q", .state, none⟩,
  ⟨13, "rr_q_next.valid", .pendingSlot, none⟩,
  ⟨14, "rr_q_next.value", .next, none⟩,
  ⟨15, "lock_q", .state, none⟩,
  ⟨16, "lock_q_next.valid", .pendingSlot, none⟩,
  ⟨17, "lock_q_next.value", .next, none⟩,
  ⟨18, "lock_idx", .state, none⟩,
  ⟨19, "lock_idx_next.valid", .pendingSlot, none⟩,
  ⟨20, "lock_idx_next.value", .next, none⟩,
  ⟨21, "lock_req", .state, none⟩,
  ⟨22, "lock_req_next.valid", .pendingSlot, none⟩,
  ⟨23, "lock_req_next.value", .next, none⟩,
]
def CcStreamArbiterCL_actions : List String := ["testbench(CcStreamArbiterCL.recv[0])", "testbench(CcStreamArbiterCL.recv[1])", "testbench(CcStreamArbiterCL.recv[2])", "testbench(CcStreamArbiterCL.recv[3])", "testbench(CcStreamArbiterCL.chosen)", "testbench(CcStreamArbiterCL.out_valid)", "testbench(CcStreamArbiterCL.out_data)", "CcStreamArbiterCL.arbitrate"]
def CcStreamArbiterCL_edges : List Edge := [(0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (1, 5), (1, 6), (1, 7), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7)]
def CcStreamArbiterCL_order : List Nat := [0, 1, 2, 3, 7, 4, 6, 5]
def CcStreamArbiterCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), 0, 0, (if false then 1 else 0), 0]
private def CcStreamArbiterCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def CcStreamArbiterCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x36 := (if (env[13]! != 0) then (env[14]! % 4294967296) else (env[12]! % 4294967296))
  let x37 := false
  let x38 := (if (env[16]! != 0) then (env[17]! != 0) else (env[15]! != 0))
  let x39 := false
  let x40 := (if (env[19]! != 0) then (env[20]! % 4294967296) else (env[18]! % 4294967296))
  let x41 := false
  let x42 := (if (env[22]! != 0) then (env[23]! % 18446744073709551616) else (env[21]! % 18446744073709551616))
  let x43 := false
  let x44 := (if (env[1]! != 0) then false else (env[0]! != 0))
  let x45 := (if (env[1]! != 0) then false else (env[1]! != 0))
  let x46 := (if (env[4]! != 0) then false else (env[3]! != 0))
  let x47 := (if (env[4]! != 0) then false else (env[4]! != 0))
  let x48 := (if (env[7]! != 0) then false else (env[6]! != 0))
  let x49 := (if (env[7]! != 0) then false else (env[7]! != 0))
  let x50 := (if (env[10]! != 0) then false else (env[9]! != 0))
  let x51 := (if (env[10]! != 0) then false else (env[10]! != 0))
  let x52 := 0
  let x53 := (env[25]! % 18446744073709551616)
  let x54 := (if (env[24]! != 0) then true else x44)
  let x55 := (if (env[24]! != 0) then false else x45)
  let x56 := (if (env[24]! != 0) then x53 else (env[2]! % 18446744073709551616))
  let x57 := 1
  let x58 := (env[27]! % 18446744073709551616)
  let x59 := (if (env[26]! != 0) then true else x46)
  let x60 := (if (env[26]! != 0) then false else x47)
  let x61 := (if (env[26]! != 0) then x58 else (env[5]! % 18446744073709551616))
  let x62 := 2
  let x63 := (env[29]! % 18446744073709551616)
  let x64 := (if (env[28]! != 0) then true else x48)
  let x65 := (if (env[28]! != 0) then false else x49)
  let x66 := (if (env[28]! != 0) then x63 else (env[8]! % 18446744073709551616))
  let x67 := 3
  let x68 := (env[31]! % 18446744073709551616)
  let x69 := (if (env[30]! != 0) then true else x50)
  let x70 := (if (env[30]! != 0) then false else x51)
  let x71 := (if (env[30]! != 0) then x68 else (env[11]! % 18446744073709551616))
  let x72 := 0
  let x73 := 0
  let x74 := (if x54 then (Nat.lor (Nat.land x72 (18446744073709551615 - (if x73 >= 64 then 0 else (1 * 2 ^ x73) % 18446744073709551616))) (if x73 >= 64 then 0 else (1 * 2 ^ x73) % 18446744073709551616)) else x72)
  let x75 := ((x73 + 1) % 18446744073709551616)
  let x76 := (if x59 then (Nat.lor (Nat.land x74 (18446744073709551615 - (if x75 >= 64 then 0 else (1 * 2 ^ x75) % 18446744073709551616))) (if x75 >= 64 then 0 else (1 * 2 ^ x75) % 18446744073709551616)) else x74)
  let x77 := ((x75 + 1) % 18446744073709551616)
  let x78 := (if x64 then (Nat.lor (Nat.land x76 (18446744073709551615 - (if x77 >= 64 then 0 else (1 * 2 ^ x77) % 18446744073709551616))) (if x77 >= 64 then 0 else (1 * 2 ^ x77) % 18446744073709551616)) else x76)
  let x79 := ((x77 + 1) % 18446744073709551616)
  let x80 := (if x69 then (Nat.lor (Nat.land x78 (18446744073709551615 - (if x79 >= 64 then 0 else (1 * 2 ^ x79) % 18446744073709551616))) (if x79 >= 64 then 0 else (1 * 2 ^ x79) % 18446744073709551616)) else x78)
  let x81 := ((x79 + 1) % 18446744073709551616)
  let x82 := x80
  let x83 := x36
  let x84 := 0
  let x85 := 0
  let x86 := false
  let x87 := 0
  let x88 := (Nat.xor ((x87 / 1) % 4294967296) x83)
  let x89 := (Nat.land (if x87 >= 64 then 0 else x82 / 2 ^ x87) 1)
  let x90 := ((!x86) || (x88 < x85))
  let x91 := (x89 == 1)
  let x92 := ((0 == 0) && (!x38) && x91 && x90)
  let x93 := (if x92 then ((x87 / 1) % 4294967296) else x84)
  let x94 := (if x92 then x88 else x85)
  let x95 := (if x92 then true else x86)
  let x96 := ((0 == 0) && (!x38))
  let x97 := (if x96 then ((x87 + 1) % 18446744073709551616) else x87)
  let x98 := (Nat.land (if x97 >= 64 then 0 else x82 / 2 ^ x97) 1)
  let x99 := (x98 == 1)
  env |>.push x36 |>.push (if x37 then 1 else 0) |>.push (if x38 then 1 else 0) |>.push (if x39 then 1 else 0) |>.push x40 |>.push (if x41 then 1 else 0) |>.push x42 |>.push (if x43 then 1 else 0) |>.push (if x44 then 1 else 0) |>.push (if x45 then 1 else 0) |>.push (if x46 then 1 else 0) |>.push (if x47 then 1 else 0) |>.push (if x48 then 1 else 0) |>.push (if x49 then 1 else 0) |>.push (if x50 then 1 else 0) |>.push (if x51 then 1 else 0) |>.push x52 |>.push x53 |>.push (if x54 then 1 else 0) |>.push (if x55 then 1 else 0) |>.push x56 |>.push x57 |>.push x58 |>.push (if x59 then 1 else 0) |>.push (if x60 then 1 else 0) |>.push x61 |>.push x62 |>.push x63 |>.push (if x64 then 1 else 0) |>.push (if x65 then 1 else 0) |>.push x66 |>.push x67 |>.push x68 |>.push (if x69 then 1 else 0) |>.push (if x70 then 1 else 0) |>.push x71 |>.push x72 |>.push x73 |>.push x74 |>.push x75 |>.push x76 |>.push x77 |>.push x78 |>.push x79 |>.push x80 |>.push x81 |>.push x82 |>.push x83 |>.push x84 |>.push x85 |>.push (if x86 then 1 else 0) |>.push x87 |>.push x88 |>.push x89 |>.push (if x90 then 1 else 0) |>.push (if x91 then 1 else 0) |>.push (if x92 then 1 else 0) |>.push x93 |>.push x94 |>.push (if x95 then 1 else 0) |>.push (if x96 then 1 else 0) |>.push x97 |>.push x98 |>.push (if x99 then 1 else 0)
private def CcStreamArbiterCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x100 := (if ((0 == 0) && (!(env[38]! != 0)) && (env[99]! != 0)) then (Nat.xor (((env[97]! % 18446744073709551616) / 1) % 4294967296) (env[83]! % 4294967296)) else (env[88]! % 4294967296))
  let x101 := ((!(env[95]! != 0)) || (x100 < (env[94]! % 4294967296)))
  let x102 := ((0 == 0) && (!(env[38]! != 0)) && (env[99]! != 0) && x101)
  let x103 := (if x102 then (((env[97]! % 18446744073709551616) / 1) % 4294967296) else (env[93]! % 4294967296))
  let x104 := (if x102 then x100 else (env[94]! % 4294967296))
  let x105 := (if x102 then true else (env[95]! != 0))
  let x106 := (if (env[96]! != 0) then (((env[97]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[97]! % 18446744073709551616))
  let x107 := (Nat.land (if x106 >= 64 then 0 else (env[82]! % 18446744073709551616) / 2 ^ x106) 1)
  let x108 := (x107 == 1)
  let x109 := (if ((0 == 0) && (!(env[38]! != 0)) && x108) then (Nat.xor ((x106 / 1) % 4294967296) (env[83]! % 4294967296)) else x100)
  let x110 := ((!x105) || (x109 < x104))
  let x111 := ((0 == 0) && (!(env[38]! != 0)) && x108 && x110)
  let x112 := (if x111 then ((x106 / 1) % 4294967296) else x103)
  let x113 := (if x111 then x109 else x104)
  let x114 := (if x111 then true else x105)
  let x115 := (if (env[96]! != 0) then ((x106 + 1) % 18446744073709551616) else x106)
  let x116 := (Nat.land (if x115 >= 64 then 0 else (env[82]! % 18446744073709551616) / 2 ^ x115) 1)
  let x117 := (x116 == 1)
  let x118 := (if ((0 == 0) && (!(env[38]! != 0)) && x117) then (Nat.xor ((x115 / 1) % 4294967296) (env[83]! % 4294967296)) else x109)
  let x119 := ((!x114) || (x118 < x113))
  let x120 := ((0 == 0) && (!(env[38]! != 0)) && x117 && x119)
  let x121 := (if x120 then ((x115 / 1) % 4294967296) else x112)
  let x122 := (if x120 then x118 else x113)
  let x123 := (if x120 then true else x114)
  let x124 := (if (env[96]! != 0) then ((x115 + 1) % 18446744073709551616) else x115)
  let x125 := 1
  let x126 := 0
  let x127 := (if ((0 == 0) && (!(env[38]! != 0)) && (!x123) && (x125 < ((4 / 1) % 4294967296))) then ((x125 * 2) % 4294967296) else x125)
  let x128 := ((0 == 0) && (!(env[38]! != 0)) && (!x123))
  let x129 := (if x128 then ((x126 + 1) % 18446744073709551616) else x126)
  let x130 := (if ((0 == 0) && (!(env[38]! != 0)) && (!x123) && (x127 < ((4 / 1) % 4294967296))) then ((x127 * 2) % 4294967296) else x127)
  let x131 := (if x128 then ((x129 + 1) % 18446744073709551616) else x129)
  let x132 := (if ((0 == 0) && (!(env[38]! != 0)) && (!x123) && (x130 < ((4 / 1) % 4294967296))) then ((x130 * 2) % 4294967296) else x130)
  let x133 := (if x128 then ((x131 + 1) % 18446744073709551616) else x131)
  let x134 := (if ((0 == 0) && (!(env[38]! != 0)) && (!x123) && (x132 < ((4 / 1) % 4294967296))) then ((x132 * 2) % 4294967296) else x132)
  let x135 := (if x128 then ((x133 + 1) % 18446744073709551616) else x133)
  let x136 := (if ((0 == 0) && (!(env[38]! != 0)) && (!x123) && (x134 < ((4 / 1) % 4294967296))) then ((x134 * 2) % 4294967296) else x134)
  let x137 := (if x128 then ((x135 + 1) % 18446744073709551616) else x135)
  let x138 := (if ((0 == 0) && (!(env[38]! != 0)) && (!x123) && (x136 < ((4 / 1) % 4294967296))) then ((x136 * 2) % 4294967296) else x136)
  let x139 := (if x128 then ((x137 + 1) % 18446744073709551616) else x137)
  let x140 := (if ((0 == 0) && (!(env[38]! != 0)) && (!x123) && (x138 < ((4 / 1) % 4294967296))) then ((x138 * 2) % 4294967296) else x138)
  let x141 := (if x128 then ((x139 + 1) % 18446744073709551616) else x139)
  let x142 := (env[80]! % 18446744073709551616)
  let x143 := 0
  let x144 := 0
  let x145 := 0
  let x146 := false
  let x147 := 0
  let x148 := (Nat.xor x147 x143)
  let x149 := (Nat.land (if x147 >= 64 then 0 else x142 / 2 ^ x147) 1)
  let x150 := (x149 == 1)
  let x151 := ((!x146) || (x148 < x145))
  let x152 := ((!(0 == 0)) && (0 == 1) && x150 && x151)
  let x153 := (if x152 then ((x147 / 1) % 4294967296) else x144)
  let x154 := (if x152 then ((x148 / 1) % 4294967296) else x145)
  let x155 := (if x152 then true else x146)
  let x156 := ((!(0 == 0)) && (0 == 1))
  let x157 := (if x156 then ((x147 + 1) % 18446744073709551616) else x147)
  let x158 := (Nat.land (if x157 >= 64 then 0 else x142 / 2 ^ x157) 1)
  let x159 := (x158 == 1)
  let x160 := (if ((!(0 == 0)) && (0 == 1) && x159) then (Nat.xor x157 x143) else x148)
  let x161 := ((!x155) || (x160 < x154))
  let x162 := ((!(0 == 0)) && (0 == 1) && x159 && x161)
  let x163 := (if x162 then ((x157 / 1) % 4294967296) else x153)
  env |>.push x100 |>.push (if x101 then 1 else 0) |>.push (if x102 then 1 else 0) |>.push x103 |>.push x104 |>.push (if x105 then 1 else 0) |>.push x106 |>.push x107 |>.push (if x108 then 1 else 0) |>.push x109 |>.push (if x110 then 1 else 0) |>.push (if x111 then 1 else 0) |>.push x112 |>.push x113 |>.push (if x114 then 1 else 0) |>.push x115 |>.push x116 |>.push (if x117 then 1 else 0) |>.push x118 |>.push (if x119 then 1 else 0) |>.push (if x120 then 1 else 0) |>.push x121 |>.push x122 |>.push (if x123 then 1 else 0) |>.push x124 |>.push x125 |>.push x126 |>.push x127 |>.push (if x128 then 1 else 0) |>.push x129 |>.push x130 |>.push x131 |>.push x132 |>.push x133 |>.push x134 |>.push x135 |>.push x136 |>.push x137 |>.push x138 |>.push x139 |>.push x140 |>.push x141 |>.push x142 |>.push x143 |>.push x144 |>.push x145 |>.push (if x146 then 1 else 0) |>.push x147 |>.push x148 |>.push x149 |>.push (if x150 then 1 else 0) |>.push (if x151 then 1 else 0) |>.push (if x152 then 1 else 0) |>.push x153 |>.push x154 |>.push (if x155 then 1 else 0) |>.push (if x156 then 1 else 0) |>.push x157 |>.push x158 |>.push (if x159 then 1 else 0) |>.push x160 |>.push (if x161 then 1 else 0) |>.push (if x162 then 1 else 0) |>.push x163
private def CcStreamArbiterCL_chunk2 (env cseEnv : Array Nat) : Array Nat :=
  let x164 := (if (env[162]! != 0) then (((env[160]! % 18446744073709551616) / 1) % 4294967296) else (env[154]! % 4294967296))
  let x165 := (if (env[162]! != 0) then true else (env[155]! != 0))
  let x166 := (if (env[156]! != 0) then (((env[157]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[157]! % 18446744073709551616))
  let x167 := (Nat.land (if x166 >= 64 then 0 else (env[142]! % 18446744073709551616) / 2 ^ x166) 1)
  let x168 := (x167 == 1)
  let x169 := (if ((!(0 == 0)) && (0 == 1) && x168) then (Nat.xor x166 (env[143]! % 18446744073709551616)) else (env[160]! % 18446744073709551616))
  let x170 := ((!x165) || (x169 < x164))
  let x171 := ((!(0 == 0)) && (0 == 1) && x168 && x170)
  let x172 := (if x171 then ((x166 / 1) % 4294967296) else (env[163]! % 4294967296))
  let x173 := (if x171 then ((x169 / 1) % 4294967296) else x164)
  let x174 := (if x171 then true else x165)
  let x175 := (if (env[156]! != 0) then ((x166 + 1) % 18446744073709551616) else x166)
  let x176 := (Nat.land (if x175 >= 64 then 0 else (env[142]! % 18446744073709551616) / 2 ^ x175) 1)
  let x177 := (x176 == 1)
  let x178 := (if ((!(0 == 0)) && (0 == 1) && x177) then (Nat.xor x175 (env[143]! % 18446744073709551616)) else x169)
  let x179 := ((!x174) || (x178 < x173))
  let x180 := ((!(0 == 0)) && (0 == 1) && x177 && x179)
  let x181 := (if x180 then ((x175 / 1) % 4294967296) else x172)
  let x182 := (if x180 then ((x178 / 1) % 4294967296) else x173)
  let x183 := (if x180 then true else x174)
  let x184 := (if (env[156]! != 0) then ((x175 + 1) % 18446744073709551616) else x175)
  let x185 := 1
  let x186 := 0
  let x187 := (if ((!(0 == 0)) && (0 == 1) && (!x183) && (x185 < 4)) then ((x185 * 2) % 4294967296) else x185)
  let x188 := ((!(0 == 0)) && (0 == 1) && (!x183))
  let x189 := (if x188 then ((x186 + 1) % 18446744073709551616) else x186)
  let x190 := (if ((!(0 == 0)) && (0 == 1) && (!x183) && (x187 < 4)) then ((x187 * 2) % 4294967296) else x187)
  let x191 := (if x188 then ((x189 + 1) % 18446744073709551616) else x189)
  let x192 := (if ((!(0 == 0)) && (0 == 1) && (!x183) && (x190 < 4)) then ((x190 * 2) % 4294967296) else x190)
  let x193 := (if x188 then ((x191 + 1) % 18446744073709551616) else x191)
  let x194 := (if ((!(0 == 0)) && (0 == 1) && (!x183) && (x192 < 4)) then ((x192 * 2) % 4294967296) else x192)
  let x195 := (if x188 then ((x193 + 1) % 18446744073709551616) else x193)
  let x196 := (if ((!(0 == 0)) && (0 == 1) && (!x183) && (x194 < 4)) then ((x194 * 2) % 4294967296) else x194)
  let x197 := (if x188 then ((x195 + 1) % 18446744073709551616) else x195)
  let x198 := (if ((!(0 == 0)) && (0 == 1) && (!x183) && (x196 < 4)) then ((x196 * 2) % 4294967296) else x196)
  let x199 := (if x188 then ((x197 + 1) % 18446744073709551616) else x197)
  let x200 := (if ((!(0 == 0)) && (0 == 1) && (!x183) && (x198 < 4)) then ((x198 * 2) % 4294967296) else x198)
  let x201 := (if x188 then ((x199 + 1) % 18446744073709551616) else x199)
  let x202 := (if (env[156]! != 0) then (if x183 then x181 else ((x200 + 4294967296 - 1) % 4294967296)) else (if (0 == 0) then (if (env[38]! != 0) then (env[40]! % 4294967296) else (if (env[123]! != 0) then (env[121]! % 4294967296) else (((env[140]! % 4294967296) + 4294967296 - 1) % 4294967296))) else 0))
  let x203 := (if (env[156]! != 0) then (if x183 then true else false) else (if (0 == 0) then (if (env[38]! != 0) then ((Nat.land (if (env[40]! % 4294967296) >= 64 then 0 else (env[80]! % 18446744073709551616) / 2 ^ (env[40]! % 4294967296)) 1) == 1) else (if (env[123]! != 0) then true else false)) else false))
  let x204 := (if (x202 == 0) then (env[56]! % 18446744073709551616) else (if (x202 == 1) then (env[61]! % 18446744073709551616) else (if (x202 == 2) then (env[66]! % 18446744073709551616) else (env[71]! % 18446744073709551616))))
  let x205 := x202
  let x206 := (if (x203 && (env[32]! != 0) && (x202 == 0)) then true else (env[55]! != 0))
  let x207 := (if (x203 && (env[32]! != 0) && (x202 == 1)) then true else (env[60]! != 0))
  let x208 := (if (x203 && (env[32]! != 0) && (x202 == 2)) then true else (env[65]! != 0))
  let x209 := (if (x203 && (env[32]! != 0) && (x202 == 3)) then true else (env[70]! != 0))
  let x210 := (if (env[38]! != 0) then (env[42]! % 18446744073709551616) else (env[80]! % 18446744073709551616))
  let x211 := x210
  let x212 := (env[36]! % 4294967296)
  let x213 := 0
  let x214 := 0
  let x215 := (if (x203 && (env[32]! != 0) && (0 == 0) && (((x214 / 1) % 4294967296) > x212) && ((Nat.land (if x214 >= 64 then 0 else x211 / 2 ^ x214) 1) == 1)) then (Nat.lor (Nat.land x213 (18446744073709551615 - (if x214 >= 64 then 0 else (1 * 2 ^ x214) % 18446744073709551616))) (if x214 >= 64 then 0 else (1 * 2 ^ x214) % 18446744073709551616)) else x213)
  let x216 := (x203 && (env[32]! != 0) && (0 == 0))
  let x217 := (if x216 then ((x214 + 1) % 18446744073709551616) else x214)
  let x218 := (if (x203 && (env[32]! != 0) && (0 == 0) && (((x217 / 1) % 4294967296) > x212) && ((Nat.land (if x217 >= 64 then 0 else x211 / 2 ^ x217) 1) == 1)) then (Nat.lor (Nat.land x215 (18446744073709551615 - (if x217 >= 64 then 0 else (1 * 2 ^ x217) % 18446744073709551616))) (if x217 >= 64 then 0 else (1 * 2 ^ x217) % 18446744073709551616)) else x215)
  let x219 := (if x216 then ((x217 + 1) % 18446744073709551616) else x217)
  let x220 := (if (x203 && (env[32]! != 0) && (0 == 0) && (((x219 / 1) % 4294967296) > x212) && ((Nat.land (if x219 >= 64 then 0 else x211 / 2 ^ x219) 1) == 1)) then (Nat.lor (Nat.land x218 (18446744073709551615 - (if x219 >= 64 then 0 else (1 * 2 ^ x219) % 18446744073709551616))) (if x219 >= 64 then 0 else (1 * 2 ^ x219) % 18446744073709551616)) else x218)
  let x221 := (if x216 then ((x219 + 1) % 18446744073709551616) else x219)
  let x222 := (if (x203 && (env[32]! != 0) && (0 == 0) && (((x221 / 1) % 4294967296) > x212) && ((Nat.land (if x221 >= 64 then 0 else x211 / 2 ^ x221) 1) == 1)) then (Nat.lor (Nat.land x220 (18446744073709551615 - (if x221 >= 64 then 0 else (1 * 2 ^ x221) % 18446744073709551616))) (if x221 >= 64 then 0 else (1 * 2 ^ x221) % 18446744073709551616)) else x220)
  let x223 := (if x216 then ((x221 + 1) % 18446744073709551616) else x221)
  let x224 := x222
  let x225 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x226 := false
  let x227 := 0
  env |>.push x164 |>.push (if x165 then 1 else 0) |>.push x166 |>.push x167 |>.push (if x168 then 1 else 0) |>.push x169 |>.push (if x170 then 1 else 0) |>.push (if x171 then 1 else 0) |>.push x172 |>.push x173 |>.push (if x174 then 1 else 0) |>.push x175 |>.push x176 |>.push (if x177 then 1 else 0) |>.push x178 |>.push (if x179 then 1 else 0) |>.push (if x180 then 1 else 0) |>.push x181 |>.push x182 |>.push (if x183 then 1 else 0) |>.push x184 |>.push x185 |>.push x186 |>.push x187 |>.push (if x188 then 1 else 0) |>.push x189 |>.push x190 |>.push x191 |>.push x192 |>.push x193 |>.push x194 |>.push x195 |>.push x196 |>.push x197 |>.push x198 |>.push x199 |>.push x200 |>.push x201 |>.push x202 |>.push (if x203 then 1 else 0) |>.push x204 |>.push x205 |>.push (if x206 then 1 else 0) |>.push (if x207 then 1 else 0) |>.push (if x208 then 1 else 0) |>.push (if x209 then 1 else 0) |>.push x210 |>.push x211 |>.push x212 |>.push x213 |>.push x214 |>.push x215 |>.push (if x216 then 1 else 0) |>.push x217 |>.push x218 |>.push x219 |>.push x220 |>.push x221 |>.push x222 |>.push x223 |>.push x224 |>.push x225 |>.push (if x226 then 1 else 0) |>.push x227
private def CcStreamArbiterCL_chunk3 (env cseEnv : Array Nat) : Array Nat :=
  let x228 := (Nat.land (if (env[227]! % 18446744073709551616) >= 64 then 0 else (env[224]! % 18446744073709551616) / 2 ^ (env[227]! % 18446744073709551616)) 1)
  let x229 := (x228 == 1)
  let x230 := ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && (!((env[222]! % 18446744073709551616) == 0)) && x229 && (!(env[226]! != 0)))
  let x231 := (if x230 then (((env[227]! % 18446744073709551616) / 1) % 4294967296) else (env[225]! % 4294967296))
  let x232 := (if x230 then true else (env[226]! != 0))
  let x233 := ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && (!((env[222]! % 18446744073709551616) == 0)))
  let x234 := (if x233 then (((env[227]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[227]! % 18446744073709551616))
  let x235 := (Nat.land (if x234 >= 64 then 0 else (env[224]! % 18446744073709551616) / 2 ^ x234) 1)
  let x236 := (x235 == 1)
  let x237 := ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && (!((env[222]! % 18446744073709551616) == 0)) && x236 && (!x232))
  let x238 := (if x237 then ((x234 / 1) % 4294967296) else x231)
  let x239 := (if x237 then true else x232)
  let x240 := (if x233 then ((x234 + 1) % 18446744073709551616) else x234)
  let x241 := (Nat.land (if x240 >= 64 then 0 else (env[224]! % 18446744073709551616) / 2 ^ x240) 1)
  let x242 := (x241 == 1)
  let x243 := ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && (!((env[222]! % 18446744073709551616) == 0)) && x242 && (!x239))
  let x244 := (if x243 then ((x240 / 1) % 4294967296) else x238)
  let x245 := (if x243 then true else x239)
  let x246 := (if x233 then ((x240 + 1) % 18446744073709551616) else x240)
  let x247 := (Nat.land (if x246 >= 64 then 0 else (env[224]! % 18446744073709551616) / 2 ^ x246) 1)
  let x248 := (x247 == 1)
  let x249 := ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && (!((env[222]! % 18446744073709551616) == 0)) && x248 && (!x245))
  let x250 := (if x249 then ((x246 / 1) % 4294967296) else x244)
  let x251 := (if x249 then true else x245)
  let x252 := (if x233 then ((x246 + 1) % 18446744073709551616) else x246)
  let x253 := (env[211]! % 18446744073709551616)
  let x254 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x255 := false
  let x256 := 0
  let x257 := (Nat.land (if x256 >= 64 then 0 else x253 / 2 ^ x256) 1)
  let x258 := (!(!((env[222]! % 18446744073709551616) == 0)))
  let x259 := (x257 == 1)
  let x260 := ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && x258 && x259 && (!x255))
  let x261 := (if x260 then ((x256 / 1) % 4294967296) else x254)
  let x262 := (if x260 then true else x255)
  let x263 := ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && x258)
  let x264 := (if x263 then ((x256 + 1) % 18446744073709551616) else x256)
  let x265 := (Nat.land (if x264 >= 64 then 0 else x253 / 2 ^ x264) 1)
  let x266 := (x265 == 1)
  let x267 := ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && x258 && x266 && (!x262))
  let x268 := (if x267 then ((x264 / 1) % 4294967296) else x261)
  let x269 := (if x267 then true else x262)
  let x270 := (if x263 then ((x264 + 1) % 18446744073709551616) else x264)
  let x271 := (Nat.land (if x270 >= 64 then 0 else x253 / 2 ^ x270) 1)
  let x272 := (x271 == 1)
  let x273 := ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && x258 && x272 && (!x269))
  let x274 := (if x273 then ((x270 / 1) % 4294967296) else x268)
  let x275 := (if x273 then true else x269)
  let x276 := (if x263 then ((x270 + 1) % 18446744073709551616) else x270)
  let x277 := (Nat.land (if x276 >= 64 then 0 else x253 / 2 ^ x276) 1)
  let x278 := (x277 == 1)
  let x279 := ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && x258 && x278 && (!x275))
  let x280 := (if x279 then ((x276 / 1) % 4294967296) else x274)
  let x281 := (if x279 then true else x275)
  let x282 := (if x263 then ((x276 + 1) % 18446744073709551616) else x276)
  let x283 := (if (env[216]! != 0) then (if (!((env[222]! % 18446744073709551616) == 0)) then x250 else x280) else (env[14]! % 4294967296))
  let x284 := (if (env[216]! != 0) then true else (env[37]! != 0))
  let x285 := (if (env[216]! != 0) then false else (env[17]! != 0))
  let x286 := (if (env[216]! != 0) then true else (env[39]! != 0))
  let x287 := ((env[203]! != 0) && (!(env[32]! != 0)) && (0 == 0) && (!(env[38]! != 0)))
  let x288 := (if x287 then true else x285)
  let x289 := (if x287 then true else x286)
  let x290 := (if x287 then (env[202]! % 4294967296) else (env[20]! % 4294967296))
  let x291 := (if x287 then true else (env[41]! != 0))
  env |>.push x228 |>.push (if x229 then 1 else 0) |>.push (if x230 then 1 else 0) |>.push x231 |>.push (if x232 then 1 else 0) |>.push (if x233 then 1 else 0) |>.push x234 |>.push x235 |>.push (if x236 then 1 else 0) |>.push (if x237 then 1 else 0) |>.push x238 |>.push (if x239 then 1 else 0) |>.push x240 |>.push x241 |>.push (if x242 then 1 else 0) |>.push (if x243 then 1 else 0) |>.push x244 |>.push (if x245 then 1 else 0) |>.push x246 |>.push x247 |>.push (if x248 then 1 else 0) |>.push (if x249 then 1 else 0) |>.push x250 |>.push (if x251 then 1 else 0) |>.push x252 |>.push x253 |>.push x254 |>.push (if x255 then 1 else 0) |>.push x256 |>.push x257 |>.push (if x258 then 1 else 0) |>.push (if x259 then 1 else 0) |>.push (if x260 then 1 else 0) |>.push x261 |>.push (if x262 then 1 else 0) |>.push (if x263 then 1 else 0) |>.push x264 |>.push x265 |>.push (if x266 then 1 else 0) |>.push (if x267 then 1 else 0) |>.push x268 |>.push (if x269 then 1 else 0) |>.push x270 |>.push x271 |>.push (if x272 then 1 else 0) |>.push (if x273 then 1 else 0) |>.push x274 |>.push (if x275 then 1 else 0) |>.push x276 |>.push x277 |>.push (if x278 then 1 else 0) |>.push (if x279 then 1 else 0) |>.push x280 |>.push (if x281 then 1 else 0) |>.push x282 |>.push x283 |>.push (if x284 then 1 else 0) |>.push (if x285 then 1 else 0) |>.push (if x286 then 1 else 0) |>.push (if x287 then 1 else 0) |>.push (if x288 then 1 else 0) |>.push (if x289 then 1 else 0) |>.push x290 |>.push (if x291 then 1 else 0)
private def CcStreamArbiterCL_chunk4 (env cseEnv : Array Nat) : Array Nat :=
  let x292 := (if (env[287]! != 0) then (env[80]! % 18446744073709551616) else (env[23]! % 18446744073709551616))
  let x293 := (if (env[287]! != 0) then true else (env[43]! != 0))
  let x294 := 0
  let x295 := 0
  let x296 := (if ((env[33]! != 0) && (env[54]! != 0)) then (Nat.lor (Nat.land x294 (18446744073709551615 - (if x295 >= 64 then 0 else (1 * 2 ^ x295) % 18446744073709551616))) (if x295 >= 64 then 0 else (1 * 2 ^ x295) % 18446744073709551616)) else x294)
  let x297 := (if (env[33]! != 0) then ((x295 + 1) % 18446744073709551616) else x295)
  let x298 := (if ((env[33]! != 0) && (env[59]! != 0)) then (Nat.lor (Nat.land x296 (18446744073709551615 - (if x297 >= 64 then 0 else (1 * 2 ^ x297) % 18446744073709551616))) (if x297 >= 64 then 0 else (1 * 2 ^ x297) % 18446744073709551616)) else x296)
  let x299 := (if (env[33]! != 0) then ((x297 + 1) % 18446744073709551616) else x297)
  let x300 := (if ((env[33]! != 0) && (env[64]! != 0)) then (Nat.lor (Nat.land x298 (18446744073709551615 - (if x299 >= 64 then 0 else (1 * 2 ^ x299) % 18446744073709551616))) (if x299 >= 64 then 0 else (1 * 2 ^ x299) % 18446744073709551616)) else x298)
  let x301 := (if (env[33]! != 0) then ((x299 + 1) % 18446744073709551616) else x299)
  let x302 := (if ((env[33]! != 0) && (env[69]! != 0)) then (Nat.lor (Nat.land x300 (18446744073709551615 - (if x301 >= 64 then 0 else (1 * 2 ^ x301) % 18446744073709551616))) (if x301 >= 64 then 0 else (1 * 2 ^ x301) % 18446744073709551616)) else x300)
  let x303 := (if (env[33]! != 0) then ((x301 + 1) % 18446744073709551616) else x301)
  let x304 := x302
  let x305 := (env[36]! % 4294967296)
  let x306 := 0
  let x307 := 0
  let x308 := false
  let x309 := 0
  let x310 := (Nat.xor ((x309 / 1) % 4294967296) x305)
  let x311 := (Nat.land (if x309 >= 64 then 0 else x304 / 2 ^ x309) 1)
  let x312 := ((!x308) || (x310 < x307))
  let x313 := (x311 == 1)
  let x314 := ((env[33]! != 0) && (0 == 0) && (!(env[38]! != 0)) && x313 && x312)
  let x315 := (if x314 then ((x309 / 1) % 4294967296) else x306)
  let x316 := (if x314 then x310 else x307)
  let x317 := (if x314 then true else x308)
  let x318 := ((env[33]! != 0) && (0 == 0) && (!(env[38]! != 0)))
  let x319 := (if x318 then ((x309 + 1) % 18446744073709551616) else x309)
  let x320 := (Nat.land (if x319 >= 64 then 0 else x304 / 2 ^ x319) 1)
  let x321 := (x320 == 1)
  let x322 := (if ((env[33]! != 0) && (0 == 0) && (!(env[38]! != 0)) && x321) then (Nat.xor ((x319 / 1) % 4294967296) x305) else x310)
  let x323 := ((!x317) || (x322 < x316))
  let x324 := ((env[33]! != 0) && (0 == 0) && (!(env[38]! != 0)) && x321 && x323)
  let x325 := (if x324 then ((x319 / 1) % 4294967296) else x315)
  let x326 := (if x324 then x322 else x316)
  let x327 := (if x324 then true else x317)
  let x328 := (if x318 then ((x319 + 1) % 18446744073709551616) else x319)
  let x329 := (Nat.land (if x328 >= 64 then 0 else x304 / 2 ^ x328) 1)
  let x330 := (x329 == 1)
  let x331 := (if ((env[33]! != 0) && (0 == 0) && (!(env[38]! != 0)) && x330) then (Nat.xor ((x328 / 1) % 4294967296) x305) else x322)
  let x332 := ((!x327) || (x331 < x326))
  let x333 := ((env[33]! != 0) && (0 == 0) && (!(env[38]! != 0)) && x330 && x332)
  let x334 := (if x333 then ((x328 / 1) % 4294967296) else x325)
  let x335 := (if x333 then x331 else x326)
  let x336 := (if x333 then true else x327)
  let x337 := (if x318 then ((x328 + 1) % 18446744073709551616) else x328)
  let x338 := (Nat.land (if x337 >= 64 then 0 else x304 / 2 ^ x337) 1)
  let x339 := (x338 == 1)
  let x340 := (if ((env[33]! != 0) && (0 == 0) && (!(env[38]! != 0)) && x339) then (Nat.xor ((x337 / 1) % 4294967296) x305) else x331)
  let x341 := ((!x336) || (x340 < x335))
  let x342 := ((env[33]! != 0) && (0 == 0) && (!(env[38]! != 0)) && x339 && x341)
  let x343 := (if x342 then ((x337 / 1) % 4294967296) else x334)
  let x344 := (if x342 then x340 else x335)
  let x345 := (if x342 then true else x336)
  let x346 := (if x318 then ((x337 + 1) % 18446744073709551616) else x337)
  let x347 := 1
  let x348 := 0
  let x349 := (if ((env[33]! != 0) && (0 == 0) && (!(env[38]! != 0)) && (!x345) && (x347 < ((4 / 1) % 4294967296))) then ((x347 * 2) % 4294967296) else x347)
  let x350 := ((env[33]! != 0) && (0 == 0) && (!(env[38]! != 0)) && (!x345))
  let x351 := (if x350 then ((x348 + 1) % 18446744073709551616) else x348)
  let x352 := (if ((env[33]! != 0) && (0 == 0) && (!(env[38]! != 0)) && (!x345) && (x349 < ((4 / 1) % 4294967296))) then ((x349 * 2) % 4294967296) else x349)
  let x353 := (if x350 then ((x351 + 1) % 18446744073709551616) else x351)
  let x354 := (if ((env[33]! != 0) && (0 == 0) && (!(env[38]! != 0)) && (!x345) && (x352 < ((4 / 1) % 4294967296))) then ((x352 * 2) % 4294967296) else x352)
  let x355 := (if x350 then ((x353 + 1) % 18446744073709551616) else x353)
  env |>.push x292 |>.push (if x293 then 1 else 0) |>.push x294 |>.push x295 |>.push x296 |>.push x297 |>.push x298 |>.push x299 |>.push x300 |>.push x301 |>.push x302 |>.push x303 |>.push x304 |>.push x305 |>.push x306 |>.push x307 |>.push (if x308 then 1 else 0) |>.push x309 |>.push x310 |>.push x311 |>.push (if x312 then 1 else 0) |>.push (if x313 then 1 else 0) |>.push (if x314 then 1 else 0) |>.push x315 |>.push x316 |>.push (if x317 then 1 else 0) |>.push (if x318 then 1 else 0) |>.push x319 |>.push x320 |>.push (if x321 then 1 else 0) |>.push x322 |>.push (if x323 then 1 else 0) |>.push (if x324 then 1 else 0) |>.push x325 |>.push x326 |>.push (if x327 then 1 else 0) |>.push x328 |>.push x329 |>.push (if x330 then 1 else 0) |>.push x331 |>.push (if x332 then 1 else 0) |>.push (if x333 then 1 else 0) |>.push x334 |>.push x335 |>.push (if x336 then 1 else 0) |>.push x337 |>.push x338 |>.push (if x339 then 1 else 0) |>.push x340 |>.push (if x341 then 1 else 0) |>.push (if x342 then 1 else 0) |>.push x343 |>.push x344 |>.push (if x345 then 1 else 0) |>.push x346 |>.push x347 |>.push x348 |>.push x349 |>.push (if x350 then 1 else 0) |>.push x351 |>.push x352 |>.push x353 |>.push x354 |>.push x355
private def CcStreamArbiterCL_chunk5 (env cseEnv : Array Nat) : Array Nat :=
  let x356 := (if ((env[33]! != 0) && (0 == 0) && (!(env[38]! != 0)) && (!(env[345]! != 0)) && ((env[354]! % 4294967296) < ((4 / 1) % 4294967296))) then (((env[354]! % 4294967296) * 2) % 4294967296) else (env[354]! % 4294967296))
  let x357 := (if (env[350]! != 0) then (((env[355]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[355]! % 18446744073709551616))
  let x358 := (if ((env[33]! != 0) && (0 == 0) && (!(env[38]! != 0)) && (!(env[345]! != 0)) && (x356 < ((4 / 1) % 4294967296))) then ((x356 * 2) % 4294967296) else x356)
  let x359 := (if (env[350]! != 0) then ((x357 + 1) % 18446744073709551616) else x357)
  let x360 := (if ((env[33]! != 0) && (0 == 0) && (!(env[38]! != 0)) && (!(env[345]! != 0)) && (x358 < ((4 / 1) % 4294967296))) then ((x358 * 2) % 4294967296) else x358)
  let x361 := (if (env[350]! != 0) then ((x359 + 1) % 18446744073709551616) else x359)
  let x362 := (if ((env[33]! != 0) && (0 == 0) && (!(env[38]! != 0)) && (!(env[345]! != 0)) && (x360 < ((4 / 1) % 4294967296))) then ((x360 * 2) % 4294967296) else x360)
  let x363 := (if (env[350]! != 0) then ((x361 + 1) % 18446744073709551616) else x361)
  let x364 := (env[302]! % 18446744073709551616)
  let x365 := 0
  let x366 := 0
  let x367 := 0
  let x368 := false
  let x369 := 0
  let x370 := (Nat.xor x369 x365)
  let x371 := (Nat.land (if x369 >= 64 then 0 else x364 / 2 ^ x369) 1)
  let x372 := (x371 == 1)
  let x373 := ((!x368) || (x370 < x367))
  let x374 := ((env[33]! != 0) && (!(0 == 0)) && (0 == 1) && x372 && x373)
  let x375 := (if x374 then ((x369 / 1) % 4294967296) else x366)
  let x376 := (if x374 then ((x370 / 1) % 4294967296) else x367)
  let x377 := (if x374 then true else x368)
  let x378 := ((env[33]! != 0) && (!(0 == 0)) && (0 == 1))
  let x379 := (if x378 then ((x369 + 1) % 18446744073709551616) else x369)
  let x380 := (Nat.land (if x379 >= 64 then 0 else x364 / 2 ^ x379) 1)
  let x381 := (x380 == 1)
  let x382 := (if ((env[33]! != 0) && (!(0 == 0)) && (0 == 1) && x381) then (Nat.xor x379 x365) else x370)
  let x383 := ((!x377) || (x382 < x376))
  let x384 := ((env[33]! != 0) && (!(0 == 0)) && (0 == 1) && x381 && x383)
  let x385 := (if x384 then ((x379 / 1) % 4294967296) else x375)
  let x386 := (if x384 then ((x382 / 1) % 4294967296) else x376)
  let x387 := (if x384 then true else x377)
  let x388 := (if x378 then ((x379 + 1) % 18446744073709551616) else x379)
  let x389 := (Nat.land (if x388 >= 64 then 0 else x364 / 2 ^ x388) 1)
  let x390 := (x389 == 1)
  let x391 := (if ((env[33]! != 0) && (!(0 == 0)) && (0 == 1) && x390) then (Nat.xor x388 x365) else x382)
  let x392 := ((!x387) || (x391 < x386))
  let x393 := ((env[33]! != 0) && (!(0 == 0)) && (0 == 1) && x390 && x392)
  let x394 := (if x393 then ((x388 / 1) % 4294967296) else x385)
  let x395 := (if x393 then ((x391 / 1) % 4294967296) else x386)
  let x396 := (if x393 then true else x387)
  let x397 := (if x378 then ((x388 + 1) % 18446744073709551616) else x388)
  let x398 := (Nat.land (if x397 >= 64 then 0 else x364 / 2 ^ x397) 1)
  let x399 := (x398 == 1)
  let x400 := (if ((env[33]! != 0) && (!(0 == 0)) && (0 == 1) && x399) then (Nat.xor x397 x365) else x391)
  let x401 := ((!x396) || (x400 < x395))
  let x402 := ((env[33]! != 0) && (!(0 == 0)) && (0 == 1) && x399 && x401)
  let x403 := (if x402 then ((x397 / 1) % 4294967296) else x394)
  let x404 := (if x402 then ((x400 / 1) % 4294967296) else x395)
  let x405 := (if x402 then true else x396)
  let x406 := (if x378 then ((x397 + 1) % 18446744073709551616) else x397)
  let x407 := 1
  let x408 := 0
  let x409 := (if ((env[33]! != 0) && (!(0 == 0)) && (0 == 1) && (!x405) && (x407 < 4)) then ((x407 * 2) % 4294967296) else x407)
  let x410 := ((env[33]! != 0) && (!(0 == 0)) && (0 == 1) && (!x405))
  let x411 := (if x410 then ((x408 + 1) % 18446744073709551616) else x408)
  let x412 := (if ((env[33]! != 0) && (!(0 == 0)) && (0 == 1) && (!x405) && (x409 < 4)) then ((x409 * 2) % 4294967296) else x409)
  let x413 := (if x410 then ((x411 + 1) % 18446744073709551616) else x411)
  let x414 := (if ((env[33]! != 0) && (!(0 == 0)) && (0 == 1) && (!x405) && (x412 < 4)) then ((x412 * 2) % 4294967296) else x412)
  let x415 := (if x410 then ((x413 + 1) % 18446744073709551616) else x413)
  let x416 := (if ((env[33]! != 0) && (!(0 == 0)) && (0 == 1) && (!x405) && (x414 < 4)) then ((x414 * 2) % 4294967296) else x414)
  let x417 := (if x410 then ((x415 + 1) % 18446744073709551616) else x415)
  let x418 := (if ((env[33]! != 0) && (!(0 == 0)) && (0 == 1) && (!x405) && (x416 < 4)) then ((x416 * 2) % 4294967296) else x416)
  let x419 := (if x410 then ((x417 + 1) % 18446744073709551616) else x417)
  env |>.push x356 |>.push x357 |>.push x358 |>.push x359 |>.push x360 |>.push x361 |>.push x362 |>.push x363 |>.push x364 |>.push x365 |>.push x366 |>.push x367 |>.push (if x368 then 1 else 0) |>.push x369 |>.push x370 |>.push x371 |>.push (if x372 then 1 else 0) |>.push (if x373 then 1 else 0) |>.push (if x374 then 1 else 0) |>.push x375 |>.push x376 |>.push (if x377 then 1 else 0) |>.push (if x378 then 1 else 0) |>.push x379 |>.push x380 |>.push (if x381 then 1 else 0) |>.push x382 |>.push (if x383 then 1 else 0) |>.push (if x384 then 1 else 0) |>.push x385 |>.push x386 |>.push (if x387 then 1 else 0) |>.push x388 |>.push x389 |>.push (if x390 then 1 else 0) |>.push x391 |>.push (if x392 then 1 else 0) |>.push (if x393 then 1 else 0) |>.push x394 |>.push x395 |>.push (if x396 then 1 else 0) |>.push x397 |>.push x398 |>.push (if x399 then 1 else 0) |>.push x400 |>.push (if x401 then 1 else 0) |>.push (if x402 then 1 else 0) |>.push x403 |>.push x404 |>.push (if x405 then 1 else 0) |>.push x406 |>.push x407 |>.push x408 |>.push x409 |>.push (if x410 then 1 else 0) |>.push x411 |>.push x412 |>.push x413 |>.push x414 |>.push x415 |>.push x416 |>.push x417 |>.push x418 |>.push x419
private def CcStreamArbiterCL_chunk6 (env cseEnv : Array Nat) : Array Nat :=
  let x420 := (if ((env[33]! != 0) && (!(0 == 0)) && (0 == 1) && (!(env[405]! != 0)) && ((env[418]! % 4294967296) < 4)) then (((env[418]! % 4294967296) * 2) % 4294967296) else (env[418]! % 4294967296))
  let x421 := (if (env[410]! != 0) then (((env[419]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[419]! % 18446744073709551616))
  let x422 := (if ((env[33]! != 0) && (!(0 == 0)) && (0 == 1) && (!(env[405]! != 0)) && (x420 < 4)) then ((x420 * 2) % 4294967296) else x420)
  let x423 := (if (env[410]! != 0) then ((x421 + 1) % 18446744073709551616) else x421)
  let x424 := 0
  let x425 := 0
  let x426 := (if ((env[34]! != 0) && (env[54]! != 0)) then (Nat.lor (Nat.land x424 (18446744073709551615 - (if x425 >= 64 then 0 else (1 * 2 ^ x425) % 18446744073709551616))) (if x425 >= 64 then 0 else (1 * 2 ^ x425) % 18446744073709551616)) else x424)
  let x427 := (if (env[34]! != 0) then ((x425 + 1) % 18446744073709551616) else x425)
  let x428 := (if ((env[34]! != 0) && (env[59]! != 0)) then (Nat.lor (Nat.land x426 (18446744073709551615 - (if x427 >= 64 then 0 else (1 * 2 ^ x427) % 18446744073709551616))) (if x427 >= 64 then 0 else (1 * 2 ^ x427) % 18446744073709551616)) else x426)
  let x429 := (if (env[34]! != 0) then ((x427 + 1) % 18446744073709551616) else x427)
  let x430 := (if ((env[34]! != 0) && (env[64]! != 0)) then (Nat.lor (Nat.land x428 (18446744073709551615 - (if x429 >= 64 then 0 else (1 * 2 ^ x429) % 18446744073709551616))) (if x429 >= 64 then 0 else (1 * 2 ^ x429) % 18446744073709551616)) else x428)
  let x431 := (if (env[34]! != 0) then ((x429 + 1) % 18446744073709551616) else x429)
  let x432 := (if ((env[34]! != 0) && (env[69]! != 0)) then (Nat.lor (Nat.land x430 (18446744073709551615 - (if x431 >= 64 then 0 else (1 * 2 ^ x431) % 18446744073709551616))) (if x431 >= 64 then 0 else (1 * 2 ^ x431) % 18446744073709551616)) else x430)
  let x433 := (if (env[34]! != 0) then ((x431 + 1) % 18446744073709551616) else x431)
  let x434 := x432
  let x435 := (env[36]! % 4294967296)
  let x436 := 0
  let x437 := 0
  let x438 := false
  let x439 := 0
  let x440 := (Nat.xor ((x439 / 1) % 4294967296) x435)
  let x441 := (Nat.land (if x439 >= 64 then 0 else x434 / 2 ^ x439) 1)
  let x442 := ((!x438) || (x440 < x437))
  let x443 := (x441 == 1)
  let x444 := ((env[34]! != 0) && (0 == 0) && (!(env[38]! != 0)) && x443 && x442)
  let x445 := (if x444 then ((x439 / 1) % 4294967296) else x436)
  let x446 := (if x444 then x440 else x437)
  let x447 := (if x444 then true else x438)
  let x448 := ((env[34]! != 0) && (0 == 0) && (!(env[38]! != 0)))
  let x449 := (if x448 then ((x439 + 1) % 18446744073709551616) else x439)
  let x450 := (Nat.land (if x449 >= 64 then 0 else x434 / 2 ^ x449) 1)
  let x451 := (x450 == 1)
  let x452 := (if ((env[34]! != 0) && (0 == 0) && (!(env[38]! != 0)) && x451) then (Nat.xor ((x449 / 1) % 4294967296) x435) else x440)
  let x453 := ((!x447) || (x452 < x446))
  let x454 := ((env[34]! != 0) && (0 == 0) && (!(env[38]! != 0)) && x451 && x453)
  let x455 := (if x454 then ((x449 / 1) % 4294967296) else x445)
  let x456 := (if x454 then x452 else x446)
  let x457 := (if x454 then true else x447)
  let x458 := (if x448 then ((x449 + 1) % 18446744073709551616) else x449)
  let x459 := (Nat.land (if x458 >= 64 then 0 else x434 / 2 ^ x458) 1)
  let x460 := (x459 == 1)
  let x461 := (if ((env[34]! != 0) && (0 == 0) && (!(env[38]! != 0)) && x460) then (Nat.xor ((x458 / 1) % 4294967296) x435) else x452)
  let x462 := ((!x457) || (x461 < x456))
  let x463 := ((env[34]! != 0) && (0 == 0) && (!(env[38]! != 0)) && x460 && x462)
  let x464 := (if x463 then ((x458 / 1) % 4294967296) else x455)
  let x465 := (if x463 then x461 else x456)
  let x466 := (if x463 then true else x457)
  let x467 := (if x448 then ((x458 + 1) % 18446744073709551616) else x458)
  let x468 := (Nat.land (if x467 >= 64 then 0 else x434 / 2 ^ x467) 1)
  let x469 := (x468 == 1)
  let x470 := (if ((env[34]! != 0) && (0 == 0) && (!(env[38]! != 0)) && x469) then (Nat.xor ((x467 / 1) % 4294967296) x435) else x461)
  let x471 := ((!x466) || (x470 < x465))
  let x472 := ((env[34]! != 0) && (0 == 0) && (!(env[38]! != 0)) && x469 && x471)
  let x473 := (if x472 then ((x467 / 1) % 4294967296) else x464)
  let x474 := (if x472 then x470 else x465)
  let x475 := (if x472 then true else x466)
  let x476 := (if x448 then ((x467 + 1) % 18446744073709551616) else x467)
  let x477 := 1
  let x478 := 0
  let x479 := (if ((env[34]! != 0) && (0 == 0) && (!(env[38]! != 0)) && (!x475) && (x477 < ((4 / 1) % 4294967296))) then ((x477 * 2) % 4294967296) else x477)
  let x480 := ((env[34]! != 0) && (0 == 0) && (!(env[38]! != 0)) && (!x475))
  let x481 := (if x480 then ((x478 + 1) % 18446744073709551616) else x478)
  let x482 := (if ((env[34]! != 0) && (0 == 0) && (!(env[38]! != 0)) && (!x475) && (x479 < ((4 / 1) % 4294967296))) then ((x479 * 2) % 4294967296) else x479)
  let x483 := (if x480 then ((x481 + 1) % 18446744073709551616) else x481)
  env |>.push x420 |>.push x421 |>.push x422 |>.push x423 |>.push x424 |>.push x425 |>.push x426 |>.push x427 |>.push x428 |>.push x429 |>.push x430 |>.push x431 |>.push x432 |>.push x433 |>.push x434 |>.push x435 |>.push x436 |>.push x437 |>.push (if x438 then 1 else 0) |>.push x439 |>.push x440 |>.push x441 |>.push (if x442 then 1 else 0) |>.push (if x443 then 1 else 0) |>.push (if x444 then 1 else 0) |>.push x445 |>.push x446 |>.push (if x447 then 1 else 0) |>.push (if x448 then 1 else 0) |>.push x449 |>.push x450 |>.push (if x451 then 1 else 0) |>.push x452 |>.push (if x453 then 1 else 0) |>.push (if x454 then 1 else 0) |>.push x455 |>.push x456 |>.push (if x457 then 1 else 0) |>.push x458 |>.push x459 |>.push (if x460 then 1 else 0) |>.push x461 |>.push (if x462 then 1 else 0) |>.push (if x463 then 1 else 0) |>.push x464 |>.push x465 |>.push (if x466 then 1 else 0) |>.push x467 |>.push x468 |>.push (if x469 then 1 else 0) |>.push x470 |>.push (if x471 then 1 else 0) |>.push (if x472 then 1 else 0) |>.push x473 |>.push x474 |>.push (if x475 then 1 else 0) |>.push x476 |>.push x477 |>.push x478 |>.push x479 |>.push (if x480 then 1 else 0) |>.push x481 |>.push x482 |>.push x483
private def CcStreamArbiterCL_chunk7 (env cseEnv : Array Nat) : Array Nat :=
  let x484 := (if ((env[34]! != 0) && (0 == 0) && (!(env[38]! != 0)) && (!(env[475]! != 0)) && ((env[482]! % 4294967296) < ((4 / 1) % 4294967296))) then (((env[482]! % 4294967296) * 2) % 4294967296) else (env[482]! % 4294967296))
  let x485 := (if (env[480]! != 0) then (((env[483]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[483]! % 18446744073709551616))
  let x486 := (if ((env[34]! != 0) && (0 == 0) && (!(env[38]! != 0)) && (!(env[475]! != 0)) && (x484 < ((4 / 1) % 4294967296))) then ((x484 * 2) % 4294967296) else x484)
  let x487 := (if (env[480]! != 0) then ((x485 + 1) % 18446744073709551616) else x485)
  let x488 := (if ((env[34]! != 0) && (0 == 0) && (!(env[38]! != 0)) && (!(env[475]! != 0)) && (x486 < ((4 / 1) % 4294967296))) then ((x486 * 2) % 4294967296) else x486)
  let x489 := (if (env[480]! != 0) then ((x487 + 1) % 18446744073709551616) else x487)
  let x490 := (if ((env[34]! != 0) && (0 == 0) && (!(env[38]! != 0)) && (!(env[475]! != 0)) && (x488 < ((4 / 1) % 4294967296))) then ((x488 * 2) % 4294967296) else x488)
  let x491 := (if (env[480]! != 0) then ((x489 + 1) % 18446744073709551616) else x489)
  let x492 := (if ((env[34]! != 0) && (0 == 0) && (!(env[38]! != 0)) && (!(env[475]! != 0)) && (x490 < ((4 / 1) % 4294967296))) then ((x490 * 2) % 4294967296) else x490)
  let x493 := (if (env[480]! != 0) then ((x491 + 1) % 18446744073709551616) else x491)
  let x494 := (env[432]! % 18446744073709551616)
  let x495 := 0
  let x496 := 0
  let x497 := 0
  let x498 := false
  let x499 := 0
  let x500 := (Nat.xor x499 x495)
  let x501 := (Nat.land (if x499 >= 64 then 0 else x494 / 2 ^ x499) 1)
  let x502 := (x501 == 1)
  let x503 := ((!x498) || (x500 < x497))
  let x504 := ((env[34]! != 0) && (!(0 == 0)) && (0 == 1) && x502 && x503)
  let x505 := (if x504 then ((x499 / 1) % 4294967296) else x496)
  let x506 := (if x504 then ((x500 / 1) % 4294967296) else x497)
  let x507 := (if x504 then true else x498)
  let x508 := ((env[34]! != 0) && (!(0 == 0)) && (0 == 1))
  let x509 := (if x508 then ((x499 + 1) % 18446744073709551616) else x499)
  let x510 := (Nat.land (if x509 >= 64 then 0 else x494 / 2 ^ x509) 1)
  let x511 := (x510 == 1)
  let x512 := (if ((env[34]! != 0) && (!(0 == 0)) && (0 == 1) && x511) then (Nat.xor x509 x495) else x500)
  let x513 := ((!x507) || (x512 < x506))
  let x514 := ((env[34]! != 0) && (!(0 == 0)) && (0 == 1) && x511 && x513)
  let x515 := (if x514 then ((x509 / 1) % 4294967296) else x505)
  let x516 := (if x514 then ((x512 / 1) % 4294967296) else x506)
  let x517 := (if x514 then true else x507)
  let x518 := (if x508 then ((x509 + 1) % 18446744073709551616) else x509)
  let x519 := (Nat.land (if x518 >= 64 then 0 else x494 / 2 ^ x518) 1)
  let x520 := (x519 == 1)
  let x521 := (if ((env[34]! != 0) && (!(0 == 0)) && (0 == 1) && x520) then (Nat.xor x518 x495) else x512)
  let x522 := ((!x517) || (x521 < x516))
  let x523 := ((env[34]! != 0) && (!(0 == 0)) && (0 == 1) && x520 && x522)
  let x524 := (if x523 then ((x518 / 1) % 4294967296) else x515)
  let x525 := (if x523 then ((x521 / 1) % 4294967296) else x516)
  let x526 := (if x523 then true else x517)
  let x527 := (if x508 then ((x518 + 1) % 18446744073709551616) else x518)
  let x528 := (Nat.land (if x527 >= 64 then 0 else x494 / 2 ^ x527) 1)
  let x529 := (x528 == 1)
  let x530 := (if ((env[34]! != 0) && (!(0 == 0)) && (0 == 1) && x529) then (Nat.xor x527 x495) else x521)
  let x531 := ((!x526) || (x530 < x525))
  let x532 := ((env[34]! != 0) && (!(0 == 0)) && (0 == 1) && x529 && x531)
  let x533 := (if x532 then ((x527 / 1) % 4294967296) else x524)
  let x534 := (if x532 then ((x530 / 1) % 4294967296) else x525)
  let x535 := (if x532 then true else x526)
  let x536 := (if x508 then ((x527 + 1) % 18446744073709551616) else x527)
  let x537 := 1
  let x538 := 0
  let x539 := (if ((env[34]! != 0) && (!(0 == 0)) && (0 == 1) && (!x535) && (x537 < 4)) then ((x537 * 2) % 4294967296) else x537)
  let x540 := ((env[34]! != 0) && (!(0 == 0)) && (0 == 1) && (!x535))
  let x541 := (if x540 then ((x538 + 1) % 18446744073709551616) else x538)
  let x542 := (if ((env[34]! != 0) && (!(0 == 0)) && (0 == 1) && (!x535) && (x539 < 4)) then ((x539 * 2) % 4294967296) else x539)
  let x543 := (if x540 then ((x541 + 1) % 18446744073709551616) else x541)
  let x544 := (if ((env[34]! != 0) && (!(0 == 0)) && (0 == 1) && (!x535) && (x542 < 4)) then ((x542 * 2) % 4294967296) else x542)
  let x545 := (if x540 then ((x543 + 1) % 18446744073709551616) else x543)
  let x546 := (if ((env[34]! != 0) && (!(0 == 0)) && (0 == 1) && (!x535) && (x544 < 4)) then ((x544 * 2) % 4294967296) else x544)
  let x547 := (if x540 then ((x545 + 1) % 18446744073709551616) else x545)
  env |>.push x484 |>.push x485 |>.push x486 |>.push x487 |>.push x488 |>.push x489 |>.push x490 |>.push x491 |>.push x492 |>.push x493 |>.push x494 |>.push x495 |>.push x496 |>.push x497 |>.push (if x498 then 1 else 0) |>.push x499 |>.push x500 |>.push x501 |>.push (if x502 then 1 else 0) |>.push (if x503 then 1 else 0) |>.push (if x504 then 1 else 0) |>.push x505 |>.push x506 |>.push (if x507 then 1 else 0) |>.push (if x508 then 1 else 0) |>.push x509 |>.push x510 |>.push (if x511 then 1 else 0) |>.push x512 |>.push (if x513 then 1 else 0) |>.push (if x514 then 1 else 0) |>.push x515 |>.push x516 |>.push (if x517 then 1 else 0) |>.push x518 |>.push x519 |>.push (if x520 then 1 else 0) |>.push x521 |>.push (if x522 then 1 else 0) |>.push (if x523 then 1 else 0) |>.push x524 |>.push x525 |>.push (if x526 then 1 else 0) |>.push x527 |>.push x528 |>.push (if x529 then 1 else 0) |>.push x530 |>.push (if x531 then 1 else 0) |>.push (if x532 then 1 else 0) |>.push x533 |>.push x534 |>.push (if x535 then 1 else 0) |>.push x536 |>.push x537 |>.push x538 |>.push x539 |>.push (if x540 then 1 else 0) |>.push x541 |>.push x542 |>.push x543 |>.push x544 |>.push x545 |>.push x546 |>.push x547
private def CcStreamArbiterCL_chunk8 (env cseEnv : Array Nat) : Array Nat :=
  let x548 := (if ((env[34]! != 0) && (!(0 == 0)) && (0 == 1) && (!(env[535]! != 0)) && ((env[546]! % 4294967296) < 4)) then (((env[546]! % 4294967296) * 2) % 4294967296) else (env[546]! % 4294967296))
  let x549 := (if (env[540]! != 0) then (((env[547]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[547]! % 18446744073709551616))
  let x550 := (if ((env[34]! != 0) && (!(0 == 0)) && (0 == 1) && (!(env[535]! != 0)) && (x548 < 4)) then ((x548 * 2) % 4294967296) else x548)
  let x551 := (if (env[540]! != 0) then ((x549 + 1) % 18446744073709551616) else x549)
  let x552 := (if ((env[34]! != 0) && (!(0 == 0)) && (0 == 1) && (!(env[535]! != 0)) && (x550 < 4)) then ((x550 * 2) % 4294967296) else x550)
  let x553 := (if (env[540]! != 0) then ((x551 + 1) % 18446744073709551616) else x551)
  let x554 := ((env[34]! != 0) && (0 == 0))
  let x555 := (if (env[508]! != 0) then (if (env[535]! != 0) then (env[533]! % 4294967296) else ((x552 + 4294967296 - 1) % 4294967296)) else (if x554 then (if (env[38]! != 0) then (env[40]! % 4294967296) else (if (env[475]! != 0) then (env[473]! % 4294967296) else (((env[492]! % 4294967296) + 4294967296 - 1) % 4294967296))) else 0))
  let x556 := (if (env[508]! != 0) then (if (env[535]! != 0) then true else false) else (if x554 then (if (env[38]! != 0) then ((Nat.land (if (env[40]! % 4294967296) >= 64 then 0 else (env[432]! % 18446744073709551616) / 2 ^ (env[40]! % 4294967296)) 1) == 1) else (if (env[475]! != 0) then true else false)) else false))
  let x557 := 0
  let x558 := 0
  let x559 := (if ((env[35]! != 0) && (env[54]! != 0)) then (Nat.lor (Nat.land x557 (18446744073709551615 - (if x558 >= 64 then 0 else (1 * 2 ^ x558) % 18446744073709551616))) (if x558 >= 64 then 0 else (1 * 2 ^ x558) % 18446744073709551616)) else x557)
  let x560 := (if (env[35]! != 0) then ((x558 + 1) % 18446744073709551616) else x558)
  let x561 := (if ((env[35]! != 0) && (env[59]! != 0)) then (Nat.lor (Nat.land x559 (18446744073709551615 - (if x560 >= 64 then 0 else (1 * 2 ^ x560) % 18446744073709551616))) (if x560 >= 64 then 0 else (1 * 2 ^ x560) % 18446744073709551616)) else x559)
  let x562 := (if (env[35]! != 0) then ((x560 + 1) % 18446744073709551616) else x560)
  let x563 := (if ((env[35]! != 0) && (env[64]! != 0)) then (Nat.lor (Nat.land x561 (18446744073709551615 - (if x562 >= 64 then 0 else (1 * 2 ^ x562) % 18446744073709551616))) (if x562 >= 64 then 0 else (1 * 2 ^ x562) % 18446744073709551616)) else x561)
  let x564 := (if (env[35]! != 0) then ((x562 + 1) % 18446744073709551616) else x562)
  let x565 := (if ((env[35]! != 0) && (env[69]! != 0)) then (Nat.lor (Nat.land x563 (18446744073709551615 - (if x564 >= 64 then 0 else (1 * 2 ^ x564) % 18446744073709551616))) (if x564 >= 64 then 0 else (1 * 2 ^ x564) % 18446744073709551616)) else x563)
  let x566 := (if (env[35]! != 0) then ((x564 + 1) % 18446744073709551616) else x564)
  env |>.push x548 |>.push x549 |>.push x550 |>.push x551 |>.push x552 |>.push x553 |>.push (if x554 then 1 else 0) |>.push x555 |>.push (if x556 then 1 else 0) |>.push x557 |>.push x558 |>.push x559 |>.push x560 |>.push x561 |>.push x562 |>.push x563 |>.push x564 |>.push x565 |>.push x566
def CcStreamArbiterCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := CcStreamArbiterCL_cse env
  let env := CcStreamArbiterCL_chunk0 env cseEnv
  let env := CcStreamArbiterCL_chunk1 env cseEnv
  let env := CcStreamArbiterCL_chunk2 env cseEnv
  let env := CcStreamArbiterCL_chunk3 env cseEnv
  let env := CcStreamArbiterCL_chunk4 env cseEnv
  let env := CcStreamArbiterCL_chunk5 env cseEnv
  let env := CcStreamArbiterCL_chunk6 env cseEnv
  let env := CcStreamArbiterCL_chunk7 env cseEnv
  let env := CcStreamArbiterCL_chunk8 env cseEnv
  let cse0 := (!(!((env[222]! % 18446744073709551616) == 0)))
  let cse1 := (if ((env[202]! % 4294967296) == 2) then (env[64]! != 0) else (env[69]! != 0))
  let cse2 := (if ((env[202]! % 4294967296) == 1) then (env[59]! != 0) else cse1)
  let cse3 := (if ((env[202]! % 4294967296) == 0) then (env[54]! != 0) else cse2)
  let cse4 := (!cse3)
  ([(if (env[54]! != 0) then 1 else 0), (if (env[206]! != 0) then 1 else 0), (env[56]! % 18446744073709551616), (if (env[59]! != 0) then 1 else 0), (if (env[207]! != 0) then 1 else 0), (env[61]! % 18446744073709551616), (if (env[64]! != 0) then 1 else 0), (if (env[208]! != 0) then 1 else 0), (env[66]! % 18446744073709551616), (if (env[69]! != 0) then 1 else 0), (if (env[209]! != 0) then 1 else 0), (env[71]! % 18446744073709551616), (env[36]! % 4294967296), (if (env[284]! != 0) then 1 else 0), (env[283]! % 4294967296), (if (env[38]! != 0) then 1 else 0), (if (env[289]! != 0) then 1 else 0), (if (env[288]! != 0) then 1 else 0), (env[40]! % 4294967296), (if (env[291]! != 0) then 1 else 0), (env[290]! % 4294967296), (env[42]! % 18446744073709551616), (if (env[293]! != 0) then 1 else 0), (env[292]! % 18446744073709551616)], [(if (env[33]! != 0) then (if ((env[33]! != 0) && (!(0 == 0)) && (0 == 1)) then (if (env[405]! != 0) then (env[403]! % 4294967296) else (((env[422]! % 4294967296) + 4294967296 - 1) % 4294967296)) else (if ((env[33]! != 0) && (0 == 0)) then (if (env[38]! != 0) then (env[40]! % 4294967296) else (if (env[345]! != 0) then (env[343]! % 4294967296) else (((env[362]! % 4294967296) + 4294967296 - 1) % 4294967296))) else 0)) else 0), (if (if (env[34]! != 0) then (if (env[556]! != 0) then true else false) else false) then 1 else 0), (if (env[34]! != 0) then (if (env[556]! != 0) then (if ((env[555]! % 4294967296) == 0) then (env[56]! % 18446744073709551616) else (if ((env[555]! % 4294967296) == 1) then (env[61]! % 18446744073709551616) else (if ((env[555]! % 4294967296) == 2) then (env[66]! % 18446744073709551616) else (env[71]! % 18446744073709551616)))) else 0) else 0), (if (if (env[35]! != 0) then (!((env[565]! % 18446744073709551616) == 0)) else false) then 1 else 0)], [(if (((env[24]! != 0) && (0 >= 4)) || ((env[26]! != 0) && (1 >= 4)) || ((env[28]! != 0) && (2 >= 4)) || ((env[30]! != 0) && (3 >= 4)) || (0 >= 4) || ((env[54]! != 0) && ((env[73]! % 18446744073709551616) >= 64)) || (1 >= 4) || ((env[59]! != 0) && ((env[75]! % 18446744073709551616) >= 64)) || (2 >= 4) || ((env[64]! != 0) && ((env[77]! % 18446744073709551616) >= 64)) || (3 >= 4) || ((env[69]! != 0) && ((env[79]! % 18446744073709551616) >= 64)) || ((0 == 0) && (env[38]! != 0) && ((env[40]! % 4294967296) >= 64)) || ((0 == 0) && (!(env[38]! != 0)) && ((env[87]! % 18446744073709551616) >= 64)) || ((0 == 0) && (!(env[38]! != 0)) && ((env[97]! % 18446744073709551616) >= 64)) || ((0 == 0) && (!(env[38]! != 0)) && ((env[106]! % 18446744073709551616) >= 64)) || ((0 == 0) && (!(env[38]! != 0)) && ((env[115]! % 18446744073709551616) >= 64)) || ((!(0 == 0)) && (0 == 1) && ((env[147]! % 18446744073709551616) >= 64)) || ((!(0 == 0)) && (0 == 1) && ((env[157]! % 18446744073709551616) >= 64)) || ((!(0 == 0)) && (0 == 1) && ((env[166]! % 18446744073709551616) >= 64)) || ((!(0 == 0)) && (0 == 1) && ((env[175]! % 18446744073709551616) >= 64)) || ((env[203]! != 0) && ((env[202]! % 4294967296) >= 4)) || ((env[203]! != 0) && (env[32]! != 0) && ((env[202]! % 4294967296) >= 4)) || ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && ((((env[214]! % 18446744073709551616) / 1) % 4294967296) > (env[212]! % 4294967296)) && ((env[214]! % 18446744073709551616) >= 64)) || ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && ((((env[214]! % 18446744073709551616) / 1) % 4294967296) > (env[212]! % 4294967296)) && ((Nat.land (if (env[214]! % 18446744073709551616) >= 64 then 0 else (env[211]! % 18446744073709551616) / 2 ^ (env[214]! % 18446744073709551616)) 1) == 1) && ((env[214]! % 18446744073709551616) >= 64)) || ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && ((((env[217]! % 18446744073709551616) / 1) % 4294967296) > (env[212]! % 4294967296)) && ((env[217]! % 18446744073709551616) >= 64)) || ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && ((((env[217]! % 18446744073709551616) / 1) % 4294967296) > (env[212]! % 4294967296)) && ((Nat.land (if (env[217]! % 18446744073709551616) >= 64 then 0 else (env[211]! % 18446744073709551616) / 2 ^ (env[217]! % 18446744073709551616)) 1) == 1) && ((env[217]! % 18446744073709551616) >= 64)) || ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && ((((env[219]! % 18446744073709551616) / 1) % 4294967296) > (env[212]! % 4294967296)) && ((env[219]! % 18446744073709551616) >= 64)) || ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && ((((env[219]! % 18446744073709551616) / 1) % 4294967296) > (env[212]! % 4294967296)) && ((Nat.land (if (env[219]! % 18446744073709551616) >= 64 then 0 else (env[211]! % 18446744073709551616) / 2 ^ (env[219]! % 18446744073709551616)) 1) == 1) && ((env[219]! % 18446744073709551616) >= 64)) || ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && ((((env[221]! % 18446744073709551616) / 1) % 4294967296) > (env[212]! % 4294967296)) && ((env[221]! % 18446744073709551616) >= 64)) || ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && ((((env[221]! % 18446744073709551616) / 1) % 4294967296) > (env[212]! % 4294967296)) && ((Nat.land (if (env[221]! % 18446744073709551616) >= 64 then 0 else (env[211]! % 18446744073709551616) / 2 ^ (env[221]! % 18446744073709551616)) 1) == 1) && ((env[221]! % 18446744073709551616) >= 64)) || ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && (!((env[222]! % 18446744073709551616) == 0)) && ((env[227]! % 18446744073709551616) >= 64)) || ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && (!((env[222]! % 18446744073709551616) == 0)) && ((env[234]! % 18446744073709551616) >= 64)) || ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && (!((env[222]! % 18446744073709551616) == 0)) && ((env[240]! % 18446744073709551616) >= 64)) || ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && (!((env[222]! % 18446744073709551616) == 0)) && ((env[246]! % 18446744073709551616) >= 64)) || ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && cse0 && ((env[256]! % 18446744073709551616) >= 64)) || ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && cse0 && ((env[264]! % 18446744073709551616) >= 64)) || ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && cse0 && ((env[270]! % 18446744073709551616) >= 64)) || ((env[203]! != 0) && (env[32]! != 0) && (0 == 0) && cse0 && ((env[276]! % 18446744073709551616) >= 64)) || ((env[33]! != 0) && (0 >= 4)) || ((env[33]! != 0) && (env[54]! != 0) && ((env[295]! % 18446744073709551616) >= 64)) || ((env[33]! != 0) && (1 >= 4)) || ((env[33]! != 0) && (env[59]! != 0) && ((env[297]! % 18446744073709551616) >= 64)) || ((env[33]! != 0) && (2 >= 4)) || ((env[33]! != 0) && (env[64]! != 0) && ((env[299]! % 18446744073709551616) >= 64)) || ((env[33]! != 0) && (3 >= 4)) || ((env[33]! != 0) && (env[69]! != 0) && ((env[301]! % 18446744073709551616) >= 64)) || ((env[33]! != 0) && (0 == 0) && (!(env[38]! != 0)) && ((env[309]! % 18446744073709551616) >= 64)) || ((env[33]! != 0) && (0 == 0) && (!(env[38]! != 0)) && ((env[319]! % 18446744073709551616) >= 64)) || ((env[33]! != 0) && (0 == 0) && (!(env[38]! != 0)) && ((env[328]! % 18446744073709551616) >= 64)) || ((env[33]! != 0) && (0 == 0) && (!(env[38]! != 0)) && ((env[337]! % 18446744073709551616) >= 64)) || ((env[33]! != 0) && (!(0 == 0)) && (0 == 1) && ((env[369]! % 18446744073709551616) >= 64)) || ((env[33]! != 0) && (!(0 == 0)) && (0 == 1) && ((env[379]! % 18446744073709551616) >= 64)) || ((env[33]! != 0) && (!(0 == 0)) && (0 == 1) && ((env[388]! % 18446744073709551616) >= 64)) || ((env[33]! != 0) && (!(0 == 0)) && (0 == 1) && ((env[397]! % 18446744073709551616) >= 64)) || ((env[34]! != 0) && (0 >= 4)) || ((env[34]! != 0) && (env[54]! != 0) && ((env[425]! % 18446744073709551616) >= 64)) || ((env[34]! != 0) && (1 >= 4)) || ((env[34]! != 0) && (env[59]! != 0) && ((env[427]! % 18446744073709551616) >= 64)) || ((env[34]! != 0) && (2 >= 4)) || ((env[34]! != 0) && (env[64]! != 0) && ((env[429]! % 18446744073709551616) >= 64)) || ((env[34]! != 0) && (3 >= 4)) || ((env[34]! != 0) && (env[69]! != 0) && ((env[431]! % 18446744073709551616) >= 64)) || ((env[34]! != 0) && (0 == 0) && (env[38]! != 0) && ((env[40]! % 4294967296) >= 64)) || ((env[34]! != 0) && (0 == 0) && (!(env[38]! != 0)) && ((env[439]! % 18446744073709551616) >= 64)) || ((env[34]! != 0) && (0 == 0) && (!(env[38]! != 0)) && ((env[449]! % 18446744073709551616) >= 64)) || ((env[34]! != 0) && (0 == 0) && (!(env[38]! != 0)) && ((env[458]! % 18446744073709551616) >= 64)) || ((env[34]! != 0) && (0 == 0) && (!(env[38]! != 0)) && ((env[467]! % 18446744073709551616) >= 64)) || ((env[34]! != 0) && (!(0 == 0)) && (0 == 1) && ((env[499]! % 18446744073709551616) >= 64)) || ((env[34]! != 0) && (!(0 == 0)) && (0 == 1) && ((env[509]! % 18446744073709551616) >= 64)) || ((env[34]! != 0) && (!(0 == 0)) && (0 == 1) && ((env[518]! % 18446744073709551616) >= 64)) || ((env[34]! != 0) && (!(0 == 0)) && (0 == 1) && ((env[527]! % 18446744073709551616) >= 64)) || ((env[34]! != 0) && (env[556]! != 0) && ((env[555]! % 4294967296) >= 4)) || ((env[35]! != 0) && (0 >= 4)) || ((env[35]! != 0) && (env[54]! != 0) && ((env[558]! % 18446744073709551616) >= 64)) || ((env[35]! != 0) && (1 >= 4)) || ((env[35]! != 0) && (env[59]! != 0) && ((env[560]! % 18446744073709551616) >= 64)) || ((env[35]! != 0) && (2 >= 4)) || ((env[35]! != 0) && (env[64]! != 0) && ((env[562]! % 18446744073709551616) >= 64)) || ((env[35]! != 0) && (3 >= 4)) || ((env[35]! != 0) && (env[69]! != 0) && ((env[564]! % 18446744073709551616) >= 64))) then 1 else 0), (if (((env[24]! != 0) && (env[44]! != 0) && (!(env[45]! != 0))) || ((env[26]! != 0) && (env[46]! != 0) && (!(env[47]! != 0))) || ((env[28]! != 0) && (env[48]! != 0) && (!(env[49]! != 0))) || ((env[30]! != 0) && (env[50]! != 0) && (!(env[51]! != 0))) || ((env[203]! != 0) && cse4) || ((env[203]! != 0) && (env[32]! != 0) && (cse4 || (if ((env[202]! % 4294967296) == 0) then (env[55]! != 0) else (if ((env[202]! % 4294967296) == 1) then (env[60]! != 0) else (if ((env[202]! % 4294967296) == 2) then (env[65]! != 0) else (env[70]! != 0)))))) || ((env[34]! != 0) && (env[556]! != 0) && (!(if ((env[555]! % 4294967296) == 0) then (env[54]! != 0) else (if ((env[555]! % 4294967296) == 1) then (env[59]! != 0) else (if ((env[555]! % 4294967296) == 2) then (env[64]! != 0) else (env[69]! != 0))))))) then 1 else 0)], (((!(env[24]! != 0)) || (!(env[44]! != 0)) || (env[45]! != 0)) && ((!(env[26]! != 0)) || (!(env[46]! != 0)) || (env[47]! != 0)) && ((!(env[28]! != 0)) || (!(env[48]! != 0)) || (env[49]! != 0)) && ((!(env[30]! != 0)) || (!(env[50]! != 0)) || (env[51]! != 0))))
private def CcStreamArbiterCL_body4_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x294 := 0
  let x295 := 0
  let x296 := (if ((reads[7]! != 0) && (reads[0]! != 0)) then (Nat.lor (Nat.land x294 (18446744073709551615 - (if x295 >= 64 then 0 else (1 * 2 ^ x295) % 18446744073709551616))) (if x295 >= 64 then 0 else (1 * 2 ^ x295) % 18446744073709551616)) else x294)
  let x297 := (if (reads[7]! != 0) then ((x295 + 1) % 18446744073709551616) else x295)
  let x298 := (if ((reads[7]! != 0) && (reads[1]! != 0)) then (Nat.lor (Nat.land x296 (18446744073709551615 - (if x297 >= 64 then 0 else (1 * 2 ^ x297) % 18446744073709551616))) (if x297 >= 64 then 0 else (1 * 2 ^ x297) % 18446744073709551616)) else x296)
  let x299 := (if (reads[7]! != 0) then ((x297 + 1) % 18446744073709551616) else x297)
  let x300 := (if ((reads[7]! != 0) && (reads[2]! != 0)) then (Nat.lor (Nat.land x298 (18446744073709551615 - (if x299 >= 64 then 0 else (1 * 2 ^ x299) % 18446744073709551616))) (if x299 >= 64 then 0 else (1 * 2 ^ x299) % 18446744073709551616)) else x298)
  let x301 := (if (reads[7]! != 0) then ((x299 + 1) % 18446744073709551616) else x299)
  let x302 := (if ((reads[7]! != 0) && (reads[3]! != 0)) then (Nat.lor (Nat.land x300 (18446744073709551615 - (if x301 >= 64 then 0 else (1 * 2 ^ x301) % 18446744073709551616))) (if x301 >= 64 then 0 else (1 * 2 ^ x301) % 18446744073709551616)) else x300)
  let x304 := x302
  let x305 := (reads[4]! % 4294967296)
  let x306 := 0
  let x307 := 0
  let x308 := false
  let x309 := 0
  let x310 := (Nat.xor ((x309 / 1) % 4294967296) x305)
  let x89 := (Nat.land (if x309 >= 64 then 0 else x304 / 2 ^ x309) 1)
  let x90 := ((!x308) || (x310 < x307))
  let x91 := (x89 == 1)
  let x92 := ((reads[7]! != 0) && (0 == 0) && (!(reads[5]! != 0)) && x91 && x90)
  let x315 := (if x92 then ((x309 / 1) % 4294967296) else x306)
  let x316 := (if x92 then x310 else x307)
  let x317 := (if x92 then true else x308)
  let x96 := ((reads[7]! != 0) && (0 == 0) && (!(reads[5]! != 0)))
  let x319 := (if x96 then ((x309 + 1) % 18446744073709551616) else x309)
  let x98 := (Nat.land (if x319 >= 64 then 0 else x304 / 2 ^ x319) 1)
  let x99 := (x98 == 1)
  let x322 := (if ((reads[7]! != 0) && (0 == 0) && (!(reads[5]! != 0)) && x99) then (Nat.xor ((x319 / 1) % 4294967296) x305) else x310)
  let x101 := ((!x317) || (x322 < x316))
  let x102 := ((reads[7]! != 0) && (0 == 0) && (!(reads[5]! != 0)) && x99 && x101)
  let x325 := (if x102 then ((x319 / 1) % 4294967296) else x315)
  let x326 := (if x102 then x322 else x316)
  let x327 := (if x102 then true else x317)
  let x328 := (if x96 then ((x319 + 1) % 18446744073709551616) else x319)
  let x107 := (Nat.land (if x328 >= 64 then 0 else x304 / 2 ^ x328) 1)
  let x108 := (x107 == 1)
  let x331 := (if ((reads[7]! != 0) && (0 == 0) && (!(reads[5]! != 0)) && x108) then (Nat.xor ((x328 / 1) % 4294967296) x305) else x322)
  let x110 := ((!x327) || (x331 < x326))
  let x111 := ((reads[7]! != 0) && (0 == 0) && (!(reads[5]! != 0)) && x108 && x110)
  let x334 := (if x111 then ((x328 / 1) % 4294967296) else x325)
  let x335 := (if x111 then x331 else x326)
  let x336 := (if x111 then true else x327)
  let x337 := (if x96 then ((x328 + 1) % 18446744073709551616) else x328)
  let x116 := (Nat.land (if x337 >= 64 then 0 else x304 / 2 ^ x337) 1)
  let x117 := (x116 == 1)
  let x340 := (if ((reads[7]! != 0) && (0 == 0) && (!(reads[5]! != 0)) && x117) then (Nat.xor ((x337 / 1) % 4294967296) x305) else x331)
  let x119 := ((!x336) || (x340 < x335))
  let x120 := ((reads[7]! != 0) && (0 == 0) && (!(reads[5]! != 0)) && x117 && x119)
  env |>.push x294 |>.push x295 |>.push x296 |>.push x297 |>.push x298 |>.push x299 |>.push x300 |>.push x301 |>.push x302 |>.push x304 |>.push x305 |>.push x306 |>.push x307 |>.push (if x308 then 1 else 0) |>.push x309 |>.push x310 |>.push x89 |>.push (if x90 then 1 else 0) |>.push (if x91 then 1 else 0) |>.push (if x92 then 1 else 0) |>.push x315 |>.push x316 |>.push (if x317 then 1 else 0) |>.push (if x96 then 1 else 0) |>.push x319 |>.push x98 |>.push (if x99 then 1 else 0) |>.push x322 |>.push (if x101 then 1 else 0) |>.push (if x102 then 1 else 0) |>.push x325 |>.push x326 |>.push (if x327 then 1 else 0) |>.push x328 |>.push x107 |>.push (if x108 then 1 else 0) |>.push x331 |>.push (if x110 then 1 else 0) |>.push (if x111 then 1 else 0) |>.push x334 |>.push x335 |>.push (if x336 then 1 else 0) |>.push x337 |>.push x116 |>.push (if x117 then 1 else 0) |>.push x340 |>.push (if x119 then 1 else 0) |>.push (if x120 then 1 else 0)
private def CcStreamArbiterCL_body4_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x343 := (if (env[47]! != 0) then (((env[42]! % 18446744073709551616) / 1) % 4294967296) else (env[39]! % 4294967296))
  let x345 := (if (env[47]! != 0) then true else (env[41]! != 0))
  let x347 := 1
  let x349 := (if ((reads[7]! != 0) && (0 == 0) && (!(reads[5]! != 0)) && (!x345) && (x347 < ((4 / 1) % 4294967296))) then ((x347 * 2) % 4294967296) else x347)
  let x352 := (if ((reads[7]! != 0) && (0 == 0) && (!(reads[5]! != 0)) && (!x345) && (x349 < ((4 / 1) % 4294967296))) then ((x349 * 2) % 4294967296) else x349)
  let x354 := (if ((reads[7]! != 0) && (0 == 0) && (!(reads[5]! != 0)) && (!x345) && (x352 < ((4 / 1) % 4294967296))) then ((x352 * 2) % 4294967296) else x352)
  let x356 := (if ((reads[7]! != 0) && (0 == 0) && (!(reads[5]! != 0)) && (!x345) && (x354 < ((4 / 1) % 4294967296))) then ((x354 * 2) % 4294967296) else x354)
  let x358 := (if ((reads[7]! != 0) && (0 == 0) && (!(reads[5]! != 0)) && (!x345) && (x356 < ((4 / 1) % 4294967296))) then ((x356 * 2) % 4294967296) else x356)
  let x360 := (if ((reads[7]! != 0) && (0 == 0) && (!(reads[5]! != 0)) && (!x345) && (x358 < ((4 / 1) % 4294967296))) then ((x358 * 2) % 4294967296) else x358)
  let x362 := (if ((reads[7]! != 0) && (0 == 0) && (!(reads[5]! != 0)) && (!x345) && (x360 < ((4 / 1) % 4294967296))) then ((x360 * 2) % 4294967296) else x360)
  let x364 := (env[8]! % 18446744073709551616)
  let x365 := 0
  let x366 := 0
  let x367 := 0
  let x368 := false
  let x369 := 0
  let x370 := (Nat.xor x369 x365)
  let x128 := (Nat.land (if x369 >= 64 then 0 else x364 / 2 ^ x369) 1)
  let x149 := (x128 == 1)
  let x150 := ((!x368) || (x370 < x367))
  let x151 := ((reads[7]! != 0) && (!(0 == 0)) && (0 == 1) && x149 && x150)
  let x375 := (if x151 then ((x369 / 1) % 4294967296) else x366)
  let x376 := (if x151 then ((x370 / 1) % 4294967296) else x367)
  let x377 := (if x151 then true else x368)
  let x152 := ((reads[7]! != 0) && (!(0 == 0)) && (0 == 1))
  let x379 := (if x152 then ((x369 + 1) % 18446744073709551616) else x369)
  let x156 := (Nat.land (if x379 >= 64 then 0 else x364 / 2 ^ x379) 1)
  let x158 := (x156 == 1)
  let x382 := (if ((reads[7]! != 0) && (!(0 == 0)) && (0 == 1) && x158) then (Nat.xor x379 x365) else x370)
  let x159 := ((!x377) || (x382 < x376))
  let x161 := ((reads[7]! != 0) && (!(0 == 0)) && (0 == 1) && x158 && x159)
  let x385 := (if x161 then ((x379 / 1) % 4294967296) else x375)
  let x386 := (if x161 then ((x382 / 1) % 4294967296) else x376)
  let x387 := (if x161 then true else x377)
  let x388 := (if x152 then ((x379 + 1) % 18446744073709551616) else x379)
  let x162 := (Nat.land (if x388 >= 64 then 0 else x364 / 2 ^ x388) 1)
  let x167 := (x162 == 1)
  let x391 := (if ((reads[7]! != 0) && (!(0 == 0)) && (0 == 1) && x167) then (Nat.xor x388 x365) else x382)
  let x168 := ((!x387) || (x391 < x386))
  let x170 := ((reads[7]! != 0) && (!(0 == 0)) && (0 == 1) && x167 && x168)
  let x394 := (if x170 then ((x388 / 1) % 4294967296) else x385)
  let x395 := (if x170 then ((x391 / 1) % 4294967296) else x386)
  let x396 := (if x170 then true else x387)
  let x397 := (if x152 then ((x388 + 1) % 18446744073709551616) else x388)
  let x171 := (Nat.land (if x397 >= 64 then 0 else x364 / 2 ^ x397) 1)
  let x176 := (x171 == 1)
  let x400 := (if ((reads[7]! != 0) && (!(0 == 0)) && (0 == 1) && x176) then (Nat.xor x397 x365) else x391)
  let x177 := ((!x396) || (x400 < x395))
  env |>.push x343 |>.push (if x345 then 1 else 0) |>.push x347 |>.push x349 |>.push x352 |>.push x354 |>.push x356 |>.push x358 |>.push x360 |>.push x362 |>.push x364 |>.push x365 |>.push x366 |>.push x367 |>.push (if x368 then 1 else 0) |>.push x369 |>.push x370 |>.push x128 |>.push (if x149 then 1 else 0) |>.push (if x150 then 1 else 0) |>.push (if x151 then 1 else 0) |>.push x375 |>.push x376 |>.push (if x377 then 1 else 0) |>.push (if x152 then 1 else 0) |>.push x379 |>.push x156 |>.push (if x158 then 1 else 0) |>.push x382 |>.push (if x159 then 1 else 0) |>.push (if x161 then 1 else 0) |>.push x385 |>.push x386 |>.push (if x387 then 1 else 0) |>.push x388 |>.push x162 |>.push (if x167 then 1 else 0) |>.push x391 |>.push (if x168 then 1 else 0) |>.push (if x170 then 1 else 0) |>.push x394 |>.push x395 |>.push (if x396 then 1 else 0) |>.push x397 |>.push x171 |>.push (if x176 then 1 else 0) |>.push x400 |>.push (if x177 then 1 else 0)
private def CcStreamArbiterCL_body4_chunk2 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x179 := ((reads[7]! != 0) && (!(0 == 0)) && (0 == 1) && (env[93]! != 0) && (env[95]! != 0))
  let x403 := (if x179 then (((env[91]! % 18446744073709551616) / 1) % 4294967296) else (env[88]! % 4294967296))
  let x405 := (if x179 then true else (env[90]! != 0))
  let x407 := 1
  let x409 := (if ((reads[7]! != 0) && (!(0 == 0)) && (0 == 1) && (!x405) && (x407 < 4)) then ((x407 * 2) % 4294967296) else x407)
  let x412 := (if ((reads[7]! != 0) && (!(0 == 0)) && (0 == 1) && (!x405) && (x409 < 4)) then ((x409 * 2) % 4294967296) else x409)
  let x414 := (if ((reads[7]! != 0) && (!(0 == 0)) && (0 == 1) && (!x405) && (x412 < 4)) then ((x412 * 2) % 4294967296) else x412)
  let x416 := (if ((reads[7]! != 0) && (!(0 == 0)) && (0 == 1) && (!x405) && (x414 < 4)) then ((x414 * 2) % 4294967296) else x414)
  let x418 := (if ((reads[7]! != 0) && (!(0 == 0)) && (0 == 1) && (!x405) && (x416 < 4)) then ((x416 * 2) % 4294967296) else x416)
  let x420 := (if ((reads[7]! != 0) && (!(0 == 0)) && (0 == 1) && (!x405) && (x418 < 4)) then ((x418 * 2) % 4294967296) else x418)
  let x422 := (if ((reads[7]! != 0) && (!(0 == 0)) && (0 == 1) && (!x405) && (x420 < 4)) then ((x420 * 2) % 4294967296) else x420)
  env |>.push (if x179 then 1 else 0) |>.push x403 |>.push (if x405 then 1 else 0) |>.push x407 |>.push x409 |>.push x412 |>.push x414 |>.push x416 |>.push x418 |>.push x420 |>.push x422
private def CcStreamArbiterCL_body6_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x424 := 0
  let x425 := 0
  let x426 := (if ((reads[11]! != 0) && (reads[0]! != 0)) then (Nat.lor (Nat.land x424 (18446744073709551615 - (if x425 >= 64 then 0 else (1 * 2 ^ x425) % 18446744073709551616))) (if x425 >= 64 then 0 else (1 * 2 ^ x425) % 18446744073709551616)) else x424)
  let x427 := (if (reads[11]! != 0) then ((x425 + 1) % 18446744073709551616) else x425)
  let x428 := (if ((reads[11]! != 0) && (reads[2]! != 0)) then (Nat.lor (Nat.land x426 (18446744073709551615 - (if x427 >= 64 then 0 else (1 * 2 ^ x427) % 18446744073709551616))) (if x427 >= 64 then 0 else (1 * 2 ^ x427) % 18446744073709551616)) else x426)
  let x429 := (if (reads[11]! != 0) then ((x427 + 1) % 18446744073709551616) else x427)
  let x430 := (if ((reads[11]! != 0) && (reads[4]! != 0)) then (Nat.lor (Nat.land x428 (18446744073709551615 - (if x429 >= 64 then 0 else (1 * 2 ^ x429) % 18446744073709551616))) (if x429 >= 64 then 0 else (1 * 2 ^ x429) % 18446744073709551616)) else x428)
  let x431 := (if (reads[11]! != 0) then ((x429 + 1) % 18446744073709551616) else x429)
  let x432 := (if ((reads[11]! != 0) && (reads[6]! != 0)) then (Nat.lor (Nat.land x430 (18446744073709551615 - (if x431 >= 64 then 0 else (1 * 2 ^ x431) % 18446744073709551616))) (if x431 >= 64 then 0 else (1 * 2 ^ x431) % 18446744073709551616)) else x430)
  let x434 := x432
  let x435 := (reads[8]! % 4294967296)
  let x436 := 0
  let x437 := 0
  let x438 := false
  let x439 := 0
  let x440 := (Nat.xor ((x439 / 1) % 4294967296) x435)
  let x89 := (Nat.land (if x439 >= 64 then 0 else x434 / 2 ^ x439) 1)
  let x90 := ((!x438) || (x440 < x437))
  let x91 := (x89 == 1)
  let x92 := ((reads[11]! != 0) && (0 == 0) && (!(reads[9]! != 0)) && x91 && x90)
  let x445 := (if x92 then ((x439 / 1) % 4294967296) else x436)
  let x446 := (if x92 then x440 else x437)
  let x447 := (if x92 then true else x438)
  let x96 := ((reads[11]! != 0) && (0 == 0) && (!(reads[9]! != 0)))
  let x449 := (if x96 then ((x439 + 1) % 18446744073709551616) else x439)
  let x98 := (Nat.land (if x449 >= 64 then 0 else x434 / 2 ^ x449) 1)
  let x99 := (x98 == 1)
  let x452 := (if ((reads[11]! != 0) && (0 == 0) && (!(reads[9]! != 0)) && x99) then (Nat.xor ((x449 / 1) % 4294967296) x435) else x440)
  let x101 := ((!x447) || (x452 < x446))
  let x102 := ((reads[11]! != 0) && (0 == 0) && (!(reads[9]! != 0)) && x99 && x101)
  let x455 := (if x102 then ((x449 / 1) % 4294967296) else x445)
  let x456 := (if x102 then x452 else x446)
  let x457 := (if x102 then true else x447)
  let x458 := (if x96 then ((x449 + 1) % 18446744073709551616) else x449)
  let x107 := (Nat.land (if x458 >= 64 then 0 else x434 / 2 ^ x458) 1)
  let x108 := (x107 == 1)
  let x461 := (if ((reads[11]! != 0) && (0 == 0) && (!(reads[9]! != 0)) && x108) then (Nat.xor ((x458 / 1) % 4294967296) x435) else x452)
  let x110 := ((!x457) || (x461 < x456))
  let x111 := ((reads[11]! != 0) && (0 == 0) && (!(reads[9]! != 0)) && x108 && x110)
  let x464 := (if x111 then ((x458 / 1) % 4294967296) else x455)
  let x465 := (if x111 then x461 else x456)
  let x466 := (if x111 then true else x457)
  let x467 := (if x96 then ((x458 + 1) % 18446744073709551616) else x458)
  let x116 := (Nat.land (if x467 >= 64 then 0 else x434 / 2 ^ x467) 1)
  let x117 := (x116 == 1)
  let x470 := (if ((reads[11]! != 0) && (0 == 0) && (!(reads[9]! != 0)) && x117) then (Nat.xor ((x467 / 1) % 4294967296) x435) else x461)
  let x119 := ((!x466) || (x470 < x465))
  let x120 := ((reads[11]! != 0) && (0 == 0) && (!(reads[9]! != 0)) && x117 && x119)
  env |>.push x424 |>.push x425 |>.push x426 |>.push x427 |>.push x428 |>.push x429 |>.push x430 |>.push x431 |>.push x432 |>.push x434 |>.push x435 |>.push x436 |>.push x437 |>.push (if x438 then 1 else 0) |>.push x439 |>.push x440 |>.push x89 |>.push (if x90 then 1 else 0) |>.push (if x91 then 1 else 0) |>.push (if x92 then 1 else 0) |>.push x445 |>.push x446 |>.push (if x447 then 1 else 0) |>.push (if x96 then 1 else 0) |>.push x449 |>.push x98 |>.push (if x99 then 1 else 0) |>.push x452 |>.push (if x101 then 1 else 0) |>.push (if x102 then 1 else 0) |>.push x455 |>.push x456 |>.push (if x457 then 1 else 0) |>.push x458 |>.push x107 |>.push (if x108 then 1 else 0) |>.push x461 |>.push (if x110 then 1 else 0) |>.push (if x111 then 1 else 0) |>.push x464 |>.push x465 |>.push (if x466 then 1 else 0) |>.push x467 |>.push x116 |>.push (if x117 then 1 else 0) |>.push x470 |>.push (if x119 then 1 else 0) |>.push (if x120 then 1 else 0)
private def CcStreamArbiterCL_body6_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x473 := (if (env[47]! != 0) then (((env[42]! % 18446744073709551616) / 1) % 4294967296) else (env[39]! % 4294967296))
  let x475 := (if (env[47]! != 0) then true else (env[41]! != 0))
  let x477 := 1
  let x479 := (if ((reads[11]! != 0) && (0 == 0) && (!(reads[9]! != 0)) && (!x475) && (x477 < ((4 / 1) % 4294967296))) then ((x477 * 2) % 4294967296) else x477)
  let x482 := (if ((reads[11]! != 0) && (0 == 0) && (!(reads[9]! != 0)) && (!x475) && (x479 < ((4 / 1) % 4294967296))) then ((x479 * 2) % 4294967296) else x479)
  let x484 := (if ((reads[11]! != 0) && (0 == 0) && (!(reads[9]! != 0)) && (!x475) && (x482 < ((4 / 1) % 4294967296))) then ((x482 * 2) % 4294967296) else x482)
  let x486 := (if ((reads[11]! != 0) && (0 == 0) && (!(reads[9]! != 0)) && (!x475) && (x484 < ((4 / 1) % 4294967296))) then ((x484 * 2) % 4294967296) else x484)
  let x488 := (if ((reads[11]! != 0) && (0 == 0) && (!(reads[9]! != 0)) && (!x475) && (x486 < ((4 / 1) % 4294967296))) then ((x486 * 2) % 4294967296) else x486)
  let x490 := (if ((reads[11]! != 0) && (0 == 0) && (!(reads[9]! != 0)) && (!x475) && (x488 < ((4 / 1) % 4294967296))) then ((x488 * 2) % 4294967296) else x488)
  let x492 := (if ((reads[11]! != 0) && (0 == 0) && (!(reads[9]! != 0)) && (!x475) && (x490 < ((4 / 1) % 4294967296))) then ((x490 * 2) % 4294967296) else x490)
  let x494 := (env[8]! % 18446744073709551616)
  let x495 := 0
  let x496 := 0
  let x497 := 0
  let x498 := false
  let x499 := 0
  let x500 := (Nat.xor x499 x495)
  let x128 := (Nat.land (if x499 >= 64 then 0 else x494 / 2 ^ x499) 1)
  let x149 := (x128 == 1)
  let x150 := ((!x498) || (x500 < x497))
  let x151 := ((reads[11]! != 0) && (!(0 == 0)) && (0 == 1) && x149 && x150)
  let x505 := (if x151 then ((x499 / 1) % 4294967296) else x496)
  let x506 := (if x151 then ((x500 / 1) % 4294967296) else x497)
  let x507 := (if x151 then true else x498)
  let x152 := ((reads[11]! != 0) && (!(0 == 0)) && (0 == 1))
  let x509 := (if x152 then ((x499 + 1) % 18446744073709551616) else x499)
  let x156 := (Nat.land (if x509 >= 64 then 0 else x494 / 2 ^ x509) 1)
  let x158 := (x156 == 1)
  let x512 := (if ((reads[11]! != 0) && (!(0 == 0)) && (0 == 1) && x158) then (Nat.xor x509 x495) else x500)
  let x159 := ((!x507) || (x512 < x506))
  let x161 := ((reads[11]! != 0) && (!(0 == 0)) && (0 == 1) && x158 && x159)
  let x515 := (if x161 then ((x509 / 1) % 4294967296) else x505)
  let x516 := (if x161 then ((x512 / 1) % 4294967296) else x506)
  let x517 := (if x161 then true else x507)
  let x518 := (if x152 then ((x509 + 1) % 18446744073709551616) else x509)
  let x162 := (Nat.land (if x518 >= 64 then 0 else x494 / 2 ^ x518) 1)
  let x167 := (x162 == 1)
  let x521 := (if ((reads[11]! != 0) && (!(0 == 0)) && (0 == 1) && x167) then (Nat.xor x518 x495) else x512)
  let x168 := ((!x517) || (x521 < x516))
  let x170 := ((reads[11]! != 0) && (!(0 == 0)) && (0 == 1) && x167 && x168)
  let x524 := (if x170 then ((x518 / 1) % 4294967296) else x515)
  let x525 := (if x170 then ((x521 / 1) % 4294967296) else x516)
  let x526 := (if x170 then true else x517)
  let x527 := (if x152 then ((x518 + 1) % 18446744073709551616) else x518)
  let x171 := (Nat.land (if x527 >= 64 then 0 else x494 / 2 ^ x527) 1)
  let x176 := (x171 == 1)
  let x530 := (if ((reads[11]! != 0) && (!(0 == 0)) && (0 == 1) && x176) then (Nat.xor x527 x495) else x521)
  let x177 := ((!x526) || (x530 < x525))
  env |>.push x473 |>.push (if x475 then 1 else 0) |>.push x477 |>.push x479 |>.push x482 |>.push x484 |>.push x486 |>.push x488 |>.push x490 |>.push x492 |>.push x494 |>.push x495 |>.push x496 |>.push x497 |>.push (if x498 then 1 else 0) |>.push x499 |>.push x500 |>.push x128 |>.push (if x149 then 1 else 0) |>.push (if x150 then 1 else 0) |>.push (if x151 then 1 else 0) |>.push x505 |>.push x506 |>.push (if x507 then 1 else 0) |>.push (if x152 then 1 else 0) |>.push x509 |>.push x156 |>.push (if x158 then 1 else 0) |>.push x512 |>.push (if x159 then 1 else 0) |>.push (if x161 then 1 else 0) |>.push x515 |>.push x516 |>.push (if x517 then 1 else 0) |>.push x518 |>.push x162 |>.push (if x167 then 1 else 0) |>.push x521 |>.push (if x168 then 1 else 0) |>.push (if x170 then 1 else 0) |>.push x524 |>.push x525 |>.push (if x526 then 1 else 0) |>.push x527 |>.push x171 |>.push (if x176 then 1 else 0) |>.push x530 |>.push (if x177 then 1 else 0)
private def CcStreamArbiterCL_body6_chunk2 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x179 := ((reads[11]! != 0) && (!(0 == 0)) && (0 == 1) && (env[93]! != 0) && (env[95]! != 0))
  let x533 := (if x179 then (((env[91]! % 18446744073709551616) / 1) % 4294967296) else (env[88]! % 4294967296))
  let x535 := (if x179 then true else (env[90]! != 0))
  let x537 := 1
  let x539 := (if ((reads[11]! != 0) && (!(0 == 0)) && (0 == 1) && (!x535) && (x537 < 4)) then ((x537 * 2) % 4294967296) else x537)
  let x542 := (if ((reads[11]! != 0) && (!(0 == 0)) && (0 == 1) && (!x535) && (x539 < 4)) then ((x539 * 2) % 4294967296) else x539)
  let x544 := (if ((reads[11]! != 0) && (!(0 == 0)) && (0 == 1) && (!x535) && (x542 < 4)) then ((x542 * 2) % 4294967296) else x542)
  let x546 := (if ((reads[11]! != 0) && (!(0 == 0)) && (0 == 1) && (!x535) && (x544 < 4)) then ((x544 * 2) % 4294967296) else x544)
  let x548 := (if ((reads[11]! != 0) && (!(0 == 0)) && (0 == 1) && (!x535) && (x546 < 4)) then ((x546 * 2) % 4294967296) else x546)
  let x550 := (if ((reads[11]! != 0) && (!(0 == 0)) && (0 == 1) && (!x535) && (x548 < 4)) then ((x548 * 2) % 4294967296) else x548)
  let x552 := (if ((reads[11]! != 0) && (!(0 == 0)) && (0 == 1) && (!x535) && (x550 < 4)) then ((x550 * 2) % 4294967296) else x550)
  let x180 := ((reads[11]! != 0) && (0 == 0))
  let x555 := (if (env[72]! != 0) then (if x535 then x533 else ((x552 + 4294967296 - 1) % 4294967296)) else (if x180 then (if (reads[9]! != 0) then (reads[10]! % 4294967296) else (if (env[49]! != 0) then (env[48]! % 4294967296) else (((env[57]! % 4294967296) + 4294967296 - 1) % 4294967296))) else 0))
  let x556 := (if (env[72]! != 0) then (if x535 then true else false) else (if x180 then (if (reads[9]! != 0) then ((Nat.land (if (reads[10]! % 4294967296) >= 64 then 0 else (env[8]! % 18446744073709551616) / 2 ^ (reads[10]! % 4294967296)) 1) == 1) else (if (env[49]! != 0) then true else false)) else false))
  env |>.push (if x179 then 1 else 0) |>.push x533 |>.push (if x535 then 1 else 0) |>.push x537 |>.push x539 |>.push x542 |>.push x544 |>.push x546 |>.push x548 |>.push x550 |>.push x552 |>.push (if x180 then 1 else 0) |>.push x555 |>.push (if x556 then 1 else 0)
private def CcStreamArbiterCL_body7_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x72 := 0
  let x73 := 0
  let x74 := (if (reads[0]! != 0) then (Nat.lor (Nat.land x72 (18446744073709551615 - (if x73 >= 64 then 0 else (1 * 2 ^ x73) % 18446744073709551616))) (if x73 >= 64 then 0 else (1 * 2 ^ x73) % 18446744073709551616)) else x72)
  let x75 := ((x73 + 1) % 18446744073709551616)
  let x76 := (if (reads[2]! != 0) then (Nat.lor (Nat.land x74 (18446744073709551615 - (if x75 >= 64 then 0 else (1 * 2 ^ x75) % 18446744073709551616))) (if x75 >= 64 then 0 else (1 * 2 ^ x75) % 18446744073709551616)) else x74)
  let x77 := ((x75 + 1) % 18446744073709551616)
  let x78 := (if (reads[4]! != 0) then (Nat.lor (Nat.land x76 (18446744073709551615 - (if x77 >= 64 then 0 else (1 * 2 ^ x77) % 18446744073709551616))) (if x77 >= 64 then 0 else (1 * 2 ^ x77) % 18446744073709551616)) else x76)
  let x79 := ((x77 + 1) % 18446744073709551616)
  let x80 := (if (reads[6]! != 0) then (Nat.lor (Nat.land x78 (18446744073709551615 - (if x79 >= 64 then 0 else (1 * 2 ^ x79) % 18446744073709551616))) (if x79 >= 64 then 0 else (1 * 2 ^ x79) % 18446744073709551616)) else x78)
  let x82 := x80
  let x83 := (reads[8]! % 4294967296)
  let x84 := 0
  let x85 := 0
  let x86 := false
  let x87 := 0
  let x88 := (Nat.xor ((x87 / 1) % 4294967296) x83)
  let x89 := (Nat.land (if x87 >= 64 then 0 else x82 / 2 ^ x87) 1)
  let x90 := ((!x86) || (x88 < x85))
  let x91 := (x89 == 1)
  let x92 := ((0 == 0) && (!(reads[11]! != 0)) && x91 && x90)
  let x93 := (if x92 then ((x87 / 1) % 4294967296) else x84)
  let x94 := (if x92 then x88 else x85)
  let x95 := (if x92 then true else x86)
  let x96 := ((0 == 0) && (!(reads[11]! != 0)))
  let x97 := (if x96 then ((x87 + 1) % 18446744073709551616) else x87)
  let x98 := (Nat.land (if x97 >= 64 then 0 else x82 / 2 ^ x97) 1)
  let x99 := (x98 == 1)
  let x100 := (if ((0 == 0) && (!(reads[11]! != 0)) && x99) then (Nat.xor ((x97 / 1) % 4294967296) x83) else x88)
  let x101 := ((!x95) || (x100 < x94))
  let x102 := ((0 == 0) && (!(reads[11]! != 0)) && x99 && x101)
  let x103 := (if x102 then ((x97 / 1) % 4294967296) else x93)
  let x104 := (if x102 then x100 else x94)
  let x105 := (if x102 then true else x95)
  let x106 := (if x96 then ((x97 + 1) % 18446744073709551616) else x97)
  let x107 := (Nat.land (if x106 >= 64 then 0 else x82 / 2 ^ x106) 1)
  let x108 := (x107 == 1)
  let x109 := (if ((0 == 0) && (!(reads[11]! != 0)) && x108) then (Nat.xor ((x106 / 1) % 4294967296) x83) else x100)
  let x110 := ((!x105) || (x109 < x104))
  let x111 := ((0 == 0) && (!(reads[11]! != 0)) && x108 && x110)
  let x112 := (if x111 then ((x106 / 1) % 4294967296) else x103)
  let x113 := (if x111 then x109 else x104)
  let x114 := (if x111 then true else x105)
  let x115 := (if x96 then ((x106 + 1) % 18446744073709551616) else x106)
  let x116 := (Nat.land (if x115 >= 64 then 0 else x82 / 2 ^ x115) 1)
  let x117 := (x116 == 1)
  let x118 := (if ((0 == 0) && (!(reads[11]! != 0)) && x117) then (Nat.xor ((x115 / 1) % 4294967296) x83) else x109)
  let x119 := ((!x114) || (x118 < x113))
  let x120 := ((0 == 0) && (!(reads[11]! != 0)) && x117 && x119)
  env |>.push x72 |>.push x73 |>.push x74 |>.push x75 |>.push x76 |>.push x77 |>.push x78 |>.push x79 |>.push x80 |>.push x82 |>.push x83 |>.push x84 |>.push x85 |>.push (if x86 then 1 else 0) |>.push x87 |>.push x88 |>.push x89 |>.push (if x90 then 1 else 0) |>.push (if x91 then 1 else 0) |>.push (if x92 then 1 else 0) |>.push x93 |>.push x94 |>.push (if x95 then 1 else 0) |>.push (if x96 then 1 else 0) |>.push x97 |>.push x98 |>.push (if x99 then 1 else 0) |>.push x100 |>.push (if x101 then 1 else 0) |>.push (if x102 then 1 else 0) |>.push x103 |>.push x104 |>.push (if x105 then 1 else 0) |>.push x106 |>.push x107 |>.push (if x108 then 1 else 0) |>.push x109 |>.push (if x110 then 1 else 0) |>.push (if x111 then 1 else 0) |>.push x112 |>.push x113 |>.push (if x114 then 1 else 0) |>.push x115 |>.push x116 |>.push (if x117 then 1 else 0) |>.push x118 |>.push (if x119 then 1 else 0) |>.push (if x120 then 1 else 0)
private def CcStreamArbiterCL_body7_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x121 := (if (env[47]! != 0) then (((env[42]! % 18446744073709551616) / 1) % 4294967296) else (env[39]! % 4294967296))
  let x123 := (if (env[47]! != 0) then true else (env[41]! != 0))
  let x125 := 1
  let x127 := (if ((0 == 0) && (!(reads[11]! != 0)) && (!x123) && (x125 < ((4 / 1) % 4294967296))) then ((x125 * 2) % 4294967296) else x125)
  let x130 := (if ((0 == 0) && (!(reads[11]! != 0)) && (!x123) && (x127 < ((4 / 1) % 4294967296))) then ((x127 * 2) % 4294967296) else x127)
  let x132 := (if ((0 == 0) && (!(reads[11]! != 0)) && (!x123) && (x130 < ((4 / 1) % 4294967296))) then ((x130 * 2) % 4294967296) else x130)
  let x134 := (if ((0 == 0) && (!(reads[11]! != 0)) && (!x123) && (x132 < ((4 / 1) % 4294967296))) then ((x132 * 2) % 4294967296) else x132)
  let x136 := (if ((0 == 0) && (!(reads[11]! != 0)) && (!x123) && (x134 < ((4 / 1) % 4294967296))) then ((x134 * 2) % 4294967296) else x134)
  let x138 := (if ((0 == 0) && (!(reads[11]! != 0)) && (!x123) && (x136 < ((4 / 1) % 4294967296))) then ((x136 * 2) % 4294967296) else x136)
  let x140 := (if ((0 == 0) && (!(reads[11]! != 0)) && (!x123) && (x138 < ((4 / 1) % 4294967296))) then ((x138 * 2) % 4294967296) else x138)
  let x142 := (env[8]! % 18446744073709551616)
  let x143 := 0
  let x144 := 0
  let x145 := 0
  let x146 := false
  let x147 := 0
  let x148 := (Nat.xor x147 x143)
  let x128 := (Nat.land (if x147 >= 64 then 0 else x142 / 2 ^ x147) 1)
  let x149 := (x128 == 1)
  let x150 := ((!x146) || (x148 < x145))
  let x151 := ((!(0 == 0)) && (0 == 1) && x149 && x150)
  let x153 := (if x151 then ((x147 / 1) % 4294967296) else x144)
  let x154 := (if x151 then ((x148 / 1) % 4294967296) else x145)
  let x155 := (if x151 then true else x146)
  let x152 := ((!(0 == 0)) && (0 == 1))
  let x157 := (if x152 then ((x147 + 1) % 18446744073709551616) else x147)
  let x156 := (Nat.land (if x157 >= 64 then 0 else x142 / 2 ^ x157) 1)
  let x158 := (x156 == 1)
  let x160 := (if ((!(0 == 0)) && (0 == 1) && x158) then (Nat.xor x157 x143) else x148)
  let x159 := ((!x155) || (x160 < x154))
  let x161 := ((!(0 == 0)) && (0 == 1) && x158 && x159)
  let x163 := (if x161 then ((x157 / 1) % 4294967296) else x153)
  let x164 := (if x161 then ((x160 / 1) % 4294967296) else x154)
  let x165 := (if x161 then true else x155)
  let x166 := (if x152 then ((x157 + 1) % 18446744073709551616) else x157)
  let x162 := (Nat.land (if x166 >= 64 then 0 else x142 / 2 ^ x166) 1)
  let x167 := (x162 == 1)
  let x169 := (if ((!(0 == 0)) && (0 == 1) && x167) then (Nat.xor x166 x143) else x160)
  let x168 := ((!x165) || (x169 < x164))
  let x170 := ((!(0 == 0)) && (0 == 1) && x167 && x168)
  let x172 := (if x170 then ((x166 / 1) % 4294967296) else x163)
  let x173 := (if x170 then ((x169 / 1) % 4294967296) else x164)
  let x174 := (if x170 then true else x165)
  let x175 := (if x152 then ((x166 + 1) % 18446744073709551616) else x166)
  let x171 := (Nat.land (if x175 >= 64 then 0 else x142 / 2 ^ x175) 1)
  let x176 := (x171 == 1)
  let x178 := (if ((!(0 == 0)) && (0 == 1) && x176) then (Nat.xor x175 x143) else x169)
  let x177 := ((!x174) || (x178 < x173))
  env |>.push x121 |>.push (if x123 then 1 else 0) |>.push x125 |>.push x127 |>.push x130 |>.push x132 |>.push x134 |>.push x136 |>.push x138 |>.push x140 |>.push x142 |>.push x143 |>.push x144 |>.push x145 |>.push (if x146 then 1 else 0) |>.push x147 |>.push x148 |>.push x128 |>.push (if x149 then 1 else 0) |>.push (if x150 then 1 else 0) |>.push (if x151 then 1 else 0) |>.push x153 |>.push x154 |>.push (if x155 then 1 else 0) |>.push (if x152 then 1 else 0) |>.push x157 |>.push x156 |>.push (if x158 then 1 else 0) |>.push x160 |>.push (if x159 then 1 else 0) |>.push (if x161 then 1 else 0) |>.push x163 |>.push x164 |>.push (if x165 then 1 else 0) |>.push x166 |>.push x162 |>.push (if x167 then 1 else 0) |>.push x169 |>.push (if x168 then 1 else 0) |>.push (if x170 then 1 else 0) |>.push x172 |>.push x173 |>.push (if x174 then 1 else 0) |>.push x175 |>.push x171 |>.push (if x176 then 1 else 0) |>.push x178 |>.push (if x177 then 1 else 0)
private def CcStreamArbiterCL_body7_chunk2 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x179 := ((!(0 == 0)) && (0 == 1) && (env[93]! != 0) && (env[95]! != 0))
  let x181 := (if x179 then (((env[91]! % 18446744073709551616) / 1) % 4294967296) else (env[88]! % 4294967296))
  let x183 := (if x179 then true else (env[90]! != 0))
  let x185 := 1
  let x187 := (if ((!(0 == 0)) && (0 == 1) && (!x183) && (x185 < 4)) then ((x185 * 2) % 4294967296) else x185)
  let x190 := (if ((!(0 == 0)) && (0 == 1) && (!x183) && (x187 < 4)) then ((x187 * 2) % 4294967296) else x187)
  let x192 := (if ((!(0 == 0)) && (0 == 1) && (!x183) && (x190 < 4)) then ((x190 * 2) % 4294967296) else x190)
  let x194 := (if ((!(0 == 0)) && (0 == 1) && (!x183) && (x192 < 4)) then ((x192 * 2) % 4294967296) else x192)
  let x196 := (if ((!(0 == 0)) && (0 == 1) && (!x183) && (x194 < 4)) then ((x194 * 2) % 4294967296) else x194)
  let x198 := (if ((!(0 == 0)) && (0 == 1) && (!x183) && (x196 < 4)) then ((x196 * 2) % 4294967296) else x196)
  let x200 := (if ((!(0 == 0)) && (0 == 1) && (!x183) && (x198 < 4)) then ((x198 * 2) % 4294967296) else x198)
  let x202 := (if (env[72]! != 0) then (if x183 then x181 else ((x200 + 4294967296 - 1) % 4294967296)) else (if (0 == 0) then (if (reads[11]! != 0) then (reads[14]! % 4294967296) else (if (env[49]! != 0) then (env[48]! % 4294967296) else (((env[57]! % 4294967296) + 4294967296 - 1) % 4294967296))) else 0))
  let x203 := (if (env[72]! != 0) then (if x183 then true else false) else (if (0 == 0) then (if (reads[11]! != 0) then ((Nat.land (if (reads[14]! % 4294967296) >= 64 then 0 else (env[8]! % 18446744073709551616) / 2 ^ (reads[14]! % 4294967296)) 1) == 1) else (if (env[49]! != 0) then true else false)) else false))
  let x206 := (if (x203 && (reads[20]! != 0) && (x202 == 0)) then true else (reads[1]! != 0))
  let x207 := (if (x203 && (reads[20]! != 0) && (x202 == 1)) then true else (reads[3]! != 0))
  let x208 := (if (x203 && (reads[20]! != 0) && (x202 == 2)) then true else (reads[5]! != 0))
  let x209 := (if (x203 && (reads[20]! != 0) && (x202 == 3)) then true else (reads[7]! != 0))
  let x210 := (if (reads[11]! != 0) then (reads[17]! % 18446744073709551616) else (env[8]! % 18446744073709551616))
  let x211 := x210
  let x212 := (reads[8]! % 4294967296)
  let x213 := 0
  let x214 := 0
  let x215 := (if (x203 && (reads[20]! != 0) && (0 == 0) && (((x214 / 1) % 4294967296) > x212) && ((Nat.land (if x214 >= 64 then 0 else x211 / 2 ^ x214) 1) == 1)) then (Nat.lor (Nat.land x213 (18446744073709551615 - (if x214 >= 64 then 0 else (1 * 2 ^ x214) % 18446744073709551616))) (if x214 >= 64 then 0 else (1 * 2 ^ x214) % 18446744073709551616)) else x213)
  let x180 := (x203 && (reads[20]! != 0) && (0 == 0))
  let x217 := (if x180 then ((x214 + 1) % 18446744073709551616) else x214)
  let x218 := (if (x203 && (reads[20]! != 0) && (0 == 0) && (((x217 / 1) % 4294967296) > x212) && ((Nat.land (if x217 >= 64 then 0 else x211 / 2 ^ x217) 1) == 1)) then (Nat.lor (Nat.land x215 (18446744073709551615 - (if x217 >= 64 then 0 else (1 * 2 ^ x217) % 18446744073709551616))) (if x217 >= 64 then 0 else (1 * 2 ^ x217) % 18446744073709551616)) else x215)
  let x219 := (if x180 then ((x217 + 1) % 18446744073709551616) else x217)
  let x220 := (if (x203 && (reads[20]! != 0) && (0 == 0) && (((x219 / 1) % 4294967296) > x212) && ((Nat.land (if x219 >= 64 then 0 else x211 / 2 ^ x219) 1) == 1)) then (Nat.lor (Nat.land x218 (18446744073709551615 - (if x219 >= 64 then 0 else (1 * 2 ^ x219) % 18446744073709551616))) (if x219 >= 64 then 0 else (1 * 2 ^ x219) % 18446744073709551616)) else x218)
  let x221 := (if x180 then ((x219 + 1) % 18446744073709551616) else x219)
  let x222 := (if (x203 && (reads[20]! != 0) && (0 == 0) && (((x221 / 1) % 4294967296) > x212) && ((Nat.land (if x221 >= 64 then 0 else x211 / 2 ^ x221) 1) == 1)) then (Nat.lor (Nat.land x220 (18446744073709551615 - (if x221 >= 64 then 0 else (1 * 2 ^ x221) % 18446744073709551616))) (if x221 >= 64 then 0 else (1 * 2 ^ x221) % 18446744073709551616)) else x220)
  let x224 := x222
  let x225 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x226 := false
  let x227 := 0
  let x188 := (Nat.land (if x227 >= 64 then 0 else x224 / 2 ^ x227) 1)
  let x216 := (x188 == 1)
  let x228 := (x203 && (reads[20]! != 0) && (0 == 0) && (!(x222 == 0)) && x216 && (!x226))
  let x231 := (if x228 then ((x227 / 1) % 4294967296) else x225)
  let x232 := (if x228 then true else x226)
  let x229 := (x203 && (reads[20]! != 0) && (0 == 0) && (!(x222 == 0)))
  let x234 := (if x229 then ((x227 + 1) % 18446744073709551616) else x227)
  let x230 := (Nat.land (if x234 >= 64 then 0 else x224 / 2 ^ x234) 1)
  let x233 := (x230 == 1)
  let x235 := (x203 && (reads[20]! != 0) && (0 == 0) && (!(x222 == 0)) && x233 && (!x232))
  let x238 := (if x235 then ((x234 / 1) % 4294967296) else x231)
  let x239 := (if x235 then true else x232)
  let x240 := (if x229 then ((x234 + 1) % 18446744073709551616) else x234)
  let x236 := (Nat.land (if x240 >= 64 then 0 else x224 / 2 ^ x240) 1)
  env |>.push (if x179 then 1 else 0) |>.push x181 |>.push (if x183 then 1 else 0) |>.push x185 |>.push x187 |>.push x190 |>.push x192 |>.push x194 |>.push x196 |>.push x198 |>.push x200 |>.push x202 |>.push (if x203 then 1 else 0) |>.push (if x206 then 1 else 0) |>.push (if x207 then 1 else 0) |>.push (if x208 then 1 else 0) |>.push (if x209 then 1 else 0) |>.push x210 |>.push x211 |>.push x212 |>.push x213 |>.push x214 |>.push x215 |>.push (if x180 then 1 else 0) |>.push x217 |>.push x218 |>.push x219 |>.push x220 |>.push x221 |>.push x222 |>.push x224 |>.push x225 |>.push (if x226 then 1 else 0) |>.push x227 |>.push x188 |>.push (if x216 then 1 else 0) |>.push (if x228 then 1 else 0) |>.push x231 |>.push (if x232 then 1 else 0) |>.push (if x229 then 1 else 0) |>.push x234 |>.push x230 |>.push (if x233 then 1 else 0) |>.push (if x235 then 1 else 0) |>.push x238 |>.push (if x239 then 1 else 0) |>.push x240 |>.push x236
private def CcStreamArbiterCL_body7_chunk3 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x237 := ((env[143]! % 18446744073709551616) == 1)
  let x241 := ((env[108]! != 0) && (reads[20]! != 0) && (0 == 0) && (!((env[125]! % 18446744073709551616) == 0)) && x237 && (!(env[141]! != 0)))
  let x244 := (if x241 then (((env[142]! % 18446744073709551616) / 1) % 4294967296) else (env[140]! % 4294967296))
  let x245 := (if x241 then true else (env[141]! != 0))
  let x246 := (if (env[135]! != 0) then (((env[142]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[142]! % 18446744073709551616))
  let x250 := (if ((env[108]! != 0) && (reads[20]! != 0) && (0 == 0) && (!((env[125]! % 18446744073709551616) == 0)) && ((Nat.land (if x246 >= 64 then 0 else (env[126]! % 18446744073709551616) / 2 ^ x246) 1) == 1) && (!x245)) then ((x246 / 1) % 4294967296) else x244)
  let x253 := (env[114]! % 18446744073709551616)
  let x254 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x255 := false
  let x256 := 0
  let x242 := (Nat.land (if x256 >= 64 then 0 else x253 / 2 ^ x256) 1)
  let x243 := (!(!((env[125]! % 18446744073709551616) == 0)))
  let x247 := (x242 == 1)
  let x248 := ((env[108]! != 0) && (reads[20]! != 0) && (0 == 0) && x243 && x247 && (!x255))
  let x261 := (if x248 then ((x256 / 1) % 4294967296) else x254)
  let x262 := (if x248 then true else x255)
  let x249 := ((env[108]! != 0) && (reads[20]! != 0) && (0 == 0) && x243)
  let x264 := (if x249 then ((x256 + 1) % 18446744073709551616) else x256)
  let x257 := (Nat.land (if x264 >= 64 then 0 else x253 / 2 ^ x264) 1)
  let x258 := (x257 == 1)
  let x259 := ((env[108]! != 0) && (reads[20]! != 0) && (0 == 0) && x243 && x258 && (!x262))
  let x268 := (if x259 then ((x264 / 1) % 4294967296) else x261)
  let x269 := (if x259 then true else x262)
  let x270 := (if x249 then ((x264 + 1) % 18446744073709551616) else x264)
  let x260 := (Nat.land (if x270 >= 64 then 0 else x253 / 2 ^ x270) 1)
  let x263 := (x260 == 1)
  let x265 := ((env[108]! != 0) && (reads[20]! != 0) && (0 == 0) && x243 && x263 && (!x269))
  let x274 := (if x265 then ((x270 / 1) % 4294967296) else x268)
  let x275 := (if x265 then true else x269)
  let x276 := (if x249 then ((x270 + 1) % 18446744073709551616) else x270)
  let x280 := (if ((env[108]! != 0) && (reads[20]! != 0) && (0 == 0) && x243 && ((Nat.land (if x276 >= 64 then 0 else x253 / 2 ^ x276) 1) == 1) && (!x275)) then ((x276 / 1) % 4294967296) else x274)
  let x283 := (if (env[119]! != 0) then (if (!((env[125]! % 18446744073709551616) == 0)) then x250 else x280) else (reads[10]! % 4294967296))
  let x284 := (if (env[119]! != 0) then true else (reads[9]! != 0))
  let x285 := (if (env[119]! != 0) then false else (reads[13]! != 0))
  let x286 := (if (env[119]! != 0) then true else (reads[12]! != 0))
  let x266 := ((env[108]! != 0) && (!(reads[20]! != 0)) && (0 == 0) && (!(reads[11]! != 0)))
  let x288 := (if x266 then true else x285)
  let x289 := (if x266 then true else x286)
  let x290 := (if x266 then (env[107]! % 4294967296) else (reads[16]! % 4294967296))
  let x291 := (if x266 then true else (reads[15]! != 0))
  let x292 := (if x266 then (env[8]! % 18446744073709551616) else (reads[19]! % 18446744073709551616))
  let x293 := (if x266 then true else (reads[18]! != 0))
  env |>.push (if x237 then 1 else 0) |>.push (if x241 then 1 else 0) |>.push x244 |>.push (if x245 then 1 else 0) |>.push x246 |>.push x250 |>.push x253 |>.push x254 |>.push (if x255 then 1 else 0) |>.push x256 |>.push x242 |>.push (if x243 then 1 else 0) |>.push (if x247 then 1 else 0) |>.push (if x248 then 1 else 0) |>.push x261 |>.push (if x262 then 1 else 0) |>.push (if x249 then 1 else 0) |>.push x264 |>.push x257 |>.push (if x258 then 1 else 0) |>.push (if x259 then 1 else 0) |>.push x268 |>.push (if x269 then 1 else 0) |>.push x270 |>.push x260 |>.push (if x263 then 1 else 0) |>.push (if x265 then 1 else 0) |>.push x274 |>.push (if x275 then 1 else 0) |>.push x276 |>.push x280 |>.push x283 |>.push (if x284 then 1 else 0) |>.push (if x285 then 1 else 0) |>.push (if x286 then 1 else 0) |>.push (if x266 then 1 else 0) |>.push (if x288 then 1 else 0) |>.push (if x289 then 1 else 0) |>.push x290 |>.push (if x291 then 1 else 0) |>.push x292 |>.push (if x293 then 1 else 0)
def CcStreamArbiterCL_commitBody : ActionBody where
  name := "CcStreamArbiterCL.commit"
  reads := [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
  writes := [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22]
  runReads := (fun reads =>
    let x36 := (if (reads[9]! != 0) then (reads[10]! % 4294967296) else (reads[8]! % 4294967296))
    let x37 := false
    let x38 := (if (reads[12]! != 0) then (reads[13]! != 0) else (reads[11]! != 0))
    let x39 := false
    let x40 := (if (reads[15]! != 0) then (reads[16]! % 4294967296) else (reads[14]! % 4294967296))
    let x41 := false
    let x42 := (if (reads[18]! != 0) then (reads[19]! % 18446744073709551616) else (reads[17]! % 18446744073709551616))
    let x43 := false
    let x44 := (if (reads[1]! != 0) then false else (reads[0]! != 0))
    let x45 := (if (reads[1]! != 0) then false else (reads[1]! != 0))
    let x46 := (if (reads[3]! != 0) then false else (reads[2]! != 0))
    let x47 := (if (reads[3]! != 0) then false else (reads[3]! != 0))
    let x48 := (if (reads[5]! != 0) then false else (reads[4]! != 0))
    let x49 := (if (reads[5]! != 0) then false else (reads[5]! != 0))
    let x50 := (if (reads[7]! != 0) then false else (reads[6]! != 0))
    let x51 := (if (reads[7]! != 0) then false else (reads[7]! != 0))
    [(if x44 then 1 else 0), (if x45 then 1 else 0), (if x46 then 1 else 0), (if x47 then 1 else 0), (if x48 then 1 else 0), (if x49 then 1 else 0), (if x50 then 1 else 0), (if x51 then 1 else 0), x36, (if x37 then 1 else 0), (if x38 then 1 else 0), (if x39 then 1 else 0), x40, (if x41 then 1 else 0), x42, (if x43 then 1 else 0)])
def CcStreamArbiterCL_actionBodies : List ActionBody := [
  { name := "testbench(CcStreamArbiterCL.recv[0])",
    reads := [0, 1, 2, 24, 25],
    writes := [0, 1, 2],
    runReads := (fun reads =>
    let x53 := (reads[4]! % 18446744073709551616)
    let x54 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x55 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x56 := (if (reads[3]! != 0) then x53 else (reads[2]! % 18446744073709551616))
    [(if x54 then 1 else 0), (if x55 then 1 else 0), x56]) },
  { name := "testbench(CcStreamArbiterCL.recv[1])",
    reads := [3, 4, 5, 26, 27],
    writes := [3, 4, 5],
    runReads := (fun reads =>
    let x58 := (reads[4]! % 18446744073709551616)
    let x59 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x60 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x61 := (if (reads[3]! != 0) then x58 else (reads[2]! % 18446744073709551616))
    [(if x59 then 1 else 0), (if x60 then 1 else 0), x61]) },
  { name := "testbench(CcStreamArbiterCL.recv[2])",
    reads := [6, 7, 8, 28, 29],
    writes := [6, 7, 8],
    runReads := (fun reads =>
    let x63 := (reads[4]! % 18446744073709551616)
    let x64 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x65 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x66 := (if (reads[3]! != 0) then x63 else (reads[2]! % 18446744073709551616))
    [(if x64 then 1 else 0), (if x65 then 1 else 0), x66]) },
  { name := "testbench(CcStreamArbiterCL.recv[3])",
    reads := [9, 10, 11, 30, 31],
    writes := [9, 10, 11],
    runReads := (fun reads =>
    let x68 := (reads[4]! % 18446744073709551616)
    let x69 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x70 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x71 := (if (reads[3]! != 0) then x68 else (reads[2]! % 18446744073709551616))
    [(if x69 then 1 else 0), (if x70 then 1 else 0), x71]) },
  { name := "testbench(CcStreamArbiterCL.chosen)",
    reads := [0, 3, 6, 9, 12, 15, 18, 33],
    writes := [36],
    runReads := (fun reads =>
    let env := CcStreamArbiterCL_body4_chunk0 reads #[]
    let env := CcStreamArbiterCL_body4_chunk1 reads env
    let env := CcStreamArbiterCL_body4_chunk2 reads env
    [(if (reads[7]! != 0) then (if ((reads[7]! != 0) && (!(0 == 0)) && (0 == 1)) then (if (env[98]! != 0) then (env[97]! % 4294967296) else (((env[106]! % 4294967296) + 4294967296 - 1) % 4294967296)) else (if ((reads[7]! != 0) && (0 == 0)) then (if (reads[5]! != 0) then (reads[6]! % 4294967296) else (if (env[49]! != 0) then (env[48]! % 4294967296) else (((env[57]! % 4294967296) + 4294967296 - 1) % 4294967296))) else 0)) else 0)]) },
  { name := "testbench(CcStreamArbiterCL.out_valid)",
    reads := [0, 3, 6, 9, 35],
    writes := [39],
    runReads := (fun reads =>
    let x557 := 0
    let x558 := 0
    let x559 := (if ((reads[4]! != 0) && (reads[0]! != 0)) then (Nat.lor (Nat.land x557 (18446744073709551615 - (if x558 >= 64 then 0 else (1 * 2 ^ x558) % 18446744073709551616))) (if x558 >= 64 then 0 else (1 * 2 ^ x558) % 18446744073709551616)) else x557)
    let x560 := (if (reads[4]! != 0) then ((x558 + 1) % 18446744073709551616) else x558)
    let x561 := (if ((reads[4]! != 0) && (reads[1]! != 0)) then (Nat.lor (Nat.land x559 (18446744073709551615 - (if x560 >= 64 then 0 else (1 * 2 ^ x560) % 18446744073709551616))) (if x560 >= 64 then 0 else (1 * 2 ^ x560) % 18446744073709551616)) else x559)
    let x562 := (if (reads[4]! != 0) then ((x560 + 1) % 18446744073709551616) else x560)
    let x563 := (if ((reads[4]! != 0) && (reads[2]! != 0)) then (Nat.lor (Nat.land x561 (18446744073709551615 - (if x562 >= 64 then 0 else (1 * 2 ^ x562) % 18446744073709551616))) (if x562 >= 64 then 0 else (1 * 2 ^ x562) % 18446744073709551616)) else x561)
    let x564 := (if (reads[4]! != 0) then ((x562 + 1) % 18446744073709551616) else x562)
    let x565 := (if ((reads[4]! != 0) && (reads[3]! != 0)) then (Nat.lor (Nat.land x563 (18446744073709551615 - (if x564 >= 64 then 0 else (1 * 2 ^ x564) % 18446744073709551616))) (if x564 >= 64 then 0 else (1 * 2 ^ x564) % 18446744073709551616)) else x563)
    [(if (if (reads[4]! != 0) then (!(x565 == 0)) else false) then 1 else 0)]) },
  { name := "testbench(CcStreamArbiterCL.out_data)",
    reads := [0, 2, 3, 5, 6, 8, 9, 11, 12, 15, 18, 34],
    writes := [37, 38],
    runReads := (fun reads =>
    let env := CcStreamArbiterCL_body6_chunk0 reads #[]
    let env := CcStreamArbiterCL_body6_chunk1 reads env
    let env := CcStreamArbiterCL_body6_chunk2 reads env
    [(if (if (reads[11]! != 0) then (if (env[109]! != 0) then true else false) else false) then 1 else 0), (if (reads[11]! != 0) then (if (env[109]! != 0) then (if ((env[108]! % 4294967296) == 0) then (reads[1]! % 18446744073709551616) else (if ((env[108]! % 4294967296) == 1) then (reads[3]! % 18446744073709551616) else (if ((env[108]! % 4294967296) == 2) then (reads[5]! % 18446744073709551616) else (reads[7]! % 18446744073709551616)))) else 0) else 0)]) },
  { name := "CcStreamArbiterCL.arbitrate",
    reads := [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 32],
    writes := [1, 4, 7, 10, 13, 14, 16, 17, 19, 20, 22, 23],
    runReads := (fun reads =>
    let env := CcStreamArbiterCL_body7_chunk0 reads #[]
    let env := CcStreamArbiterCL_body7_chunk1 reads env
    let env := CcStreamArbiterCL_body7_chunk2 reads env
    let env := CcStreamArbiterCL_body7_chunk3 reads env
    [(if (env[109]! != 0) then 1 else 0), (if (env[110]! != 0) then 1 else 0), (if (env[111]! != 0) then 1 else 0), (if (env[112]! != 0) then 1 else 0), (if (env[176]! != 0) then 1 else 0), (env[175]! % 4294967296), (if (env[181]! != 0) then 1 else 0), (if (env[180]! != 0) then 1 else 0), (if (env[183]! != 0) then 1 else 0), (env[182]! % 4294967296), (if (env[185]! != 0) then 1 else 0), (env[184]! % 18446744073709551616)]) },
]
def CcStreamArbiterCL_summaries : List (String × Summary) :=
  CcStreamArbiterCL_actionBodies.map fun b => (b.name, b.summary)
def CcStreamArbiterCL_edgeComplete : Bool :=
  edgeCompleteBool CcStreamArbiterCL_actionBodies CcStreamArbiterCL_edges
theorem CcStreamArbiterCL_edgeComplete_true : CcStreamArbiterCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem CcStreamArbiterCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (CcStreamArbiterCL_actionBodies.map ActionBody.toAction) CcStreamArbiterCL_edges o₁)
    (h₂ : isLinearExtension (CcStreamArbiterCL_actionBodies.map ActionBody.toAction) CcStreamArbiterCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match CcStreamArbiterCL_commitBody.toAction.run s with | .ok s' => execSchedule (CcStreamArbiterCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match CcStreamArbiterCL_commitBody.toAction.run s with | .ok s' => execSchedule (CcStreamArbiterCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant CcStreamArbiterCL_commitBody CcStreamArbiterCL_actionBodies CcStreamArbiterCL_edges CcStreamArbiterCL_edgeComplete_true h₁ h₂ s
def comp_CcStreamArbiterCL : CorpusComp where
  name := "CcStreamArbiterCL"
  init := CcStreamArbiterCL_init
  step := CcStreamArbiterCL_step
  stateNames := ["req[0].valid", "req[0].consumed", "req[0].payload", "req[1].valid", "req[1].consumed", "req[1].payload", "req[2].valid", "req[2].consumed", "req[2].payload", "req[3].valid", "req[3].consumed", "req[3].payload", "rr_q", "rr_q_next.valid", "rr_q_next.value", "lock_q", "lock_q_next.valid", "lock_q_next.value", "lock_idx", "lock_idx_next.valid", "lock_idx_next.value", "lock_req", "lock_req_next.valid", "lock_req_next.value"]
  inputNames := ["recv_0_called", "recv_0_arg0", "recv_1_called", "recv_1_arg0", "recv_2_called", "recv_2_arg0", "recv_3_called", "recv_3_arg0", "send_site0_ok", "chosen_called", "out_data_called", "out_valid_called"]
  outputNames := ["chosen_ret", "out_data_ret.is_some", "out_data_ret.value", "out_valid_ret"]
  obligationNames := ["oob", "slot-lifecycle"]
  leaves := CcStreamArbiterCL_leaves
  summaries := CcStreamArbiterCL_summaries
  actions := CcStreamArbiterCL_actions
  edges := CcStreamArbiterCL_edges
  order := CcStreamArbiterCL_order
  commitBody := CcStreamArbiterCL_commitBody
  actionBodies := CcStreamArbiterCL_actionBodies
  extSize := 40
  scheduleTabled := none

end RatchetFormalLean.Corpus
