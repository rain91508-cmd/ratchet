import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## ChiselLockUntilReleaseRrArbiterCL: state=25 inputs=16 step=276 schedule=["testbench(ChiselLockUntilReleaseRrArbiterCL.recv[0])", "testbench(ChiselLockUntilReleaseRrArbiterCL.recv[1])", "testbench(ChiselLockUntilReleaseRrArbiterCL.recv[2])", "testbench(ChiselLockUntilReleaseRrArbiterCL.recv[3])", "ChiselLockUntilReleaseRrArbiterCL.arbitrate", "testbench(ChiselLockUntilReleaseRrArbiterCL.chosen)", "testbench(ChiselLockUntilReleaseRrArbiterCL.out_data)", "testbench(ChiselLockUntilReleaseRrArbiterCL.out_valid)"] -/
def ChiselLockUntilReleaseRrArbiterCL_leaves : List Leaf := [
  ⟨0, "req[0].valid", .pendingSlot, none⟩,
  ⟨1, "req[0].consumed", .pendingSlot, none⟩,
  ⟨2, "req[0].payload.data", .state, none⟩,
  ⟨3, "req[0].payload.release", .state, none⟩,
  ⟨4, "req[1].valid", .pendingSlot, none⟩,
  ⟨5, "req[1].consumed", .pendingSlot, none⟩,
  ⟨6, "req[1].payload.data", .state, none⟩,
  ⟨7, "req[1].payload.release", .state, none⟩,
  ⟨8, "req[2].valid", .pendingSlot, none⟩,
  ⟨9, "req[2].consumed", .pendingSlot, none⟩,
  ⟨10, "req[2].payload.data", .state, none⟩,
  ⟨11, "req[2].payload.release", .state, none⟩,
  ⟨12, "req[3].valid", .pendingSlot, none⟩,
  ⟨13, "req[3].consumed", .pendingSlot, none⟩,
  ⟨14, "req[3].payload.data", .state, none⟩,
  ⟨15, "req[3].payload.release", .state, none⟩,
  ⟨16, "last_grant", .state, none⟩,
  ⟨17, "last_grant_next.valid", .pendingSlot, none⟩,
  ⟨18, "last_grant_next.value", .next, none⟩,
  ⟨19, "locked", .state, none⟩,
  ⟨20, "locked_next.valid", .pendingSlot, none⟩,
  ⟨21, "locked_next.value", .next, none⟩,
  ⟨22, "locked_grant", .state, none⟩,
  ⟨23, "locked_grant_next.valid", .pendingSlot, none⟩,
  ⟨24, "locked_grant_next.value", .next, none⟩,
]
def ChiselLockUntilReleaseRrArbiterCL_actions : List String := ["testbench(ChiselLockUntilReleaseRrArbiterCL.recv[0])", "testbench(ChiselLockUntilReleaseRrArbiterCL.recv[1])", "testbench(ChiselLockUntilReleaseRrArbiterCL.recv[2])", "testbench(ChiselLockUntilReleaseRrArbiterCL.recv[3])", "testbench(ChiselLockUntilReleaseRrArbiterCL.chosen)", "testbench(ChiselLockUntilReleaseRrArbiterCL.out_valid)", "testbench(ChiselLockUntilReleaseRrArbiterCL.out_data)", "ChiselLockUntilReleaseRrArbiterCL.arbitrate"]
def ChiselLockUntilReleaseRrArbiterCL_edges : List Edge := [(0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (1, 5), (1, 6), (1, 7), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7)]
def ChiselLockUntilReleaseRrArbiterCL_order : List Nat := [0, 1, 2, 3, 7, 4, 6, 5]
def ChiselLockUntilReleaseRrArbiterCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), 0, (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), 0]
private def ChiselLockUntilReleaseRrArbiterCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def ChiselLockUntilReleaseRrArbiterCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x41 := (if (env[17]! != 0) then (env[18]! % 4294967296) else (env[16]! % 4294967296))
  let x42 := false
  let x43 := (if (env[20]! != 0) then (env[21]! != 0) else (env[19]! != 0))
  let x44 := false
  let x45 := (if (env[23]! != 0) then (env[24]! % 4294967296) else (env[22]! % 4294967296))
  let x46 := false
  let x47 := (if (env[1]! != 0) then false else (env[0]! != 0))
  let x48 := (if (env[1]! != 0) then false else (env[1]! != 0))
  let x49 := (if (env[5]! != 0) then false else (env[4]! != 0))
  let x50 := (if (env[5]! != 0) then false else (env[5]! != 0))
  let x51 := (if (env[9]! != 0) then false else (env[8]! != 0))
  let x52 := (if (env[9]! != 0) then false else (env[9]! != 0))
  let x53 := (if (env[13]! != 0) then false else (env[12]! != 0))
  let x54 := (if (env[13]! != 0) then false else (env[13]! != 0))
  let x55 := 0
  let x56 := (env[26]! % 18446744073709551616)
  let x57 := (env[27]! != 0)
  let x58 := (if (env[25]! != 0) then true else x47)
  let x59 := (if (env[25]! != 0) then false else x48)
  let x60 := (if (env[25]! != 0) then x56 else (env[2]! % 18446744073709551616))
  let x61 := (if (env[25]! != 0) then x57 else (env[3]! != 0))
  let x62 := 1
  let x63 := (env[29]! % 18446744073709551616)
  let x64 := (env[30]! != 0)
  let x65 := (if (env[28]! != 0) then true else x49)
  let x66 := (if (env[28]! != 0) then false else x50)
  let x67 := (if (env[28]! != 0) then x63 else (env[6]! % 18446744073709551616))
  let x68 := (if (env[28]! != 0) then x64 else (env[7]! != 0))
  let x69 := 2
  let x70 := (env[32]! % 18446744073709551616)
  let x71 := (env[33]! != 0)
  let x72 := (if (env[31]! != 0) then true else x51)
  let x73 := (if (env[31]! != 0) then false else x52)
  let x74 := (if (env[31]! != 0) then x70 else (env[10]! % 18446744073709551616))
  let x75 := (if (env[31]! != 0) then x71 else (env[11]! != 0))
  let x76 := 3
  let x77 := (env[35]! % 18446744073709551616)
  let x78 := (env[36]! != 0)
  let x79 := (if (env[34]! != 0) then true else x53)
  let x80 := (if (env[34]! != 0) then false else x54)
  let x81 := (if (env[34]! != 0) then x77 else (env[14]! % 18446744073709551616))
  let x82 := (if (env[34]! != 0) then x78 else (env[15]! != 0))
  let x83 := 0
  let x84 := 0
  let x85 := (if (x58 && ((!x43) || (x45 == ((x84 / 1) % 4294967296)))) then (Nat.lor (Nat.land x83 (18446744073709551615 - (if x84 >= 64 then 0 else (1 * 2 ^ x84) % 18446744073709551616))) (if x84 >= 64 then 0 else (1 * 2 ^ x84) % 18446744073709551616)) else x83)
  let x86 := ((x84 + 1) % 18446744073709551616)
  let x87 := (if (x65 && ((!x43) || (x45 == ((x86 / 1) % 4294967296)))) then (Nat.lor (Nat.land x85 (18446744073709551615 - (if x86 >= 64 then 0 else (1 * 2 ^ x86) % 18446744073709551616))) (if x86 >= 64 then 0 else (1 * 2 ^ x86) % 18446744073709551616)) else x85)
  let x88 := ((x86 + 1) % 18446744073709551616)
  let x89 := (if (x72 && ((!x43) || (x45 == ((x88 / 1) % 4294967296)))) then (Nat.lor (Nat.land x87 (18446744073709551615 - (if x88 >= 64 then 0 else (1 * 2 ^ x88) % 18446744073709551616))) (if x88 >= 64 then 0 else (1 * 2 ^ x88) % 18446744073709551616)) else x87)
  let x90 := ((x88 + 1) % 18446744073709551616)
  let x91 := (if (x79 && ((!x43) || (x45 == ((x90 / 1) % 4294967296)))) then (Nat.lor (Nat.land x89 (18446744073709551615 - (if x90 >= 64 then 0 else (1 * 2 ^ x90) % 18446744073709551616))) (if x90 >= 64 then 0 else (1 * 2 ^ x90) % 18446744073709551616)) else x89)
  let x92 := ((x90 + 1) % 18446744073709551616)
  let x93 := x91
  let x94 := x41
  let x95 := 0
  let x96 := 0
  let x97 := (if ((((x96 / 1) % 4294967296) > x94) && ((Nat.land (if x96 >= 64 then 0 else x93 / 2 ^ x96) 1) == 1)) then (Nat.lor (Nat.land x95 (18446744073709551615 - (if x96 >= 64 then 0 else (1 * 2 ^ x96) % 18446744073709551616))) (if x96 >= 64 then 0 else (1 * 2 ^ x96) % 18446744073709551616)) else x95)
  let x98 := ((x96 + 1) % 18446744073709551616)
  let x99 := (if ((((x98 / 1) % 4294967296) > x94) && ((Nat.land (if x98 >= 64 then 0 else x93 / 2 ^ x98) 1) == 1)) then (Nat.lor (Nat.land x97 (18446744073709551615 - (if x98 >= 64 then 0 else (1 * 2 ^ x98) % 18446744073709551616))) (if x98 >= 64 then 0 else (1 * 2 ^ x98) % 18446744073709551616)) else x97)
  let x100 := ((x98 + 1) % 18446744073709551616)
  let x101 := (if ((((x100 / 1) % 4294967296) > x94) && ((Nat.land (if x100 >= 64 then 0 else x93 / 2 ^ x100) 1) == 1)) then (Nat.lor (Nat.land x99 (18446744073709551615 - (if x100 >= 64 then 0 else (1 * 2 ^ x100) % 18446744073709551616))) (if x100 >= 64 then 0 else (1 * 2 ^ x100) % 18446744073709551616)) else x99)
  let x102 := ((x100 + 1) % 18446744073709551616)
  let x103 := (if ((((x102 / 1) % 4294967296) > x94) && ((Nat.land (if x102 >= 64 then 0 else x93 / 2 ^ x102) 1) == 1)) then (Nat.lor (Nat.land x101 (18446744073709551615 - (if x102 >= 64 then 0 else (1 * 2 ^ x102) % 18446744073709551616))) (if x102 >= 64 then 0 else (1 * 2 ^ x102) % 18446744073709551616)) else x101)
  let x104 := ((x102 + 1) % 18446744073709551616)
  env |>.push x41 |>.push (if x42 then 1 else 0) |>.push (if x43 then 1 else 0) |>.push (if x44 then 1 else 0) |>.push x45 |>.push (if x46 then 1 else 0) |>.push (if x47 then 1 else 0) |>.push (if x48 then 1 else 0) |>.push (if x49 then 1 else 0) |>.push (if x50 then 1 else 0) |>.push (if x51 then 1 else 0) |>.push (if x52 then 1 else 0) |>.push (if x53 then 1 else 0) |>.push (if x54 then 1 else 0) |>.push x55 |>.push x56 |>.push (if x57 then 1 else 0) |>.push (if x58 then 1 else 0) |>.push (if x59 then 1 else 0) |>.push x60 |>.push (if x61 then 1 else 0) |>.push x62 |>.push x63 |>.push (if x64 then 1 else 0) |>.push (if x65 then 1 else 0) |>.push (if x66 then 1 else 0) |>.push x67 |>.push (if x68 then 1 else 0) |>.push x69 |>.push x70 |>.push (if x71 then 1 else 0) |>.push (if x72 then 1 else 0) |>.push (if x73 then 1 else 0) |>.push x74 |>.push (if x75 then 1 else 0) |>.push x76 |>.push x77 |>.push (if x78 then 1 else 0) |>.push (if x79 then 1 else 0) |>.push (if x80 then 1 else 0) |>.push x81 |>.push (if x82 then 1 else 0) |>.push x83 |>.push x84 |>.push x85 |>.push x86 |>.push x87 |>.push x88 |>.push x89 |>.push x90 |>.push x91 |>.push x92 |>.push x93 |>.push x94 |>.push x95 |>.push x96 |>.push x97 |>.push x98 |>.push x99 |>.push x100 |>.push x101 |>.push x102 |>.push x103 |>.push x104
private def ChiselLockUntilReleaseRrArbiterCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x105 := (env[103]! % 18446744073709551616)
  let x106 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x107 := false
  let x108 := 0
  let x109 := (Nat.land (if x108 >= 64 then 0 else x105 / 2 ^ x108) 1)
  let x110 := (x109 == 1)
  let x111 := ((!((env[103]! % 18446744073709551616) == 0)) && x110 && (!x107))
  let x112 := (if x111 then ((x108 / 1) % 4294967296) else x106)
  let x113 := (if x111 then true else x107)
  let x114 := (if (!((env[103]! % 18446744073709551616) == 0)) then ((x108 + 1) % 18446744073709551616) else x108)
  let x115 := (Nat.land (if x114 >= 64 then 0 else x105 / 2 ^ x114) 1)
  let x116 := (x115 == 1)
  let x117 := ((!((env[103]! % 18446744073709551616) == 0)) && x116 && (!x113))
  let x118 := (if x117 then ((x114 / 1) % 4294967296) else x112)
  let x119 := (if x117 then true else x113)
  let x120 := (if (!((env[103]! % 18446744073709551616) == 0)) then ((x114 + 1) % 18446744073709551616) else x114)
  let x121 := (Nat.land (if x120 >= 64 then 0 else x105 / 2 ^ x120) 1)
  let x122 := (x121 == 1)
  let x123 := ((!((env[103]! % 18446744073709551616) == 0)) && x122 && (!x119))
  let x124 := (if x123 then ((x120 / 1) % 4294967296) else x118)
  let x125 := (if x123 then true else x119)
  let x126 := (if (!((env[103]! % 18446744073709551616) == 0)) then ((x120 + 1) % 18446744073709551616) else x120)
  let x127 := (Nat.land (if x126 >= 64 then 0 else x105 / 2 ^ x126) 1)
  let x128 := (x127 == 1)
  let x129 := ((!((env[103]! % 18446744073709551616) == 0)) && x128 && (!x125))
  let x130 := (if x129 then ((x126 / 1) % 4294967296) else x124)
  let x131 := (if x129 then true else x125)
  let x132 := (if (!((env[103]! % 18446744073709551616) == 0)) then ((x126 + 1) % 18446744073709551616) else x126)
  let x133 := (env[93]! % 18446744073709551616)
  let x134 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x135 := false
  let x136 := 0
  let x137 := (Nat.land (if x136 >= 64 then 0 else x133 / 2 ^ x136) 1)
  let x138 := (!(!((env[103]! % 18446744073709551616) == 0)))
  let x139 := (x137 == 1)
  let x140 := (x138 && x139 && (!x135))
  let x141 := (if x140 then ((x136 / 1) % 4294967296) else x134)
  let x142 := (if x140 then true else x135)
  let x143 := (if x138 then ((x136 + 1) % 18446744073709551616) else x136)
  let x144 := (Nat.land (if x143 >= 64 then 0 else x133 / 2 ^ x143) 1)
  let x145 := (x144 == 1)
  let x146 := (x138 && x145 && (!x142))
  let x147 := (if x146 then ((x143 / 1) % 4294967296) else x141)
  let x148 := (if x146 then true else x142)
  let x149 := (if x138 then ((x143 + 1) % 18446744073709551616) else x143)
  let x150 := (Nat.land (if x149 >= 64 then 0 else x133 / 2 ^ x149) 1)
  let x151 := (x150 == 1)
  let x152 := (x138 && x151 && (!x148))
  let x153 := (if x152 then ((x149 / 1) % 4294967296) else x147)
  let x154 := (if x152 then true else x148)
  let x155 := (if x138 then ((x149 + 1) % 18446744073709551616) else x149)
  let x156 := (Nat.land (if x155 >= 64 then 0 else x133 / 2 ^ x155) 1)
  let x157 := (x156 == 1)
  let x158 := (x138 && x157 && (!x154))
  let x159 := (if x158 then ((x155 / 1) % 4294967296) else x153)
  let x160 := (if x158 then true else x154)
  let x161 := (if x138 then ((x155 + 1) % 18446744073709551616) else x155)
  let x162 := (if (!((env[103]! % 18446744073709551616) == 0)) then x130 else x159)
  let x163 := (if (!((env[103]! % 18446744073709551616) == 0)) then x131 else x160)
  let x164 := (if (x162 == 0) then (env[60]! % 18446744073709551616) else (if (x162 == 1) then (env[67]! % 18446744073709551616) else (if (x162 == 2) then (env[74]! % 18446744073709551616) else (env[81]! % 18446744073709551616))))
  let x165 := (if (x162 == 0) then (env[61]! != 0) else (if (x162 == 1) then (env[68]! != 0) else (if (x162 == 2) then (env[75]! != 0) else (env[82]! != 0))))
  let x166 := x164
  let x167 := x162
  let x168 := (if (x163 && (env[37]! != 0) && (x162 == 0)) then true else (env[59]! != 0))
  env |>.push x105 |>.push x106 |>.push (if x107 then 1 else 0) |>.push x108 |>.push x109 |>.push (if x110 then 1 else 0) |>.push (if x111 then 1 else 0) |>.push x112 |>.push (if x113 then 1 else 0) |>.push x114 |>.push x115 |>.push (if x116 then 1 else 0) |>.push (if x117 then 1 else 0) |>.push x118 |>.push (if x119 then 1 else 0) |>.push x120 |>.push x121 |>.push (if x122 then 1 else 0) |>.push (if x123 then 1 else 0) |>.push x124 |>.push (if x125 then 1 else 0) |>.push x126 |>.push x127 |>.push (if x128 then 1 else 0) |>.push (if x129 then 1 else 0) |>.push x130 |>.push (if x131 then 1 else 0) |>.push x132 |>.push x133 |>.push x134 |>.push (if x135 then 1 else 0) |>.push x136 |>.push x137 |>.push (if x138 then 1 else 0) |>.push (if x139 then 1 else 0) |>.push (if x140 then 1 else 0) |>.push x141 |>.push (if x142 then 1 else 0) |>.push x143 |>.push x144 |>.push (if x145 then 1 else 0) |>.push (if x146 then 1 else 0) |>.push x147 |>.push (if x148 then 1 else 0) |>.push x149 |>.push x150 |>.push (if x151 then 1 else 0) |>.push (if x152 then 1 else 0) |>.push x153 |>.push (if x154 then 1 else 0) |>.push x155 |>.push x156 |>.push (if x157 then 1 else 0) |>.push (if x158 then 1 else 0) |>.push x159 |>.push (if x160 then 1 else 0) |>.push x161 |>.push x162 |>.push (if x163 then 1 else 0) |>.push x164 |>.push (if x165 then 1 else 0) |>.push x166 |>.push x167 |>.push (if x168 then 1 else 0)
private def ChiselLockUntilReleaseRrArbiterCL_chunk2 (env cseEnv : Array Nat) : Array Nat :=
  let x169 := (if ((env[163]! != 0) && (env[37]! != 0) && ((env[162]! % 4294967296) == 1)) then true else (env[66]! != 0))
  let x170 := (if ((env[163]! != 0) && (env[37]! != 0) && ((env[162]! % 4294967296) == 2)) then true else (env[73]! != 0))
  let x171 := (if ((env[163]! != 0) && (env[37]! != 0) && ((env[162]! % 4294967296) == 3)) then true else (env[80]! != 0))
  let x172 := (if ((env[163]! != 0) && (env[37]! != 0)) then (env[162]! % 4294967296) else (env[18]! % 4294967296))
  let x173 := (if ((env[163]! != 0) && (env[37]! != 0)) then true else (env[42]! != 0))
  let x174 := (if ((env[163]! != 0) && (env[37]! != 0)) then (!(env[165]! != 0)) else (env[21]! != 0))
  let x175 := (if ((env[163]! != 0) && (env[37]! != 0)) then true else (env[44]! != 0))
  let x176 := (if ((env[163]! != 0) && (env[37]! != 0)) then (env[162]! % 4294967296) else (env[24]! % 4294967296))
  let x177 := (if ((env[163]! != 0) && (env[37]! != 0)) then true else (env[46]! != 0))
  let x178 := 0
  let x179 := 0
  let x180 := (if ((env[38]! != 0) && (env[58]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == ((x179 / 1) % 4294967296)))) then (Nat.lor (Nat.land x178 (18446744073709551615 - (if x179 >= 64 then 0 else (1 * 2 ^ x179) % 18446744073709551616))) (if x179 >= 64 then 0 else (1 * 2 ^ x179) % 18446744073709551616)) else x178)
  let x181 := (if (env[38]! != 0) then ((x179 + 1) % 18446744073709551616) else x179)
  let x182 := (if ((env[38]! != 0) && (env[65]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == ((x181 / 1) % 4294967296)))) then (Nat.lor (Nat.land x180 (18446744073709551615 - (if x181 >= 64 then 0 else (1 * 2 ^ x181) % 18446744073709551616))) (if x181 >= 64 then 0 else (1 * 2 ^ x181) % 18446744073709551616)) else x180)
  let x183 := (if (env[38]! != 0) then ((x181 + 1) % 18446744073709551616) else x181)
  let x184 := (if ((env[38]! != 0) && (env[72]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == ((x183 / 1) % 4294967296)))) then (Nat.lor (Nat.land x182 (18446744073709551615 - (if x183 >= 64 then 0 else (1 * 2 ^ x183) % 18446744073709551616))) (if x183 >= 64 then 0 else (1 * 2 ^ x183) % 18446744073709551616)) else x182)
  let x185 := (if (env[38]! != 0) then ((x183 + 1) % 18446744073709551616) else x183)
  let x186 := (if ((env[38]! != 0) && (env[79]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == ((x185 / 1) % 4294967296)))) then (Nat.lor (Nat.land x184 (18446744073709551615 - (if x185 >= 64 then 0 else (1 * 2 ^ x185) % 18446744073709551616))) (if x185 >= 64 then 0 else (1 * 2 ^ x185) % 18446744073709551616)) else x184)
  let x187 := (if (env[38]! != 0) then ((x185 + 1) % 18446744073709551616) else x185)
  let x188 := x186
  let x189 := (env[41]! % 4294967296)
  let x190 := 0
  let x191 := 0
  let x192 := (if ((env[38]! != 0) && (!(env[43]! != 0)) && (((x191 / 1) % 4294967296) > x189) && ((Nat.land (if x191 >= 64 then 0 else x188 / 2 ^ x191) 1) == 1)) then (Nat.lor (Nat.land x190 (18446744073709551615 - (if x191 >= 64 then 0 else (1 * 2 ^ x191) % 18446744073709551616))) (if x191 >= 64 then 0 else (1 * 2 ^ x191) % 18446744073709551616)) else x190)
  let x193 := (if ((env[38]! != 0) && (!(env[43]! != 0))) then ((x191 + 1) % 18446744073709551616) else x191)
  let x194 := (if ((env[38]! != 0) && (!(env[43]! != 0)) && (((x193 / 1) % 4294967296) > x189) && ((Nat.land (if x193 >= 64 then 0 else x188 / 2 ^ x193) 1) == 1)) then (Nat.lor (Nat.land x192 (18446744073709551615 - (if x193 >= 64 then 0 else (1 * 2 ^ x193) % 18446744073709551616))) (if x193 >= 64 then 0 else (1 * 2 ^ x193) % 18446744073709551616)) else x192)
  let x195 := (if ((env[38]! != 0) && (!(env[43]! != 0))) then ((x193 + 1) % 18446744073709551616) else x193)
  let x196 := (if ((env[38]! != 0) && (!(env[43]! != 0)) && (((x195 / 1) % 4294967296) > x189) && ((Nat.land (if x195 >= 64 then 0 else x188 / 2 ^ x195) 1) == 1)) then (Nat.lor (Nat.land x194 (18446744073709551615 - (if x195 >= 64 then 0 else (1 * 2 ^ x195) % 18446744073709551616))) (if x195 >= 64 then 0 else (1 * 2 ^ x195) % 18446744073709551616)) else x194)
  let x197 := (if ((env[38]! != 0) && (!(env[43]! != 0))) then ((x195 + 1) % 18446744073709551616) else x195)
  let x198 := (if ((env[38]! != 0) && (!(env[43]! != 0)) && (((x197 / 1) % 4294967296) > x189) && ((Nat.land (if x197 >= 64 then 0 else x188 / 2 ^ x197) 1) == 1)) then (Nat.lor (Nat.land x196 (18446744073709551615 - (if x197 >= 64 then 0 else (1 * 2 ^ x197) % 18446744073709551616))) (if x197 >= 64 then 0 else (1 * 2 ^ x197) % 18446744073709551616)) else x196)
  let x199 := (if ((env[38]! != 0) && (!(env[43]! != 0))) then ((x197 + 1) % 18446744073709551616) else x197)
  let x200 := x198
  let x201 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x202 := false
  let x203 := 0
  let x204 := (Nat.land (if x203 >= 64 then 0 else x200 / 2 ^ x203) 1)
  let x205 := (x204 == 1)
  let x206 := ((env[38]! != 0) && (!(env[43]! != 0)) && (!(x198 == 0)) && x205 && (!x202))
  let x207 := (if x206 then ((x203 / 1) % 4294967296) else x201)
  let x208 := (if x206 then true else x202)
  let x209 := ((env[38]! != 0) && (!(env[43]! != 0)) && (!(x198 == 0)))
  let x210 := (if x209 then ((x203 + 1) % 18446744073709551616) else x203)
  let x211 := (Nat.land (if x210 >= 64 then 0 else x200 / 2 ^ x210) 1)
  let x212 := (x211 == 1)
  let x213 := ((env[38]! != 0) && (!(env[43]! != 0)) && (!(x198 == 0)) && x212 && (!x208))
  let x214 := (if x213 then ((x210 / 1) % 4294967296) else x207)
  let x215 := (if x213 then true else x208)
  let x216 := (if x209 then ((x210 + 1) % 18446744073709551616) else x210)
  let x217 := (Nat.land (if x216 >= 64 then 0 else x200 / 2 ^ x216) 1)
  let x218 := (x217 == 1)
  let x219 := ((env[38]! != 0) && (!(env[43]! != 0)) && (!(x198 == 0)) && x218 && (!x215))
  let x220 := (if x219 then ((x216 / 1) % 4294967296) else x214)
  let x221 := (if x219 then true else x215)
  let x222 := (if x209 then ((x216 + 1) % 18446744073709551616) else x216)
  let x223 := (Nat.land (if x222 >= 64 then 0 else x200 / 2 ^ x222) 1)
  let x224 := (x223 == 1)
  let x225 := ((env[38]! != 0) && (!(env[43]! != 0)) && (!(x198 == 0)) && x224 && (!x221))
  let x226 := (if x225 then ((x222 / 1) % 4294967296) else x220)
  let x227 := (if x225 then true else x221)
  let x228 := (if x209 then ((x222 + 1) % 18446744073709551616) else x222)
  let x229 := x188
  let x230 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x231 := false
  let x232 := 0
  env |>.push (if x169 then 1 else 0) |>.push (if x170 then 1 else 0) |>.push (if x171 then 1 else 0) |>.push x172 |>.push (if x173 then 1 else 0) |>.push (if x174 then 1 else 0) |>.push (if x175 then 1 else 0) |>.push x176 |>.push (if x177 then 1 else 0) |>.push x178 |>.push x179 |>.push x180 |>.push x181 |>.push x182 |>.push x183 |>.push x184 |>.push x185 |>.push x186 |>.push x187 |>.push x188 |>.push x189 |>.push x190 |>.push x191 |>.push x192 |>.push x193 |>.push x194 |>.push x195 |>.push x196 |>.push x197 |>.push x198 |>.push x199 |>.push x200 |>.push x201 |>.push (if x202 then 1 else 0) |>.push x203 |>.push x204 |>.push (if x205 then 1 else 0) |>.push (if x206 then 1 else 0) |>.push x207 |>.push (if x208 then 1 else 0) |>.push (if x209 then 1 else 0) |>.push x210 |>.push x211 |>.push (if x212 then 1 else 0) |>.push (if x213 then 1 else 0) |>.push x214 |>.push (if x215 then 1 else 0) |>.push x216 |>.push x217 |>.push (if x218 then 1 else 0) |>.push (if x219 then 1 else 0) |>.push x220 |>.push (if x221 then 1 else 0) |>.push x222 |>.push x223 |>.push (if x224 then 1 else 0) |>.push (if x225 then 1 else 0) |>.push x226 |>.push (if x227 then 1 else 0) |>.push x228 |>.push x229 |>.push x230 |>.push (if x231 then 1 else 0) |>.push x232
private def ChiselLockUntilReleaseRrArbiterCL_chunk3 (env cseEnv : Array Nat) : Array Nat :=
  let x233 := (!(!((env[198]! % 18446744073709551616) == 0)))
  let x234 := (Nat.land (if (env[232]! % 18446744073709551616) >= 64 then 0 else (env[229]! % 18446744073709551616) / 2 ^ (env[232]! % 18446744073709551616)) 1)
  let x235 := (x234 == 1)
  let x236 := ((env[38]! != 0) && (!(env[43]! != 0)) && x233 && x235 && (!(env[231]! != 0)))
  let x237 := (if x236 then (((env[232]! % 18446744073709551616) / 1) % 4294967296) else (env[230]! % 4294967296))
  let x238 := (if x236 then true else (env[231]! != 0))
  let x239 := ((env[38]! != 0) && (!(env[43]! != 0)) && x233)
  let x240 := (if x239 then (((env[232]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[232]! % 18446744073709551616))
  let x241 := (Nat.land (if x240 >= 64 then 0 else (env[229]! % 18446744073709551616) / 2 ^ x240) 1)
  let x242 := (x241 == 1)
  let x243 := ((env[38]! != 0) && (!(env[43]! != 0)) && x233 && x242 && (!x238))
  let x244 := (if x243 then ((x240 / 1) % 4294967296) else x237)
  let x245 := (if x243 then true else x238)
  let x246 := (if x239 then ((x240 + 1) % 18446744073709551616) else x240)
  let x247 := (Nat.land (if x246 >= 64 then 0 else (env[229]! % 18446744073709551616) / 2 ^ x246) 1)
  let x248 := (x247 == 1)
  let x249 := ((env[38]! != 0) && (!(env[43]! != 0)) && x233 && x248 && (!x245))
  let x250 := (if x249 then ((x246 / 1) % 4294967296) else x244)
  let x251 := (if x249 then true else x245)
  let x252 := (if x239 then ((x246 + 1) % 18446744073709551616) else x246)
  let x253 := (Nat.land (if x252 >= 64 then 0 else (env[229]! % 18446744073709551616) / 2 ^ x252) 1)
  let x254 := (x253 == 1)
  let x255 := ((env[38]! != 0) && (!(env[43]! != 0)) && x233 && x254 && (!x251))
  let x256 := (if x255 then ((x252 / 1) % 4294967296) else x250)
  let x257 := (if x255 then true else x251)
  let x258 := (if x239 then ((x252 + 1) % 18446744073709551616) else x252)
  let x259 := 0
  let x260 := 0
  let x261 := (if ((env[39]! != 0) && (env[58]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == ((x260 / 1) % 4294967296)))) then (Nat.lor (Nat.land x259 (18446744073709551615 - (if x260 >= 64 then 0 else (1 * 2 ^ x260) % 18446744073709551616))) (if x260 >= 64 then 0 else (1 * 2 ^ x260) % 18446744073709551616)) else x259)
  let x262 := (if (env[39]! != 0) then ((x260 + 1) % 18446744073709551616) else x260)
  let x263 := (if ((env[39]! != 0) && (env[65]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == ((x262 / 1) % 4294967296)))) then (Nat.lor (Nat.land x261 (18446744073709551615 - (if x262 >= 64 then 0 else (1 * 2 ^ x262) % 18446744073709551616))) (if x262 >= 64 then 0 else (1 * 2 ^ x262) % 18446744073709551616)) else x261)
  let x264 := (if (env[39]! != 0) then ((x262 + 1) % 18446744073709551616) else x262)
  let x265 := (if ((env[39]! != 0) && (env[72]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == ((x264 / 1) % 4294967296)))) then (Nat.lor (Nat.land x263 (18446744073709551615 - (if x264 >= 64 then 0 else (1 * 2 ^ x264) % 18446744073709551616))) (if x264 >= 64 then 0 else (1 * 2 ^ x264) % 18446744073709551616)) else x263)
  let x266 := (if (env[39]! != 0) then ((x264 + 1) % 18446744073709551616) else x264)
  let x267 := (if ((env[39]! != 0) && (env[79]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == ((x266 / 1) % 4294967296)))) then (Nat.lor (Nat.land x265 (18446744073709551615 - (if x266 >= 64 then 0 else (1 * 2 ^ x266) % 18446744073709551616))) (if x266 >= 64 then 0 else (1 * 2 ^ x266) % 18446744073709551616)) else x265)
  let x268 := (if (env[39]! != 0) then ((x266 + 1) % 18446744073709551616) else x266)
  let x269 := x267
  let x270 := (env[41]! % 4294967296)
  let x271 := 0
  let x272 := 0
  let x273 := (if ((env[39]! != 0) && (((x272 / 1) % 4294967296) > x270) && ((Nat.land (if x272 >= 64 then 0 else x269 / 2 ^ x272) 1) == 1)) then (Nat.lor (Nat.land x271 (18446744073709551615 - (if x272 >= 64 then 0 else (1 * 2 ^ x272) % 18446744073709551616))) (if x272 >= 64 then 0 else (1 * 2 ^ x272) % 18446744073709551616)) else x271)
  let x274 := (if (env[39]! != 0) then ((x272 + 1) % 18446744073709551616) else x272)
  let x275 := (if ((env[39]! != 0) && (((x274 / 1) % 4294967296) > x270) && ((Nat.land (if x274 >= 64 then 0 else x269 / 2 ^ x274) 1) == 1)) then (Nat.lor (Nat.land x273 (18446744073709551615 - (if x274 >= 64 then 0 else (1 * 2 ^ x274) % 18446744073709551616))) (if x274 >= 64 then 0 else (1 * 2 ^ x274) % 18446744073709551616)) else x273)
  let x276 := (if (env[39]! != 0) then ((x274 + 1) % 18446744073709551616) else x274)
  let x277 := (if ((env[39]! != 0) && (((x276 / 1) % 4294967296) > x270) && ((Nat.land (if x276 >= 64 then 0 else x269 / 2 ^ x276) 1) == 1)) then (Nat.lor (Nat.land x275 (18446744073709551615 - (if x276 >= 64 then 0 else (1 * 2 ^ x276) % 18446744073709551616))) (if x276 >= 64 then 0 else (1 * 2 ^ x276) % 18446744073709551616)) else x275)
  let x278 := (if (env[39]! != 0) then ((x276 + 1) % 18446744073709551616) else x276)
  let x279 := (if ((env[39]! != 0) && (((x278 / 1) % 4294967296) > x270) && ((Nat.land (if x278 >= 64 then 0 else x269 / 2 ^ x278) 1) == 1)) then (Nat.lor (Nat.land x277 (18446744073709551615 - (if x278 >= 64 then 0 else (1 * 2 ^ x278) % 18446744073709551616))) (if x278 >= 64 then 0 else (1 * 2 ^ x278) % 18446744073709551616)) else x277)
  let x280 := (if (env[39]! != 0) then ((x278 + 1) % 18446744073709551616) else x278)
  let x281 := x279
  let x282 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x283 := false
  let x284 := 0
  let x285 := (Nat.land (if x284 >= 64 then 0 else x281 / 2 ^ x284) 1)
  let x286 := (x285 == 1)
  let x287 := ((env[39]! != 0) && (!(x279 == 0)) && x286 && (!x283))
  let x288 := (if x287 then ((x284 / 1) % 4294967296) else x282)
  let x289 := (if x287 then true else x283)
  let x290 := ((env[39]! != 0) && (!(x279 == 0)))
  let x291 := (if x290 then ((x284 + 1) % 18446744073709551616) else x284)
  let x292 := (Nat.land (if x291 >= 64 then 0 else x281 / 2 ^ x291) 1)
  let x293 := (x292 == 1)
  let x294 := ((env[39]! != 0) && (!(x279 == 0)) && x293 && (!x289))
  let x295 := (if x294 then ((x291 / 1) % 4294967296) else x288)
  let x296 := (if x294 then true else x289)
  env |>.push (if x233 then 1 else 0) |>.push x234 |>.push (if x235 then 1 else 0) |>.push (if x236 then 1 else 0) |>.push x237 |>.push (if x238 then 1 else 0) |>.push (if x239 then 1 else 0) |>.push x240 |>.push x241 |>.push (if x242 then 1 else 0) |>.push (if x243 then 1 else 0) |>.push x244 |>.push (if x245 then 1 else 0) |>.push x246 |>.push x247 |>.push (if x248 then 1 else 0) |>.push (if x249 then 1 else 0) |>.push x250 |>.push (if x251 then 1 else 0) |>.push x252 |>.push x253 |>.push (if x254 then 1 else 0) |>.push (if x255 then 1 else 0) |>.push x256 |>.push (if x257 then 1 else 0) |>.push x258 |>.push x259 |>.push x260 |>.push x261 |>.push x262 |>.push x263 |>.push x264 |>.push x265 |>.push x266 |>.push x267 |>.push x268 |>.push x269 |>.push x270 |>.push x271 |>.push x272 |>.push x273 |>.push x274 |>.push x275 |>.push x276 |>.push x277 |>.push x278 |>.push x279 |>.push x280 |>.push x281 |>.push x282 |>.push (if x283 then 1 else 0) |>.push x284 |>.push x285 |>.push (if x286 then 1 else 0) |>.push (if x287 then 1 else 0) |>.push x288 |>.push (if x289 then 1 else 0) |>.push (if x290 then 1 else 0) |>.push x291 |>.push x292 |>.push (if x293 then 1 else 0) |>.push (if x294 then 1 else 0) |>.push x295 |>.push (if x296 then 1 else 0)
private def ChiselLockUntilReleaseRrArbiterCL_chunk4 (env cseEnv : Array Nat) : Array Nat :=
  let x297 := (if (env[290]! != 0) then (((env[291]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[291]! % 18446744073709551616))
  let x298 := (Nat.land (if x297 >= 64 then 0 else (env[281]! % 18446744073709551616) / 2 ^ x297) 1)
  let x299 := (x298 == 1)
  let x300 := ((env[39]! != 0) && (!((env[279]! % 18446744073709551616) == 0)) && x299 && (!(env[296]! != 0)))
  let x301 := (if x300 then ((x297 / 1) % 4294967296) else (env[295]! % 4294967296))
  let x302 := (if x300 then true else (env[296]! != 0))
  let x303 := (if (env[290]! != 0) then ((x297 + 1) % 18446744073709551616) else x297)
  let x304 := (Nat.land (if x303 >= 64 then 0 else (env[281]! % 18446744073709551616) / 2 ^ x303) 1)
  let x305 := (x304 == 1)
  let x306 := ((env[39]! != 0) && (!((env[279]! % 18446744073709551616) == 0)) && x305 && (!x302))
  let x307 := (if x306 then ((x303 / 1) % 4294967296) else x301)
  let x308 := (if x306 then true else x302)
  let x309 := (if (env[290]! != 0) then ((x303 + 1) % 18446744073709551616) else x303)
  let x310 := (env[269]! % 18446744073709551616)
  let x311 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x312 := false
  let x313 := 0
  let x314 := (!(!((env[279]! % 18446744073709551616) == 0)))
  let x315 := (Nat.land (if x313 >= 64 then 0 else x310 / 2 ^ x313) 1)
  let x316 := (x315 == 1)
  let x317 := ((env[39]! != 0) && x314 && x316 && (!x312))
  let x318 := (if x317 then ((x313 / 1) % 4294967296) else x311)
  let x319 := (if x317 then true else x312)
  let x320 := ((env[39]! != 0) && x314)
  let x321 := (if x320 then ((x313 + 1) % 18446744073709551616) else x313)
  let x322 := (Nat.land (if x321 >= 64 then 0 else x310 / 2 ^ x321) 1)
  let x323 := (x322 == 1)
  let x324 := ((env[39]! != 0) && x314 && x323 && (!x319))
  let x325 := (if x324 then ((x321 / 1) % 4294967296) else x318)
  let x326 := (if x324 then true else x319)
  let x327 := (if x320 then ((x321 + 1) % 18446744073709551616) else x321)
  let x328 := (Nat.land (if x327 >= 64 then 0 else x310 / 2 ^ x327) 1)
  let x329 := (x328 == 1)
  let x330 := ((env[39]! != 0) && x314 && x329 && (!x326))
  let x331 := (if x330 then ((x327 / 1) % 4294967296) else x325)
  let x332 := (if x330 then true else x326)
  let x333 := (if x320 then ((x327 + 1) % 18446744073709551616) else x327)
  let x334 := (Nat.land (if x333 >= 64 then 0 else x310 / 2 ^ x333) 1)
  let x335 := (x334 == 1)
  let x336 := ((env[39]! != 0) && x314 && x335 && (!x332))
  let x337 := (if x336 then ((x333 / 1) % 4294967296) else x331)
  let x338 := (if x336 then true else x332)
  let x339 := (if x320 then ((x333 + 1) % 18446744073709551616) else x333)
  let x340 := (if (!((env[279]! % 18446744073709551616) == 0)) then x307 else x337)
  let x341 := (if (!((env[279]! % 18446744073709551616) == 0)) then x308 else x338)
  let x342 := 0
  let x343 := 0
  let x344 := (if ((env[40]! != 0) && (env[58]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == ((x343 / 1) % 4294967296)))) then (Nat.lor (Nat.land x342 (18446744073709551615 - (if x343 >= 64 then 0 else (1 * 2 ^ x343) % 18446744073709551616))) (if x343 >= 64 then 0 else (1 * 2 ^ x343) % 18446744073709551616)) else x342)
  let x345 := (if (env[40]! != 0) then ((x343 + 1) % 18446744073709551616) else x343)
  let x346 := (if ((env[40]! != 0) && (env[65]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == ((x345 / 1) % 4294967296)))) then (Nat.lor (Nat.land x344 (18446744073709551615 - (if x345 >= 64 then 0 else (1 * 2 ^ x345) % 18446744073709551616))) (if x345 >= 64 then 0 else (1 * 2 ^ x345) % 18446744073709551616)) else x344)
  let x347 := (if (env[40]! != 0) then ((x345 + 1) % 18446744073709551616) else x345)
  let x348 := (if ((env[40]! != 0) && (env[72]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == ((x347 / 1) % 4294967296)))) then (Nat.lor (Nat.land x346 (18446744073709551615 - (if x347 >= 64 then 0 else (1 * 2 ^ x347) % 18446744073709551616))) (if x347 >= 64 then 0 else (1 * 2 ^ x347) % 18446744073709551616)) else x346)
  let x349 := (if (env[40]! != 0) then ((x347 + 1) % 18446744073709551616) else x347)
  let x350 := (if ((env[40]! != 0) && (env[79]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == ((x349 / 1) % 4294967296)))) then (Nat.lor (Nat.land x348 (18446744073709551615 - (if x349 >= 64 then 0 else (1 * 2 ^ x349) % 18446744073709551616))) (if x349 >= 64 then 0 else (1 * 2 ^ x349) % 18446744073709551616)) else x348)
  let x351 := (if (env[40]! != 0) then ((x349 + 1) % 18446744073709551616) else x349)
  let x352 := x350
  let x353 := (env[41]! % 4294967296)
  let x354 := 0
  let x355 := 0
  let x356 := (if ((env[40]! != 0) && (((x355 / 1) % 4294967296) > x353) && ((Nat.land (if x355 >= 64 then 0 else x352 / 2 ^ x355) 1) == 1)) then (Nat.lor (Nat.land x354 (18446744073709551615 - (if x355 >= 64 then 0 else (1 * 2 ^ x355) % 18446744073709551616))) (if x355 >= 64 then 0 else (1 * 2 ^ x355) % 18446744073709551616)) else x354)
  let x357 := (if (env[40]! != 0) then ((x355 + 1) % 18446744073709551616) else x355)
  let x358 := (if ((env[40]! != 0) && (((x357 / 1) % 4294967296) > x353) && ((Nat.land (if x357 >= 64 then 0 else x352 / 2 ^ x357) 1) == 1)) then (Nat.lor (Nat.land x356 (18446744073709551615 - (if x357 >= 64 then 0 else (1 * 2 ^ x357) % 18446744073709551616))) (if x357 >= 64 then 0 else (1 * 2 ^ x357) % 18446744073709551616)) else x356)
  let x359 := (if (env[40]! != 0) then ((x357 + 1) % 18446744073709551616) else x357)
  let x360 := (if ((env[40]! != 0) && (((x359 / 1) % 4294967296) > x353) && ((Nat.land (if x359 >= 64 then 0 else x352 / 2 ^ x359) 1) == 1)) then (Nat.lor (Nat.land x358 (18446744073709551615 - (if x359 >= 64 then 0 else (1 * 2 ^ x359) % 18446744073709551616))) (if x359 >= 64 then 0 else (1 * 2 ^ x359) % 18446744073709551616)) else x358)
  env |>.push x297 |>.push x298 |>.push (if x299 then 1 else 0) |>.push (if x300 then 1 else 0) |>.push x301 |>.push (if x302 then 1 else 0) |>.push x303 |>.push x304 |>.push (if x305 then 1 else 0) |>.push (if x306 then 1 else 0) |>.push x307 |>.push (if x308 then 1 else 0) |>.push x309 |>.push x310 |>.push x311 |>.push (if x312 then 1 else 0) |>.push x313 |>.push (if x314 then 1 else 0) |>.push x315 |>.push (if x316 then 1 else 0) |>.push (if x317 then 1 else 0) |>.push x318 |>.push (if x319 then 1 else 0) |>.push (if x320 then 1 else 0) |>.push x321 |>.push x322 |>.push (if x323 then 1 else 0) |>.push (if x324 then 1 else 0) |>.push x325 |>.push (if x326 then 1 else 0) |>.push x327 |>.push x328 |>.push (if x329 then 1 else 0) |>.push (if x330 then 1 else 0) |>.push x331 |>.push (if x332 then 1 else 0) |>.push x333 |>.push x334 |>.push (if x335 then 1 else 0) |>.push (if x336 then 1 else 0) |>.push x337 |>.push (if x338 then 1 else 0) |>.push x339 |>.push x340 |>.push (if x341 then 1 else 0) |>.push x342 |>.push x343 |>.push x344 |>.push x345 |>.push x346 |>.push x347 |>.push x348 |>.push x349 |>.push x350 |>.push x351 |>.push x352 |>.push x353 |>.push x354 |>.push x355 |>.push x356 |>.push x357 |>.push x358 |>.push x359 |>.push x360
private def ChiselLockUntilReleaseRrArbiterCL_chunk5 (env cseEnv : Array Nat) : Array Nat :=
  let x361 := (if (env[40]! != 0) then (((env[359]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[359]! % 18446744073709551616))
  let x362 := (if ((env[40]! != 0) && (((x361 / 1) % 4294967296) > (env[353]! % 4294967296)) && ((Nat.land (if x361 >= 64 then 0 else (env[352]! % 18446744073709551616) / 2 ^ x361) 1) == 1)) then (Nat.lor (Nat.land (env[360]! % 18446744073709551616) (18446744073709551615 - (if x361 >= 64 then 0 else (1 * 2 ^ x361) % 18446744073709551616))) (if x361 >= 64 then 0 else (1 * 2 ^ x361) % 18446744073709551616)) else (env[360]! % 18446744073709551616))
  let x363 := (if (env[40]! != 0) then ((x361 + 1) % 18446744073709551616) else x361)
  let x364 := x362
  let x365 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x366 := false
  let x367 := 0
  let x368 := (Nat.land (if x367 >= 64 then 0 else x364 / 2 ^ x367) 1)
  let x369 := (x368 == 1)
  let x370 := ((env[40]! != 0) && (!(x362 == 0)) && x369 && (!x366))
  let x371 := (if x370 then ((x367 / 1) % 4294967296) else x365)
  let x372 := (if x370 then true else x366)
  let x373 := ((env[40]! != 0) && (!(x362 == 0)))
  let x374 := (if x373 then ((x367 + 1) % 18446744073709551616) else x367)
  let x375 := (Nat.land (if x374 >= 64 then 0 else x364 / 2 ^ x374) 1)
  let x376 := (x375 == 1)
  let x377 := ((env[40]! != 0) && (!(x362 == 0)) && x376 && (!x372))
  let x378 := (if x377 then ((x374 / 1) % 4294967296) else x371)
  let x379 := (if x377 then true else x372)
  let x380 := (if x373 then ((x374 + 1) % 18446744073709551616) else x374)
  let x381 := (Nat.land (if x380 >= 64 then 0 else x364 / 2 ^ x380) 1)
  let x382 := (x381 == 1)
  let x383 := ((env[40]! != 0) && (!(x362 == 0)) && x382 && (!x379))
  let x384 := (if x383 then ((x380 / 1) % 4294967296) else x378)
  let x385 := (if x383 then true else x379)
  let x386 := (if x373 then ((x380 + 1) % 18446744073709551616) else x380)
  let x387 := (Nat.land (if x386 >= 64 then 0 else x364 / 2 ^ x386) 1)
  let x388 := (x387 == 1)
  let x389 := ((env[40]! != 0) && (!(x362 == 0)) && x388 && (!x385))
  let x390 := (if x389 then ((x386 / 1) % 4294967296) else x384)
  let x391 := (if x389 then true else x385)
  let x392 := (if x373 then ((x386 + 1) % 18446744073709551616) else x386)
  let x393 := (env[352]! % 18446744073709551616)
  let x394 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x395 := false
  let x396 := 0
  let x397 := (Nat.land (if x396 >= 64 then 0 else x393 / 2 ^ x396) 1)
  let x398 := (!(!(x362 == 0)))
  let x399 := (x397 == 1)
  let x400 := ((env[40]! != 0) && x398 && x399 && (!x395))
  let x401 := (if x400 then ((x396 / 1) % 4294967296) else x394)
  let x402 := (if x400 then true else x395)
  let x403 := ((env[40]! != 0) && x398)
  let x404 := (if x403 then ((x396 + 1) % 18446744073709551616) else x396)
  let x405 := (Nat.land (if x404 >= 64 then 0 else x393 / 2 ^ x404) 1)
  let x406 := (x405 == 1)
  let x407 := ((env[40]! != 0) && x398 && x406 && (!x402))
  let x408 := (if x407 then ((x404 / 1) % 4294967296) else x401)
  let x409 := (if x407 then true else x402)
  let x410 := (if x403 then ((x404 + 1) % 18446744073709551616) else x404)
  let x411 := (Nat.land (if x410 >= 64 then 0 else x393 / 2 ^ x410) 1)
  let x412 := (x411 == 1)
  let x413 := ((env[40]! != 0) && x398 && x412 && (!x409))
  let x414 := (if x413 then ((x410 / 1) % 4294967296) else x408)
  let x415 := (if x413 then true else x409)
  let x416 := (if x403 then ((x410 + 1) % 18446744073709551616) else x410)
  let x417 := (Nat.land (if x416 >= 64 then 0 else x393 / 2 ^ x416) 1)
  let x418 := (x417 == 1)
  let x419 := ((env[40]! != 0) && x398 && x418 && (!x415))
  let x420 := (if x419 then ((x416 / 1) % 4294967296) else x414)
  let x421 := (if x419 then true else x415)
  let x422 := (if x403 then ((x416 + 1) % 18446744073709551616) else x416)
  env |>.push x361 |>.push x362 |>.push x363 |>.push x364 |>.push x365 |>.push (if x366 then 1 else 0) |>.push x367 |>.push x368 |>.push (if x369 then 1 else 0) |>.push (if x370 then 1 else 0) |>.push x371 |>.push (if x372 then 1 else 0) |>.push (if x373 then 1 else 0) |>.push x374 |>.push x375 |>.push (if x376 then 1 else 0) |>.push (if x377 then 1 else 0) |>.push x378 |>.push (if x379 then 1 else 0) |>.push x380 |>.push x381 |>.push (if x382 then 1 else 0) |>.push (if x383 then 1 else 0) |>.push x384 |>.push (if x385 then 1 else 0) |>.push x386 |>.push x387 |>.push (if x388 then 1 else 0) |>.push (if x389 then 1 else 0) |>.push x390 |>.push (if x391 then 1 else 0) |>.push x392 |>.push x393 |>.push x394 |>.push (if x395 then 1 else 0) |>.push x396 |>.push x397 |>.push (if x398 then 1 else 0) |>.push (if x399 then 1 else 0) |>.push (if x400 then 1 else 0) |>.push x401 |>.push (if x402 then 1 else 0) |>.push (if x403 then 1 else 0) |>.push x404 |>.push x405 |>.push (if x406 then 1 else 0) |>.push (if x407 then 1 else 0) |>.push x408 |>.push (if x409 then 1 else 0) |>.push x410 |>.push x411 |>.push (if x412 then 1 else 0) |>.push (if x413 then 1 else 0) |>.push x414 |>.push (if x415 then 1 else 0) |>.push x416 |>.push x417 |>.push (if x418 then 1 else 0) |>.push (if x419 then 1 else 0) |>.push x420 |>.push (if x421 then 1 else 0) |>.push x422
def ChiselLockUntilReleaseRrArbiterCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := ChiselLockUntilReleaseRrArbiterCL_cse env
  let env := ChiselLockUntilReleaseRrArbiterCL_chunk0 env cseEnv
  let env := ChiselLockUntilReleaseRrArbiterCL_chunk1 env cseEnv
  let env := ChiselLockUntilReleaseRrArbiterCL_chunk2 env cseEnv
  let env := ChiselLockUntilReleaseRrArbiterCL_chunk3 env cseEnv
  let env := ChiselLockUntilReleaseRrArbiterCL_chunk4 env cseEnv
  let env := ChiselLockUntilReleaseRrArbiterCL_chunk5 env cseEnv
  let cse0 := (!(!((env[362]! % 18446744073709551616) == 0)))
  let cse1 := (!(!((env[198]! % 18446744073709551616) == 0)))
  let cse2 := (!(!((env[279]! % 18446744073709551616) == 0)))
  let cse3 := (!(!((env[103]! % 18446744073709551616) == 0)))
  let cse4 := (if ((env[162]! % 4294967296) == 2) then (env[72]! != 0) else (env[79]! != 0))
  let cse5 := (if ((env[162]! % 4294967296) == 1) then (env[65]! != 0) else cse4)
  let cse6 := (if ((env[162]! % 4294967296) == 0) then (env[58]! != 0) else cse5)
  let cse7 := (!cse6)
  ([(if (env[58]! != 0) then 1 else 0), (if (env[168]! != 0) then 1 else 0), (env[60]! % 18446744073709551616), (if (env[61]! != 0) then 1 else 0), (if (env[65]! != 0) then 1 else 0), (if (env[169]! != 0) then 1 else 0), (env[67]! % 18446744073709551616), (if (env[68]! != 0) then 1 else 0), (if (env[72]! != 0) then 1 else 0), (if (env[170]! != 0) then 1 else 0), (env[74]! % 18446744073709551616), (if (env[75]! != 0) then 1 else 0), (if (env[79]! != 0) then 1 else 0), (if (env[171]! != 0) then 1 else 0), (env[81]! % 18446744073709551616), (if (env[82]! != 0) then 1 else 0), (env[41]! % 4294967296), (if (env[173]! != 0) then 1 else 0), (env[172]! % 4294967296), (if (env[43]! != 0) then 1 else 0), (if (env[175]! != 0) then 1 else 0), (if (env[174]! != 0) then 1 else 0), (env[45]! % 4294967296), (if (env[177]! != 0) then 1 else 0), (env[176]! % 4294967296)], [(if (env[38]! != 0) then (if (env[43]! != 0) then (env[45]! % 4294967296) else (if (!((env[198]! % 18446744073709551616) == 0)) then (env[226]! % 4294967296) else (env[256]! % 4294967296))) else 0), (if (if (env[39]! != 0) then (if (env[341]! != 0) then true else false) else false) then 1 else 0), (if (env[39]! != 0) then (if (env[341]! != 0) then (if ((env[340]! % 4294967296) == 0) then (env[60]! % 18446744073709551616) else (if ((env[340]! % 4294967296) == 1) then (env[67]! % 18446744073709551616) else (if ((env[340]! % 4294967296) == 2) then (env[74]! % 18446744073709551616) else (env[81]! % 18446744073709551616)))) else 0) else 0), (if (if (env[40]! != 0) then (if (!((env[362]! % 18446744073709551616) == 0)) then (env[391]! != 0) else (env[421]! != 0)) else false) then 1 else 0)], [(if (((env[25]! != 0) && (0 >= 4)) || ((env[28]! != 0) && (1 >= 4)) || ((env[31]! != 0) && (2 >= 4)) || ((env[34]! != 0) && (3 >= 4)) || (0 >= 4) || ((env[58]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == (((env[84]! % 18446744073709551616) / 1) % 4294967296))) && ((env[84]! % 18446744073709551616) >= 64)) || (1 >= 4) || ((env[65]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == (((env[86]! % 18446744073709551616) / 1) % 4294967296))) && ((env[86]! % 18446744073709551616) >= 64)) || (2 >= 4) || ((env[72]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == (((env[88]! % 18446744073709551616) / 1) % 4294967296))) && ((env[88]! % 18446744073709551616) >= 64)) || (3 >= 4) || ((env[79]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == (((env[90]! % 18446744073709551616) / 1) % 4294967296))) && ((env[90]! % 18446744073709551616) >= 64)) || (((((env[96]! % 18446744073709551616) / 1) % 4294967296) > (env[94]! % 4294967296)) && ((env[96]! % 18446744073709551616) >= 64)) || (((((env[96]! % 18446744073709551616) / 1) % 4294967296) > (env[94]! % 4294967296)) && ((Nat.land (if (env[96]! % 18446744073709551616) >= 64 then 0 else (env[93]! % 18446744073709551616) / 2 ^ (env[96]! % 18446744073709551616)) 1) == 1) && ((env[96]! % 18446744073709551616) >= 64)) || (((((env[98]! % 18446744073709551616) / 1) % 4294967296) > (env[94]! % 4294967296)) && ((env[98]! % 18446744073709551616) >= 64)) || (((((env[98]! % 18446744073709551616) / 1) % 4294967296) > (env[94]! % 4294967296)) && ((Nat.land (if (env[98]! % 18446744073709551616) >= 64 then 0 else (env[93]! % 18446744073709551616) / 2 ^ (env[98]! % 18446744073709551616)) 1) == 1) && ((env[98]! % 18446744073709551616) >= 64)) || (((((env[100]! % 18446744073709551616) / 1) % 4294967296) > (env[94]! % 4294967296)) && ((env[100]! % 18446744073709551616) >= 64)) || (((((env[100]! % 18446744073709551616) / 1) % 4294967296) > (env[94]! % 4294967296)) && ((Nat.land (if (env[100]! % 18446744073709551616) >= 64 then 0 else (env[93]! % 18446744073709551616) / 2 ^ (env[100]! % 18446744073709551616)) 1) == 1) && ((env[100]! % 18446744073709551616) >= 64)) || (((((env[102]! % 18446744073709551616) / 1) % 4294967296) > (env[94]! % 4294967296)) && ((env[102]! % 18446744073709551616) >= 64)) || (((((env[102]! % 18446744073709551616) / 1) % 4294967296) > (env[94]! % 4294967296)) && ((Nat.land (if (env[102]! % 18446744073709551616) >= 64 then 0 else (env[93]! % 18446744073709551616) / 2 ^ (env[102]! % 18446744073709551616)) 1) == 1) && ((env[102]! % 18446744073709551616) >= 64)) || ((!((env[103]! % 18446744073709551616) == 0)) && ((env[108]! % 18446744073709551616) >= 64)) || ((!((env[103]! % 18446744073709551616) == 0)) && ((env[114]! % 18446744073709551616) >= 64)) || ((!((env[103]! % 18446744073709551616) == 0)) && ((env[120]! % 18446744073709551616) >= 64)) || ((!((env[103]! % 18446744073709551616) == 0)) && ((env[126]! % 18446744073709551616) >= 64)) || (cse3 && ((env[136]! % 18446744073709551616) >= 64)) || (cse3 && ((env[143]! % 18446744073709551616) >= 64)) || (cse3 && ((env[149]! % 18446744073709551616) >= 64)) || (cse3 && ((env[155]! % 18446744073709551616) >= 64)) || ((env[163]! != 0) && ((env[162]! % 4294967296) >= 4)) || ((env[163]! != 0) && (env[37]! != 0) && ((env[162]! % 4294967296) >= 4)) || ((env[38]! != 0) && (0 >= 4)) || ((env[38]! != 0) && (env[58]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == (((env[179]! % 18446744073709551616) / 1) % 4294967296))) && ((env[179]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (1 >= 4)) || ((env[38]! != 0) && (env[65]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == (((env[181]! % 18446744073709551616) / 1) % 4294967296))) && ((env[181]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (2 >= 4)) || ((env[38]! != 0) && (env[72]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == (((env[183]! % 18446744073709551616) / 1) % 4294967296))) && ((env[183]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (3 >= 4)) || ((env[38]! != 0) && (env[79]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == (((env[185]! % 18446744073709551616) / 1) % 4294967296))) && ((env[185]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (!(env[43]! != 0)) && ((((env[191]! % 18446744073709551616) / 1) % 4294967296) > (env[189]! % 4294967296)) && ((env[191]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (!(env[43]! != 0)) && ((((env[191]! % 18446744073709551616) / 1) % 4294967296) > (env[189]! % 4294967296)) && ((Nat.land (if (env[191]! % 18446744073709551616) >= 64 then 0 else (env[188]! % 18446744073709551616) / 2 ^ (env[191]! % 18446744073709551616)) 1) == 1) && ((env[191]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (!(env[43]! != 0)) && ((((env[193]! % 18446744073709551616) / 1) % 4294967296) > (env[189]! % 4294967296)) && ((env[193]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (!(env[43]! != 0)) && ((((env[193]! % 18446744073709551616) / 1) % 4294967296) > (env[189]! % 4294967296)) && ((Nat.land (if (env[193]! % 18446744073709551616) >= 64 then 0 else (env[188]! % 18446744073709551616) / 2 ^ (env[193]! % 18446744073709551616)) 1) == 1) && ((env[193]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (!(env[43]! != 0)) && ((((env[195]! % 18446744073709551616) / 1) % 4294967296) > (env[189]! % 4294967296)) && ((env[195]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (!(env[43]! != 0)) && ((((env[195]! % 18446744073709551616) / 1) % 4294967296) > (env[189]! % 4294967296)) && ((Nat.land (if (env[195]! % 18446744073709551616) >= 64 then 0 else (env[188]! % 18446744073709551616) / 2 ^ (env[195]! % 18446744073709551616)) 1) == 1) && ((env[195]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (!(env[43]! != 0)) && ((((env[197]! % 18446744073709551616) / 1) % 4294967296) > (env[189]! % 4294967296)) && ((env[197]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (!(env[43]! != 0)) && ((((env[197]! % 18446744073709551616) / 1) % 4294967296) > (env[189]! % 4294967296)) && ((Nat.land (if (env[197]! % 18446744073709551616) >= 64 then 0 else (env[188]! % 18446744073709551616) / 2 ^ (env[197]! % 18446744073709551616)) 1) == 1) && ((env[197]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (!(env[43]! != 0)) && (!((env[198]! % 18446744073709551616) == 0)) && ((env[203]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (!(env[43]! != 0)) && (!((env[198]! % 18446744073709551616) == 0)) && ((env[210]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (!(env[43]! != 0)) && (!((env[198]! % 18446744073709551616) == 0)) && ((env[216]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (!(env[43]! != 0)) && (!((env[198]! % 18446744073709551616) == 0)) && ((env[222]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (!(env[43]! != 0)) && cse1 && ((env[232]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (!(env[43]! != 0)) && cse1 && ((env[240]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (!(env[43]! != 0)) && cse1 && ((env[246]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (!(env[43]! != 0)) && cse1 && ((env[252]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && (0 >= 4)) || ((env[39]! != 0) && (env[58]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == (((env[260]! % 18446744073709551616) / 1) % 4294967296))) && ((env[260]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && (1 >= 4)) || ((env[39]! != 0) && (env[65]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == (((env[262]! % 18446744073709551616) / 1) % 4294967296))) && ((env[262]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && (2 >= 4)) || ((env[39]! != 0) && (env[72]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == (((env[264]! % 18446744073709551616) / 1) % 4294967296))) && ((env[264]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && (3 >= 4)) || ((env[39]! != 0) && (env[79]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == (((env[266]! % 18446744073709551616) / 1) % 4294967296))) && ((env[266]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && ((((env[272]! % 18446744073709551616) / 1) % 4294967296) > (env[270]! % 4294967296)) && ((env[272]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && ((((env[272]! % 18446744073709551616) / 1) % 4294967296) > (env[270]! % 4294967296)) && ((Nat.land (if (env[272]! % 18446744073709551616) >= 64 then 0 else (env[269]! % 18446744073709551616) / 2 ^ (env[272]! % 18446744073709551616)) 1) == 1) && ((env[272]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && ((((env[274]! % 18446744073709551616) / 1) % 4294967296) > (env[270]! % 4294967296)) && ((env[274]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && ((((env[274]! % 18446744073709551616) / 1) % 4294967296) > (env[270]! % 4294967296)) && ((Nat.land (if (env[274]! % 18446744073709551616) >= 64 then 0 else (env[269]! % 18446744073709551616) / 2 ^ (env[274]! % 18446744073709551616)) 1) == 1) && ((env[274]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && ((((env[276]! % 18446744073709551616) / 1) % 4294967296) > (env[270]! % 4294967296)) && ((env[276]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && ((((env[276]! % 18446744073709551616) / 1) % 4294967296) > (env[270]! % 4294967296)) && ((Nat.land (if (env[276]! % 18446744073709551616) >= 64 then 0 else (env[269]! % 18446744073709551616) / 2 ^ (env[276]! % 18446744073709551616)) 1) == 1) && ((env[276]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && ((((env[278]! % 18446744073709551616) / 1) % 4294967296) > (env[270]! % 4294967296)) && ((env[278]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && ((((env[278]! % 18446744073709551616) / 1) % 4294967296) > (env[270]! % 4294967296)) && ((Nat.land (if (env[278]! % 18446744073709551616) >= 64 then 0 else (env[269]! % 18446744073709551616) / 2 ^ (env[278]! % 18446744073709551616)) 1) == 1) && ((env[278]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && (!((env[279]! % 18446744073709551616) == 0)) && ((env[284]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && (!((env[279]! % 18446744073709551616) == 0)) && ((env[291]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && (!((env[279]! % 18446744073709551616) == 0)) && ((env[297]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && (!((env[279]! % 18446744073709551616) == 0)) && ((env[303]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && cse2 && ((env[313]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && cse2 && ((env[321]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && cse2 && ((env[327]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && cse2 && ((env[333]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && (env[341]! != 0) && ((env[340]! % 4294967296) >= 4)) || ((env[40]! != 0) && (0 >= 4)) || ((env[40]! != 0) && (env[58]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == (((env[343]! % 18446744073709551616) / 1) % 4294967296))) && ((env[343]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && (1 >= 4)) || ((env[40]! != 0) && (env[65]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == (((env[345]! % 18446744073709551616) / 1) % 4294967296))) && ((env[345]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && (2 >= 4)) || ((env[40]! != 0) && (env[72]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == (((env[347]! % 18446744073709551616) / 1) % 4294967296))) && ((env[347]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && (3 >= 4)) || ((env[40]! != 0) && (env[79]! != 0) && ((!(env[43]! != 0)) || ((env[45]! % 4294967296) == (((env[349]! % 18446744073709551616) / 1) % 4294967296))) && ((env[349]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && ((((env[355]! % 18446744073709551616) / 1) % 4294967296) > (env[353]! % 4294967296)) && ((env[355]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && ((((env[355]! % 18446744073709551616) / 1) % 4294967296) > (env[353]! % 4294967296)) && ((Nat.land (if (env[355]! % 18446744073709551616) >= 64 then 0 else (env[352]! % 18446744073709551616) / 2 ^ (env[355]! % 18446744073709551616)) 1) == 1) && ((env[355]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && ((((env[357]! % 18446744073709551616) / 1) % 4294967296) > (env[353]! % 4294967296)) && ((env[357]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && ((((env[357]! % 18446744073709551616) / 1) % 4294967296) > (env[353]! % 4294967296)) && ((Nat.land (if (env[357]! % 18446744073709551616) >= 64 then 0 else (env[352]! % 18446744073709551616) / 2 ^ (env[357]! % 18446744073709551616)) 1) == 1) && ((env[357]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && ((((env[359]! % 18446744073709551616) / 1) % 4294967296) > (env[353]! % 4294967296)) && ((env[359]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && ((((env[359]! % 18446744073709551616) / 1) % 4294967296) > (env[353]! % 4294967296)) && ((Nat.land (if (env[359]! % 18446744073709551616) >= 64 then 0 else (env[352]! % 18446744073709551616) / 2 ^ (env[359]! % 18446744073709551616)) 1) == 1) && ((env[359]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && ((((env[361]! % 18446744073709551616) / 1) % 4294967296) > (env[353]! % 4294967296)) && ((env[361]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && ((((env[361]! % 18446744073709551616) / 1) % 4294967296) > (env[353]! % 4294967296)) && ((Nat.land (if (env[361]! % 18446744073709551616) >= 64 then 0 else (env[352]! % 18446744073709551616) / 2 ^ (env[361]! % 18446744073709551616)) 1) == 1) && ((env[361]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && (!((env[362]! % 18446744073709551616) == 0)) && ((env[367]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && (!((env[362]! % 18446744073709551616) == 0)) && ((env[374]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && (!((env[362]! % 18446744073709551616) == 0)) && ((env[380]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && (!((env[362]! % 18446744073709551616) == 0)) && ((env[386]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && cse0 && ((env[396]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && cse0 && ((env[404]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && cse0 && ((env[410]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && cse0 && ((env[416]! % 18446744073709551616) >= 64))) then 1 else 0), (if (((env[25]! != 0) && (env[47]! != 0) && (!(env[48]! != 0))) || ((env[28]! != 0) && (env[49]! != 0) && (!(env[50]! != 0))) || ((env[31]! != 0) && (env[51]! != 0) && (!(env[52]! != 0))) || ((env[34]! != 0) && (env[53]! != 0) && (!(env[54]! != 0))) || ((env[163]! != 0) && cse7) || ((env[163]! != 0) && (env[37]! != 0) && (cse7 || (if ((env[162]! % 4294967296) == 0) then (env[59]! != 0) else (if ((env[162]! % 4294967296) == 1) then (env[66]! != 0) else (if ((env[162]! % 4294967296) == 2) then (env[73]! != 0) else (env[80]! != 0)))))) || ((env[39]! != 0) && (env[341]! != 0) && (!(if ((env[340]! % 4294967296) == 0) then (env[58]! != 0) else (if ((env[340]! % 4294967296) == 1) then (env[65]! != 0) else (if ((env[340]! % 4294967296) == 2) then (env[72]! != 0) else (env[79]! != 0))))))) then 1 else 0)], (((!(env[25]! != 0)) || (!(env[47]! != 0)) || (env[48]! != 0)) && ((!(env[28]! != 0)) || (!(env[49]! != 0)) || (env[50]! != 0)) && ((!(env[31]! != 0)) || (!(env[51]! != 0)) || (env[52]! != 0)) && ((!(env[34]! != 0)) || (!(env[53]! != 0)) || (env[54]! != 0))))
private def ChiselLockUntilReleaseRrArbiterCL_body4_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x178 := 0
  let x179 := 0
  let x180 := (if ((reads[7]! != 0) && (reads[0]! != 0) && ((!(reads[5]! != 0)) || ((reads[6]! % 4294967296) == ((x179 / 1) % 4294967296)))) then (Nat.lor (Nat.land x178 (18446744073709551615 - (if x179 >= 64 then 0 else (1 * 2 ^ x179) % 18446744073709551616))) (if x179 >= 64 then 0 else (1 * 2 ^ x179) % 18446744073709551616)) else x178)
  let x181 := (if (reads[7]! != 0) then ((x179 + 1) % 18446744073709551616) else x179)
  let x182 := (if ((reads[7]! != 0) && (reads[1]! != 0) && ((!(reads[5]! != 0)) || ((reads[6]! % 4294967296) == ((x181 / 1) % 4294967296)))) then (Nat.lor (Nat.land x180 (18446744073709551615 - (if x181 >= 64 then 0 else (1 * 2 ^ x181) % 18446744073709551616))) (if x181 >= 64 then 0 else (1 * 2 ^ x181) % 18446744073709551616)) else x180)
  let x183 := (if (reads[7]! != 0) then ((x181 + 1) % 18446744073709551616) else x181)
  let x184 := (if ((reads[7]! != 0) && (reads[2]! != 0) && ((!(reads[5]! != 0)) || ((reads[6]! % 4294967296) == ((x183 / 1) % 4294967296)))) then (Nat.lor (Nat.land x182 (18446744073709551615 - (if x183 >= 64 then 0 else (1 * 2 ^ x183) % 18446744073709551616))) (if x183 >= 64 then 0 else (1 * 2 ^ x183) % 18446744073709551616)) else x182)
  let x185 := (if (reads[7]! != 0) then ((x183 + 1) % 18446744073709551616) else x183)
  let x186 := (if ((reads[7]! != 0) && (reads[3]! != 0) && ((!(reads[5]! != 0)) || ((reads[6]! % 4294967296) == ((x185 / 1) % 4294967296)))) then (Nat.lor (Nat.land x184 (18446744073709551615 - (if x185 >= 64 then 0 else (1 * 2 ^ x185) % 18446744073709551616))) (if x185 >= 64 then 0 else (1 * 2 ^ x185) % 18446744073709551616)) else x184)
  let x188 := x186
  let x189 := (reads[4]! % 4294967296)
  let x190 := 0
  let x191 := 0
  let x192 := (if ((reads[7]! != 0) && (!(reads[5]! != 0)) && (((x191 / 1) % 4294967296) > x189) && ((Nat.land (if x191 >= 64 then 0 else x188 / 2 ^ x191) 1) == 1)) then (Nat.lor (Nat.land x190 (18446744073709551615 - (if x191 >= 64 then 0 else (1 * 2 ^ x191) % 18446744073709551616))) (if x191 >= 64 then 0 else (1 * 2 ^ x191) % 18446744073709551616)) else x190)
  let x193 := (if ((reads[7]! != 0) && (!(reads[5]! != 0))) then ((x191 + 1) % 18446744073709551616) else x191)
  let x194 := (if ((reads[7]! != 0) && (!(reads[5]! != 0)) && (((x193 / 1) % 4294967296) > x189) && ((Nat.land (if x193 >= 64 then 0 else x188 / 2 ^ x193) 1) == 1)) then (Nat.lor (Nat.land x192 (18446744073709551615 - (if x193 >= 64 then 0 else (1 * 2 ^ x193) % 18446744073709551616))) (if x193 >= 64 then 0 else (1 * 2 ^ x193) % 18446744073709551616)) else x192)
  let x195 := (if ((reads[7]! != 0) && (!(reads[5]! != 0))) then ((x193 + 1) % 18446744073709551616) else x193)
  let x196 := (if ((reads[7]! != 0) && (!(reads[5]! != 0)) && (((x195 / 1) % 4294967296) > x189) && ((Nat.land (if x195 >= 64 then 0 else x188 / 2 ^ x195) 1) == 1)) then (Nat.lor (Nat.land x194 (18446744073709551615 - (if x195 >= 64 then 0 else (1 * 2 ^ x195) % 18446744073709551616))) (if x195 >= 64 then 0 else (1 * 2 ^ x195) % 18446744073709551616)) else x194)
  let x197 := (if ((reads[7]! != 0) && (!(reads[5]! != 0))) then ((x195 + 1) % 18446744073709551616) else x195)
  let x198 := (if ((reads[7]! != 0) && (!(reads[5]! != 0)) && (((x197 / 1) % 4294967296) > x189) && ((Nat.land (if x197 >= 64 then 0 else x188 / 2 ^ x197) 1) == 1)) then (Nat.lor (Nat.land x196 (18446744073709551615 - (if x197 >= 64 then 0 else (1 * 2 ^ x197) % 18446744073709551616))) (if x197 >= 64 then 0 else (1 * 2 ^ x197) % 18446744073709551616)) else x196)
  let x200 := x198
  let x201 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x202 := false
  let x203 := 0
  let x109 := (Nat.land (if x203 >= 64 then 0 else x200 / 2 ^ x203) 1)
  let x110 := (x109 == 1)
  let x111 := ((reads[7]! != 0) && (!(reads[5]! != 0)) && (!(x198 == 0)) && x110 && (!x202))
  let x207 := (if x111 then ((x203 / 1) % 4294967296) else x201)
  let x208 := (if x111 then true else x202)
  let x115 := ((reads[7]! != 0) && (!(reads[5]! != 0)) && (!(x198 == 0)))
  let x210 := (if x115 then ((x203 + 1) % 18446744073709551616) else x203)
  let x116 := (Nat.land (if x210 >= 64 then 0 else x200 / 2 ^ x210) 1)
  let x117 := (x116 == 1)
  let x121 := ((reads[7]! != 0) && (!(reads[5]! != 0)) && (!(x198 == 0)) && x117 && (!x208))
  let x214 := (if x121 then ((x210 / 1) % 4294967296) else x207)
  let x215 := (if x121 then true else x208)
  let x216 := (if x115 then ((x210 + 1) % 18446744073709551616) else x210)
  let x122 := (Nat.land (if x216 >= 64 then 0 else x200 / 2 ^ x216) 1)
  let x123 := (x122 == 1)
  let x127 := ((reads[7]! != 0) && (!(reads[5]! != 0)) && (!(x198 == 0)) && x123 && (!x215))
  let x220 := (if x127 then ((x216 / 1) % 4294967296) else x214)
  let x221 := (if x127 then true else x215)
  let x222 := (if x115 then ((x216 + 1) % 18446744073709551616) else x216)
  let x226 := (if ((reads[7]! != 0) && (!(reads[5]! != 0)) && (!(x198 == 0)) && ((Nat.land (if x222 >= 64 then 0 else x200 / 2 ^ x222) 1) == 1) && (!x221)) then ((x222 / 1) % 4294967296) else x220)
  let x229 := x188
  let x230 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x231 := false
  let x232 := 0
  env |>.push x178 |>.push x179 |>.push x180 |>.push x181 |>.push x182 |>.push x183 |>.push x184 |>.push x185 |>.push x186 |>.push x188 |>.push x189 |>.push x190 |>.push x191 |>.push x192 |>.push x193 |>.push x194 |>.push x195 |>.push x196 |>.push x197 |>.push x198 |>.push x200 |>.push x201 |>.push (if x202 then 1 else 0) |>.push x203 |>.push x109 |>.push (if x110 then 1 else 0) |>.push (if x111 then 1 else 0) |>.push x207 |>.push (if x208 then 1 else 0) |>.push (if x115 then 1 else 0) |>.push x210 |>.push x116 |>.push (if x117 then 1 else 0) |>.push (if x121 then 1 else 0) |>.push x214 |>.push (if x215 then 1 else 0) |>.push x216 |>.push x122 |>.push (if x123 then 1 else 0) |>.push (if x127 then 1 else 0) |>.push x220 |>.push (if x221 then 1 else 0) |>.push x222 |>.push x226 |>.push x229 |>.push x230 |>.push (if x231 then 1 else 0) |>.push x232
private def ChiselLockUntilReleaseRrArbiterCL_body4_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x128 := (!(!((env[19]! % 18446744073709551616) == 0)))
  let x129 := (Nat.land (if (env[47]! % 18446744073709551616) >= 64 then 0 else (env[44]! % 18446744073709551616) / 2 ^ (env[47]! % 18446744073709551616)) 1)
  let x137 := (x129 == 1)
  let x138 := ((reads[7]! != 0) && (!(reads[5]! != 0)) && x128 && x137 && (!(env[46]! != 0)))
  let x237 := (if x138 then (((env[47]! % 18446744073709551616) / 1) % 4294967296) else (env[45]! % 4294967296))
  let x238 := (if x138 then true else (env[46]! != 0))
  let x139 := ((reads[7]! != 0) && (!(reads[5]! != 0)) && x128)
  let x240 := (if x139 then (((env[47]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[47]! % 18446744073709551616))
  let x140 := (Nat.land (if x240 >= 64 then 0 else (env[44]! % 18446744073709551616) / 2 ^ x240) 1)
  let x144 := (x140 == 1)
  let x145 := ((reads[7]! != 0) && (!(reads[5]! != 0)) && x128 && x144 && (!x238))
  let x244 := (if x145 then ((x240 / 1) % 4294967296) else x237)
  let x245 := (if x145 then true else x238)
  let x246 := (if x139 then ((x240 + 1) % 18446744073709551616) else x240)
  let x146 := (Nat.land (if x246 >= 64 then 0 else (env[44]! % 18446744073709551616) / 2 ^ x246) 1)
  let x150 := (x146 == 1)
  let x151 := ((reads[7]! != 0) && (!(reads[5]! != 0)) && x128 && x150 && (!x245))
  let x250 := (if x151 then ((x246 / 1) % 4294967296) else x244)
  let x251 := (if x151 then true else x245)
  let x252 := (if x139 then ((x246 + 1) % 18446744073709551616) else x246)
  let x256 := (if ((reads[7]! != 0) && (!(reads[5]! != 0)) && x128 && ((Nat.land (if x252 >= 64 then 0 else (env[44]! % 18446744073709551616) / 2 ^ x252) 1) == 1) && (!x251)) then ((x252 / 1) % 4294967296) else x250)
  env |>.push (if x128 then 1 else 0) |>.push x129 |>.push (if x137 then 1 else 0) |>.push (if x138 then 1 else 0) |>.push x237 |>.push (if x238 then 1 else 0) |>.push (if x139 then 1 else 0) |>.push x240 |>.push x140 |>.push (if x144 then 1 else 0) |>.push (if x145 then 1 else 0) |>.push x244 |>.push (if x245 then 1 else 0) |>.push x246 |>.push x146 |>.push (if x150 then 1 else 0) |>.push (if x151 then 1 else 0) |>.push x250 |>.push (if x251 then 1 else 0) |>.push x252 |>.push x256
private def ChiselLockUntilReleaseRrArbiterCL_body6_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x259 := 0
  let x260 := 0
  let x261 := (if ((reads[11]! != 0) && (reads[0]! != 0) && ((!(reads[9]! != 0)) || ((reads[10]! % 4294967296) == ((x260 / 1) % 4294967296)))) then (Nat.lor (Nat.land x259 (18446744073709551615 - (if x260 >= 64 then 0 else (1 * 2 ^ x260) % 18446744073709551616))) (if x260 >= 64 then 0 else (1 * 2 ^ x260) % 18446744073709551616)) else x259)
  let x262 := (if (reads[11]! != 0) then ((x260 + 1) % 18446744073709551616) else x260)
  let x263 := (if ((reads[11]! != 0) && (reads[2]! != 0) && ((!(reads[9]! != 0)) || ((reads[10]! % 4294967296) == ((x262 / 1) % 4294967296)))) then (Nat.lor (Nat.land x261 (18446744073709551615 - (if x262 >= 64 then 0 else (1 * 2 ^ x262) % 18446744073709551616))) (if x262 >= 64 then 0 else (1 * 2 ^ x262) % 18446744073709551616)) else x261)
  let x264 := (if (reads[11]! != 0) then ((x262 + 1) % 18446744073709551616) else x262)
  let x265 := (if ((reads[11]! != 0) && (reads[4]! != 0) && ((!(reads[9]! != 0)) || ((reads[10]! % 4294967296) == ((x264 / 1) % 4294967296)))) then (Nat.lor (Nat.land x263 (18446744073709551615 - (if x264 >= 64 then 0 else (1 * 2 ^ x264) % 18446744073709551616))) (if x264 >= 64 then 0 else (1 * 2 ^ x264) % 18446744073709551616)) else x263)
  let x266 := (if (reads[11]! != 0) then ((x264 + 1) % 18446744073709551616) else x264)
  let x267 := (if ((reads[11]! != 0) && (reads[6]! != 0) && ((!(reads[9]! != 0)) || ((reads[10]! % 4294967296) == ((x266 / 1) % 4294967296)))) then (Nat.lor (Nat.land x265 (18446744073709551615 - (if x266 >= 64 then 0 else (1 * 2 ^ x266) % 18446744073709551616))) (if x266 >= 64 then 0 else (1 * 2 ^ x266) % 18446744073709551616)) else x265)
  let x269 := x267
  let x270 := (reads[8]! % 4294967296)
  let x271 := 0
  let x272 := 0
  let x273 := (if ((reads[11]! != 0) && (((x272 / 1) % 4294967296) > x270) && ((Nat.land (if x272 >= 64 then 0 else x269 / 2 ^ x272) 1) == 1)) then (Nat.lor (Nat.land x271 (18446744073709551615 - (if x272 >= 64 then 0 else (1 * 2 ^ x272) % 18446744073709551616))) (if x272 >= 64 then 0 else (1 * 2 ^ x272) % 18446744073709551616)) else x271)
  let x274 := (if (reads[11]! != 0) then ((x272 + 1) % 18446744073709551616) else x272)
  let x275 := (if ((reads[11]! != 0) && (((x274 / 1) % 4294967296) > x270) && ((Nat.land (if x274 >= 64 then 0 else x269 / 2 ^ x274) 1) == 1)) then (Nat.lor (Nat.land x273 (18446744073709551615 - (if x274 >= 64 then 0 else (1 * 2 ^ x274) % 18446744073709551616))) (if x274 >= 64 then 0 else (1 * 2 ^ x274) % 18446744073709551616)) else x273)
  let x276 := (if (reads[11]! != 0) then ((x274 + 1) % 18446744073709551616) else x274)
  let x277 := (if ((reads[11]! != 0) && (((x276 / 1) % 4294967296) > x270) && ((Nat.land (if x276 >= 64 then 0 else x269 / 2 ^ x276) 1) == 1)) then (Nat.lor (Nat.land x275 (18446744073709551615 - (if x276 >= 64 then 0 else (1 * 2 ^ x276) % 18446744073709551616))) (if x276 >= 64 then 0 else (1 * 2 ^ x276) % 18446744073709551616)) else x275)
  let x278 := (if (reads[11]! != 0) then ((x276 + 1) % 18446744073709551616) else x276)
  let x279 := (if ((reads[11]! != 0) && (((x278 / 1) % 4294967296) > x270) && ((Nat.land (if x278 >= 64 then 0 else x269 / 2 ^ x278) 1) == 1)) then (Nat.lor (Nat.land x277 (18446744073709551615 - (if x278 >= 64 then 0 else (1 * 2 ^ x278) % 18446744073709551616))) (if x278 >= 64 then 0 else (1 * 2 ^ x278) % 18446744073709551616)) else x277)
  let x281 := x279
  let x282 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x283 := false
  let x284 := 0
  let x109 := (Nat.land (if x284 >= 64 then 0 else x281 / 2 ^ x284) 1)
  let x110 := (x109 == 1)
  let x111 := ((reads[11]! != 0) && (!(x279 == 0)) && x110 && (!x283))
  let x288 := (if x111 then ((x284 / 1) % 4294967296) else x282)
  let x289 := (if x111 then true else x283)
  let x115 := ((reads[11]! != 0) && (!(x279 == 0)))
  let x291 := (if x115 then ((x284 + 1) % 18446744073709551616) else x284)
  let x116 := (Nat.land (if x291 >= 64 then 0 else x281 / 2 ^ x291) 1)
  let x117 := (x116 == 1)
  let x121 := ((reads[11]! != 0) && (!(x279 == 0)) && x117 && (!x289))
  let x295 := (if x121 then ((x291 / 1) % 4294967296) else x288)
  let x296 := (if x121 then true else x289)
  let x297 := (if x115 then ((x291 + 1) % 18446744073709551616) else x291)
  let x122 := (Nat.land (if x297 >= 64 then 0 else x281 / 2 ^ x297) 1)
  let x123 := (x122 == 1)
  let x127 := ((reads[11]! != 0) && (!(x279 == 0)) && x123 && (!x296))
  let x301 := (if x127 then ((x297 / 1) % 4294967296) else x295)
  let x302 := (if x127 then true else x296)
  let x303 := (if x115 then ((x297 + 1) % 18446744073709551616) else x297)
  let x128 := (Nat.land (if x303 >= 64 then 0 else x281 / 2 ^ x303) 1)
  let x129 := (x128 == 1)
  let x137 := ((reads[11]! != 0) && (!(x279 == 0)) && x129 && (!x302))
  let x307 := (if x137 then ((x303 / 1) % 4294967296) else x301)
  let x308 := (if x137 then true else x302)
  env |>.push x259 |>.push x260 |>.push x261 |>.push x262 |>.push x263 |>.push x264 |>.push x265 |>.push x266 |>.push x267 |>.push x269 |>.push x270 |>.push x271 |>.push x272 |>.push x273 |>.push x274 |>.push x275 |>.push x276 |>.push x277 |>.push x278 |>.push x279 |>.push x281 |>.push x282 |>.push (if x283 then 1 else 0) |>.push x284 |>.push x109 |>.push (if x110 then 1 else 0) |>.push (if x111 then 1 else 0) |>.push x288 |>.push (if x289 then 1 else 0) |>.push (if x115 then 1 else 0) |>.push x291 |>.push x116 |>.push (if x117 then 1 else 0) |>.push (if x121 then 1 else 0) |>.push x295 |>.push (if x296 then 1 else 0) |>.push x297 |>.push x122 |>.push (if x123 then 1 else 0) |>.push (if x127 then 1 else 0) |>.push x301 |>.push (if x302 then 1 else 0) |>.push x303 |>.push x128 |>.push (if x129 then 1 else 0) |>.push (if x137 then 1 else 0) |>.push x307 |>.push (if x308 then 1 else 0)
private def ChiselLockUntilReleaseRrArbiterCL_body6_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x310 := (env[9]! % 18446744073709551616)
  let x311 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x312 := false
  let x313 := 0
  let x138 := (!(!((env[19]! % 18446744073709551616) == 0)))
  let x139 := (Nat.land (if x313 >= 64 then 0 else x310 / 2 ^ x313) 1)
  let x140 := (x139 == 1)
  let x144 := ((reads[11]! != 0) && x138 && x140 && (!x312))
  let x318 := (if x144 then ((x313 / 1) % 4294967296) else x311)
  let x319 := (if x144 then true else x312)
  let x145 := ((reads[11]! != 0) && x138)
  let x321 := (if x145 then ((x313 + 1) % 18446744073709551616) else x313)
  let x146 := (Nat.land (if x321 >= 64 then 0 else x310 / 2 ^ x321) 1)
  let x150 := (x146 == 1)
  let x151 := ((reads[11]! != 0) && x138 && x150 && (!x319))
  let x325 := (if x151 then ((x321 / 1) % 4294967296) else x318)
  let x326 := (if x151 then true else x319)
  let x327 := (if x145 then ((x321 + 1) % 18446744073709551616) else x321)
  let x152 := (Nat.land (if x327 >= 64 then 0 else x310 / 2 ^ x327) 1)
  let x156 := (x152 == 1)
  let x157 := ((reads[11]! != 0) && x138 && x156 && (!x326))
  let x331 := (if x157 then ((x327 / 1) % 4294967296) else x325)
  let x332 := (if x157 then true else x326)
  let x333 := (if x145 then ((x327 + 1) % 18446744073709551616) else x327)
  let x158 := (Nat.land (if x333 >= 64 then 0 else x310 / 2 ^ x333) 1)
  let x204 := (x158 == 1)
  let x205 := ((reads[11]! != 0) && x138 && x204 && (!x332))
  let x337 := (if x205 then ((x333 / 1) % 4294967296) else x331)
  let x338 := (if x205 then true else x332)
  let x340 := (if (!((env[19]! % 18446744073709551616) == 0)) then (env[46]! % 4294967296) else x337)
  let x341 := (if (!((env[19]! % 18446744073709551616) == 0)) then (env[47]! != 0) else x338)
  env |>.push x310 |>.push x311 |>.push (if x312 then 1 else 0) |>.push x313 |>.push (if x138 then 1 else 0) |>.push x139 |>.push (if x140 then 1 else 0) |>.push (if x144 then 1 else 0) |>.push x318 |>.push (if x319 then 1 else 0) |>.push (if x145 then 1 else 0) |>.push x321 |>.push x146 |>.push (if x150 then 1 else 0) |>.push (if x151 then 1 else 0) |>.push x325 |>.push (if x326 then 1 else 0) |>.push x327 |>.push x152 |>.push (if x156 then 1 else 0) |>.push (if x157 then 1 else 0) |>.push x331 |>.push (if x332 then 1 else 0) |>.push x333 |>.push x158 |>.push (if x204 then 1 else 0) |>.push (if x205 then 1 else 0) |>.push x337 |>.push (if x338 then 1 else 0) |>.push x340 |>.push (if x341 then 1 else 0)
private def ChiselLockUntilReleaseRrArbiterCL_body7_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x83 := 0
  let x84 := 0
  let x85 := (if ((reads[0]! != 0) && ((!(reads[15]! != 0)) || ((reads[18]! % 4294967296) == ((x84 / 1) % 4294967296)))) then (Nat.lor (Nat.land x83 (18446744073709551615 - (if x84 >= 64 then 0 else (1 * 2 ^ x84) % 18446744073709551616))) (if x84 >= 64 then 0 else (1 * 2 ^ x84) % 18446744073709551616)) else x83)
  let x86 := ((x84 + 1) % 18446744073709551616)
  let x87 := (if ((reads[3]! != 0) && ((!(reads[15]! != 0)) || ((reads[18]! % 4294967296) == ((x86 / 1) % 4294967296)))) then (Nat.lor (Nat.land x85 (18446744073709551615 - (if x86 >= 64 then 0 else (1 * 2 ^ x86) % 18446744073709551616))) (if x86 >= 64 then 0 else (1 * 2 ^ x86) % 18446744073709551616)) else x85)
  let x88 := ((x86 + 1) % 18446744073709551616)
  let x89 := (if ((reads[6]! != 0) && ((!(reads[15]! != 0)) || ((reads[18]! % 4294967296) == ((x88 / 1) % 4294967296)))) then (Nat.lor (Nat.land x87 (18446744073709551615 - (if x88 >= 64 then 0 else (1 * 2 ^ x88) % 18446744073709551616))) (if x88 >= 64 then 0 else (1 * 2 ^ x88) % 18446744073709551616)) else x87)
  let x90 := ((x88 + 1) % 18446744073709551616)
  let x91 := (if ((reads[9]! != 0) && ((!(reads[15]! != 0)) || ((reads[18]! % 4294967296) == ((x90 / 1) % 4294967296)))) then (Nat.lor (Nat.land x89 (18446744073709551615 - (if x90 >= 64 then 0 else (1 * 2 ^ x90) % 18446744073709551616))) (if x90 >= 64 then 0 else (1 * 2 ^ x90) % 18446744073709551616)) else x89)
  let x93 := x91
  let x94 := (reads[12]! % 4294967296)
  let x95 := 0
  let x96 := 0
  let x97 := (if ((((x96 / 1) % 4294967296) > x94) && ((Nat.land (if x96 >= 64 then 0 else x93 / 2 ^ x96) 1) == 1)) then (Nat.lor (Nat.land x95 (18446744073709551615 - (if x96 >= 64 then 0 else (1 * 2 ^ x96) % 18446744073709551616))) (if x96 >= 64 then 0 else (1 * 2 ^ x96) % 18446744073709551616)) else x95)
  let x98 := ((x96 + 1) % 18446744073709551616)
  let x99 := (if ((((x98 / 1) % 4294967296) > x94) && ((Nat.land (if x98 >= 64 then 0 else x93 / 2 ^ x98) 1) == 1)) then (Nat.lor (Nat.land x97 (18446744073709551615 - (if x98 >= 64 then 0 else (1 * 2 ^ x98) % 18446744073709551616))) (if x98 >= 64 then 0 else (1 * 2 ^ x98) % 18446744073709551616)) else x97)
  let x100 := ((x98 + 1) % 18446744073709551616)
  let x101 := (if ((((x100 / 1) % 4294967296) > x94) && ((Nat.land (if x100 >= 64 then 0 else x93 / 2 ^ x100) 1) == 1)) then (Nat.lor (Nat.land x99 (18446744073709551615 - (if x100 >= 64 then 0 else (1 * 2 ^ x100) % 18446744073709551616))) (if x100 >= 64 then 0 else (1 * 2 ^ x100) % 18446744073709551616)) else x99)
  let x102 := ((x100 + 1) % 18446744073709551616)
  let x103 := (if ((((x102 / 1) % 4294967296) > x94) && ((Nat.land (if x102 >= 64 then 0 else x93 / 2 ^ x102) 1) == 1)) then (Nat.lor (Nat.land x101 (18446744073709551615 - (if x102 >= 64 then 0 else (1 * 2 ^ x102) % 18446744073709551616))) (if x102 >= 64 then 0 else (1 * 2 ^ x102) % 18446744073709551616)) else x101)
  let x105 := x103
  let x106 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x107 := false
  let x108 := 0
  let x109 := (Nat.land (if x108 >= 64 then 0 else x105 / 2 ^ x108) 1)
  let x110 := (x109 == 1)
  let x111 := ((!(x103 == 0)) && x110 && (!x107))
  let x112 := (if x111 then ((x108 / 1) % 4294967296) else x106)
  let x113 := (if x111 then true else x107)
  let x114 := (if (!(x103 == 0)) then ((x108 + 1) % 18446744073709551616) else x108)
  let x115 := (Nat.land (if x114 >= 64 then 0 else x105 / 2 ^ x114) 1)
  let x116 := (x115 == 1)
  let x117 := ((!(x103 == 0)) && x116 && (!x113))
  let x118 := (if x117 then ((x114 / 1) % 4294967296) else x112)
  let x119 := (if x117 then true else x113)
  let x120 := (if (!(x103 == 0)) then ((x114 + 1) % 18446744073709551616) else x114)
  let x121 := (Nat.land (if x120 >= 64 then 0 else x105 / 2 ^ x120) 1)
  let x122 := (x121 == 1)
  let x123 := ((!(x103 == 0)) && x122 && (!x119))
  let x124 := (if x123 then ((x120 / 1) % 4294967296) else x118)
  let x125 := (if x123 then true else x119)
  let x126 := (if (!(x103 == 0)) then ((x120 + 1) % 18446744073709551616) else x120)
  let x127 := (Nat.land (if x126 >= 64 then 0 else x105 / 2 ^ x126) 1)
  let x128 := (x127 == 1)
  let x129 := ((!(x103 == 0)) && x128 && (!x125))
  let x130 := (if x129 then ((x126 / 1) % 4294967296) else x124)
  let x131 := (if x129 then true else x125)
  let x133 := x93
  env |>.push x83 |>.push x84 |>.push x85 |>.push x86 |>.push x87 |>.push x88 |>.push x89 |>.push x90 |>.push x91 |>.push x93 |>.push x94 |>.push x95 |>.push x96 |>.push x97 |>.push x98 |>.push x99 |>.push x100 |>.push x101 |>.push x102 |>.push x103 |>.push x105 |>.push x106 |>.push (if x107 then 1 else 0) |>.push x108 |>.push x109 |>.push (if x110 then 1 else 0) |>.push (if x111 then 1 else 0) |>.push x112 |>.push (if x113 then 1 else 0) |>.push x114 |>.push x115 |>.push (if x116 then 1 else 0) |>.push (if x117 then 1 else 0) |>.push x118 |>.push (if x119 then 1 else 0) |>.push x120 |>.push x121 |>.push (if x122 then 1 else 0) |>.push (if x123 then 1 else 0) |>.push x124 |>.push (if x125 then 1 else 0) |>.push x126 |>.push x127 |>.push (if x128 then 1 else 0) |>.push (if x129 then 1 else 0) |>.push x130 |>.push (if x131 then 1 else 0) |>.push x133
private def ChiselLockUntilReleaseRrArbiterCL_body7_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x134 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x135 := false
  let x136 := 0
  let x137 := (Nat.land (if x136 >= 64 then 0 else (env[47]! % 18446744073709551616) / 2 ^ x136) 1)
  let x138 := (!(!((env[19]! % 18446744073709551616) == 0)))
  let x139 := (x137 == 1)
  let x140 := (x138 && x139 && (!x135))
  let x141 := (if x140 then ((x136 / 1) % 4294967296) else x134)
  let x142 := (if x140 then true else x135)
  let x143 := (if x138 then ((x136 + 1) % 18446744073709551616) else x136)
  let x144 := (Nat.land (if x143 >= 64 then 0 else (env[47]! % 18446744073709551616) / 2 ^ x143) 1)
  let x145 := (x144 == 1)
  let x146 := (x138 && x145 && (!x142))
  let x147 := (if x146 then ((x143 / 1) % 4294967296) else x141)
  let x148 := (if x146 then true else x142)
  let x149 := (if x138 then ((x143 + 1) % 18446744073709551616) else x143)
  let x150 := (Nat.land (if x149 >= 64 then 0 else (env[47]! % 18446744073709551616) / 2 ^ x149) 1)
  let x151 := (x150 == 1)
  let x152 := (x138 && x151 && (!x148))
  let x153 := (if x152 then ((x149 / 1) % 4294967296) else x147)
  let x154 := (if x152 then true else x148)
  let x155 := (if x138 then ((x149 + 1) % 18446744073709551616) else x149)
  let x156 := (Nat.land (if x155 >= 64 then 0 else (env[47]! % 18446744073709551616) / 2 ^ x155) 1)
  let x157 := (x156 == 1)
  let x158 := (x138 && x157 && (!x154))
  let x159 := (if x158 then ((x155 / 1) % 4294967296) else x153)
  let x160 := (if x158 then true else x154)
  let x162 := (if (!((env[19]! % 18446744073709551616) == 0)) then (env[45]! % 4294967296) else x159)
  let x163 := (if (!((env[19]! % 18446744073709551616) == 0)) then (env[46]! != 0) else x160)
  let x165 := (if (x162 == 0) then (reads[2]! != 0) else (if (x162 == 1) then (reads[5]! != 0) else (if (x162 == 2) then (reads[8]! != 0) else (reads[11]! != 0))))
  let x168 := (if (x163 && (reads[21]! != 0) && (x162 == 0)) then true else (reads[1]! != 0))
  let x169 := (if (x163 && (reads[21]! != 0) && (x162 == 1)) then true else (reads[4]! != 0))
  let x170 := (if (x163 && (reads[21]! != 0) && (x162 == 2)) then true else (reads[7]! != 0))
  let x171 := (if (x163 && (reads[21]! != 0) && (x162 == 3)) then true else (reads[10]! != 0))
  let x172 := (if (x163 && (reads[21]! != 0)) then x162 else (reads[14]! % 4294967296))
  let x173 := (if (x163 && (reads[21]! != 0)) then true else (reads[13]! != 0))
  let x174 := (if (x163 && (reads[21]! != 0)) then (!x165) else (reads[17]! != 0))
  let x175 := (if (x163 && (reads[21]! != 0)) then true else (reads[16]! != 0))
  let x176 := (if (x163 && (reads[21]! != 0)) then x162 else (reads[20]! % 4294967296))
  let x177 := (if (x163 && (reads[21]! != 0)) then true else (reads[19]! != 0))
  env |>.push x134 |>.push (if x135 then 1 else 0) |>.push x136 |>.push x137 |>.push (if x138 then 1 else 0) |>.push (if x139 then 1 else 0) |>.push (if x140 then 1 else 0) |>.push x141 |>.push (if x142 then 1 else 0) |>.push x143 |>.push x144 |>.push (if x145 then 1 else 0) |>.push (if x146 then 1 else 0) |>.push x147 |>.push (if x148 then 1 else 0) |>.push x149 |>.push x150 |>.push (if x151 then 1 else 0) |>.push (if x152 then 1 else 0) |>.push x153 |>.push (if x154 then 1 else 0) |>.push x155 |>.push x156 |>.push (if x157 then 1 else 0) |>.push (if x158 then 1 else 0) |>.push x159 |>.push (if x160 then 1 else 0) |>.push x162 |>.push (if x163 then 1 else 0) |>.push (if x165 then 1 else 0) |>.push (if x168 then 1 else 0) |>.push (if x169 then 1 else 0) |>.push (if x170 then 1 else 0) |>.push (if x171 then 1 else 0) |>.push x172 |>.push (if x173 then 1 else 0) |>.push (if x174 then 1 else 0) |>.push (if x175 then 1 else 0) |>.push x176 |>.push (if x177 then 1 else 0)
def ChiselLockUntilReleaseRrArbiterCL_commitBody : ActionBody where
  name := "ChiselLockUntilReleaseRrArbiterCL.commit"
  reads := [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24]
  writes := [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 19, 20, 22, 23]
  runReads := (fun reads =>
    let x41 := (if (reads[9]! != 0) then (reads[10]! % 4294967296) else (reads[8]! % 4294967296))
    let x42 := false
    let x43 := (if (reads[12]! != 0) then (reads[13]! != 0) else (reads[11]! != 0))
    let x44 := false
    let x45 := (if (reads[15]! != 0) then (reads[16]! % 4294967296) else (reads[14]! % 4294967296))
    let x46 := false
    let x47 := (if (reads[1]! != 0) then false else (reads[0]! != 0))
    let x48 := (if (reads[1]! != 0) then false else (reads[1]! != 0))
    let x49 := (if (reads[3]! != 0) then false else (reads[2]! != 0))
    let x50 := (if (reads[3]! != 0) then false else (reads[3]! != 0))
    let x51 := (if (reads[5]! != 0) then false else (reads[4]! != 0))
    let x52 := (if (reads[5]! != 0) then false else (reads[5]! != 0))
    let x53 := (if (reads[7]! != 0) then false else (reads[6]! != 0))
    let x54 := (if (reads[7]! != 0) then false else (reads[7]! != 0))
    [(if x47 then 1 else 0), (if x48 then 1 else 0), (if x49 then 1 else 0), (if x50 then 1 else 0), (if x51 then 1 else 0), (if x52 then 1 else 0), (if x53 then 1 else 0), (if x54 then 1 else 0), x41, (if x42 then 1 else 0), (if x43 then 1 else 0), (if x44 then 1 else 0), x45, (if x46 then 1 else 0)])
def ChiselLockUntilReleaseRrArbiterCL_actionBodies : List ActionBody := [
  { name := "testbench(ChiselLockUntilReleaseRrArbiterCL.recv[0])",
    reads := [0, 1, 2, 3, 25, 26, 27],
    writes := [0, 1, 2, 3],
    runReads := (fun reads =>
    let x56 := (reads[5]! % 18446744073709551616)
    let x57 := (reads[6]! != 0)
    let x58 := (if (reads[4]! != 0) then true else (reads[0]! != 0))
    let x59 := (if (reads[4]! != 0) then false else (reads[1]! != 0))
    let x60 := (if (reads[4]! != 0) then x56 else (reads[2]! % 18446744073709551616))
    let x61 := (if (reads[4]! != 0) then x57 else (reads[3]! != 0))
    [(if x58 then 1 else 0), (if x59 then 1 else 0), x60, (if x61 then 1 else 0)]) },
  { name := "testbench(ChiselLockUntilReleaseRrArbiterCL.recv[1])",
    reads := [4, 5, 6, 7, 28, 29, 30],
    writes := [4, 5, 6, 7],
    runReads := (fun reads =>
    let x63 := (reads[5]! % 18446744073709551616)
    let x64 := (reads[6]! != 0)
    let x65 := (if (reads[4]! != 0) then true else (reads[0]! != 0))
    let x66 := (if (reads[4]! != 0) then false else (reads[1]! != 0))
    let x67 := (if (reads[4]! != 0) then x63 else (reads[2]! % 18446744073709551616))
    let x68 := (if (reads[4]! != 0) then x64 else (reads[3]! != 0))
    [(if x65 then 1 else 0), (if x66 then 1 else 0), x67, (if x68 then 1 else 0)]) },
  { name := "testbench(ChiselLockUntilReleaseRrArbiterCL.recv[2])",
    reads := [8, 9, 10, 11, 31, 32, 33],
    writes := [8, 9, 10, 11],
    runReads := (fun reads =>
    let x70 := (reads[5]! % 18446744073709551616)
    let x71 := (reads[6]! != 0)
    let x72 := (if (reads[4]! != 0) then true else (reads[0]! != 0))
    let x73 := (if (reads[4]! != 0) then false else (reads[1]! != 0))
    let x74 := (if (reads[4]! != 0) then x70 else (reads[2]! % 18446744073709551616))
    let x75 := (if (reads[4]! != 0) then x71 else (reads[3]! != 0))
    [(if x72 then 1 else 0), (if x73 then 1 else 0), x74, (if x75 then 1 else 0)]) },
  { name := "testbench(ChiselLockUntilReleaseRrArbiterCL.recv[3])",
    reads := [12, 13, 14, 15, 34, 35, 36],
    writes := [12, 13, 14, 15],
    runReads := (fun reads =>
    let x77 := (reads[5]! % 18446744073709551616)
    let x78 := (reads[6]! != 0)
    let x79 := (if (reads[4]! != 0) then true else (reads[0]! != 0))
    let x80 := (if (reads[4]! != 0) then false else (reads[1]! != 0))
    let x81 := (if (reads[4]! != 0) then x77 else (reads[2]! % 18446744073709551616))
    let x82 := (if (reads[4]! != 0) then x78 else (reads[3]! != 0))
    [(if x79 then 1 else 0), (if x80 then 1 else 0), x81, (if x82 then 1 else 0)]) },
  { name := "testbench(ChiselLockUntilReleaseRrArbiterCL.chosen)",
    reads := [0, 4, 8, 12, 16, 19, 22, 38],
    writes := [41],
    runReads := (fun reads =>
    let env := ChiselLockUntilReleaseRrArbiterCL_body4_chunk0 reads #[]
    let env := ChiselLockUntilReleaseRrArbiterCL_body4_chunk1 reads env
    [(if (reads[7]! != 0) then (if (reads[5]! != 0) then (reads[6]! % 4294967296) else (if (!((env[19]! % 18446744073709551616) == 0)) then (env[43]! % 4294967296) else (env[68]! % 4294967296))) else 0)]) },
  { name := "testbench(ChiselLockUntilReleaseRrArbiterCL.out_valid)",
    reads := [0, 4, 8, 12, 16, 19, 22, 40],
    writes := [44],
    runReads := (fun reads =>
    let x342 := 0
    let x343 := 0
    let x344 := (if ((reads[7]! != 0) && (reads[0]! != 0) && ((!(reads[5]! != 0)) || ((reads[6]! % 4294967296) == ((x343 / 1) % 4294967296)))) then (Nat.lor (Nat.land x342 (18446744073709551615 - (if x343 >= 64 then 0 else (1 * 2 ^ x343) % 18446744073709551616))) (if x343 >= 64 then 0 else (1 * 2 ^ x343) % 18446744073709551616)) else x342)
    let x345 := (if (reads[7]! != 0) then ((x343 + 1) % 18446744073709551616) else x343)
    let x346 := (if ((reads[7]! != 0) && (reads[1]! != 0) && ((!(reads[5]! != 0)) || ((reads[6]! % 4294967296) == ((x345 / 1) % 4294967296)))) then (Nat.lor (Nat.land x344 (18446744073709551615 - (if x345 >= 64 then 0 else (1 * 2 ^ x345) % 18446744073709551616))) (if x345 >= 64 then 0 else (1 * 2 ^ x345) % 18446744073709551616)) else x344)
    let x347 := (if (reads[7]! != 0) then ((x345 + 1) % 18446744073709551616) else x345)
    let x348 := (if ((reads[7]! != 0) && (reads[2]! != 0) && ((!(reads[5]! != 0)) || ((reads[6]! % 4294967296) == ((x347 / 1) % 4294967296)))) then (Nat.lor (Nat.land x346 (18446744073709551615 - (if x347 >= 64 then 0 else (1 * 2 ^ x347) % 18446744073709551616))) (if x347 >= 64 then 0 else (1 * 2 ^ x347) % 18446744073709551616)) else x346)
    let x349 := (if (reads[7]! != 0) then ((x347 + 1) % 18446744073709551616) else x347)
    let x350 := (if ((reads[7]! != 0) && (reads[3]! != 0) && ((!(reads[5]! != 0)) || ((reads[6]! % 4294967296) == ((x349 / 1) % 4294967296)))) then (Nat.lor (Nat.land x348 (18446744073709551615 - (if x349 >= 64 then 0 else (1 * 2 ^ x349) % 18446744073709551616))) (if x349 >= 64 then 0 else (1 * 2 ^ x349) % 18446744073709551616)) else x348)
    let x352 := x350
    let x353 := (reads[4]! % 4294967296)
    let x354 := 0
    let x355 := 0
    let x356 := (if ((reads[7]! != 0) && (((x355 / 1) % 4294967296) > x353) && ((Nat.land (if x355 >= 64 then 0 else x352 / 2 ^ x355) 1) == 1)) then (Nat.lor (Nat.land x354 (18446744073709551615 - (if x355 >= 64 then 0 else (1 * 2 ^ x355) % 18446744073709551616))) (if x355 >= 64 then 0 else (1 * 2 ^ x355) % 18446744073709551616)) else x354)
    let x357 := (if (reads[7]! != 0) then ((x355 + 1) % 18446744073709551616) else x355)
    let x358 := (if ((reads[7]! != 0) && (((x357 / 1) % 4294967296) > x353) && ((Nat.land (if x357 >= 64 then 0 else x352 / 2 ^ x357) 1) == 1)) then (Nat.lor (Nat.land x356 (18446744073709551615 - (if x357 >= 64 then 0 else (1 * 2 ^ x357) % 18446744073709551616))) (if x357 >= 64 then 0 else (1 * 2 ^ x357) % 18446744073709551616)) else x356)
    let x359 := (if (reads[7]! != 0) then ((x357 + 1) % 18446744073709551616) else x357)
    let x360 := (if ((reads[7]! != 0) && (((x359 / 1) % 4294967296) > x353) && ((Nat.land (if x359 >= 64 then 0 else x352 / 2 ^ x359) 1) == 1)) then (Nat.lor (Nat.land x358 (18446744073709551615 - (if x359 >= 64 then 0 else (1 * 2 ^ x359) % 18446744073709551616))) (if x359 >= 64 then 0 else (1 * 2 ^ x359) % 18446744073709551616)) else x358)
    let x361 := (if (reads[7]! != 0) then ((x359 + 1) % 18446744073709551616) else x359)
    let x362 := (if ((reads[7]! != 0) && (((x361 / 1) % 4294967296) > x353) && ((Nat.land (if x361 >= 64 then 0 else x352 / 2 ^ x361) 1) == 1)) then (Nat.lor (Nat.land x360 (18446744073709551615 - (if x361 >= 64 then 0 else (1 * 2 ^ x361) % 18446744073709551616))) (if x361 >= 64 then 0 else (1 * 2 ^ x361) % 18446744073709551616)) else x360)
    let x364 := x362
    let x366 := false
    let x367 := 0
    let x372 := (if ((reads[7]! != 0) && (!(x362 == 0)) && ((Nat.land (if x367 >= 64 then 0 else x364 / 2 ^ x367) 1) == 1) && (!x366)) then true else x366)
    let x109 := ((reads[7]! != 0) && (!(x362 == 0)))
    let x374 := (if x109 then ((x367 + 1) % 18446744073709551616) else x367)
    let x379 := (if ((reads[7]! != 0) && (!(x362 == 0)) && ((Nat.land (if x374 >= 64 then 0 else x364 / 2 ^ x374) 1) == 1) && (!x372)) then true else x372)
    let x380 := (if x109 then ((x374 + 1) % 18446744073709551616) else x374)
    let x385 := (if ((reads[7]! != 0) && (!(x362 == 0)) && ((Nat.land (if x380 >= 64 then 0 else x364 / 2 ^ x380) 1) == 1) && (!x379)) then true else x379)
    let x386 := (if x109 then ((x380 + 1) % 18446744073709551616) else x380)
    let x391 := (if ((reads[7]! != 0) && (!(x362 == 0)) && ((Nat.land (if x386 >= 64 then 0 else x364 / 2 ^ x386) 1) == 1) && (!x385)) then true else x385)
    let x393 := x352
    let x395 := false
    let x396 := 0
    let x110 := (!(!(x362 == 0)))
    let x402 := (if ((reads[7]! != 0) && x110 && ((Nat.land (if x396 >= 64 then 0 else x393 / 2 ^ x396) 1) == 1) && (!x395)) then true else x395)
    let x111 := ((reads[7]! != 0) && x110)
    let x404 := (if x111 then ((x396 + 1) % 18446744073709551616) else x396)
    let x409 := (if ((reads[7]! != 0) && x110 && ((Nat.land (if x404 >= 64 then 0 else x393 / 2 ^ x404) 1) == 1) && (!x402)) then true else x402)
    let x410 := (if x111 then ((x404 + 1) % 18446744073709551616) else x404)
    let x415 := (if ((reads[7]! != 0) && x110 && ((Nat.land (if x410 >= 64 then 0 else x393 / 2 ^ x410) 1) == 1) && (!x409)) then true else x409)
    let x416 := (if x111 then ((x410 + 1) % 18446744073709551616) else x410)
    let x421 := (if ((reads[7]! != 0) && x110 && ((Nat.land (if x416 >= 64 then 0 else x393 / 2 ^ x416) 1) == 1) && (!x415)) then true else x415)
    [(if (if (reads[7]! != 0) then (if (!(x362 == 0)) then x391 else x421) else false) then 1 else 0)]) },
  { name := "testbench(ChiselLockUntilReleaseRrArbiterCL.out_data)",
    reads := [0, 2, 4, 6, 8, 10, 12, 14, 16, 19, 22, 39],
    writes := [42, 43],
    runReads := (fun reads =>
    let env := ChiselLockUntilReleaseRrArbiterCL_body6_chunk0 reads #[]
    let env := ChiselLockUntilReleaseRrArbiterCL_body6_chunk1 reads env
    [(if (if (reads[11]! != 0) then (if (env[78]! != 0) then true else false) else false) then 1 else 0), (if (reads[11]! != 0) then (if (env[78]! != 0) then (if ((env[77]! % 4294967296) == 0) then (reads[1]! % 18446744073709551616) else (if ((env[77]! % 4294967296) == 1) then (reads[3]! % 18446744073709551616) else (if ((env[77]! % 4294967296) == 2) then (reads[5]! % 18446744073709551616) else (reads[7]! % 18446744073709551616)))) else 0) else 0)]) },
  { name := "ChiselLockUntilReleaseRrArbiterCL.arbitrate",
    reads := [0, 1, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 37],
    writes := [1, 5, 9, 13, 17, 18, 20, 21, 23, 24],
    runReads := (fun reads =>
    let env := ChiselLockUntilReleaseRrArbiterCL_body7_chunk0 reads #[]
    let env := ChiselLockUntilReleaseRrArbiterCL_body7_chunk1 reads env
    [(if (env[78]! != 0) then 1 else 0), (if (env[79]! != 0) then 1 else 0), (if (env[80]! != 0) then 1 else 0), (if (env[81]! != 0) then 1 else 0), (if (env[83]! != 0) then 1 else 0), (env[82]! % 4294967296), (if (env[85]! != 0) then 1 else 0), (if (env[84]! != 0) then 1 else 0), (if (env[87]! != 0) then 1 else 0), (env[86]! % 4294967296)]) },
]
def ChiselLockUntilReleaseRrArbiterCL_summaries : List (String × Summary) :=
  ChiselLockUntilReleaseRrArbiterCL_actionBodies.map fun b => (b.name, b.summary)
def ChiselLockUntilReleaseRrArbiterCL_edgeComplete : Bool :=
  edgeCompleteBool ChiselLockUntilReleaseRrArbiterCL_actionBodies ChiselLockUntilReleaseRrArbiterCL_edges
theorem ChiselLockUntilReleaseRrArbiterCL_edgeComplete_true : ChiselLockUntilReleaseRrArbiterCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem ChiselLockUntilReleaseRrArbiterCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (ChiselLockUntilReleaseRrArbiterCL_actionBodies.map ActionBody.toAction) ChiselLockUntilReleaseRrArbiterCL_edges o₁)
    (h₂ : isLinearExtension (ChiselLockUntilReleaseRrArbiterCL_actionBodies.map ActionBody.toAction) ChiselLockUntilReleaseRrArbiterCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match ChiselLockUntilReleaseRrArbiterCL_commitBody.toAction.run s with | .ok s' => execSchedule (ChiselLockUntilReleaseRrArbiterCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match ChiselLockUntilReleaseRrArbiterCL_commitBody.toAction.run s with | .ok s' => execSchedule (ChiselLockUntilReleaseRrArbiterCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant ChiselLockUntilReleaseRrArbiterCL_commitBody ChiselLockUntilReleaseRrArbiterCL_actionBodies ChiselLockUntilReleaseRrArbiterCL_edges ChiselLockUntilReleaseRrArbiterCL_edgeComplete_true h₁ h₂ s
def comp_ChiselLockUntilReleaseRrArbiterCL : CorpusComp where
  name := "ChiselLockUntilReleaseRrArbiterCL"
  init := ChiselLockUntilReleaseRrArbiterCL_init
  step := ChiselLockUntilReleaseRrArbiterCL_step
  stateNames := ["req[0].valid", "req[0].consumed", "req[0].payload.data", "req[0].payload.release", "req[1].valid", "req[1].consumed", "req[1].payload.data", "req[1].payload.release", "req[2].valid", "req[2].consumed", "req[2].payload.data", "req[2].payload.release", "req[3].valid", "req[3].consumed", "req[3].payload.data", "req[3].payload.release", "last_grant", "last_grant_next.valid", "last_grant_next.value", "locked", "locked_next.valid", "locked_next.value", "locked_grant", "locked_grant_next.valid", "locked_grant_next.value"]
  inputNames := ["recv_0_called", "recv_0_arg0.data", "recv_0_arg0.release", "recv_1_called", "recv_1_arg0.data", "recv_1_arg0.release", "recv_2_called", "recv_2_arg0.data", "recv_2_arg0.release", "recv_3_called", "recv_3_arg0.data", "recv_3_arg0.release", "send_site0_ok", "chosen_called", "out_data_called", "out_valid_called"]
  outputNames := ["chosen_ret", "out_data_ret.is_some", "out_data_ret.value", "out_valid_ret"]
  obligationNames := ["oob", "slot-lifecycle"]
  leaves := ChiselLockUntilReleaseRrArbiterCL_leaves
  summaries := ChiselLockUntilReleaseRrArbiterCL_summaries
  actions := ChiselLockUntilReleaseRrArbiterCL_actions
  edges := ChiselLockUntilReleaseRrArbiterCL_edges
  order := ChiselLockUntilReleaseRrArbiterCL_order
  commitBody := ChiselLockUntilReleaseRrArbiterCL_commitBody
  actionBodies := ChiselLockUntilReleaseRrArbiterCL_actionBodies
  extSize := 45
  scheduleTabled := none

end RatchetFormalLean.Corpus
