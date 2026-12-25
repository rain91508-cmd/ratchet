import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## ChiselLockingRrArbiterCL: state=25 inputs=16 step=274 schedule=["testbench(ChiselLockingRrArbiterCL.recv[0])", "testbench(ChiselLockingRrArbiterCL.recv[1])", "testbench(ChiselLockingRrArbiterCL.recv[2])", "testbench(ChiselLockingRrArbiterCL.recv[3])", "ChiselLockingRrArbiterCL.arbitrate", "testbench(ChiselLockingRrArbiterCL.chosen)", "testbench(ChiselLockingRrArbiterCL.out_data)", "testbench(ChiselLockingRrArbiterCL.out_valid)"] -/
def ChiselLockingRrArbiterCL_leaves : List Leaf := [
  ⟨0, "req[0].valid", .pendingSlot, none⟩,
  ⟨1, "req[0].consumed", .pendingSlot, none⟩,
  ⟨2, "req[0].payload.data", .state, none⟩,
  ⟨3, "req[0].payload.wants_lock", .state, none⟩,
  ⟨4, "req[1].valid", .pendingSlot, none⟩,
  ⟨5, "req[1].consumed", .pendingSlot, none⟩,
  ⟨6, "req[1].payload.data", .state, none⟩,
  ⟨7, "req[1].payload.wants_lock", .state, none⟩,
  ⟨8, "req[2].valid", .pendingSlot, none⟩,
  ⟨9, "req[2].consumed", .pendingSlot, none⟩,
  ⟨10, "req[2].payload.data", .state, none⟩,
  ⟨11, "req[2].payload.wants_lock", .state, none⟩,
  ⟨12, "req[3].valid", .pendingSlot, none⟩,
  ⟨13, "req[3].consumed", .pendingSlot, none⟩,
  ⟨14, "req[3].payload.data", .state, none⟩,
  ⟨15, "req[3].payload.wants_lock", .state, none⟩,
  ⟨16, "last_grant", .state, none⟩,
  ⟨17, "last_grant_next.valid", .pendingSlot, none⟩,
  ⟨18, "last_grant_next.value", .next, none⟩,
  ⟨19, "lock_count", .state, none⟩,
  ⟨20, "lock_count_next.valid", .pendingSlot, none⟩,
  ⟨21, "lock_count_next.value", .next, none⟩,
  ⟨22, "lock_idx", .state, none⟩,
  ⟨23, "lock_idx_next.valid", .pendingSlot, none⟩,
  ⟨24, "lock_idx_next.value", .next, none⟩,
]
def ChiselLockingRrArbiterCL_actions : List String := ["testbench(ChiselLockingRrArbiterCL.recv[0])", "testbench(ChiselLockingRrArbiterCL.recv[1])", "testbench(ChiselLockingRrArbiterCL.recv[2])", "testbench(ChiselLockingRrArbiterCL.recv[3])", "testbench(ChiselLockingRrArbiterCL.chosen)", "testbench(ChiselLockingRrArbiterCL.out_valid)", "testbench(ChiselLockingRrArbiterCL.out_data)", "ChiselLockingRrArbiterCL.arbitrate"]
def ChiselLockingRrArbiterCL_edges : List Edge := [(0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (1, 5), (1, 6), (1, 7), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7)]
def ChiselLockingRrArbiterCL_order : List Nat := [0, 1, 2, 3, 7, 4, 6, 5]
def ChiselLockingRrArbiterCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), 0, (if false then 1 else 0), 0, 0, (if false then 1 else 0), 0, 0, (if false then 1 else 0), 0]
private def ChiselLockingRrArbiterCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def ChiselLockingRrArbiterCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x41 := (if (env[17]! != 0) then (env[18]! % 4294967296) else (env[16]! % 4294967296))
  let x42 := false
  let x43 := (if (env[20]! != 0) then (env[21]! % 4294967296) else (env[19]! % 4294967296))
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
  let x85 := (if x58 then (Nat.lor (Nat.land x83 (18446744073709551615 - (if x84 >= 64 then 0 else (1 * 2 ^ x84) % 18446744073709551616))) (if x84 >= 64 then 0 else (1 * 2 ^ x84) % 18446744073709551616)) else x83)
  let x86 := ((x84 + 1) % 18446744073709551616)
  let x87 := (if x65 then (Nat.lor (Nat.land x85 (18446744073709551615 - (if x86 >= 64 then 0 else (1 * 2 ^ x86) % 18446744073709551616))) (if x86 >= 64 then 0 else (1 * 2 ^ x86) % 18446744073709551616)) else x85)
  let x88 := ((x86 + 1) % 18446744073709551616)
  let x89 := (if x72 then (Nat.lor (Nat.land x87 (18446744073709551615 - (if x88 >= 64 then 0 else (1 * 2 ^ x88) % 18446744073709551616))) (if x88 >= 64 then 0 else (1 * 2 ^ x88) % 18446744073709551616)) else x87)
  let x90 := ((x88 + 1) % 18446744073709551616)
  let x91 := (if x79 then (Nat.lor (Nat.land x89 (18446744073709551615 - (if x90 >= 64 then 0 else (1 * 2 ^ x90) % 18446744073709551616))) (if x90 >= 64 then 0 else (1 * 2 ^ x90) % 18446744073709551616)) else x89)
  let x92 := ((x90 + 1) % 18446744073709551616)
  let x93 := x91
  let x94 := x41
  let x95 := 0
  let x96 := 0
  let x97 := ((2 > 1) && (!(x43 == 0)))
  let x98 := (!x97)
  let x99 := (if (x98 && (((x96 / 1) % 4294967296) > x94) && ((Nat.land (if x96 >= 64 then 0 else x93 / 2 ^ x96) 1) == 1)) then (Nat.lor (Nat.land x95 (18446744073709551615 - (if x96 >= 64 then 0 else (1 * 2 ^ x96) % 18446744073709551616))) (if x96 >= 64 then 0 else (1 * 2 ^ x96) % 18446744073709551616)) else x95)
  let x100 := (if x98 then ((x96 + 1) % 18446744073709551616) else x96)
  let x101 := (if (x98 && (((x100 / 1) % 4294967296) > x94) && ((Nat.land (if x100 >= 64 then 0 else x93 / 2 ^ x100) 1) == 1)) then (Nat.lor (Nat.land x99 (18446744073709551615 - (if x100 >= 64 then 0 else (1 * 2 ^ x100) % 18446744073709551616))) (if x100 >= 64 then 0 else (1 * 2 ^ x100) % 18446744073709551616)) else x99)
  let x102 := (if x98 then ((x100 + 1) % 18446744073709551616) else x100)
  let x103 := (if (x98 && (((x102 / 1) % 4294967296) > x94) && ((Nat.land (if x102 >= 64 then 0 else x93 / 2 ^ x102) 1) == 1)) then (Nat.lor (Nat.land x101 (18446744073709551615 - (if x102 >= 64 then 0 else (1 * 2 ^ x102) % 18446744073709551616))) (if x102 >= 64 then 0 else (1 * 2 ^ x102) % 18446744073709551616)) else x101)
  let x104 := (if x98 then ((x102 + 1) % 18446744073709551616) else x102)
  env |>.push x41 |>.push (if x42 then 1 else 0) |>.push x43 |>.push (if x44 then 1 else 0) |>.push x45 |>.push (if x46 then 1 else 0) |>.push (if x47 then 1 else 0) |>.push (if x48 then 1 else 0) |>.push (if x49 then 1 else 0) |>.push (if x50 then 1 else 0) |>.push (if x51 then 1 else 0) |>.push (if x52 then 1 else 0) |>.push (if x53 then 1 else 0) |>.push (if x54 then 1 else 0) |>.push x55 |>.push x56 |>.push (if x57 then 1 else 0) |>.push (if x58 then 1 else 0) |>.push (if x59 then 1 else 0) |>.push x60 |>.push (if x61 then 1 else 0) |>.push x62 |>.push x63 |>.push (if x64 then 1 else 0) |>.push (if x65 then 1 else 0) |>.push (if x66 then 1 else 0) |>.push x67 |>.push (if x68 then 1 else 0) |>.push x69 |>.push x70 |>.push (if x71 then 1 else 0) |>.push (if x72 then 1 else 0) |>.push (if x73 then 1 else 0) |>.push x74 |>.push (if x75 then 1 else 0) |>.push x76 |>.push x77 |>.push (if x78 then 1 else 0) |>.push (if x79 then 1 else 0) |>.push (if x80 then 1 else 0) |>.push x81 |>.push (if x82 then 1 else 0) |>.push x83 |>.push x84 |>.push x85 |>.push x86 |>.push x87 |>.push x88 |>.push x89 |>.push x90 |>.push x91 |>.push x92 |>.push x93 |>.push x94 |>.push x95 |>.push x96 |>.push (if x97 then 1 else 0) |>.push (if x98 then 1 else 0) |>.push x99 |>.push x100 |>.push x101 |>.push x102 |>.push x103 |>.push x104
private def ChiselLockingRrArbiterCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x105 := (if ((env[98]! != 0) && ((((env[104]! % 18446744073709551616) / 1) % 4294967296) > (env[94]! % 4294967296)) && ((Nat.land (if (env[104]! % 18446744073709551616) >= 64 then 0 else (env[93]! % 18446744073709551616) / 2 ^ (env[104]! % 18446744073709551616)) 1) == 1)) then (Nat.lor (Nat.land (env[103]! % 18446744073709551616) (18446744073709551615 - (if (env[104]! % 18446744073709551616) >= 64 then 0 else (1 * 2 ^ (env[104]! % 18446744073709551616)) % 18446744073709551616))) (if (env[104]! % 18446744073709551616) >= 64 then 0 else (1 * 2 ^ (env[104]! % 18446744073709551616)) % 18446744073709551616)) else (env[103]! % 18446744073709551616))
  let x106 := (if (env[98]! != 0) then (((env[104]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[104]! % 18446744073709551616))
  let x107 := x105
  let x108 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x109 := false
  let x110 := 0
  let x111 := (Nat.land (if x110 >= 64 then 0 else x107 / 2 ^ x110) 1)
  let x112 := (x111 == 1)
  let x113 := ((env[98]! != 0) && (!(x105 == 0)) && x112 && (!x109))
  let x114 := (if x113 then ((x110 / 1) % 4294967296) else x108)
  let x115 := (if x113 then true else x109)
  let x116 := ((env[98]! != 0) && (!(x105 == 0)))
  let x117 := (if x116 then ((x110 + 1) % 18446744073709551616) else x110)
  let x118 := (Nat.land (if x117 >= 64 then 0 else x107 / 2 ^ x117) 1)
  let x119 := (x118 == 1)
  let x120 := ((env[98]! != 0) && (!(x105 == 0)) && x119 && (!x115))
  let x121 := (if x120 then ((x117 / 1) % 4294967296) else x114)
  let x122 := (if x120 then true else x115)
  let x123 := (if x116 then ((x117 + 1) % 18446744073709551616) else x117)
  let x124 := (Nat.land (if x123 >= 64 then 0 else x107 / 2 ^ x123) 1)
  let x125 := (x124 == 1)
  let x126 := ((env[98]! != 0) && (!(x105 == 0)) && x125 && (!x122))
  let x127 := (if x126 then ((x123 / 1) % 4294967296) else x121)
  let x128 := (if x126 then true else x122)
  let x129 := (if x116 then ((x123 + 1) % 18446744073709551616) else x123)
  let x130 := (Nat.land (if x129 >= 64 then 0 else x107 / 2 ^ x129) 1)
  let x131 := (x130 == 1)
  let x132 := ((env[98]! != 0) && (!(x105 == 0)) && x131 && (!x128))
  let x133 := (if x132 then ((x129 / 1) % 4294967296) else x127)
  let x134 := (if x132 then true else x128)
  let x135 := (if x116 then ((x129 + 1) % 18446744073709551616) else x129)
  let x136 := (env[93]! % 18446744073709551616)
  let x137 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x138 := false
  let x139 := 0
  let x140 := (Nat.land (if x139 >= 64 then 0 else x136 / 2 ^ x139) 1)
  let x141 := (!(!(x105 == 0)))
  let x142 := (x140 == 1)
  let x143 := ((env[98]! != 0) && x141 && x142 && (!x138))
  let x144 := (if x143 then ((x139 / 1) % 4294967296) else x137)
  let x145 := (if x143 then true else x138)
  let x146 := ((env[98]! != 0) && x141)
  let x147 := (if x146 then ((x139 + 1) % 18446744073709551616) else x139)
  let x148 := (Nat.land (if x147 >= 64 then 0 else x136 / 2 ^ x147) 1)
  let x149 := (x148 == 1)
  let x150 := ((env[98]! != 0) && x141 && x149 && (!x145))
  let x151 := (if x150 then ((x147 / 1) % 4294967296) else x144)
  let x152 := (if x150 then true else x145)
  let x153 := (if x146 then ((x147 + 1) % 18446744073709551616) else x147)
  let x154 := (Nat.land (if x153 >= 64 then 0 else x136 / 2 ^ x153) 1)
  let x155 := (x154 == 1)
  let x156 := ((env[98]! != 0) && x141 && x155 && (!x152))
  let x157 := (if x156 then ((x153 / 1) % 4294967296) else x151)
  let x158 := (if x156 then true else x152)
  let x159 := (if x146 then ((x153 + 1) % 18446744073709551616) else x153)
  let x160 := (Nat.land (if x159 >= 64 then 0 else x136 / 2 ^ x159) 1)
  let x161 := (x160 == 1)
  let x162 := ((env[98]! != 0) && x141 && x161 && (!x158))
  let x163 := (if x162 then ((x159 / 1) % 4294967296) else x157)
  let x164 := (if x162 then true else x158)
  let x165 := (if x146 then ((x159 + 1) % 18446744073709551616) else x159)
  let x166 := (if (env[97]! != 0) then (env[45]! % 4294967296) else (if (!(x105 == 0)) then x133 else x163))
  let x167 := (if (x166 == 0) then (env[60]! % 18446744073709551616) else (if (x166 == 1) then (env[67]! % 18446744073709551616) else (if (x166 == 2) then (env[74]! % 18446744073709551616) else (env[81]! % 18446744073709551616))))
  let x168 := (if (x166 == 0) then (env[61]! != 0) else (if (x166 == 1) then (env[68]! != 0) else (if (x166 == 2) then (env[75]! != 0) else (env[82]! != 0))))
  env |>.push x105 |>.push x106 |>.push x107 |>.push x108 |>.push (if x109 then 1 else 0) |>.push x110 |>.push x111 |>.push (if x112 then 1 else 0) |>.push (if x113 then 1 else 0) |>.push x114 |>.push (if x115 then 1 else 0) |>.push (if x116 then 1 else 0) |>.push x117 |>.push x118 |>.push (if x119 then 1 else 0) |>.push (if x120 then 1 else 0) |>.push x121 |>.push (if x122 then 1 else 0) |>.push x123 |>.push x124 |>.push (if x125 then 1 else 0) |>.push (if x126 then 1 else 0) |>.push x127 |>.push (if x128 then 1 else 0) |>.push x129 |>.push x130 |>.push (if x131 then 1 else 0) |>.push (if x132 then 1 else 0) |>.push x133 |>.push (if x134 then 1 else 0) |>.push x135 |>.push x136 |>.push x137 |>.push (if x138 then 1 else 0) |>.push x139 |>.push x140 |>.push (if x141 then 1 else 0) |>.push (if x142 then 1 else 0) |>.push (if x143 then 1 else 0) |>.push x144 |>.push (if x145 then 1 else 0) |>.push (if x146 then 1 else 0) |>.push x147 |>.push x148 |>.push (if x149 then 1 else 0) |>.push (if x150 then 1 else 0) |>.push x151 |>.push (if x152 then 1 else 0) |>.push x153 |>.push x154 |>.push (if x155 then 1 else 0) |>.push (if x156 then 1 else 0) |>.push x157 |>.push (if x158 then 1 else 0) |>.push x159 |>.push x160 |>.push (if x161 then 1 else 0) |>.push (if x162 then 1 else 0) |>.push x163 |>.push (if x164 then 1 else 0) |>.push x165 |>.push x166 |>.push x167 |>.push (if x168 then 1 else 0)
private def ChiselLockingRrArbiterCL_chunk2 (env cseEnv : Array Nat) : Array Nat :=
  let x169 := (env[167]! % 18446744073709551616)
  let x170 := (env[166]! % 4294967296)
  let x171 := (Nat.land (if (env[166]! % 4294967296) >= 64 then 0 else (env[91]! % 18446744073709551616) / 2 ^ (env[166]! % 4294967296)) 1)
  let x172 := (x171 == 1)
  let x173 := (if (x172 && (env[37]! != 0) && ((env[166]! % 4294967296) == 0)) then true else (env[59]! != 0))
  let x174 := (if (x172 && (env[37]! != 0) && ((env[166]! % 4294967296) == 1)) then true else (env[66]! != 0))
  let x175 := (if (x172 && (env[37]! != 0) && ((env[166]! % 4294967296) == 2)) then true else (env[73]! != 0))
  let x176 := (if (x172 && (env[37]! != 0) && ((env[166]! % 4294967296) == 3)) then true else (env[80]! != 0))
  let x177 := (x172 && (env[37]! != 0))
  let x178 := (if x177 then (env[166]! % 4294967296) else (env[18]! % 4294967296))
  let x179 := (if x177 then true else (env[42]! != 0))
  let x180 := (x172 && (env[37]! != 0) && (2 > 1) && (env[168]! != 0))
  let x181 := (if x180 then (env[166]! % 4294967296) else (env[24]! % 4294967296))
  let x182 := (if x180 then true else (env[46]! != 0))
  let x183 := (if x180 then (if ((2 / 1) % 4294967296) = 0 then (((env[43]! % 4294967296) + 1) % 4294967296) else (((env[43]! % 4294967296) + 1) % 4294967296) % ((2 / 1) % 4294967296)) else (env[21]! % 4294967296))
  let x184 := (if x180 then true else (env[44]! != 0))
  let x185 := 0
  let x186 := 0
  let x187 := (if ((env[38]! != 0) && (env[58]! != 0)) then (Nat.lor (Nat.land x185 (18446744073709551615 - (if x186 >= 64 then 0 else (1 * 2 ^ x186) % 18446744073709551616))) (if x186 >= 64 then 0 else (1 * 2 ^ x186) % 18446744073709551616)) else x185)
  let x188 := (if (env[38]! != 0) then ((x186 + 1) % 18446744073709551616) else x186)
  let x189 := (if ((env[38]! != 0) && (env[65]! != 0)) then (Nat.lor (Nat.land x187 (18446744073709551615 - (if x188 >= 64 then 0 else (1 * 2 ^ x188) % 18446744073709551616))) (if x188 >= 64 then 0 else (1 * 2 ^ x188) % 18446744073709551616)) else x187)
  let x190 := (if (env[38]! != 0) then ((x188 + 1) % 18446744073709551616) else x188)
  let x191 := (if ((env[38]! != 0) && (env[72]! != 0)) then (Nat.lor (Nat.land x189 (18446744073709551615 - (if x190 >= 64 then 0 else (1 * 2 ^ x190) % 18446744073709551616))) (if x190 >= 64 then 0 else (1 * 2 ^ x190) % 18446744073709551616)) else x189)
  let x192 := (if (env[38]! != 0) then ((x190 + 1) % 18446744073709551616) else x190)
  let x193 := (if ((env[38]! != 0) && (env[79]! != 0)) then (Nat.lor (Nat.land x191 (18446744073709551615 - (if x192 >= 64 then 0 else (1 * 2 ^ x192) % 18446744073709551616))) (if x192 >= 64 then 0 else (1 * 2 ^ x192) % 18446744073709551616)) else x191)
  let x194 := (if (env[38]! != 0) then ((x192 + 1) % 18446744073709551616) else x192)
  let x195 := x193
  let x196 := (env[41]! % 4294967296)
  let x197 := 0
  let x198 := 0
  let x199 := (if ((env[38]! != 0) && (env[98]! != 0) && (((x198 / 1) % 4294967296) > x196) && ((Nat.land (if x198 >= 64 then 0 else x195 / 2 ^ x198) 1) == 1)) then (Nat.lor (Nat.land x197 (18446744073709551615 - (if x198 >= 64 then 0 else (1 * 2 ^ x198) % 18446744073709551616))) (if x198 >= 64 then 0 else (1 * 2 ^ x198) % 18446744073709551616)) else x197)
  let x200 := ((env[38]! != 0) && (env[98]! != 0))
  let x201 := (if x200 then ((x198 + 1) % 18446744073709551616) else x198)
  let x202 := (if ((env[38]! != 0) && (env[98]! != 0) && (((x201 / 1) % 4294967296) > x196) && ((Nat.land (if x201 >= 64 then 0 else x195 / 2 ^ x201) 1) == 1)) then (Nat.lor (Nat.land x199 (18446744073709551615 - (if x201 >= 64 then 0 else (1 * 2 ^ x201) % 18446744073709551616))) (if x201 >= 64 then 0 else (1 * 2 ^ x201) % 18446744073709551616)) else x199)
  let x203 := (if x200 then ((x201 + 1) % 18446744073709551616) else x201)
  let x204 := (if ((env[38]! != 0) && (env[98]! != 0) && (((x203 / 1) % 4294967296) > x196) && ((Nat.land (if x203 >= 64 then 0 else x195 / 2 ^ x203) 1) == 1)) then (Nat.lor (Nat.land x202 (18446744073709551615 - (if x203 >= 64 then 0 else (1 * 2 ^ x203) % 18446744073709551616))) (if x203 >= 64 then 0 else (1 * 2 ^ x203) % 18446744073709551616)) else x202)
  let x205 := (if x200 then ((x203 + 1) % 18446744073709551616) else x203)
  let x206 := (if ((env[38]! != 0) && (env[98]! != 0) && (((x205 / 1) % 4294967296) > x196) && ((Nat.land (if x205 >= 64 then 0 else x195 / 2 ^ x205) 1) == 1)) then (Nat.lor (Nat.land x204 (18446744073709551615 - (if x205 >= 64 then 0 else (1 * 2 ^ x205) % 18446744073709551616))) (if x205 >= 64 then 0 else (1 * 2 ^ x205) % 18446744073709551616)) else x204)
  let x207 := (if x200 then ((x205 + 1) % 18446744073709551616) else x205)
  let x208 := x206
  let x209 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x210 := false
  let x211 := 0
  let x212 := (Nat.land (if x211 >= 64 then 0 else x208 / 2 ^ x211) 1)
  let x213 := (x212 == 1)
  let x214 := ((env[38]! != 0) && (env[98]! != 0) && (!(x206 == 0)) && x213 && (!x210))
  let x215 := (if x214 then ((x211 / 1) % 4294967296) else x209)
  let x216 := (if x214 then true else x210)
  let x217 := ((env[38]! != 0) && (env[98]! != 0) && (!(x206 == 0)))
  let x218 := (if x217 then ((x211 + 1) % 18446744073709551616) else x211)
  let x219 := (Nat.land (if x218 >= 64 then 0 else x208 / 2 ^ x218) 1)
  let x220 := (x219 == 1)
  let x221 := ((env[38]! != 0) && (env[98]! != 0) && (!(x206 == 0)) && x220 && (!x216))
  let x222 := (if x221 then ((x218 / 1) % 4294967296) else x215)
  let x223 := (if x221 then true else x216)
  let x224 := (if x217 then ((x218 + 1) % 18446744073709551616) else x218)
  let x225 := (Nat.land (if x224 >= 64 then 0 else x208 / 2 ^ x224) 1)
  let x226 := (x225 == 1)
  let x227 := ((env[38]! != 0) && (env[98]! != 0) && (!(x206 == 0)) && x226 && (!x223))
  let x228 := (if x227 then ((x224 / 1) % 4294967296) else x222)
  let x229 := (if x227 then true else x223)
  let x230 := (if x217 then ((x224 + 1) % 18446744073709551616) else x224)
  let x231 := (Nat.land (if x230 >= 64 then 0 else x208 / 2 ^ x230) 1)
  let x232 := (x231 == 1)
  env |>.push x169 |>.push x170 |>.push x171 |>.push (if x172 then 1 else 0) |>.push (if x173 then 1 else 0) |>.push (if x174 then 1 else 0) |>.push (if x175 then 1 else 0) |>.push (if x176 then 1 else 0) |>.push (if x177 then 1 else 0) |>.push x178 |>.push (if x179 then 1 else 0) |>.push (if x180 then 1 else 0) |>.push x181 |>.push (if x182 then 1 else 0) |>.push x183 |>.push (if x184 then 1 else 0) |>.push x185 |>.push x186 |>.push x187 |>.push x188 |>.push x189 |>.push x190 |>.push x191 |>.push x192 |>.push x193 |>.push x194 |>.push x195 |>.push x196 |>.push x197 |>.push x198 |>.push x199 |>.push (if x200 then 1 else 0) |>.push x201 |>.push x202 |>.push x203 |>.push x204 |>.push x205 |>.push x206 |>.push x207 |>.push x208 |>.push x209 |>.push (if x210 then 1 else 0) |>.push x211 |>.push x212 |>.push (if x213 then 1 else 0) |>.push (if x214 then 1 else 0) |>.push x215 |>.push (if x216 then 1 else 0) |>.push (if x217 then 1 else 0) |>.push x218 |>.push x219 |>.push (if x220 then 1 else 0) |>.push (if x221 then 1 else 0) |>.push x222 |>.push (if x223 then 1 else 0) |>.push x224 |>.push x225 |>.push (if x226 then 1 else 0) |>.push (if x227 then 1 else 0) |>.push x228 |>.push (if x229 then 1 else 0) |>.push x230 |>.push x231 |>.push (if x232 then 1 else 0)
private def ChiselLockingRrArbiterCL_chunk3 (env cseEnv : Array Nat) : Array Nat :=
  let x233 := ((env[38]! != 0) && (env[98]! != 0) && (!((env[206]! % 18446744073709551616) == 0)) && (env[232]! != 0) && (!(env[229]! != 0)))
  let x234 := (if x233 then (((env[230]! % 18446744073709551616) / 1) % 4294967296) else (env[228]! % 4294967296))
  let x235 := (if x233 then true else (env[229]! != 0))
  let x236 := (if (env[217]! != 0) then (((env[230]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[230]! % 18446744073709551616))
  let x237 := (env[195]! % 18446744073709551616)
  let x238 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x239 := false
  let x240 := 0
  let x241 := (Nat.land (if x240 >= 64 then 0 else x237 / 2 ^ x240) 1)
  let x242 := (!(!((env[206]! % 18446744073709551616) == 0)))
  let x243 := (x241 == 1)
  let x244 := ((env[38]! != 0) && (env[98]! != 0) && x242 && x243 && (!x239))
  let x245 := (if x244 then ((x240 / 1) % 4294967296) else x238)
  let x246 := (if x244 then true else x239)
  let x247 := ((env[38]! != 0) && (env[98]! != 0) && x242)
  let x248 := (if x247 then ((x240 + 1) % 18446744073709551616) else x240)
  let x249 := (Nat.land (if x248 >= 64 then 0 else x237 / 2 ^ x248) 1)
  let x250 := (x249 == 1)
  let x251 := ((env[38]! != 0) && (env[98]! != 0) && x242 && x250 && (!x246))
  let x252 := (if x251 then ((x248 / 1) % 4294967296) else x245)
  let x253 := (if x251 then true else x246)
  let x254 := (if x247 then ((x248 + 1) % 18446744073709551616) else x248)
  let x255 := (Nat.land (if x254 >= 64 then 0 else x237 / 2 ^ x254) 1)
  let x256 := (x255 == 1)
  let x257 := ((env[38]! != 0) && (env[98]! != 0) && x242 && x256 && (!x253))
  let x258 := (if x257 then ((x254 / 1) % 4294967296) else x252)
  let x259 := (if x257 then true else x253)
  let x260 := (if x247 then ((x254 + 1) % 18446744073709551616) else x254)
  let x261 := (Nat.land (if x260 >= 64 then 0 else x237 / 2 ^ x260) 1)
  let x262 := (x261 == 1)
  let x263 := ((env[38]! != 0) && (env[98]! != 0) && x242 && x262 && (!x259))
  let x264 := (if x263 then ((x260 / 1) % 4294967296) else x258)
  let x265 := (if x263 then true else x259)
  let x266 := (if x247 then ((x260 + 1) % 18446744073709551616) else x260)
  let x267 := 0
  let x268 := 0
  let x269 := (if ((env[39]! != 0) && (env[58]! != 0)) then (Nat.lor (Nat.land x267 (18446744073709551615 - (if x268 >= 64 then 0 else (1 * 2 ^ x268) % 18446744073709551616))) (if x268 >= 64 then 0 else (1 * 2 ^ x268) % 18446744073709551616)) else x267)
  let x270 := (if (env[39]! != 0) then ((x268 + 1) % 18446744073709551616) else x268)
  let x271 := (if ((env[39]! != 0) && (env[65]! != 0)) then (Nat.lor (Nat.land x269 (18446744073709551615 - (if x270 >= 64 then 0 else (1 * 2 ^ x270) % 18446744073709551616))) (if x270 >= 64 then 0 else (1 * 2 ^ x270) % 18446744073709551616)) else x269)
  let x272 := (if (env[39]! != 0) then ((x270 + 1) % 18446744073709551616) else x270)
  let x273 := (if ((env[39]! != 0) && (env[72]! != 0)) then (Nat.lor (Nat.land x271 (18446744073709551615 - (if x272 >= 64 then 0 else (1 * 2 ^ x272) % 18446744073709551616))) (if x272 >= 64 then 0 else (1 * 2 ^ x272) % 18446744073709551616)) else x271)
  let x274 := (if (env[39]! != 0) then ((x272 + 1) % 18446744073709551616) else x272)
  let x275 := (if ((env[39]! != 0) && (env[79]! != 0)) then (Nat.lor (Nat.land x273 (18446744073709551615 - (if x274 >= 64 then 0 else (1 * 2 ^ x274) % 18446744073709551616))) (if x274 >= 64 then 0 else (1 * 2 ^ x274) % 18446744073709551616)) else x273)
  let x276 := (if (env[39]! != 0) then ((x274 + 1) % 18446744073709551616) else x274)
  let x277 := x275
  let x278 := (env[41]! % 4294967296)
  let x279 := 0
  let x280 := 0
  let x281 := (if ((env[39]! != 0) && (env[98]! != 0) && (((x280 / 1) % 4294967296) > x278) && ((Nat.land (if x280 >= 64 then 0 else x277 / 2 ^ x280) 1) == 1)) then (Nat.lor (Nat.land x279 (18446744073709551615 - (if x280 >= 64 then 0 else (1 * 2 ^ x280) % 18446744073709551616))) (if x280 >= 64 then 0 else (1 * 2 ^ x280) % 18446744073709551616)) else x279)
  let x282 := ((env[39]! != 0) && (env[98]! != 0))
  let x283 := (if x282 then ((x280 + 1) % 18446744073709551616) else x280)
  let x284 := (if ((env[39]! != 0) && (env[98]! != 0) && (((x283 / 1) % 4294967296) > x278) && ((Nat.land (if x283 >= 64 then 0 else x277 / 2 ^ x283) 1) == 1)) then (Nat.lor (Nat.land x281 (18446744073709551615 - (if x283 >= 64 then 0 else (1 * 2 ^ x283) % 18446744073709551616))) (if x283 >= 64 then 0 else (1 * 2 ^ x283) % 18446744073709551616)) else x281)
  let x285 := (if x282 then ((x283 + 1) % 18446744073709551616) else x283)
  let x286 := (if ((env[39]! != 0) && (env[98]! != 0) && (((x285 / 1) % 4294967296) > x278) && ((Nat.land (if x285 >= 64 then 0 else x277 / 2 ^ x285) 1) == 1)) then (Nat.lor (Nat.land x284 (18446744073709551615 - (if x285 >= 64 then 0 else (1 * 2 ^ x285) % 18446744073709551616))) (if x285 >= 64 then 0 else (1 * 2 ^ x285) % 18446744073709551616)) else x284)
  let x287 := (if x282 then ((x285 + 1) % 18446744073709551616) else x285)
  let x288 := (if ((env[39]! != 0) && (env[98]! != 0) && (((x287 / 1) % 4294967296) > x278) && ((Nat.land (if x287 >= 64 then 0 else x277 / 2 ^ x287) 1) == 1)) then (Nat.lor (Nat.land x286 (18446744073709551615 - (if x287 >= 64 then 0 else (1 * 2 ^ x287) % 18446744073709551616))) (if x287 >= 64 then 0 else (1 * 2 ^ x287) % 18446744073709551616)) else x286)
  let x289 := (if x282 then ((x287 + 1) % 18446744073709551616) else x287)
  let x290 := x288
  let x291 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x292 := false
  let x293 := 0
  let x294 := (Nat.land (if x293 >= 64 then 0 else x290 / 2 ^ x293) 1)
  let x295 := (x294 == 1)
  let x296 := ((env[39]! != 0) && (env[98]! != 0) && (!(x288 == 0)) && x295 && (!x292))
  env |>.push (if x233 then 1 else 0) |>.push x234 |>.push (if x235 then 1 else 0) |>.push x236 |>.push x237 |>.push x238 |>.push (if x239 then 1 else 0) |>.push x240 |>.push x241 |>.push (if x242 then 1 else 0) |>.push (if x243 then 1 else 0) |>.push (if x244 then 1 else 0) |>.push x245 |>.push (if x246 then 1 else 0) |>.push (if x247 then 1 else 0) |>.push x248 |>.push x249 |>.push (if x250 then 1 else 0) |>.push (if x251 then 1 else 0) |>.push x252 |>.push (if x253 then 1 else 0) |>.push x254 |>.push x255 |>.push (if x256 then 1 else 0) |>.push (if x257 then 1 else 0) |>.push x258 |>.push (if x259 then 1 else 0) |>.push x260 |>.push x261 |>.push (if x262 then 1 else 0) |>.push (if x263 then 1 else 0) |>.push x264 |>.push (if x265 then 1 else 0) |>.push x266 |>.push x267 |>.push x268 |>.push x269 |>.push x270 |>.push x271 |>.push x272 |>.push x273 |>.push x274 |>.push x275 |>.push x276 |>.push x277 |>.push x278 |>.push x279 |>.push x280 |>.push x281 |>.push (if x282 then 1 else 0) |>.push x283 |>.push x284 |>.push x285 |>.push x286 |>.push x287 |>.push x288 |>.push x289 |>.push x290 |>.push x291 |>.push (if x292 then 1 else 0) |>.push x293 |>.push x294 |>.push (if x295 then 1 else 0) |>.push (if x296 then 1 else 0)
private def ChiselLockingRrArbiterCL_chunk4 (env cseEnv : Array Nat) : Array Nat :=
  let x297 := (if (env[296]! != 0) then (((env[293]! % 18446744073709551616) / 1) % 4294967296) else (env[291]! % 4294967296))
  let x298 := (if (env[296]! != 0) then true else (env[292]! != 0))
  let x299 := ((env[39]! != 0) && (env[98]! != 0) && (!((env[288]! % 18446744073709551616) == 0)))
  let x300 := (if x299 then (((env[293]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[293]! % 18446744073709551616))
  let x301 := (Nat.land (if x300 >= 64 then 0 else (env[290]! % 18446744073709551616) / 2 ^ x300) 1)
  let x302 := (x301 == 1)
  let x303 := ((env[39]! != 0) && (env[98]! != 0) && (!((env[288]! % 18446744073709551616) == 0)) && x302 && (!x298))
  let x304 := (if x303 then ((x300 / 1) % 4294967296) else x297)
  let x305 := (if x303 then true else x298)
  let x306 := (if x299 then ((x300 + 1) % 18446744073709551616) else x300)
  let x307 := (Nat.land (if x306 >= 64 then 0 else (env[290]! % 18446744073709551616) / 2 ^ x306) 1)
  let x308 := (x307 == 1)
  let x309 := ((env[39]! != 0) && (env[98]! != 0) && (!((env[288]! % 18446744073709551616) == 0)) && x308 && (!x305))
  let x310 := (if x309 then ((x306 / 1) % 4294967296) else x304)
  let x311 := (if x309 then true else x305)
  let x312 := (if x299 then ((x306 + 1) % 18446744073709551616) else x306)
  let x313 := (Nat.land (if x312 >= 64 then 0 else (env[290]! % 18446744073709551616) / 2 ^ x312) 1)
  let x314 := (x313 == 1)
  let x315 := ((env[39]! != 0) && (env[98]! != 0) && (!((env[288]! % 18446744073709551616) == 0)) && x314 && (!x311))
  let x316 := (if x315 then ((x312 / 1) % 4294967296) else x310)
  let x317 := (if x315 then true else x311)
  let x318 := (if x299 then ((x312 + 1) % 18446744073709551616) else x312)
  let x319 := (env[277]! % 18446744073709551616)
  let x320 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x321 := false
  let x322 := 0
  let x323 := (Nat.land (if x322 >= 64 then 0 else x319 / 2 ^ x322) 1)
  let x324 := (!(!((env[288]! % 18446744073709551616) == 0)))
  let x325 := (x323 == 1)
  let x326 := ((env[39]! != 0) && (env[98]! != 0) && x324 && x325 && (!x321))
  let x327 := (if x326 then ((x322 / 1) % 4294967296) else x320)
  let x328 := (if x326 then true else x321)
  let x329 := ((env[39]! != 0) && (env[98]! != 0) && x324)
  let x330 := (if x329 then ((x322 + 1) % 18446744073709551616) else x322)
  let x331 := (Nat.land (if x330 >= 64 then 0 else x319 / 2 ^ x330) 1)
  let x332 := (x331 == 1)
  let x333 := ((env[39]! != 0) && (env[98]! != 0) && x324 && x332 && (!x328))
  let x334 := (if x333 then ((x330 / 1) % 4294967296) else x327)
  let x335 := (if x333 then true else x328)
  let x336 := (if x329 then ((x330 + 1) % 18446744073709551616) else x330)
  let x337 := (Nat.land (if x336 >= 64 then 0 else x319 / 2 ^ x336) 1)
  let x338 := (x337 == 1)
  let x339 := ((env[39]! != 0) && (env[98]! != 0) && x324 && x338 && (!x335))
  let x340 := (if x339 then ((x336 / 1) % 4294967296) else x334)
  let x341 := (if x339 then true else x335)
  let x342 := (if x329 then ((x336 + 1) % 18446744073709551616) else x336)
  let x343 := (Nat.land (if x342 >= 64 then 0 else x319 / 2 ^ x342) 1)
  let x344 := (x343 == 1)
  let x345 := ((env[39]! != 0) && (env[98]! != 0) && x324 && x344 && (!x341))
  let x346 := (if x345 then ((x342 / 1) % 4294967296) else x340)
  let x347 := (if x345 then true else x341)
  let x348 := (if x329 then ((x342 + 1) % 18446744073709551616) else x342)
  let x349 := (if (env[97]! != 0) then (env[45]! % 4294967296) else (if (!((env[288]! % 18446744073709551616) == 0)) then x316 else x346))
  let x350 := 0
  let x351 := 0
  let x352 := (if ((env[40]! != 0) && (env[58]! != 0)) then (Nat.lor (Nat.land x350 (18446744073709551615 - (if x351 >= 64 then 0 else (1 * 2 ^ x351) % 18446744073709551616))) (if x351 >= 64 then 0 else (1 * 2 ^ x351) % 18446744073709551616)) else x350)
  let x353 := (if (env[40]! != 0) then ((x351 + 1) % 18446744073709551616) else x351)
  let x354 := (if ((env[40]! != 0) && (env[65]! != 0)) then (Nat.lor (Nat.land x352 (18446744073709551615 - (if x353 >= 64 then 0 else (1 * 2 ^ x353) % 18446744073709551616))) (if x353 >= 64 then 0 else (1 * 2 ^ x353) % 18446744073709551616)) else x352)
  let x355 := (if (env[40]! != 0) then ((x353 + 1) % 18446744073709551616) else x353)
  let x356 := (if ((env[40]! != 0) && (env[72]! != 0)) then (Nat.lor (Nat.land x354 (18446744073709551615 - (if x355 >= 64 then 0 else (1 * 2 ^ x355) % 18446744073709551616))) (if x355 >= 64 then 0 else (1 * 2 ^ x355) % 18446744073709551616)) else x354)
  let x357 := (if (env[40]! != 0) then ((x355 + 1) % 18446744073709551616) else x355)
  let x358 := (if ((env[40]! != 0) && (env[79]! != 0)) then (Nat.lor (Nat.land x356 (18446744073709551615 - (if x357 >= 64 then 0 else (1 * 2 ^ x357) % 18446744073709551616))) (if x357 >= 64 then 0 else (1 * 2 ^ x357) % 18446744073709551616)) else x356)
  let x359 := (if (env[40]! != 0) then ((x357 + 1) % 18446744073709551616) else x357)
  let x360 := x358
  env |>.push x297 |>.push (if x298 then 1 else 0) |>.push (if x299 then 1 else 0) |>.push x300 |>.push x301 |>.push (if x302 then 1 else 0) |>.push (if x303 then 1 else 0) |>.push x304 |>.push (if x305 then 1 else 0) |>.push x306 |>.push x307 |>.push (if x308 then 1 else 0) |>.push (if x309 then 1 else 0) |>.push x310 |>.push (if x311 then 1 else 0) |>.push x312 |>.push x313 |>.push (if x314 then 1 else 0) |>.push (if x315 then 1 else 0) |>.push x316 |>.push (if x317 then 1 else 0) |>.push x318 |>.push x319 |>.push x320 |>.push (if x321 then 1 else 0) |>.push x322 |>.push x323 |>.push (if x324 then 1 else 0) |>.push (if x325 then 1 else 0) |>.push (if x326 then 1 else 0) |>.push x327 |>.push (if x328 then 1 else 0) |>.push (if x329 then 1 else 0) |>.push x330 |>.push x331 |>.push (if x332 then 1 else 0) |>.push (if x333 then 1 else 0) |>.push x334 |>.push (if x335 then 1 else 0) |>.push x336 |>.push x337 |>.push (if x338 then 1 else 0) |>.push (if x339 then 1 else 0) |>.push x340 |>.push (if x341 then 1 else 0) |>.push x342 |>.push x343 |>.push (if x344 then 1 else 0) |>.push (if x345 then 1 else 0) |>.push x346 |>.push (if x347 then 1 else 0) |>.push x348 |>.push x349 |>.push x350 |>.push x351 |>.push x352 |>.push x353 |>.push x354 |>.push x355 |>.push x356 |>.push x357 |>.push x358 |>.push x359 |>.push x360
private def ChiselLockingRrArbiterCL_chunk5 (env cseEnv : Array Nat) : Array Nat :=
  let x361 := (env[41]! % 4294967296)
  let x362 := 0
  let x363 := 0
  let x364 := (if ((env[40]! != 0) && (env[98]! != 0) && (((x363 / 1) % 4294967296) > x361) && ((Nat.land (if x363 >= 64 then 0 else (env[360]! % 18446744073709551616) / 2 ^ x363) 1) == 1)) then (Nat.lor (Nat.land x362 (18446744073709551615 - (if x363 >= 64 then 0 else (1 * 2 ^ x363) % 18446744073709551616))) (if x363 >= 64 then 0 else (1 * 2 ^ x363) % 18446744073709551616)) else x362)
  let x365 := ((env[40]! != 0) && (env[98]! != 0))
  let x366 := (if x365 then ((x363 + 1) % 18446744073709551616) else x363)
  let x367 := (if ((env[40]! != 0) && (env[98]! != 0) && (((x366 / 1) % 4294967296) > x361) && ((Nat.land (if x366 >= 64 then 0 else (env[360]! % 18446744073709551616) / 2 ^ x366) 1) == 1)) then (Nat.lor (Nat.land x364 (18446744073709551615 - (if x366 >= 64 then 0 else (1 * 2 ^ x366) % 18446744073709551616))) (if x366 >= 64 then 0 else (1 * 2 ^ x366) % 18446744073709551616)) else x364)
  let x368 := (if x365 then ((x366 + 1) % 18446744073709551616) else x366)
  let x369 := (if ((env[40]! != 0) && (env[98]! != 0) && (((x368 / 1) % 4294967296) > x361) && ((Nat.land (if x368 >= 64 then 0 else (env[360]! % 18446744073709551616) / 2 ^ x368) 1) == 1)) then (Nat.lor (Nat.land x367 (18446744073709551615 - (if x368 >= 64 then 0 else (1 * 2 ^ x368) % 18446744073709551616))) (if x368 >= 64 then 0 else (1 * 2 ^ x368) % 18446744073709551616)) else x367)
  let x370 := (if x365 then ((x368 + 1) % 18446744073709551616) else x368)
  let x371 := (if ((env[40]! != 0) && (env[98]! != 0) && (((x370 / 1) % 4294967296) > x361) && ((Nat.land (if x370 >= 64 then 0 else (env[360]! % 18446744073709551616) / 2 ^ x370) 1) == 1)) then (Nat.lor (Nat.land x369 (18446744073709551615 - (if x370 >= 64 then 0 else (1 * 2 ^ x370) % 18446744073709551616))) (if x370 >= 64 then 0 else (1 * 2 ^ x370) % 18446744073709551616)) else x369)
  let x372 := (if x365 then ((x370 + 1) % 18446744073709551616) else x370)
  let x373 := x371
  let x374 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x375 := false
  let x376 := 0
  let x377 := (Nat.land (if x376 >= 64 then 0 else x373 / 2 ^ x376) 1)
  let x378 := (x377 == 1)
  let x379 := ((env[40]! != 0) && (env[98]! != 0) && (!(x371 == 0)) && x378 && (!x375))
  let x380 := (if x379 then ((x376 / 1) % 4294967296) else x374)
  let x381 := (if x379 then true else x375)
  let x382 := ((env[40]! != 0) && (env[98]! != 0) && (!(x371 == 0)))
  let x383 := (if x382 then ((x376 + 1) % 18446744073709551616) else x376)
  let x384 := (Nat.land (if x383 >= 64 then 0 else x373 / 2 ^ x383) 1)
  let x385 := (x384 == 1)
  let x386 := ((env[40]! != 0) && (env[98]! != 0) && (!(x371 == 0)) && x385 && (!x381))
  let x387 := (if x386 then ((x383 / 1) % 4294967296) else x380)
  let x388 := (if x386 then true else x381)
  let x389 := (if x382 then ((x383 + 1) % 18446744073709551616) else x383)
  let x390 := (Nat.land (if x389 >= 64 then 0 else x373 / 2 ^ x389) 1)
  let x391 := (x390 == 1)
  let x392 := ((env[40]! != 0) && (env[98]! != 0) && (!(x371 == 0)) && x391 && (!x388))
  let x393 := (if x392 then ((x389 / 1) % 4294967296) else x387)
  let x394 := (if x392 then true else x388)
  let x395 := (if x382 then ((x389 + 1) % 18446744073709551616) else x389)
  let x396 := (Nat.land (if x395 >= 64 then 0 else x373 / 2 ^ x395) 1)
  let x397 := (x396 == 1)
  let x398 := ((env[40]! != 0) && (env[98]! != 0) && (!(x371 == 0)) && x397 && (!x394))
  let x399 := (if x398 then ((x395 / 1) % 4294967296) else x393)
  let x400 := (if x398 then true else x394)
  let x401 := (if x382 then ((x395 + 1) % 18446744073709551616) else x395)
  let x402 := (env[360]! % 18446744073709551616)
  let x403 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x404 := false
  let x405 := 0
  let x406 := (!(!(x371 == 0)))
  let x407 := (Nat.land (if x405 >= 64 then 0 else x402 / 2 ^ x405) 1)
  let x408 := (x407 == 1)
  let x409 := ((env[40]! != 0) && (env[98]! != 0) && x406 && x408 && (!x404))
  let x410 := (if x409 then ((x405 / 1) % 4294967296) else x403)
  let x411 := (if x409 then true else x404)
  let x412 := ((env[40]! != 0) && (env[98]! != 0) && x406)
  let x413 := (if x412 then ((x405 + 1) % 18446744073709551616) else x405)
  let x414 := (Nat.land (if x413 >= 64 then 0 else x402 / 2 ^ x413) 1)
  let x415 := (x414 == 1)
  let x416 := ((env[40]! != 0) && (env[98]! != 0) && x406 && x415 && (!x411))
  let x417 := (if x416 then ((x413 / 1) % 4294967296) else x410)
  let x418 := (if x416 then true else x411)
  let x419 := (if x412 then ((x413 + 1) % 18446744073709551616) else x413)
  let x420 := (Nat.land (if x419 >= 64 then 0 else x402 / 2 ^ x419) 1)
  let x421 := (x420 == 1)
  let x422 := ((env[40]! != 0) && (env[98]! != 0) && x406 && x421 && (!x418))
  let x423 := (if x422 then ((x419 / 1) % 4294967296) else x417)
  let x424 := (if x422 then true else x418)
  env |>.push x361 |>.push x362 |>.push x363 |>.push x364 |>.push (if x365 then 1 else 0) |>.push x366 |>.push x367 |>.push x368 |>.push x369 |>.push x370 |>.push x371 |>.push x372 |>.push x373 |>.push x374 |>.push (if x375 then 1 else 0) |>.push x376 |>.push x377 |>.push (if x378 then 1 else 0) |>.push (if x379 then 1 else 0) |>.push x380 |>.push (if x381 then 1 else 0) |>.push (if x382 then 1 else 0) |>.push x383 |>.push x384 |>.push (if x385 then 1 else 0) |>.push (if x386 then 1 else 0) |>.push x387 |>.push (if x388 then 1 else 0) |>.push x389 |>.push x390 |>.push (if x391 then 1 else 0) |>.push (if x392 then 1 else 0) |>.push x393 |>.push (if x394 then 1 else 0) |>.push x395 |>.push x396 |>.push (if x397 then 1 else 0) |>.push (if x398 then 1 else 0) |>.push x399 |>.push (if x400 then 1 else 0) |>.push x401 |>.push x402 |>.push x403 |>.push (if x404 then 1 else 0) |>.push x405 |>.push (if x406 then 1 else 0) |>.push x407 |>.push (if x408 then 1 else 0) |>.push (if x409 then 1 else 0) |>.push x410 |>.push (if x411 then 1 else 0) |>.push (if x412 then 1 else 0) |>.push x413 |>.push x414 |>.push (if x415 then 1 else 0) |>.push (if x416 then 1 else 0) |>.push x417 |>.push (if x418 then 1 else 0) |>.push x419 |>.push x420 |>.push (if x421 then 1 else 0) |>.push (if x422 then 1 else 0) |>.push x423 |>.push (if x424 then 1 else 0)
private def ChiselLockingRrArbiterCL_chunk6 (env cseEnv : Array Nat) : Array Nat :=
  let x425 := (if (env[412]! != 0) then (((env[419]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[419]! % 18446744073709551616))
  let x426 := (Nat.land (if x425 >= 64 then 0 else (env[402]! % 18446744073709551616) / 2 ^ x425) 1)
  let x427 := (x426 == 1)
  let x428 := ((env[40]! != 0) && (env[98]! != 0) && (env[406]! != 0) && x427 && (!(env[424]! != 0)))
  let x429 := (if x428 then ((x425 / 1) % 4294967296) else (env[423]! % 4294967296))
  let x430 := (if x428 then true else (env[424]! != 0))
  let x431 := (if (env[412]! != 0) then ((x425 + 1) % 18446744073709551616) else x425)
  env |>.push x425 |>.push x426 |>.push (if x427 then 1 else 0) |>.push (if x428 then 1 else 0) |>.push x429 |>.push (if x430 then 1 else 0) |>.push x431
def ChiselLockingRrArbiterCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := ChiselLockingRrArbiterCL_cse env
  let env := ChiselLockingRrArbiterCL_chunk0 env cseEnv
  let env := ChiselLockingRrArbiterCL_chunk1 env cseEnv
  let env := ChiselLockingRrArbiterCL_chunk2 env cseEnv
  let env := ChiselLockingRrArbiterCL_chunk3 env cseEnv
  let env := ChiselLockingRrArbiterCL_chunk4 env cseEnv
  let env := ChiselLockingRrArbiterCL_chunk5 env cseEnv
  let env := ChiselLockingRrArbiterCL_chunk6 env cseEnv
  let cse0 := (!(!((env[105]! % 18446744073709551616) == 0)))
  let cse1 := (!(!((env[371]! % 18446744073709551616) == 0)))
  let cse2 := (!(!((env[288]! % 18446744073709551616) == 0)))
  let cse3 := (!(!((env[206]! % 18446744073709551616) == 0)))
  let cse4 := (Nat.land (if (env[166]! % 4294967296) >= 64 then 0 else (env[91]! % 18446744073709551616) / 2 ^ (env[166]! % 4294967296)) 1)
  let cse5 := (Nat.land (if (env[349]! % 4294967296) >= 64 then 0 else (env[275]! % 18446744073709551616) / 2 ^ (env[349]! % 4294967296)) 1)
  let cse6 := (if ((env[166]! % 4294967296) == 2) then (env[72]! != 0) else (env[79]! != 0))
  let cse7 := ((2 > 1) && (!((env[43]! % 4294967296) == 0)))
  let cse8 := (cse5 == 1)
  let cse9 := (cse4 == 1)
  let cse10 := (!cse7)
  let cse11 := (if ((env[166]! % 4294967296) == 1) then (env[65]! != 0) else cse6)
  let cse12 := (if ((env[166]! % 4294967296) == 0) then (env[58]! != 0) else cse11)
  let cse13 := (!cse12)
  ([(if (env[58]! != 0) then 1 else 0), (if (env[173]! != 0) then 1 else 0), (env[60]! % 18446744073709551616), (if (env[61]! != 0) then 1 else 0), (if (env[65]! != 0) then 1 else 0), (if (env[174]! != 0) then 1 else 0), (env[67]! % 18446744073709551616), (if (env[68]! != 0) then 1 else 0), (if (env[72]! != 0) then 1 else 0), (if (env[175]! != 0) then 1 else 0), (env[74]! % 18446744073709551616), (if (env[75]! != 0) then 1 else 0), (if (env[79]! != 0) then 1 else 0), (if (env[176]! != 0) then 1 else 0), (env[81]! % 18446744073709551616), (if (env[82]! != 0) then 1 else 0), (env[41]! % 4294967296), (if (env[179]! != 0) then 1 else 0), (env[178]! % 4294967296), (env[43]! % 4294967296), (if (env[184]! != 0) then 1 else 0), (env[183]! % 4294967296), (env[45]! % 4294967296), (if (env[182]! != 0) then 1 else 0), (env[181]! % 4294967296)], [(if (env[38]! != 0) then (if cse7 then (env[45]! % 4294967296) else (if (!((env[206]! % 18446744073709551616) == 0)) then (env[234]! % 4294967296) else (env[264]! % 4294967296))) else 0), (if (if (env[39]! != 0) then (if cse8 then true else false) else false) then 1 else 0), (if (env[39]! != 0) then (if cse8 then (if ((env[349]! % 4294967296) == 0) then (env[60]! % 18446744073709551616) else (if ((env[349]! % 4294967296) == 1) then (env[67]! % 18446744073709551616) else (if ((env[349]! % 4294967296) == 2) then (env[74]! % 18446744073709551616) else (env[81]! % 18446744073709551616)))) else 0) else 0), (if (if (env[40]! != 0) then (if cse7 then ((Nat.land (if (env[45]! % 4294967296) >= 64 then 0 else (env[358]! % 18446744073709551616) / 2 ^ (env[45]! % 4294967296)) 1) == 1) else (if (!((env[371]! % 18446744073709551616) == 0)) then (env[400]! != 0) else (env[430]! != 0))) else false) then 1 else 0)], [(if (cse9 && (env[37]! != 0) && (2 > 1) && (env[168]! != 0) && (((2 / 1) % 4294967296) == 0)) then 1 else 0), (if (((env[25]! != 0) && (0 >= 4)) || ((env[28]! != 0) && (1 >= 4)) || ((env[31]! != 0) && (2 >= 4)) || ((env[34]! != 0) && (3 >= 4)) || (0 >= 4) || ((env[58]! != 0) && ((env[84]! % 18446744073709551616) >= 64)) || (1 >= 4) || ((env[65]! != 0) && ((env[86]! % 18446744073709551616) >= 64)) || (2 >= 4) || ((env[72]! != 0) && ((env[88]! % 18446744073709551616) >= 64)) || (3 >= 4) || ((env[79]! != 0) && ((env[90]! % 18446744073709551616) >= 64)) || (cse10 && ((((env[96]! % 18446744073709551616) / 1) % 4294967296) > (env[94]! % 4294967296)) && ((env[96]! % 18446744073709551616) >= 64)) || (cse10 && ((((env[96]! % 18446744073709551616) / 1) % 4294967296) > (env[94]! % 4294967296)) && ((Nat.land (if (env[96]! % 18446744073709551616) >= 64 then 0 else (env[93]! % 18446744073709551616) / 2 ^ (env[96]! % 18446744073709551616)) 1) == 1) && ((env[96]! % 18446744073709551616) >= 64)) || (cse10 && ((((env[100]! % 18446744073709551616) / 1) % 4294967296) > (env[94]! % 4294967296)) && ((env[100]! % 18446744073709551616) >= 64)) || (cse10 && ((((env[100]! % 18446744073709551616) / 1) % 4294967296) > (env[94]! % 4294967296)) && ((Nat.land (if (env[100]! % 18446744073709551616) >= 64 then 0 else (env[93]! % 18446744073709551616) / 2 ^ (env[100]! % 18446744073709551616)) 1) == 1) && ((env[100]! % 18446744073709551616) >= 64)) || (cse10 && ((((env[102]! % 18446744073709551616) / 1) % 4294967296) > (env[94]! % 4294967296)) && ((env[102]! % 18446744073709551616) >= 64)) || (cse10 && ((((env[102]! % 18446744073709551616) / 1) % 4294967296) > (env[94]! % 4294967296)) && ((Nat.land (if (env[102]! % 18446744073709551616) >= 64 then 0 else (env[93]! % 18446744073709551616) / 2 ^ (env[102]! % 18446744073709551616)) 1) == 1) && ((env[102]! % 18446744073709551616) >= 64)) || (cse10 && ((((env[104]! % 18446744073709551616) / 1) % 4294967296) > (env[94]! % 4294967296)) && ((env[104]! % 18446744073709551616) >= 64)) || (cse10 && ((((env[104]! % 18446744073709551616) / 1) % 4294967296) > (env[94]! % 4294967296)) && ((Nat.land (if (env[104]! % 18446744073709551616) >= 64 then 0 else (env[93]! % 18446744073709551616) / 2 ^ (env[104]! % 18446744073709551616)) 1) == 1) && ((env[104]! % 18446744073709551616) >= 64)) || (cse10 && (!((env[105]! % 18446744073709551616) == 0)) && ((env[110]! % 18446744073709551616) >= 64)) || (cse10 && (!((env[105]! % 18446744073709551616) == 0)) && ((env[117]! % 18446744073709551616) >= 64)) || (cse10 && (!((env[105]! % 18446744073709551616) == 0)) && ((env[123]! % 18446744073709551616) >= 64)) || (cse10 && (!((env[105]! % 18446744073709551616) == 0)) && ((env[129]! % 18446744073709551616) >= 64)) || (cse10 && cse0 && ((env[139]! % 18446744073709551616) >= 64)) || (cse10 && cse0 && ((env[147]! % 18446744073709551616) >= 64)) || (cse10 && cse0 && ((env[153]! % 18446744073709551616) >= 64)) || (cse10 && cse0 && ((env[159]! % 18446744073709551616) >= 64)) || ((env[166]! % 4294967296) >= 64) || (cse9 && ((env[166]! % 4294967296) >= 4)) || (cse9 && (env[37]! != 0) && ((env[166]! % 4294967296) >= 4)) || ((env[38]! != 0) && (0 >= 4)) || ((env[38]! != 0) && (env[58]! != 0) && ((env[186]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (1 >= 4)) || ((env[38]! != 0) && (env[65]! != 0) && ((env[188]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (2 >= 4)) || ((env[38]! != 0) && (env[72]! != 0) && ((env[190]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && (3 >= 4)) || ((env[38]! != 0) && (env[79]! != 0) && ((env[192]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && cse10 && ((((env[198]! % 18446744073709551616) / 1) % 4294967296) > (env[196]! % 4294967296)) && ((env[198]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && cse10 && ((((env[198]! % 18446744073709551616) / 1) % 4294967296) > (env[196]! % 4294967296)) && ((Nat.land (if (env[198]! % 18446744073709551616) >= 64 then 0 else (env[195]! % 18446744073709551616) / 2 ^ (env[198]! % 18446744073709551616)) 1) == 1) && ((env[198]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && cse10 && ((((env[201]! % 18446744073709551616) / 1) % 4294967296) > (env[196]! % 4294967296)) && ((env[201]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && cse10 && ((((env[201]! % 18446744073709551616) / 1) % 4294967296) > (env[196]! % 4294967296)) && ((Nat.land (if (env[201]! % 18446744073709551616) >= 64 then 0 else (env[195]! % 18446744073709551616) / 2 ^ (env[201]! % 18446744073709551616)) 1) == 1) && ((env[201]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && cse10 && ((((env[203]! % 18446744073709551616) / 1) % 4294967296) > (env[196]! % 4294967296)) && ((env[203]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && cse10 && ((((env[203]! % 18446744073709551616) / 1) % 4294967296) > (env[196]! % 4294967296)) && ((Nat.land (if (env[203]! % 18446744073709551616) >= 64 then 0 else (env[195]! % 18446744073709551616) / 2 ^ (env[203]! % 18446744073709551616)) 1) == 1) && ((env[203]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && cse10 && ((((env[205]! % 18446744073709551616) / 1) % 4294967296) > (env[196]! % 4294967296)) && ((env[205]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && cse10 && ((((env[205]! % 18446744073709551616) / 1) % 4294967296) > (env[196]! % 4294967296)) && ((Nat.land (if (env[205]! % 18446744073709551616) >= 64 then 0 else (env[195]! % 18446744073709551616) / 2 ^ (env[205]! % 18446744073709551616)) 1) == 1) && ((env[205]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && cse10 && (!((env[206]! % 18446744073709551616) == 0)) && ((env[211]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && cse10 && (!((env[206]! % 18446744073709551616) == 0)) && ((env[218]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && cse10 && (!((env[206]! % 18446744073709551616) == 0)) && ((env[224]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && cse10 && (!((env[206]! % 18446744073709551616) == 0)) && ((env[230]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && cse10 && cse3 && ((env[240]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && cse10 && cse3 && ((env[248]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && cse10 && cse3 && ((env[254]! % 18446744073709551616) >= 64)) || ((env[38]! != 0) && cse10 && cse3 && ((env[260]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && (0 >= 4)) || ((env[39]! != 0) && (env[58]! != 0) && ((env[268]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && (1 >= 4)) || ((env[39]! != 0) && (env[65]! != 0) && ((env[270]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && (2 >= 4)) || ((env[39]! != 0) && (env[72]! != 0) && ((env[272]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && (3 >= 4)) || ((env[39]! != 0) && (env[79]! != 0) && ((env[274]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && cse10 && ((((env[280]! % 18446744073709551616) / 1) % 4294967296) > (env[278]! % 4294967296)) && ((env[280]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && cse10 && ((((env[280]! % 18446744073709551616) / 1) % 4294967296) > (env[278]! % 4294967296)) && ((Nat.land (if (env[280]! % 18446744073709551616) >= 64 then 0 else (env[277]! % 18446744073709551616) / 2 ^ (env[280]! % 18446744073709551616)) 1) == 1) && ((env[280]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && cse10 && ((((env[283]! % 18446744073709551616) / 1) % 4294967296) > (env[278]! % 4294967296)) && ((env[283]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && cse10 && ((((env[283]! % 18446744073709551616) / 1) % 4294967296) > (env[278]! % 4294967296)) && ((Nat.land (if (env[283]! % 18446744073709551616) >= 64 then 0 else (env[277]! % 18446744073709551616) / 2 ^ (env[283]! % 18446744073709551616)) 1) == 1) && ((env[283]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && cse10 && ((((env[285]! % 18446744073709551616) / 1) % 4294967296) > (env[278]! % 4294967296)) && ((env[285]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && cse10 && ((((env[285]! % 18446744073709551616) / 1) % 4294967296) > (env[278]! % 4294967296)) && ((Nat.land (if (env[285]! % 18446744073709551616) >= 64 then 0 else (env[277]! % 18446744073709551616) / 2 ^ (env[285]! % 18446744073709551616)) 1) == 1) && ((env[285]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && cse10 && ((((env[287]! % 18446744073709551616) / 1) % 4294967296) > (env[278]! % 4294967296)) && ((env[287]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && cse10 && ((((env[287]! % 18446744073709551616) / 1) % 4294967296) > (env[278]! % 4294967296)) && ((Nat.land (if (env[287]! % 18446744073709551616) >= 64 then 0 else (env[277]! % 18446744073709551616) / 2 ^ (env[287]! % 18446744073709551616)) 1) == 1) && ((env[287]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && cse10 && (!((env[288]! % 18446744073709551616) == 0)) && ((env[293]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && cse10 && (!((env[288]! % 18446744073709551616) == 0)) && ((env[300]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && cse10 && (!((env[288]! % 18446744073709551616) == 0)) && ((env[306]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && cse10 && (!((env[288]! % 18446744073709551616) == 0)) && ((env[312]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && cse10 && cse2 && ((env[322]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && cse10 && cse2 && ((env[330]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && cse10 && cse2 && ((env[336]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && cse10 && cse2 && ((env[342]! % 18446744073709551616) >= 64)) || ((env[39]! != 0) && ((env[349]! % 4294967296) >= 64)) || ((env[39]! != 0) && cse8 && ((env[349]! % 4294967296) >= 4)) || ((env[40]! != 0) && (0 >= 4)) || ((env[40]! != 0) && (env[58]! != 0) && ((env[351]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && (1 >= 4)) || ((env[40]! != 0) && (env[65]! != 0) && ((env[353]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && (2 >= 4)) || ((env[40]! != 0) && (env[72]! != 0) && ((env[355]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && (3 >= 4)) || ((env[40]! != 0) && (env[79]! != 0) && ((env[357]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && (2 > 1) && (!((env[43]! % 4294967296) == 0)) && ((env[45]! % 4294967296) >= 64)) || ((env[40]! != 0) && cse10 && ((((env[363]! % 18446744073709551616) / 1) % 4294967296) > (env[361]! % 4294967296)) && ((env[363]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && cse10 && ((((env[363]! % 18446744073709551616) / 1) % 4294967296) > (env[361]! % 4294967296)) && ((Nat.land (if (env[363]! % 18446744073709551616) >= 64 then 0 else (env[360]! % 18446744073709551616) / 2 ^ (env[363]! % 18446744073709551616)) 1) == 1) && ((env[363]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && cse10 && ((((env[366]! % 18446744073709551616) / 1) % 4294967296) > (env[361]! % 4294967296)) && ((env[366]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && cse10 && ((((env[366]! % 18446744073709551616) / 1) % 4294967296) > (env[361]! % 4294967296)) && ((Nat.land (if (env[366]! % 18446744073709551616) >= 64 then 0 else (env[360]! % 18446744073709551616) / 2 ^ (env[366]! % 18446744073709551616)) 1) == 1) && ((env[366]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && cse10 && ((((env[368]! % 18446744073709551616) / 1) % 4294967296) > (env[361]! % 4294967296)) && ((env[368]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && cse10 && ((((env[368]! % 18446744073709551616) / 1) % 4294967296) > (env[361]! % 4294967296)) && ((Nat.land (if (env[368]! % 18446744073709551616) >= 64 then 0 else (env[360]! % 18446744073709551616) / 2 ^ (env[368]! % 18446744073709551616)) 1) == 1) && ((env[368]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && cse10 && ((((env[370]! % 18446744073709551616) / 1) % 4294967296) > (env[361]! % 4294967296)) && ((env[370]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && cse10 && ((((env[370]! % 18446744073709551616) / 1) % 4294967296) > (env[361]! % 4294967296)) && ((Nat.land (if (env[370]! % 18446744073709551616) >= 64 then 0 else (env[360]! % 18446744073709551616) / 2 ^ (env[370]! % 18446744073709551616)) 1) == 1) && ((env[370]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && cse10 && (!((env[371]! % 18446744073709551616) == 0)) && ((env[376]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && cse10 && (!((env[371]! % 18446744073709551616) == 0)) && ((env[383]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && cse10 && (!((env[371]! % 18446744073709551616) == 0)) && ((env[389]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && cse10 && (!((env[371]! % 18446744073709551616) == 0)) && ((env[395]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && cse10 && cse1 && ((env[405]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && cse10 && cse1 && ((env[413]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && cse10 && cse1 && ((env[419]! % 18446744073709551616) >= 64)) || ((env[40]! != 0) && cse10 && cse1 && ((env[425]! % 18446744073709551616) >= 64))) then 1 else 0), (if (((env[25]! != 0) && (env[47]! != 0) && (!(env[48]! != 0))) || ((env[28]! != 0) && (env[49]! != 0) && (!(env[50]! != 0))) || ((env[31]! != 0) && (env[51]! != 0) && (!(env[52]! != 0))) || ((env[34]! != 0) && (env[53]! != 0) && (!(env[54]! != 0))) || (cse9 && cse13) || (cse9 && (env[37]! != 0) && (cse13 || (if ((env[166]! % 4294967296) == 0) then (env[59]! != 0) else (if ((env[166]! % 4294967296) == 1) then (env[66]! != 0) else (if ((env[166]! % 4294967296) == 2) then (env[73]! != 0) else (env[80]! != 0)))))) || ((env[39]! != 0) && cse8 && (!(if ((env[349]! % 4294967296) == 0) then (env[58]! != 0) else (if ((env[349]! % 4294967296) == 1) then (env[65]! != 0) else (if ((env[349]! % 4294967296) == 2) then (env[72]! != 0) else (env[79]! != 0))))))) then 1 else 0)], (((!(env[25]! != 0)) || (!(env[47]! != 0)) || (env[48]! != 0)) && ((!(env[28]! != 0)) || (!(env[49]! != 0)) || (env[50]! != 0)) && ((!(env[31]! != 0)) || (!(env[51]! != 0)) || (env[52]! != 0)) && ((!(env[34]! != 0)) || (!(env[53]! != 0)) || (env[54]! != 0))))
private def ChiselLockingRrArbiterCL_body4_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x185 := 0
  let x186 := 0
  let x187 := (if ((reads[7]! != 0) && (reads[0]! != 0)) then (Nat.lor (Nat.land x185 (18446744073709551615 - (if x186 >= 64 then 0 else (1 * 2 ^ x186) % 18446744073709551616))) (if x186 >= 64 then 0 else (1 * 2 ^ x186) % 18446744073709551616)) else x185)
  let x188 := (if (reads[7]! != 0) then ((x186 + 1) % 18446744073709551616) else x186)
  let x189 := (if ((reads[7]! != 0) && (reads[1]! != 0)) then (Nat.lor (Nat.land x187 (18446744073709551615 - (if x188 >= 64 then 0 else (1 * 2 ^ x188) % 18446744073709551616))) (if x188 >= 64 then 0 else (1 * 2 ^ x188) % 18446744073709551616)) else x187)
  let x190 := (if (reads[7]! != 0) then ((x188 + 1) % 18446744073709551616) else x188)
  let x191 := (if ((reads[7]! != 0) && (reads[2]! != 0)) then (Nat.lor (Nat.land x189 (18446744073709551615 - (if x190 >= 64 then 0 else (1 * 2 ^ x190) % 18446744073709551616))) (if x190 >= 64 then 0 else (1 * 2 ^ x190) % 18446744073709551616)) else x189)
  let x192 := (if (reads[7]! != 0) then ((x190 + 1) % 18446744073709551616) else x190)
  let x193 := (if ((reads[7]! != 0) && (reads[3]! != 0)) then (Nat.lor (Nat.land x191 (18446744073709551615 - (if x192 >= 64 then 0 else (1 * 2 ^ x192) % 18446744073709551616))) (if x192 >= 64 then 0 else (1 * 2 ^ x192) % 18446744073709551616)) else x191)
  let x195 := x193
  let x196 := (reads[4]! % 4294967296)
  let x197 := 0
  let x198 := 0
  let x97 := ((2 > 1) && (!((reads[5]! % 4294967296) == 0)))
  let x98 := (!x97)
  let x199 := (if ((reads[7]! != 0) && x98 && (((x198 / 1) % 4294967296) > x196) && ((Nat.land (if x198 >= 64 then 0 else x195 / 2 ^ x198) 1) == 1)) then (Nat.lor (Nat.land x197 (18446744073709551615 - (if x198 >= 64 then 0 else (1 * 2 ^ x198) % 18446744073709551616))) (if x198 >= 64 then 0 else (1 * 2 ^ x198) % 18446744073709551616)) else x197)
  let x111 := ((reads[7]! != 0) && x98)
  let x201 := (if x111 then ((x198 + 1) % 18446744073709551616) else x198)
  let x202 := (if ((reads[7]! != 0) && x98 && (((x201 / 1) % 4294967296) > x196) && ((Nat.land (if x201 >= 64 then 0 else x195 / 2 ^ x201) 1) == 1)) then (Nat.lor (Nat.land x199 (18446744073709551615 - (if x201 >= 64 then 0 else (1 * 2 ^ x201) % 18446744073709551616))) (if x201 >= 64 then 0 else (1 * 2 ^ x201) % 18446744073709551616)) else x199)
  let x203 := (if x111 then ((x201 + 1) % 18446744073709551616) else x201)
  let x204 := (if ((reads[7]! != 0) && x98 && (((x203 / 1) % 4294967296) > x196) && ((Nat.land (if x203 >= 64 then 0 else x195 / 2 ^ x203) 1) == 1)) then (Nat.lor (Nat.land x202 (18446744073709551615 - (if x203 >= 64 then 0 else (1 * 2 ^ x203) % 18446744073709551616))) (if x203 >= 64 then 0 else (1 * 2 ^ x203) % 18446744073709551616)) else x202)
  let x205 := (if x111 then ((x203 + 1) % 18446744073709551616) else x203)
  let x206 := (if ((reads[7]! != 0) && x98 && (((x205 / 1) % 4294967296) > x196) && ((Nat.land (if x205 >= 64 then 0 else x195 / 2 ^ x205) 1) == 1)) then (Nat.lor (Nat.land x204 (18446744073709551615 - (if x205 >= 64 then 0 else (1 * 2 ^ x205) % 18446744073709551616))) (if x205 >= 64 then 0 else (1 * 2 ^ x205) % 18446744073709551616)) else x204)
  let x208 := x206
  let x209 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x210 := false
  let x211 := 0
  let x112 := (Nat.land (if x211 >= 64 then 0 else x208 / 2 ^ x211) 1)
  let x113 := (x112 == 1)
  let x116 := ((reads[7]! != 0) && x98 && (!(x206 == 0)) && x113 && (!x210))
  let x215 := (if x116 then ((x211 / 1) % 4294967296) else x209)
  let x216 := (if x116 then true else x210)
  let x118 := ((reads[7]! != 0) && x98 && (!(x206 == 0)))
  let x218 := (if x118 then ((x211 + 1) % 18446744073709551616) else x211)
  let x119 := (Nat.land (if x218 >= 64 then 0 else x208 / 2 ^ x218) 1)
  let x120 := (x119 == 1)
  let x124 := ((reads[7]! != 0) && x98 && (!(x206 == 0)) && x120 && (!x216))
  let x222 := (if x124 then ((x218 / 1) % 4294967296) else x215)
  let x223 := (if x124 then true else x216)
  let x224 := (if x118 then ((x218 + 1) % 18446744073709551616) else x218)
  let x125 := (Nat.land (if x224 >= 64 then 0 else x208 / 2 ^ x224) 1)
  let x126 := (x125 == 1)
  let x130 := ((reads[7]! != 0) && x98 && (!(x206 == 0)) && x126 && (!x223))
  let x228 := (if x130 then ((x224 / 1) % 4294967296) else x222)
  let x229 := (if x130 then true else x223)
  let x230 := (if x118 then ((x224 + 1) % 18446744073709551616) else x224)
  let x234 := (if ((reads[7]! != 0) && x98 && (!(x206 == 0)) && ((Nat.land (if x230 >= 64 then 0 else x208 / 2 ^ x230) 1) == 1) && (!x229)) then ((x230 / 1) % 4294967296) else x228)
  let x237 := x195
  env |>.push x185 |>.push x186 |>.push x187 |>.push x188 |>.push x189 |>.push x190 |>.push x191 |>.push x192 |>.push x193 |>.push x195 |>.push x196 |>.push x197 |>.push x198 |>.push (if x97 then 1 else 0) |>.push (if x98 then 1 else 0) |>.push x199 |>.push (if x111 then 1 else 0) |>.push x201 |>.push x202 |>.push x203 |>.push x204 |>.push x205 |>.push x206 |>.push x208 |>.push x209 |>.push (if x210 then 1 else 0) |>.push x211 |>.push x112 |>.push (if x113 then 1 else 0) |>.push (if x116 then 1 else 0) |>.push x215 |>.push (if x216 then 1 else 0) |>.push (if x118 then 1 else 0) |>.push x218 |>.push x119 |>.push (if x120 then 1 else 0) |>.push (if x124 then 1 else 0) |>.push x222 |>.push (if x223 then 1 else 0) |>.push x224 |>.push x125 |>.push (if x126 then 1 else 0) |>.push (if x130 then 1 else 0) |>.push x228 |>.push (if x229 then 1 else 0) |>.push x230 |>.push x234 |>.push x237
private def ChiselLockingRrArbiterCL_body4_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x238 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x239 := false
  let x240 := 0
  let x131 := (Nat.land (if x240 >= 64 then 0 else (env[47]! % 18446744073709551616) / 2 ^ x240) 1)
  let x132 := (!(!((env[22]! % 18446744073709551616) == 0)))
  let x140 := (x131 == 1)
  let x141 := ((reads[7]! != 0) && (env[14]! != 0) && x132 && x140 && (!x239))
  let x245 := (if x141 then ((x240 / 1) % 4294967296) else x238)
  let x246 := (if x141 then true else x239)
  let x142 := ((reads[7]! != 0) && (env[14]! != 0) && x132)
  let x248 := (if x142 then ((x240 + 1) % 18446744073709551616) else x240)
  let x143 := (Nat.land (if x248 >= 64 then 0 else (env[47]! % 18446744073709551616) / 2 ^ x248) 1)
  let x146 := (x143 == 1)
  let x148 := ((reads[7]! != 0) && (env[14]! != 0) && x132 && x146 && (!x246))
  let x252 := (if x148 then ((x248 / 1) % 4294967296) else x245)
  let x253 := (if x148 then true else x246)
  let x254 := (if x142 then ((x248 + 1) % 18446744073709551616) else x248)
  let x149 := (Nat.land (if x254 >= 64 then 0 else (env[47]! % 18446744073709551616) / 2 ^ x254) 1)
  let x150 := (x149 == 1)
  let x154 := ((reads[7]! != 0) && (env[14]! != 0) && x132 && x150 && (!x253))
  let x258 := (if x154 then ((x254 / 1) % 4294967296) else x252)
  let x259 := (if x154 then true else x253)
  let x260 := (if x142 then ((x254 + 1) % 18446744073709551616) else x254)
  let x264 := (if ((reads[7]! != 0) && (env[14]! != 0) && x132 && ((Nat.land (if x260 >= 64 then 0 else (env[47]! % 18446744073709551616) / 2 ^ x260) 1) == 1) && (!x259)) then ((x260 / 1) % 4294967296) else x258)
  env |>.push x238 |>.push (if x239 then 1 else 0) |>.push x240 |>.push x131 |>.push (if x132 then 1 else 0) |>.push (if x140 then 1 else 0) |>.push (if x141 then 1 else 0) |>.push x245 |>.push (if x246 then 1 else 0) |>.push (if x142 then 1 else 0) |>.push x248 |>.push x143 |>.push (if x146 then 1 else 0) |>.push (if x148 then 1 else 0) |>.push x252 |>.push (if x253 then 1 else 0) |>.push x254 |>.push x149 |>.push (if x150 then 1 else 0) |>.push (if x154 then 1 else 0) |>.push x258 |>.push (if x259 then 1 else 0) |>.push x260 |>.push x264
private def ChiselLockingRrArbiterCL_body6_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x267 := 0
  let x268 := 0
  let x269 := (if ((reads[11]! != 0) && (reads[0]! != 0)) then (Nat.lor (Nat.land x267 (18446744073709551615 - (if x268 >= 64 then 0 else (1 * 2 ^ x268) % 18446744073709551616))) (if x268 >= 64 then 0 else (1 * 2 ^ x268) % 18446744073709551616)) else x267)
  let x270 := (if (reads[11]! != 0) then ((x268 + 1) % 18446744073709551616) else x268)
  let x271 := (if ((reads[11]! != 0) && (reads[2]! != 0)) then (Nat.lor (Nat.land x269 (18446744073709551615 - (if x270 >= 64 then 0 else (1 * 2 ^ x270) % 18446744073709551616))) (if x270 >= 64 then 0 else (1 * 2 ^ x270) % 18446744073709551616)) else x269)
  let x272 := (if (reads[11]! != 0) then ((x270 + 1) % 18446744073709551616) else x270)
  let x273 := (if ((reads[11]! != 0) && (reads[4]! != 0)) then (Nat.lor (Nat.land x271 (18446744073709551615 - (if x272 >= 64 then 0 else (1 * 2 ^ x272) % 18446744073709551616))) (if x272 >= 64 then 0 else (1 * 2 ^ x272) % 18446744073709551616)) else x271)
  let x274 := (if (reads[11]! != 0) then ((x272 + 1) % 18446744073709551616) else x272)
  let x275 := (if ((reads[11]! != 0) && (reads[6]! != 0)) then (Nat.lor (Nat.land x273 (18446744073709551615 - (if x274 >= 64 then 0 else (1 * 2 ^ x274) % 18446744073709551616))) (if x274 >= 64 then 0 else (1 * 2 ^ x274) % 18446744073709551616)) else x273)
  let x277 := x275
  let x278 := (reads[8]! % 4294967296)
  let x279 := 0
  let x280 := 0
  let x97 := ((2 > 1) && (!((reads[9]! % 4294967296) == 0)))
  let x98 := (!x97)
  let x281 := (if ((reads[11]! != 0) && x98 && (((x280 / 1) % 4294967296) > x278) && ((Nat.land (if x280 >= 64 then 0 else x277 / 2 ^ x280) 1) == 1)) then (Nat.lor (Nat.land x279 (18446744073709551615 - (if x280 >= 64 then 0 else (1 * 2 ^ x280) % 18446744073709551616))) (if x280 >= 64 then 0 else (1 * 2 ^ x280) % 18446744073709551616)) else x279)
  let x111 := ((reads[11]! != 0) && x98)
  let x283 := (if x111 then ((x280 + 1) % 18446744073709551616) else x280)
  let x284 := (if ((reads[11]! != 0) && x98 && (((x283 / 1) % 4294967296) > x278) && ((Nat.land (if x283 >= 64 then 0 else x277 / 2 ^ x283) 1) == 1)) then (Nat.lor (Nat.land x281 (18446744073709551615 - (if x283 >= 64 then 0 else (1 * 2 ^ x283) % 18446744073709551616))) (if x283 >= 64 then 0 else (1 * 2 ^ x283) % 18446744073709551616)) else x281)
  let x285 := (if x111 then ((x283 + 1) % 18446744073709551616) else x283)
  let x286 := (if ((reads[11]! != 0) && x98 && (((x285 / 1) % 4294967296) > x278) && ((Nat.land (if x285 >= 64 then 0 else x277 / 2 ^ x285) 1) == 1)) then (Nat.lor (Nat.land x284 (18446744073709551615 - (if x285 >= 64 then 0 else (1 * 2 ^ x285) % 18446744073709551616))) (if x285 >= 64 then 0 else (1 * 2 ^ x285) % 18446744073709551616)) else x284)
  let x287 := (if x111 then ((x285 + 1) % 18446744073709551616) else x285)
  let x288 := (if ((reads[11]! != 0) && x98 && (((x287 / 1) % 4294967296) > x278) && ((Nat.land (if x287 >= 64 then 0 else x277 / 2 ^ x287) 1) == 1)) then (Nat.lor (Nat.land x286 (18446744073709551615 - (if x287 >= 64 then 0 else (1 * 2 ^ x287) % 18446744073709551616))) (if x287 >= 64 then 0 else (1 * 2 ^ x287) % 18446744073709551616)) else x286)
  let x290 := x288
  let x291 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x292 := false
  let x293 := 0
  let x112 := (Nat.land (if x293 >= 64 then 0 else x290 / 2 ^ x293) 1)
  let x113 := (x112 == 1)
  let x116 := ((reads[11]! != 0) && x98 && (!(x288 == 0)) && x113 && (!x292))
  let x297 := (if x116 then ((x293 / 1) % 4294967296) else x291)
  let x298 := (if x116 then true else x292)
  let x118 := ((reads[11]! != 0) && x98 && (!(x288 == 0)))
  let x300 := (if x118 then ((x293 + 1) % 18446744073709551616) else x293)
  let x119 := (Nat.land (if x300 >= 64 then 0 else x290 / 2 ^ x300) 1)
  let x120 := (x119 == 1)
  let x124 := ((reads[11]! != 0) && x98 && (!(x288 == 0)) && x120 && (!x298))
  let x304 := (if x124 then ((x300 / 1) % 4294967296) else x297)
  let x305 := (if x124 then true else x298)
  let x306 := (if x118 then ((x300 + 1) % 18446744073709551616) else x300)
  let x125 := (Nat.land (if x306 >= 64 then 0 else x290 / 2 ^ x306) 1)
  let x126 := (x125 == 1)
  let x130 := ((reads[11]! != 0) && x98 && (!(x288 == 0)) && x126 && (!x305))
  let x310 := (if x130 then ((x306 / 1) % 4294967296) else x304)
  let x311 := (if x130 then true else x305)
  let x312 := (if x118 then ((x306 + 1) % 18446744073709551616) else x306)
  let x316 := (if ((reads[11]! != 0) && x98 && (!(x288 == 0)) && ((Nat.land (if x312 >= 64 then 0 else x290 / 2 ^ x312) 1) == 1) && (!x311)) then ((x312 / 1) % 4294967296) else x310)
  let x319 := x277
  env |>.push x267 |>.push x268 |>.push x269 |>.push x270 |>.push x271 |>.push x272 |>.push x273 |>.push x274 |>.push x275 |>.push x277 |>.push x278 |>.push x279 |>.push x280 |>.push (if x97 then 1 else 0) |>.push (if x98 then 1 else 0) |>.push x281 |>.push (if x111 then 1 else 0) |>.push x283 |>.push x284 |>.push x285 |>.push x286 |>.push x287 |>.push x288 |>.push x290 |>.push x291 |>.push (if x292 then 1 else 0) |>.push x293 |>.push x112 |>.push (if x113 then 1 else 0) |>.push (if x116 then 1 else 0) |>.push x297 |>.push (if x298 then 1 else 0) |>.push (if x118 then 1 else 0) |>.push x300 |>.push x119 |>.push (if x120 then 1 else 0) |>.push (if x124 then 1 else 0) |>.push x304 |>.push (if x305 then 1 else 0) |>.push x306 |>.push x125 |>.push (if x126 then 1 else 0) |>.push (if x130 then 1 else 0) |>.push x310 |>.push (if x311 then 1 else 0) |>.push x312 |>.push x316 |>.push x319
private def ChiselLockingRrArbiterCL_body6_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x320 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x321 := false
  let x322 := 0
  let x131 := (Nat.land (if x322 >= 64 then 0 else (env[47]! % 18446744073709551616) / 2 ^ x322) 1)
  let x132 := (!(!((env[22]! % 18446744073709551616) == 0)))
  let x140 := (x131 == 1)
  let x141 := ((reads[11]! != 0) && (env[14]! != 0) && x132 && x140 && (!x321))
  let x327 := (if x141 then ((x322 / 1) % 4294967296) else x320)
  let x328 := (if x141 then true else x321)
  let x142 := ((reads[11]! != 0) && (env[14]! != 0) && x132)
  let x330 := (if x142 then ((x322 + 1) % 18446744073709551616) else x322)
  let x143 := (Nat.land (if x330 >= 64 then 0 else (env[47]! % 18446744073709551616) / 2 ^ x330) 1)
  let x146 := (x143 == 1)
  let x148 := ((reads[11]! != 0) && (env[14]! != 0) && x132 && x146 && (!x328))
  let x334 := (if x148 then ((x330 / 1) % 4294967296) else x327)
  let x335 := (if x148 then true else x328)
  let x336 := (if x142 then ((x330 + 1) % 18446744073709551616) else x330)
  let x149 := (Nat.land (if x336 >= 64 then 0 else (env[47]! % 18446744073709551616) / 2 ^ x336) 1)
  let x150 := (x149 == 1)
  let x154 := ((reads[11]! != 0) && (env[14]! != 0) && x132 && x150 && (!x335))
  let x340 := (if x154 then ((x336 / 1) % 4294967296) else x334)
  let x341 := (if x154 then true else x335)
  let x342 := (if x142 then ((x336 + 1) % 18446744073709551616) else x336)
  let x346 := (if ((reads[11]! != 0) && (env[14]! != 0) && x132 && ((Nat.land (if x342 >= 64 then 0 else (env[47]! % 18446744073709551616) / 2 ^ x342) 1) == 1) && (!x341)) then ((x342 / 1) % 4294967296) else x340)
  let x349 := (if (env[13]! != 0) then (reads[10]! % 4294967296) else (if (!((env[22]! % 18446744073709551616) == 0)) then (env[46]! % 4294967296) else x346))
  env |>.push x320 |>.push (if x321 then 1 else 0) |>.push x322 |>.push x131 |>.push (if x132 then 1 else 0) |>.push (if x140 then 1 else 0) |>.push (if x141 then 1 else 0) |>.push x327 |>.push (if x328 then 1 else 0) |>.push (if x142 then 1 else 0) |>.push x330 |>.push x143 |>.push (if x146 then 1 else 0) |>.push (if x148 then 1 else 0) |>.push x334 |>.push (if x335 then 1 else 0) |>.push x336 |>.push x149 |>.push (if x150 then 1 else 0) |>.push (if x154 then 1 else 0) |>.push x340 |>.push (if x341 then 1 else 0) |>.push x342 |>.push x346 |>.push x349
private def ChiselLockingRrArbiterCL_body7_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x83 := 0
  let x84 := 0
  let x85 := (if (reads[0]! != 0) then (Nat.lor (Nat.land x83 (18446744073709551615 - (if x84 >= 64 then 0 else (1 * 2 ^ x84) % 18446744073709551616))) (if x84 >= 64 then 0 else (1 * 2 ^ x84) % 18446744073709551616)) else x83)
  let x86 := ((x84 + 1) % 18446744073709551616)
  let x87 := (if (reads[3]! != 0) then (Nat.lor (Nat.land x85 (18446744073709551615 - (if x86 >= 64 then 0 else (1 * 2 ^ x86) % 18446744073709551616))) (if x86 >= 64 then 0 else (1 * 2 ^ x86) % 18446744073709551616)) else x85)
  let x88 := ((x86 + 1) % 18446744073709551616)
  let x89 := (if (reads[6]! != 0) then (Nat.lor (Nat.land x87 (18446744073709551615 - (if x88 >= 64 then 0 else (1 * 2 ^ x88) % 18446744073709551616))) (if x88 >= 64 then 0 else (1 * 2 ^ x88) % 18446744073709551616)) else x87)
  let x90 := ((x88 + 1) % 18446744073709551616)
  let x91 := (if (reads[9]! != 0) then (Nat.lor (Nat.land x89 (18446744073709551615 - (if x90 >= 64 then 0 else (1 * 2 ^ x90) % 18446744073709551616))) (if x90 >= 64 then 0 else (1 * 2 ^ x90) % 18446744073709551616)) else x89)
  let x93 := x91
  let x94 := (reads[12]! % 4294967296)
  let x95 := 0
  let x96 := 0
  let x97 := ((2 > 1) && (!((reads[15]! % 4294967296) == 0)))
  let x98 := (!x97)
  let x99 := (if (x98 && (((x96 / 1) % 4294967296) > x94) && ((Nat.land (if x96 >= 64 then 0 else x93 / 2 ^ x96) 1) == 1)) then (Nat.lor (Nat.land x95 (18446744073709551615 - (if x96 >= 64 then 0 else (1 * 2 ^ x96) % 18446744073709551616))) (if x96 >= 64 then 0 else (1 * 2 ^ x96) % 18446744073709551616)) else x95)
  let x100 := (if x98 then ((x96 + 1) % 18446744073709551616) else x96)
  let x101 := (if (x98 && (((x100 / 1) % 4294967296) > x94) && ((Nat.land (if x100 >= 64 then 0 else x93 / 2 ^ x100) 1) == 1)) then (Nat.lor (Nat.land x99 (18446744073709551615 - (if x100 >= 64 then 0 else (1 * 2 ^ x100) % 18446744073709551616))) (if x100 >= 64 then 0 else (1 * 2 ^ x100) % 18446744073709551616)) else x99)
  let x102 := (if x98 then ((x100 + 1) % 18446744073709551616) else x100)
  let x103 := (if (x98 && (((x102 / 1) % 4294967296) > x94) && ((Nat.land (if x102 >= 64 then 0 else x93 / 2 ^ x102) 1) == 1)) then (Nat.lor (Nat.land x101 (18446744073709551615 - (if x102 >= 64 then 0 else (1 * 2 ^ x102) % 18446744073709551616))) (if x102 >= 64 then 0 else (1 * 2 ^ x102) % 18446744073709551616)) else x101)
  let x104 := (if x98 then ((x102 + 1) % 18446744073709551616) else x102)
  let x105 := (if (x98 && (((x104 / 1) % 4294967296) > x94) && ((Nat.land (if x104 >= 64 then 0 else x93 / 2 ^ x104) 1) == 1)) then (Nat.lor (Nat.land x103 (18446744073709551615 - (if x104 >= 64 then 0 else (1 * 2 ^ x104) % 18446744073709551616))) (if x104 >= 64 then 0 else (1 * 2 ^ x104) % 18446744073709551616)) else x103)
  let x107 := x105
  let x108 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x109 := false
  let x110 := 0
  let x111 := (Nat.land (if x110 >= 64 then 0 else x107 / 2 ^ x110) 1)
  let x112 := (x111 == 1)
  let x113 := (x98 && (!(x105 == 0)) && x112 && (!x109))
  let x114 := (if x113 then ((x110 / 1) % 4294967296) else x108)
  let x115 := (if x113 then true else x109)
  let x116 := (x98 && (!(x105 == 0)))
  let x117 := (if x116 then ((x110 + 1) % 18446744073709551616) else x110)
  let x118 := (Nat.land (if x117 >= 64 then 0 else x107 / 2 ^ x117) 1)
  let x119 := (x118 == 1)
  let x120 := (x98 && (!(x105 == 0)) && x119 && (!x115))
  let x121 := (if x120 then ((x117 / 1) % 4294967296) else x114)
  let x122 := (if x120 then true else x115)
  let x123 := (if x116 then ((x117 + 1) % 18446744073709551616) else x117)
  let x124 := (Nat.land (if x123 >= 64 then 0 else x107 / 2 ^ x123) 1)
  let x125 := (x124 == 1)
  let x126 := (x98 && (!(x105 == 0)) && x125 && (!x122))
  let x127 := (if x126 then ((x123 / 1) % 4294967296) else x121)
  let x128 := (if x126 then true else x122)
  let x129 := (if x116 then ((x123 + 1) % 18446744073709551616) else x123)
  let x133 := (if (x98 && (!(x105 == 0)) && ((Nat.land (if x129 >= 64 then 0 else x107 / 2 ^ x129) 1) == 1) && (!x128)) then ((x129 / 1) % 4294967296) else x127)
  let x136 := x93
  let x137 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  env |>.push x83 |>.push x84 |>.push x85 |>.push x86 |>.push x87 |>.push x88 |>.push x89 |>.push x90 |>.push x91 |>.push x93 |>.push x94 |>.push x95 |>.push x96 |>.push (if x97 then 1 else 0) |>.push (if x98 then 1 else 0) |>.push x99 |>.push x100 |>.push x101 |>.push x102 |>.push x103 |>.push x104 |>.push x105 |>.push x107 |>.push x108 |>.push (if x109 then 1 else 0) |>.push x110 |>.push x111 |>.push (if x112 then 1 else 0) |>.push (if x113 then 1 else 0) |>.push x114 |>.push (if x115 then 1 else 0) |>.push (if x116 then 1 else 0) |>.push x117 |>.push x118 |>.push (if x119 then 1 else 0) |>.push (if x120 then 1 else 0) |>.push x121 |>.push (if x122 then 1 else 0) |>.push x123 |>.push x124 |>.push (if x125 then 1 else 0) |>.push (if x126 then 1 else 0) |>.push x127 |>.push (if x128 then 1 else 0) |>.push x129 |>.push x133 |>.push x136 |>.push x137
private def ChiselLockingRrArbiterCL_body7_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x138 := false
  let x139 := 0
  let x130 := (Nat.land (if x139 >= 64 then 0 else (env[46]! % 18446744073709551616) / 2 ^ x139) 1)
  let x131 := (!(!((env[21]! % 18446744073709551616) == 0)))
  let x132 := (x130 == 1)
  let x140 := ((env[14]! != 0) && x131 && x132 && (!x138))
  let x144 := (if x140 then ((x139 / 1) % 4294967296) else (env[47]! % 4294967296))
  let x145 := (if x140 then true else x138)
  let x141 := ((env[14]! != 0) && x131)
  let x147 := (if x141 then ((x139 + 1) % 18446744073709551616) else x139)
  let x142 := (Nat.land (if x147 >= 64 then 0 else (env[46]! % 18446744073709551616) / 2 ^ x147) 1)
  let x143 := (x142 == 1)
  let x146 := ((env[14]! != 0) && x131 && x143 && (!x145))
  let x151 := (if x146 then ((x147 / 1) % 4294967296) else x144)
  let x152 := (if x146 then true else x145)
  let x153 := (if x141 then ((x147 + 1) % 18446744073709551616) else x147)
  let x148 := (Nat.land (if x153 >= 64 then 0 else (env[46]! % 18446744073709551616) / 2 ^ x153) 1)
  let x149 := (x148 == 1)
  let x150 := ((env[14]! != 0) && x131 && x149 && (!x152))
  let x157 := (if x150 then ((x153 / 1) % 4294967296) else x151)
  let x158 := (if x150 then true else x152)
  let x159 := (if x141 then ((x153 + 1) % 18446744073709551616) else x153)
  let x163 := (if ((env[14]! != 0) && x131 && ((Nat.land (if x159 >= 64 then 0 else (env[46]! % 18446744073709551616) / 2 ^ x159) 1) == 1) && (!x158)) then ((x159 / 1) % 4294967296) else x157)
  let x166 := (if (env[13]! != 0) then (reads[18]! % 4294967296) else (if (!((env[21]! % 18446744073709551616) == 0)) then (env[45]! % 4294967296) else x163))
  let x168 := (if (x166 == 0) then (reads[2]! != 0) else (if (x166 == 1) then (reads[5]! != 0) else (if (x166 == 2) then (reads[8]! != 0) else (reads[11]! != 0))))
  let x154 := (Nat.land (if x166 >= 64 then 0 else (env[8]! % 18446744073709551616) / 2 ^ x166) 1)
  let x155 := (x154 == 1)
  let x173 := (if (x155 && (reads[21]! != 0) && (x166 == 0)) then true else (reads[1]! != 0))
  let x174 := (if (x155 && (reads[21]! != 0) && (x166 == 1)) then true else (reads[4]! != 0))
  let x175 := (if (x155 && (reads[21]! != 0) && (x166 == 2)) then true else (reads[7]! != 0))
  let x176 := (if (x155 && (reads[21]! != 0) && (x166 == 3)) then true else (reads[10]! != 0))
  let x156 := (x155 && (reads[21]! != 0))
  let x178 := (if x156 then x166 else (reads[14]! % 4294967296))
  let x179 := (if x156 then true else (reads[13]! != 0))
  let x160 := (x155 && (reads[21]! != 0) && (2 > 1) && x168)
  let x181 := (if x160 then x166 else (reads[20]! % 4294967296))
  let x182 := (if x160 then true else (reads[19]! != 0))
  let x183 := (if x160 then (if ((2 / 1) % 4294967296) = 0 then (((reads[15]! % 4294967296) + 1) % 4294967296) else (((reads[15]! % 4294967296) + 1) % 4294967296) % ((2 / 1) % 4294967296)) else (reads[17]! % 4294967296))
  let x184 := (if x160 then true else (reads[16]! != 0))
  env |>.push (if x138 then 1 else 0) |>.push x139 |>.push x130 |>.push (if x131 then 1 else 0) |>.push (if x132 then 1 else 0) |>.push (if x140 then 1 else 0) |>.push x144 |>.push (if x145 then 1 else 0) |>.push (if x141 then 1 else 0) |>.push x147 |>.push x142 |>.push (if x143 then 1 else 0) |>.push (if x146 then 1 else 0) |>.push x151 |>.push (if x152 then 1 else 0) |>.push x153 |>.push x148 |>.push (if x149 then 1 else 0) |>.push (if x150 then 1 else 0) |>.push x157 |>.push (if x158 then 1 else 0) |>.push x159 |>.push x163 |>.push x166 |>.push (if x168 then 1 else 0) |>.push x154 |>.push (if x155 then 1 else 0) |>.push (if x173 then 1 else 0) |>.push (if x174 then 1 else 0) |>.push (if x175 then 1 else 0) |>.push (if x176 then 1 else 0) |>.push (if x156 then 1 else 0) |>.push x178 |>.push (if x179 then 1 else 0) |>.push (if x160 then 1 else 0) |>.push x181 |>.push (if x182 then 1 else 0) |>.push x183 |>.push (if x184 then 1 else 0)
def ChiselLockingRrArbiterCL_commitBody : ActionBody where
  name := "ChiselLockingRrArbiterCL.commit"
  reads := [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24]
  writes := [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 19, 20, 22, 23]
  runReads := (fun reads =>
    let x41 := (if (reads[9]! != 0) then (reads[10]! % 4294967296) else (reads[8]! % 4294967296))
    let x42 := false
    let x43 := (if (reads[12]! != 0) then (reads[13]! % 4294967296) else (reads[11]! % 4294967296))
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
    [(if x47 then 1 else 0), (if x48 then 1 else 0), (if x49 then 1 else 0), (if x50 then 1 else 0), (if x51 then 1 else 0), (if x52 then 1 else 0), (if x53 then 1 else 0), (if x54 then 1 else 0), x41, (if x42 then 1 else 0), x43, (if x44 then 1 else 0), x45, (if x46 then 1 else 0)])
def ChiselLockingRrArbiterCL_actionBodies : List ActionBody := [
  { name := "testbench(ChiselLockingRrArbiterCL.recv[0])",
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
  { name := "testbench(ChiselLockingRrArbiterCL.recv[1])",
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
  { name := "testbench(ChiselLockingRrArbiterCL.recv[2])",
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
  { name := "testbench(ChiselLockingRrArbiterCL.recv[3])",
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
  { name := "testbench(ChiselLockingRrArbiterCL.chosen)",
    reads := [0, 4, 8, 12, 16, 19, 22, 38],
    writes := [41],
    runReads := (fun reads =>
    let env := ChiselLockingRrArbiterCL_body4_chunk0 reads #[]
    let env := ChiselLockingRrArbiterCL_body4_chunk1 reads env
    [(if (reads[7]! != 0) then (if ((2 > 1) && (!((reads[5]! % 4294967296) == 0))) then (reads[6]! % 4294967296) else (if (!((env[22]! % 18446744073709551616) == 0)) then (env[46]! % 4294967296) else (env[71]! % 4294967296))) else 0)]) },
  { name := "testbench(ChiselLockingRrArbiterCL.out_valid)",
    reads := [0, 4, 8, 12, 16, 19, 22, 40],
    writes := [44],
    runReads := (fun reads =>
    let cse0 := ((2 > 1) && (!((reads[5]! % 4294967296) == 0)))
    let x350 := 0
    let x351 := 0
    let x352 := (if ((reads[7]! != 0) && (reads[0]! != 0)) then (Nat.lor (Nat.land x350 (18446744073709551615 - (if x351 >= 64 then 0 else (1 * 2 ^ x351) % 18446744073709551616))) (if x351 >= 64 then 0 else (1 * 2 ^ x351) % 18446744073709551616)) else x350)
    let x353 := (if (reads[7]! != 0) then ((x351 + 1) % 18446744073709551616) else x351)
    let x354 := (if ((reads[7]! != 0) && (reads[1]! != 0)) then (Nat.lor (Nat.land x352 (18446744073709551615 - (if x353 >= 64 then 0 else (1 * 2 ^ x353) % 18446744073709551616))) (if x353 >= 64 then 0 else (1 * 2 ^ x353) % 18446744073709551616)) else x352)
    let x355 := (if (reads[7]! != 0) then ((x353 + 1) % 18446744073709551616) else x353)
    let x356 := (if ((reads[7]! != 0) && (reads[2]! != 0)) then (Nat.lor (Nat.land x354 (18446744073709551615 - (if x355 >= 64 then 0 else (1 * 2 ^ x355) % 18446744073709551616))) (if x355 >= 64 then 0 else (1 * 2 ^ x355) % 18446744073709551616)) else x354)
    let x357 := (if (reads[7]! != 0) then ((x355 + 1) % 18446744073709551616) else x355)
    let x358 := (if ((reads[7]! != 0) && (reads[3]! != 0)) then (Nat.lor (Nat.land x356 (18446744073709551615 - (if x357 >= 64 then 0 else (1 * 2 ^ x357) % 18446744073709551616))) (if x357 >= 64 then 0 else (1 * 2 ^ x357) % 18446744073709551616)) else x356)
    let x360 := x358
    let x361 := (reads[4]! % 4294967296)
    let x362 := 0
    let x363 := 0
    let x97 := cse0
    let x98 := (!x97)
    let x364 := (if ((reads[7]! != 0) && x98 && (((x363 / 1) % 4294967296) > x361) && ((Nat.land (if x363 >= 64 then 0 else x360 / 2 ^ x363) 1) == 1)) then (Nat.lor (Nat.land x362 (18446744073709551615 - (if x363 >= 64 then 0 else (1 * 2 ^ x363) % 18446744073709551616))) (if x363 >= 64 then 0 else (1 * 2 ^ x363) % 18446744073709551616)) else x362)
    let x111 := ((reads[7]! != 0) && x98)
    let x366 := (if x111 then ((x363 + 1) % 18446744073709551616) else x363)
    let x367 := (if ((reads[7]! != 0) && x98 && (((x366 / 1) % 4294967296) > x361) && ((Nat.land (if x366 >= 64 then 0 else x360 / 2 ^ x366) 1) == 1)) then (Nat.lor (Nat.land x364 (18446744073709551615 - (if x366 >= 64 then 0 else (1 * 2 ^ x366) % 18446744073709551616))) (if x366 >= 64 then 0 else (1 * 2 ^ x366) % 18446744073709551616)) else x364)
    let x368 := (if x111 then ((x366 + 1) % 18446744073709551616) else x366)
    let x369 := (if ((reads[7]! != 0) && x98 && (((x368 / 1) % 4294967296) > x361) && ((Nat.land (if x368 >= 64 then 0 else x360 / 2 ^ x368) 1) == 1)) then (Nat.lor (Nat.land x367 (18446744073709551615 - (if x368 >= 64 then 0 else (1 * 2 ^ x368) % 18446744073709551616))) (if x368 >= 64 then 0 else (1 * 2 ^ x368) % 18446744073709551616)) else x367)
    let x370 := (if x111 then ((x368 + 1) % 18446744073709551616) else x368)
    let x371 := (if ((reads[7]! != 0) && x98 && (((x370 / 1) % 4294967296) > x361) && ((Nat.land (if x370 >= 64 then 0 else x360 / 2 ^ x370) 1) == 1)) then (Nat.lor (Nat.land x369 (18446744073709551615 - (if x370 >= 64 then 0 else (1 * 2 ^ x370) % 18446744073709551616))) (if x370 >= 64 then 0 else (1 * 2 ^ x370) % 18446744073709551616)) else x369)
    let x373 := x371
    let x375 := false
    let x376 := 0
    let x381 := (if ((reads[7]! != 0) && x98 && (!(x371 == 0)) && ((Nat.land (if x376 >= 64 then 0 else x373 / 2 ^ x376) 1) == 1) && (!x375)) then true else x375)
    let x112 := ((reads[7]! != 0) && x98 && (!(x371 == 0)))
    let x383 := (if x112 then ((x376 + 1) % 18446744073709551616) else x376)
    let x388 := (if ((reads[7]! != 0) && x98 && (!(x371 == 0)) && ((Nat.land (if x383 >= 64 then 0 else x373 / 2 ^ x383) 1) == 1) && (!x381)) then true else x381)
    let x389 := (if x112 then ((x383 + 1) % 18446744073709551616) else x383)
    let x394 := (if ((reads[7]! != 0) && x98 && (!(x371 == 0)) && ((Nat.land (if x389 >= 64 then 0 else x373 / 2 ^ x389) 1) == 1) && (!x388)) then true else x388)
    let x395 := (if x112 then ((x389 + 1) % 18446744073709551616) else x389)
    let x400 := (if ((reads[7]! != 0) && x98 && (!(x371 == 0)) && ((Nat.land (if x395 >= 64 then 0 else x373 / 2 ^ x395) 1) == 1) && (!x394)) then true else x394)
    let x402 := x360
    let x404 := false
    let x405 := 0
    let x113 := (!(!(x371 == 0)))
    let x411 := (if ((reads[7]! != 0) && x98 && x113 && ((Nat.land (if x405 >= 64 then 0 else x402 / 2 ^ x405) 1) == 1) && (!x404)) then true else x404)
    let x116 := ((reads[7]! != 0) && x98 && x113)
    let x413 := (if x116 then ((x405 + 1) % 18446744073709551616) else x405)
    let x418 := (if ((reads[7]! != 0) && x98 && x113 && ((Nat.land (if x413 >= 64 then 0 else x402 / 2 ^ x413) 1) == 1) && (!x411)) then true else x411)
    let x419 := (if x116 then ((x413 + 1) % 18446744073709551616) else x413)
    let x424 := (if ((reads[7]! != 0) && x98 && x113 && ((Nat.land (if x419 >= 64 then 0 else x402 / 2 ^ x419) 1) == 1) && (!x418)) then true else x418)
    let x425 := (if x116 then ((x419 + 1) % 18446744073709551616) else x419)
    let x430 := (if ((reads[7]! != 0) && x98 && x113 && ((Nat.land (if x425 >= 64 then 0 else x402 / 2 ^ x425) 1) == 1) && (!x424)) then true else x424)
    [(if (if (reads[7]! != 0) then (if cse0 then ((Nat.land (if (reads[6]! % 4294967296) >= 64 then 0 else x358 / 2 ^ (reads[6]! % 4294967296)) 1) == 1) else (if (!(x371 == 0)) then x400 else x430)) else false) then 1 else 0)]) },
  { name := "testbench(ChiselLockingRrArbiterCL.out_data)",
    reads := [0, 2, 4, 6, 8, 10, 12, 14, 16, 19, 22, 39],
    writes := [42, 43],
    runReads := (fun reads =>
    let env := ChiselLockingRrArbiterCL_body6_chunk0 reads #[]
    let env := ChiselLockingRrArbiterCL_body6_chunk1 reads env
    [(if (if (reads[11]! != 0) then (if ((Nat.land (if (env[72]! % 4294967296) >= 64 then 0 else (env[8]! % 18446744073709551616) / 2 ^ (env[72]! % 4294967296)) 1) == 1) then true else false) else false) then 1 else 0), (if (reads[11]! != 0) then (if ((Nat.land (if (env[72]! % 4294967296) >= 64 then 0 else (env[8]! % 18446744073709551616) / 2 ^ (env[72]! % 4294967296)) 1) == 1) then (if ((env[72]! % 4294967296) == 0) then (reads[1]! % 18446744073709551616) else (if ((env[72]! % 4294967296) == 1) then (reads[3]! % 18446744073709551616) else (if ((env[72]! % 4294967296) == 2) then (reads[5]! % 18446744073709551616) else (reads[7]! % 18446744073709551616)))) else 0) else 0)]) },
  { name := "ChiselLockingRrArbiterCL.arbitrate",
    reads := [0, 1, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 37],
    writes := [1, 5, 9, 13, 17, 18, 20, 21, 23, 24],
    runReads := (fun reads =>
    let env := ChiselLockingRrArbiterCL_body7_chunk0 reads #[]
    let env := ChiselLockingRrArbiterCL_body7_chunk1 reads env
    [(if (env[75]! != 0) then 1 else 0), (if (env[76]! != 0) then 1 else 0), (if (env[77]! != 0) then 1 else 0), (if (env[78]! != 0) then 1 else 0), (if (env[81]! != 0) then 1 else 0), (env[80]! % 4294967296), (if (env[86]! != 0) then 1 else 0), (env[85]! % 4294967296), (if (env[84]! != 0) then 1 else 0), (env[83]! % 4294967296)]) },
]
def ChiselLockingRrArbiterCL_summaries : List (String × Summary) :=
  ChiselLockingRrArbiterCL_actionBodies.map fun b => (b.name, b.summary)
def ChiselLockingRrArbiterCL_edgeComplete : Bool :=
  edgeCompleteBool ChiselLockingRrArbiterCL_actionBodies ChiselLockingRrArbiterCL_edges
theorem ChiselLockingRrArbiterCL_edgeComplete_true : ChiselLockingRrArbiterCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem ChiselLockingRrArbiterCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (ChiselLockingRrArbiterCL_actionBodies.map ActionBody.toAction) ChiselLockingRrArbiterCL_edges o₁)
    (h₂ : isLinearExtension (ChiselLockingRrArbiterCL_actionBodies.map ActionBody.toAction) ChiselLockingRrArbiterCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match ChiselLockingRrArbiterCL_commitBody.toAction.run s with | .ok s' => execSchedule (ChiselLockingRrArbiterCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match ChiselLockingRrArbiterCL_commitBody.toAction.run s with | .ok s' => execSchedule (ChiselLockingRrArbiterCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant ChiselLockingRrArbiterCL_commitBody ChiselLockingRrArbiterCL_actionBodies ChiselLockingRrArbiterCL_edges ChiselLockingRrArbiterCL_edgeComplete_true h₁ h₂ s
def comp_ChiselLockingRrArbiterCL : CorpusComp where
  name := "ChiselLockingRrArbiterCL"
  init := ChiselLockingRrArbiterCL_init
  step := ChiselLockingRrArbiterCL_step
  stateNames := ["req[0].valid", "req[0].consumed", "req[0].payload.data", "req[0].payload.wants_lock", "req[1].valid", "req[1].consumed", "req[1].payload.data", "req[1].payload.wants_lock", "req[2].valid", "req[2].consumed", "req[2].payload.data", "req[2].payload.wants_lock", "req[3].valid", "req[3].consumed", "req[3].payload.data", "req[3].payload.wants_lock", "last_grant", "last_grant_next.valid", "last_grant_next.value", "lock_count", "lock_count_next.valid", "lock_count_next.value", "lock_idx", "lock_idx_next.valid", "lock_idx_next.value"]
  inputNames := ["recv_0_called", "recv_0_arg0.data", "recv_0_arg0.wants_lock", "recv_1_called", "recv_1_arg0.data", "recv_1_arg0.wants_lock", "recv_2_called", "recv_2_arg0.data", "recv_2_arg0.wants_lock", "recv_3_called", "recv_3_arg0.data", "recv_3_arg0.wants_lock", "send_site0_ok", "chosen_called", "out_data_called", "out_valid_called"]
  outputNames := ["chosen_ret", "out_data_ret.is_some", "out_data_ret.value", "out_valid_ret"]
  obligationNames := ["div-zero", "oob", "slot-lifecycle"]
  leaves := ChiselLockingRrArbiterCL_leaves
  summaries := ChiselLockingRrArbiterCL_summaries
  actions := ChiselLockingRrArbiterCL_actions
  edges := ChiselLockingRrArbiterCL_edges
  order := ChiselLockingRrArbiterCL_order
  commitBody := ChiselLockingRrArbiterCL_commitBody
  actionBodies := ChiselLockingRrArbiterCL_actionBodies
  extSize := 45
  scheduleTabled := none

end RatchetFormalLean.Corpus
