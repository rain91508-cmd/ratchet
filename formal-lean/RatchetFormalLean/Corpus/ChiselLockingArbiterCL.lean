import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## ChiselLockingArbiterCL: state=22 inputs=16 step=158 schedule=["testbench(ChiselLockingArbiterCL.recv[0])", "testbench(ChiselLockingArbiterCL.recv[1])", "testbench(ChiselLockingArbiterCL.recv[2])", "testbench(ChiselLockingArbiterCL.recv[3])", "ChiselLockingArbiterCL.arbitrate", "testbench(ChiselLockingArbiterCL.chosen)", "testbench(ChiselLockingArbiterCL.out_data)", "testbench(ChiselLockingArbiterCL.out_valid)"] -/
def ChiselLockingArbiterCL_leaves : List Leaf := [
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
  ⟨16, "lock_count", .state, none⟩,
  ⟨17, "lock_count_next.valid", .pendingSlot, none⟩,
  ⟨18, "lock_count_next.value", .next, none⟩,
  ⟨19, "lock_idx", .state, none⟩,
  ⟨20, "lock_idx_next.valid", .pendingSlot, none⟩,
  ⟨21, "lock_idx_next.value", .next, none⟩,
]
def ChiselLockingArbiterCL_actions : List String := ["testbench(ChiselLockingArbiterCL.recv[0])", "testbench(ChiselLockingArbiterCL.recv[1])", "testbench(ChiselLockingArbiterCL.recv[2])", "testbench(ChiselLockingArbiterCL.recv[3])", "testbench(ChiselLockingArbiterCL.chosen)", "testbench(ChiselLockingArbiterCL.out_valid)", "testbench(ChiselLockingArbiterCL.out_data)", "ChiselLockingArbiterCL.arbitrate"]
def ChiselLockingArbiterCL_edges : List Edge := [(0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (1, 5), (1, 6), (1, 7), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7)]
def ChiselLockingArbiterCL_order : List Nat := [0, 1, 2, 3, 7, 4, 6, 5]
def ChiselLockingArbiterCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), 0, (if false then 1 else 0), 0, 0, (if false then 1 else 0), 0]
private def ChiselLockingArbiterCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def ChiselLockingArbiterCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x38 := (if (env[17]! != 0) then (env[18]! % 4294967296) else (env[16]! % 4294967296))
  let x39 := false
  let x40 := (if (env[20]! != 0) then (env[21]! % 4294967296) else (env[19]! % 4294967296))
  let x41 := false
  let x42 := (if (env[1]! != 0) then false else (env[0]! != 0))
  let x43 := (if (env[1]! != 0) then false else (env[1]! != 0))
  let x44 := (if (env[5]! != 0) then false else (env[4]! != 0))
  let x45 := (if (env[5]! != 0) then false else (env[5]! != 0))
  let x46 := (if (env[9]! != 0) then false else (env[8]! != 0))
  let x47 := (if (env[9]! != 0) then false else (env[9]! != 0))
  let x48 := (if (env[13]! != 0) then false else (env[12]! != 0))
  let x49 := (if (env[13]! != 0) then false else (env[13]! != 0))
  let x50 := 0
  let x51 := (env[23]! % 18446744073709551616)
  let x52 := (env[24]! != 0)
  let x53 := (if (env[22]! != 0) then true else x42)
  let x54 := (if (env[22]! != 0) then false else x43)
  let x55 := (if (env[22]! != 0) then x51 else (env[2]! % 18446744073709551616))
  let x56 := (if (env[22]! != 0) then x52 else (env[3]! != 0))
  let x57 := 1
  let x58 := (env[26]! % 18446744073709551616)
  let x59 := (env[27]! != 0)
  let x60 := (if (env[25]! != 0) then true else x44)
  let x61 := (if (env[25]! != 0) then false else x45)
  let x62 := (if (env[25]! != 0) then x58 else (env[6]! % 18446744073709551616))
  let x63 := (if (env[25]! != 0) then x59 else (env[7]! != 0))
  let x64 := 2
  let x65 := (env[29]! % 18446744073709551616)
  let x66 := (env[30]! != 0)
  let x67 := (if (env[28]! != 0) then true else x46)
  let x68 := (if (env[28]! != 0) then false else x47)
  let x69 := (if (env[28]! != 0) then x65 else (env[10]! % 18446744073709551616))
  let x70 := (if (env[28]! != 0) then x66 else (env[11]! != 0))
  let x71 := 3
  let x72 := (env[32]! % 18446744073709551616)
  let x73 := (env[33]! != 0)
  let x74 := (if (env[31]! != 0) then true else x48)
  let x75 := (if (env[31]! != 0) then false else x49)
  let x76 := (if (env[31]! != 0) then x72 else (env[14]! % 18446744073709551616))
  let x77 := (if (env[31]! != 0) then x73 else (env[15]! != 0))
  let x78 := 0
  let x79 := 0
  let x80 := (if x53 then (Nat.lor (Nat.land x78 (18446744073709551615 - (if x79 >= 64 then 0 else (1 * 2 ^ x79) % 18446744073709551616))) (if x79 >= 64 then 0 else (1 * 2 ^ x79) % 18446744073709551616)) else x78)
  let x81 := ((x79 + 1) % 18446744073709551616)
  let x82 := (if x60 then (Nat.lor (Nat.land x80 (18446744073709551615 - (if x81 >= 64 then 0 else (1 * 2 ^ x81) % 18446744073709551616))) (if x81 >= 64 then 0 else (1 * 2 ^ x81) % 18446744073709551616)) else x80)
  let x83 := ((x81 + 1) % 18446744073709551616)
  let x84 := (if x67 then (Nat.lor (Nat.land x82 (18446744073709551615 - (if x83 >= 64 then 0 else (1 * 2 ^ x83) % 18446744073709551616))) (if x83 >= 64 then 0 else (1 * 2 ^ x83) % 18446744073709551616)) else x82)
  let x85 := ((x83 + 1) % 18446744073709551616)
  let x86 := (if x74 then (Nat.lor (Nat.land x84 (18446744073709551615 - (if x85 >= 64 then 0 else (1 * 2 ^ x85) % 18446744073709551616))) (if x85 >= 64 then 0 else (1 * 2 ^ x85) % 18446744073709551616)) else x84)
  let x87 := ((x85 + 1) % 18446744073709551616)
  let x88 := x86
  let x89 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x90 := false
  let x91 := 0
  let x92 := (Nat.land (if x91 >= 64 then 0 else x88 / 2 ^ x91) 1)
  let x93 := (x92 == 1)
  let x94 := ((2 > 1) && (!(x38 == 0)))
  let x95 := (!x94)
  let x96 := (x95 && x93 && (!x90))
  let x97 := (if x96 then ((x91 / 1) % 4294967296) else x89)
  let x98 := (if x96 then true else x90)
  let x99 := (if x95 then ((x91 + 1) % 18446744073709551616) else x91)
  let x100 := (Nat.land (if x99 >= 64 then 0 else x88 / 2 ^ x99) 1)
  let x101 := (x100 == 1)
  env |>.push x38 |>.push (if x39 then 1 else 0) |>.push x40 |>.push (if x41 then 1 else 0) |>.push (if x42 then 1 else 0) |>.push (if x43 then 1 else 0) |>.push (if x44 then 1 else 0) |>.push (if x45 then 1 else 0) |>.push (if x46 then 1 else 0) |>.push (if x47 then 1 else 0) |>.push (if x48 then 1 else 0) |>.push (if x49 then 1 else 0) |>.push x50 |>.push x51 |>.push (if x52 then 1 else 0) |>.push (if x53 then 1 else 0) |>.push (if x54 then 1 else 0) |>.push x55 |>.push (if x56 then 1 else 0) |>.push x57 |>.push x58 |>.push (if x59 then 1 else 0) |>.push (if x60 then 1 else 0) |>.push (if x61 then 1 else 0) |>.push x62 |>.push (if x63 then 1 else 0) |>.push x64 |>.push x65 |>.push (if x66 then 1 else 0) |>.push (if x67 then 1 else 0) |>.push (if x68 then 1 else 0) |>.push x69 |>.push (if x70 then 1 else 0) |>.push x71 |>.push x72 |>.push (if x73 then 1 else 0) |>.push (if x74 then 1 else 0) |>.push (if x75 then 1 else 0) |>.push x76 |>.push (if x77 then 1 else 0) |>.push x78 |>.push x79 |>.push x80 |>.push x81 |>.push x82 |>.push x83 |>.push x84 |>.push x85 |>.push x86 |>.push x87 |>.push x88 |>.push x89 |>.push (if x90 then 1 else 0) |>.push x91 |>.push x92 |>.push (if x93 then 1 else 0) |>.push (if x94 then 1 else 0) |>.push (if x95 then 1 else 0) |>.push (if x96 then 1 else 0) |>.push x97 |>.push (if x98 then 1 else 0) |>.push x99 |>.push x100 |>.push (if x101 then 1 else 0)
private def ChiselLockingArbiterCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x102 := ((env[95]! != 0) && (env[101]! != 0) && (!(env[98]! != 0)))
  let x103 := (if x102 then (((env[99]! % 18446744073709551616) / 1) % 4294967296) else (env[97]! % 4294967296))
  let x104 := (if x102 then true else (env[98]! != 0))
  let x105 := (if (env[95]! != 0) then (((env[99]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[99]! % 18446744073709551616))
  let x106 := (Nat.land (if x105 >= 64 then 0 else (env[88]! % 18446744073709551616) / 2 ^ x105) 1)
  let x107 := (x106 == 1)
  let x108 := ((env[95]! != 0) && x107 && (!x104))
  let x109 := (if x108 then ((x105 / 1) % 4294967296) else x103)
  let x110 := (if x108 then true else x104)
  let x111 := (if (env[95]! != 0) then ((x105 + 1) % 18446744073709551616) else x105)
  let x112 := (Nat.land (if x111 >= 64 then 0 else (env[88]! % 18446744073709551616) / 2 ^ x111) 1)
  let x113 := (x112 == 1)
  let x114 := ((env[95]! != 0) && x113 && (!x110))
  let x115 := (if x114 then ((x111 / 1) % 4294967296) else x109)
  let x116 := (if x114 then true else x110)
  let x117 := (if (env[95]! != 0) then ((x111 + 1) % 18446744073709551616) else x111)
  let x118 := (if (env[94]! != 0) then (env[40]! % 4294967296) else x115)
  let x119 := (if (x118 == 0) then (env[55]! % 18446744073709551616) else (if (x118 == 1) then (env[62]! % 18446744073709551616) else (if (x118 == 2) then (env[69]! % 18446744073709551616) else (env[76]! % 18446744073709551616))))
  let x120 := (if (x118 == 0) then (env[56]! != 0) else (if (x118 == 1) then (env[63]! != 0) else (if (x118 == 2) then (env[70]! != 0) else (env[77]! != 0))))
  let x121 := x119
  let x122 := x118
  let x123 := (Nat.land (if x118 >= 64 then 0 else (env[86]! % 18446744073709551616) / 2 ^ x118) 1)
  let x124 := (x123 == 1)
  let x125 := (if (x124 && (env[34]! != 0) && (x118 == 0)) then true else (env[54]! != 0))
  let x126 := (if (x124 && (env[34]! != 0) && (x118 == 1)) then true else (env[61]! != 0))
  let x127 := (if (x124 && (env[34]! != 0) && (x118 == 2)) then true else (env[68]! != 0))
  let x128 := (if (x124 && (env[34]! != 0) && (x118 == 3)) then true else (env[75]! != 0))
  let x129 := (x124 && (env[34]! != 0) && (2 > 1) && x120)
  let x130 := (if x129 then x118 else (env[21]! % 4294967296))
  let x131 := (if x129 then true else (env[41]! != 0))
  let x132 := (if x129 then (if ((2 / 1) % 4294967296) = 0 then (((env[38]! % 4294967296) + 1) % 4294967296) else (((env[38]! % 4294967296) + 1) % 4294967296) % ((2 / 1) % 4294967296)) else (env[18]! % 4294967296))
  let x133 := (if x129 then true else (env[39]! != 0))
  let x134 := 0
  let x135 := 0
  let x136 := (if ((env[35]! != 0) && (env[53]! != 0)) then (Nat.lor (Nat.land x134 (18446744073709551615 - (if x135 >= 64 then 0 else (1 * 2 ^ x135) % 18446744073709551616))) (if x135 >= 64 then 0 else (1 * 2 ^ x135) % 18446744073709551616)) else x134)
  let x137 := (if (env[35]! != 0) then ((x135 + 1) % 18446744073709551616) else x135)
  let x138 := (if ((env[35]! != 0) && (env[60]! != 0)) then (Nat.lor (Nat.land x136 (18446744073709551615 - (if x137 >= 64 then 0 else (1 * 2 ^ x137) % 18446744073709551616))) (if x137 >= 64 then 0 else (1 * 2 ^ x137) % 18446744073709551616)) else x136)
  let x139 := (if (env[35]! != 0) then ((x137 + 1) % 18446744073709551616) else x137)
  let x140 := (if ((env[35]! != 0) && (env[67]! != 0)) then (Nat.lor (Nat.land x138 (18446744073709551615 - (if x139 >= 64 then 0 else (1 * 2 ^ x139) % 18446744073709551616))) (if x139 >= 64 then 0 else (1 * 2 ^ x139) % 18446744073709551616)) else x138)
  let x141 := (if (env[35]! != 0) then ((x139 + 1) % 18446744073709551616) else x139)
  let x142 := (if ((env[35]! != 0) && (env[74]! != 0)) then (Nat.lor (Nat.land x140 (18446744073709551615 - (if x141 >= 64 then 0 else (1 * 2 ^ x141) % 18446744073709551616))) (if x141 >= 64 then 0 else (1 * 2 ^ x141) % 18446744073709551616)) else x140)
  let x143 := (if (env[35]! != 0) then ((x141 + 1) % 18446744073709551616) else x141)
  let x144 := x142
  let x145 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x146 := false
  let x147 := 0
  let x148 := (Nat.land (if x147 >= 64 then 0 else x144 / 2 ^ x147) 1)
  let x149 := (x148 == 1)
  let x150 := ((env[35]! != 0) && (env[95]! != 0) && x149 && (!x146))
  let x151 := (if x150 then ((x147 / 1) % 4294967296) else x145)
  let x152 := (if x150 then true else x146)
  let x153 := ((env[35]! != 0) && (env[95]! != 0))
  let x154 := (if x153 then ((x147 + 1) % 18446744073709551616) else x147)
  let x155 := (Nat.land (if x154 >= 64 then 0 else x144 / 2 ^ x154) 1)
  let x156 := (x155 == 1)
  let x157 := ((env[35]! != 0) && (env[95]! != 0) && x156 && (!x152))
  let x158 := (if x157 then ((x154 / 1) % 4294967296) else x151)
  let x159 := (if x157 then true else x152)
  let x160 := (if x153 then ((x154 + 1) % 18446744073709551616) else x154)
  let x161 := (Nat.land (if x160 >= 64 then 0 else x144 / 2 ^ x160) 1)
  let x162 := (x161 == 1)
  let x163 := ((env[35]! != 0) && (env[95]! != 0) && x162 && (!x159))
  let x164 := (if x163 then ((x160 / 1) % 4294967296) else x158)
  let x165 := (if x163 then true else x159)
  env |>.push (if x102 then 1 else 0) |>.push x103 |>.push (if x104 then 1 else 0) |>.push x105 |>.push x106 |>.push (if x107 then 1 else 0) |>.push (if x108 then 1 else 0) |>.push x109 |>.push (if x110 then 1 else 0) |>.push x111 |>.push x112 |>.push (if x113 then 1 else 0) |>.push (if x114 then 1 else 0) |>.push x115 |>.push (if x116 then 1 else 0) |>.push x117 |>.push x118 |>.push x119 |>.push (if x120 then 1 else 0) |>.push x121 |>.push x122 |>.push x123 |>.push (if x124 then 1 else 0) |>.push (if x125 then 1 else 0) |>.push (if x126 then 1 else 0) |>.push (if x127 then 1 else 0) |>.push (if x128 then 1 else 0) |>.push (if x129 then 1 else 0) |>.push x130 |>.push (if x131 then 1 else 0) |>.push x132 |>.push (if x133 then 1 else 0) |>.push x134 |>.push x135 |>.push x136 |>.push x137 |>.push x138 |>.push x139 |>.push x140 |>.push x141 |>.push x142 |>.push x143 |>.push x144 |>.push x145 |>.push (if x146 then 1 else 0) |>.push x147 |>.push x148 |>.push (if x149 then 1 else 0) |>.push (if x150 then 1 else 0) |>.push x151 |>.push (if x152 then 1 else 0) |>.push (if x153 then 1 else 0) |>.push x154 |>.push x155 |>.push (if x156 then 1 else 0) |>.push (if x157 then 1 else 0) |>.push x158 |>.push (if x159 then 1 else 0) |>.push x160 |>.push x161 |>.push (if x162 then 1 else 0) |>.push (if x163 then 1 else 0) |>.push x164 |>.push (if x165 then 1 else 0)
private def ChiselLockingArbiterCL_chunk2 (env cseEnv : Array Nat) : Array Nat :=
  let x166 := (if (env[153]! != 0) then (((env[160]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[160]! % 18446744073709551616))
  let x167 := (Nat.land (if x166 >= 64 then 0 else (env[144]! % 18446744073709551616) / 2 ^ x166) 1)
  let x168 := (x167 == 1)
  let x169 := ((env[35]! != 0) && (env[95]! != 0) && x168 && (!(env[165]! != 0)))
  let x170 := (if x169 then ((x166 / 1) % 4294967296) else (env[164]! % 4294967296))
  let x171 := (if x169 then true else (env[165]! != 0))
  let x172 := (if (env[153]! != 0) then ((x166 + 1) % 18446744073709551616) else x166)
  let x173 := 0
  let x174 := 0
  let x175 := (if ((env[36]! != 0) && (env[53]! != 0)) then (Nat.lor (Nat.land x173 (18446744073709551615 - (if x174 >= 64 then 0 else (1 * 2 ^ x174) % 18446744073709551616))) (if x174 >= 64 then 0 else (1 * 2 ^ x174) % 18446744073709551616)) else x173)
  let x176 := (if (env[36]! != 0) then ((x174 + 1) % 18446744073709551616) else x174)
  let x177 := (if ((env[36]! != 0) && (env[60]! != 0)) then (Nat.lor (Nat.land x175 (18446744073709551615 - (if x176 >= 64 then 0 else (1 * 2 ^ x176) % 18446744073709551616))) (if x176 >= 64 then 0 else (1 * 2 ^ x176) % 18446744073709551616)) else x175)
  let x178 := (if (env[36]! != 0) then ((x176 + 1) % 18446744073709551616) else x176)
  let x179 := (if ((env[36]! != 0) && (env[67]! != 0)) then (Nat.lor (Nat.land x177 (18446744073709551615 - (if x178 >= 64 then 0 else (1 * 2 ^ x178) % 18446744073709551616))) (if x178 >= 64 then 0 else (1 * 2 ^ x178) % 18446744073709551616)) else x177)
  let x180 := (if (env[36]! != 0) then ((x178 + 1) % 18446744073709551616) else x178)
  let x181 := (if ((env[36]! != 0) && (env[74]! != 0)) then (Nat.lor (Nat.land x179 (18446744073709551615 - (if x180 >= 64 then 0 else (1 * 2 ^ x180) % 18446744073709551616))) (if x180 >= 64 then 0 else (1 * 2 ^ x180) % 18446744073709551616)) else x179)
  let x182 := (if (env[36]! != 0) then ((x180 + 1) % 18446744073709551616) else x180)
  let x183 := x181
  let x184 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x185 := false
  let x186 := 0
  let x187 := (Nat.land (if x186 >= 64 then 0 else x183 / 2 ^ x186) 1)
  let x188 := (x187 == 1)
  let x189 := ((env[36]! != 0) && (env[95]! != 0) && x188 && (!x185))
  let x190 := (if x189 then ((x186 / 1) % 4294967296) else x184)
  let x191 := (if x189 then true else x185)
  let x192 := ((env[36]! != 0) && (env[95]! != 0))
  let x193 := (if x192 then ((x186 + 1) % 18446744073709551616) else x186)
  let x194 := (Nat.land (if x193 >= 64 then 0 else x183 / 2 ^ x193) 1)
  let x195 := (x194 == 1)
  let x196 := ((env[36]! != 0) && (env[95]! != 0) && x195 && (!x191))
  let x197 := (if x196 then ((x193 / 1) % 4294967296) else x190)
  let x198 := (if x196 then true else x191)
  let x199 := (if x192 then ((x193 + 1) % 18446744073709551616) else x193)
  let x200 := (Nat.land (if x199 >= 64 then 0 else x183 / 2 ^ x199) 1)
  let x201 := (x200 == 1)
  let x202 := ((env[36]! != 0) && (env[95]! != 0) && x201 && (!x198))
  let x203 := (if x202 then ((x199 / 1) % 4294967296) else x197)
  let x204 := (if x202 then true else x198)
  let x205 := (if x192 then ((x199 + 1) % 18446744073709551616) else x199)
  let x206 := (Nat.land (if x205 >= 64 then 0 else x183 / 2 ^ x205) 1)
  let x207 := (x206 == 1)
  let x208 := ((env[36]! != 0) && (env[95]! != 0) && x207 && (!x204))
  let x209 := (if x208 then ((x205 / 1) % 4294967296) else x203)
  let x210 := (if x208 then true else x204)
  let x211 := (if x192 then ((x205 + 1) % 18446744073709551616) else x205)
  let x212 := (if (env[94]! != 0) then (env[40]! % 4294967296) else x209)
  let x213 := 0
  let x214 := 0
  let x215 := (if ((env[37]! != 0) && (env[53]! != 0)) then (Nat.lor (Nat.land x213 (18446744073709551615 - (if x214 >= 64 then 0 else (1 * 2 ^ x214) % 18446744073709551616))) (if x214 >= 64 then 0 else (1 * 2 ^ x214) % 18446744073709551616)) else x213)
  let x216 := (if (env[37]! != 0) then ((x214 + 1) % 18446744073709551616) else x214)
  let x217 := (if ((env[37]! != 0) && (env[60]! != 0)) then (Nat.lor (Nat.land x215 (18446744073709551615 - (if x216 >= 64 then 0 else (1 * 2 ^ x216) % 18446744073709551616))) (if x216 >= 64 then 0 else (1 * 2 ^ x216) % 18446744073709551616)) else x215)
  let x218 := (if (env[37]! != 0) then ((x216 + 1) % 18446744073709551616) else x216)
  let x219 := (if ((env[37]! != 0) && (env[67]! != 0)) then (Nat.lor (Nat.land x217 (18446744073709551615 - (if x218 >= 64 then 0 else (1 * 2 ^ x218) % 18446744073709551616))) (if x218 >= 64 then 0 else (1 * 2 ^ x218) % 18446744073709551616)) else x217)
  let x220 := (if (env[37]! != 0) then ((x218 + 1) % 18446744073709551616) else x218)
  let x221 := (if ((env[37]! != 0) && (env[74]! != 0)) then (Nat.lor (Nat.land x219 (18446744073709551615 - (if x220 >= 64 then 0 else (1 * 2 ^ x220) % 18446744073709551616))) (if x220 >= 64 then 0 else (1 * 2 ^ x220) % 18446744073709551616)) else x219)
  let x222 := (if (env[37]! != 0) then ((x220 + 1) % 18446744073709551616) else x220)
  let x223 := x221
  let x224 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x225 := false
  let x226 := 0
  let x227 := (Nat.land (if x226 >= 64 then 0 else x223 / 2 ^ x226) 1)
  let x228 := (x227 == 1)
  let x229 := ((env[37]! != 0) && (env[95]! != 0) && x228 && (!x225))
  env |>.push x166 |>.push x167 |>.push (if x168 then 1 else 0) |>.push (if x169 then 1 else 0) |>.push x170 |>.push (if x171 then 1 else 0) |>.push x172 |>.push x173 |>.push x174 |>.push x175 |>.push x176 |>.push x177 |>.push x178 |>.push x179 |>.push x180 |>.push x181 |>.push x182 |>.push x183 |>.push x184 |>.push (if x185 then 1 else 0) |>.push x186 |>.push x187 |>.push (if x188 then 1 else 0) |>.push (if x189 then 1 else 0) |>.push x190 |>.push (if x191 then 1 else 0) |>.push (if x192 then 1 else 0) |>.push x193 |>.push x194 |>.push (if x195 then 1 else 0) |>.push (if x196 then 1 else 0) |>.push x197 |>.push (if x198 then 1 else 0) |>.push x199 |>.push x200 |>.push (if x201 then 1 else 0) |>.push (if x202 then 1 else 0) |>.push x203 |>.push (if x204 then 1 else 0) |>.push x205 |>.push x206 |>.push (if x207 then 1 else 0) |>.push (if x208 then 1 else 0) |>.push x209 |>.push (if x210 then 1 else 0) |>.push x211 |>.push x212 |>.push x213 |>.push x214 |>.push x215 |>.push x216 |>.push x217 |>.push x218 |>.push x219 |>.push x220 |>.push x221 |>.push x222 |>.push x223 |>.push x224 |>.push (if x225 then 1 else 0) |>.push x226 |>.push x227 |>.push (if x228 then 1 else 0) |>.push (if x229 then 1 else 0)
private def ChiselLockingArbiterCL_chunk3 (env cseEnv : Array Nat) : Array Nat :=
  let x230 := (if (env[229]! != 0) then (((env[226]! % 18446744073709551616) / 1) % 4294967296) else (env[224]! % 4294967296))
  let x231 := (if (env[229]! != 0) then true else (env[225]! != 0))
  let x232 := ((env[37]! != 0) && (env[95]! != 0))
  let x233 := (if x232 then (((env[226]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[226]! % 18446744073709551616))
  let x234 := (Nat.land (if x233 >= 64 then 0 else (env[223]! % 18446744073709551616) / 2 ^ x233) 1)
  let x235 := (x234 == 1)
  let x236 := ((env[37]! != 0) && (env[95]! != 0) && x235 && (!x231))
  let x237 := (if x236 then ((x233 / 1) % 4294967296) else x230)
  let x238 := (if x236 then true else x231)
  let x239 := (if x232 then ((x233 + 1) % 18446744073709551616) else x233)
  let x240 := (Nat.land (if x239 >= 64 then 0 else (env[223]! % 18446744073709551616) / 2 ^ x239) 1)
  let x241 := (x240 == 1)
  let x242 := ((env[37]! != 0) && (env[95]! != 0) && x241 && (!x238))
  let x243 := (if x242 then ((x239 / 1) % 4294967296) else x237)
  let x244 := (if x242 then true else x238)
  let x245 := (if x232 then ((x239 + 1) % 18446744073709551616) else x239)
  let x246 := (Nat.land (if x245 >= 64 then 0 else (env[223]! % 18446744073709551616) / 2 ^ x245) 1)
  let x247 := (x246 == 1)
  let x248 := ((env[37]! != 0) && (env[95]! != 0) && x247 && (!x244))
  let x249 := (if x248 then ((x245 / 1) % 4294967296) else x243)
  let x250 := (if x248 then true else x244)
  let x251 := (if x232 then ((x245 + 1) % 18446744073709551616) else x245)
  env |>.push x230 |>.push (if x231 then 1 else 0) |>.push (if x232 then 1 else 0) |>.push x233 |>.push x234 |>.push (if x235 then 1 else 0) |>.push (if x236 then 1 else 0) |>.push x237 |>.push (if x238 then 1 else 0) |>.push x239 |>.push x240 |>.push (if x241 then 1 else 0) |>.push (if x242 then 1 else 0) |>.push x243 |>.push (if x244 then 1 else 0) |>.push x245 |>.push x246 |>.push (if x247 then 1 else 0) |>.push (if x248 then 1 else 0) |>.push x249 |>.push (if x250 then 1 else 0) |>.push x251
def ChiselLockingArbiterCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := ChiselLockingArbiterCL_cse env
  let env := ChiselLockingArbiterCL_chunk0 env cseEnv
  let env := ChiselLockingArbiterCL_chunk1 env cseEnv
  let env := ChiselLockingArbiterCL_chunk2 env cseEnv
  let env := ChiselLockingArbiterCL_chunk3 env cseEnv
  let cse0 := (Nat.land (if (env[212]! % 4294967296) >= 64 then 0 else (env[181]! % 18446744073709551616) / 2 ^ (env[212]! % 4294967296)) 1)
  let cse1 := (Nat.land (if (env[118]! % 4294967296) >= 64 then 0 else (env[86]! % 18446744073709551616) / 2 ^ (env[118]! % 4294967296)) 1)
  let cse2 := (if ((env[118]! % 4294967296) == 2) then (env[67]! != 0) else (env[74]! != 0))
  let cse3 := (cse1 == 1)
  let cse4 := (cse0 == 1)
  let cse5 := ((2 > 1) && (!((env[38]! % 4294967296) == 0)))
  let cse6 := (!cse5)
  let cse7 := (if ((env[118]! % 4294967296) == 1) then (env[60]! != 0) else cse2)
  let cse8 := (if ((env[118]! % 4294967296) == 0) then (env[53]! != 0) else cse7)
  let cse9 := (!cse8)
  ([(if (env[53]! != 0) then 1 else 0), (if (env[125]! != 0) then 1 else 0), (env[55]! % 18446744073709551616), (if (env[56]! != 0) then 1 else 0), (if (env[60]! != 0) then 1 else 0), (if (env[126]! != 0) then 1 else 0), (env[62]! % 18446744073709551616), (if (env[63]! != 0) then 1 else 0), (if (env[67]! != 0) then 1 else 0), (if (env[127]! != 0) then 1 else 0), (env[69]! % 18446744073709551616), (if (env[70]! != 0) then 1 else 0), (if (env[74]! != 0) then 1 else 0), (if (env[128]! != 0) then 1 else 0), (env[76]! % 18446744073709551616), (if (env[77]! != 0) then 1 else 0), (env[38]! % 4294967296), (if (env[133]! != 0) then 1 else 0), (env[132]! % 4294967296), (env[40]! % 4294967296), (if (env[131]! != 0) then 1 else 0), (env[130]! % 4294967296)], [(if (env[35]! != 0) then (if cse5 then (env[40]! % 4294967296) else (env[170]! % 4294967296)) else 0), (if (if (env[36]! != 0) then (if cse4 then true else false) else false) then 1 else 0), (if (env[36]! != 0) then (if cse4 then (if ((env[212]! % 4294967296) == 0) then (env[55]! % 18446744073709551616) else (if ((env[212]! % 4294967296) == 1) then (env[62]! % 18446744073709551616) else (if ((env[212]! % 4294967296) == 2) then (env[69]! % 18446744073709551616) else (env[76]! % 18446744073709551616)))) else 0) else 0), (if (if (env[37]! != 0) then (if cse5 then ((Nat.land (if (env[40]! % 4294967296) >= 64 then 0 else (env[221]! % 18446744073709551616) / 2 ^ (env[40]! % 4294967296)) 1) == 1) else (env[250]! != 0)) else false) then 1 else 0)], [(if (cse3 && (env[34]! != 0) && (2 > 1) && (env[120]! != 0) && (((2 / 1) % 4294967296) == 0)) then 1 else 0), (if (((env[22]! != 0) && (0 >= 4)) || ((env[25]! != 0) && (1 >= 4)) || ((env[28]! != 0) && (2 >= 4)) || ((env[31]! != 0) && (3 >= 4)) || (0 >= 4) || ((env[53]! != 0) && ((env[79]! % 18446744073709551616) >= 64)) || (1 >= 4) || ((env[60]! != 0) && ((env[81]! % 18446744073709551616) >= 64)) || (2 >= 4) || ((env[67]! != 0) && ((env[83]! % 18446744073709551616) >= 64)) || (3 >= 4) || ((env[74]! != 0) && ((env[85]! % 18446744073709551616) >= 64)) || (cse6 && ((env[91]! % 18446744073709551616) >= 64)) || (cse6 && ((env[99]! % 18446744073709551616) >= 64)) || (cse6 && ((env[105]! % 18446744073709551616) >= 64)) || (cse6 && ((env[111]! % 18446744073709551616) >= 64)) || ((env[118]! % 4294967296) >= 64) || (cse3 && ((env[118]! % 4294967296) >= 4)) || (cse3 && (env[34]! != 0) && ((env[118]! % 4294967296) >= 4)) || ((env[35]! != 0) && (0 >= 4)) || ((env[35]! != 0) && (env[53]! != 0) && ((env[135]! % 18446744073709551616) >= 64)) || ((env[35]! != 0) && (1 >= 4)) || ((env[35]! != 0) && (env[60]! != 0) && ((env[137]! % 18446744073709551616) >= 64)) || ((env[35]! != 0) && (2 >= 4)) || ((env[35]! != 0) && (env[67]! != 0) && ((env[139]! % 18446744073709551616) >= 64)) || ((env[35]! != 0) && (3 >= 4)) || ((env[35]! != 0) && (env[74]! != 0) && ((env[141]! % 18446744073709551616) >= 64)) || ((env[35]! != 0) && cse6 && ((env[147]! % 18446744073709551616) >= 64)) || ((env[35]! != 0) && cse6 && ((env[154]! % 18446744073709551616) >= 64)) || ((env[35]! != 0) && cse6 && ((env[160]! % 18446744073709551616) >= 64)) || ((env[35]! != 0) && cse6 && ((env[166]! % 18446744073709551616) >= 64)) || ((env[36]! != 0) && (0 >= 4)) || ((env[36]! != 0) && (env[53]! != 0) && ((env[174]! % 18446744073709551616) >= 64)) || ((env[36]! != 0) && (1 >= 4)) || ((env[36]! != 0) && (env[60]! != 0) && ((env[176]! % 18446744073709551616) >= 64)) || ((env[36]! != 0) && (2 >= 4)) || ((env[36]! != 0) && (env[67]! != 0) && ((env[178]! % 18446744073709551616) >= 64)) || ((env[36]! != 0) && (3 >= 4)) || ((env[36]! != 0) && (env[74]! != 0) && ((env[180]! % 18446744073709551616) >= 64)) || ((env[36]! != 0) && cse6 && ((env[186]! % 18446744073709551616) >= 64)) || ((env[36]! != 0) && cse6 && ((env[193]! % 18446744073709551616) >= 64)) || ((env[36]! != 0) && cse6 && ((env[199]! % 18446744073709551616) >= 64)) || ((env[36]! != 0) && cse6 && ((env[205]! % 18446744073709551616) >= 64)) || ((env[36]! != 0) && ((env[212]! % 4294967296) >= 64)) || ((env[36]! != 0) && cse4 && ((env[212]! % 4294967296) >= 4)) || ((env[37]! != 0) && (0 >= 4)) || ((env[37]! != 0) && (env[53]! != 0) && ((env[214]! % 18446744073709551616) >= 64)) || ((env[37]! != 0) && (1 >= 4)) || ((env[37]! != 0) && (env[60]! != 0) && ((env[216]! % 18446744073709551616) >= 64)) || ((env[37]! != 0) && (2 >= 4)) || ((env[37]! != 0) && (env[67]! != 0) && ((env[218]! % 18446744073709551616) >= 64)) || ((env[37]! != 0) && (3 >= 4)) || ((env[37]! != 0) && (env[74]! != 0) && ((env[220]! % 18446744073709551616) >= 64)) || ((env[37]! != 0) && (2 > 1) && (!((env[38]! % 4294967296) == 0)) && ((env[40]! % 4294967296) >= 64)) || ((env[37]! != 0) && cse6 && ((env[226]! % 18446744073709551616) >= 64)) || ((env[37]! != 0) && cse6 && ((env[233]! % 18446744073709551616) >= 64)) || ((env[37]! != 0) && cse6 && ((env[239]! % 18446744073709551616) >= 64)) || ((env[37]! != 0) && cse6 && ((env[245]! % 18446744073709551616) >= 64))) then 1 else 0), (if (((env[22]! != 0) && (env[42]! != 0) && (!(env[43]! != 0))) || ((env[25]! != 0) && (env[44]! != 0) && (!(env[45]! != 0))) || ((env[28]! != 0) && (env[46]! != 0) && (!(env[47]! != 0))) || ((env[31]! != 0) && (env[48]! != 0) && (!(env[49]! != 0))) || (cse3 && cse9) || (cse3 && (env[34]! != 0) && (cse9 || (if ((env[118]! % 4294967296) == 0) then (env[54]! != 0) else (if ((env[118]! % 4294967296) == 1) then (env[61]! != 0) else (if ((env[118]! % 4294967296) == 2) then (env[68]! != 0) else (env[75]! != 0)))))) || ((env[36]! != 0) && cse4 && (!(if ((env[212]! % 4294967296) == 0) then (env[53]! != 0) else (if ((env[212]! % 4294967296) == 1) then (env[60]! != 0) else (if ((env[212]! % 4294967296) == 2) then (env[67]! != 0) else (env[74]! != 0))))))) then 1 else 0)], (((!(env[22]! != 0)) || (!(env[42]! != 0)) || (env[43]! != 0)) && ((!(env[25]! != 0)) || (!(env[44]! != 0)) || (env[45]! != 0)) && ((!(env[28]! != 0)) || (!(env[46]! != 0)) || (env[47]! != 0)) && ((!(env[31]! != 0)) || (!(env[48]! != 0)) || (env[49]! != 0))))
def ChiselLockingArbiterCL_commitBody : ActionBody where
  name := "ChiselLockingArbiterCL.commit"
  reads := [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 18, 19, 20, 21]
  writes := [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 19, 20]
  runReads := (fun reads =>
    let x38 := (if (reads[9]! != 0) then (reads[10]! % 4294967296) else (reads[8]! % 4294967296))
    let x39 := false
    let x40 := (if (reads[12]! != 0) then (reads[13]! % 4294967296) else (reads[11]! % 4294967296))
    let x41 := false
    let x42 := (if (reads[1]! != 0) then false else (reads[0]! != 0))
    let x43 := (if (reads[1]! != 0) then false else (reads[1]! != 0))
    let x44 := (if (reads[3]! != 0) then false else (reads[2]! != 0))
    let x45 := (if (reads[3]! != 0) then false else (reads[3]! != 0))
    let x46 := (if (reads[5]! != 0) then false else (reads[4]! != 0))
    let x47 := (if (reads[5]! != 0) then false else (reads[5]! != 0))
    let x48 := (if (reads[7]! != 0) then false else (reads[6]! != 0))
    let x49 := (if (reads[7]! != 0) then false else (reads[7]! != 0))
    [(if x42 then 1 else 0), (if x43 then 1 else 0), (if x44 then 1 else 0), (if x45 then 1 else 0), (if x46 then 1 else 0), (if x47 then 1 else 0), (if x48 then 1 else 0), (if x49 then 1 else 0), x38, (if x39 then 1 else 0), x40, (if x41 then 1 else 0)])
def ChiselLockingArbiterCL_actionBodies : List ActionBody := [
  { name := "testbench(ChiselLockingArbiterCL.recv[0])",
    reads := [0, 1, 2, 3, 22, 23, 24],
    writes := [0, 1, 2, 3],
    runReads := (fun reads =>
    let x51 := (reads[5]! % 18446744073709551616)
    let x52 := (reads[6]! != 0)
    let x53 := (if (reads[4]! != 0) then true else (reads[0]! != 0))
    let x54 := (if (reads[4]! != 0) then false else (reads[1]! != 0))
    let x55 := (if (reads[4]! != 0) then x51 else (reads[2]! % 18446744073709551616))
    let x56 := (if (reads[4]! != 0) then x52 else (reads[3]! != 0))
    [(if x53 then 1 else 0), (if x54 then 1 else 0), x55, (if x56 then 1 else 0)]) },
  { name := "testbench(ChiselLockingArbiterCL.recv[1])",
    reads := [4, 5, 6, 7, 25, 26, 27],
    writes := [4, 5, 6, 7],
    runReads := (fun reads =>
    let x58 := (reads[5]! % 18446744073709551616)
    let x59 := (reads[6]! != 0)
    let x60 := (if (reads[4]! != 0) then true else (reads[0]! != 0))
    let x61 := (if (reads[4]! != 0) then false else (reads[1]! != 0))
    let x62 := (if (reads[4]! != 0) then x58 else (reads[2]! % 18446744073709551616))
    let x63 := (if (reads[4]! != 0) then x59 else (reads[3]! != 0))
    [(if x60 then 1 else 0), (if x61 then 1 else 0), x62, (if x63 then 1 else 0)]) },
  { name := "testbench(ChiselLockingArbiterCL.recv[2])",
    reads := [8, 9, 10, 11, 28, 29, 30],
    writes := [8, 9, 10, 11],
    runReads := (fun reads =>
    let x65 := (reads[5]! % 18446744073709551616)
    let x66 := (reads[6]! != 0)
    let x67 := (if (reads[4]! != 0) then true else (reads[0]! != 0))
    let x68 := (if (reads[4]! != 0) then false else (reads[1]! != 0))
    let x69 := (if (reads[4]! != 0) then x65 else (reads[2]! % 18446744073709551616))
    let x70 := (if (reads[4]! != 0) then x66 else (reads[3]! != 0))
    [(if x67 then 1 else 0), (if x68 then 1 else 0), x69, (if x70 then 1 else 0)]) },
  { name := "testbench(ChiselLockingArbiterCL.recv[3])",
    reads := [12, 13, 14, 15, 31, 32, 33],
    writes := [12, 13, 14, 15],
    runReads := (fun reads =>
    let x72 := (reads[5]! % 18446744073709551616)
    let x73 := (reads[6]! != 0)
    let x74 := (if (reads[4]! != 0) then true else (reads[0]! != 0))
    let x75 := (if (reads[4]! != 0) then false else (reads[1]! != 0))
    let x76 := (if (reads[4]! != 0) then x72 else (reads[2]! % 18446744073709551616))
    let x77 := (if (reads[4]! != 0) then x73 else (reads[3]! != 0))
    [(if x74 then 1 else 0), (if x75 then 1 else 0), x76, (if x77 then 1 else 0)]) },
  { name := "testbench(ChiselLockingArbiterCL.chosen)",
    reads := [0, 4, 8, 12, 16, 19, 35],
    writes := [38],
    runReads := (fun reads =>
    let cse0 := ((2 > 1) && (!((reads[4]! % 4294967296) == 0)))
    let x134 := 0
    let x135 := 0
    let x136 := (if ((reads[6]! != 0) && (reads[0]! != 0)) then (Nat.lor (Nat.land x134 (18446744073709551615 - (if x135 >= 64 then 0 else (1 * 2 ^ x135) % 18446744073709551616))) (if x135 >= 64 then 0 else (1 * 2 ^ x135) % 18446744073709551616)) else x134)
    let x137 := (if (reads[6]! != 0) then ((x135 + 1) % 18446744073709551616) else x135)
    let x138 := (if ((reads[6]! != 0) && (reads[1]! != 0)) then (Nat.lor (Nat.land x136 (18446744073709551615 - (if x137 >= 64 then 0 else (1 * 2 ^ x137) % 18446744073709551616))) (if x137 >= 64 then 0 else (1 * 2 ^ x137) % 18446744073709551616)) else x136)
    let x139 := (if (reads[6]! != 0) then ((x137 + 1) % 18446744073709551616) else x137)
    let x140 := (if ((reads[6]! != 0) && (reads[2]! != 0)) then (Nat.lor (Nat.land x138 (18446744073709551615 - (if x139 >= 64 then 0 else (1 * 2 ^ x139) % 18446744073709551616))) (if x139 >= 64 then 0 else (1 * 2 ^ x139) % 18446744073709551616)) else x138)
    let x141 := (if (reads[6]! != 0) then ((x139 + 1) % 18446744073709551616) else x139)
    let x142 := (if ((reads[6]! != 0) && (reads[3]! != 0)) then (Nat.lor (Nat.land x140 (18446744073709551615 - (if x141 >= 64 then 0 else (1 * 2 ^ x141) % 18446744073709551616))) (if x141 >= 64 then 0 else (1 * 2 ^ x141) % 18446744073709551616)) else x140)
    let x144 := x142
    let x145 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
    let x146 := false
    let x147 := 0
    let x92 := (Nat.land (if x147 >= 64 then 0 else x144 / 2 ^ x147) 1)
    let x93 := (x92 == 1)
    let x94 := cse0
    let x95 := (!x94)
    let x96 := ((reads[6]! != 0) && x95 && x93 && (!x146))
    let x151 := (if x96 then ((x147 / 1) % 4294967296) else x145)
    let x152 := (if x96 then true else x146)
    let x100 := ((reads[6]! != 0) && x95)
    let x154 := (if x100 then ((x147 + 1) % 18446744073709551616) else x147)
    let x101 := (Nat.land (if x154 >= 64 then 0 else x144 / 2 ^ x154) 1)
    let x102 := (x101 == 1)
    let x106 := ((reads[6]! != 0) && x95 && x102 && (!x152))
    let x158 := (if x106 then ((x154 / 1) % 4294967296) else x151)
    let x159 := (if x106 then true else x152)
    let x160 := (if x100 then ((x154 + 1) % 18446744073709551616) else x154)
    let x107 := (Nat.land (if x160 >= 64 then 0 else x144 / 2 ^ x160) 1)
    let x108 := (x107 == 1)
    let x112 := ((reads[6]! != 0) && x95 && x108 && (!x159))
    let x164 := (if x112 then ((x160 / 1) % 4294967296) else x158)
    let x165 := (if x112 then true else x159)
    let x166 := (if x100 then ((x160 + 1) % 18446744073709551616) else x160)
    let x170 := (if ((reads[6]! != 0) && x95 && ((Nat.land (if x166 >= 64 then 0 else x144 / 2 ^ x166) 1) == 1) && (!x165)) then ((x166 / 1) % 4294967296) else x164)
    [(if (reads[6]! != 0) then (if cse0 then (reads[5]! % 4294967296) else x170) else 0)]) },
  { name := "testbench(ChiselLockingArbiterCL.out_valid)",
    reads := [0, 4, 8, 12, 16, 19, 37],
    writes := [41],
    runReads := (fun reads =>
    let cse0 := ((2 > 1) && (!((reads[4]! % 4294967296) == 0)))
    let x213 := 0
    let x214 := 0
    let x215 := (if ((reads[6]! != 0) && (reads[0]! != 0)) then (Nat.lor (Nat.land x213 (18446744073709551615 - (if x214 >= 64 then 0 else (1 * 2 ^ x214) % 18446744073709551616))) (if x214 >= 64 then 0 else (1 * 2 ^ x214) % 18446744073709551616)) else x213)
    let x216 := (if (reads[6]! != 0) then ((x214 + 1) % 18446744073709551616) else x214)
    let x217 := (if ((reads[6]! != 0) && (reads[1]! != 0)) then (Nat.lor (Nat.land x215 (18446744073709551615 - (if x216 >= 64 then 0 else (1 * 2 ^ x216) % 18446744073709551616))) (if x216 >= 64 then 0 else (1 * 2 ^ x216) % 18446744073709551616)) else x215)
    let x218 := (if (reads[6]! != 0) then ((x216 + 1) % 18446744073709551616) else x216)
    let x219 := (if ((reads[6]! != 0) && (reads[2]! != 0)) then (Nat.lor (Nat.land x217 (18446744073709551615 - (if x218 >= 64 then 0 else (1 * 2 ^ x218) % 18446744073709551616))) (if x218 >= 64 then 0 else (1 * 2 ^ x218) % 18446744073709551616)) else x217)
    let x220 := (if (reads[6]! != 0) then ((x218 + 1) % 18446744073709551616) else x218)
    let x221 := (if ((reads[6]! != 0) && (reads[3]! != 0)) then (Nat.lor (Nat.land x219 (18446744073709551615 - (if x220 >= 64 then 0 else (1 * 2 ^ x220) % 18446744073709551616))) (if x220 >= 64 then 0 else (1 * 2 ^ x220) % 18446744073709551616)) else x219)
    let x223 := x221
    let x225 := false
    let x226 := 0
    let x92 := cse0
    let x93 := (!x92)
    let x231 := (if ((reads[6]! != 0) && x93 && ((Nat.land (if x226 >= 64 then 0 else x223 / 2 ^ x226) 1) == 1) && (!x225)) then true else x225)
    let x94 := ((reads[6]! != 0) && x93)
    let x233 := (if x94 then ((x226 + 1) % 18446744073709551616) else x226)
    let x238 := (if ((reads[6]! != 0) && x93 && ((Nat.land (if x233 >= 64 then 0 else x223 / 2 ^ x233) 1) == 1) && (!x231)) then true else x231)
    let x239 := (if x94 then ((x233 + 1) % 18446744073709551616) else x233)
    let x244 := (if ((reads[6]! != 0) && x93 && ((Nat.land (if x239 >= 64 then 0 else x223 / 2 ^ x239) 1) == 1) && (!x238)) then true else x238)
    let x245 := (if x94 then ((x239 + 1) % 18446744073709551616) else x239)
    let x250 := (if ((reads[6]! != 0) && x93 && ((Nat.land (if x245 >= 64 then 0 else x223 / 2 ^ x245) 1) == 1) && (!x244)) then true else x244)
    [(if (if (reads[6]! != 0) then (if cse0 then ((Nat.land (if (reads[5]! % 4294967296) >= 64 then 0 else x221 / 2 ^ (reads[5]! % 4294967296)) 1) == 1) else x250) else false) then 1 else 0)]) },
  { name := "testbench(ChiselLockingArbiterCL.out_data)",
    reads := [0, 2, 4, 6, 8, 10, 12, 14, 16, 19, 36],
    writes := [39, 40],
    runReads := (fun reads =>
    let x173 := 0
    let x174 := 0
    let x175 := (if ((reads[10]! != 0) && (reads[0]! != 0)) then (Nat.lor (Nat.land x173 (18446744073709551615 - (if x174 >= 64 then 0 else (1 * 2 ^ x174) % 18446744073709551616))) (if x174 >= 64 then 0 else (1 * 2 ^ x174) % 18446744073709551616)) else x173)
    let x176 := (if (reads[10]! != 0) then ((x174 + 1) % 18446744073709551616) else x174)
    let x177 := (if ((reads[10]! != 0) && (reads[2]! != 0)) then (Nat.lor (Nat.land x175 (18446744073709551615 - (if x176 >= 64 then 0 else (1 * 2 ^ x176) % 18446744073709551616))) (if x176 >= 64 then 0 else (1 * 2 ^ x176) % 18446744073709551616)) else x175)
    let x178 := (if (reads[10]! != 0) then ((x176 + 1) % 18446744073709551616) else x176)
    let x179 := (if ((reads[10]! != 0) && (reads[4]! != 0)) then (Nat.lor (Nat.land x177 (18446744073709551615 - (if x178 >= 64 then 0 else (1 * 2 ^ x178) % 18446744073709551616))) (if x178 >= 64 then 0 else (1 * 2 ^ x178) % 18446744073709551616)) else x177)
    let x180 := (if (reads[10]! != 0) then ((x178 + 1) % 18446744073709551616) else x178)
    let x181 := (if ((reads[10]! != 0) && (reads[6]! != 0)) then (Nat.lor (Nat.land x179 (18446744073709551615 - (if x180 >= 64 then 0 else (1 * 2 ^ x180) % 18446744073709551616))) (if x180 >= 64 then 0 else (1 * 2 ^ x180) % 18446744073709551616)) else x179)
    let x183 := x181
    let x184 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
    let x185 := false
    let x186 := 0
    let x92 := (Nat.land (if x186 >= 64 then 0 else x183 / 2 ^ x186) 1)
    let x93 := (x92 == 1)
    let x94 := ((2 > 1) && (!((reads[8]! % 4294967296) == 0)))
    let x95 := (!x94)
    let x96 := ((reads[10]! != 0) && x95 && x93 && (!x185))
    let x190 := (if x96 then ((x186 / 1) % 4294967296) else x184)
    let x191 := (if x96 then true else x185)
    let x100 := ((reads[10]! != 0) && x95)
    let x193 := (if x100 then ((x186 + 1) % 18446744073709551616) else x186)
    let x101 := (Nat.land (if x193 >= 64 then 0 else x183 / 2 ^ x193) 1)
    let x102 := (x101 == 1)
    let x106 := ((reads[10]! != 0) && x95 && x102 && (!x191))
    let x197 := (if x106 then ((x193 / 1) % 4294967296) else x190)
    let x198 := (if x106 then true else x191)
    let x199 := (if x100 then ((x193 + 1) % 18446744073709551616) else x193)
    let x107 := (Nat.land (if x199 >= 64 then 0 else x183 / 2 ^ x199) 1)
    let x108 := (x107 == 1)
    let x112 := ((reads[10]! != 0) && x95 && x108 && (!x198))
    let x203 := (if x112 then ((x199 / 1) % 4294967296) else x197)
    let x204 := (if x112 then true else x198)
    let x205 := (if x100 then ((x199 + 1) % 18446744073709551616) else x199)
    let x209 := (if ((reads[10]! != 0) && x95 && ((Nat.land (if x205 >= 64 then 0 else x183 / 2 ^ x205) 1) == 1) && (!x204)) then ((x205 / 1) % 4294967296) else x203)
    let x212 := (if x94 then (reads[9]! % 4294967296) else x209)
    [(if (if (reads[10]! != 0) then (if ((Nat.land (if x212 >= 64 then 0 else x181 / 2 ^ x212) 1) == 1) then true else false) else false) then 1 else 0), (if (reads[10]! != 0) then (if ((Nat.land (if x212 >= 64 then 0 else x181 / 2 ^ x212) 1) == 1) then (if (x212 == 0) then (reads[1]! % 18446744073709551616) else (if (x212 == 1) then (reads[3]! % 18446744073709551616) else (if (x212 == 2) then (reads[5]! % 18446744073709551616) else (reads[7]! % 18446744073709551616)))) else 0) else 0)]) },
  { name := "ChiselLockingArbiterCL.arbitrate",
    reads := [0, 1, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 34],
    writes := [1, 5, 9, 13, 17, 18, 20, 21],
    runReads := (fun reads =>
    let x78 := 0
    let x79 := 0
    let x80 := (if (reads[0]! != 0) then (Nat.lor (Nat.land x78 (18446744073709551615 - (if x79 >= 64 then 0 else (1 * 2 ^ x79) % 18446744073709551616))) (if x79 >= 64 then 0 else (1 * 2 ^ x79) % 18446744073709551616)) else x78)
    let x81 := ((x79 + 1) % 18446744073709551616)
    let x82 := (if (reads[3]! != 0) then (Nat.lor (Nat.land x80 (18446744073709551615 - (if x81 >= 64 then 0 else (1 * 2 ^ x81) % 18446744073709551616))) (if x81 >= 64 then 0 else (1 * 2 ^ x81) % 18446744073709551616)) else x80)
    let x83 := ((x81 + 1) % 18446744073709551616)
    let x84 := (if (reads[6]! != 0) then (Nat.lor (Nat.land x82 (18446744073709551615 - (if x83 >= 64 then 0 else (1 * 2 ^ x83) % 18446744073709551616))) (if x83 >= 64 then 0 else (1 * 2 ^ x83) % 18446744073709551616)) else x82)
    let x85 := ((x83 + 1) % 18446744073709551616)
    let x86 := (if (reads[9]! != 0) then (Nat.lor (Nat.land x84 (18446744073709551615 - (if x85 >= 64 then 0 else (1 * 2 ^ x85) % 18446744073709551616))) (if x85 >= 64 then 0 else (1 * 2 ^ x85) % 18446744073709551616)) else x84)
    let x88 := x86
    let x89 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
    let x90 := false
    let x91 := 0
    let x92 := (Nat.land (if x91 >= 64 then 0 else x88 / 2 ^ x91) 1)
    let x93 := (x92 == 1)
    let x94 := ((2 > 1) && (!((reads[12]! % 4294967296) == 0)))
    let x95 := (!x94)
    let x96 := (x95 && x93 && (!x90))
    let x97 := (if x96 then ((x91 / 1) % 4294967296) else x89)
    let x98 := (if x96 then true else x90)
    let x99 := (if x95 then ((x91 + 1) % 18446744073709551616) else x91)
    let x100 := (Nat.land (if x99 >= 64 then 0 else x88 / 2 ^ x99) 1)
    let x101 := (x100 == 1)
    let x102 := (x95 && x101 && (!x98))
    let x103 := (if x102 then ((x99 / 1) % 4294967296) else x97)
    let x104 := (if x102 then true else x98)
    let x105 := (if x95 then ((x99 + 1) % 18446744073709551616) else x99)
    let x106 := (Nat.land (if x105 >= 64 then 0 else x88 / 2 ^ x105) 1)
    let x107 := (x106 == 1)
    let x108 := (x95 && x107 && (!x104))
    let x109 := (if x108 then ((x105 / 1) % 4294967296) else x103)
    let x110 := (if x108 then true else x104)
    let x111 := (if x95 then ((x105 + 1) % 18446744073709551616) else x105)
    let x115 := (if (x95 && ((Nat.land (if x111 >= 64 then 0 else x88 / 2 ^ x111) 1) == 1) && (!x110)) then ((x111 / 1) % 4294967296) else x109)
    let x118 := (if x94 then (reads[15]! % 4294967296) else x115)
    let x120 := (if (x118 == 0) then (reads[2]! != 0) else (if (x118 == 1) then (reads[5]! != 0) else (if (x118 == 2) then (reads[8]! != 0) else (reads[11]! != 0))))
    let x112 := (Nat.land (if x118 >= 64 then 0 else x86 / 2 ^ x118) 1)
    let x113 := (x112 == 1)
    let x125 := (if (x113 && (reads[18]! != 0) && (x118 == 0)) then true else (reads[1]! != 0))
    let x126 := (if (x113 && (reads[18]! != 0) && (x118 == 1)) then true else (reads[4]! != 0))
    let x127 := (if (x113 && (reads[18]! != 0) && (x118 == 2)) then true else (reads[7]! != 0))
    let x128 := (if (x113 && (reads[18]! != 0) && (x118 == 3)) then true else (reads[10]! != 0))
    let x114 := (x113 && (reads[18]! != 0) && (2 > 1) && x120)
    let x130 := (if x114 then x118 else (reads[17]! % 4294967296))
    let x131 := (if x114 then true else (reads[16]! != 0))
    let x132 := (if x114 then (if ((2 / 1) % 4294967296) = 0 then (((reads[12]! % 4294967296) + 1) % 4294967296) else (((reads[12]! % 4294967296) + 1) % 4294967296) % ((2 / 1) % 4294967296)) else (reads[14]! % 4294967296))
    let x133 := (if x114 then true else (reads[13]! != 0))
    [(if x125 then 1 else 0), (if x126 then 1 else 0), (if x127 then 1 else 0), (if x128 then 1 else 0), (if x133 then 1 else 0), x132, (if x131 then 1 else 0), x130]) },
]
def ChiselLockingArbiterCL_summaries : List (String × Summary) :=
  ChiselLockingArbiterCL_actionBodies.map fun b => (b.name, b.summary)
def ChiselLockingArbiterCL_edgeComplete : Bool :=
  edgeCompleteBool ChiselLockingArbiterCL_actionBodies ChiselLockingArbiterCL_edges
theorem ChiselLockingArbiterCL_edgeComplete_true : ChiselLockingArbiterCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem ChiselLockingArbiterCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (ChiselLockingArbiterCL_actionBodies.map ActionBody.toAction) ChiselLockingArbiterCL_edges o₁)
    (h₂ : isLinearExtension (ChiselLockingArbiterCL_actionBodies.map ActionBody.toAction) ChiselLockingArbiterCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match ChiselLockingArbiterCL_commitBody.toAction.run s with | .ok s' => execSchedule (ChiselLockingArbiterCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match ChiselLockingArbiterCL_commitBody.toAction.run s with | .ok s' => execSchedule (ChiselLockingArbiterCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant ChiselLockingArbiterCL_commitBody ChiselLockingArbiterCL_actionBodies ChiselLockingArbiterCL_edges ChiselLockingArbiterCL_edgeComplete_true h₁ h₂ s
def comp_ChiselLockingArbiterCL : CorpusComp where
  name := "ChiselLockingArbiterCL"
  init := ChiselLockingArbiterCL_init
  step := ChiselLockingArbiterCL_step
  stateNames := ["req[0].valid", "req[0].consumed", "req[0].payload.data", "req[0].payload.wants_lock", "req[1].valid", "req[1].consumed", "req[1].payload.data", "req[1].payload.wants_lock", "req[2].valid", "req[2].consumed", "req[2].payload.data", "req[2].payload.wants_lock", "req[3].valid", "req[3].consumed", "req[3].payload.data", "req[3].payload.wants_lock", "lock_count", "lock_count_next.valid", "lock_count_next.value", "lock_idx", "lock_idx_next.valid", "lock_idx_next.value"]
  inputNames := ["recv_0_called", "recv_0_arg0.data", "recv_0_arg0.wants_lock", "recv_1_called", "recv_1_arg0.data", "recv_1_arg0.wants_lock", "recv_2_called", "recv_2_arg0.data", "recv_2_arg0.wants_lock", "recv_3_called", "recv_3_arg0.data", "recv_3_arg0.wants_lock", "send_site0_ok", "chosen_called", "out_data_called", "out_valid_called"]
  outputNames := ["chosen_ret", "out_data_ret.is_some", "out_data_ret.value", "out_valid_ret"]
  obligationNames := ["div-zero", "oob", "slot-lifecycle"]
  leaves := ChiselLockingArbiterCL_leaves
  summaries := ChiselLockingArbiterCL_summaries
  actions := ChiselLockingArbiterCL_actions
  edges := ChiselLockingArbiterCL_edges
  order := ChiselLockingArbiterCL_order
  commitBody := ChiselLockingArbiterCL_commitBody
  actionBodies := ChiselLockingArbiterCL_actionBodies
  extSize := 42
  scheduleTabled := none

end RatchetFormalLean.Corpus
