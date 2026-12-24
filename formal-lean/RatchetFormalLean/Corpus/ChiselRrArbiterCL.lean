import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## ChiselRrArbiterCL: state=15 inputs=12 step=258 schedule=["testbench(ChiselRrArbiterCL.recv[0])", "testbench(ChiselRrArbiterCL.recv[1])", "testbench(ChiselRrArbiterCL.recv[2])", "testbench(ChiselRrArbiterCL.recv[3])", "ChiselRrArbiterCL.arbitrate", "testbench(ChiselRrArbiterCL.chosen)", "testbench(ChiselRrArbiterCL.out_data)", "testbench(ChiselRrArbiterCL.out_valid)"] -/
def ChiselRrArbiterCL_leaves : List Leaf := [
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
  ⟨12, "last_grant", .state, none⟩,
  ⟨13, "last_grant_next.valid", .pendingSlot, none⟩,
  ⟨14, "last_grant_next.value", .next, none⟩,
]
def ChiselRrArbiterCL_actions : List String := ["testbench(ChiselRrArbiterCL.recv[0])", "testbench(ChiselRrArbiterCL.recv[1])", "testbench(ChiselRrArbiterCL.recv[2])", "testbench(ChiselRrArbiterCL.recv[3])", "testbench(ChiselRrArbiterCL.chosen)", "testbench(ChiselRrArbiterCL.out_valid)", "testbench(ChiselRrArbiterCL.out_data)", "ChiselRrArbiterCL.arbitrate"]
def ChiselRrArbiterCL_edges : List Edge := [(0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (1, 5), (1, 6), (1, 7), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7)]
def ChiselRrArbiterCL_order : List Nat := [0, 1, 2, 3, 7, 4, 6, 5]
def ChiselRrArbiterCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), 0]
private def ChiselRrArbiterCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def ChiselRrArbiterCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x27 := (if (env[13]! != 0) then (env[14]! % 4294967296) else (env[12]! % 4294967296))
  let x28 := false
  let x29 := (if (env[1]! != 0) then false else (env[0]! != 0))
  let x30 := (if (env[1]! != 0) then false else (env[1]! != 0))
  let x31 := (if (env[4]! != 0) then false else (env[3]! != 0))
  let x32 := (if (env[4]! != 0) then false else (env[4]! != 0))
  let x33 := (if (env[7]! != 0) then false else (env[6]! != 0))
  let x34 := (if (env[7]! != 0) then false else (env[7]! != 0))
  let x35 := (if (env[10]! != 0) then false else (env[9]! != 0))
  let x36 := (if (env[10]! != 0) then false else (env[10]! != 0))
  let x37 := 0
  let x38 := (env[16]! % 18446744073709551616)
  let x39 := (if (env[15]! != 0) then true else x29)
  let x40 := (if (env[15]! != 0) then false else x30)
  let x41 := (if (env[15]! != 0) then x38 else (env[2]! % 18446744073709551616))
  let x42 := 1
  let x43 := (env[18]! % 18446744073709551616)
  let x44 := (if (env[17]! != 0) then true else x31)
  let x45 := (if (env[17]! != 0) then false else x32)
  let x46 := (if (env[17]! != 0) then x43 else (env[5]! % 18446744073709551616))
  let x47 := 2
  let x48 := (env[20]! % 18446744073709551616)
  let x49 := (if (env[19]! != 0) then true else x33)
  let x50 := (if (env[19]! != 0) then false else x34)
  let x51 := (if (env[19]! != 0) then x48 else (env[8]! % 18446744073709551616))
  let x52 := 3
  let x53 := (env[22]! % 18446744073709551616)
  let x54 := (if (env[21]! != 0) then true else x35)
  let x55 := (if (env[21]! != 0) then false else x36)
  let x56 := (if (env[21]! != 0) then x53 else (env[11]! % 18446744073709551616))
  let x57 := 0
  let x58 := 0
  let x59 := (if x39 then (Nat.lor (Nat.land x57 (18446744073709551615 - (if x58 >= 64 then 0 else (1 * 2 ^ x58) % 18446744073709551616))) (if x58 >= 64 then 0 else (1 * 2 ^ x58) % 18446744073709551616)) else x57)
  let x60 := ((x58 + 1) % 18446744073709551616)
  let x61 := (if x44 then (Nat.lor (Nat.land x59 (18446744073709551615 - (if x60 >= 64 then 0 else (1 * 2 ^ x60) % 18446744073709551616))) (if x60 >= 64 then 0 else (1 * 2 ^ x60) % 18446744073709551616)) else x59)
  let x62 := ((x60 + 1) % 18446744073709551616)
  let x63 := (if x49 then (Nat.lor (Nat.land x61 (18446744073709551615 - (if x62 >= 64 then 0 else (1 * 2 ^ x62) % 18446744073709551616))) (if x62 >= 64 then 0 else (1 * 2 ^ x62) % 18446744073709551616)) else x61)
  let x64 := ((x62 + 1) % 18446744073709551616)
  let x65 := (if x54 then (Nat.lor (Nat.land x63 (18446744073709551615 - (if x64 >= 64 then 0 else (1 * 2 ^ x64) % 18446744073709551616))) (if x64 >= 64 then 0 else (1 * 2 ^ x64) % 18446744073709551616)) else x63)
  let x66 := ((x64 + 1) % 18446744073709551616)
  let x67 := x65
  let x68 := x27
  let x69 := 0
  let x70 := 0
  let x71 := (if ((((x70 / 1) % 4294967296) > x68) && ((Nat.land (if x70 >= 64 then 0 else x67 / 2 ^ x70) 1) == 1)) then (Nat.lor (Nat.land x69 (18446744073709551615 - (if x70 >= 64 then 0 else (1 * 2 ^ x70) % 18446744073709551616))) (if x70 >= 64 then 0 else (1 * 2 ^ x70) % 18446744073709551616)) else x69)
  let x72 := ((x70 + 1) % 18446744073709551616)
  let x73 := (if ((((x72 / 1) % 4294967296) > x68) && ((Nat.land (if x72 >= 64 then 0 else x67 / 2 ^ x72) 1) == 1)) then (Nat.lor (Nat.land x71 (18446744073709551615 - (if x72 >= 64 then 0 else (1 * 2 ^ x72) % 18446744073709551616))) (if x72 >= 64 then 0 else (1 * 2 ^ x72) % 18446744073709551616)) else x71)
  let x74 := ((x72 + 1) % 18446744073709551616)
  let x75 := (if ((((x74 / 1) % 4294967296) > x68) && ((Nat.land (if x74 >= 64 then 0 else x67 / 2 ^ x74) 1) == 1)) then (Nat.lor (Nat.land x73 (18446744073709551615 - (if x74 >= 64 then 0 else (1 * 2 ^ x74) % 18446744073709551616))) (if x74 >= 64 then 0 else (1 * 2 ^ x74) % 18446744073709551616)) else x73)
  let x76 := ((x74 + 1) % 18446744073709551616)
  let x77 := (if ((((x76 / 1) % 4294967296) > x68) && ((Nat.land (if x76 >= 64 then 0 else x67 / 2 ^ x76) 1) == 1)) then (Nat.lor (Nat.land x75 (18446744073709551615 - (if x76 >= 64 then 0 else (1 * 2 ^ x76) % 18446744073709551616))) (if x76 >= 64 then 0 else (1 * 2 ^ x76) % 18446744073709551616)) else x75)
  let x78 := ((x76 + 1) % 18446744073709551616)
  let x79 := x77
  let x80 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x81 := false
  let x82 := 0
  let x83 := (Nat.land (if x82 >= 64 then 0 else x79 / 2 ^ x82) 1)
  let x84 := (x83 == 1)
  let x85 := ((!(x77 == 0)) && x84 && (!x81))
  let x86 := (if x85 then ((x82 / 1) % 4294967296) else x80)
  let x87 := (if x85 then true else x81)
  let x88 := (if (!(x77 == 0)) then ((x82 + 1) % 18446744073709551616) else x82)
  let x89 := (Nat.land (if x88 >= 64 then 0 else x79 / 2 ^ x88) 1)
  let x90 := (x89 == 1)
  env |>.push x27 |>.push (if x28 then 1 else 0) |>.push (if x29 then 1 else 0) |>.push (if x30 then 1 else 0) |>.push (if x31 then 1 else 0) |>.push (if x32 then 1 else 0) |>.push (if x33 then 1 else 0) |>.push (if x34 then 1 else 0) |>.push (if x35 then 1 else 0) |>.push (if x36 then 1 else 0) |>.push x37 |>.push x38 |>.push (if x39 then 1 else 0) |>.push (if x40 then 1 else 0) |>.push x41 |>.push x42 |>.push x43 |>.push (if x44 then 1 else 0) |>.push (if x45 then 1 else 0) |>.push x46 |>.push x47 |>.push x48 |>.push (if x49 then 1 else 0) |>.push (if x50 then 1 else 0) |>.push x51 |>.push x52 |>.push x53 |>.push (if x54 then 1 else 0) |>.push (if x55 then 1 else 0) |>.push x56 |>.push x57 |>.push x58 |>.push x59 |>.push x60 |>.push x61 |>.push x62 |>.push x63 |>.push x64 |>.push x65 |>.push x66 |>.push x67 |>.push x68 |>.push x69 |>.push x70 |>.push x71 |>.push x72 |>.push x73 |>.push x74 |>.push x75 |>.push x76 |>.push x77 |>.push x78 |>.push x79 |>.push x80 |>.push (if x81 then 1 else 0) |>.push x82 |>.push x83 |>.push (if x84 then 1 else 0) |>.push (if x85 then 1 else 0) |>.push x86 |>.push (if x87 then 1 else 0) |>.push x88 |>.push x89 |>.push (if x90 then 1 else 0)
private def ChiselRrArbiterCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x91 := ((!((env[77]! % 18446744073709551616) == 0)) && (env[90]! != 0) && (!(env[87]! != 0)))
  let x92 := (if x91 then (((env[88]! % 18446744073709551616) / 1) % 4294967296) else (env[86]! % 4294967296))
  let x93 := (if x91 then true else (env[87]! != 0))
  let x94 := (if (!((env[77]! % 18446744073709551616) == 0)) then (((env[88]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[88]! % 18446744073709551616))
  let x95 := (Nat.land (if x94 >= 64 then 0 else (env[79]! % 18446744073709551616) / 2 ^ x94) 1)
  let x96 := (x95 == 1)
  let x97 := ((!((env[77]! % 18446744073709551616) == 0)) && x96 && (!x93))
  let x98 := (if x97 then ((x94 / 1) % 4294967296) else x92)
  let x99 := (if x97 then true else x93)
  let x100 := (if (!((env[77]! % 18446744073709551616) == 0)) then ((x94 + 1) % 18446744073709551616) else x94)
  let x101 := (Nat.land (if x100 >= 64 then 0 else (env[79]! % 18446744073709551616) / 2 ^ x100) 1)
  let x102 := (x101 == 1)
  let x103 := ((!((env[77]! % 18446744073709551616) == 0)) && x102 && (!x99))
  let x104 := (if x103 then ((x100 / 1) % 4294967296) else x98)
  let x105 := (if x103 then true else x99)
  let x106 := (if (!((env[77]! % 18446744073709551616) == 0)) then ((x100 + 1) % 18446744073709551616) else x100)
  let x107 := (env[67]! % 18446744073709551616)
  let x108 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x109 := false
  let x110 := 0
  let x111 := (Nat.land (if x110 >= 64 then 0 else x107 / 2 ^ x110) 1)
  let x112 := (!(!((env[77]! % 18446744073709551616) == 0)))
  let x113 := (x111 == 1)
  let x114 := (x112 && x113 && (!x109))
  let x115 := (if x114 then ((x110 / 1) % 4294967296) else x108)
  let x116 := (if x114 then true else x109)
  let x117 := (if x112 then ((x110 + 1) % 18446744073709551616) else x110)
  let x118 := (Nat.land (if x117 >= 64 then 0 else x107 / 2 ^ x117) 1)
  let x119 := (x118 == 1)
  let x120 := (x112 && x119 && (!x116))
  let x121 := (if x120 then ((x117 / 1) % 4294967296) else x115)
  let x122 := (if x120 then true else x116)
  let x123 := (if x112 then ((x117 + 1) % 18446744073709551616) else x117)
  let x124 := (Nat.land (if x123 >= 64 then 0 else x107 / 2 ^ x123) 1)
  let x125 := (x124 == 1)
  let x126 := (x112 && x125 && (!x122))
  let x127 := (if x126 then ((x123 / 1) % 4294967296) else x121)
  let x128 := (if x126 then true else x122)
  let x129 := (if x112 then ((x123 + 1) % 18446744073709551616) else x123)
  let x130 := (Nat.land (if x129 >= 64 then 0 else x107 / 2 ^ x129) 1)
  let x131 := (x130 == 1)
  let x132 := (x112 && x131 && (!x128))
  let x133 := (if x132 then ((x129 / 1) % 4294967296) else x127)
  let x134 := (if x132 then true else x128)
  let x135 := (if x112 then ((x129 + 1) % 18446744073709551616) else x129)
  let x136 := (if (!((env[77]! % 18446744073709551616) == 0)) then x104 else x133)
  let x137 := (if (!((env[77]! % 18446744073709551616) == 0)) then x105 else x134)
  let x138 := (if (x136 == 0) then (env[41]! % 18446744073709551616) else (if (x136 == 1) then (env[46]! % 18446744073709551616) else (if (x136 == 2) then (env[51]! % 18446744073709551616) else (env[56]! % 18446744073709551616))))
  let x139 := x136
  let x140 := (if (x137 && (env[23]! != 0) && (x136 == 0)) then true else (env[40]! != 0))
  let x141 := (if (x137 && (env[23]! != 0) && (x136 == 1)) then true else (env[45]! != 0))
  let x142 := (if (x137 && (env[23]! != 0) && (x136 == 2)) then true else (env[50]! != 0))
  let x143 := (if (x137 && (env[23]! != 0) && (x136 == 3)) then true else (env[55]! != 0))
  let x144 := (if (x137 && (env[23]! != 0)) then x136 else (env[14]! % 4294967296))
  let x145 := (if (x137 && (env[23]! != 0)) then true else (env[28]! != 0))
  let x146 := 0
  let x147 := 0
  let x148 := (if ((env[24]! != 0) && (env[39]! != 0)) then (Nat.lor (Nat.land x146 (18446744073709551615 - (if x147 >= 64 then 0 else (1 * 2 ^ x147) % 18446744073709551616))) (if x147 >= 64 then 0 else (1 * 2 ^ x147) % 18446744073709551616)) else x146)
  let x149 := (if (env[24]! != 0) then ((x147 + 1) % 18446744073709551616) else x147)
  let x150 := (if ((env[24]! != 0) && (env[44]! != 0)) then (Nat.lor (Nat.land x148 (18446744073709551615 - (if x149 >= 64 then 0 else (1 * 2 ^ x149) % 18446744073709551616))) (if x149 >= 64 then 0 else (1 * 2 ^ x149) % 18446744073709551616)) else x148)
  let x151 := (if (env[24]! != 0) then ((x149 + 1) % 18446744073709551616) else x149)
  let x152 := (if ((env[24]! != 0) && (env[49]! != 0)) then (Nat.lor (Nat.land x150 (18446744073709551615 - (if x151 >= 64 then 0 else (1 * 2 ^ x151) % 18446744073709551616))) (if x151 >= 64 then 0 else (1 * 2 ^ x151) % 18446744073709551616)) else x150)
  let x153 := (if (env[24]! != 0) then ((x151 + 1) % 18446744073709551616) else x151)
  let x154 := (if ((env[24]! != 0) && (env[54]! != 0)) then (Nat.lor (Nat.land x152 (18446744073709551615 - (if x153 >= 64 then 0 else (1 * 2 ^ x153) % 18446744073709551616))) (if x153 >= 64 then 0 else (1 * 2 ^ x153) % 18446744073709551616)) else x152)
  env |>.push (if x91 then 1 else 0) |>.push x92 |>.push (if x93 then 1 else 0) |>.push x94 |>.push x95 |>.push (if x96 then 1 else 0) |>.push (if x97 then 1 else 0) |>.push x98 |>.push (if x99 then 1 else 0) |>.push x100 |>.push x101 |>.push (if x102 then 1 else 0) |>.push (if x103 then 1 else 0) |>.push x104 |>.push (if x105 then 1 else 0) |>.push x106 |>.push x107 |>.push x108 |>.push (if x109 then 1 else 0) |>.push x110 |>.push x111 |>.push (if x112 then 1 else 0) |>.push (if x113 then 1 else 0) |>.push (if x114 then 1 else 0) |>.push x115 |>.push (if x116 then 1 else 0) |>.push x117 |>.push x118 |>.push (if x119 then 1 else 0) |>.push (if x120 then 1 else 0) |>.push x121 |>.push (if x122 then 1 else 0) |>.push x123 |>.push x124 |>.push (if x125 then 1 else 0) |>.push (if x126 then 1 else 0) |>.push x127 |>.push (if x128 then 1 else 0) |>.push x129 |>.push x130 |>.push (if x131 then 1 else 0) |>.push (if x132 then 1 else 0) |>.push x133 |>.push (if x134 then 1 else 0) |>.push x135 |>.push x136 |>.push (if x137 then 1 else 0) |>.push x138 |>.push x139 |>.push (if x140 then 1 else 0) |>.push (if x141 then 1 else 0) |>.push (if x142 then 1 else 0) |>.push (if x143 then 1 else 0) |>.push x144 |>.push (if x145 then 1 else 0) |>.push x146 |>.push x147 |>.push x148 |>.push x149 |>.push x150 |>.push x151 |>.push x152 |>.push x153 |>.push x154
private def ChiselRrArbiterCL_chunk2 (env cseEnv : Array Nat) : Array Nat :=
  let x155 := (if (env[24]! != 0) then (((env[153]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[153]! % 18446744073709551616))
  let x156 := (env[154]! % 18446744073709551616)
  let x157 := (env[27]! % 4294967296)
  let x158 := 0
  let x159 := 0
  let x160 := (if ((env[24]! != 0) && (((x159 / 1) % 4294967296) > x157) && ((Nat.land (if x159 >= 64 then 0 else x156 / 2 ^ x159) 1) == 1)) then (Nat.lor (Nat.land x158 (18446744073709551615 - (if x159 >= 64 then 0 else (1 * 2 ^ x159) % 18446744073709551616))) (if x159 >= 64 then 0 else (1 * 2 ^ x159) % 18446744073709551616)) else x158)
  let x161 := (if (env[24]! != 0) then ((x159 + 1) % 18446744073709551616) else x159)
  let x162 := (if ((env[24]! != 0) && (((x161 / 1) % 4294967296) > x157) && ((Nat.land (if x161 >= 64 then 0 else x156 / 2 ^ x161) 1) == 1)) then (Nat.lor (Nat.land x160 (18446744073709551615 - (if x161 >= 64 then 0 else (1 * 2 ^ x161) % 18446744073709551616))) (if x161 >= 64 then 0 else (1 * 2 ^ x161) % 18446744073709551616)) else x160)
  let x163 := (if (env[24]! != 0) then ((x161 + 1) % 18446744073709551616) else x161)
  let x164 := (if ((env[24]! != 0) && (((x163 / 1) % 4294967296) > x157) && ((Nat.land (if x163 >= 64 then 0 else x156 / 2 ^ x163) 1) == 1)) then (Nat.lor (Nat.land x162 (18446744073709551615 - (if x163 >= 64 then 0 else (1 * 2 ^ x163) % 18446744073709551616))) (if x163 >= 64 then 0 else (1 * 2 ^ x163) % 18446744073709551616)) else x162)
  let x165 := (if (env[24]! != 0) then ((x163 + 1) % 18446744073709551616) else x163)
  let x166 := (if ((env[24]! != 0) && (((x165 / 1) % 4294967296) > x157) && ((Nat.land (if x165 >= 64 then 0 else x156 / 2 ^ x165) 1) == 1)) then (Nat.lor (Nat.land x164 (18446744073709551615 - (if x165 >= 64 then 0 else (1 * 2 ^ x165) % 18446744073709551616))) (if x165 >= 64 then 0 else (1 * 2 ^ x165) % 18446744073709551616)) else x164)
  let x167 := (if (env[24]! != 0) then ((x165 + 1) % 18446744073709551616) else x165)
  let x168 := x166
  let x169 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x170 := false
  let x171 := 0
  let x172 := (Nat.land (if x171 >= 64 then 0 else x168 / 2 ^ x171) 1)
  let x173 := (x172 == 1)
  let x174 := ((env[24]! != 0) && (!(x166 == 0)) && x173 && (!x170))
  let x175 := (if x174 then ((x171 / 1) % 4294967296) else x169)
  let x176 := (if x174 then true else x170)
  let x177 := ((env[24]! != 0) && (!(x166 == 0)))
  let x178 := (if x177 then ((x171 + 1) % 18446744073709551616) else x171)
  let x179 := (Nat.land (if x178 >= 64 then 0 else x168 / 2 ^ x178) 1)
  let x180 := (x179 == 1)
  let x181 := ((env[24]! != 0) && (!(x166 == 0)) && x180 && (!x176))
  let x182 := (if x181 then ((x178 / 1) % 4294967296) else x175)
  let x183 := (if x181 then true else x176)
  let x184 := (if x177 then ((x178 + 1) % 18446744073709551616) else x178)
  let x185 := (Nat.land (if x184 >= 64 then 0 else x168 / 2 ^ x184) 1)
  let x186 := (x185 == 1)
  let x187 := ((env[24]! != 0) && (!(x166 == 0)) && x186 && (!x183))
  let x188 := (if x187 then ((x184 / 1) % 4294967296) else x182)
  let x189 := (if x187 then true else x183)
  let x190 := (if x177 then ((x184 + 1) % 18446744073709551616) else x184)
  let x191 := (Nat.land (if x190 >= 64 then 0 else x168 / 2 ^ x190) 1)
  let x192 := (x191 == 1)
  let x193 := ((env[24]! != 0) && (!(x166 == 0)) && x192 && (!x189))
  let x194 := (if x193 then ((x190 / 1) % 4294967296) else x188)
  let x195 := (if x193 then true else x189)
  let x196 := (if x177 then ((x190 + 1) % 18446744073709551616) else x190)
  let x197 := x156
  let x198 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x199 := false
  let x200 := 0
  let x201 := (!(!(x166 == 0)))
  let x202 := (Nat.land (if x200 >= 64 then 0 else x197 / 2 ^ x200) 1)
  let x203 := (x202 == 1)
  let x204 := ((env[24]! != 0) && x201 && x203 && (!x199))
  let x205 := (if x204 then ((x200 / 1) % 4294967296) else x198)
  let x206 := (if x204 then true else x199)
  let x207 := ((env[24]! != 0) && x201)
  let x208 := (if x207 then ((x200 + 1) % 18446744073709551616) else x200)
  let x209 := (Nat.land (if x208 >= 64 then 0 else x197 / 2 ^ x208) 1)
  let x210 := (x209 == 1)
  let x211 := ((env[24]! != 0) && x201 && x210 && (!x206))
  let x212 := (if x211 then ((x208 / 1) % 4294967296) else x205)
  let x213 := (if x211 then true else x206)
  let x214 := (if x207 then ((x208 + 1) % 18446744073709551616) else x208)
  let x215 := (Nat.land (if x214 >= 64 then 0 else x197 / 2 ^ x214) 1)
  let x216 := (x215 == 1)
  let x217 := ((env[24]! != 0) && x201 && x216 && (!x213))
  let x218 := (if x217 then ((x214 / 1) % 4294967296) else x212)
  env |>.push x155 |>.push x156 |>.push x157 |>.push x158 |>.push x159 |>.push x160 |>.push x161 |>.push x162 |>.push x163 |>.push x164 |>.push x165 |>.push x166 |>.push x167 |>.push x168 |>.push x169 |>.push (if x170 then 1 else 0) |>.push x171 |>.push x172 |>.push (if x173 then 1 else 0) |>.push (if x174 then 1 else 0) |>.push x175 |>.push (if x176 then 1 else 0) |>.push (if x177 then 1 else 0) |>.push x178 |>.push x179 |>.push (if x180 then 1 else 0) |>.push (if x181 then 1 else 0) |>.push x182 |>.push (if x183 then 1 else 0) |>.push x184 |>.push x185 |>.push (if x186 then 1 else 0) |>.push (if x187 then 1 else 0) |>.push x188 |>.push (if x189 then 1 else 0) |>.push x190 |>.push x191 |>.push (if x192 then 1 else 0) |>.push (if x193 then 1 else 0) |>.push x194 |>.push (if x195 then 1 else 0) |>.push x196 |>.push x197 |>.push x198 |>.push (if x199 then 1 else 0) |>.push x200 |>.push (if x201 then 1 else 0) |>.push x202 |>.push (if x203 then 1 else 0) |>.push (if x204 then 1 else 0) |>.push x205 |>.push (if x206 then 1 else 0) |>.push (if x207 then 1 else 0) |>.push x208 |>.push x209 |>.push (if x210 then 1 else 0) |>.push (if x211 then 1 else 0) |>.push x212 |>.push (if x213 then 1 else 0) |>.push x214 |>.push x215 |>.push (if x216 then 1 else 0) |>.push (if x217 then 1 else 0) |>.push x218
private def ChiselRrArbiterCL_chunk3 (env cseEnv : Array Nat) : Array Nat :=
  let x219 := (if (env[217]! != 0) then true else (env[213]! != 0))
  let x220 := (if (env[207]! != 0) then (((env[214]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[214]! % 18446744073709551616))
  let x221 := (Nat.land (if x220 >= 64 then 0 else (env[197]! % 18446744073709551616) / 2 ^ x220) 1)
  let x222 := (x221 == 1)
  let x223 := ((env[24]! != 0) && (env[201]! != 0) && x222 && (!x219))
  let x224 := (if x223 then ((x220 / 1) % 4294967296) else (env[218]! % 4294967296))
  let x225 := (if x223 then true else x219)
  let x226 := (if (env[207]! != 0) then ((x220 + 1) % 18446744073709551616) else x220)
  let x227 := 0
  let x228 := 0
  let x229 := (if ((env[25]! != 0) && (env[39]! != 0)) then (Nat.lor (Nat.land x227 (18446744073709551615 - (if x228 >= 64 then 0 else (1 * 2 ^ x228) % 18446744073709551616))) (if x228 >= 64 then 0 else (1 * 2 ^ x228) % 18446744073709551616)) else x227)
  let x230 := (if (env[25]! != 0) then ((x228 + 1) % 18446744073709551616) else x228)
  let x231 := (if ((env[25]! != 0) && (env[44]! != 0)) then (Nat.lor (Nat.land x229 (18446744073709551615 - (if x230 >= 64 then 0 else (1 * 2 ^ x230) % 18446744073709551616))) (if x230 >= 64 then 0 else (1 * 2 ^ x230) % 18446744073709551616)) else x229)
  let x232 := (if (env[25]! != 0) then ((x230 + 1) % 18446744073709551616) else x230)
  let x233 := (if ((env[25]! != 0) && (env[49]! != 0)) then (Nat.lor (Nat.land x231 (18446744073709551615 - (if x232 >= 64 then 0 else (1 * 2 ^ x232) % 18446744073709551616))) (if x232 >= 64 then 0 else (1 * 2 ^ x232) % 18446744073709551616)) else x231)
  let x234 := (if (env[25]! != 0) then ((x232 + 1) % 18446744073709551616) else x232)
  let x235 := (if ((env[25]! != 0) && (env[54]! != 0)) then (Nat.lor (Nat.land x233 (18446744073709551615 - (if x234 >= 64 then 0 else (1 * 2 ^ x234) % 18446744073709551616))) (if x234 >= 64 then 0 else (1 * 2 ^ x234) % 18446744073709551616)) else x233)
  let x236 := (if (env[25]! != 0) then ((x234 + 1) % 18446744073709551616) else x234)
  let x237 := x235
  let x238 := (env[27]! % 4294967296)
  let x239 := 0
  let x240 := 0
  let x241 := (if ((env[25]! != 0) && (((x240 / 1) % 4294967296) > x238) && ((Nat.land (if x240 >= 64 then 0 else x237 / 2 ^ x240) 1) == 1)) then (Nat.lor (Nat.land x239 (18446744073709551615 - (if x240 >= 64 then 0 else (1 * 2 ^ x240) % 18446744073709551616))) (if x240 >= 64 then 0 else (1 * 2 ^ x240) % 18446744073709551616)) else x239)
  let x242 := (if (env[25]! != 0) then ((x240 + 1) % 18446744073709551616) else x240)
  let x243 := (if ((env[25]! != 0) && (((x242 / 1) % 4294967296) > x238) && ((Nat.land (if x242 >= 64 then 0 else x237 / 2 ^ x242) 1) == 1)) then (Nat.lor (Nat.land x241 (18446744073709551615 - (if x242 >= 64 then 0 else (1 * 2 ^ x242) % 18446744073709551616))) (if x242 >= 64 then 0 else (1 * 2 ^ x242) % 18446744073709551616)) else x241)
  let x244 := (if (env[25]! != 0) then ((x242 + 1) % 18446744073709551616) else x242)
  let x245 := (if ((env[25]! != 0) && (((x244 / 1) % 4294967296) > x238) && ((Nat.land (if x244 >= 64 then 0 else x237 / 2 ^ x244) 1) == 1)) then (Nat.lor (Nat.land x243 (18446744073709551615 - (if x244 >= 64 then 0 else (1 * 2 ^ x244) % 18446744073709551616))) (if x244 >= 64 then 0 else (1 * 2 ^ x244) % 18446744073709551616)) else x243)
  let x246 := (if (env[25]! != 0) then ((x244 + 1) % 18446744073709551616) else x244)
  let x247 := (if ((env[25]! != 0) && (((x246 / 1) % 4294967296) > x238) && ((Nat.land (if x246 >= 64 then 0 else x237 / 2 ^ x246) 1) == 1)) then (Nat.lor (Nat.land x245 (18446744073709551615 - (if x246 >= 64 then 0 else (1 * 2 ^ x246) % 18446744073709551616))) (if x246 >= 64 then 0 else (1 * 2 ^ x246) % 18446744073709551616)) else x245)
  let x248 := (if (env[25]! != 0) then ((x246 + 1) % 18446744073709551616) else x246)
  let x249 := x247
  let x250 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x251 := false
  let x252 := 0
  let x253 := (Nat.land (if x252 >= 64 then 0 else x249 / 2 ^ x252) 1)
  let x254 := (x253 == 1)
  let x255 := ((env[25]! != 0) && (!(x247 == 0)) && x254 && (!x251))
  let x256 := (if x255 then ((x252 / 1) % 4294967296) else x250)
  let x257 := (if x255 then true else x251)
  let x258 := ((env[25]! != 0) && (!(x247 == 0)))
  let x259 := (if x258 then ((x252 + 1) % 18446744073709551616) else x252)
  let x260 := (Nat.land (if x259 >= 64 then 0 else x249 / 2 ^ x259) 1)
  let x261 := (x260 == 1)
  let x262 := ((env[25]! != 0) && (!(x247 == 0)) && x261 && (!x257))
  let x263 := (if x262 then ((x259 / 1) % 4294967296) else x256)
  let x264 := (if x262 then true else x257)
  let x265 := (if x258 then ((x259 + 1) % 18446744073709551616) else x259)
  let x266 := (Nat.land (if x265 >= 64 then 0 else x249 / 2 ^ x265) 1)
  let x267 := (x266 == 1)
  let x268 := ((env[25]! != 0) && (!(x247 == 0)) && x267 && (!x264))
  let x269 := (if x268 then ((x265 / 1) % 4294967296) else x263)
  let x270 := (if x268 then true else x264)
  let x271 := (if x258 then ((x265 + 1) % 18446744073709551616) else x265)
  let x272 := (Nat.land (if x271 >= 64 then 0 else x249 / 2 ^ x271) 1)
  let x273 := (x272 == 1)
  let x274 := ((env[25]! != 0) && (!(x247 == 0)) && x273 && (!x270))
  let x275 := (if x274 then ((x271 / 1) % 4294967296) else x269)
  let x276 := (if x274 then true else x270)
  let x277 := (if x258 then ((x271 + 1) % 18446744073709551616) else x271)
  let x278 := x237
  let x279 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x280 := false
  let x281 := 0
  let x282 := (!(!(x247 == 0)))
  env |>.push (if x219 then 1 else 0) |>.push x220 |>.push x221 |>.push (if x222 then 1 else 0) |>.push (if x223 then 1 else 0) |>.push x224 |>.push (if x225 then 1 else 0) |>.push x226 |>.push x227 |>.push x228 |>.push x229 |>.push x230 |>.push x231 |>.push x232 |>.push x233 |>.push x234 |>.push x235 |>.push x236 |>.push x237 |>.push x238 |>.push x239 |>.push x240 |>.push x241 |>.push x242 |>.push x243 |>.push x244 |>.push x245 |>.push x246 |>.push x247 |>.push x248 |>.push x249 |>.push x250 |>.push (if x251 then 1 else 0) |>.push x252 |>.push x253 |>.push (if x254 then 1 else 0) |>.push (if x255 then 1 else 0) |>.push x256 |>.push (if x257 then 1 else 0) |>.push (if x258 then 1 else 0) |>.push x259 |>.push x260 |>.push (if x261 then 1 else 0) |>.push (if x262 then 1 else 0) |>.push x263 |>.push (if x264 then 1 else 0) |>.push x265 |>.push x266 |>.push (if x267 then 1 else 0) |>.push (if x268 then 1 else 0) |>.push x269 |>.push (if x270 then 1 else 0) |>.push x271 |>.push x272 |>.push (if x273 then 1 else 0) |>.push (if x274 then 1 else 0) |>.push x275 |>.push (if x276 then 1 else 0) |>.push x277 |>.push x278 |>.push x279 |>.push (if x280 then 1 else 0) |>.push x281 |>.push (if x282 then 1 else 0)
private def ChiselRrArbiterCL_chunk4 (env cseEnv : Array Nat) : Array Nat :=
  let x283 := (Nat.land (if (env[281]! % 18446744073709551616) >= 64 then 0 else (env[278]! % 18446744073709551616) / 2 ^ (env[281]! % 18446744073709551616)) 1)
  let x284 := (x283 == 1)
  let x285 := ((env[25]! != 0) && (env[282]! != 0) && x284 && (!(env[280]! != 0)))
  let x286 := (if x285 then (((env[281]! % 18446744073709551616) / 1) % 4294967296) else (env[279]! % 4294967296))
  let x287 := (if x285 then true else (env[280]! != 0))
  let x288 := ((env[25]! != 0) && (env[282]! != 0))
  let x289 := (if x288 then (((env[281]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[281]! % 18446744073709551616))
  let x290 := (Nat.land (if x289 >= 64 then 0 else (env[278]! % 18446744073709551616) / 2 ^ x289) 1)
  let x291 := (x290 == 1)
  let x292 := ((env[25]! != 0) && (env[282]! != 0) && x291 && (!x287))
  let x293 := (if x292 then ((x289 / 1) % 4294967296) else x286)
  let x294 := (if x292 then true else x287)
  let x295 := (if x288 then ((x289 + 1) % 18446744073709551616) else x289)
  let x296 := (Nat.land (if x295 >= 64 then 0 else (env[278]! % 18446744073709551616) / 2 ^ x295) 1)
  let x297 := (x296 == 1)
  let x298 := ((env[25]! != 0) && (env[282]! != 0) && x297 && (!x294))
  let x299 := (if x298 then ((x295 / 1) % 4294967296) else x293)
  let x300 := (if x298 then true else x294)
  let x301 := (if x288 then ((x295 + 1) % 18446744073709551616) else x295)
  let x302 := (Nat.land (if x301 >= 64 then 0 else (env[278]! % 18446744073709551616) / 2 ^ x301) 1)
  let x303 := (x302 == 1)
  let x304 := ((env[25]! != 0) && (env[282]! != 0) && x303 && (!x300))
  let x305 := (if x304 then ((x301 / 1) % 4294967296) else x299)
  let x306 := (if x304 then true else x300)
  let x307 := (if x288 then ((x301 + 1) % 18446744073709551616) else x301)
  let x308 := (if (!((env[247]! % 18446744073709551616) == 0)) then (env[275]! % 4294967296) else x305)
  let x309 := (if (!((env[247]! % 18446744073709551616) == 0)) then (env[276]! != 0) else x306)
  let x310 := 0
  let x311 := 0
  let x312 := (if ((env[26]! != 0) && (env[39]! != 0)) then (Nat.lor (Nat.land x310 (18446744073709551615 - (if x311 >= 64 then 0 else (1 * 2 ^ x311) % 18446744073709551616))) (if x311 >= 64 then 0 else (1 * 2 ^ x311) % 18446744073709551616)) else x310)
  let x313 := (if (env[26]! != 0) then ((x311 + 1) % 18446744073709551616) else x311)
  let x314 := (if ((env[26]! != 0) && (env[44]! != 0)) then (Nat.lor (Nat.land x312 (18446744073709551615 - (if x313 >= 64 then 0 else (1 * 2 ^ x313) % 18446744073709551616))) (if x313 >= 64 then 0 else (1 * 2 ^ x313) % 18446744073709551616)) else x312)
  let x315 := (if (env[26]! != 0) then ((x313 + 1) % 18446744073709551616) else x313)
  let x316 := (if ((env[26]! != 0) && (env[49]! != 0)) then (Nat.lor (Nat.land x314 (18446744073709551615 - (if x315 >= 64 then 0 else (1 * 2 ^ x315) % 18446744073709551616))) (if x315 >= 64 then 0 else (1 * 2 ^ x315) % 18446744073709551616)) else x314)
  let x317 := (if (env[26]! != 0) then ((x315 + 1) % 18446744073709551616) else x315)
  let x318 := (if ((env[26]! != 0) && (env[54]! != 0)) then (Nat.lor (Nat.land x316 (18446744073709551615 - (if x317 >= 64 then 0 else (1 * 2 ^ x317) % 18446744073709551616))) (if x317 >= 64 then 0 else (1 * 2 ^ x317) % 18446744073709551616)) else x316)
  let x319 := (if (env[26]! != 0) then ((x317 + 1) % 18446744073709551616) else x317)
  let x320 := x318
  let x321 := (env[27]! % 4294967296)
  let x322 := 0
  let x323 := 0
  let x324 := (if ((env[26]! != 0) && (((x323 / 1) % 4294967296) > x321) && ((Nat.land (if x323 >= 64 then 0 else x320 / 2 ^ x323) 1) == 1)) then (Nat.lor (Nat.land x322 (18446744073709551615 - (if x323 >= 64 then 0 else (1 * 2 ^ x323) % 18446744073709551616))) (if x323 >= 64 then 0 else (1 * 2 ^ x323) % 18446744073709551616)) else x322)
  let x325 := (if (env[26]! != 0) then ((x323 + 1) % 18446744073709551616) else x323)
  let x326 := (if ((env[26]! != 0) && (((x325 / 1) % 4294967296) > x321) && ((Nat.land (if x325 >= 64 then 0 else x320 / 2 ^ x325) 1) == 1)) then (Nat.lor (Nat.land x324 (18446744073709551615 - (if x325 >= 64 then 0 else (1 * 2 ^ x325) % 18446744073709551616))) (if x325 >= 64 then 0 else (1 * 2 ^ x325) % 18446744073709551616)) else x324)
  let x327 := (if (env[26]! != 0) then ((x325 + 1) % 18446744073709551616) else x325)
  let x328 := (if ((env[26]! != 0) && (((x327 / 1) % 4294967296) > x321) && ((Nat.land (if x327 >= 64 then 0 else x320 / 2 ^ x327) 1) == 1)) then (Nat.lor (Nat.land x326 (18446744073709551615 - (if x327 >= 64 then 0 else (1 * 2 ^ x327) % 18446744073709551616))) (if x327 >= 64 then 0 else (1 * 2 ^ x327) % 18446744073709551616)) else x326)
  let x329 := (if (env[26]! != 0) then ((x327 + 1) % 18446744073709551616) else x327)
  let x330 := (if ((env[26]! != 0) && (((x329 / 1) % 4294967296) > x321) && ((Nat.land (if x329 >= 64 then 0 else x320 / 2 ^ x329) 1) == 1)) then (Nat.lor (Nat.land x328 (18446744073709551615 - (if x329 >= 64 then 0 else (1 * 2 ^ x329) % 18446744073709551616))) (if x329 >= 64 then 0 else (1 * 2 ^ x329) % 18446744073709551616)) else x328)
  let x331 := (if (env[26]! != 0) then ((x329 + 1) % 18446744073709551616) else x329)
  let x332 := x330
  let x333 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x334 := false
  let x335 := 0
  let x336 := (Nat.land (if x335 >= 64 then 0 else x332 / 2 ^ x335) 1)
  let x337 := (x336 == 1)
  let x338 := ((env[26]! != 0) && (!(x330 == 0)) && x337 && (!x334))
  let x339 := (if x338 then ((x335 / 1) % 4294967296) else x333)
  let x340 := (if x338 then true else x334)
  let x341 := ((env[26]! != 0) && (!(x330 == 0)))
  let x342 := (if x341 then ((x335 + 1) % 18446744073709551616) else x335)
  let x343 := (Nat.land (if x342 >= 64 then 0 else x332 / 2 ^ x342) 1)
  let x344 := (x343 == 1)
  let x345 := ((env[26]! != 0) && (!(x330 == 0)) && x344 && (!x340))
  let x346 := (if x345 then ((x342 / 1) % 4294967296) else x339)
  env |>.push x283 |>.push (if x284 then 1 else 0) |>.push (if x285 then 1 else 0) |>.push x286 |>.push (if x287 then 1 else 0) |>.push (if x288 then 1 else 0) |>.push x289 |>.push x290 |>.push (if x291 then 1 else 0) |>.push (if x292 then 1 else 0) |>.push x293 |>.push (if x294 then 1 else 0) |>.push x295 |>.push x296 |>.push (if x297 then 1 else 0) |>.push (if x298 then 1 else 0) |>.push x299 |>.push (if x300 then 1 else 0) |>.push x301 |>.push x302 |>.push (if x303 then 1 else 0) |>.push (if x304 then 1 else 0) |>.push x305 |>.push (if x306 then 1 else 0) |>.push x307 |>.push x308 |>.push (if x309 then 1 else 0) |>.push x310 |>.push x311 |>.push x312 |>.push x313 |>.push x314 |>.push x315 |>.push x316 |>.push x317 |>.push x318 |>.push x319 |>.push x320 |>.push x321 |>.push x322 |>.push x323 |>.push x324 |>.push x325 |>.push x326 |>.push x327 |>.push x328 |>.push x329 |>.push x330 |>.push x331 |>.push x332 |>.push x333 |>.push (if x334 then 1 else 0) |>.push x335 |>.push x336 |>.push (if x337 then 1 else 0) |>.push (if x338 then 1 else 0) |>.push x339 |>.push (if x340 then 1 else 0) |>.push (if x341 then 1 else 0) |>.push x342 |>.push x343 |>.push (if x344 then 1 else 0) |>.push (if x345 then 1 else 0) |>.push x346
private def ChiselRrArbiterCL_chunk5 (env cseEnv : Array Nat) : Array Nat :=
  let x347 := (if (env[345]! != 0) then true else (env[340]! != 0))
  let x348 := (if (env[341]! != 0) then (((env[342]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[342]! % 18446744073709551616))
  let x349 := (Nat.land (if x348 >= 64 then 0 else (env[332]! % 18446744073709551616) / 2 ^ x348) 1)
  let x350 := (x349 == 1)
  let x351 := ((env[26]! != 0) && (!((env[330]! % 18446744073709551616) == 0)) && x350 && (!x347))
  let x352 := (if x351 then ((x348 / 1) % 4294967296) else (env[346]! % 4294967296))
  let x353 := (if x351 then true else x347)
  let x354 := (if (env[341]! != 0) then ((x348 + 1) % 18446744073709551616) else x348)
  let x355 := (Nat.land (if x354 >= 64 then 0 else (env[332]! % 18446744073709551616) / 2 ^ x354) 1)
  let x356 := (x355 == 1)
  let x357 := ((env[26]! != 0) && (!((env[330]! % 18446744073709551616) == 0)) && x356 && (!x353))
  let x358 := (if x357 then ((x354 / 1) % 4294967296) else x352)
  let x359 := (if x357 then true else x353)
  let x360 := (if (env[341]! != 0) then ((x354 + 1) % 18446744073709551616) else x354)
  let x361 := (env[320]! % 18446744073709551616)
  let x362 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x363 := false
  let x364 := 0
  let x365 := (!(!((env[330]! % 18446744073709551616) == 0)))
  let x366 := (Nat.land (if x364 >= 64 then 0 else x361 / 2 ^ x364) 1)
  let x367 := (x366 == 1)
  let x368 := ((env[26]! != 0) && x365 && x367 && (!x363))
  let x369 := (if x368 then ((x364 / 1) % 4294967296) else x362)
  let x370 := (if x368 then true else x363)
  let x371 := ((env[26]! != 0) && x365)
  let x372 := (if x371 then ((x364 + 1) % 18446744073709551616) else x364)
  let x373 := (Nat.land (if x372 >= 64 then 0 else x361 / 2 ^ x372) 1)
  let x374 := (x373 == 1)
  let x375 := ((env[26]! != 0) && x365 && x374 && (!x370))
  let x376 := (if x375 then ((x372 / 1) % 4294967296) else x369)
  let x377 := (if x375 then true else x370)
  let x378 := (if x371 then ((x372 + 1) % 18446744073709551616) else x372)
  let x379 := (Nat.land (if x378 >= 64 then 0 else x361 / 2 ^ x378) 1)
  let x380 := (x379 == 1)
  let x381 := ((env[26]! != 0) && x365 && x380 && (!x377))
  let x382 := (if x381 then ((x378 / 1) % 4294967296) else x376)
  let x383 := (if x381 then true else x377)
  let x384 := (if x371 then ((x378 + 1) % 18446744073709551616) else x378)
  let x385 := (Nat.land (if x384 >= 64 then 0 else x361 / 2 ^ x384) 1)
  let x386 := (x385 == 1)
  let x387 := ((env[26]! != 0) && x365 && x386 && (!x383))
  let x388 := (if x387 then ((x384 / 1) % 4294967296) else x382)
  let x389 := (if x387 then true else x383)
  let x390 := (if x371 then ((x384 + 1) % 18446744073709551616) else x384)
  env |>.push (if x347 then 1 else 0) |>.push x348 |>.push x349 |>.push (if x350 then 1 else 0) |>.push (if x351 then 1 else 0) |>.push x352 |>.push (if x353 then 1 else 0) |>.push x354 |>.push x355 |>.push (if x356 then 1 else 0) |>.push (if x357 then 1 else 0) |>.push x358 |>.push (if x359 then 1 else 0) |>.push x360 |>.push x361 |>.push x362 |>.push (if x363 then 1 else 0) |>.push x364 |>.push (if x365 then 1 else 0) |>.push x366 |>.push (if x367 then 1 else 0) |>.push (if x368 then 1 else 0) |>.push x369 |>.push (if x370 then 1 else 0) |>.push (if x371 then 1 else 0) |>.push x372 |>.push x373 |>.push (if x374 then 1 else 0) |>.push (if x375 then 1 else 0) |>.push x376 |>.push (if x377 then 1 else 0) |>.push x378 |>.push x379 |>.push (if x380 then 1 else 0) |>.push (if x381 then 1 else 0) |>.push x382 |>.push (if x383 then 1 else 0) |>.push x384 |>.push x385 |>.push (if x386 then 1 else 0) |>.push (if x387 then 1 else 0) |>.push x388 |>.push (if x389 then 1 else 0) |>.push x390
def ChiselRrArbiterCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := ChiselRrArbiterCL_cse env
  let env := ChiselRrArbiterCL_chunk0 env cseEnv
  let env := ChiselRrArbiterCL_chunk1 env cseEnv
  let env := ChiselRrArbiterCL_chunk2 env cseEnv
  let env := ChiselRrArbiterCL_chunk3 env cseEnv
  let env := ChiselRrArbiterCL_chunk4 env cseEnv
  let env := ChiselRrArbiterCL_chunk5 env cseEnv
  let cse0 := (!(!((env[330]! % 18446744073709551616) == 0)))
  let cse1 := (!(!((env[247]! % 18446744073709551616) == 0)))
  let cse2 := (!(!((env[166]! % 18446744073709551616) == 0)))
  let cse3 := (!(!((env[77]! % 18446744073709551616) == 0)))
  let cse4 := (if ((env[136]! % 4294967296) == 2) then (env[49]! != 0) else (env[54]! != 0))
  let cse5 := (if ((env[136]! % 4294967296) == 1) then (env[44]! != 0) else cse4)
  let cse6 := (if ((env[136]! % 4294967296) == 0) then (env[39]! != 0) else cse5)
  let cse7 := (!cse6)
  ([(if (env[39]! != 0) then 1 else 0), (if (env[140]! != 0) then 1 else 0), (env[41]! % 18446744073709551616), (if (env[44]! != 0) then 1 else 0), (if (env[141]! != 0) then 1 else 0), (env[46]! % 18446744073709551616), (if (env[49]! != 0) then 1 else 0), (if (env[142]! != 0) then 1 else 0), (env[51]! % 18446744073709551616), (if (env[54]! != 0) then 1 else 0), (if (env[143]! != 0) then 1 else 0), (env[56]! % 18446744073709551616), (env[27]! % 4294967296), (if (env[145]! != 0) then 1 else 0), (env[144]! % 4294967296)], [(if (env[24]! != 0) then (if (!((env[166]! % 18446744073709551616) == 0)) then (env[194]! % 4294967296) else (env[224]! % 4294967296)) else 0), (if (if (env[25]! != 0) then (if (env[309]! != 0) then true else false) else false) then 1 else 0), (if (env[25]! != 0) then (if (env[309]! != 0) then (if ((env[308]! % 4294967296) == 0) then (env[41]! % 18446744073709551616) else (if ((env[308]! % 4294967296) == 1) then (env[46]! % 18446744073709551616) else (if ((env[308]! % 4294967296) == 2) then (env[51]! % 18446744073709551616) else (env[56]! % 18446744073709551616)))) else 0) else 0), (if (if (env[26]! != 0) then (if (!((env[330]! % 18446744073709551616) == 0)) then (env[359]! != 0) else (env[389]! != 0)) else false) then 1 else 0)], [(if (((env[15]! != 0) && (0 >= 4)) || ((env[17]! != 0) && (1 >= 4)) || ((env[19]! != 0) && (2 >= 4)) || ((env[21]! != 0) && (3 >= 4)) || (0 >= 4) || ((env[39]! != 0) && ((env[58]! % 18446744073709551616) >= 64)) || (1 >= 4) || ((env[44]! != 0) && ((env[60]! % 18446744073709551616) >= 64)) || (2 >= 4) || ((env[49]! != 0) && ((env[62]! % 18446744073709551616) >= 64)) || (3 >= 4) || ((env[54]! != 0) && ((env[64]! % 18446744073709551616) >= 64)) || (((((env[70]! % 18446744073709551616) / 1) % 4294967296) > (env[68]! % 4294967296)) && ((env[70]! % 18446744073709551616) >= 64)) || (((((env[70]! % 18446744073709551616) / 1) % 4294967296) > (env[68]! % 4294967296)) && ((Nat.land (if (env[70]! % 18446744073709551616) >= 64 then 0 else (env[67]! % 18446744073709551616) / 2 ^ (env[70]! % 18446744073709551616)) 1) == 1) && ((env[70]! % 18446744073709551616) >= 64)) || (((((env[72]! % 18446744073709551616) / 1) % 4294967296) > (env[68]! % 4294967296)) && ((env[72]! % 18446744073709551616) >= 64)) || (((((env[72]! % 18446744073709551616) / 1) % 4294967296) > (env[68]! % 4294967296)) && ((Nat.land (if (env[72]! % 18446744073709551616) >= 64 then 0 else (env[67]! % 18446744073709551616) / 2 ^ (env[72]! % 18446744073709551616)) 1) == 1) && ((env[72]! % 18446744073709551616) >= 64)) || (((((env[74]! % 18446744073709551616) / 1) % 4294967296) > (env[68]! % 4294967296)) && ((env[74]! % 18446744073709551616) >= 64)) || (((((env[74]! % 18446744073709551616) / 1) % 4294967296) > (env[68]! % 4294967296)) && ((Nat.land (if (env[74]! % 18446744073709551616) >= 64 then 0 else (env[67]! % 18446744073709551616) / 2 ^ (env[74]! % 18446744073709551616)) 1) == 1) && ((env[74]! % 18446744073709551616) >= 64)) || (((((env[76]! % 18446744073709551616) / 1) % 4294967296) > (env[68]! % 4294967296)) && ((env[76]! % 18446744073709551616) >= 64)) || (((((env[76]! % 18446744073709551616) / 1) % 4294967296) > (env[68]! % 4294967296)) && ((Nat.land (if (env[76]! % 18446744073709551616) >= 64 then 0 else (env[67]! % 18446744073709551616) / 2 ^ (env[76]! % 18446744073709551616)) 1) == 1) && ((env[76]! % 18446744073709551616) >= 64)) || ((!((env[77]! % 18446744073709551616) == 0)) && ((env[82]! % 18446744073709551616) >= 64)) || ((!((env[77]! % 18446744073709551616) == 0)) && ((env[88]! % 18446744073709551616) >= 64)) || ((!((env[77]! % 18446744073709551616) == 0)) && ((env[94]! % 18446744073709551616) >= 64)) || ((!((env[77]! % 18446744073709551616) == 0)) && ((env[100]! % 18446744073709551616) >= 64)) || (cse3 && ((env[110]! % 18446744073709551616) >= 64)) || (cse3 && ((env[117]! % 18446744073709551616) >= 64)) || (cse3 && ((env[123]! % 18446744073709551616) >= 64)) || (cse3 && ((env[129]! % 18446744073709551616) >= 64)) || ((env[137]! != 0) && ((env[136]! % 4294967296) >= 4)) || ((env[137]! != 0) && (env[23]! != 0) && ((env[136]! % 4294967296) >= 4)) || ((env[24]! != 0) && (0 >= 4)) || ((env[24]! != 0) && (env[39]! != 0) && ((env[147]! % 18446744073709551616) >= 64)) || ((env[24]! != 0) && (1 >= 4)) || ((env[24]! != 0) && (env[44]! != 0) && ((env[149]! % 18446744073709551616) >= 64)) || ((env[24]! != 0) && (2 >= 4)) || ((env[24]! != 0) && (env[49]! != 0) && ((env[151]! % 18446744073709551616) >= 64)) || ((env[24]! != 0) && (3 >= 4)) || ((env[24]! != 0) && (env[54]! != 0) && ((env[153]! % 18446744073709551616) >= 64)) || ((env[24]! != 0) && ((((env[159]! % 18446744073709551616) / 1) % 4294967296) > (env[157]! % 4294967296)) && ((env[159]! % 18446744073709551616) >= 64)) || ((env[24]! != 0) && ((((env[159]! % 18446744073709551616) / 1) % 4294967296) > (env[157]! % 4294967296)) && ((Nat.land (if (env[159]! % 18446744073709551616) >= 64 then 0 else (env[156]! % 18446744073709551616) / 2 ^ (env[159]! % 18446744073709551616)) 1) == 1) && ((env[159]! % 18446744073709551616) >= 64)) || ((env[24]! != 0) && ((((env[161]! % 18446744073709551616) / 1) % 4294967296) > (env[157]! % 4294967296)) && ((env[161]! % 18446744073709551616) >= 64)) || ((env[24]! != 0) && ((((env[161]! % 18446744073709551616) / 1) % 4294967296) > (env[157]! % 4294967296)) && ((Nat.land (if (env[161]! % 18446744073709551616) >= 64 then 0 else (env[156]! % 18446744073709551616) / 2 ^ (env[161]! % 18446744073709551616)) 1) == 1) && ((env[161]! % 18446744073709551616) >= 64)) || ((env[24]! != 0) && ((((env[163]! % 18446744073709551616) / 1) % 4294967296) > (env[157]! % 4294967296)) && ((env[163]! % 18446744073709551616) >= 64)) || ((env[24]! != 0) && ((((env[163]! % 18446744073709551616) / 1) % 4294967296) > (env[157]! % 4294967296)) && ((Nat.land (if (env[163]! % 18446744073709551616) >= 64 then 0 else (env[156]! % 18446744073709551616) / 2 ^ (env[163]! % 18446744073709551616)) 1) == 1) && ((env[163]! % 18446744073709551616) >= 64)) || ((env[24]! != 0) && ((((env[165]! % 18446744073709551616) / 1) % 4294967296) > (env[157]! % 4294967296)) && ((env[165]! % 18446744073709551616) >= 64)) || ((env[24]! != 0) && ((((env[165]! % 18446744073709551616) / 1) % 4294967296) > (env[157]! % 4294967296)) && ((Nat.land (if (env[165]! % 18446744073709551616) >= 64 then 0 else (env[156]! % 18446744073709551616) / 2 ^ (env[165]! % 18446744073709551616)) 1) == 1) && ((env[165]! % 18446744073709551616) >= 64)) || ((env[24]! != 0) && (!((env[166]! % 18446744073709551616) == 0)) && ((env[171]! % 18446744073709551616) >= 64)) || ((env[24]! != 0) && (!((env[166]! % 18446744073709551616) == 0)) && ((env[178]! % 18446744073709551616) >= 64)) || ((env[24]! != 0) && (!((env[166]! % 18446744073709551616) == 0)) && ((env[184]! % 18446744073709551616) >= 64)) || ((env[24]! != 0) && (!((env[166]! % 18446744073709551616) == 0)) && ((env[190]! % 18446744073709551616) >= 64)) || ((env[24]! != 0) && cse2 && ((env[200]! % 18446744073709551616) >= 64)) || ((env[24]! != 0) && cse2 && ((env[208]! % 18446744073709551616) >= 64)) || ((env[24]! != 0) && cse2 && ((env[214]! % 18446744073709551616) >= 64)) || ((env[24]! != 0) && cse2 && ((env[220]! % 18446744073709551616) >= 64)) || ((env[25]! != 0) && (0 >= 4)) || ((env[25]! != 0) && (env[39]! != 0) && ((env[228]! % 18446744073709551616) >= 64)) || ((env[25]! != 0) && (1 >= 4)) || ((env[25]! != 0) && (env[44]! != 0) && ((env[230]! % 18446744073709551616) >= 64)) || ((env[25]! != 0) && (2 >= 4)) || ((env[25]! != 0) && (env[49]! != 0) && ((env[232]! % 18446744073709551616) >= 64)) || ((env[25]! != 0) && (3 >= 4)) || ((env[25]! != 0) && (env[54]! != 0) && ((env[234]! % 18446744073709551616) >= 64)) || ((env[25]! != 0) && ((((env[240]! % 18446744073709551616) / 1) % 4294967296) > (env[238]! % 4294967296)) && ((env[240]! % 18446744073709551616) >= 64)) || ((env[25]! != 0) && ((((env[240]! % 18446744073709551616) / 1) % 4294967296) > (env[238]! % 4294967296)) && ((Nat.land (if (env[240]! % 18446744073709551616) >= 64 then 0 else (env[237]! % 18446744073709551616) / 2 ^ (env[240]! % 18446744073709551616)) 1) == 1) && ((env[240]! % 18446744073709551616) >= 64)) || ((env[25]! != 0) && ((((env[242]! % 18446744073709551616) / 1) % 4294967296) > (env[238]! % 4294967296)) && ((env[242]! % 18446744073709551616) >= 64)) || ((env[25]! != 0) && ((((env[242]! % 18446744073709551616) / 1) % 4294967296) > (env[238]! % 4294967296)) && ((Nat.land (if (env[242]! % 18446744073709551616) >= 64 then 0 else (env[237]! % 18446744073709551616) / 2 ^ (env[242]! % 18446744073709551616)) 1) == 1) && ((env[242]! % 18446744073709551616) >= 64)) || ((env[25]! != 0) && ((((env[244]! % 18446744073709551616) / 1) % 4294967296) > (env[238]! % 4294967296)) && ((env[244]! % 18446744073709551616) >= 64)) || ((env[25]! != 0) && ((((env[244]! % 18446744073709551616) / 1) % 4294967296) > (env[238]! % 4294967296)) && ((Nat.land (if (env[244]! % 18446744073709551616) >= 64 then 0 else (env[237]! % 18446744073709551616) / 2 ^ (env[244]! % 18446744073709551616)) 1) == 1) && ((env[244]! % 18446744073709551616) >= 64)) || ((env[25]! != 0) && ((((env[246]! % 18446744073709551616) / 1) % 4294967296) > (env[238]! % 4294967296)) && ((env[246]! % 18446744073709551616) >= 64)) || ((env[25]! != 0) && ((((env[246]! % 18446744073709551616) / 1) % 4294967296) > (env[238]! % 4294967296)) && ((Nat.land (if (env[246]! % 18446744073709551616) >= 64 then 0 else (env[237]! % 18446744073709551616) / 2 ^ (env[246]! % 18446744073709551616)) 1) == 1) && ((env[246]! % 18446744073709551616) >= 64)) || ((env[25]! != 0) && (!((env[247]! % 18446744073709551616) == 0)) && ((env[252]! % 18446744073709551616) >= 64)) || ((env[25]! != 0) && (!((env[247]! % 18446744073709551616) == 0)) && ((env[259]! % 18446744073709551616) >= 64)) || ((env[25]! != 0) && (!((env[247]! % 18446744073709551616) == 0)) && ((env[265]! % 18446744073709551616) >= 64)) || ((env[25]! != 0) && (!((env[247]! % 18446744073709551616) == 0)) && ((env[271]! % 18446744073709551616) >= 64)) || ((env[25]! != 0) && cse1 && ((env[281]! % 18446744073709551616) >= 64)) || ((env[25]! != 0) && cse1 && ((env[289]! % 18446744073709551616) >= 64)) || ((env[25]! != 0) && cse1 && ((env[295]! % 18446744073709551616) >= 64)) || ((env[25]! != 0) && cse1 && ((env[301]! % 18446744073709551616) >= 64)) || ((env[25]! != 0) && (env[309]! != 0) && ((env[308]! % 4294967296) >= 4)) || ((env[26]! != 0) && (0 >= 4)) || ((env[26]! != 0) && (env[39]! != 0) && ((env[311]! % 18446744073709551616) >= 64)) || ((env[26]! != 0) && (1 >= 4)) || ((env[26]! != 0) && (env[44]! != 0) && ((env[313]! % 18446744073709551616) >= 64)) || ((env[26]! != 0) && (2 >= 4)) || ((env[26]! != 0) && (env[49]! != 0) && ((env[315]! % 18446744073709551616) >= 64)) || ((env[26]! != 0) && (3 >= 4)) || ((env[26]! != 0) && (env[54]! != 0) && ((env[317]! % 18446744073709551616) >= 64)) || ((env[26]! != 0) && ((((env[323]! % 18446744073709551616) / 1) % 4294967296) > (env[321]! % 4294967296)) && ((env[323]! % 18446744073709551616) >= 64)) || ((env[26]! != 0) && ((((env[323]! % 18446744073709551616) / 1) % 4294967296) > (env[321]! % 4294967296)) && ((Nat.land (if (env[323]! % 18446744073709551616) >= 64 then 0 else (env[320]! % 18446744073709551616) / 2 ^ (env[323]! % 18446744073709551616)) 1) == 1) && ((env[323]! % 18446744073709551616) >= 64)) || ((env[26]! != 0) && ((((env[325]! % 18446744073709551616) / 1) % 4294967296) > (env[321]! % 4294967296)) && ((env[325]! % 18446744073709551616) >= 64)) || ((env[26]! != 0) && ((((env[325]! % 18446744073709551616) / 1) % 4294967296) > (env[321]! % 4294967296)) && ((Nat.land (if (env[325]! % 18446744073709551616) >= 64 then 0 else (env[320]! % 18446744073709551616) / 2 ^ (env[325]! % 18446744073709551616)) 1) == 1) && ((env[325]! % 18446744073709551616) >= 64)) || ((env[26]! != 0) && ((((env[327]! % 18446744073709551616) / 1) % 4294967296) > (env[321]! % 4294967296)) && ((env[327]! % 18446744073709551616) >= 64)) || ((env[26]! != 0) && ((((env[327]! % 18446744073709551616) / 1) % 4294967296) > (env[321]! % 4294967296)) && ((Nat.land (if (env[327]! % 18446744073709551616) >= 64 then 0 else (env[320]! % 18446744073709551616) / 2 ^ (env[327]! % 18446744073709551616)) 1) == 1) && ((env[327]! % 18446744073709551616) >= 64)) || ((env[26]! != 0) && ((((env[329]! % 18446744073709551616) / 1) % 4294967296) > (env[321]! % 4294967296)) && ((env[329]! % 18446744073709551616) >= 64)) || ((env[26]! != 0) && ((((env[329]! % 18446744073709551616) / 1) % 4294967296) > (env[321]! % 4294967296)) && ((Nat.land (if (env[329]! % 18446744073709551616) >= 64 then 0 else (env[320]! % 18446744073709551616) / 2 ^ (env[329]! % 18446744073709551616)) 1) == 1) && ((env[329]! % 18446744073709551616) >= 64)) || ((env[26]! != 0) && (!((env[330]! % 18446744073709551616) == 0)) && ((env[335]! % 18446744073709551616) >= 64)) || ((env[26]! != 0) && (!((env[330]! % 18446744073709551616) == 0)) && ((env[342]! % 18446744073709551616) >= 64)) || ((env[26]! != 0) && (!((env[330]! % 18446744073709551616) == 0)) && ((env[348]! % 18446744073709551616) >= 64)) || ((env[26]! != 0) && (!((env[330]! % 18446744073709551616) == 0)) && ((env[354]! % 18446744073709551616) >= 64)) || ((env[26]! != 0) && cse0 && ((env[364]! % 18446744073709551616) >= 64)) || ((env[26]! != 0) && cse0 && ((env[372]! % 18446744073709551616) >= 64)) || ((env[26]! != 0) && cse0 && ((env[378]! % 18446744073709551616) >= 64)) || ((env[26]! != 0) && cse0 && ((env[384]! % 18446744073709551616) >= 64))) then 1 else 0), (if (((env[15]! != 0) && (env[29]! != 0) && (!(env[30]! != 0))) || ((env[17]! != 0) && (env[31]! != 0) && (!(env[32]! != 0))) || ((env[19]! != 0) && (env[33]! != 0) && (!(env[34]! != 0))) || ((env[21]! != 0) && (env[35]! != 0) && (!(env[36]! != 0))) || ((env[137]! != 0) && cse7) || ((env[137]! != 0) && (env[23]! != 0) && (cse7 || (if ((env[136]! % 4294967296) == 0) then (env[40]! != 0) else (if ((env[136]! % 4294967296) == 1) then (env[45]! != 0) else (if ((env[136]! % 4294967296) == 2) then (env[50]! != 0) else (env[55]! != 0)))))) || ((env[25]! != 0) && (env[309]! != 0) && (!(if ((env[308]! % 4294967296) == 0) then (env[39]! != 0) else (if ((env[308]! % 4294967296) == 1) then (env[44]! != 0) else (if ((env[308]! % 4294967296) == 2) then (env[49]! != 0) else (env[54]! != 0))))))) then 1 else 0)], (((!(env[15]! != 0)) || (!(env[29]! != 0)) || (env[30]! != 0)) && ((!(env[17]! != 0)) || (!(env[31]! != 0)) || (env[32]! != 0)) && ((!(env[19]! != 0)) || (!(env[33]! != 0)) || (env[34]! != 0)) && ((!(env[21]! != 0)) || (!(env[35]! != 0)) || (env[36]! != 0))))
private def ChiselRrArbiterCL_body4_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x146 := 0
  let x147 := 0
  let x148 := (if ((reads[5]! != 0) && (reads[0]! != 0)) then (Nat.lor (Nat.land x146 (18446744073709551615 - (if x147 >= 64 then 0 else (1 * 2 ^ x147) % 18446744073709551616))) (if x147 >= 64 then 0 else (1 * 2 ^ x147) % 18446744073709551616)) else x146)
  let x149 := (if (reads[5]! != 0) then ((x147 + 1) % 18446744073709551616) else x147)
  let x150 := (if ((reads[5]! != 0) && (reads[1]! != 0)) then (Nat.lor (Nat.land x148 (18446744073709551615 - (if x149 >= 64 then 0 else (1 * 2 ^ x149) % 18446744073709551616))) (if x149 >= 64 then 0 else (1 * 2 ^ x149) % 18446744073709551616)) else x148)
  let x151 := (if (reads[5]! != 0) then ((x149 + 1) % 18446744073709551616) else x149)
  let x152 := (if ((reads[5]! != 0) && (reads[2]! != 0)) then (Nat.lor (Nat.land x150 (18446744073709551615 - (if x151 >= 64 then 0 else (1 * 2 ^ x151) % 18446744073709551616))) (if x151 >= 64 then 0 else (1 * 2 ^ x151) % 18446744073709551616)) else x150)
  let x153 := (if (reads[5]! != 0) then ((x151 + 1) % 18446744073709551616) else x151)
  let x154 := (if ((reads[5]! != 0) && (reads[3]! != 0)) then (Nat.lor (Nat.land x152 (18446744073709551615 - (if x153 >= 64 then 0 else (1 * 2 ^ x153) % 18446744073709551616))) (if x153 >= 64 then 0 else (1 * 2 ^ x153) % 18446744073709551616)) else x152)
  let x156 := x154
  let x157 := (reads[4]! % 4294967296)
  let x158 := 0
  let x159 := 0
  let x160 := (if ((reads[5]! != 0) && (((x159 / 1) % 4294967296) > x157) && ((Nat.land (if x159 >= 64 then 0 else x156 / 2 ^ x159) 1) == 1)) then (Nat.lor (Nat.land x158 (18446744073709551615 - (if x159 >= 64 then 0 else (1 * 2 ^ x159) % 18446744073709551616))) (if x159 >= 64 then 0 else (1 * 2 ^ x159) % 18446744073709551616)) else x158)
  let x161 := (if (reads[5]! != 0) then ((x159 + 1) % 18446744073709551616) else x159)
  let x162 := (if ((reads[5]! != 0) && (((x161 / 1) % 4294967296) > x157) && ((Nat.land (if x161 >= 64 then 0 else x156 / 2 ^ x161) 1) == 1)) then (Nat.lor (Nat.land x160 (18446744073709551615 - (if x161 >= 64 then 0 else (1 * 2 ^ x161) % 18446744073709551616))) (if x161 >= 64 then 0 else (1 * 2 ^ x161) % 18446744073709551616)) else x160)
  let x163 := (if (reads[5]! != 0) then ((x161 + 1) % 18446744073709551616) else x161)
  let x164 := (if ((reads[5]! != 0) && (((x163 / 1) % 4294967296) > x157) && ((Nat.land (if x163 >= 64 then 0 else x156 / 2 ^ x163) 1) == 1)) then (Nat.lor (Nat.land x162 (18446744073709551615 - (if x163 >= 64 then 0 else (1 * 2 ^ x163) % 18446744073709551616))) (if x163 >= 64 then 0 else (1 * 2 ^ x163) % 18446744073709551616)) else x162)
  let x165 := (if (reads[5]! != 0) then ((x163 + 1) % 18446744073709551616) else x163)
  let x166 := (if ((reads[5]! != 0) && (((x165 / 1) % 4294967296) > x157) && ((Nat.land (if x165 >= 64 then 0 else x156 / 2 ^ x165) 1) == 1)) then (Nat.lor (Nat.land x164 (18446744073709551615 - (if x165 >= 64 then 0 else (1 * 2 ^ x165) % 18446744073709551616))) (if x165 >= 64 then 0 else (1 * 2 ^ x165) % 18446744073709551616)) else x164)
  let x168 := x166
  let x169 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x170 := false
  let x171 := 0
  let x83 := (Nat.land (if x171 >= 64 then 0 else x168 / 2 ^ x171) 1)
  let x84 := (x83 == 1)
  let x85 := ((reads[5]! != 0) && (!(x166 == 0)) && x84 && (!x170))
  let x175 := (if x85 then ((x171 / 1) % 4294967296) else x169)
  let x176 := (if x85 then true else x170)
  let x89 := ((reads[5]! != 0) && (!(x166 == 0)))
  let x178 := (if x89 then ((x171 + 1) % 18446744073709551616) else x171)
  let x90 := (Nat.land (if x178 >= 64 then 0 else x168 / 2 ^ x178) 1)
  let x91 := (x90 == 1)
  let x95 := ((reads[5]! != 0) && (!(x166 == 0)) && x91 && (!x176))
  let x182 := (if x95 then ((x178 / 1) % 4294967296) else x175)
  let x183 := (if x95 then true else x176)
  let x184 := (if x89 then ((x178 + 1) % 18446744073709551616) else x178)
  let x96 := (Nat.land (if x184 >= 64 then 0 else x168 / 2 ^ x184) 1)
  let x97 := (x96 == 1)
  let x101 := ((reads[5]! != 0) && (!(x166 == 0)) && x97 && (!x183))
  let x188 := (if x101 then ((x184 / 1) % 4294967296) else x182)
  let x189 := (if x101 then true else x183)
  let x190 := (if x89 then ((x184 + 1) % 18446744073709551616) else x184)
  let x194 := (if ((reads[5]! != 0) && (!(x166 == 0)) && ((Nat.land (if x190 >= 64 then 0 else x168 / 2 ^ x190) 1) == 1) && (!x189)) then ((x190 / 1) % 4294967296) else x188)
  let x197 := x156
  let x198 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x199 := false
  let x200 := 0
  env |>.push x146 |>.push x147 |>.push x148 |>.push x149 |>.push x150 |>.push x151 |>.push x152 |>.push x153 |>.push x154 |>.push x156 |>.push x157 |>.push x158 |>.push x159 |>.push x160 |>.push x161 |>.push x162 |>.push x163 |>.push x164 |>.push x165 |>.push x166 |>.push x168 |>.push x169 |>.push (if x170 then 1 else 0) |>.push x171 |>.push x83 |>.push (if x84 then 1 else 0) |>.push (if x85 then 1 else 0) |>.push x175 |>.push (if x176 then 1 else 0) |>.push (if x89 then 1 else 0) |>.push x178 |>.push x90 |>.push (if x91 then 1 else 0) |>.push (if x95 then 1 else 0) |>.push x182 |>.push (if x183 then 1 else 0) |>.push x184 |>.push x96 |>.push (if x97 then 1 else 0) |>.push (if x101 then 1 else 0) |>.push x188 |>.push (if x189 then 1 else 0) |>.push x190 |>.push x194 |>.push x197 |>.push x198 |>.push (if x199 then 1 else 0) |>.push x200
private def ChiselRrArbiterCL_body4_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x102 := (!(!((env[19]! % 18446744073709551616) == 0)))
  let x103 := (Nat.land (if (env[47]! % 18446744073709551616) >= 64 then 0 else (env[44]! % 18446744073709551616) / 2 ^ (env[47]! % 18446744073709551616)) 1)
  let x111 := (x103 == 1)
  let x112 := ((reads[5]! != 0) && x102 && x111 && (!(env[46]! != 0)))
  let x205 := (if x112 then (((env[47]! % 18446744073709551616) / 1) % 4294967296) else (env[45]! % 4294967296))
  let x206 := (if x112 then true else (env[46]! != 0))
  let x113 := ((reads[5]! != 0) && x102)
  let x208 := (if x113 then (((env[47]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[47]! % 18446744073709551616))
  let x114 := (Nat.land (if x208 >= 64 then 0 else (env[44]! % 18446744073709551616) / 2 ^ x208) 1)
  let x118 := (x114 == 1)
  let x119 := ((reads[5]! != 0) && x102 && x118 && (!x206))
  let x212 := (if x119 then ((x208 / 1) % 4294967296) else x205)
  let x213 := (if x119 then true else x206)
  let x214 := (if x113 then ((x208 + 1) % 18446744073709551616) else x208)
  let x120 := (Nat.land (if x214 >= 64 then 0 else (env[44]! % 18446744073709551616) / 2 ^ x214) 1)
  let x124 := (x120 == 1)
  let x125 := ((reads[5]! != 0) && x102 && x124 && (!x213))
  let x218 := (if x125 then ((x214 / 1) % 4294967296) else x212)
  let x219 := (if x125 then true else x213)
  let x220 := (if x113 then ((x214 + 1) % 18446744073709551616) else x214)
  let x224 := (if ((reads[5]! != 0) && x102 && ((Nat.land (if x220 >= 64 then 0 else (env[44]! % 18446744073709551616) / 2 ^ x220) 1) == 1) && (!x219)) then ((x220 / 1) % 4294967296) else x218)
  env |>.push (if x102 then 1 else 0) |>.push x103 |>.push (if x111 then 1 else 0) |>.push (if x112 then 1 else 0) |>.push x205 |>.push (if x206 then 1 else 0) |>.push (if x113 then 1 else 0) |>.push x208 |>.push x114 |>.push (if x118 then 1 else 0) |>.push (if x119 then 1 else 0) |>.push x212 |>.push (if x213 then 1 else 0) |>.push x214 |>.push x120 |>.push (if x124 then 1 else 0) |>.push (if x125 then 1 else 0) |>.push x218 |>.push (if x219 then 1 else 0) |>.push x220 |>.push x224
private def ChiselRrArbiterCL_body6_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x227 := 0
  let x228 := 0
  let x229 := (if ((reads[9]! != 0) && (reads[0]! != 0)) then (Nat.lor (Nat.land x227 (18446744073709551615 - (if x228 >= 64 then 0 else (1 * 2 ^ x228) % 18446744073709551616))) (if x228 >= 64 then 0 else (1 * 2 ^ x228) % 18446744073709551616)) else x227)
  let x230 := (if (reads[9]! != 0) then ((x228 + 1) % 18446744073709551616) else x228)
  let x231 := (if ((reads[9]! != 0) && (reads[2]! != 0)) then (Nat.lor (Nat.land x229 (18446744073709551615 - (if x230 >= 64 then 0 else (1 * 2 ^ x230) % 18446744073709551616))) (if x230 >= 64 then 0 else (1 * 2 ^ x230) % 18446744073709551616)) else x229)
  let x232 := (if (reads[9]! != 0) then ((x230 + 1) % 18446744073709551616) else x230)
  let x233 := (if ((reads[9]! != 0) && (reads[4]! != 0)) then (Nat.lor (Nat.land x231 (18446744073709551615 - (if x232 >= 64 then 0 else (1 * 2 ^ x232) % 18446744073709551616))) (if x232 >= 64 then 0 else (1 * 2 ^ x232) % 18446744073709551616)) else x231)
  let x234 := (if (reads[9]! != 0) then ((x232 + 1) % 18446744073709551616) else x232)
  let x235 := (if ((reads[9]! != 0) && (reads[6]! != 0)) then (Nat.lor (Nat.land x233 (18446744073709551615 - (if x234 >= 64 then 0 else (1 * 2 ^ x234) % 18446744073709551616))) (if x234 >= 64 then 0 else (1 * 2 ^ x234) % 18446744073709551616)) else x233)
  let x237 := x235
  let x238 := (reads[8]! % 4294967296)
  let x239 := 0
  let x240 := 0
  let x241 := (if ((reads[9]! != 0) && (((x240 / 1) % 4294967296) > x238) && ((Nat.land (if x240 >= 64 then 0 else x237 / 2 ^ x240) 1) == 1)) then (Nat.lor (Nat.land x239 (18446744073709551615 - (if x240 >= 64 then 0 else (1 * 2 ^ x240) % 18446744073709551616))) (if x240 >= 64 then 0 else (1 * 2 ^ x240) % 18446744073709551616)) else x239)
  let x242 := (if (reads[9]! != 0) then ((x240 + 1) % 18446744073709551616) else x240)
  let x243 := (if ((reads[9]! != 0) && (((x242 / 1) % 4294967296) > x238) && ((Nat.land (if x242 >= 64 then 0 else x237 / 2 ^ x242) 1) == 1)) then (Nat.lor (Nat.land x241 (18446744073709551615 - (if x242 >= 64 then 0 else (1 * 2 ^ x242) % 18446744073709551616))) (if x242 >= 64 then 0 else (1 * 2 ^ x242) % 18446744073709551616)) else x241)
  let x244 := (if (reads[9]! != 0) then ((x242 + 1) % 18446744073709551616) else x242)
  let x245 := (if ((reads[9]! != 0) && (((x244 / 1) % 4294967296) > x238) && ((Nat.land (if x244 >= 64 then 0 else x237 / 2 ^ x244) 1) == 1)) then (Nat.lor (Nat.land x243 (18446744073709551615 - (if x244 >= 64 then 0 else (1 * 2 ^ x244) % 18446744073709551616))) (if x244 >= 64 then 0 else (1 * 2 ^ x244) % 18446744073709551616)) else x243)
  let x246 := (if (reads[9]! != 0) then ((x244 + 1) % 18446744073709551616) else x244)
  let x247 := (if ((reads[9]! != 0) && (((x246 / 1) % 4294967296) > x238) && ((Nat.land (if x246 >= 64 then 0 else x237 / 2 ^ x246) 1) == 1)) then (Nat.lor (Nat.land x245 (18446744073709551615 - (if x246 >= 64 then 0 else (1 * 2 ^ x246) % 18446744073709551616))) (if x246 >= 64 then 0 else (1 * 2 ^ x246) % 18446744073709551616)) else x245)
  let x249 := x247
  let x250 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x251 := false
  let x252 := 0
  let x83 := (Nat.land (if x252 >= 64 then 0 else x249 / 2 ^ x252) 1)
  let x84 := (x83 == 1)
  let x85 := ((reads[9]! != 0) && (!(x247 == 0)) && x84 && (!x251))
  let x256 := (if x85 then ((x252 / 1) % 4294967296) else x250)
  let x257 := (if x85 then true else x251)
  let x89 := ((reads[9]! != 0) && (!(x247 == 0)))
  let x259 := (if x89 then ((x252 + 1) % 18446744073709551616) else x252)
  let x90 := (Nat.land (if x259 >= 64 then 0 else x249 / 2 ^ x259) 1)
  let x91 := (x90 == 1)
  let x95 := ((reads[9]! != 0) && (!(x247 == 0)) && x91 && (!x257))
  let x263 := (if x95 then ((x259 / 1) % 4294967296) else x256)
  let x264 := (if x95 then true else x257)
  let x265 := (if x89 then ((x259 + 1) % 18446744073709551616) else x259)
  let x96 := (Nat.land (if x265 >= 64 then 0 else x249 / 2 ^ x265) 1)
  let x97 := (x96 == 1)
  let x101 := ((reads[9]! != 0) && (!(x247 == 0)) && x97 && (!x264))
  let x269 := (if x101 then ((x265 / 1) % 4294967296) else x263)
  let x270 := (if x101 then true else x264)
  let x271 := (if x89 then ((x265 + 1) % 18446744073709551616) else x265)
  let x102 := (Nat.land (if x271 >= 64 then 0 else x249 / 2 ^ x271) 1)
  let x103 := (x102 == 1)
  let x111 := ((reads[9]! != 0) && (!(x247 == 0)) && x103 && (!x270))
  let x275 := (if x111 then ((x271 / 1) % 4294967296) else x269)
  let x276 := (if x111 then true else x270)
  env |>.push x227 |>.push x228 |>.push x229 |>.push x230 |>.push x231 |>.push x232 |>.push x233 |>.push x234 |>.push x235 |>.push x237 |>.push x238 |>.push x239 |>.push x240 |>.push x241 |>.push x242 |>.push x243 |>.push x244 |>.push x245 |>.push x246 |>.push x247 |>.push x249 |>.push x250 |>.push (if x251 then 1 else 0) |>.push x252 |>.push x83 |>.push (if x84 then 1 else 0) |>.push (if x85 then 1 else 0) |>.push x256 |>.push (if x257 then 1 else 0) |>.push (if x89 then 1 else 0) |>.push x259 |>.push x90 |>.push (if x91 then 1 else 0) |>.push (if x95 then 1 else 0) |>.push x263 |>.push (if x264 then 1 else 0) |>.push x265 |>.push x96 |>.push (if x97 then 1 else 0) |>.push (if x101 then 1 else 0) |>.push x269 |>.push (if x270 then 1 else 0) |>.push x271 |>.push x102 |>.push (if x103 then 1 else 0) |>.push (if x111 then 1 else 0) |>.push x275 |>.push (if x276 then 1 else 0)
private def ChiselRrArbiterCL_body6_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x278 := (env[9]! % 18446744073709551616)
  let x279 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x280 := false
  let x281 := 0
  let x112 := (!(!((env[19]! % 18446744073709551616) == 0)))
  let x113 := (Nat.land (if x281 >= 64 then 0 else x278 / 2 ^ x281) 1)
  let x114 := (x113 == 1)
  let x118 := ((reads[9]! != 0) && x112 && x114 && (!x280))
  let x286 := (if x118 then ((x281 / 1) % 4294967296) else x279)
  let x287 := (if x118 then true else x280)
  let x119 := ((reads[9]! != 0) && x112)
  let x289 := (if x119 then ((x281 + 1) % 18446744073709551616) else x281)
  let x120 := (Nat.land (if x289 >= 64 then 0 else x278 / 2 ^ x289) 1)
  let x124 := (x120 == 1)
  let x125 := ((reads[9]! != 0) && x112 && x124 && (!x287))
  let x293 := (if x125 then ((x289 / 1) % 4294967296) else x286)
  let x294 := (if x125 then true else x287)
  let x295 := (if x119 then ((x289 + 1) % 18446744073709551616) else x289)
  let x126 := (Nat.land (if x295 >= 64 then 0 else x278 / 2 ^ x295) 1)
  let x130 := (x126 == 1)
  let x131 := ((reads[9]! != 0) && x112 && x130 && (!x294))
  let x299 := (if x131 then ((x295 / 1) % 4294967296) else x293)
  let x300 := (if x131 then true else x294)
  let x301 := (if x119 then ((x295 + 1) % 18446744073709551616) else x295)
  let x132 := (Nat.land (if x301 >= 64 then 0 else x278 / 2 ^ x301) 1)
  let x172 := (x132 == 1)
  let x173 := ((reads[9]! != 0) && x112 && x172 && (!x300))
  let x305 := (if x173 then ((x301 / 1) % 4294967296) else x299)
  let x306 := (if x173 then true else x300)
  let x308 := (if (!((env[19]! % 18446744073709551616) == 0)) then (env[46]! % 4294967296) else x305)
  let x309 := (if (!((env[19]! % 18446744073709551616) == 0)) then (env[47]! != 0) else x306)
  env |>.push x278 |>.push x279 |>.push (if x280 then 1 else 0) |>.push x281 |>.push (if x112 then 1 else 0) |>.push x113 |>.push (if x114 then 1 else 0) |>.push (if x118 then 1 else 0) |>.push x286 |>.push (if x287 then 1 else 0) |>.push (if x119 then 1 else 0) |>.push x289 |>.push x120 |>.push (if x124 then 1 else 0) |>.push (if x125 then 1 else 0) |>.push x293 |>.push (if x294 then 1 else 0) |>.push x295 |>.push x126 |>.push (if x130 then 1 else 0) |>.push (if x131 then 1 else 0) |>.push x299 |>.push (if x300 then 1 else 0) |>.push x301 |>.push x132 |>.push (if x172 then 1 else 0) |>.push (if x173 then 1 else 0) |>.push x305 |>.push (if x306 then 1 else 0) |>.push x308 |>.push (if x309 then 1 else 0)
private def ChiselRrArbiterCL_body7_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x57 := 0
  let x58 := 0
  let x59 := (if (reads[0]! != 0) then (Nat.lor (Nat.land x57 (18446744073709551615 - (if x58 >= 64 then 0 else (1 * 2 ^ x58) % 18446744073709551616))) (if x58 >= 64 then 0 else (1 * 2 ^ x58) % 18446744073709551616)) else x57)
  let x60 := ((x58 + 1) % 18446744073709551616)
  let x61 := (if (reads[2]! != 0) then (Nat.lor (Nat.land x59 (18446744073709551615 - (if x60 >= 64 then 0 else (1 * 2 ^ x60) % 18446744073709551616))) (if x60 >= 64 then 0 else (1 * 2 ^ x60) % 18446744073709551616)) else x59)
  let x62 := ((x60 + 1) % 18446744073709551616)
  let x63 := (if (reads[4]! != 0) then (Nat.lor (Nat.land x61 (18446744073709551615 - (if x62 >= 64 then 0 else (1 * 2 ^ x62) % 18446744073709551616))) (if x62 >= 64 then 0 else (1 * 2 ^ x62) % 18446744073709551616)) else x61)
  let x64 := ((x62 + 1) % 18446744073709551616)
  let x65 := (if (reads[6]! != 0) then (Nat.lor (Nat.land x63 (18446744073709551615 - (if x64 >= 64 then 0 else (1 * 2 ^ x64) % 18446744073709551616))) (if x64 >= 64 then 0 else (1 * 2 ^ x64) % 18446744073709551616)) else x63)
  let x67 := x65
  let x68 := (reads[8]! % 4294967296)
  let x69 := 0
  let x70 := 0
  let x71 := (if ((((x70 / 1) % 4294967296) > x68) && ((Nat.land (if x70 >= 64 then 0 else x67 / 2 ^ x70) 1) == 1)) then (Nat.lor (Nat.land x69 (18446744073709551615 - (if x70 >= 64 then 0 else (1 * 2 ^ x70) % 18446744073709551616))) (if x70 >= 64 then 0 else (1 * 2 ^ x70) % 18446744073709551616)) else x69)
  let x72 := ((x70 + 1) % 18446744073709551616)
  let x73 := (if ((((x72 / 1) % 4294967296) > x68) && ((Nat.land (if x72 >= 64 then 0 else x67 / 2 ^ x72) 1) == 1)) then (Nat.lor (Nat.land x71 (18446744073709551615 - (if x72 >= 64 then 0 else (1 * 2 ^ x72) % 18446744073709551616))) (if x72 >= 64 then 0 else (1 * 2 ^ x72) % 18446744073709551616)) else x71)
  let x74 := ((x72 + 1) % 18446744073709551616)
  let x75 := (if ((((x74 / 1) % 4294967296) > x68) && ((Nat.land (if x74 >= 64 then 0 else x67 / 2 ^ x74) 1) == 1)) then (Nat.lor (Nat.land x73 (18446744073709551615 - (if x74 >= 64 then 0 else (1 * 2 ^ x74) % 18446744073709551616))) (if x74 >= 64 then 0 else (1 * 2 ^ x74) % 18446744073709551616)) else x73)
  let x76 := ((x74 + 1) % 18446744073709551616)
  let x77 := (if ((((x76 / 1) % 4294967296) > x68) && ((Nat.land (if x76 >= 64 then 0 else x67 / 2 ^ x76) 1) == 1)) then (Nat.lor (Nat.land x75 (18446744073709551615 - (if x76 >= 64 then 0 else (1 * 2 ^ x76) % 18446744073709551616))) (if x76 >= 64 then 0 else (1 * 2 ^ x76) % 18446744073709551616)) else x75)
  let x79 := x77
  let x80 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x81 := false
  let x82 := 0
  let x83 := (Nat.land (if x82 >= 64 then 0 else x79 / 2 ^ x82) 1)
  let x84 := (x83 == 1)
  let x85 := ((!(x77 == 0)) && x84 && (!x81))
  let x86 := (if x85 then ((x82 / 1) % 4294967296) else x80)
  let x87 := (if x85 then true else x81)
  let x88 := (if (!(x77 == 0)) then ((x82 + 1) % 18446744073709551616) else x82)
  let x89 := (Nat.land (if x88 >= 64 then 0 else x79 / 2 ^ x88) 1)
  let x90 := (x89 == 1)
  let x91 := ((!(x77 == 0)) && x90 && (!x87))
  let x92 := (if x91 then ((x88 / 1) % 4294967296) else x86)
  let x93 := (if x91 then true else x87)
  let x94 := (if (!(x77 == 0)) then ((x88 + 1) % 18446744073709551616) else x88)
  let x95 := (Nat.land (if x94 >= 64 then 0 else x79 / 2 ^ x94) 1)
  let x96 := (x95 == 1)
  let x97 := ((!(x77 == 0)) && x96 && (!x93))
  let x98 := (if x97 then ((x94 / 1) % 4294967296) else x92)
  let x99 := (if x97 then true else x93)
  let x100 := (if (!(x77 == 0)) then ((x94 + 1) % 18446744073709551616) else x94)
  let x101 := (Nat.land (if x100 >= 64 then 0 else x79 / 2 ^ x100) 1)
  let x102 := (x101 == 1)
  let x103 := ((!(x77 == 0)) && x102 && (!x99))
  let x104 := (if x103 then ((x100 / 1) % 4294967296) else x98)
  let x105 := (if x103 then true else x99)
  let x107 := x67
  env |>.push x57 |>.push x58 |>.push x59 |>.push x60 |>.push x61 |>.push x62 |>.push x63 |>.push x64 |>.push x65 |>.push x67 |>.push x68 |>.push x69 |>.push x70 |>.push x71 |>.push x72 |>.push x73 |>.push x74 |>.push x75 |>.push x76 |>.push x77 |>.push x79 |>.push x80 |>.push (if x81 then 1 else 0) |>.push x82 |>.push x83 |>.push (if x84 then 1 else 0) |>.push (if x85 then 1 else 0) |>.push x86 |>.push (if x87 then 1 else 0) |>.push x88 |>.push x89 |>.push (if x90 then 1 else 0) |>.push (if x91 then 1 else 0) |>.push x92 |>.push (if x93 then 1 else 0) |>.push x94 |>.push x95 |>.push (if x96 then 1 else 0) |>.push (if x97 then 1 else 0) |>.push x98 |>.push (if x99 then 1 else 0) |>.push x100 |>.push x101 |>.push (if x102 then 1 else 0) |>.push (if x103 then 1 else 0) |>.push x104 |>.push (if x105 then 1 else 0) |>.push x107
private def ChiselRrArbiterCL_body7_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x108 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x109 := false
  let x110 := 0
  let x111 := (Nat.land (if x110 >= 64 then 0 else (env[47]! % 18446744073709551616) / 2 ^ x110) 1)
  let x112 := (!(!((env[19]! % 18446744073709551616) == 0)))
  let x113 := (x111 == 1)
  let x114 := (x112 && x113 && (!x109))
  let x115 := (if x114 then ((x110 / 1) % 4294967296) else x108)
  let x116 := (if x114 then true else x109)
  let x117 := (if x112 then ((x110 + 1) % 18446744073709551616) else x110)
  let x118 := (Nat.land (if x117 >= 64 then 0 else (env[47]! % 18446744073709551616) / 2 ^ x117) 1)
  let x119 := (x118 == 1)
  let x120 := (x112 && x119 && (!x116))
  let x121 := (if x120 then ((x117 / 1) % 4294967296) else x115)
  let x122 := (if x120 then true else x116)
  let x123 := (if x112 then ((x117 + 1) % 18446744073709551616) else x117)
  let x124 := (Nat.land (if x123 >= 64 then 0 else (env[47]! % 18446744073709551616) / 2 ^ x123) 1)
  let x125 := (x124 == 1)
  let x126 := (x112 && x125 && (!x122))
  let x127 := (if x126 then ((x123 / 1) % 4294967296) else x121)
  let x128 := (if x126 then true else x122)
  let x129 := (if x112 then ((x123 + 1) % 18446744073709551616) else x123)
  let x130 := (Nat.land (if x129 >= 64 then 0 else (env[47]! % 18446744073709551616) / 2 ^ x129) 1)
  let x131 := (x130 == 1)
  let x132 := (x112 && x131 && (!x128))
  let x133 := (if x132 then ((x129 / 1) % 4294967296) else x127)
  let x134 := (if x132 then true else x128)
  let x136 := (if (!((env[19]! % 18446744073709551616) == 0)) then (env[45]! % 4294967296) else x133)
  let x137 := (if (!((env[19]! % 18446744073709551616) == 0)) then (env[46]! != 0) else x134)
  let x140 := (if (x137 && (reads[11]! != 0) && (x136 == 0)) then true else (reads[1]! != 0))
  let x141 := (if (x137 && (reads[11]! != 0) && (x136 == 1)) then true else (reads[3]! != 0))
  let x142 := (if (x137 && (reads[11]! != 0) && (x136 == 2)) then true else (reads[5]! != 0))
  let x143 := (if (x137 && (reads[11]! != 0) && (x136 == 3)) then true else (reads[7]! != 0))
  let x144 := (if (x137 && (reads[11]! != 0)) then x136 else (reads[10]! % 4294967296))
  let x145 := (if (x137 && (reads[11]! != 0)) then true else (reads[9]! != 0))
  env |>.push x108 |>.push (if x109 then 1 else 0) |>.push x110 |>.push x111 |>.push (if x112 then 1 else 0) |>.push (if x113 then 1 else 0) |>.push (if x114 then 1 else 0) |>.push x115 |>.push (if x116 then 1 else 0) |>.push x117 |>.push x118 |>.push (if x119 then 1 else 0) |>.push (if x120 then 1 else 0) |>.push x121 |>.push (if x122 then 1 else 0) |>.push x123 |>.push x124 |>.push (if x125 then 1 else 0) |>.push (if x126 then 1 else 0) |>.push x127 |>.push (if x128 then 1 else 0) |>.push x129 |>.push x130 |>.push (if x131 then 1 else 0) |>.push (if x132 then 1 else 0) |>.push x133 |>.push (if x134 then 1 else 0) |>.push x136 |>.push (if x137 then 1 else 0) |>.push (if x140 then 1 else 0) |>.push (if x141 then 1 else 0) |>.push (if x142 then 1 else 0) |>.push (if x143 then 1 else 0) |>.push x144 |>.push (if x145 then 1 else 0)
def ChiselRrArbiterCL_commitBody : ActionBody where
  name := "ChiselRrArbiterCL.commit"
  reads := [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 14]
  writes := [0, 1, 3, 4, 6, 7, 9, 10, 12, 13]
  runReads := (fun reads =>
    let x27 := (if (reads[9]! != 0) then (reads[10]! % 4294967296) else (reads[8]! % 4294967296))
    let x28 := false
    let x29 := (if (reads[1]! != 0) then false else (reads[0]! != 0))
    let x30 := (if (reads[1]! != 0) then false else (reads[1]! != 0))
    let x31 := (if (reads[3]! != 0) then false else (reads[2]! != 0))
    let x32 := (if (reads[3]! != 0) then false else (reads[3]! != 0))
    let x33 := (if (reads[5]! != 0) then false else (reads[4]! != 0))
    let x34 := (if (reads[5]! != 0) then false else (reads[5]! != 0))
    let x35 := (if (reads[7]! != 0) then false else (reads[6]! != 0))
    let x36 := (if (reads[7]! != 0) then false else (reads[7]! != 0))
    [(if x29 then 1 else 0), (if x30 then 1 else 0), (if x31 then 1 else 0), (if x32 then 1 else 0), (if x33 then 1 else 0), (if x34 then 1 else 0), (if x35 then 1 else 0), (if x36 then 1 else 0), x27, (if x28 then 1 else 0)])
def ChiselRrArbiterCL_actionBodies : List ActionBody := [
  { name := "testbench(ChiselRrArbiterCL.recv[0])",
    reads := [0, 1, 2, 15, 16],
    writes := [0, 1, 2],
    runReads := (fun reads =>
    let x38 := (reads[4]! % 18446744073709551616)
    let x39 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x40 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x41 := (if (reads[3]! != 0) then x38 else (reads[2]! % 18446744073709551616))
    [(if x39 then 1 else 0), (if x40 then 1 else 0), x41]) },
  { name := "testbench(ChiselRrArbiterCL.recv[1])",
    reads := [3, 4, 5, 17, 18],
    writes := [3, 4, 5],
    runReads := (fun reads =>
    let x43 := (reads[4]! % 18446744073709551616)
    let x44 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x45 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x46 := (if (reads[3]! != 0) then x43 else (reads[2]! % 18446744073709551616))
    [(if x44 then 1 else 0), (if x45 then 1 else 0), x46]) },
  { name := "testbench(ChiselRrArbiterCL.recv[2])",
    reads := [6, 7, 8, 19, 20],
    writes := [6, 7, 8],
    runReads := (fun reads =>
    let x48 := (reads[4]! % 18446744073709551616)
    let x49 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x50 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x51 := (if (reads[3]! != 0) then x48 else (reads[2]! % 18446744073709551616))
    [(if x49 then 1 else 0), (if x50 then 1 else 0), x51]) },
  { name := "testbench(ChiselRrArbiterCL.recv[3])",
    reads := [9, 10, 11, 21, 22],
    writes := [9, 10, 11],
    runReads := (fun reads =>
    let x53 := (reads[4]! % 18446744073709551616)
    let x54 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x55 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x56 := (if (reads[3]! != 0) then x53 else (reads[2]! % 18446744073709551616))
    [(if x54 then 1 else 0), (if x55 then 1 else 0), x56]) },
  { name := "testbench(ChiselRrArbiterCL.chosen)",
    reads := [0, 3, 6, 9, 12, 24],
    writes := [27],
    runReads := (fun reads =>
    let env := ChiselRrArbiterCL_body4_chunk0 reads #[]
    let env := ChiselRrArbiterCL_body4_chunk1 reads env
    [(if (reads[5]! != 0) then (if (!((env[19]! % 18446744073709551616) == 0)) then (env[43]! % 4294967296) else (env[68]! % 4294967296)) else 0)]) },
  { name := "testbench(ChiselRrArbiterCL.out_valid)",
    reads := [0, 3, 6, 9, 12, 26],
    writes := [30],
    runReads := (fun reads =>
    let x310 := 0
    let x311 := 0
    let x312 := (if ((reads[5]! != 0) && (reads[0]! != 0)) then (Nat.lor (Nat.land x310 (18446744073709551615 - (if x311 >= 64 then 0 else (1 * 2 ^ x311) % 18446744073709551616))) (if x311 >= 64 then 0 else (1 * 2 ^ x311) % 18446744073709551616)) else x310)
    let x313 := (if (reads[5]! != 0) then ((x311 + 1) % 18446744073709551616) else x311)
    let x314 := (if ((reads[5]! != 0) && (reads[1]! != 0)) then (Nat.lor (Nat.land x312 (18446744073709551615 - (if x313 >= 64 then 0 else (1 * 2 ^ x313) % 18446744073709551616))) (if x313 >= 64 then 0 else (1 * 2 ^ x313) % 18446744073709551616)) else x312)
    let x315 := (if (reads[5]! != 0) then ((x313 + 1) % 18446744073709551616) else x313)
    let x316 := (if ((reads[5]! != 0) && (reads[2]! != 0)) then (Nat.lor (Nat.land x314 (18446744073709551615 - (if x315 >= 64 then 0 else (1 * 2 ^ x315) % 18446744073709551616))) (if x315 >= 64 then 0 else (1 * 2 ^ x315) % 18446744073709551616)) else x314)
    let x317 := (if (reads[5]! != 0) then ((x315 + 1) % 18446744073709551616) else x315)
    let x318 := (if ((reads[5]! != 0) && (reads[3]! != 0)) then (Nat.lor (Nat.land x316 (18446744073709551615 - (if x317 >= 64 then 0 else (1 * 2 ^ x317) % 18446744073709551616))) (if x317 >= 64 then 0 else (1 * 2 ^ x317) % 18446744073709551616)) else x316)
    let x320 := x318
    let x321 := (reads[4]! % 4294967296)
    let x322 := 0
    let x323 := 0
    let x324 := (if ((reads[5]! != 0) && (((x323 / 1) % 4294967296) > x321) && ((Nat.land (if x323 >= 64 then 0 else x320 / 2 ^ x323) 1) == 1)) then (Nat.lor (Nat.land x322 (18446744073709551615 - (if x323 >= 64 then 0 else (1 * 2 ^ x323) % 18446744073709551616))) (if x323 >= 64 then 0 else (1 * 2 ^ x323) % 18446744073709551616)) else x322)
    let x325 := (if (reads[5]! != 0) then ((x323 + 1) % 18446744073709551616) else x323)
    let x326 := (if ((reads[5]! != 0) && (((x325 / 1) % 4294967296) > x321) && ((Nat.land (if x325 >= 64 then 0 else x320 / 2 ^ x325) 1) == 1)) then (Nat.lor (Nat.land x324 (18446744073709551615 - (if x325 >= 64 then 0 else (1 * 2 ^ x325) % 18446744073709551616))) (if x325 >= 64 then 0 else (1 * 2 ^ x325) % 18446744073709551616)) else x324)
    let x327 := (if (reads[5]! != 0) then ((x325 + 1) % 18446744073709551616) else x325)
    let x328 := (if ((reads[5]! != 0) && (((x327 / 1) % 4294967296) > x321) && ((Nat.land (if x327 >= 64 then 0 else x320 / 2 ^ x327) 1) == 1)) then (Nat.lor (Nat.land x326 (18446744073709551615 - (if x327 >= 64 then 0 else (1 * 2 ^ x327) % 18446744073709551616))) (if x327 >= 64 then 0 else (1 * 2 ^ x327) % 18446744073709551616)) else x326)
    let x329 := (if (reads[5]! != 0) then ((x327 + 1) % 18446744073709551616) else x327)
    let x330 := (if ((reads[5]! != 0) && (((x329 / 1) % 4294967296) > x321) && ((Nat.land (if x329 >= 64 then 0 else x320 / 2 ^ x329) 1) == 1)) then (Nat.lor (Nat.land x328 (18446744073709551615 - (if x329 >= 64 then 0 else (1 * 2 ^ x329) % 18446744073709551616))) (if x329 >= 64 then 0 else (1 * 2 ^ x329) % 18446744073709551616)) else x328)
    let x332 := x330
    let x334 := false
    let x335 := 0
    let x340 := (if ((reads[5]! != 0) && (!(x330 == 0)) && ((Nat.land (if x335 >= 64 then 0 else x332 / 2 ^ x335) 1) == 1) && (!x334)) then true else x334)
    let x83 := ((reads[5]! != 0) && (!(x330 == 0)))
    let x342 := (if x83 then ((x335 + 1) % 18446744073709551616) else x335)
    let x347 := (if ((reads[5]! != 0) && (!(x330 == 0)) && ((Nat.land (if x342 >= 64 then 0 else x332 / 2 ^ x342) 1) == 1) && (!x340)) then true else x340)
    let x348 := (if x83 then ((x342 + 1) % 18446744073709551616) else x342)
    let x353 := (if ((reads[5]! != 0) && (!(x330 == 0)) && ((Nat.land (if x348 >= 64 then 0 else x332 / 2 ^ x348) 1) == 1) && (!x347)) then true else x347)
    let x354 := (if x83 then ((x348 + 1) % 18446744073709551616) else x348)
    let x359 := (if ((reads[5]! != 0) && (!(x330 == 0)) && ((Nat.land (if x354 >= 64 then 0 else x332 / 2 ^ x354) 1) == 1) && (!x353)) then true else x353)
    let x361 := x320
    let x363 := false
    let x364 := 0
    let x84 := (!(!(x330 == 0)))
    let x370 := (if ((reads[5]! != 0) && x84 && ((Nat.land (if x364 >= 64 then 0 else x361 / 2 ^ x364) 1) == 1) && (!x363)) then true else x363)
    let x85 := ((reads[5]! != 0) && x84)
    let x372 := (if x85 then ((x364 + 1) % 18446744073709551616) else x364)
    let x377 := (if ((reads[5]! != 0) && x84 && ((Nat.land (if x372 >= 64 then 0 else x361 / 2 ^ x372) 1) == 1) && (!x370)) then true else x370)
    let x378 := (if x85 then ((x372 + 1) % 18446744073709551616) else x372)
    let x383 := (if ((reads[5]! != 0) && x84 && ((Nat.land (if x378 >= 64 then 0 else x361 / 2 ^ x378) 1) == 1) && (!x377)) then true else x377)
    let x384 := (if x85 then ((x378 + 1) % 18446744073709551616) else x378)
    let x389 := (if ((reads[5]! != 0) && x84 && ((Nat.land (if x384 >= 64 then 0 else x361 / 2 ^ x384) 1) == 1) && (!x383)) then true else x383)
    [(if (if (reads[5]! != 0) then (if (!(x330 == 0)) then x359 else x389) else false) then 1 else 0)]) },
  { name := "testbench(ChiselRrArbiterCL.out_data)",
    reads := [0, 2, 3, 5, 6, 8, 9, 11, 12, 25],
    writes := [28, 29],
    runReads := (fun reads =>
    let env := ChiselRrArbiterCL_body6_chunk0 reads #[]
    let env := ChiselRrArbiterCL_body6_chunk1 reads env
    [(if (if (reads[9]! != 0) then (if (env[78]! != 0) then true else false) else false) then 1 else 0), (if (reads[9]! != 0) then (if (env[78]! != 0) then (if ((env[77]! % 4294967296) == 0) then (reads[1]! % 18446744073709551616) else (if ((env[77]! % 4294967296) == 1) then (reads[3]! % 18446744073709551616) else (if ((env[77]! % 4294967296) == 2) then (reads[5]! % 18446744073709551616) else (reads[7]! % 18446744073709551616)))) else 0) else 0)]) },
  { name := "ChiselRrArbiterCL.arbitrate",
    reads := [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 14, 23],
    writes := [1, 4, 7, 10, 13, 14],
    runReads := (fun reads =>
    let env := ChiselRrArbiterCL_body7_chunk0 reads #[]
    let env := ChiselRrArbiterCL_body7_chunk1 reads env
    [(if (env[77]! != 0) then 1 else 0), (if (env[78]! != 0) then 1 else 0), (if (env[79]! != 0) then 1 else 0), (if (env[80]! != 0) then 1 else 0), (if (env[82]! != 0) then 1 else 0), (env[81]! % 4294967296)]) },
]
def ChiselRrArbiterCL_summaries : List (String × Summary) :=
  ChiselRrArbiterCL_actionBodies.map fun b => (b.name, b.summary)
def ChiselRrArbiterCL_edgeComplete : Bool :=
  edgeCompleteBool ChiselRrArbiterCL_actionBodies ChiselRrArbiterCL_edges
theorem ChiselRrArbiterCL_edgeComplete_true : ChiselRrArbiterCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem ChiselRrArbiterCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (ChiselRrArbiterCL_actionBodies.map ActionBody.toAction) ChiselRrArbiterCL_edges o₁)
    (h₂ : isLinearExtension (ChiselRrArbiterCL_actionBodies.map ActionBody.toAction) ChiselRrArbiterCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match ChiselRrArbiterCL_commitBody.toAction.run s with | .ok s' => execSchedule (ChiselRrArbiterCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match ChiselRrArbiterCL_commitBody.toAction.run s with | .ok s' => execSchedule (ChiselRrArbiterCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant ChiselRrArbiterCL_commitBody ChiselRrArbiterCL_actionBodies ChiselRrArbiterCL_edges ChiselRrArbiterCL_edgeComplete_true h₁ h₂ s
def comp_ChiselRrArbiterCL : CorpusComp where
  name := "ChiselRrArbiterCL"
  init := ChiselRrArbiterCL_init
  step := ChiselRrArbiterCL_step
  stateNames := ["req[0].valid", "req[0].consumed", "req[0].payload", "req[1].valid", "req[1].consumed", "req[1].payload", "req[2].valid", "req[2].consumed", "req[2].payload", "req[3].valid", "req[3].consumed", "req[3].payload", "last_grant", "last_grant_next.valid", "last_grant_next.value"]
  inputNames := ["recv_0_called", "recv_0_arg0", "recv_1_called", "recv_1_arg0", "recv_2_called", "recv_2_arg0", "recv_3_called", "recv_3_arg0", "send_site0_ok", "chosen_called", "out_data_called", "out_valid_called"]
  outputNames := ["chosen_ret", "out_data_ret.is_some", "out_data_ret.value", "out_valid_ret"]
  obligationNames := ["oob", "slot-lifecycle"]
  leaves := ChiselRrArbiterCL_leaves
  summaries := ChiselRrArbiterCL_summaries
  actions := ChiselRrArbiterCL_actions
  edges := ChiselRrArbiterCL_edges
  order := ChiselRrArbiterCL_order
  commitBody := ChiselRrArbiterCL_commitBody
  actionBodies := ChiselRrArbiterCL_actionBodies
  extSize := 31
  scheduleTabled := none

end RatchetFormalLean.Corpus
