import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## PrimArbiterFixedCL: state=12 inputs=12 step=128 schedule=["testbench(PrimArbiterFixedCL.recv[0])", "testbench(PrimArbiterFixedCL.recv[1])", "testbench(PrimArbiterFixedCL.recv[2])", "testbench(PrimArbiterFixedCL.recv[3])", "PrimArbiterFixedCL.arbitrate", "testbench(PrimArbiterFixedCL.chosen)", "testbench(PrimArbiterFixedCL.out_data)", "testbench(PrimArbiterFixedCL.out_valid)"] -/
def PrimArbiterFixedCL_leaves : List Leaf := [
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
]
def PrimArbiterFixedCL_actions : List String := ["testbench(PrimArbiterFixedCL.recv[0])", "testbench(PrimArbiterFixedCL.recv[1])", "testbench(PrimArbiterFixedCL.recv[2])", "testbench(PrimArbiterFixedCL.recv[3])", "testbench(PrimArbiterFixedCL.chosen)", "testbench(PrimArbiterFixedCL.out_valid)", "testbench(PrimArbiterFixedCL.out_data)", "PrimArbiterFixedCL.arbitrate"]
def PrimArbiterFixedCL_edges : List Edge := [(0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (1, 5), (1, 6), (1, 7), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7)]
def PrimArbiterFixedCL_order : List Nat := [0, 1, 2, 3, 7, 4, 6, 5]
def PrimArbiterFixedCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0]
private def PrimArbiterFixedCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def PrimArbiterFixedCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x24 := (if (env[1]! != 0) then false else (env[0]! != 0))
  let x25 := (if (env[1]! != 0) then false else (env[1]! != 0))
  let x26 := (if (env[4]! != 0) then false else (env[3]! != 0))
  let x27 := (if (env[4]! != 0) then false else (env[4]! != 0))
  let x28 := (if (env[7]! != 0) then false else (env[6]! != 0))
  let x29 := (if (env[7]! != 0) then false else (env[7]! != 0))
  let x30 := (if (env[10]! != 0) then false else (env[9]! != 0))
  let x31 := (if (env[10]! != 0) then false else (env[10]! != 0))
  let x32 := 0
  let x33 := (env[13]! % 18446744073709551616)
  let x34 := (if (env[12]! != 0) then true else x24)
  let x35 := (if (env[12]! != 0) then false else x25)
  let x36 := (if (env[12]! != 0) then x33 else (env[2]! % 18446744073709551616))
  let x37 := 1
  let x38 := (env[15]! % 18446744073709551616)
  let x39 := (if (env[14]! != 0) then true else x26)
  let x40 := (if (env[14]! != 0) then false else x27)
  let x41 := (if (env[14]! != 0) then x38 else (env[5]! % 18446744073709551616))
  let x42 := 2
  let x43 := (env[17]! % 18446744073709551616)
  let x44 := (if (env[16]! != 0) then true else x28)
  let x45 := (if (env[16]! != 0) then false else x29)
  let x46 := (if (env[16]! != 0) then x43 else (env[8]! % 18446744073709551616))
  let x47 := 3
  let x48 := (env[19]! % 18446744073709551616)
  let x49 := (if (env[18]! != 0) then true else x30)
  let x50 := (if (env[18]! != 0) then false else x31)
  let x51 := (if (env[18]! != 0) then x48 else (env[11]! % 18446744073709551616))
  let x52 := 0
  let x53 := 0
  let x54 := (if x34 then (Nat.lor (Nat.land x52 (18446744073709551615 - (if x53 >= 64 then 0 else (1 * 2 ^ x53) % 18446744073709551616))) (if x53 >= 64 then 0 else (1 * 2 ^ x53) % 18446744073709551616)) else x52)
  let x55 := ((x53 + 1) % 18446744073709551616)
  let x56 := (if x39 then (Nat.lor (Nat.land x54 (18446744073709551615 - (if x55 >= 64 then 0 else (1 * 2 ^ x55) % 18446744073709551616))) (if x55 >= 64 then 0 else (1 * 2 ^ x55) % 18446744073709551616)) else x54)
  let x57 := ((x55 + 1) % 18446744073709551616)
  let x58 := (if x44 then (Nat.lor (Nat.land x56 (18446744073709551615 - (if x57 >= 64 then 0 else (1 * 2 ^ x57) % 18446744073709551616))) (if x57 >= 64 then 0 else (1 * 2 ^ x57) % 18446744073709551616)) else x56)
  let x59 := ((x57 + 1) % 18446744073709551616)
  let x60 := (if x49 then (Nat.lor (Nat.land x58 (18446744073709551615 - (if x59 >= 64 then 0 else (1 * 2 ^ x59) % 18446744073709551616))) (if x59 >= 64 then 0 else (1 * 2 ^ x59) % 18446744073709551616)) else x58)
  let x61 := ((x59 + 1) % 18446744073709551616)
  let x62 := x60
  let x63 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x64 := false
  let x65 := 0
  let x66 := (Nat.land (if x65 >= 64 then 0 else x62 / 2 ^ x65) 1)
  let x67 := (x66 == 1)
  let x68 := (x67 && (!x64))
  let x69 := (if x68 then ((x65 / 1) % 4294967296) else x63)
  let x70 := (if x68 then true else x64)
  let x71 := ((x65 + 1) % 18446744073709551616)
  let x72 := (Nat.land (if x71 >= 64 then 0 else x62 / 2 ^ x71) 1)
  let x73 := (x72 == 1)
  let x74 := (x73 && (!x70))
  let x75 := (if x74 then ((x71 / 1) % 4294967296) else x69)
  let x76 := (if x74 then true else x70)
  let x77 := ((x71 + 1) % 18446744073709551616)
  let x78 := (Nat.land (if x77 >= 64 then 0 else x62 / 2 ^ x77) 1)
  let x79 := (x78 == 1)
  let x80 := (x79 && (!x76))
  let x81 := (if x80 then ((x77 / 1) % 4294967296) else x75)
  let x82 := (if x80 then true else x76)
  let x83 := ((x77 + 1) % 18446744073709551616)
  let x84 := (Nat.land (if x83 >= 64 then 0 else x62 / 2 ^ x83) 1)
  let x85 := (x84 == 1)
  let x86 := (x85 && (!x82))
  let x87 := (if x86 then ((x83 / 1) % 4294967296) else x81)
  env |>.push (if x24 then 1 else 0) |>.push (if x25 then 1 else 0) |>.push (if x26 then 1 else 0) |>.push (if x27 then 1 else 0) |>.push (if x28 then 1 else 0) |>.push (if x29 then 1 else 0) |>.push (if x30 then 1 else 0) |>.push (if x31 then 1 else 0) |>.push x32 |>.push x33 |>.push (if x34 then 1 else 0) |>.push (if x35 then 1 else 0) |>.push x36 |>.push x37 |>.push x38 |>.push (if x39 then 1 else 0) |>.push (if x40 then 1 else 0) |>.push x41 |>.push x42 |>.push x43 |>.push (if x44 then 1 else 0) |>.push (if x45 then 1 else 0) |>.push x46 |>.push x47 |>.push x48 |>.push (if x49 then 1 else 0) |>.push (if x50 then 1 else 0) |>.push x51 |>.push x52 |>.push x53 |>.push x54 |>.push x55 |>.push x56 |>.push x57 |>.push x58 |>.push x59 |>.push x60 |>.push x61 |>.push x62 |>.push x63 |>.push (if x64 then 1 else 0) |>.push x65 |>.push x66 |>.push (if x67 then 1 else 0) |>.push (if x68 then 1 else 0) |>.push x69 |>.push (if x70 then 1 else 0) |>.push x71 |>.push x72 |>.push (if x73 then 1 else 0) |>.push (if x74 then 1 else 0) |>.push x75 |>.push (if x76 then 1 else 0) |>.push x77 |>.push x78 |>.push (if x79 then 1 else 0) |>.push (if x80 then 1 else 0) |>.push x81 |>.push (if x82 then 1 else 0) |>.push x83 |>.push x84 |>.push (if x85 then 1 else 0) |>.push (if x86 then 1 else 0) |>.push x87
private def PrimArbiterFixedCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x88 := (if (env[86]! != 0) then true else (env[82]! != 0))
  let x89 := (((env[83]! % 18446744073709551616) + 1) % 18446744073709551616)
  let x90 := (env[87]! % 4294967296)
  let x91 := x88
  let x92 := (if (x90 == 0) then (env[36]! % 18446744073709551616) else (if (x90 == 1) then (env[41]! % 18446744073709551616) else (if (x90 == 2) then (env[46]! % 18446744073709551616) else (env[51]! % 18446744073709551616))))
  let x93 := x90
  let x94 := (if (x91 && (env[20]! != 0) && (x90 == 0)) then true else (env[35]! != 0))
  let x95 := (if (x91 && (env[20]! != 0) && (x90 == 1)) then true else (env[40]! != 0))
  let x96 := (if (x91 && (env[20]! != 0) && (x90 == 2)) then true else (env[45]! != 0))
  let x97 := (if (x91 && (env[20]! != 0) && (x90 == 3)) then true else (env[50]! != 0))
  let x98 := 0
  let x99 := 0
  let x100 := (if ((env[21]! != 0) && (env[34]! != 0)) then (Nat.lor (Nat.land x98 (18446744073709551615 - (if x99 >= 64 then 0 else (1 * 2 ^ x99) % 18446744073709551616))) (if x99 >= 64 then 0 else (1 * 2 ^ x99) % 18446744073709551616)) else x98)
  let x101 := (if (env[21]! != 0) then ((x99 + 1) % 18446744073709551616) else x99)
  let x102 := (if ((env[21]! != 0) && (env[39]! != 0)) then (Nat.lor (Nat.land x100 (18446744073709551615 - (if x101 >= 64 then 0 else (1 * 2 ^ x101) % 18446744073709551616))) (if x101 >= 64 then 0 else (1 * 2 ^ x101) % 18446744073709551616)) else x100)
  let x103 := (if (env[21]! != 0) then ((x101 + 1) % 18446744073709551616) else x101)
  let x104 := (if ((env[21]! != 0) && (env[44]! != 0)) then (Nat.lor (Nat.land x102 (18446744073709551615 - (if x103 >= 64 then 0 else (1 * 2 ^ x103) % 18446744073709551616))) (if x103 >= 64 then 0 else (1 * 2 ^ x103) % 18446744073709551616)) else x102)
  let x105 := (if (env[21]! != 0) then ((x103 + 1) % 18446744073709551616) else x103)
  let x106 := (if ((env[21]! != 0) && (env[49]! != 0)) then (Nat.lor (Nat.land x104 (18446744073709551615 - (if x105 >= 64 then 0 else (1 * 2 ^ x105) % 18446744073709551616))) (if x105 >= 64 then 0 else (1 * 2 ^ x105) % 18446744073709551616)) else x104)
  let x107 := (if (env[21]! != 0) then ((x105 + 1) % 18446744073709551616) else x105)
  let x108 := x106
  let x109 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x110 := false
  let x111 := 0
  let x112 := (Nat.land (if x111 >= 64 then 0 else x108 / 2 ^ x111) 1)
  let x113 := (x112 == 1)
  let x114 := ((env[21]! != 0) && x113 && (!x110))
  let x115 := (if x114 then ((x111 / 1) % 4294967296) else x109)
  let x116 := (if x114 then true else x110)
  let x117 := (if (env[21]! != 0) then ((x111 + 1) % 18446744073709551616) else x111)
  let x118 := (Nat.land (if x117 >= 64 then 0 else x108 / 2 ^ x117) 1)
  let x119 := (x118 == 1)
  let x120 := ((env[21]! != 0) && x119 && (!x116))
  let x121 := (if x120 then ((x117 / 1) % 4294967296) else x115)
  let x122 := (if x120 then true else x116)
  let x123 := (if (env[21]! != 0) then ((x117 + 1) % 18446744073709551616) else x117)
  let x124 := (Nat.land (if x123 >= 64 then 0 else x108 / 2 ^ x123) 1)
  let x125 := (x124 == 1)
  let x126 := ((env[21]! != 0) && x125 && (!x122))
  let x127 := (if x126 then ((x123 / 1) % 4294967296) else x121)
  let x128 := (if x126 then true else x122)
  let x129 := (if (env[21]! != 0) then ((x123 + 1) % 18446744073709551616) else x123)
  let x130 := (Nat.land (if x129 >= 64 then 0 else x108 / 2 ^ x129) 1)
  let x131 := (x130 == 1)
  let x132 := ((env[21]! != 0) && x131 && (!x128))
  let x133 := (if x132 then ((x129 / 1) % 4294967296) else x127)
  let x134 := (if x132 then true else x128)
  let x135 := (if (env[21]! != 0) then ((x129 + 1) % 18446744073709551616) else x129)
  let x136 := x133
  let x137 := x134
  let x138 := 0
  let x139 := 0
  let x140 := (if ((env[22]! != 0) && (env[34]! != 0)) then (Nat.lor (Nat.land x138 (18446744073709551615 - (if x139 >= 64 then 0 else (1 * 2 ^ x139) % 18446744073709551616))) (if x139 >= 64 then 0 else (1 * 2 ^ x139) % 18446744073709551616)) else x138)
  let x141 := (if (env[22]! != 0) then ((x139 + 1) % 18446744073709551616) else x139)
  let x142 := (if ((env[22]! != 0) && (env[39]! != 0)) then (Nat.lor (Nat.land x140 (18446744073709551615 - (if x141 >= 64 then 0 else (1 * 2 ^ x141) % 18446744073709551616))) (if x141 >= 64 then 0 else (1 * 2 ^ x141) % 18446744073709551616)) else x140)
  let x143 := (if (env[22]! != 0) then ((x141 + 1) % 18446744073709551616) else x141)
  let x144 := (if ((env[22]! != 0) && (env[44]! != 0)) then (Nat.lor (Nat.land x142 (18446744073709551615 - (if x143 >= 64 then 0 else (1 * 2 ^ x143) % 18446744073709551616))) (if x143 >= 64 then 0 else (1 * 2 ^ x143) % 18446744073709551616)) else x142)
  let x145 := (if (env[22]! != 0) then ((x143 + 1) % 18446744073709551616) else x143)
  let x146 := (if ((env[22]! != 0) && (env[49]! != 0)) then (Nat.lor (Nat.land x144 (18446744073709551615 - (if x145 >= 64 then 0 else (1 * 2 ^ x145) % 18446744073709551616))) (if x145 >= 64 then 0 else (1 * 2 ^ x145) % 18446744073709551616)) else x144)
  let x147 := (if (env[22]! != 0) then ((x145 + 1) % 18446744073709551616) else x145)
  let x148 := x146
  let x149 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
  let x150 := false
  let x151 := 0
  env |>.push (if x88 then 1 else 0) |>.push x89 |>.push x90 |>.push (if x91 then 1 else 0) |>.push x92 |>.push x93 |>.push (if x94 then 1 else 0) |>.push (if x95 then 1 else 0) |>.push (if x96 then 1 else 0) |>.push (if x97 then 1 else 0) |>.push x98 |>.push x99 |>.push x100 |>.push x101 |>.push x102 |>.push x103 |>.push x104 |>.push x105 |>.push x106 |>.push x107 |>.push x108 |>.push x109 |>.push (if x110 then 1 else 0) |>.push x111 |>.push x112 |>.push (if x113 then 1 else 0) |>.push (if x114 then 1 else 0) |>.push x115 |>.push (if x116 then 1 else 0) |>.push x117 |>.push x118 |>.push (if x119 then 1 else 0) |>.push (if x120 then 1 else 0) |>.push x121 |>.push (if x122 then 1 else 0) |>.push x123 |>.push x124 |>.push (if x125 then 1 else 0) |>.push (if x126 then 1 else 0) |>.push x127 |>.push (if x128 then 1 else 0) |>.push x129 |>.push x130 |>.push (if x131 then 1 else 0) |>.push (if x132 then 1 else 0) |>.push x133 |>.push (if x134 then 1 else 0) |>.push x135 |>.push x136 |>.push (if x137 then 1 else 0) |>.push x138 |>.push x139 |>.push x140 |>.push x141 |>.push x142 |>.push x143 |>.push x144 |>.push x145 |>.push x146 |>.push x147 |>.push x148 |>.push x149 |>.push (if x150 then 1 else 0) |>.push x151
private def PrimArbiterFixedCL_chunk2 (env cseEnv : Array Nat) : Array Nat :=
  let x152 := (Nat.land (if (env[151]! % 18446744073709551616) >= 64 then 0 else (env[148]! % 18446744073709551616) / 2 ^ (env[151]! % 18446744073709551616)) 1)
  let x153 := (x152 == 1)
  let x154 := ((env[22]! != 0) && x153 && (!(env[150]! != 0)))
  let x155 := (if x154 then (((env[151]! % 18446744073709551616) / 1) % 4294967296) else (env[149]! % 4294967296))
  let x156 := (if x154 then true else (env[150]! != 0))
  let x157 := (if (env[22]! != 0) then (((env[151]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[151]! % 18446744073709551616))
  let x158 := (Nat.land (if x157 >= 64 then 0 else (env[148]! % 18446744073709551616) / 2 ^ x157) 1)
  let x159 := (x158 == 1)
  let x160 := ((env[22]! != 0) && x159 && (!x156))
  let x161 := (if x160 then ((x157 / 1) % 4294967296) else x155)
  let x162 := (if x160 then true else x156)
  let x163 := (if (env[22]! != 0) then ((x157 + 1) % 18446744073709551616) else x157)
  let x164 := (Nat.land (if x163 >= 64 then 0 else (env[148]! % 18446744073709551616) / 2 ^ x163) 1)
  let x165 := (x164 == 1)
  let x166 := ((env[22]! != 0) && x165 && (!x162))
  let x167 := (if x166 then ((x163 / 1) % 4294967296) else x161)
  let x168 := (if x166 then true else x162)
  let x169 := (if (env[22]! != 0) then ((x163 + 1) % 18446744073709551616) else x163)
  let x170 := (Nat.land (if x169 >= 64 then 0 else (env[148]! % 18446744073709551616) / 2 ^ x169) 1)
  let x171 := (x170 == 1)
  let x172 := ((env[22]! != 0) && x171 && (!x168))
  let x173 := (if x172 then ((x169 / 1) % 4294967296) else x167)
  let x174 := (if x172 then true else x168)
  let x175 := (if (env[22]! != 0) then ((x169 + 1) % 18446744073709551616) else x169)
  let x176 := x173
  let x177 := x174
  let x178 := 0
  let x179 := 0
  let x180 := (if ((env[23]! != 0) && (env[34]! != 0)) then (Nat.lor (Nat.land x178 (18446744073709551615 - (if x179 >= 64 then 0 else (1 * 2 ^ x179) % 18446744073709551616))) (if x179 >= 64 then 0 else (1 * 2 ^ x179) % 18446744073709551616)) else x178)
  let x181 := (if (env[23]! != 0) then ((x179 + 1) % 18446744073709551616) else x179)
  let x182 := (if ((env[23]! != 0) && (env[39]! != 0)) then (Nat.lor (Nat.land x180 (18446744073709551615 - (if x181 >= 64 then 0 else (1 * 2 ^ x181) % 18446744073709551616))) (if x181 >= 64 then 0 else (1 * 2 ^ x181) % 18446744073709551616)) else x180)
  let x183 := (if (env[23]! != 0) then ((x181 + 1) % 18446744073709551616) else x181)
  let x184 := (if ((env[23]! != 0) && (env[44]! != 0)) then (Nat.lor (Nat.land x182 (18446744073709551615 - (if x183 >= 64 then 0 else (1 * 2 ^ x183) % 18446744073709551616))) (if x183 >= 64 then 0 else (1 * 2 ^ x183) % 18446744073709551616)) else x182)
  let x185 := (if (env[23]! != 0) then ((x183 + 1) % 18446744073709551616) else x183)
  let x186 := (if ((env[23]! != 0) && (env[49]! != 0)) then (Nat.lor (Nat.land x184 (18446744073709551615 - (if x185 >= 64 then 0 else (1 * 2 ^ x185) % 18446744073709551616))) (if x185 >= 64 then 0 else (1 * 2 ^ x185) % 18446744073709551616)) else x184)
  let x187 := (if (env[23]! != 0) then ((x185 + 1) % 18446744073709551616) else x185)
  env |>.push x152 |>.push (if x153 then 1 else 0) |>.push (if x154 then 1 else 0) |>.push x155 |>.push (if x156 then 1 else 0) |>.push x157 |>.push x158 |>.push (if x159 then 1 else 0) |>.push (if x160 then 1 else 0) |>.push x161 |>.push (if x162 then 1 else 0) |>.push x163 |>.push x164 |>.push (if x165 then 1 else 0) |>.push (if x166 then 1 else 0) |>.push x167 |>.push (if x168 then 1 else 0) |>.push x169 |>.push x170 |>.push (if x171 then 1 else 0) |>.push (if x172 then 1 else 0) |>.push x173 |>.push (if x174 then 1 else 0) |>.push x175 |>.push x176 |>.push (if x177 then 1 else 0) |>.push x178 |>.push x179 |>.push x180 |>.push x181 |>.push x182 |>.push x183 |>.push x184 |>.push x185 |>.push x186 |>.push x187
def PrimArbiterFixedCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := PrimArbiterFixedCL_cse env
  let env := PrimArbiterFixedCL_chunk0 env cseEnv
  let env := PrimArbiterFixedCL_chunk1 env cseEnv
  let env := PrimArbiterFixedCL_chunk2 env cseEnv
  let cse0 := (if ((env[90]! % 4294967296) == 2) then (env[44]! != 0) else (env[49]! != 0))
  let cse1 := (if ((env[90]! % 4294967296) == 1) then (env[39]! != 0) else cse0)
  let cse2 := (if ((env[90]! % 4294967296) == 0) then (env[34]! != 0) else cse1)
  let cse3 := (!cse2)
  ([(if (env[34]! != 0) then 1 else 0), (if (env[94]! != 0) then 1 else 0), (env[36]! % 18446744073709551616), (if (env[39]! != 0) then 1 else 0), (if (env[95]! != 0) then 1 else 0), (env[41]! % 18446744073709551616), (if (env[44]! != 0) then 1 else 0), (if (env[96]! != 0) then 1 else 0), (env[46]! % 18446744073709551616), (if (env[49]! != 0) then 1 else 0), (if (env[97]! != 0) then 1 else 0), (env[51]! % 18446744073709551616)], [(if (env[21]! != 0) then (((if (env[137]! != 0) then (env[136]! % 4294967296) else (if ((Nat.land 4 ((4 + 18446744073709551616 - 1) % 18446744073709551616)) == 0) then ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296) else 0)) / 1) % 4294967296) else 0), (if (if (env[22]! != 0) then (if (env[177]! != 0) then true else false) else false) then 1 else 0), (if (env[22]! != 0) then (if (env[177]! != 0) then (if ((env[176]! % 4294967296) == 0) then (env[36]! % 18446744073709551616) else (if ((env[176]! % 4294967296) == 1) then (env[41]! % 18446744073709551616) else (if ((env[176]! % 4294967296) == 2) then (env[46]! % 18446744073709551616) else (env[51]! % 18446744073709551616)))) else 0) else 0), (if (if (env[23]! != 0) then (!((env[186]! % 18446744073709551616) == 0)) else false) then 1 else 0)], [(if (((env[12]! != 0) && (0 >= 4)) || ((env[14]! != 0) && (1 >= 4)) || ((env[16]! != 0) && (2 >= 4)) || ((env[18]! != 0) && (3 >= 4)) || (0 >= 4) || ((env[34]! != 0) && ((env[53]! % 18446744073709551616) >= 64)) || (1 >= 4) || ((env[39]! != 0) && ((env[55]! % 18446744073709551616) >= 64)) || (2 >= 4) || ((env[44]! != 0) && ((env[57]! % 18446744073709551616) >= 64)) || (3 >= 4) || ((env[49]! != 0) && ((env[59]! % 18446744073709551616) >= 64)) || ((env[65]! % 18446744073709551616) >= 64) || ((env[71]! % 18446744073709551616) >= 64) || ((env[77]! % 18446744073709551616) >= 64) || ((env[83]! % 18446744073709551616) >= 64) || ((env[91]! != 0) && ((env[90]! % 4294967296) >= 4)) || ((env[91]! != 0) && (env[20]! != 0) && ((env[90]! % 4294967296) >= 4)) || ((env[21]! != 0) && (0 >= 4)) || ((env[21]! != 0) && (env[34]! != 0) && ((env[99]! % 18446744073709551616) >= 64)) || ((env[21]! != 0) && (1 >= 4)) || ((env[21]! != 0) && (env[39]! != 0) && ((env[101]! % 18446744073709551616) >= 64)) || ((env[21]! != 0) && (2 >= 4)) || ((env[21]! != 0) && (env[44]! != 0) && ((env[103]! % 18446744073709551616) >= 64)) || ((env[21]! != 0) && (3 >= 4)) || ((env[21]! != 0) && (env[49]! != 0) && ((env[105]! % 18446744073709551616) >= 64)) || ((env[21]! != 0) && ((env[111]! % 18446744073709551616) >= 64)) || ((env[21]! != 0) && ((env[117]! % 18446744073709551616) >= 64)) || ((env[21]! != 0) && ((env[123]! % 18446744073709551616) >= 64)) || ((env[21]! != 0) && ((env[129]! % 18446744073709551616) >= 64)) || ((env[22]! != 0) && (0 >= 4)) || ((env[22]! != 0) && (env[34]! != 0) && ((env[139]! % 18446744073709551616) >= 64)) || ((env[22]! != 0) && (1 >= 4)) || ((env[22]! != 0) && (env[39]! != 0) && ((env[141]! % 18446744073709551616) >= 64)) || ((env[22]! != 0) && (2 >= 4)) || ((env[22]! != 0) && (env[44]! != 0) && ((env[143]! % 18446744073709551616) >= 64)) || ((env[22]! != 0) && (3 >= 4)) || ((env[22]! != 0) && (env[49]! != 0) && ((env[145]! % 18446744073709551616) >= 64)) || ((env[22]! != 0) && ((env[151]! % 18446744073709551616) >= 64)) || ((env[22]! != 0) && ((env[157]! % 18446744073709551616) >= 64)) || ((env[22]! != 0) && ((env[163]! % 18446744073709551616) >= 64)) || ((env[22]! != 0) && ((env[169]! % 18446744073709551616) >= 64)) || ((env[22]! != 0) && (env[177]! != 0) && ((env[176]! % 4294967296) >= 4)) || ((env[23]! != 0) && (0 >= 4)) || ((env[23]! != 0) && (env[34]! != 0) && ((env[179]! % 18446744073709551616) >= 64)) || ((env[23]! != 0) && (1 >= 4)) || ((env[23]! != 0) && (env[39]! != 0) && ((env[181]! % 18446744073709551616) >= 64)) || ((env[23]! != 0) && (2 >= 4)) || ((env[23]! != 0) && (env[44]! != 0) && ((env[183]! % 18446744073709551616) >= 64)) || ((env[23]! != 0) && (3 >= 4)) || ((env[23]! != 0) && (env[49]! != 0) && ((env[185]! % 18446744073709551616) >= 64))) then 1 else 0), (if (((env[12]! != 0) && (env[24]! != 0) && (!(env[25]! != 0))) || ((env[14]! != 0) && (env[26]! != 0) && (!(env[27]! != 0))) || ((env[16]! != 0) && (env[28]! != 0) && (!(env[29]! != 0))) || ((env[18]! != 0) && (env[30]! != 0) && (!(env[31]! != 0))) || ((env[91]! != 0) && cse3) || ((env[91]! != 0) && (env[20]! != 0) && (cse3 || (if ((env[90]! % 4294967296) == 0) then (env[35]! != 0) else (if ((env[90]! % 4294967296) == 1) then (env[40]! != 0) else (if ((env[90]! % 4294967296) == 2) then (env[45]! != 0) else (env[50]! != 0)))))) || ((env[22]! != 0) && (env[177]! != 0) && (!(if ((env[176]! % 4294967296) == 0) then (env[34]! != 0) else (if ((env[176]! % 4294967296) == 1) then (env[39]! != 0) else (if ((env[176]! % 4294967296) == 2) then (env[44]! != 0) else (env[49]! != 0))))))) then 1 else 0)], (((!(env[12]! != 0)) || (!(env[24]! != 0)) || (env[25]! != 0)) && ((!(env[14]! != 0)) || (!(env[26]! != 0)) || (env[27]! != 0)) && ((!(env[16]! != 0)) || (!(env[28]! != 0)) || (env[29]! != 0)) && ((!(env[18]! != 0)) || (!(env[30]! != 0)) || (env[31]! != 0))))
def PrimArbiterFixedCL_commitBody : ActionBody where
  name := "PrimArbiterFixedCL.commit"
  reads := [0, 1, 3, 4, 6, 7, 9, 10]
  writes := [0, 1, 3, 4, 6, 7, 9, 10]
  runReads := (fun reads =>
    let x24 := (if (reads[1]! != 0) then false else (reads[0]! != 0))
    let x25 := (if (reads[1]! != 0) then false else (reads[1]! != 0))
    let x26 := (if (reads[3]! != 0) then false else (reads[2]! != 0))
    let x27 := (if (reads[3]! != 0) then false else (reads[3]! != 0))
    let x28 := (if (reads[5]! != 0) then false else (reads[4]! != 0))
    let x29 := (if (reads[5]! != 0) then false else (reads[5]! != 0))
    let x30 := (if (reads[7]! != 0) then false else (reads[6]! != 0))
    let x31 := (if (reads[7]! != 0) then false else (reads[7]! != 0))
    [(if x24 then 1 else 0), (if x25 then 1 else 0), (if x26 then 1 else 0), (if x27 then 1 else 0), (if x28 then 1 else 0), (if x29 then 1 else 0), (if x30 then 1 else 0), (if x31 then 1 else 0)])
def PrimArbiterFixedCL_actionBodies : List ActionBody := [
  { name := "testbench(PrimArbiterFixedCL.recv[0])",
    reads := [0, 1, 2, 12, 13],
    writes := [0, 1, 2],
    runReads := (fun reads =>
    let x33 := (reads[4]! % 18446744073709551616)
    let x34 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x35 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x36 := (if (reads[3]! != 0) then x33 else (reads[2]! % 18446744073709551616))
    [(if x34 then 1 else 0), (if x35 then 1 else 0), x36]) },
  { name := "testbench(PrimArbiterFixedCL.recv[1])",
    reads := [3, 4, 5, 14, 15],
    writes := [3, 4, 5],
    runReads := (fun reads =>
    let x38 := (reads[4]! % 18446744073709551616)
    let x39 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x40 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x41 := (if (reads[3]! != 0) then x38 else (reads[2]! % 18446744073709551616))
    [(if x39 then 1 else 0), (if x40 then 1 else 0), x41]) },
  { name := "testbench(PrimArbiterFixedCL.recv[2])",
    reads := [6, 7, 8, 16, 17],
    writes := [6, 7, 8],
    runReads := (fun reads =>
    let x43 := (reads[4]! % 18446744073709551616)
    let x44 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x45 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x46 := (if (reads[3]! != 0) then x43 else (reads[2]! % 18446744073709551616))
    [(if x44 then 1 else 0), (if x45 then 1 else 0), x46]) },
  { name := "testbench(PrimArbiterFixedCL.recv[3])",
    reads := [9, 10, 11, 18, 19],
    writes := [9, 10, 11],
    runReads := (fun reads =>
    let x48 := (reads[4]! % 18446744073709551616)
    let x49 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x50 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x51 := (if (reads[3]! != 0) then x48 else (reads[2]! % 18446744073709551616))
    [(if x49 then 1 else 0), (if x50 then 1 else 0), x51]) },
  { name := "testbench(PrimArbiterFixedCL.chosen)",
    reads := [0, 3, 6, 9, 21],
    writes := [24],
    runReads := (fun reads =>
    let x98 := 0
    let x99 := 0
    let x100 := (if ((reads[4]! != 0) && (reads[0]! != 0)) then (Nat.lor (Nat.land x98 (18446744073709551615 - (if x99 >= 64 then 0 else (1 * 2 ^ x99) % 18446744073709551616))) (if x99 >= 64 then 0 else (1 * 2 ^ x99) % 18446744073709551616)) else x98)
    let x101 := (if (reads[4]! != 0) then ((x99 + 1) % 18446744073709551616) else x99)
    let x102 := (if ((reads[4]! != 0) && (reads[1]! != 0)) then (Nat.lor (Nat.land x100 (18446744073709551615 - (if x101 >= 64 then 0 else (1 * 2 ^ x101) % 18446744073709551616))) (if x101 >= 64 then 0 else (1 * 2 ^ x101) % 18446744073709551616)) else x100)
    let x103 := (if (reads[4]! != 0) then ((x101 + 1) % 18446744073709551616) else x101)
    let x104 := (if ((reads[4]! != 0) && (reads[2]! != 0)) then (Nat.lor (Nat.land x102 (18446744073709551615 - (if x103 >= 64 then 0 else (1 * 2 ^ x103) % 18446744073709551616))) (if x103 >= 64 then 0 else (1 * 2 ^ x103) % 18446744073709551616)) else x102)
    let x105 := (if (reads[4]! != 0) then ((x103 + 1) % 18446744073709551616) else x103)
    let x106 := (if ((reads[4]! != 0) && (reads[3]! != 0)) then (Nat.lor (Nat.land x104 (18446744073709551615 - (if x105 >= 64 then 0 else (1 * 2 ^ x105) % 18446744073709551616))) (if x105 >= 64 then 0 else (1 * 2 ^ x105) % 18446744073709551616)) else x104)
    let x108 := x106
    let x109 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
    let x110 := false
    let x111 := 0
    let x66 := (Nat.land (if x111 >= 64 then 0 else x108 / 2 ^ x111) 1)
    let x67 := (x66 == 1)
    let x68 := ((reads[4]! != 0) && x67 && (!x110))
    let x115 := (if x68 then ((x111 / 1) % 4294967296) else x109)
    let x116 := (if x68 then true else x110)
    let x117 := (if (reads[4]! != 0) then ((x111 + 1) % 18446744073709551616) else x111)
    let x72 := (Nat.land (if x117 >= 64 then 0 else x108 / 2 ^ x117) 1)
    let x73 := (x72 == 1)
    let x74 := ((reads[4]! != 0) && x73 && (!x116))
    let x121 := (if x74 then ((x117 / 1) % 4294967296) else x115)
    let x122 := (if x74 then true else x116)
    let x123 := (if (reads[4]! != 0) then ((x117 + 1) % 18446744073709551616) else x117)
    let x78 := (Nat.land (if x123 >= 64 then 0 else x108 / 2 ^ x123) 1)
    let x79 := (x78 == 1)
    let x80 := ((reads[4]! != 0) && x79 && (!x122))
    let x127 := (if x80 then ((x123 / 1) % 4294967296) else x121)
    let x128 := (if x80 then true else x122)
    let x129 := (if (reads[4]! != 0) then ((x123 + 1) % 18446744073709551616) else x123)
    let x84 := (Nat.land (if x129 >= 64 then 0 else x108 / 2 ^ x129) 1)
    let x85 := (x84 == 1)
    let x86 := ((reads[4]! != 0) && x85 && (!x128))
    let x133 := (if x86 then ((x129 / 1) % 4294967296) else x127)
    let x134 := (if x86 then true else x128)
    let x136 := x133
    let x137 := x134
    [(if (reads[4]! != 0) then (((if x137 then x136 else (if ((Nat.land 4 ((4 + 18446744073709551616 - 1) % 18446744073709551616)) == 0) then ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296) else 0)) / 1) % 4294967296) else 0)]) },
  { name := "testbench(PrimArbiterFixedCL.out_valid)",
    reads := [0, 3, 6, 9, 23],
    writes := [27],
    runReads := (fun reads =>
    let x178 := 0
    let x179 := 0
    let x180 := (if ((reads[4]! != 0) && (reads[0]! != 0)) then (Nat.lor (Nat.land x178 (18446744073709551615 - (if x179 >= 64 then 0 else (1 * 2 ^ x179) % 18446744073709551616))) (if x179 >= 64 then 0 else (1 * 2 ^ x179) % 18446744073709551616)) else x178)
    let x181 := (if (reads[4]! != 0) then ((x179 + 1) % 18446744073709551616) else x179)
    let x182 := (if ((reads[4]! != 0) && (reads[1]! != 0)) then (Nat.lor (Nat.land x180 (18446744073709551615 - (if x181 >= 64 then 0 else (1 * 2 ^ x181) % 18446744073709551616))) (if x181 >= 64 then 0 else (1 * 2 ^ x181) % 18446744073709551616)) else x180)
    let x183 := (if (reads[4]! != 0) then ((x181 + 1) % 18446744073709551616) else x181)
    let x184 := (if ((reads[4]! != 0) && (reads[2]! != 0)) then (Nat.lor (Nat.land x182 (18446744073709551615 - (if x183 >= 64 then 0 else (1 * 2 ^ x183) % 18446744073709551616))) (if x183 >= 64 then 0 else (1 * 2 ^ x183) % 18446744073709551616)) else x182)
    let x185 := (if (reads[4]! != 0) then ((x183 + 1) % 18446744073709551616) else x183)
    let x186 := (if ((reads[4]! != 0) && (reads[3]! != 0)) then (Nat.lor (Nat.land x184 (18446744073709551615 - (if x185 >= 64 then 0 else (1 * 2 ^ x185) % 18446744073709551616))) (if x185 >= 64 then 0 else (1 * 2 ^ x185) % 18446744073709551616)) else x184)
    [(if (if (reads[4]! != 0) then (!(x186 == 0)) else false) then 1 else 0)]) },
  { name := "testbench(PrimArbiterFixedCL.out_data)",
    reads := [0, 2, 3, 5, 6, 8, 9, 11, 22],
    writes := [25, 26],
    runReads := (fun reads =>
    let x138 := 0
    let x139 := 0
    let x140 := (if ((reads[8]! != 0) && (reads[0]! != 0)) then (Nat.lor (Nat.land x138 (18446744073709551615 - (if x139 >= 64 then 0 else (1 * 2 ^ x139) % 18446744073709551616))) (if x139 >= 64 then 0 else (1 * 2 ^ x139) % 18446744073709551616)) else x138)
    let x141 := (if (reads[8]! != 0) then ((x139 + 1) % 18446744073709551616) else x139)
    let x142 := (if ((reads[8]! != 0) && (reads[2]! != 0)) then (Nat.lor (Nat.land x140 (18446744073709551615 - (if x141 >= 64 then 0 else (1 * 2 ^ x141) % 18446744073709551616))) (if x141 >= 64 then 0 else (1 * 2 ^ x141) % 18446744073709551616)) else x140)
    let x143 := (if (reads[8]! != 0) then ((x141 + 1) % 18446744073709551616) else x141)
    let x144 := (if ((reads[8]! != 0) && (reads[4]! != 0)) then (Nat.lor (Nat.land x142 (18446744073709551615 - (if x143 >= 64 then 0 else (1 * 2 ^ x143) % 18446744073709551616))) (if x143 >= 64 then 0 else (1 * 2 ^ x143) % 18446744073709551616)) else x142)
    let x145 := (if (reads[8]! != 0) then ((x143 + 1) % 18446744073709551616) else x143)
    let x146 := (if ((reads[8]! != 0) && (reads[6]! != 0)) then (Nat.lor (Nat.land x144 (18446744073709551615 - (if x145 >= 64 then 0 else (1 * 2 ^ x145) % 18446744073709551616))) (if x145 >= 64 then 0 else (1 * 2 ^ x145) % 18446744073709551616)) else x144)
    let x148 := x146
    let x149 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
    let x150 := false
    let x151 := 0
    let x66 := (Nat.land (if x151 >= 64 then 0 else x148 / 2 ^ x151) 1)
    let x67 := (x66 == 1)
    let x68 := ((reads[8]! != 0) && x67 && (!x150))
    let x155 := (if x68 then ((x151 / 1) % 4294967296) else x149)
    let x156 := (if x68 then true else x150)
    let x157 := (if (reads[8]! != 0) then ((x151 + 1) % 18446744073709551616) else x151)
    let x72 := (Nat.land (if x157 >= 64 then 0 else x148 / 2 ^ x157) 1)
    let x73 := (x72 == 1)
    let x74 := ((reads[8]! != 0) && x73 && (!x156))
    let x161 := (if x74 then ((x157 / 1) % 4294967296) else x155)
    let x162 := (if x74 then true else x156)
    let x163 := (if (reads[8]! != 0) then ((x157 + 1) % 18446744073709551616) else x157)
    let x78 := (Nat.land (if x163 >= 64 then 0 else x148 / 2 ^ x163) 1)
    let x79 := (x78 == 1)
    let x80 := ((reads[8]! != 0) && x79 && (!x162))
    let x167 := (if x80 then ((x163 / 1) % 4294967296) else x161)
    let x168 := (if x80 then true else x162)
    let x169 := (if (reads[8]! != 0) then ((x163 + 1) % 18446744073709551616) else x163)
    let x84 := (Nat.land (if x169 >= 64 then 0 else x148 / 2 ^ x169) 1)
    let x85 := (x84 == 1)
    let x86 := ((reads[8]! != 0) && x85 && (!x168))
    let x173 := (if x86 then ((x169 / 1) % 4294967296) else x167)
    let x174 := (if x86 then true else x168)
    let x176 := x173
    let x177 := x174
    [(if (if (reads[8]! != 0) then (if x177 then true else false) else false) then 1 else 0), (if (reads[8]! != 0) then (if x177 then (if (x176 == 0) then (reads[1]! % 18446744073709551616) else (if (x176 == 1) then (reads[3]! % 18446744073709551616) else (if (x176 == 2) then (reads[5]! % 18446744073709551616) else (reads[7]! % 18446744073709551616)))) else 0) else 0)]) },
  { name := "PrimArbiterFixedCL.arbitrate",
    reads := [0, 1, 3, 4, 6, 7, 9, 10, 20],
    writes := [1, 4, 7, 10],
    runReads := (fun reads =>
    let x52 := 0
    let x53 := 0
    let x54 := (if (reads[0]! != 0) then (Nat.lor (Nat.land x52 (18446744073709551615 - (if x53 >= 64 then 0 else (1 * 2 ^ x53) % 18446744073709551616))) (if x53 >= 64 then 0 else (1 * 2 ^ x53) % 18446744073709551616)) else x52)
    let x55 := ((x53 + 1) % 18446744073709551616)
    let x56 := (if (reads[2]! != 0) then (Nat.lor (Nat.land x54 (18446744073709551615 - (if x55 >= 64 then 0 else (1 * 2 ^ x55) % 18446744073709551616))) (if x55 >= 64 then 0 else (1 * 2 ^ x55) % 18446744073709551616)) else x54)
    let x57 := ((x55 + 1) % 18446744073709551616)
    let x58 := (if (reads[4]! != 0) then (Nat.lor (Nat.land x56 (18446744073709551615 - (if x57 >= 64 then 0 else (1 * 2 ^ x57) % 18446744073709551616))) (if x57 >= 64 then 0 else (1 * 2 ^ x57) % 18446744073709551616)) else x56)
    let x59 := ((x57 + 1) % 18446744073709551616)
    let x60 := (if (reads[6]! != 0) then (Nat.lor (Nat.land x58 (18446744073709551615 - (if x59 >= 64 then 0 else (1 * 2 ^ x59) % 18446744073709551616))) (if x59 >= 64 then 0 else (1 * 2 ^ x59) % 18446744073709551616)) else x58)
    let x62 := x60
    let x63 := ((((4 / 1) % 4294967296) + 4294967296 - 1) % 4294967296)
    let x64 := false
    let x65 := 0
    let x66 := (Nat.land (if x65 >= 64 then 0 else x62 / 2 ^ x65) 1)
    let x67 := (x66 == 1)
    let x68 := (x67 && (!x64))
    let x69 := (if x68 then ((x65 / 1) % 4294967296) else x63)
    let x70 := (if x68 then true else x64)
    let x71 := ((x65 + 1) % 18446744073709551616)
    let x72 := (Nat.land (if x71 >= 64 then 0 else x62 / 2 ^ x71) 1)
    let x73 := (x72 == 1)
    let x74 := (x73 && (!x70))
    let x75 := (if x74 then ((x71 / 1) % 4294967296) else x69)
    let x76 := (if x74 then true else x70)
    let x77 := ((x71 + 1) % 18446744073709551616)
    let x78 := (Nat.land (if x77 >= 64 then 0 else x62 / 2 ^ x77) 1)
    let x79 := (x78 == 1)
    let x80 := (x79 && (!x76))
    let x81 := (if x80 then ((x77 / 1) % 4294967296) else x75)
    let x82 := (if x80 then true else x76)
    let x83 := ((x77 + 1) % 18446744073709551616)
    let x84 := (Nat.land (if x83 >= 64 then 0 else x62 / 2 ^ x83) 1)
    let x85 := (x84 == 1)
    let x86 := (x85 && (!x82))
    let x87 := (if x86 then ((x83 / 1) % 4294967296) else x81)
    let x88 := (if x86 then true else x82)
    let x90 := x87
    let x91 := x88
    let x94 := (if (x91 && (reads[8]! != 0) && (x90 == 0)) then true else (reads[1]! != 0))
    let x95 := (if (x91 && (reads[8]! != 0) && (x90 == 1)) then true else (reads[3]! != 0))
    let x96 := (if (x91 && (reads[8]! != 0) && (x90 == 2)) then true else (reads[5]! != 0))
    let x97 := (if (x91 && (reads[8]! != 0) && (x90 == 3)) then true else (reads[7]! != 0))
    [(if x94 then 1 else 0), (if x95 then 1 else 0), (if x96 then 1 else 0), (if x97 then 1 else 0)]) },
]
def PrimArbiterFixedCL_summaries : List (String × Summary) :=
  PrimArbiterFixedCL_actionBodies.map fun b => (b.name, b.summary)
def PrimArbiterFixedCL_edgeComplete : Bool :=
  edgeCompleteBool PrimArbiterFixedCL_actionBodies PrimArbiterFixedCL_edges
theorem PrimArbiterFixedCL_edgeComplete_true : PrimArbiterFixedCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem PrimArbiterFixedCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (PrimArbiterFixedCL_actionBodies.map ActionBody.toAction) PrimArbiterFixedCL_edges o₁)
    (h₂ : isLinearExtension (PrimArbiterFixedCL_actionBodies.map ActionBody.toAction) PrimArbiterFixedCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match PrimArbiterFixedCL_commitBody.toAction.run s with | .ok s' => execSchedule (PrimArbiterFixedCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match PrimArbiterFixedCL_commitBody.toAction.run s with | .ok s' => execSchedule (PrimArbiterFixedCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant PrimArbiterFixedCL_commitBody PrimArbiterFixedCL_actionBodies PrimArbiterFixedCL_edges PrimArbiterFixedCL_edgeComplete_true h₁ h₂ s
def comp_PrimArbiterFixedCL : CorpusComp where
  name := "PrimArbiterFixedCL"
  init := PrimArbiterFixedCL_init
  step := PrimArbiterFixedCL_step
  stateNames := ["req[0].valid", "req[0].consumed", "req[0].payload", "req[1].valid", "req[1].consumed", "req[1].payload", "req[2].valid", "req[2].consumed", "req[2].payload", "req[3].valid", "req[3].consumed", "req[3].payload"]
  inputNames := ["recv_0_called", "recv_0_arg0", "recv_1_called", "recv_1_arg0", "recv_2_called", "recv_2_arg0", "recv_3_called", "recv_3_arg0", "send_site0_ok", "chosen_called", "out_data_called", "out_valid_called"]
  outputNames := ["chosen_ret", "out_data_ret.is_some", "out_data_ret.value", "out_valid_ret"]
  obligationNames := ["oob", "slot-lifecycle"]
  leaves := PrimArbiterFixedCL_leaves
  summaries := PrimArbiterFixedCL_summaries
  actions := PrimArbiterFixedCL_actions
  edges := PrimArbiterFixedCL_edges
  order := PrimArbiterFixedCL_order
  commitBody := PrimArbiterFixedCL_commitBody
  actionBodies := PrimArbiterFixedCL_actionBodies
  extSize := 28
  scheduleTabled := none

end RatchetFormalLean.Corpus
