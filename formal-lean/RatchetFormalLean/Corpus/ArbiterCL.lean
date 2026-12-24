import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## ArbiterCL: state=15 inputs=15 step=94 schedule=["testbench(ArbiterCL.recv[0])", "testbench(ArbiterCL.recv[1])", "testbench(ArbiterCL.recv[2])", "testbench(ArbiterCL.recv[3])", "ArbiterCL.arbitrate"] -/
def ArbiterCL_leaves : List Leaf := [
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
  ⟨12, "rr_ptr", .state, none⟩,
  ⟨13, "rr_ptr_next.valid", .pendingSlot, none⟩,
  ⟨14, "rr_ptr_next.value", .next, none⟩,
]
def ArbiterCL_actions : List String := ["testbench(ArbiterCL.recv[0])", "testbench(ArbiterCL.recv[1])", "testbench(ArbiterCL.recv[2])", "testbench(ArbiterCL.recv[3])", "ArbiterCL.arbitrate"]
def ArbiterCL_edges : List Edge := [(0, 4), (1, 4), (2, 4), (3, 4)]
def ArbiterCL_order : List Nat := [0, 1, 2, 3, 4]
def ArbiterCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), 0]
private def ArbiterCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def ArbiterCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x30 := (if (env[13]! != 0) then (env[14]! % 4294967296) else (env[12]! % 4294967296))
  let x31 := false
  let x32 := (if (env[1]! != 0) then false else (env[0]! != 0))
  let x33 := (if (env[1]! != 0) then false else (env[1]! != 0))
  let x34 := (if (env[4]! != 0) then false else (env[3]! != 0))
  let x35 := (if (env[4]! != 0) then false else (env[4]! != 0))
  let x36 := (if (env[7]! != 0) then false else (env[6]! != 0))
  let x37 := (if (env[7]! != 0) then false else (env[7]! != 0))
  let x38 := (if (env[10]! != 0) then false else (env[9]! != 0))
  let x39 := (if (env[10]! != 0) then false else (env[10]! != 0))
  let x40 := 0
  let x41 := (env[16]! % 18446744073709551616)
  let x42 := (if (env[15]! != 0) then true else x32)
  let x43 := (if (env[15]! != 0) then false else x33)
  let x44 := (if (env[15]! != 0) then x41 else (env[2]! % 18446744073709551616))
  let x45 := 1
  let x46 := (env[18]! % 18446744073709551616)
  let x47 := (if (env[17]! != 0) then true else x34)
  let x48 := (if (env[17]! != 0) then false else x35)
  let x49 := (if (env[17]! != 0) then x46 else (env[5]! % 18446744073709551616))
  let x50 := 2
  let x51 := (env[20]! % 18446744073709551616)
  let x52 := (if (env[19]! != 0) then true else x36)
  let x53 := (if (env[19]! != 0) then false else x37)
  let x54 := (if (env[19]! != 0) then x51 else (env[8]! % 18446744073709551616))
  let x55 := 3
  let x56 := (env[22]! % 18446744073709551616)
  let x57 := (if (env[21]! != 0) then true else x38)
  let x58 := (if (env[21]! != 0) then false else x39)
  let x59 := (if (env[21]! != 0) then x56 else (env[11]! % 18446744073709551616))
  let x60 := (if ((!(0 == 0)) && (0 == 1)) then x30 else (if (0 == 0) then 0 else 0))
  let x61 := 0
  let x62 := (if 4 = 0 then ((x60 + x61) % 18446744073709551616) else ((x60 + x61) % 18446744073709551616) % 4)
  let x63 := (if (x62 == 2) then x52 else x57)
  let x64 := (if (x62 == 1) then x47 else x63)
  let x65 := (if (x62 == 0) then x42 else x64)
  let x66 := (if (x65 && (env[23]! != 0) && (x62 == 0)) then true else x43)
  let x67 := (if (x65 && (env[23]! != 0) && (x62 == 1)) then true else x48)
  let x68 := (if (x65 && (env[23]! != 0) && (x62 == 2)) then true else x53)
  let x69 := (if (x65 && (env[23]! != 0) && (x62 == 3)) then true else x58)
  let x70 := (x65 && (env[23]! != 0))
  let x71 := (if x70 then (((if 4 = 0 then ((x62 + 1) % 18446744073709551616) else ((x62 + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else (env[14]! % 4294967296))
  let x72 := (if x70 then true else x31)
  let x73 := (!x65)
  let x74 := (if x73 then ((x61 + 1) % 4294967296) else x61)
  let x75 := (if (x73 && (x74 < 4) && x73) then (if 4 = 0 then ((x60 + x74) % 18446744073709551616) else ((x60 + x74) % 18446744073709551616) % 4) else x62)
  let x76 := (if (x75 == 2) then x52 else x57)
  let x77 := (if (x75 == 1) then x47 else x76)
  let x78 := (if (x75 == 0) then x42 else x77)
  let x79 := (if (x73 && (x74 < 4) && x73 && x78 && x73 && (env[24]! != 0) && x73 && (x75 == 0)) then true else x66)
  let x80 := (if (x73 && (x74 < 4) && x73 && x78 && x73 && (env[24]! != 0) && x73 && (x75 == 1)) then true else x67)
  let x81 := (if (x73 && (x74 < 4) && x73 && x78 && x73 && (env[24]! != 0) && x73 && (x75 == 2)) then true else x68)
  let x82 := (if (x73 && (x74 < 4) && x73 && x78 && x73 && (env[24]! != 0) && x73 && (x75 == 3)) then true else x69)
  let x83 := (x73 && (x74 < 4) && x73 && x78 && x73 && (env[24]! != 0) && x73)
  let x84 := (if x83 then (((if 4 = 0 then ((x75 + 1) % 18446744073709551616) else ((x75 + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else x71)
  let x85 := (if x83 then true else x72)
  let x86 := (x65 || (x73 && (x74 < 4) && x73 && x78 && x73))
  let x87 := (if (x73 && (x74 < 4) && (!x86)) then ((x74 + 1) % 4294967296) else x74)
  let x88 := (if ((!x86) && (x87 < 4) && (!x86)) then (if 4 = 0 then ((x60 + x87) % 18446744073709551616) else ((x60 + x87) % 18446744073709551616) % 4) else x75)
  let x89 := (if (x88 == 2) then x52 else x57)
  let x90 := (if (x88 == 1) then x47 else x89)
  let x91 := (if (x88 == 0) then x42 else x90)
  let x92 := (if ((!x86) && (x87 < 4) && (!x86) && x91 && (!x86) && (env[25]! != 0) && (!x86) && (x88 == 0)) then true else x79)
  let x93 := (if ((!x86) && (x87 < 4) && (!x86) && x91 && (!x86) && (env[25]! != 0) && (!x86) && (x88 == 1)) then true else x80)
  env |>.push x30 |>.push (if x31 then 1 else 0) |>.push (if x32 then 1 else 0) |>.push (if x33 then 1 else 0) |>.push (if x34 then 1 else 0) |>.push (if x35 then 1 else 0) |>.push (if x36 then 1 else 0) |>.push (if x37 then 1 else 0) |>.push (if x38 then 1 else 0) |>.push (if x39 then 1 else 0) |>.push x40 |>.push x41 |>.push (if x42 then 1 else 0) |>.push (if x43 then 1 else 0) |>.push x44 |>.push x45 |>.push x46 |>.push (if x47 then 1 else 0) |>.push (if x48 then 1 else 0) |>.push x49 |>.push x50 |>.push x51 |>.push (if x52 then 1 else 0) |>.push (if x53 then 1 else 0) |>.push x54 |>.push x55 |>.push x56 |>.push (if x57 then 1 else 0) |>.push (if x58 then 1 else 0) |>.push x59 |>.push x60 |>.push x61 |>.push x62 |>.push (if x63 then 1 else 0) |>.push (if x64 then 1 else 0) |>.push (if x65 then 1 else 0) |>.push (if x66 then 1 else 0) |>.push (if x67 then 1 else 0) |>.push (if x68 then 1 else 0) |>.push (if x69 then 1 else 0) |>.push (if x70 then 1 else 0) |>.push x71 |>.push (if x72 then 1 else 0) |>.push (if x73 then 1 else 0) |>.push x74 |>.push x75 |>.push (if x76 then 1 else 0) |>.push (if x77 then 1 else 0) |>.push (if x78 then 1 else 0) |>.push (if x79 then 1 else 0) |>.push (if x80 then 1 else 0) |>.push (if x81 then 1 else 0) |>.push (if x82 then 1 else 0) |>.push (if x83 then 1 else 0) |>.push x84 |>.push (if x85 then 1 else 0) |>.push (if x86 then 1 else 0) |>.push x87 |>.push x88 |>.push (if x89 then 1 else 0) |>.push (if x90 then 1 else 0) |>.push (if x91 then 1 else 0) |>.push (if x92 then 1 else 0) |>.push (if x93 then 1 else 0)
private def ArbiterCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x94 := (if ((!(env[86]! != 0)) && ((env[87]! % 4294967296) < 4) && (!(env[86]! != 0)) && (env[91]! != 0) && (!(env[86]! != 0)) && (env[25]! != 0) && (!(env[86]! != 0)) && ((env[88]! % 18446744073709551616) == 2)) then true else (env[81]! != 0))
  let x95 := (if ((!(env[86]! != 0)) && ((env[87]! % 4294967296) < 4) && (!(env[86]! != 0)) && (env[91]! != 0) && (!(env[86]! != 0)) && (env[25]! != 0) && (!(env[86]! != 0)) && ((env[88]! % 18446744073709551616) == 3)) then true else (env[82]! != 0))
  let x96 := ((!(env[86]! != 0)) && ((env[87]! % 4294967296) < 4) && (!(env[86]! != 0)) && (env[91]! != 0) && (!(env[86]! != 0)) && (env[25]! != 0) && (!(env[86]! != 0)))
  let x97 := (if x96 then (((if 4 = 0 then (((env[88]! % 18446744073709551616) + 1) % 18446744073709551616) else (((env[88]! % 18446744073709551616) + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else (env[84]! % 4294967296))
  let x98 := (if x96 then true else (env[85]! != 0))
  let x99 := ((env[86]! != 0) || ((!(env[86]! != 0)) && ((env[87]! % 4294967296) < 4) && (!(env[86]! != 0)) && (env[91]! != 0) && (!(env[86]! != 0))))
  let x100 := (if ((!(env[86]! != 0)) && ((env[87]! % 4294967296) < 4) && (!x99)) then (((env[87]! % 4294967296) + 1) % 4294967296) else (env[87]! % 4294967296))
  let x101 := (if ((!x99) && (x100 < 4) && (!x99)) then (if 4 = 0 then (((env[60]! % 18446744073709551616) + x100) % 18446744073709551616) else (((env[60]! % 18446744073709551616) + x100) % 18446744073709551616) % 4) else (env[88]! % 18446744073709551616))
  let x102 := (if (x101 == 2) then (env[52]! != 0) else (env[57]! != 0))
  let x103 := (if (x101 == 1) then (env[47]! != 0) else x102)
  let x104 := (if (x101 == 0) then (env[42]! != 0) else x103)
  let x105 := (if ((!x99) && (x100 < 4) && (!x99) && x104 && (!x99) && (env[26]! != 0) && (!x99) && (x101 == 0)) then true else (env[92]! != 0))
  let x106 := (if ((!x99) && (x100 < 4) && (!x99) && x104 && (!x99) && (env[26]! != 0) && (!x99) && (x101 == 1)) then true else (env[93]! != 0))
  let x107 := (if ((!x99) && (x100 < 4) && (!x99) && x104 && (!x99) && (env[26]! != 0) && (!x99) && (x101 == 2)) then true else x94)
  let x108 := (if ((!x99) && (x100 < 4) && (!x99) && x104 && (!x99) && (env[26]! != 0) && (!x99) && (x101 == 3)) then true else x95)
  let x109 := ((!x99) && (x100 < 4) && (!x99) && x104 && (!x99) && (env[26]! != 0) && (!x99))
  let x110 := (if x109 then (((if 4 = 0 then ((x101 + 1) % 18446744073709551616) else ((x101 + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else x97)
  let x111 := (if x109 then true else x98)
  let x112 := (x99 || ((!x99) && (x100 < 4) && (!x99) && x104 && (!x99)))
  let x113 := (if ((!x99) && (x100 < 4) && (!x112)) then ((x100 + 1) % 4294967296) else x100)
  let x114 := (if ((!x112) && (x113 < 4) && (!x112)) then (if 4 = 0 then (((env[60]! % 18446744073709551616) + x113) % 18446744073709551616) else (((env[60]! % 18446744073709551616) + x113) % 18446744073709551616) % 4) else x101)
  let x115 := (if (x114 == 2) then (env[52]! != 0) else (env[57]! != 0))
  let x116 := (if (x114 == 1) then (env[47]! != 0) else x115)
  let x117 := (if (x114 == 0) then (env[42]! != 0) else x116)
  let x118 := (if ((!x112) && (x113 < 4) && (!x112) && x117 && (!x112) && (env[27]! != 0) && (!x112) && (x114 == 0)) then true else x105)
  let x119 := (if ((!x112) && (x113 < 4) && (!x112) && x117 && (!x112) && (env[27]! != 0) && (!x112) && (x114 == 1)) then true else x106)
  let x120 := (if ((!x112) && (x113 < 4) && (!x112) && x117 && (!x112) && (env[27]! != 0) && (!x112) && (x114 == 2)) then true else x107)
  let x121 := (if ((!x112) && (x113 < 4) && (!x112) && x117 && (!x112) && (env[27]! != 0) && (!x112) && (x114 == 3)) then true else x108)
  let x122 := ((!x112) && (x113 < 4) && (!x112) && x117 && (!x112) && (env[27]! != 0) && (!x112))
  let x123 := (if x122 then (((if 4 = 0 then ((x114 + 1) % 18446744073709551616) else ((x114 + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else x110)
  let x124 := (if x122 then true else x111)
  let x125 := (x112 || ((!x112) && (x113 < 4) && (!x112) && x117 && (!x112)))
  let x126 := (if ((!x112) && (x113 < 4) && (!x125)) then ((x113 + 1) % 4294967296) else x113)
  let x127 := (if ((!x125) && (x126 < 4) && (!x125)) then (if 4 = 0 then (((env[60]! % 18446744073709551616) + x126) % 18446744073709551616) else (((env[60]! % 18446744073709551616) + x126) % 18446744073709551616) % 4) else x114)
  let x128 := (if (x127 == 2) then (env[52]! != 0) else (env[57]! != 0))
  let x129 := (if (x127 == 1) then (env[47]! != 0) else x128)
  let x130 := (if (x127 == 0) then (env[42]! != 0) else x129)
  let x131 := (if ((!x125) && (x126 < 4) && (!x125) && x130 && (!x125) && (env[28]! != 0) && (!x125) && (x127 == 0)) then true else x118)
  let x132 := (if ((!x125) && (x126 < 4) && (!x125) && x130 && (!x125) && (env[28]! != 0) && (!x125) && (x127 == 1)) then true else x119)
  let x133 := (if ((!x125) && (x126 < 4) && (!x125) && x130 && (!x125) && (env[28]! != 0) && (!x125) && (x127 == 2)) then true else x120)
  let x134 := (if ((!x125) && (x126 < 4) && (!x125) && x130 && (!x125) && (env[28]! != 0) && (!x125) && (x127 == 3)) then true else x121)
  let x135 := ((!x125) && (x126 < 4) && (!x125) && x130 && (!x125) && (env[28]! != 0) && (!x125))
  let x136 := (if x135 then (((if 4 = 0 then ((x127 + 1) % 18446744073709551616) else ((x127 + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else x123)
  let x137 := (if x135 then true else x124)
  let x138 := (x125 || ((!x125) && (x126 < 4) && (!x125) && x130 && (!x125)))
  let x139 := (if ((!x125) && (x126 < 4) && (!x138)) then ((x126 + 1) % 4294967296) else x126)
  let x140 := (if ((!x138) && (x139 < 4) && (!x138)) then (if 4 = 0 then (((env[60]! % 18446744073709551616) + x139) % 18446744073709551616) else (((env[60]! % 18446744073709551616) + x139) % 18446744073709551616) % 4) else x127)
  let x141 := (if (x140 == 2) then (env[52]! != 0) else (env[57]! != 0))
  let x142 := (if (x140 == 1) then (env[47]! != 0) else x141)
  let x143 := (if (x140 == 0) then (env[42]! != 0) else x142)
  let x144 := (if ((!x138) && (x139 < 4) && (!x138) && x143 && (!x138) && (env[29]! != 0) && (!x138) && (x140 == 0)) then true else x131)
  let x145 := (if ((!x138) && (x139 < 4) && (!x138) && x143 && (!x138) && (env[29]! != 0) && (!x138) && (x140 == 1)) then true else x132)
  let x146 := (if ((!x138) && (x139 < 4) && (!x138) && x143 && (!x138) && (env[29]! != 0) && (!x138) && (x140 == 2)) then true else x133)
  let x147 := (if ((!x138) && (x139 < 4) && (!x138) && x143 && (!x138) && (env[29]! != 0) && (!x138) && (x140 == 3)) then true else x134)
  let x148 := ((!x138) && (x139 < 4) && (!x138) && x143 && (!x138) && (env[29]! != 0) && (!x138))
  let x149 := (if x148 then (((if 4 = 0 then ((x140 + 1) % 18446744073709551616) else ((x140 + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else x136)
  let x150 := (if x148 then true else x137)
  let x151 := (x138 || ((!x138) && (x139 < 4) && (!x138) && x143 && (!x138)))
  let x152 := (if ((!x138) && (x139 < 4) && (!x151)) then ((x139 + 1) % 4294967296) else x139)
  env |>.push (if x94 then 1 else 0) |>.push (if x95 then 1 else 0) |>.push (if x96 then 1 else 0) |>.push x97 |>.push (if x98 then 1 else 0) |>.push (if x99 then 1 else 0) |>.push x100 |>.push x101 |>.push (if x102 then 1 else 0) |>.push (if x103 then 1 else 0) |>.push (if x104 then 1 else 0) |>.push (if x105 then 1 else 0) |>.push (if x106 then 1 else 0) |>.push (if x107 then 1 else 0) |>.push (if x108 then 1 else 0) |>.push (if x109 then 1 else 0) |>.push x110 |>.push (if x111 then 1 else 0) |>.push (if x112 then 1 else 0) |>.push x113 |>.push x114 |>.push (if x115 then 1 else 0) |>.push (if x116 then 1 else 0) |>.push (if x117 then 1 else 0) |>.push (if x118 then 1 else 0) |>.push (if x119 then 1 else 0) |>.push (if x120 then 1 else 0) |>.push (if x121 then 1 else 0) |>.push (if x122 then 1 else 0) |>.push x123 |>.push (if x124 then 1 else 0) |>.push (if x125 then 1 else 0) |>.push x126 |>.push x127 |>.push (if x128 then 1 else 0) |>.push (if x129 then 1 else 0) |>.push (if x130 then 1 else 0) |>.push (if x131 then 1 else 0) |>.push (if x132 then 1 else 0) |>.push (if x133 then 1 else 0) |>.push (if x134 then 1 else 0) |>.push (if x135 then 1 else 0) |>.push x136 |>.push (if x137 then 1 else 0) |>.push (if x138 then 1 else 0) |>.push x139 |>.push x140 |>.push (if x141 then 1 else 0) |>.push (if x142 then 1 else 0) |>.push (if x143 then 1 else 0) |>.push (if x144 then 1 else 0) |>.push (if x145 then 1 else 0) |>.push (if x146 then 1 else 0) |>.push (if x147 then 1 else 0) |>.push (if x148 then 1 else 0) |>.push x149 |>.push (if x150 then 1 else 0) |>.push (if x151 then 1 else 0) |>.push x152
def ArbiterCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := ArbiterCL_cse env
  let env := ArbiterCL_chunk0 env cseEnv
  let env := ArbiterCL_chunk1 env cseEnv
  let cse0 := (if ((env[127]! % 18446744073709551616) == 2) then (env[52]! != 0) else (env[57]! != 0))
  let cse1 := (if ((env[140]! % 18446744073709551616) == 2) then (env[52]! != 0) else (env[57]! != 0))
  let cse2 := (if ((env[101]! % 18446744073709551616) == 2) then (env[52]! != 0) else (env[57]! != 0))
  let cse3 := (if ((env[114]! % 18446744073709551616) == 2) then (env[52]! != 0) else (env[57]! != 0))
  let cse4 := (if ((env[88]! % 18446744073709551616) == 2) then (env[52]! != 0) else (env[57]! != 0))
  let cse5 := (if ((env[75]! % 18446744073709551616) == 2) then (env[52]! != 0) else (env[57]! != 0))
  let cse6 := (if ((env[62]! % 18446744073709551616) == 2) then (env[52]! != 0) else (env[57]! != 0))
  let cse7 := (if ((env[75]! % 18446744073709551616) == 1) then (env[47]! != 0) else cse5)
  let cse8 := (if ((env[140]! % 18446744073709551616) == 1) then (env[47]! != 0) else cse1)
  let cse9 := (if ((env[101]! % 18446744073709551616) == 1) then (env[47]! != 0) else cse2)
  let cse10 := (if ((env[127]! % 18446744073709551616) == 1) then (env[47]! != 0) else cse0)
  let cse11 := (if ((env[62]! % 18446744073709551616) == 1) then (env[47]! != 0) else cse6)
  let cse12 := (if ((env[88]! % 18446744073709551616) == 1) then (env[47]! != 0) else cse4)
  let cse13 := (if ((env[114]! % 18446744073709551616) == 1) then (env[47]! != 0) else cse3)
  let cse14 := (if ((env[114]! % 18446744073709551616) == 0) then (env[42]! != 0) else cse13)
  let cse15 := (if ((env[140]! % 18446744073709551616) == 0) then (env[42]! != 0) else cse8)
  let cse16 := (if ((env[88]! % 18446744073709551616) == 0) then (env[42]! != 0) else cse12)
  let cse17 := (if ((env[127]! % 18446744073709551616) == 0) then (env[42]! != 0) else cse10)
  let cse18 := (if ((env[62]! % 18446744073709551616) == 0) then (env[42]! != 0) else cse11)
  let cse19 := (if ((env[101]! % 18446744073709551616) == 0) then (env[42]! != 0) else cse9)
  let cse20 := (if ((env[75]! % 18446744073709551616) == 0) then (env[42]! != 0) else cse7)
  let cse21 := (!cse17)
  let cse22 := (!cse15)
  let cse23 := (!cse14)
  let cse24 := (!cse20)
  let cse25 := (!cse16)
  let cse26 := (!cse18)
  let cse27 := (!cse19)
  ([(if (env[42]! != 0) then 1 else 0), (if (env[144]! != 0) then 1 else 0), (env[44]! % 18446744073709551616), (if (env[47]! != 0) then 1 else 0), (if (env[145]! != 0) then 1 else 0), (env[49]! % 18446744073709551616), (if (env[52]! != 0) then 1 else 0), (if (env[146]! != 0) then 1 else 0), (env[54]! % 18446744073709551616), (if (env[57]! != 0) then 1 else 0), (if (env[147]! != 0) then 1 else 0), (env[59]! % 18446744073709551616), (env[30]! % 4294967296), (if (env[150]! != 0) then 1 else 0), (env[149]! % 4294967296)], [], [(if ((4 == 0) || (cse18 && (env[23]! != 0) && (4 == 0)) || (cse26 && ((env[74]! % 4294967296) < 4) && cse26 && (4 == 0)) || (cse26 && ((env[74]! % 4294967296) < 4) && cse26 && cse20 && cse26 && (env[24]! != 0) && cse26 && (4 == 0)) || ((!(env[86]! != 0)) && ((env[87]! % 4294967296) < 4) && (!(env[86]! != 0)) && (4 == 0)) || ((!(env[86]! != 0)) && ((env[87]! % 4294967296) < 4) && (!(env[86]! != 0)) && cse16 && (!(env[86]! != 0)) && (env[25]! != 0) && (!(env[86]! != 0)) && (4 == 0)) || ((!(env[99]! != 0)) && ((env[100]! % 4294967296) < 4) && (!(env[99]! != 0)) && (4 == 0)) || ((!(env[99]! != 0)) && ((env[100]! % 4294967296) < 4) && (!(env[99]! != 0)) && cse19 && (!(env[99]! != 0)) && (env[26]! != 0) && (!(env[99]! != 0)) && (4 == 0)) || ((!(env[112]! != 0)) && ((env[113]! % 4294967296) < 4) && (!(env[112]! != 0)) && (4 == 0)) || ((!(env[112]! != 0)) && ((env[113]! % 4294967296) < 4) && (!(env[112]! != 0)) && cse14 && (!(env[112]! != 0)) && (env[27]! != 0) && (!(env[112]! != 0)) && (4 == 0)) || ((!(env[125]! != 0)) && ((env[126]! % 4294967296) < 4) && (!(env[125]! != 0)) && (4 == 0)) || ((!(env[125]! != 0)) && ((env[126]! % 4294967296) < 4) && (!(env[125]! != 0)) && cse17 && (!(env[125]! != 0)) && (env[28]! != 0) && (!(env[125]! != 0)) && (4 == 0)) || ((!(env[138]! != 0)) && ((env[139]! % 4294967296) < 4) && (!(env[138]! != 0)) && (4 == 0)) || ((!(env[138]! != 0)) && ((env[139]! % 4294967296) < 4) && (!(env[138]! != 0)) && cse15 && (!(env[138]! != 0)) && (env[29]! != 0) && (!(env[138]! != 0)) && (4 == 0))) then 1 else 0), (if (((env[15]! != 0) && (0 >= 4)) || ((env[17]! != 0) && (1 >= 4)) || ((env[19]! != 0) && (2 >= 4)) || ((env[21]! != 0) && (3 >= 4)) || ((env[62]! % 18446744073709551616) >= 4) || (cse18 && ((env[62]! % 18446744073709551616) >= 4)) || (cse18 && (env[23]! != 0) && ((env[62]! % 18446744073709551616) >= 4)) || (cse26 && ((env[74]! % 4294967296) < 4) && cse26 && ((env[75]! % 18446744073709551616) >= 4)) || (cse26 && ((env[74]! % 4294967296) < 4) && cse26 && cse20 && cse26 && ((env[75]! % 18446744073709551616) >= 4)) || (cse26 && ((env[74]! % 4294967296) < 4) && cse26 && cse20 && cse26 && (env[24]! != 0) && cse26 && ((env[75]! % 18446744073709551616) >= 4)) || ((!(env[86]! != 0)) && ((env[87]! % 4294967296) < 4) && (!(env[86]! != 0)) && ((env[88]! % 18446744073709551616) >= 4)) || ((!(env[86]! != 0)) && ((env[87]! % 4294967296) < 4) && (!(env[86]! != 0)) && cse16 && (!(env[86]! != 0)) && ((env[88]! % 18446744073709551616) >= 4)) || ((!(env[86]! != 0)) && ((env[87]! % 4294967296) < 4) && (!(env[86]! != 0)) && cse16 && (!(env[86]! != 0)) && (env[25]! != 0) && (!(env[86]! != 0)) && ((env[88]! % 18446744073709551616) >= 4)) || ((!(env[99]! != 0)) && ((env[100]! % 4294967296) < 4) && (!(env[99]! != 0)) && ((env[101]! % 18446744073709551616) >= 4)) || ((!(env[99]! != 0)) && ((env[100]! % 4294967296) < 4) && (!(env[99]! != 0)) && cse19 && (!(env[99]! != 0)) && ((env[101]! % 18446744073709551616) >= 4)) || ((!(env[99]! != 0)) && ((env[100]! % 4294967296) < 4) && (!(env[99]! != 0)) && cse19 && (!(env[99]! != 0)) && (env[26]! != 0) && (!(env[99]! != 0)) && ((env[101]! % 18446744073709551616) >= 4)) || ((!(env[112]! != 0)) && ((env[113]! % 4294967296) < 4) && (!(env[112]! != 0)) && ((env[114]! % 18446744073709551616) >= 4)) || ((!(env[112]! != 0)) && ((env[113]! % 4294967296) < 4) && (!(env[112]! != 0)) && cse14 && (!(env[112]! != 0)) && ((env[114]! % 18446744073709551616) >= 4)) || ((!(env[112]! != 0)) && ((env[113]! % 4294967296) < 4) && (!(env[112]! != 0)) && cse14 && (!(env[112]! != 0)) && (env[27]! != 0) && (!(env[112]! != 0)) && ((env[114]! % 18446744073709551616) >= 4)) || ((!(env[125]! != 0)) && ((env[126]! % 4294967296) < 4) && (!(env[125]! != 0)) && ((env[127]! % 18446744073709551616) >= 4)) || ((!(env[125]! != 0)) && ((env[126]! % 4294967296) < 4) && (!(env[125]! != 0)) && cse17 && (!(env[125]! != 0)) && ((env[127]! % 18446744073709551616) >= 4)) || ((!(env[125]! != 0)) && ((env[126]! % 4294967296) < 4) && (!(env[125]! != 0)) && cse17 && (!(env[125]! != 0)) && (env[28]! != 0) && (!(env[125]! != 0)) && ((env[127]! % 18446744073709551616) >= 4)) || ((!(env[138]! != 0)) && ((env[139]! % 4294967296) < 4) && (!(env[138]! != 0)) && ((env[140]! % 18446744073709551616) >= 4)) || ((!(env[138]! != 0)) && ((env[139]! % 4294967296) < 4) && (!(env[138]! != 0)) && cse15 && (!(env[138]! != 0)) && ((env[140]! % 18446744073709551616) >= 4)) || ((!(env[138]! != 0)) && ((env[139]! % 4294967296) < 4) && (!(env[138]! != 0)) && cse15 && (!(env[138]! != 0)) && (env[29]! != 0) && (!(env[138]! != 0)) && ((env[140]! % 18446744073709551616) >= 4))) then 1 else 0), (if (((((env[60]! % 18446744073709551616) + (env[61]! % 4294967296)) % 18446744073709551616) < (env[60]! % 18446744073709551616)) || (cse18 && (env[23]! != 0) && ((((env[62]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[62]! % 18446744073709551616))) || (cse26 && ((((env[61]! % 4294967296) + 1) % 4294967296) < (env[61]! % 4294967296))) || (cse26 && ((env[74]! % 4294967296) < 4) && cse26 && ((((env[60]! % 18446744073709551616) + (env[74]! % 4294967296)) % 18446744073709551616) < (env[60]! % 18446744073709551616))) || (cse26 && ((env[74]! % 4294967296) < 4) && cse26 && cse20 && cse26 && (env[24]! != 0) && cse26 && ((((env[75]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[75]! % 18446744073709551616))) || (cse26 && ((env[74]! % 4294967296) < 4) && (!(env[86]! != 0)) && ((((env[74]! % 4294967296) + 1) % 4294967296) < (env[74]! % 4294967296))) || ((!(env[86]! != 0)) && ((env[87]! % 4294967296) < 4) && (!(env[86]! != 0)) && ((((env[60]! % 18446744073709551616) + (env[87]! % 4294967296)) % 18446744073709551616) < (env[60]! % 18446744073709551616))) || ((!(env[86]! != 0)) && ((env[87]! % 4294967296) < 4) && (!(env[86]! != 0)) && cse16 && (!(env[86]! != 0)) && (env[25]! != 0) && (!(env[86]! != 0)) && ((((env[88]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[88]! % 18446744073709551616))) || ((!(env[86]! != 0)) && ((env[87]! % 4294967296) < 4) && (!(env[99]! != 0)) && ((((env[87]! % 4294967296) + 1) % 4294967296) < (env[87]! % 4294967296))) || ((!(env[99]! != 0)) && ((env[100]! % 4294967296) < 4) && (!(env[99]! != 0)) && ((((env[60]! % 18446744073709551616) + (env[100]! % 4294967296)) % 18446744073709551616) < (env[60]! % 18446744073709551616))) || ((!(env[99]! != 0)) && ((env[100]! % 4294967296) < 4) && (!(env[99]! != 0)) && cse19 && (!(env[99]! != 0)) && (env[26]! != 0) && (!(env[99]! != 0)) && ((((env[101]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[101]! % 18446744073709551616))) || ((!(env[99]! != 0)) && ((env[100]! % 4294967296) < 4) && (!(env[112]! != 0)) && ((((env[100]! % 4294967296) + 1) % 4294967296) < (env[100]! % 4294967296))) || ((!(env[112]! != 0)) && ((env[113]! % 4294967296) < 4) && (!(env[112]! != 0)) && ((((env[60]! % 18446744073709551616) + (env[113]! % 4294967296)) % 18446744073709551616) < (env[60]! % 18446744073709551616))) || ((!(env[112]! != 0)) && ((env[113]! % 4294967296) < 4) && (!(env[112]! != 0)) && cse14 && (!(env[112]! != 0)) && (env[27]! != 0) && (!(env[112]! != 0)) && ((((env[114]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[114]! % 18446744073709551616))) || ((!(env[112]! != 0)) && ((env[113]! % 4294967296) < 4) && (!(env[125]! != 0)) && ((((env[113]! % 4294967296) + 1) % 4294967296) < (env[113]! % 4294967296))) || ((!(env[125]! != 0)) && ((env[126]! % 4294967296) < 4) && (!(env[125]! != 0)) && ((((env[60]! % 18446744073709551616) + (env[126]! % 4294967296)) % 18446744073709551616) < (env[60]! % 18446744073709551616))) || ((!(env[125]! != 0)) && ((env[126]! % 4294967296) < 4) && (!(env[125]! != 0)) && cse17 && (!(env[125]! != 0)) && (env[28]! != 0) && (!(env[125]! != 0)) && ((((env[127]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[127]! % 18446744073709551616))) || ((!(env[125]! != 0)) && ((env[126]! % 4294967296) < 4) && (!(env[138]! != 0)) && ((((env[126]! % 4294967296) + 1) % 4294967296) < (env[126]! % 4294967296))) || ((!(env[138]! != 0)) && ((env[139]! % 4294967296) < 4) && (!(env[138]! != 0)) && ((((env[60]! % 18446744073709551616) + (env[139]! % 4294967296)) % 18446744073709551616) < (env[60]! % 18446744073709551616))) || ((!(env[138]! != 0)) && ((env[139]! % 4294967296) < 4) && (!(env[138]! != 0)) && cse15 && (!(env[138]! != 0)) && (env[29]! != 0) && (!(env[138]! != 0)) && ((((env[140]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[140]! % 18446744073709551616))) || ((!(env[138]! != 0)) && ((env[139]! % 4294967296) < 4) && (!(env[151]! != 0)) && ((((env[139]! % 4294967296) + 1) % 4294967296) < (env[139]! % 4294967296)))) then 1 else 0), (if (((env[15]! != 0) && (env[32]! != 0) && (!(env[33]! != 0))) || ((env[17]! != 0) && (env[34]! != 0) && (!(env[35]! != 0))) || ((env[19]! != 0) && (env[36]! != 0) && (!(env[37]! != 0))) || ((env[21]! != 0) && (env[38]! != 0) && (!(env[39]! != 0))) || (cse18 && cse26) || (cse18 && (env[23]! != 0) && (cse26 || (if ((env[62]! % 18446744073709551616) == 0) then (env[43]! != 0) else (if ((env[62]! % 18446744073709551616) == 1) then (env[48]! != 0) else (if ((env[62]! % 18446744073709551616) == 2) then (env[53]! != 0) else (env[58]! != 0)))))) || (cse26 && ((env[74]! % 4294967296) < 4) && cse26 && cse20 && cse26 && cse24) || (cse26 && ((env[74]! % 4294967296) < 4) && cse26 && cse20 && cse26 && (env[24]! != 0) && cse26 && (cse24 || (if ((env[75]! % 18446744073709551616) == 0) then (env[66]! != 0) else (if ((env[75]! % 18446744073709551616) == 1) then (env[67]! != 0) else (if ((env[75]! % 18446744073709551616) == 2) then (env[68]! != 0) else (env[69]! != 0)))))) || ((!(env[86]! != 0)) && ((env[87]! % 4294967296) < 4) && (!(env[86]! != 0)) && cse16 && (!(env[86]! != 0)) && cse25) || ((!(env[86]! != 0)) && ((env[87]! % 4294967296) < 4) && (!(env[86]! != 0)) && cse16 && (!(env[86]! != 0)) && (env[25]! != 0) && (!(env[86]! != 0)) && (cse25 || (if ((env[88]! % 18446744073709551616) == 0) then (env[79]! != 0) else (if ((env[88]! % 18446744073709551616) == 1) then (env[80]! != 0) else (if ((env[88]! % 18446744073709551616) == 2) then (env[81]! != 0) else (env[82]! != 0)))))) || ((!(env[99]! != 0)) && ((env[100]! % 4294967296) < 4) && (!(env[99]! != 0)) && cse19 && (!(env[99]! != 0)) && cse27) || ((!(env[99]! != 0)) && ((env[100]! % 4294967296) < 4) && (!(env[99]! != 0)) && cse19 && (!(env[99]! != 0)) && (env[26]! != 0) && (!(env[99]! != 0)) && (cse27 || (if ((env[101]! % 18446744073709551616) == 0) then (env[92]! != 0) else (if ((env[101]! % 18446744073709551616) == 1) then (env[93]! != 0) else (if ((env[101]! % 18446744073709551616) == 2) then (env[94]! != 0) else (env[95]! != 0)))))) || ((!(env[112]! != 0)) && ((env[113]! % 4294967296) < 4) && (!(env[112]! != 0)) && cse14 && (!(env[112]! != 0)) && cse23) || ((!(env[112]! != 0)) && ((env[113]! % 4294967296) < 4) && (!(env[112]! != 0)) && cse14 && (!(env[112]! != 0)) && (env[27]! != 0) && (!(env[112]! != 0)) && (cse23 || (if ((env[114]! % 18446744073709551616) == 0) then (env[105]! != 0) else (if ((env[114]! % 18446744073709551616) == 1) then (env[106]! != 0) else (if ((env[114]! % 18446744073709551616) == 2) then (env[107]! != 0) else (env[108]! != 0)))))) || ((!(env[125]! != 0)) && ((env[126]! % 4294967296) < 4) && (!(env[125]! != 0)) && cse17 && (!(env[125]! != 0)) && cse21) || ((!(env[125]! != 0)) && ((env[126]! % 4294967296) < 4) && (!(env[125]! != 0)) && cse17 && (!(env[125]! != 0)) && (env[28]! != 0) && (!(env[125]! != 0)) && (cse21 || (if ((env[127]! % 18446744073709551616) == 0) then (env[118]! != 0) else (if ((env[127]! % 18446744073709551616) == 1) then (env[119]! != 0) else (if ((env[127]! % 18446744073709551616) == 2) then (env[120]! != 0) else (env[121]! != 0)))))) || ((!(env[138]! != 0)) && ((env[139]! % 4294967296) < 4) && (!(env[138]! != 0)) && cse15 && (!(env[138]! != 0)) && cse22) || ((!(env[138]! != 0)) && ((env[139]! % 4294967296) < 4) && (!(env[138]! != 0)) && cse15 && (!(env[138]! != 0)) && (env[29]! != 0) && (!(env[138]! != 0)) && (cse22 || (if ((env[140]! % 18446744073709551616) == 0) then (env[131]! != 0) else (if ((env[140]! % 18446744073709551616) == 1) then (env[132]! != 0) else (if ((env[140]! % 18446744073709551616) == 2) then (env[133]! != 0) else (env[134]! != 0))))))) then 1 else 0)], (((!(env[15]! != 0)) || (!(env[32]! != 0)) || (env[33]! != 0)) && ((!(env[17]! != 0)) || (!(env[34]! != 0)) || (env[35]! != 0)) && ((!(env[19]! != 0)) || (!(env[36]! != 0)) || (env[37]! != 0)) && ((!(env[21]! != 0)) || (!(env[38]! != 0)) || (env[39]! != 0))))
private def ArbiterCL_body4_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x60 := (if ((!(0 == 0)) && (0 == 1)) then (reads[8]! % 4294967296) else (if (0 == 0) then 0 else 0))
  let x61 := 0
  let x62 := (if 4 = 0 then ((x60 + x61) % 18446744073709551616) else ((x60 + x61) % 18446744073709551616) % 4)
  let x63 := (if (x62 == 2) then (reads[4]! != 0) else (reads[6]! != 0))
  let x64 := (if (x62 == 1) then (reads[2]! != 0) else x63)
  let x65 := (if (x62 == 0) then (reads[0]! != 0) else x64)
  let x66 := (if (x65 && (reads[11]! != 0) && (x62 == 0)) then true else (reads[1]! != 0))
  let x67 := (if (x65 && (reads[11]! != 0) && (x62 == 1)) then true else (reads[3]! != 0))
  let x68 := (if (x65 && (reads[11]! != 0) && (x62 == 2)) then true else (reads[5]! != 0))
  let x69 := (if (x65 && (reads[11]! != 0) && (x62 == 3)) then true else (reads[7]! != 0))
  let x70 := (x65 && (reads[11]! != 0))
  let x71 := (if x70 then (((if 4 = 0 then ((x62 + 1) % 18446744073709551616) else ((x62 + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else (reads[10]! % 4294967296))
  let x72 := (if x70 then true else (reads[9]! != 0))
  let x73 := (!x65)
  let x74 := (if x73 then ((x61 + 1) % 4294967296) else x61)
  let x75 := (if (x73 && (x74 < 4) && x73) then (if 4 = 0 then ((x60 + x74) % 18446744073709551616) else ((x60 + x74) % 18446744073709551616) % 4) else x62)
  let x76 := (if (x75 == 2) then (reads[4]! != 0) else (reads[6]! != 0))
  let x77 := (if (x75 == 1) then (reads[2]! != 0) else x76)
  let x78 := (if (x75 == 0) then (reads[0]! != 0) else x77)
  let x79 := (if (x73 && (x74 < 4) && x73 && x78 && x73 && (reads[12]! != 0) && x73 && (x75 == 0)) then true else x66)
  let x80 := (if (x73 && (x74 < 4) && x73 && x78 && x73 && (reads[12]! != 0) && x73 && (x75 == 1)) then true else x67)
  let x81 := (if (x73 && (x74 < 4) && x73 && x78 && x73 && (reads[12]! != 0) && x73 && (x75 == 2)) then true else x68)
  let x82 := (if (x73 && (x74 < 4) && x73 && x78 && x73 && (reads[12]! != 0) && x73 && (x75 == 3)) then true else x69)
  let x83 := (x73 && (x74 < 4) && x73 && x78 && x73 && (reads[12]! != 0) && x73)
  let x84 := (if x83 then (((if 4 = 0 then ((x75 + 1) % 18446744073709551616) else ((x75 + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else x71)
  let x85 := (if x83 then true else x72)
  let x86 := (x65 || (x73 && (x74 < 4) && x73 && x78 && x73))
  let x87 := (if (x73 && (x74 < 4) && (!x86)) then ((x74 + 1) % 4294967296) else x74)
  let x88 := (if ((!x86) && (x87 < 4) && (!x86)) then (if 4 = 0 then ((x60 + x87) % 18446744073709551616) else ((x60 + x87) % 18446744073709551616) % 4) else x75)
  let x89 := (if (x88 == 2) then (reads[4]! != 0) else (reads[6]! != 0))
  let x90 := (if (x88 == 1) then (reads[2]! != 0) else x89)
  let x91 := (if (x88 == 0) then (reads[0]! != 0) else x90)
  let x92 := (if ((!x86) && (x87 < 4) && (!x86) && x91 && (!x86) && (reads[13]! != 0) && (!x86) && (x88 == 0)) then true else x79)
  let x93 := (if ((!x86) && (x87 < 4) && (!x86) && x91 && (!x86) && (reads[13]! != 0) && (!x86) && (x88 == 1)) then true else x80)
  let x94 := (if ((!x86) && (x87 < 4) && (!x86) && x91 && (!x86) && (reads[13]! != 0) && (!x86) && (x88 == 2)) then true else x81)
  let x95 := (if ((!x86) && (x87 < 4) && (!x86) && x91 && (!x86) && (reads[13]! != 0) && (!x86) && (x88 == 3)) then true else x82)
  let x96 := ((!x86) && (x87 < 4) && (!x86) && x91 && (!x86) && (reads[13]! != 0) && (!x86))
  let x97 := (if x96 then (((if 4 = 0 then ((x88 + 1) % 18446744073709551616) else ((x88 + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else x84)
  let x98 := (if x96 then true else x85)
  let x99 := (x86 || ((!x86) && (x87 < 4) && (!x86) && x91 && (!x86)))
  let x100 := (if ((!x86) && (x87 < 4) && (!x99)) then ((x87 + 1) % 4294967296) else x87)
  let x101 := (if ((!x99) && (x100 < 4) && (!x99)) then (if 4 = 0 then ((x60 + x100) % 18446744073709551616) else ((x60 + x100) % 18446744073709551616) % 4) else x88)
  let x102 := (if (x101 == 2) then (reads[4]! != 0) else (reads[6]! != 0))
  let x103 := (if (x101 == 1) then (reads[2]! != 0) else x102)
  let x104 := (if (x101 == 0) then (reads[0]! != 0) else x103)
  let x105 := (if ((!x99) && (x100 < 4) && (!x99) && x104 && (!x99) && (reads[14]! != 0) && (!x99) && (x101 == 0)) then true else x92)
  let x106 := (if ((!x99) && (x100 < 4) && (!x99) && x104 && (!x99) && (reads[14]! != 0) && (!x99) && (x101 == 1)) then true else x93)
  let x107 := (if ((!x99) && (x100 < 4) && (!x99) && x104 && (!x99) && (reads[14]! != 0) && (!x99) && (x101 == 2)) then true else x94)
  env |>.push x60 |>.push x61 |>.push x62 |>.push (if x63 then 1 else 0) |>.push (if x64 then 1 else 0) |>.push (if x65 then 1 else 0) |>.push (if x66 then 1 else 0) |>.push (if x67 then 1 else 0) |>.push (if x68 then 1 else 0) |>.push (if x69 then 1 else 0) |>.push (if x70 then 1 else 0) |>.push x71 |>.push (if x72 then 1 else 0) |>.push (if x73 then 1 else 0) |>.push x74 |>.push x75 |>.push (if x76 then 1 else 0) |>.push (if x77 then 1 else 0) |>.push (if x78 then 1 else 0) |>.push (if x79 then 1 else 0) |>.push (if x80 then 1 else 0) |>.push (if x81 then 1 else 0) |>.push (if x82 then 1 else 0) |>.push (if x83 then 1 else 0) |>.push x84 |>.push (if x85 then 1 else 0) |>.push (if x86 then 1 else 0) |>.push x87 |>.push x88 |>.push (if x89 then 1 else 0) |>.push (if x90 then 1 else 0) |>.push (if x91 then 1 else 0) |>.push (if x92 then 1 else 0) |>.push (if x93 then 1 else 0) |>.push (if x94 then 1 else 0) |>.push (if x95 then 1 else 0) |>.push (if x96 then 1 else 0) |>.push x97 |>.push (if x98 then 1 else 0) |>.push (if x99 then 1 else 0) |>.push x100 |>.push x101 |>.push (if x102 then 1 else 0) |>.push (if x103 then 1 else 0) |>.push (if x104 then 1 else 0) |>.push (if x105 then 1 else 0) |>.push (if x106 then 1 else 0) |>.push (if x107 then 1 else 0)
private def ArbiterCL_body4_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x108 := (if ((!(env[39]! != 0)) && ((env[40]! % 4294967296) < 4) && (!(env[39]! != 0)) && (env[44]! != 0) && (!(env[39]! != 0)) && (reads[14]! != 0) && (!(env[39]! != 0)) && ((env[41]! % 18446744073709551616) == 3)) then true else (env[35]! != 0))
  let x109 := ((!(env[39]! != 0)) && ((env[40]! % 4294967296) < 4) && (!(env[39]! != 0)) && (env[44]! != 0) && (!(env[39]! != 0)) && (reads[14]! != 0) && (!(env[39]! != 0)))
  let x110 := (if x109 then (((if 4 = 0 then (((env[41]! % 18446744073709551616) + 1) % 18446744073709551616) else (((env[41]! % 18446744073709551616) + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else (env[37]! % 4294967296))
  let x111 := (if x109 then true else (env[38]! != 0))
  let x112 := ((env[39]! != 0) || ((!(env[39]! != 0)) && ((env[40]! % 4294967296) < 4) && (!(env[39]! != 0)) && (env[44]! != 0) && (!(env[39]! != 0))))
  let x113 := (if ((!(env[39]! != 0)) && ((env[40]! % 4294967296) < 4) && (!x112)) then (((env[40]! % 4294967296) + 1) % 4294967296) else (env[40]! % 4294967296))
  let x114 := (if ((!x112) && (x113 < 4) && (!x112)) then (if 4 = 0 then (((env[0]! % 18446744073709551616) + x113) % 18446744073709551616) else (((env[0]! % 18446744073709551616) + x113) % 18446744073709551616) % 4) else (env[41]! % 18446744073709551616))
  let x115 := (if (x114 == 2) then (reads[4]! != 0) else (reads[6]! != 0))
  let x116 := (if (x114 == 1) then (reads[2]! != 0) else x115)
  let x117 := (if (x114 == 0) then (reads[0]! != 0) else x116)
  let x118 := (if ((!x112) && (x113 < 4) && (!x112) && x117 && (!x112) && (reads[15]! != 0) && (!x112) && (x114 == 0)) then true else (env[45]! != 0))
  let x119 := (if ((!x112) && (x113 < 4) && (!x112) && x117 && (!x112) && (reads[15]! != 0) && (!x112) && (x114 == 1)) then true else (env[46]! != 0))
  let x120 := (if ((!x112) && (x113 < 4) && (!x112) && x117 && (!x112) && (reads[15]! != 0) && (!x112) && (x114 == 2)) then true else (env[47]! != 0))
  let x121 := (if ((!x112) && (x113 < 4) && (!x112) && x117 && (!x112) && (reads[15]! != 0) && (!x112) && (x114 == 3)) then true else x108)
  let x122 := ((!x112) && (x113 < 4) && (!x112) && x117 && (!x112) && (reads[15]! != 0) && (!x112))
  let x123 := (if x122 then (((if 4 = 0 then ((x114 + 1) % 18446744073709551616) else ((x114 + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else x110)
  let x124 := (if x122 then true else x111)
  let x125 := (x112 || ((!x112) && (x113 < 4) && (!x112) && x117 && (!x112)))
  let x126 := (if ((!x112) && (x113 < 4) && (!x125)) then ((x113 + 1) % 4294967296) else x113)
  let x127 := (if ((!x125) && (x126 < 4) && (!x125)) then (if 4 = 0 then (((env[0]! % 18446744073709551616) + x126) % 18446744073709551616) else (((env[0]! % 18446744073709551616) + x126) % 18446744073709551616) % 4) else x114)
  let x128 := (if (x127 == 2) then (reads[4]! != 0) else (reads[6]! != 0))
  let x129 := (if (x127 == 1) then (reads[2]! != 0) else x128)
  let x130 := (if (x127 == 0) then (reads[0]! != 0) else x129)
  let x131 := (if ((!x125) && (x126 < 4) && (!x125) && x130 && (!x125) && (reads[16]! != 0) && (!x125) && (x127 == 0)) then true else x118)
  let x132 := (if ((!x125) && (x126 < 4) && (!x125) && x130 && (!x125) && (reads[16]! != 0) && (!x125) && (x127 == 1)) then true else x119)
  let x133 := (if ((!x125) && (x126 < 4) && (!x125) && x130 && (!x125) && (reads[16]! != 0) && (!x125) && (x127 == 2)) then true else x120)
  let x134 := (if ((!x125) && (x126 < 4) && (!x125) && x130 && (!x125) && (reads[16]! != 0) && (!x125) && (x127 == 3)) then true else x121)
  let x135 := ((!x125) && (x126 < 4) && (!x125) && x130 && (!x125) && (reads[16]! != 0) && (!x125))
  let x136 := (if x135 then (((if 4 = 0 then ((x127 + 1) % 18446744073709551616) else ((x127 + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else x123)
  let x137 := (if x135 then true else x124)
  let x138 := (x125 || ((!x125) && (x126 < 4) && (!x125) && x130 && (!x125)))
  let x139 := (if ((!x125) && (x126 < 4) && (!x138)) then ((x126 + 1) % 4294967296) else x126)
  let x140 := (if ((!x138) && (x139 < 4) && (!x138)) then (if 4 = 0 then (((env[0]! % 18446744073709551616) + x139) % 18446744073709551616) else (((env[0]! % 18446744073709551616) + x139) % 18446744073709551616) % 4) else x127)
  let x141 := (if (x140 == 2) then (reads[4]! != 0) else (reads[6]! != 0))
  let x142 := (if (x140 == 1) then (reads[2]! != 0) else x141)
  let x143 := (if (x140 == 0) then (reads[0]! != 0) else x142)
  let x144 := (if ((!x138) && (x139 < 4) && (!x138) && x143 && (!x138) && (reads[17]! != 0) && (!x138) && (x140 == 0)) then true else x131)
  let x145 := (if ((!x138) && (x139 < 4) && (!x138) && x143 && (!x138) && (reads[17]! != 0) && (!x138) && (x140 == 1)) then true else x132)
  let x146 := (if ((!x138) && (x139 < 4) && (!x138) && x143 && (!x138) && (reads[17]! != 0) && (!x138) && (x140 == 2)) then true else x133)
  let x147 := (if ((!x138) && (x139 < 4) && (!x138) && x143 && (!x138) && (reads[17]! != 0) && (!x138) && (x140 == 3)) then true else x134)
  let x148 := ((!x138) && (x139 < 4) && (!x138) && x143 && (!x138) && (reads[17]! != 0) && (!x138))
  let x149 := (if x148 then (((if 4 = 0 then ((x140 + 1) % 18446744073709551616) else ((x140 + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else x136)
  let x150 := (if x148 then true else x137)
  env |>.push (if x108 then 1 else 0) |>.push (if x109 then 1 else 0) |>.push x110 |>.push (if x111 then 1 else 0) |>.push (if x112 then 1 else 0) |>.push x113 |>.push x114 |>.push (if x115 then 1 else 0) |>.push (if x116 then 1 else 0) |>.push (if x117 then 1 else 0) |>.push (if x118 then 1 else 0) |>.push (if x119 then 1 else 0) |>.push (if x120 then 1 else 0) |>.push (if x121 then 1 else 0) |>.push (if x122 then 1 else 0) |>.push x123 |>.push (if x124 then 1 else 0) |>.push (if x125 then 1 else 0) |>.push x126 |>.push x127 |>.push (if x128 then 1 else 0) |>.push (if x129 then 1 else 0) |>.push (if x130 then 1 else 0) |>.push (if x131 then 1 else 0) |>.push (if x132 then 1 else 0) |>.push (if x133 then 1 else 0) |>.push (if x134 then 1 else 0) |>.push (if x135 then 1 else 0) |>.push x136 |>.push (if x137 then 1 else 0) |>.push (if x138 then 1 else 0) |>.push x139 |>.push x140 |>.push (if x141 then 1 else 0) |>.push (if x142 then 1 else 0) |>.push (if x143 then 1 else 0) |>.push (if x144 then 1 else 0) |>.push (if x145 then 1 else 0) |>.push (if x146 then 1 else 0) |>.push (if x147 then 1 else 0) |>.push (if x148 then 1 else 0) |>.push x149 |>.push (if x150 then 1 else 0)
def ArbiterCL_commitBody : ActionBody where
  name := "ArbiterCL.commit"
  reads := [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 14]
  writes := [0, 1, 3, 4, 6, 7, 9, 10, 12, 13]
  runReads := (fun reads =>
    let x30 := (if (reads[9]! != 0) then (reads[10]! % 4294967296) else (reads[8]! % 4294967296))
    let x31 := false
    let x32 := (if (reads[1]! != 0) then false else (reads[0]! != 0))
    let x33 := (if (reads[1]! != 0) then false else (reads[1]! != 0))
    let x34 := (if (reads[3]! != 0) then false else (reads[2]! != 0))
    let x35 := (if (reads[3]! != 0) then false else (reads[3]! != 0))
    let x36 := (if (reads[5]! != 0) then false else (reads[4]! != 0))
    let x37 := (if (reads[5]! != 0) then false else (reads[5]! != 0))
    let x38 := (if (reads[7]! != 0) then false else (reads[6]! != 0))
    let x39 := (if (reads[7]! != 0) then false else (reads[7]! != 0))
    [(if x32 then 1 else 0), (if x33 then 1 else 0), (if x34 then 1 else 0), (if x35 then 1 else 0), (if x36 then 1 else 0), (if x37 then 1 else 0), (if x38 then 1 else 0), (if x39 then 1 else 0), x30, (if x31 then 1 else 0)])
def ArbiterCL_actionBodies : List ActionBody := [
  { name := "testbench(ArbiterCL.recv[0])",
    reads := [0, 1, 2, 15, 16],
    writes := [0, 1, 2],
    runReads := (fun reads =>
    let x41 := (reads[4]! % 18446744073709551616)
    let x42 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x43 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x44 := (if (reads[3]! != 0) then x41 else (reads[2]! % 18446744073709551616))
    [(if x42 then 1 else 0), (if x43 then 1 else 0), x44]) },
  { name := "testbench(ArbiterCL.recv[1])",
    reads := [3, 4, 5, 17, 18],
    writes := [3, 4, 5],
    runReads := (fun reads =>
    let x46 := (reads[4]! % 18446744073709551616)
    let x47 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x48 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x49 := (if (reads[3]! != 0) then x46 else (reads[2]! % 18446744073709551616))
    [(if x47 then 1 else 0), (if x48 then 1 else 0), x49]) },
  { name := "testbench(ArbiterCL.recv[2])",
    reads := [6, 7, 8, 19, 20],
    writes := [6, 7, 8],
    runReads := (fun reads =>
    let x51 := (reads[4]! % 18446744073709551616)
    let x52 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x53 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x54 := (if (reads[3]! != 0) then x51 else (reads[2]! % 18446744073709551616))
    [(if x52 then 1 else 0), (if x53 then 1 else 0), x54]) },
  { name := "testbench(ArbiterCL.recv[3])",
    reads := [9, 10, 11, 21, 22],
    writes := [9, 10, 11],
    runReads := (fun reads =>
    let x56 := (reads[4]! % 18446744073709551616)
    let x57 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x58 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x59 := (if (reads[3]! != 0) then x56 else (reads[2]! % 18446744073709551616))
    [(if x57 then 1 else 0), (if x58 then 1 else 0), x59]) },
  { name := "ArbiterCL.arbitrate",
    reads := [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 14, 23, 24, 25, 26, 27, 28, 29],
    writes := [1, 4, 7, 10, 13, 14],
    runReads := (fun reads =>
    let env := ArbiterCL_body4_chunk0 reads #[]
    let env := ArbiterCL_body4_chunk1 reads env
    [(if (env[84]! != 0) then 1 else 0), (if (env[85]! != 0) then 1 else 0), (if (env[86]! != 0) then 1 else 0), (if (env[87]! != 0) then 1 else 0), (if (env[90]! != 0) then 1 else 0), (env[89]! % 4294967296)]) },
]
def ArbiterCL_summaries : List (String × Summary) :=
  ArbiterCL_actionBodies.map fun b => (b.name, b.summary)
def ArbiterCL_edgeComplete : Bool :=
  edgeCompleteBool ArbiterCL_actionBodies ArbiterCL_edges
theorem ArbiterCL_edgeComplete_true : ArbiterCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem ArbiterCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (ArbiterCL_actionBodies.map ActionBody.toAction) ArbiterCL_edges o₁)
    (h₂ : isLinearExtension (ArbiterCL_actionBodies.map ActionBody.toAction) ArbiterCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match ArbiterCL_commitBody.toAction.run s with | .ok s' => execSchedule (ArbiterCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match ArbiterCL_commitBody.toAction.run s with | .ok s' => execSchedule (ArbiterCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant ArbiterCL_commitBody ArbiterCL_actionBodies ArbiterCL_edges ArbiterCL_edgeComplete_true h₁ h₂ s
def comp_ArbiterCL : CorpusComp where
  name := "ArbiterCL"
  init := ArbiterCL_init
  step := ArbiterCL_step
  stateNames := ["req[0].valid", "req[0].consumed", "req[0].payload", "req[1].valid", "req[1].consumed", "req[1].payload", "req[2].valid", "req[2].consumed", "req[2].payload", "req[3].valid", "req[3].consumed", "req[3].payload", "rr_ptr", "rr_ptr_next.valid", "rr_ptr_next.value"]
  inputNames := ["recv_0_called", "recv_0_arg0", "recv_1_called", "recv_1_arg0", "recv_2_called", "recv_2_arg0", "recv_3_called", "recv_3_arg0", "send_site0_ok", "send_site1_ok", "send_site2_ok", "send_site3_ok", "send_site4_ok", "send_site5_ok", "send_site6_ok"]
  outputNames := []
  obligationNames := ["div-zero", "oob", "overflow", "slot-lifecycle"]
  leaves := ArbiterCL_leaves
  summaries := ArbiterCL_summaries
  actions := ArbiterCL_actions
  edges := ArbiterCL_edges
  order := ArbiterCL_order
  commitBody := ArbiterCL_commitBody
  actionBodies := ArbiterCL_actionBodies
  extSize := 30
  scheduleTabled := none

end RatchetFormalLean.Corpus
