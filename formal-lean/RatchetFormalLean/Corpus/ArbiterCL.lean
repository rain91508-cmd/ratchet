import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## ArbiterCL: state=15 inputs=12 step=67 schedule=["testbench(ArbiterCL.recv[0])", "testbench(ArbiterCL.recv[1])", "testbench(ArbiterCL.recv[2])", "testbench(ArbiterCL.recv[3])", "ArbiterCL.arbitrate"] -/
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
  let x57 := (if ((!(0 == 0)) && (0 == 1)) then x27 else (if (0 == 0) then 0 else 0))
  let x58 := 0
  let x59 := (if 4 = 0 then ((x57 + x58) % 18446744073709551616) else ((x57 + x58) % 18446744073709551616) % 4)
  let x60 := (if (x59 == 2) then x49 else x54)
  let x61 := (if (x59 == 1) then x44 else x60)
  let x62 := (if (x59 == 0) then x39 else x61)
  let x63 := (if (x62 && (env[23]! != 0) && (x59 == 0)) then true else x40)
  let x64 := (if (x62 && (env[23]! != 0) && (x59 == 1)) then true else x45)
  let x65 := (if (x62 && (env[23]! != 0) && (x59 == 2)) then true else x50)
  let x66 := (if (x62 && (env[23]! != 0) && (x59 == 3)) then true else x55)
  let x67 := (x62 && (env[23]! != 0))
  let x68 := (if x67 then (((if 4 = 0 then ((x59 + 1) % 18446744073709551616) else ((x59 + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else (env[14]! % 4294967296))
  let x69 := (if x67 then true else x28)
  let x70 := (!x62)
  let x71 := (if x70 then ((x58 + 1) % 4294967296) else x58)
  let x72 := (if (x70 && (x71 < 4) && x70) then (if 4 = 0 then ((x57 + x71) % 18446744073709551616) else ((x57 + x71) % 18446744073709551616) % 4) else x59)
  let x73 := (if (x72 == 2) then x49 else x54)
  let x74 := (if (x72 == 1) then x44 else x73)
  let x75 := (if (x72 == 0) then x39 else x74)
  let x76 := (if (x70 && (x71 < 4) && x70 && x75 && x70 && (env[24]! != 0) && x70 && (x72 == 0)) then true else x63)
  let x77 := (if (x70 && (x71 < 4) && x70 && x75 && x70 && (env[24]! != 0) && x70 && (x72 == 1)) then true else x64)
  let x78 := (if (x70 && (x71 < 4) && x70 && x75 && x70 && (env[24]! != 0) && x70 && (x72 == 2)) then true else x65)
  let x79 := (if (x70 && (x71 < 4) && x70 && x75 && x70 && (env[24]! != 0) && x70 && (x72 == 3)) then true else x66)
  let x80 := (x70 && (x71 < 4) && x70 && x75 && x70 && (env[24]! != 0) && x70)
  let x81 := (if x80 then (((if 4 = 0 then ((x72 + 1) % 18446744073709551616) else ((x72 + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else x68)
  let x82 := (if x80 then true else x69)
  let x83 := (x62 || (x70 && (x71 < 4) && x70 && x75 && x70))
  let x84 := (if (x70 && (x71 < 4) && (!x83)) then ((x71 + 1) % 4294967296) else x71)
  let x85 := (if ((!x83) && (x84 < 4) && (!x83)) then (if 4 = 0 then ((x57 + x84) % 18446744073709551616) else ((x57 + x84) % 18446744073709551616) % 4) else x72)
  let x86 := (if (x85 == 2) then x49 else x54)
  let x87 := (if (x85 == 1) then x44 else x86)
  let x88 := (if (x85 == 0) then x39 else x87)
  let x89 := (if ((!x83) && (x84 < 4) && (!x83) && x88 && (!x83) && (env[25]! != 0) && (!x83) && (x85 == 0)) then true else x76)
  let x90 := (if ((!x83) && (x84 < 4) && (!x83) && x88 && (!x83) && (env[25]! != 0) && (!x83) && (x85 == 1)) then true else x77)
  env |>.push x27 |>.push (if x28 then 1 else 0) |>.push (if x29 then 1 else 0) |>.push (if x30 then 1 else 0) |>.push (if x31 then 1 else 0) |>.push (if x32 then 1 else 0) |>.push (if x33 then 1 else 0) |>.push (if x34 then 1 else 0) |>.push (if x35 then 1 else 0) |>.push (if x36 then 1 else 0) |>.push x37 |>.push x38 |>.push (if x39 then 1 else 0) |>.push (if x40 then 1 else 0) |>.push x41 |>.push x42 |>.push x43 |>.push (if x44 then 1 else 0) |>.push (if x45 then 1 else 0) |>.push x46 |>.push x47 |>.push x48 |>.push (if x49 then 1 else 0) |>.push (if x50 then 1 else 0) |>.push x51 |>.push x52 |>.push x53 |>.push (if x54 then 1 else 0) |>.push (if x55 then 1 else 0) |>.push x56 |>.push x57 |>.push x58 |>.push x59 |>.push (if x60 then 1 else 0) |>.push (if x61 then 1 else 0) |>.push (if x62 then 1 else 0) |>.push (if x63 then 1 else 0) |>.push (if x64 then 1 else 0) |>.push (if x65 then 1 else 0) |>.push (if x66 then 1 else 0) |>.push (if x67 then 1 else 0) |>.push x68 |>.push (if x69 then 1 else 0) |>.push (if x70 then 1 else 0) |>.push x71 |>.push x72 |>.push (if x73 then 1 else 0) |>.push (if x74 then 1 else 0) |>.push (if x75 then 1 else 0) |>.push (if x76 then 1 else 0) |>.push (if x77 then 1 else 0) |>.push (if x78 then 1 else 0) |>.push (if x79 then 1 else 0) |>.push (if x80 then 1 else 0) |>.push x81 |>.push (if x82 then 1 else 0) |>.push (if x83 then 1 else 0) |>.push x84 |>.push x85 |>.push (if x86 then 1 else 0) |>.push (if x87 then 1 else 0) |>.push (if x88 then 1 else 0) |>.push (if x89 then 1 else 0) |>.push (if x90 then 1 else 0)
private def ArbiterCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x91 := (if ((!(env[83]! != 0)) && ((env[84]! % 4294967296) < 4) && (!(env[83]! != 0)) && (env[88]! != 0) && (!(env[83]! != 0)) && (env[25]! != 0) && (!(env[83]! != 0)) && ((env[85]! % 18446744073709551616) == 2)) then true else (env[78]! != 0))
  let x92 := (if ((!(env[83]! != 0)) && ((env[84]! % 4294967296) < 4) && (!(env[83]! != 0)) && (env[88]! != 0) && (!(env[83]! != 0)) && (env[25]! != 0) && (!(env[83]! != 0)) && ((env[85]! % 18446744073709551616) == 3)) then true else (env[79]! != 0))
  let x93 := ((!(env[83]! != 0)) && ((env[84]! % 4294967296) < 4) && (!(env[83]! != 0)) && (env[88]! != 0) && (!(env[83]! != 0)) && (env[25]! != 0) && (!(env[83]! != 0)))
  let x94 := (if x93 then (((if 4 = 0 then (((env[85]! % 18446744073709551616) + 1) % 18446744073709551616) else (((env[85]! % 18446744073709551616) + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else (env[81]! % 4294967296))
  let x95 := (if x93 then true else (env[82]! != 0))
  let x96 := ((env[83]! != 0) || ((!(env[83]! != 0)) && ((env[84]! % 4294967296) < 4) && (!(env[83]! != 0)) && (env[88]! != 0) && (!(env[83]! != 0))))
  let x97 := (if ((!(env[83]! != 0)) && ((env[84]! % 4294967296) < 4) && (!x96)) then (((env[84]! % 4294967296) + 1) % 4294967296) else (env[84]! % 4294967296))
  let x98 := (if ((!x96) && (x97 < 4) && (!x96)) then (if 4 = 0 then (((env[57]! % 18446744073709551616) + x97) % 18446744073709551616) else (((env[57]! % 18446744073709551616) + x97) % 18446744073709551616) % 4) else (env[85]! % 18446744073709551616))
  let x99 := (if (x98 == 2) then (env[49]! != 0) else (env[54]! != 0))
  let x100 := (if (x98 == 1) then (env[44]! != 0) else x99)
  let x101 := (if (x98 == 0) then (env[39]! != 0) else x100)
  let x102 := (if ((!x96) && (x97 < 4) && (!x96) && x101 && (!x96) && (env[26]! != 0) && (!x96) && (x98 == 0)) then true else (env[89]! != 0))
  let x103 := (if ((!x96) && (x97 < 4) && (!x96) && x101 && (!x96) && (env[26]! != 0) && (!x96) && (x98 == 1)) then true else (env[90]! != 0))
  let x104 := (if ((!x96) && (x97 < 4) && (!x96) && x101 && (!x96) && (env[26]! != 0) && (!x96) && (x98 == 2)) then true else x91)
  let x105 := (if ((!x96) && (x97 < 4) && (!x96) && x101 && (!x96) && (env[26]! != 0) && (!x96) && (x98 == 3)) then true else x92)
  let x106 := ((!x96) && (x97 < 4) && (!x96) && x101 && (!x96) && (env[26]! != 0) && (!x96))
  let x107 := (if x106 then (((if 4 = 0 then ((x98 + 1) % 18446744073709551616) else ((x98 + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else x94)
  let x108 := (if x106 then true else x95)
  let x109 := (x96 || ((!x96) && (x97 < 4) && (!x96) && x101 && (!x96)))
  let x110 := (if ((!x96) && (x97 < 4) && (!x109)) then ((x97 + 1) % 4294967296) else x97)
  env |>.push (if x91 then 1 else 0) |>.push (if x92 then 1 else 0) |>.push (if x93 then 1 else 0) |>.push x94 |>.push (if x95 then 1 else 0) |>.push (if x96 then 1 else 0) |>.push x97 |>.push x98 |>.push (if x99 then 1 else 0) |>.push (if x100 then 1 else 0) |>.push (if x101 then 1 else 0) |>.push (if x102 then 1 else 0) |>.push (if x103 then 1 else 0) |>.push (if x104 then 1 else 0) |>.push (if x105 then 1 else 0) |>.push (if x106 then 1 else 0) |>.push x107 |>.push (if x108 then 1 else 0) |>.push (if x109 then 1 else 0) |>.push x110
def ArbiterCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := ArbiterCL_cse env
  let env := ArbiterCL_chunk0 env cseEnv
  let env := ArbiterCL_chunk1 env cseEnv
  let cse0 := (if ((env[98]! % 18446744073709551616) == 2) then (env[49]! != 0) else (env[54]! != 0))
  let cse1 := (if ((env[85]! % 18446744073709551616) == 2) then (env[49]! != 0) else (env[54]! != 0))
  let cse2 := (if ((env[72]! % 18446744073709551616) == 2) then (env[49]! != 0) else (env[54]! != 0))
  let cse3 := (if ((env[59]! % 18446744073709551616) == 2) then (env[49]! != 0) else (env[54]! != 0))
  let cse4 := (if ((env[72]! % 18446744073709551616) == 1) then (env[44]! != 0) else cse2)
  let cse5 := (if ((env[98]! % 18446744073709551616) == 1) then (env[44]! != 0) else cse0)
  let cse6 := (if ((env[59]! % 18446744073709551616) == 1) then (env[44]! != 0) else cse3)
  let cse7 := (if ((env[85]! % 18446744073709551616) == 1) then (env[44]! != 0) else cse1)
  let cse8 := (if ((env[85]! % 18446744073709551616) == 0) then (env[39]! != 0) else cse7)
  let cse9 := (if ((env[59]! % 18446744073709551616) == 0) then (env[39]! != 0) else cse6)
  let cse10 := (if ((env[98]! % 18446744073709551616) == 0) then (env[39]! != 0) else cse5)
  let cse11 := (if ((env[72]! % 18446744073709551616) == 0) then (env[39]! != 0) else cse4)
  let cse12 := (!cse11)
  let cse13 := (!cse8)
  let cse14 := (!cse9)
  let cse15 := (!cse10)
  ([(if (env[39]! != 0) then 1 else 0), (if (env[102]! != 0) then 1 else 0), (env[41]! % 18446744073709551616), (if (env[44]! != 0) then 1 else 0), (if (env[103]! != 0) then 1 else 0), (env[46]! % 18446744073709551616), (if (env[49]! != 0) then 1 else 0), (if (env[104]! != 0) then 1 else 0), (env[51]! % 18446744073709551616), (if (env[54]! != 0) then 1 else 0), (if (env[105]! != 0) then 1 else 0), (env[56]! % 18446744073709551616), (env[27]! % 4294967296), (if (env[108]! != 0) then 1 else 0), (env[107]! % 4294967296)], [], [(if ((4 == 0) || (cse9 && (env[23]! != 0) && (4 == 0)) || (cse14 && ((env[71]! % 4294967296) < 4) && cse14 && (4 == 0)) || (cse14 && ((env[71]! % 4294967296) < 4) && cse14 && cse11 && cse14 && (env[24]! != 0) && cse14 && (4 == 0)) || ((!(env[83]! != 0)) && ((env[84]! % 4294967296) < 4) && (!(env[83]! != 0)) && (4 == 0)) || ((!(env[83]! != 0)) && ((env[84]! % 4294967296) < 4) && (!(env[83]! != 0)) && cse8 && (!(env[83]! != 0)) && (env[25]! != 0) && (!(env[83]! != 0)) && (4 == 0)) || ((!(env[96]! != 0)) && ((env[97]! % 4294967296) < 4) && (!(env[96]! != 0)) && (4 == 0)) || ((!(env[96]! != 0)) && ((env[97]! % 4294967296) < 4) && (!(env[96]! != 0)) && cse10 && (!(env[96]! != 0)) && (env[26]! != 0) && (!(env[96]! != 0)) && (4 == 0))) then 1 else 0), (if (((env[15]! != 0) && (0 >= 4)) || ((env[17]! != 0) && (1 >= 4)) || ((env[19]! != 0) && (2 >= 4)) || ((env[21]! != 0) && (3 >= 4)) || ((env[59]! % 18446744073709551616) >= 4) || (cse9 && ((env[59]! % 18446744073709551616) >= 4)) || (cse9 && (env[23]! != 0) && ((env[59]! % 18446744073709551616) >= 4)) || (cse14 && ((env[71]! % 4294967296) < 4) && cse14 && ((env[72]! % 18446744073709551616) >= 4)) || (cse14 && ((env[71]! % 4294967296) < 4) && cse14 && cse11 && cse14 && ((env[72]! % 18446744073709551616) >= 4)) || (cse14 && ((env[71]! % 4294967296) < 4) && cse14 && cse11 && cse14 && (env[24]! != 0) && cse14 && ((env[72]! % 18446744073709551616) >= 4)) || ((!(env[83]! != 0)) && ((env[84]! % 4294967296) < 4) && (!(env[83]! != 0)) && ((env[85]! % 18446744073709551616) >= 4)) || ((!(env[83]! != 0)) && ((env[84]! % 4294967296) < 4) && (!(env[83]! != 0)) && cse8 && (!(env[83]! != 0)) && ((env[85]! % 18446744073709551616) >= 4)) || ((!(env[83]! != 0)) && ((env[84]! % 4294967296) < 4) && (!(env[83]! != 0)) && cse8 && (!(env[83]! != 0)) && (env[25]! != 0) && (!(env[83]! != 0)) && ((env[85]! % 18446744073709551616) >= 4)) || ((!(env[96]! != 0)) && ((env[97]! % 4294967296) < 4) && (!(env[96]! != 0)) && ((env[98]! % 18446744073709551616) >= 4)) || ((!(env[96]! != 0)) && ((env[97]! % 4294967296) < 4) && (!(env[96]! != 0)) && cse10 && (!(env[96]! != 0)) && ((env[98]! % 18446744073709551616) >= 4)) || ((!(env[96]! != 0)) && ((env[97]! % 4294967296) < 4) && (!(env[96]! != 0)) && cse10 && (!(env[96]! != 0)) && (env[26]! != 0) && (!(env[96]! != 0)) && ((env[98]! % 18446744073709551616) >= 4))) then 1 else 0), (if (((((env[57]! % 18446744073709551616) + (env[58]! % 4294967296)) % 18446744073709551616) < (env[57]! % 18446744073709551616)) || (cse9 && (env[23]! != 0) && ((((env[59]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[59]! % 18446744073709551616))) || (cse14 && ((((env[58]! % 4294967296) + 1) % 4294967296) < (env[58]! % 4294967296))) || (cse14 && ((env[71]! % 4294967296) < 4) && cse14 && ((((env[57]! % 18446744073709551616) + (env[71]! % 4294967296)) % 18446744073709551616) < (env[57]! % 18446744073709551616))) || (cse14 && ((env[71]! % 4294967296) < 4) && cse14 && cse11 && cse14 && (env[24]! != 0) && cse14 && ((((env[72]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[72]! % 18446744073709551616))) || (cse14 && ((env[71]! % 4294967296) < 4) && (!(env[83]! != 0)) && ((((env[71]! % 4294967296) + 1) % 4294967296) < (env[71]! % 4294967296))) || ((!(env[83]! != 0)) && ((env[84]! % 4294967296) < 4) && (!(env[83]! != 0)) && ((((env[57]! % 18446744073709551616) + (env[84]! % 4294967296)) % 18446744073709551616) < (env[57]! % 18446744073709551616))) || ((!(env[83]! != 0)) && ((env[84]! % 4294967296) < 4) && (!(env[83]! != 0)) && cse8 && (!(env[83]! != 0)) && (env[25]! != 0) && (!(env[83]! != 0)) && ((((env[85]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[85]! % 18446744073709551616))) || ((!(env[83]! != 0)) && ((env[84]! % 4294967296) < 4) && (!(env[96]! != 0)) && ((((env[84]! % 4294967296) + 1) % 4294967296) < (env[84]! % 4294967296))) || ((!(env[96]! != 0)) && ((env[97]! % 4294967296) < 4) && (!(env[96]! != 0)) && ((((env[57]! % 18446744073709551616) + (env[97]! % 4294967296)) % 18446744073709551616) < (env[57]! % 18446744073709551616))) || ((!(env[96]! != 0)) && ((env[97]! % 4294967296) < 4) && (!(env[96]! != 0)) && cse10 && (!(env[96]! != 0)) && (env[26]! != 0) && (!(env[96]! != 0)) && ((((env[98]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[98]! % 18446744073709551616))) || ((!(env[96]! != 0)) && ((env[97]! % 4294967296) < 4) && (!(env[109]! != 0)) && ((((env[97]! % 4294967296) + 1) % 4294967296) < (env[97]! % 4294967296)))) then 1 else 0), (if (((env[15]! != 0) && (env[29]! != 0) && (!(env[30]! != 0))) || ((env[17]! != 0) && (env[31]! != 0) && (!(env[32]! != 0))) || ((env[19]! != 0) && (env[33]! != 0) && (!(env[34]! != 0))) || ((env[21]! != 0) && (env[35]! != 0) && (!(env[36]! != 0))) || (cse9 && cse14) || (cse9 && (env[23]! != 0) && (cse14 || (if ((env[59]! % 18446744073709551616) == 0) then (env[40]! != 0) else (if ((env[59]! % 18446744073709551616) == 1) then (env[45]! != 0) else (if ((env[59]! % 18446744073709551616) == 2) then (env[50]! != 0) else (env[55]! != 0)))))) || (cse14 && ((env[71]! % 4294967296) < 4) && cse14 && cse11 && cse14 && cse12) || (cse14 && ((env[71]! % 4294967296) < 4) && cse14 && cse11 && cse14 && (env[24]! != 0) && cse14 && (cse12 || (if ((env[72]! % 18446744073709551616) == 0) then (env[63]! != 0) else (if ((env[72]! % 18446744073709551616) == 1) then (env[64]! != 0) else (if ((env[72]! % 18446744073709551616) == 2) then (env[65]! != 0) else (env[66]! != 0)))))) || ((!(env[83]! != 0)) && ((env[84]! % 4294967296) < 4) && (!(env[83]! != 0)) && cse8 && (!(env[83]! != 0)) && cse13) || ((!(env[83]! != 0)) && ((env[84]! % 4294967296) < 4) && (!(env[83]! != 0)) && cse8 && (!(env[83]! != 0)) && (env[25]! != 0) && (!(env[83]! != 0)) && (cse13 || (if ((env[85]! % 18446744073709551616) == 0) then (env[76]! != 0) else (if ((env[85]! % 18446744073709551616) == 1) then (env[77]! != 0) else (if ((env[85]! % 18446744073709551616) == 2) then (env[78]! != 0) else (env[79]! != 0)))))) || ((!(env[96]! != 0)) && ((env[97]! % 4294967296) < 4) && (!(env[96]! != 0)) && cse10 && (!(env[96]! != 0)) && cse15) || ((!(env[96]! != 0)) && ((env[97]! % 4294967296) < 4) && (!(env[96]! != 0)) && cse10 && (!(env[96]! != 0)) && (env[26]! != 0) && (!(env[96]! != 0)) && (cse15 || (if ((env[98]! % 18446744073709551616) == 0) then (env[89]! != 0) else (if ((env[98]! % 18446744073709551616) == 1) then (env[90]! != 0) else (if ((env[98]! % 18446744073709551616) == 2) then (env[91]! != 0) else (env[92]! != 0))))))) then 1 else 0)], (((!(env[15]! != 0)) || (!(env[29]! != 0)) || (env[30]! != 0)) && ((!(env[17]! != 0)) || (!(env[31]! != 0)) || (env[32]! != 0)) && ((!(env[19]! != 0)) || (!(env[33]! != 0)) || (env[34]! != 0)) && ((!(env[21]! != 0)) || (!(env[35]! != 0)) || (env[36]! != 0))))
private def ArbiterCL_body4_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x57 := (if ((!(0 == 0)) && (0 == 1)) then (reads[8]! % 4294967296) else (if (0 == 0) then 0 else 0))
  let x58 := 0
  let x59 := (if 4 = 0 then ((x57 + x58) % 18446744073709551616) else ((x57 + x58) % 18446744073709551616) % 4)
  let x60 := (if (x59 == 2) then (reads[4]! != 0) else (reads[6]! != 0))
  let x61 := (if (x59 == 1) then (reads[2]! != 0) else x60)
  let x62 := (if (x59 == 0) then (reads[0]! != 0) else x61)
  let x63 := (if (x62 && (reads[11]! != 0) && (x59 == 0)) then true else (reads[1]! != 0))
  let x64 := (if (x62 && (reads[11]! != 0) && (x59 == 1)) then true else (reads[3]! != 0))
  let x65 := (if (x62 && (reads[11]! != 0) && (x59 == 2)) then true else (reads[5]! != 0))
  let x66 := (if (x62 && (reads[11]! != 0) && (x59 == 3)) then true else (reads[7]! != 0))
  let x67 := (x62 && (reads[11]! != 0))
  let x68 := (if x67 then (((if 4 = 0 then ((x59 + 1) % 18446744073709551616) else ((x59 + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else (reads[10]! % 4294967296))
  let x69 := (if x67 then true else (reads[9]! != 0))
  let x70 := (!x62)
  let x71 := (if x70 then ((x58 + 1) % 4294967296) else x58)
  let x72 := (if (x70 && (x71 < 4) && x70) then (if 4 = 0 then ((x57 + x71) % 18446744073709551616) else ((x57 + x71) % 18446744073709551616) % 4) else x59)
  let x73 := (if (x72 == 2) then (reads[4]! != 0) else (reads[6]! != 0))
  let x74 := (if (x72 == 1) then (reads[2]! != 0) else x73)
  let x75 := (if (x72 == 0) then (reads[0]! != 0) else x74)
  let x76 := (if (x70 && (x71 < 4) && x70 && x75 && x70 && (reads[12]! != 0) && x70 && (x72 == 0)) then true else x63)
  let x77 := (if (x70 && (x71 < 4) && x70 && x75 && x70 && (reads[12]! != 0) && x70 && (x72 == 1)) then true else x64)
  let x78 := (if (x70 && (x71 < 4) && x70 && x75 && x70 && (reads[12]! != 0) && x70 && (x72 == 2)) then true else x65)
  let x79 := (if (x70 && (x71 < 4) && x70 && x75 && x70 && (reads[12]! != 0) && x70 && (x72 == 3)) then true else x66)
  let x80 := (x70 && (x71 < 4) && x70 && x75 && x70 && (reads[12]! != 0) && x70)
  let x81 := (if x80 then (((if 4 = 0 then ((x72 + 1) % 18446744073709551616) else ((x72 + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else x68)
  let x82 := (if x80 then true else x69)
  let x83 := (x62 || (x70 && (x71 < 4) && x70 && x75 && x70))
  let x84 := (if (x70 && (x71 < 4) && (!x83)) then ((x71 + 1) % 4294967296) else x71)
  let x85 := (if ((!x83) && (x84 < 4) && (!x83)) then (if 4 = 0 then ((x57 + x84) % 18446744073709551616) else ((x57 + x84) % 18446744073709551616) % 4) else x72)
  let x86 := (if (x85 == 2) then (reads[4]! != 0) else (reads[6]! != 0))
  let x87 := (if (x85 == 1) then (reads[2]! != 0) else x86)
  let x88 := (if (x85 == 0) then (reads[0]! != 0) else x87)
  let x89 := (if ((!x83) && (x84 < 4) && (!x83) && x88 && (!x83) && (reads[13]! != 0) && (!x83) && (x85 == 0)) then true else x76)
  let x90 := (if ((!x83) && (x84 < 4) && (!x83) && x88 && (!x83) && (reads[13]! != 0) && (!x83) && (x85 == 1)) then true else x77)
  let x91 := (if ((!x83) && (x84 < 4) && (!x83) && x88 && (!x83) && (reads[13]! != 0) && (!x83) && (x85 == 2)) then true else x78)
  let x92 := (if ((!x83) && (x84 < 4) && (!x83) && x88 && (!x83) && (reads[13]! != 0) && (!x83) && (x85 == 3)) then true else x79)
  let x93 := ((!x83) && (x84 < 4) && (!x83) && x88 && (!x83) && (reads[13]! != 0) && (!x83))
  let x94 := (if x93 then (((if 4 = 0 then ((x85 + 1) % 18446744073709551616) else ((x85 + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else x81)
  let x95 := (if x93 then true else x82)
  let x96 := (x83 || ((!x83) && (x84 < 4) && (!x83) && x88 && (!x83)))
  let x97 := (if ((!x83) && (x84 < 4) && (!x96)) then ((x84 + 1) % 4294967296) else x84)
  let x98 := (if ((!x96) && (x97 < 4) && (!x96)) then (if 4 = 0 then ((x57 + x97) % 18446744073709551616) else ((x57 + x97) % 18446744073709551616) % 4) else x85)
  let x99 := (if (x98 == 2) then (reads[4]! != 0) else (reads[6]! != 0))
  let x100 := (if (x98 == 1) then (reads[2]! != 0) else x99)
  let x101 := (if (x98 == 0) then (reads[0]! != 0) else x100)
  let x102 := (if ((!x96) && (x97 < 4) && (!x96) && x101 && (!x96) && (reads[14]! != 0) && (!x96) && (x98 == 0)) then true else x89)
  let x103 := (if ((!x96) && (x97 < 4) && (!x96) && x101 && (!x96) && (reads[14]! != 0) && (!x96) && (x98 == 1)) then true else x90)
  let x104 := (if ((!x96) && (x97 < 4) && (!x96) && x101 && (!x96) && (reads[14]! != 0) && (!x96) && (x98 == 2)) then true else x91)
  env |>.push x57 |>.push x58 |>.push x59 |>.push (if x60 then 1 else 0) |>.push (if x61 then 1 else 0) |>.push (if x62 then 1 else 0) |>.push (if x63 then 1 else 0) |>.push (if x64 then 1 else 0) |>.push (if x65 then 1 else 0) |>.push (if x66 then 1 else 0) |>.push (if x67 then 1 else 0) |>.push x68 |>.push (if x69 then 1 else 0) |>.push (if x70 then 1 else 0) |>.push x71 |>.push x72 |>.push (if x73 then 1 else 0) |>.push (if x74 then 1 else 0) |>.push (if x75 then 1 else 0) |>.push (if x76 then 1 else 0) |>.push (if x77 then 1 else 0) |>.push (if x78 then 1 else 0) |>.push (if x79 then 1 else 0) |>.push (if x80 then 1 else 0) |>.push x81 |>.push (if x82 then 1 else 0) |>.push (if x83 then 1 else 0) |>.push x84 |>.push x85 |>.push (if x86 then 1 else 0) |>.push (if x87 then 1 else 0) |>.push (if x88 then 1 else 0) |>.push (if x89 then 1 else 0) |>.push (if x90 then 1 else 0) |>.push (if x91 then 1 else 0) |>.push (if x92 then 1 else 0) |>.push (if x93 then 1 else 0) |>.push x94 |>.push (if x95 then 1 else 0) |>.push (if x96 then 1 else 0) |>.push x97 |>.push x98 |>.push (if x99 then 1 else 0) |>.push (if x100 then 1 else 0) |>.push (if x101 then 1 else 0) |>.push (if x102 then 1 else 0) |>.push (if x103 then 1 else 0) |>.push (if x104 then 1 else 0)
private def ArbiterCL_body4_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x105 := (if ((!(env[39]! != 0)) && ((env[40]! % 4294967296) < 4) && (!(env[39]! != 0)) && (env[44]! != 0) && (!(env[39]! != 0)) && (reads[14]! != 0) && (!(env[39]! != 0)) && ((env[41]! % 18446744073709551616) == 3)) then true else (env[35]! != 0))
  let x106 := ((!(env[39]! != 0)) && ((env[40]! % 4294967296) < 4) && (!(env[39]! != 0)) && (env[44]! != 0) && (!(env[39]! != 0)) && (reads[14]! != 0) && (!(env[39]! != 0)))
  let x107 := (if x106 then (((if 4 = 0 then (((env[41]! % 18446744073709551616) + 1) % 18446744073709551616) else (((env[41]! % 18446744073709551616) + 1) % 18446744073709551616) % 4) / 1) % 4294967296) else (env[37]! % 4294967296))
  let x108 := (if x106 then true else (env[38]! != 0))
  env |>.push (if x105 then 1 else 0) |>.push (if x106 then 1 else 0) |>.push x107 |>.push (if x108 then 1 else 0)
def ArbiterCL_commitBody : ActionBody where
  name := "ArbiterCL.commit"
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
def ArbiterCL_actionBodies : List ActionBody := [
  { name := "testbench(ArbiterCL.recv[0])",
    reads := [0, 1, 2, 15, 16],
    writes := [0, 1, 2],
    runReads := (fun reads =>
    let x38 := (reads[4]! % 18446744073709551616)
    let x39 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x40 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x41 := (if (reads[3]! != 0) then x38 else (reads[2]! % 18446744073709551616))
    [(if x39 then 1 else 0), (if x40 then 1 else 0), x41]) },
  { name := "testbench(ArbiterCL.recv[1])",
    reads := [3, 4, 5, 17, 18],
    writes := [3, 4, 5],
    runReads := (fun reads =>
    let x43 := (reads[4]! % 18446744073709551616)
    let x44 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x45 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x46 := (if (reads[3]! != 0) then x43 else (reads[2]! % 18446744073709551616))
    [(if x44 then 1 else 0), (if x45 then 1 else 0), x46]) },
  { name := "testbench(ArbiterCL.recv[2])",
    reads := [6, 7, 8, 19, 20],
    writes := [6, 7, 8],
    runReads := (fun reads =>
    let x48 := (reads[4]! % 18446744073709551616)
    let x49 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x50 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x51 := (if (reads[3]! != 0) then x48 else (reads[2]! % 18446744073709551616))
    [(if x49 then 1 else 0), (if x50 then 1 else 0), x51]) },
  { name := "testbench(ArbiterCL.recv[3])",
    reads := [9, 10, 11, 21, 22],
    writes := [9, 10, 11],
    runReads := (fun reads =>
    let x53 := (reads[4]! % 18446744073709551616)
    let x54 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x55 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x56 := (if (reads[3]! != 0) then x53 else (reads[2]! % 18446744073709551616))
    [(if x54 then 1 else 0), (if x55 then 1 else 0), x56]) },
  { name := "ArbiterCL.arbitrate",
    reads := [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 14, 23, 24, 25, 26],
    writes := [1, 4, 7, 10, 13, 14],
    runReads := (fun reads =>
    let env := ArbiterCL_body4_chunk0 reads #[]
    let env := ArbiterCL_body4_chunk1 reads env
    [(if (env[45]! != 0) then 1 else 0), (if (env[46]! != 0) then 1 else 0), (if (env[47]! != 0) then 1 else 0), (if (env[48]! != 0) then 1 else 0), (if (env[51]! != 0) then 1 else 0), (env[50]! % 4294967296)]) },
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
  inputNames := ["recv_0_called", "recv_0_arg0", "recv_1_called", "recv_1_arg0", "recv_2_called", "recv_2_arg0", "recv_3_called", "recv_3_arg0", "send_site0_ok", "send_site1_ok", "send_site2_ok", "send_site3_ok"]
  outputNames := []
  obligationNames := ["div-zero", "oob", "overflow", "slot-lifecycle"]
  leaves := ArbiterCL_leaves
  summaries := ArbiterCL_summaries
  actions := ArbiterCL_actions
  edges := ArbiterCL_edges
  order := ArbiterCL_order
  commitBody := ArbiterCL_commitBody
  actionBodies := ArbiterCL_actionBodies
  extSize := 27
  scheduleTabled := none

end RatchetFormalLean.Corpus
