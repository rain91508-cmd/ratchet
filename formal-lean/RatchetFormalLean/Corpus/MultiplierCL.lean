import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## MultiplierCL: state=13 inputs=8 step=308 schedule=["testbench(MultiplierCL.issue)", "testbench(MultiplierCL.result)", "testbench(MultiplierCL.trans_id)", "testbench(MultiplierCL.valid)"] -/
def MultiplierCL_leaves : List Leaf := [
  ⟨0, "valid_q", .state, none⟩,
  ⟨1, "op_q.tag", .state, none⟩,
  ⟨2, "id_q", .state, none⟩,
  ⟨3, "prod_hi_q", .state, none⟩,
  ⟨4, "prod_lo_q", .state, none⟩,
  ⟨5, "clmul_q", .state, none⟩,
  ⟨6, "clmulr_q", .state, none⟩,
  ⟨7, "req.valid", .pendingSlot, none⟩,
  ⟨8, "req.consumed", .pendingSlot, none⟩,
  ⟨9, "req.payload.op.tag", .state, none⟩,
  ⟨10, "req.payload.a", .state, none⟩,
  ⟨11, "req.payload.b", .state, none⟩,
  ⟨12, "req.payload.id", .state, none⟩,
]
def MultiplierCL_actions : List String := ["testbench(MultiplierCL.issue)", "testbench(MultiplierCL.valid)", "testbench(MultiplierCL.trans_id)", "testbench(MultiplierCL.result)"]
def MultiplierCL_edges : List Edge := []
def MultiplierCL_order : List Nat := [0, 3, 2, 1]
def MultiplierCL_init : List Nat := [(if false then 1 else 0), 0, 0, 0, 0, 0, 0, (if false then 1 else 0), (if false then 1 else 0), 0, 0, 0, 0]
private def MultiplierCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def MultiplierCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x21 := (if (env[7]! != 0) then true else (env[8]! != 0))
  let x22 := (env[10]! % 18446744073709551616)
  let x23 := (env[11]! % 18446744073709551616)
  let x24 := (env[12]! % 4)
  let x25 := (env[9]! % 256)
  let x26 := ((env[7]! != 0) && (x25 == 1))
  let x27 := (if x26 then true else false)
  let x28 := ((env[7]! != 0) && (!(x25 == 1)) && (x25 == 2))
  let x29 := ((env[7]! != 0) && (!(x25 == 1)) && (!(x25 == 2)))
  let x30 := (if x29 then false else (if x28 then true else x27))
  let x31 := (if x29 then false else (if x28 then false else x27))
  let x32 := x30
  let x33 := x31
  let x34 := x22
  let x35 := x23
  let x36 := x34
  let x37 := x35
  let x38 := ((x36 * x37) % 340282366920938463463374607431768211456)
  let x39 := (if ((env[7]! != 0) && x32 && ((Nat.land (if ((64 + 18446744073709551616 - 1) % 18446744073709551616) >= 64 then 0 else x34 / 2 ^ ((64 + 18446744073709551616 - 1) % 18446744073709551616)) 1) == 1)) then ((x38 + 340282366920938463463374607431768211456 - (if 64 >= 128 then 0 else (x37 * 2 ^ 64) % 340282366920938463463374607431768211456)) % 340282366920938463463374607431768211456) else x38)
  let x40 := (if ((env[7]! != 0) && x33 && ((Nat.land (if ((64 + 18446744073709551616 - 1) % 18446744073709551616) >= 64 then 0 else x35 / 2 ^ ((64 + 18446744073709551616 - 1) % 18446744073709551616)) 1) == 1)) then ((x39 + 340282366920938463463374607431768211456 - (if 64 >= 128 then 0 else (x36 * 2 ^ 64) % 340282366920938463463374607431768211456)) % 340282366920938463463374607431768211456) else x39)
  let x41 := ((x40 / 18446744073709551616) % 18446744073709551616)
  let x42 := ((x40 / 1) % 18446744073709551616)
  let x43 := (if (env[7]! != 0) then x41 else (env[3]! % 18446744073709551616))
  let x44 := (if (env[7]! != 0) then x42 else (env[4]! % 18446744073709551616))
  let x45 := x22
  let x46 := x23
  let x47 := x45
  let x48 := x46
  let x49 := 0
  let x50 := x47
  let x51 := 0
  let x52 := (if ((env[7]! != 0) && ((Nat.land (if x51 >= 64 then 0 else x48 / 2 ^ x51) 1) == 1)) then (Nat.xor x49 (if x51 >= 128 then 0 else (x50 * 2 ^ x51) % 340282366920938463463374607431768211456)) else x49)
  let x53 := (if (env[7]! != 0) then ((x51 + 1) % 18446744073709551616) else x51)
  let x54 := (if ((env[7]! != 0) && ((Nat.land (if x53 >= 64 then 0 else x48 / 2 ^ x53) 1) == 1)) then (Nat.xor x52 (if x53 >= 128 then 0 else (x50 * 2 ^ x53) % 340282366920938463463374607431768211456)) else x52)
  let x55 := (if (env[7]! != 0) then ((x53 + 1) % 18446744073709551616) else x53)
  let x56 := (if ((env[7]! != 0) && ((Nat.land (if x55 >= 64 then 0 else x48 / 2 ^ x55) 1) == 1)) then (Nat.xor x54 (if x55 >= 128 then 0 else (x50 * 2 ^ x55) % 340282366920938463463374607431768211456)) else x54)
  let x57 := (if (env[7]! != 0) then ((x55 + 1) % 18446744073709551616) else x55)
  let x58 := (if ((env[7]! != 0) && ((Nat.land (if x57 >= 64 then 0 else x48 / 2 ^ x57) 1) == 1)) then (Nat.xor x56 (if x57 >= 128 then 0 else (x50 * 2 ^ x57) % 340282366920938463463374607431768211456)) else x56)
  let x59 := (if (env[7]! != 0) then ((x57 + 1) % 18446744073709551616) else x57)
  let x60 := (if ((env[7]! != 0) && ((Nat.land (if x59 >= 64 then 0 else x48 / 2 ^ x59) 1) == 1)) then (Nat.xor x58 (if x59 >= 128 then 0 else (x50 * 2 ^ x59) % 340282366920938463463374607431768211456)) else x58)
  let x61 := (if (env[7]! != 0) then ((x59 + 1) % 18446744073709551616) else x59)
  let x62 := (if ((env[7]! != 0) && ((Nat.land (if x61 >= 64 then 0 else x48 / 2 ^ x61) 1) == 1)) then (Nat.xor x60 (if x61 >= 128 then 0 else (x50 * 2 ^ x61) % 340282366920938463463374607431768211456)) else x60)
  let x63 := (if (env[7]! != 0) then ((x61 + 1) % 18446744073709551616) else x61)
  let x64 := (if ((env[7]! != 0) && ((Nat.land (if x63 >= 64 then 0 else x48 / 2 ^ x63) 1) == 1)) then (Nat.xor x62 (if x63 >= 128 then 0 else (x50 * 2 ^ x63) % 340282366920938463463374607431768211456)) else x62)
  let x65 := (if (env[7]! != 0) then ((x63 + 1) % 18446744073709551616) else x63)
  let x66 := (if ((env[7]! != 0) && ((Nat.land (if x65 >= 64 then 0 else x48 / 2 ^ x65) 1) == 1)) then (Nat.xor x64 (if x65 >= 128 then 0 else (x50 * 2 ^ x65) % 340282366920938463463374607431768211456)) else x64)
  let x67 := (if (env[7]! != 0) then ((x65 + 1) % 18446744073709551616) else x65)
  let x68 := (if ((env[7]! != 0) && ((Nat.land (if x67 >= 64 then 0 else x48 / 2 ^ x67) 1) == 1)) then (Nat.xor x66 (if x67 >= 128 then 0 else (x50 * 2 ^ x67) % 340282366920938463463374607431768211456)) else x66)
  let x69 := (if (env[7]! != 0) then ((x67 + 1) % 18446744073709551616) else x67)
  let x70 := (if ((env[7]! != 0) && ((Nat.land (if x69 >= 64 then 0 else x48 / 2 ^ x69) 1) == 1)) then (Nat.xor x68 (if x69 >= 128 then 0 else (x50 * 2 ^ x69) % 340282366920938463463374607431768211456)) else x68)
  let x71 := (if (env[7]! != 0) then ((x69 + 1) % 18446744073709551616) else x69)
  let x72 := (if ((env[7]! != 0) && ((Nat.land (if x71 >= 64 then 0 else x48 / 2 ^ x71) 1) == 1)) then (Nat.xor x70 (if x71 >= 128 then 0 else (x50 * 2 ^ x71) % 340282366920938463463374607431768211456)) else x70)
  let x73 := (if (env[7]! != 0) then ((x71 + 1) % 18446744073709551616) else x71)
  let x74 := (if ((env[7]! != 0) && ((Nat.land (if x73 >= 64 then 0 else x48 / 2 ^ x73) 1) == 1)) then (Nat.xor x72 (if x73 >= 128 then 0 else (x50 * 2 ^ x73) % 340282366920938463463374607431768211456)) else x72)
  let x75 := (if (env[7]! != 0) then ((x73 + 1) % 18446744073709551616) else x73)
  let x76 := (if ((env[7]! != 0) && ((Nat.land (if x75 >= 64 then 0 else x48 / 2 ^ x75) 1) == 1)) then (Nat.xor x74 (if x75 >= 128 then 0 else (x50 * 2 ^ x75) % 340282366920938463463374607431768211456)) else x74)
  let x77 := (if (env[7]! != 0) then ((x75 + 1) % 18446744073709551616) else x75)
  let x78 := (if ((env[7]! != 0) && ((Nat.land (if x77 >= 64 then 0 else x48 / 2 ^ x77) 1) == 1)) then (Nat.xor x76 (if x77 >= 128 then 0 else (x50 * 2 ^ x77) % 340282366920938463463374607431768211456)) else x76)
  let x79 := (if (env[7]! != 0) then ((x77 + 1) % 18446744073709551616) else x77)
  let x80 := (if ((env[7]! != 0) && ((Nat.land (if x79 >= 64 then 0 else x48 / 2 ^ x79) 1) == 1)) then (Nat.xor x78 (if x79 >= 128 then 0 else (x50 * 2 ^ x79) % 340282366920938463463374607431768211456)) else x78)
  let x81 := (if (env[7]! != 0) then ((x79 + 1) % 18446744073709551616) else x79)
  let x82 := (if ((env[7]! != 0) && ((Nat.land (if x81 >= 64 then 0 else x48 / 2 ^ x81) 1) == 1)) then (Nat.xor x80 (if x81 >= 128 then 0 else (x50 * 2 ^ x81) % 340282366920938463463374607431768211456)) else x80)
  let x83 := (if (env[7]! != 0) then ((x81 + 1) % 18446744073709551616) else x81)
  let x84 := (if ((env[7]! != 0) && ((Nat.land (if x83 >= 64 then 0 else x48 / 2 ^ x83) 1) == 1)) then (Nat.xor x82 (if x83 >= 128 then 0 else (x50 * 2 ^ x83) % 340282366920938463463374607431768211456)) else x82)
  env |>.push (if x21 then 1 else 0) |>.push x22 |>.push x23 |>.push x24 |>.push x25 |>.push (if x26 then 1 else 0) |>.push (if x27 then 1 else 0) |>.push (if x28 then 1 else 0) |>.push (if x29 then 1 else 0) |>.push (if x30 then 1 else 0) |>.push (if x31 then 1 else 0) |>.push (if x32 then 1 else 0) |>.push (if x33 then 1 else 0) |>.push x34 |>.push x35 |>.push x36 |>.push x37 |>.push x38 |>.push x39 |>.push x40 |>.push x41 |>.push x42 |>.push x43 |>.push x44 |>.push x45 |>.push x46 |>.push x47 |>.push x48 |>.push x49 |>.push x50 |>.push x51 |>.push x52 |>.push x53 |>.push x54 |>.push x55 |>.push x56 |>.push x57 |>.push x58 |>.push x59 |>.push x60 |>.push x61 |>.push x62 |>.push x63 |>.push x64 |>.push x65 |>.push x66 |>.push x67 |>.push x68 |>.push x69 |>.push x70 |>.push x71 |>.push x72 |>.push x73 |>.push x74 |>.push x75 |>.push x76 |>.push x77 |>.push x78 |>.push x79 |>.push x80 |>.push x81 |>.push x82 |>.push x83 |>.push x84
private def MultiplierCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x85 := (if (env[7]! != 0) then (((env[83]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[83]! % 18446744073709551616))
  let x86 := (if ((env[7]! != 0) && ((Nat.land (if x85 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x85) 1) == 1)) then (Nat.xor (env[84]! % 340282366920938463463374607431768211456) (if x85 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x85) % 340282366920938463463374607431768211456)) else (env[84]! % 340282366920938463463374607431768211456))
  let x87 := (if (env[7]! != 0) then ((x85 + 1) % 18446744073709551616) else x85)
  let x88 := (if ((env[7]! != 0) && ((Nat.land (if x87 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x87) 1) == 1)) then (Nat.xor x86 (if x87 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x87) % 340282366920938463463374607431768211456)) else x86)
  let x89 := (if (env[7]! != 0) then ((x87 + 1) % 18446744073709551616) else x87)
  let x90 := (if ((env[7]! != 0) && ((Nat.land (if x89 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x89) 1) == 1)) then (Nat.xor x88 (if x89 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x89) % 340282366920938463463374607431768211456)) else x88)
  let x91 := (if (env[7]! != 0) then ((x89 + 1) % 18446744073709551616) else x89)
  let x92 := (if ((env[7]! != 0) && ((Nat.land (if x91 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x91) 1) == 1)) then (Nat.xor x90 (if x91 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x91) % 340282366920938463463374607431768211456)) else x90)
  let x93 := (if (env[7]! != 0) then ((x91 + 1) % 18446744073709551616) else x91)
  let x94 := (if ((env[7]! != 0) && ((Nat.land (if x93 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x93) 1) == 1)) then (Nat.xor x92 (if x93 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x93) % 340282366920938463463374607431768211456)) else x92)
  let x95 := (if (env[7]! != 0) then ((x93 + 1) % 18446744073709551616) else x93)
  let x96 := (if ((env[7]! != 0) && ((Nat.land (if x95 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x95) 1) == 1)) then (Nat.xor x94 (if x95 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x95) % 340282366920938463463374607431768211456)) else x94)
  let x97 := (if (env[7]! != 0) then ((x95 + 1) % 18446744073709551616) else x95)
  let x98 := (if ((env[7]! != 0) && ((Nat.land (if x97 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x97) 1) == 1)) then (Nat.xor x96 (if x97 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x97) % 340282366920938463463374607431768211456)) else x96)
  let x99 := (if (env[7]! != 0) then ((x97 + 1) % 18446744073709551616) else x97)
  let x100 := (if ((env[7]! != 0) && ((Nat.land (if x99 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x99) 1) == 1)) then (Nat.xor x98 (if x99 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x99) % 340282366920938463463374607431768211456)) else x98)
  let x101 := (if (env[7]! != 0) then ((x99 + 1) % 18446744073709551616) else x99)
  let x102 := (if ((env[7]! != 0) && ((Nat.land (if x101 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x101) 1) == 1)) then (Nat.xor x100 (if x101 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x101) % 340282366920938463463374607431768211456)) else x100)
  let x103 := (if (env[7]! != 0) then ((x101 + 1) % 18446744073709551616) else x101)
  let x104 := (if ((env[7]! != 0) && ((Nat.land (if x103 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x103) 1) == 1)) then (Nat.xor x102 (if x103 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x103) % 340282366920938463463374607431768211456)) else x102)
  let x105 := (if (env[7]! != 0) then ((x103 + 1) % 18446744073709551616) else x103)
  let x106 := (if ((env[7]! != 0) && ((Nat.land (if x105 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x105) 1) == 1)) then (Nat.xor x104 (if x105 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x105) % 340282366920938463463374607431768211456)) else x104)
  let x107 := (if (env[7]! != 0) then ((x105 + 1) % 18446744073709551616) else x105)
  let x108 := (if ((env[7]! != 0) && ((Nat.land (if x107 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x107) 1) == 1)) then (Nat.xor x106 (if x107 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x107) % 340282366920938463463374607431768211456)) else x106)
  let x109 := (if (env[7]! != 0) then ((x107 + 1) % 18446744073709551616) else x107)
  let x110 := (if ((env[7]! != 0) && ((Nat.land (if x109 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x109) 1) == 1)) then (Nat.xor x108 (if x109 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x109) % 340282366920938463463374607431768211456)) else x108)
  let x111 := (if (env[7]! != 0) then ((x109 + 1) % 18446744073709551616) else x109)
  let x112 := (if ((env[7]! != 0) && ((Nat.land (if x111 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x111) 1) == 1)) then (Nat.xor x110 (if x111 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x111) % 340282366920938463463374607431768211456)) else x110)
  let x113 := (if (env[7]! != 0) then ((x111 + 1) % 18446744073709551616) else x111)
  let x114 := (if ((env[7]! != 0) && ((Nat.land (if x113 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x113) 1) == 1)) then (Nat.xor x112 (if x113 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x113) % 340282366920938463463374607431768211456)) else x112)
  let x115 := (if (env[7]! != 0) then ((x113 + 1) % 18446744073709551616) else x113)
  let x116 := (if ((env[7]! != 0) && ((Nat.land (if x115 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x115) 1) == 1)) then (Nat.xor x114 (if x115 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x115) % 340282366920938463463374607431768211456)) else x114)
  let x117 := (if (env[7]! != 0) then ((x115 + 1) % 18446744073709551616) else x115)
  let x118 := (if ((env[7]! != 0) && ((Nat.land (if x117 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x117) 1) == 1)) then (Nat.xor x116 (if x117 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x117) % 340282366920938463463374607431768211456)) else x116)
  let x119 := (if (env[7]! != 0) then ((x117 + 1) % 18446744073709551616) else x117)
  let x120 := (if ((env[7]! != 0) && ((Nat.land (if x119 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x119) 1) == 1)) then (Nat.xor x118 (if x119 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x119) % 340282366920938463463374607431768211456)) else x118)
  let x121 := (if (env[7]! != 0) then ((x119 + 1) % 18446744073709551616) else x119)
  let x122 := (if ((env[7]! != 0) && ((Nat.land (if x121 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x121) 1) == 1)) then (Nat.xor x120 (if x121 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x121) % 340282366920938463463374607431768211456)) else x120)
  let x123 := (if (env[7]! != 0) then ((x121 + 1) % 18446744073709551616) else x121)
  let x124 := (if ((env[7]! != 0) && ((Nat.land (if x123 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x123) 1) == 1)) then (Nat.xor x122 (if x123 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x123) % 340282366920938463463374607431768211456)) else x122)
  let x125 := (if (env[7]! != 0) then ((x123 + 1) % 18446744073709551616) else x123)
  let x126 := (if ((env[7]! != 0) && ((Nat.land (if x125 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x125) 1) == 1)) then (Nat.xor x124 (if x125 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x125) % 340282366920938463463374607431768211456)) else x124)
  let x127 := (if (env[7]! != 0) then ((x125 + 1) % 18446744073709551616) else x125)
  let x128 := (if ((env[7]! != 0) && ((Nat.land (if x127 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x127) 1) == 1)) then (Nat.xor x126 (if x127 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x127) % 340282366920938463463374607431768211456)) else x126)
  let x129 := (if (env[7]! != 0) then ((x127 + 1) % 18446744073709551616) else x127)
  let x130 := (if ((env[7]! != 0) && ((Nat.land (if x129 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x129) 1) == 1)) then (Nat.xor x128 (if x129 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x129) % 340282366920938463463374607431768211456)) else x128)
  let x131 := (if (env[7]! != 0) then ((x129 + 1) % 18446744073709551616) else x129)
  let x132 := (if ((env[7]! != 0) && ((Nat.land (if x131 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x131) 1) == 1)) then (Nat.xor x130 (if x131 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x131) % 340282366920938463463374607431768211456)) else x130)
  let x133 := (if (env[7]! != 0) then ((x131 + 1) % 18446744073709551616) else x131)
  let x134 := (if ((env[7]! != 0) && ((Nat.land (if x133 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x133) 1) == 1)) then (Nat.xor x132 (if x133 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x133) % 340282366920938463463374607431768211456)) else x132)
  let x135 := (if (env[7]! != 0) then ((x133 + 1) % 18446744073709551616) else x133)
  let x136 := (if ((env[7]! != 0) && ((Nat.land (if x135 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x135) 1) == 1)) then (Nat.xor x134 (if x135 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x135) % 340282366920938463463374607431768211456)) else x134)
  let x137 := (if (env[7]! != 0) then ((x135 + 1) % 18446744073709551616) else x135)
  let x138 := (if ((env[7]! != 0) && ((Nat.land (if x137 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x137) 1) == 1)) then (Nat.xor x136 (if x137 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x137) % 340282366920938463463374607431768211456)) else x136)
  let x139 := (if (env[7]! != 0) then ((x137 + 1) % 18446744073709551616) else x137)
  let x140 := (if ((env[7]! != 0) && ((Nat.land (if x139 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x139) 1) == 1)) then (Nat.xor x138 (if x139 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x139) % 340282366920938463463374607431768211456)) else x138)
  let x141 := (if (env[7]! != 0) then ((x139 + 1) % 18446744073709551616) else x139)
  let x142 := (if ((env[7]! != 0) && ((Nat.land (if x141 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x141) 1) == 1)) then (Nat.xor x140 (if x141 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x141) % 340282366920938463463374607431768211456)) else x140)
  let x143 := (if (env[7]! != 0) then ((x141 + 1) % 18446744073709551616) else x141)
  let x144 := (if ((env[7]! != 0) && ((Nat.land (if x143 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x143) 1) == 1)) then (Nat.xor x142 (if x143 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x143) % 340282366920938463463374607431768211456)) else x142)
  let x145 := (if (env[7]! != 0) then ((x143 + 1) % 18446744073709551616) else x143)
  let x146 := (if ((env[7]! != 0) && ((Nat.land (if x145 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x145) 1) == 1)) then (Nat.xor x144 (if x145 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x145) % 340282366920938463463374607431768211456)) else x144)
  let x147 := (if (env[7]! != 0) then ((x145 + 1) % 18446744073709551616) else x145)
  let x148 := (if ((env[7]! != 0) && ((Nat.land (if x147 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x147) 1) == 1)) then (Nat.xor x146 (if x147 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x147) % 340282366920938463463374607431768211456)) else x146)
  env |>.push x85 |>.push x86 |>.push x87 |>.push x88 |>.push x89 |>.push x90 |>.push x91 |>.push x92 |>.push x93 |>.push x94 |>.push x95 |>.push x96 |>.push x97 |>.push x98 |>.push x99 |>.push x100 |>.push x101 |>.push x102 |>.push x103 |>.push x104 |>.push x105 |>.push x106 |>.push x107 |>.push x108 |>.push x109 |>.push x110 |>.push x111 |>.push x112 |>.push x113 |>.push x114 |>.push x115 |>.push x116 |>.push x117 |>.push x118 |>.push x119 |>.push x120 |>.push x121 |>.push x122 |>.push x123 |>.push x124 |>.push x125 |>.push x126 |>.push x127 |>.push x128 |>.push x129 |>.push x130 |>.push x131 |>.push x132 |>.push x133 |>.push x134 |>.push x135 |>.push x136 |>.push x137 |>.push x138 |>.push x139 |>.push x140 |>.push x141 |>.push x142 |>.push x143 |>.push x144 |>.push x145 |>.push x146 |>.push x147 |>.push x148
private def MultiplierCL_chunk2 (env cseEnv : Array Nat) : Array Nat :=
  let x149 := (if (env[7]! != 0) then (((env[147]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[147]! % 18446744073709551616))
  let x150 := (if ((env[7]! != 0) && ((Nat.land (if x149 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x149) 1) == 1)) then (Nat.xor (env[148]! % 340282366920938463463374607431768211456) (if x149 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x149) % 340282366920938463463374607431768211456)) else (env[148]! % 340282366920938463463374607431768211456))
  let x151 := (if (env[7]! != 0) then ((x149 + 1) % 18446744073709551616) else x149)
  let x152 := (if ((env[7]! != 0) && ((Nat.land (if x151 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x151) 1) == 1)) then (Nat.xor x150 (if x151 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x151) % 340282366920938463463374607431768211456)) else x150)
  let x153 := (if (env[7]! != 0) then ((x151 + 1) % 18446744073709551616) else x151)
  let x154 := (if ((env[7]! != 0) && ((Nat.land (if x153 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x153) 1) == 1)) then (Nat.xor x152 (if x153 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x153) % 340282366920938463463374607431768211456)) else x152)
  let x155 := (if (env[7]! != 0) then ((x153 + 1) % 18446744073709551616) else x153)
  let x156 := (if ((env[7]! != 0) && ((Nat.land (if x155 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x155) 1) == 1)) then (Nat.xor x154 (if x155 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x155) % 340282366920938463463374607431768211456)) else x154)
  let x157 := (if (env[7]! != 0) then ((x155 + 1) % 18446744073709551616) else x155)
  let x158 := (if ((env[7]! != 0) && ((Nat.land (if x157 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x157) 1) == 1)) then (Nat.xor x156 (if x157 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x157) % 340282366920938463463374607431768211456)) else x156)
  let x159 := (if (env[7]! != 0) then ((x157 + 1) % 18446744073709551616) else x157)
  let x160 := (if ((env[7]! != 0) && ((Nat.land (if x159 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x159) 1) == 1)) then (Nat.xor x158 (if x159 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x159) % 340282366920938463463374607431768211456)) else x158)
  let x161 := (if (env[7]! != 0) then ((x159 + 1) % 18446744073709551616) else x159)
  let x162 := (if ((env[7]! != 0) && ((Nat.land (if x161 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x161) 1) == 1)) then (Nat.xor x160 (if x161 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x161) % 340282366920938463463374607431768211456)) else x160)
  let x163 := (if (env[7]! != 0) then ((x161 + 1) % 18446744073709551616) else x161)
  let x164 := (if ((env[7]! != 0) && ((Nat.land (if x163 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x163) 1) == 1)) then (Nat.xor x162 (if x163 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x163) % 340282366920938463463374607431768211456)) else x162)
  let x165 := (if (env[7]! != 0) then ((x163 + 1) % 18446744073709551616) else x163)
  let x166 := (if ((env[7]! != 0) && ((Nat.land (if x165 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x165) 1) == 1)) then (Nat.xor x164 (if x165 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x165) % 340282366920938463463374607431768211456)) else x164)
  let x167 := (if (env[7]! != 0) then ((x165 + 1) % 18446744073709551616) else x165)
  let x168 := (if ((env[7]! != 0) && ((Nat.land (if x167 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x167) 1) == 1)) then (Nat.xor x166 (if x167 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x167) % 340282366920938463463374607431768211456)) else x166)
  let x169 := (if (env[7]! != 0) then ((x167 + 1) % 18446744073709551616) else x167)
  let x170 := (if ((env[7]! != 0) && ((Nat.land (if x169 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x169) 1) == 1)) then (Nat.xor x168 (if x169 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x169) % 340282366920938463463374607431768211456)) else x168)
  let x171 := (if (env[7]! != 0) then ((x169 + 1) % 18446744073709551616) else x169)
  let x172 := (if ((env[7]! != 0) && ((Nat.land (if x171 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x171) 1) == 1)) then (Nat.xor x170 (if x171 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x171) % 340282366920938463463374607431768211456)) else x170)
  let x173 := (if (env[7]! != 0) then ((x171 + 1) % 18446744073709551616) else x171)
  let x174 := (if ((env[7]! != 0) && ((Nat.land (if x173 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x173) 1) == 1)) then (Nat.xor x172 (if x173 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x173) % 340282366920938463463374607431768211456)) else x172)
  let x175 := (if (env[7]! != 0) then ((x173 + 1) % 18446744073709551616) else x173)
  let x176 := (if ((env[7]! != 0) && ((Nat.land (if x175 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x175) 1) == 1)) then (Nat.xor x174 (if x175 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x175) % 340282366920938463463374607431768211456)) else x174)
  let x177 := (if (env[7]! != 0) then ((x175 + 1) % 18446744073709551616) else x175)
  let x178 := (if ((env[7]! != 0) && ((Nat.land (if x177 >= 64 then 0 else (env[48]! % 18446744073709551616) / 2 ^ x177) 1) == 1)) then (Nat.xor x176 (if x177 >= 128 then 0 else ((env[50]! % 340282366920938463463374607431768211456) * 2 ^ x177) % 340282366920938463463374607431768211456)) else x176)
  let x179 := (if (env[7]! != 0) then ((x177 + 1) % 18446744073709551616) else x177)
  let x180 := ((x178 / 18446744073709551616) % 18446744073709551616)
  let x181 := ((x178 / 1) % 18446744073709551616)
  let x182 := (if (env[7]! != 0) then x181 else (env[5]! % 18446744073709551616))
  let x183 := (env[22]! % 18446744073709551616)
  let x184 := (env[23]! % 18446744073709551616)
  let x185 := 0
  let x186 := x183
  let x187 := 0
  let x188 := (if ((env[7]! != 0) && ((Nat.land (if x187 >= 64 then 0 else x184 / 2 ^ x187) 1) == 1)) then (Nat.xor x185 (if x187 >= 128 then 0 else (x186 * 2 ^ x187) % 340282366920938463463374607431768211456)) else x185)
  let x189 := (if (env[7]! != 0) then ((x187 + 1) % 18446744073709551616) else x187)
  let x190 := (if ((env[7]! != 0) && ((Nat.land (if x189 >= 64 then 0 else x184 / 2 ^ x189) 1) == 1)) then (Nat.xor x188 (if x189 >= 128 then 0 else (x186 * 2 ^ x189) % 340282366920938463463374607431768211456)) else x188)
  let x191 := (if (env[7]! != 0) then ((x189 + 1) % 18446744073709551616) else x189)
  let x192 := (if ((env[7]! != 0) && ((Nat.land (if x191 >= 64 then 0 else x184 / 2 ^ x191) 1) == 1)) then (Nat.xor x190 (if x191 >= 128 then 0 else (x186 * 2 ^ x191) % 340282366920938463463374607431768211456)) else x190)
  let x193 := (if (env[7]! != 0) then ((x191 + 1) % 18446744073709551616) else x191)
  let x194 := (if ((env[7]! != 0) && ((Nat.land (if x193 >= 64 then 0 else x184 / 2 ^ x193) 1) == 1)) then (Nat.xor x192 (if x193 >= 128 then 0 else (x186 * 2 ^ x193) % 340282366920938463463374607431768211456)) else x192)
  let x195 := (if (env[7]! != 0) then ((x193 + 1) % 18446744073709551616) else x193)
  let x196 := (if ((env[7]! != 0) && ((Nat.land (if x195 >= 64 then 0 else x184 / 2 ^ x195) 1) == 1)) then (Nat.xor x194 (if x195 >= 128 then 0 else (x186 * 2 ^ x195) % 340282366920938463463374607431768211456)) else x194)
  let x197 := (if (env[7]! != 0) then ((x195 + 1) % 18446744073709551616) else x195)
  let x198 := (if ((env[7]! != 0) && ((Nat.land (if x197 >= 64 then 0 else x184 / 2 ^ x197) 1) == 1)) then (Nat.xor x196 (if x197 >= 128 then 0 else (x186 * 2 ^ x197) % 340282366920938463463374607431768211456)) else x196)
  let x199 := (if (env[7]! != 0) then ((x197 + 1) % 18446744073709551616) else x197)
  let x200 := (if ((env[7]! != 0) && ((Nat.land (if x199 >= 64 then 0 else x184 / 2 ^ x199) 1) == 1)) then (Nat.xor x198 (if x199 >= 128 then 0 else (x186 * 2 ^ x199) % 340282366920938463463374607431768211456)) else x198)
  let x201 := (if (env[7]! != 0) then ((x199 + 1) % 18446744073709551616) else x199)
  let x202 := (if ((env[7]! != 0) && ((Nat.land (if x201 >= 64 then 0 else x184 / 2 ^ x201) 1) == 1)) then (Nat.xor x200 (if x201 >= 128 then 0 else (x186 * 2 ^ x201) % 340282366920938463463374607431768211456)) else x200)
  let x203 := (if (env[7]! != 0) then ((x201 + 1) % 18446744073709551616) else x201)
  let x204 := (if ((env[7]! != 0) && ((Nat.land (if x203 >= 64 then 0 else x184 / 2 ^ x203) 1) == 1)) then (Nat.xor x202 (if x203 >= 128 then 0 else (x186 * 2 ^ x203) % 340282366920938463463374607431768211456)) else x202)
  let x205 := (if (env[7]! != 0) then ((x203 + 1) % 18446744073709551616) else x203)
  let x206 := (if ((env[7]! != 0) && ((Nat.land (if x205 >= 64 then 0 else x184 / 2 ^ x205) 1) == 1)) then (Nat.xor x204 (if x205 >= 128 then 0 else (x186 * 2 ^ x205) % 340282366920938463463374607431768211456)) else x204)
  let x207 := (if (env[7]! != 0) then ((x205 + 1) % 18446744073709551616) else x205)
  let x208 := (if ((env[7]! != 0) && ((Nat.land (if x207 >= 64 then 0 else x184 / 2 ^ x207) 1) == 1)) then (Nat.xor x206 (if x207 >= 128 then 0 else (x186 * 2 ^ x207) % 340282366920938463463374607431768211456)) else x206)
  let x209 := (if (env[7]! != 0) then ((x207 + 1) % 18446744073709551616) else x207)
  let x210 := (if ((env[7]! != 0) && ((Nat.land (if x209 >= 64 then 0 else x184 / 2 ^ x209) 1) == 1)) then (Nat.xor x208 (if x209 >= 128 then 0 else (x186 * 2 ^ x209) % 340282366920938463463374607431768211456)) else x208)
  let x211 := (if (env[7]! != 0) then ((x209 + 1) % 18446744073709551616) else x209)
  let x212 := (if ((env[7]! != 0) && ((Nat.land (if x211 >= 64 then 0 else x184 / 2 ^ x211) 1) == 1)) then (Nat.xor x210 (if x211 >= 128 then 0 else (x186 * 2 ^ x211) % 340282366920938463463374607431768211456)) else x210)
  env |>.push x149 |>.push x150 |>.push x151 |>.push x152 |>.push x153 |>.push x154 |>.push x155 |>.push x156 |>.push x157 |>.push x158 |>.push x159 |>.push x160 |>.push x161 |>.push x162 |>.push x163 |>.push x164 |>.push x165 |>.push x166 |>.push x167 |>.push x168 |>.push x169 |>.push x170 |>.push x171 |>.push x172 |>.push x173 |>.push x174 |>.push x175 |>.push x176 |>.push x177 |>.push x178 |>.push x179 |>.push x180 |>.push x181 |>.push x182 |>.push x183 |>.push x184 |>.push x185 |>.push x186 |>.push x187 |>.push x188 |>.push x189 |>.push x190 |>.push x191 |>.push x192 |>.push x193 |>.push x194 |>.push x195 |>.push x196 |>.push x197 |>.push x198 |>.push x199 |>.push x200 |>.push x201 |>.push x202 |>.push x203 |>.push x204 |>.push x205 |>.push x206 |>.push x207 |>.push x208 |>.push x209 |>.push x210 |>.push x211 |>.push x212
private def MultiplierCL_chunk3 (env cseEnv : Array Nat) : Array Nat :=
  let x213 := (if (env[7]! != 0) then (((env[211]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[211]! % 18446744073709551616))
  let x214 := (if ((env[7]! != 0) && ((Nat.land (if x213 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x213) 1) == 1)) then (Nat.xor (env[212]! % 340282366920938463463374607431768211456) (if x213 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x213) % 340282366920938463463374607431768211456)) else (env[212]! % 340282366920938463463374607431768211456))
  let x215 := (if (env[7]! != 0) then ((x213 + 1) % 18446744073709551616) else x213)
  let x216 := (if ((env[7]! != 0) && ((Nat.land (if x215 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x215) 1) == 1)) then (Nat.xor x214 (if x215 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x215) % 340282366920938463463374607431768211456)) else x214)
  let x217 := (if (env[7]! != 0) then ((x215 + 1) % 18446744073709551616) else x215)
  let x218 := (if ((env[7]! != 0) && ((Nat.land (if x217 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x217) 1) == 1)) then (Nat.xor x216 (if x217 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x217) % 340282366920938463463374607431768211456)) else x216)
  let x219 := (if (env[7]! != 0) then ((x217 + 1) % 18446744073709551616) else x217)
  let x220 := (if ((env[7]! != 0) && ((Nat.land (if x219 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x219) 1) == 1)) then (Nat.xor x218 (if x219 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x219) % 340282366920938463463374607431768211456)) else x218)
  let x221 := (if (env[7]! != 0) then ((x219 + 1) % 18446744073709551616) else x219)
  let x222 := (if ((env[7]! != 0) && ((Nat.land (if x221 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x221) 1) == 1)) then (Nat.xor x220 (if x221 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x221) % 340282366920938463463374607431768211456)) else x220)
  let x223 := (if (env[7]! != 0) then ((x221 + 1) % 18446744073709551616) else x221)
  let x224 := (if ((env[7]! != 0) && ((Nat.land (if x223 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x223) 1) == 1)) then (Nat.xor x222 (if x223 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x223) % 340282366920938463463374607431768211456)) else x222)
  let x225 := (if (env[7]! != 0) then ((x223 + 1) % 18446744073709551616) else x223)
  let x226 := (if ((env[7]! != 0) && ((Nat.land (if x225 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x225) 1) == 1)) then (Nat.xor x224 (if x225 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x225) % 340282366920938463463374607431768211456)) else x224)
  let x227 := (if (env[7]! != 0) then ((x225 + 1) % 18446744073709551616) else x225)
  let x228 := (if ((env[7]! != 0) && ((Nat.land (if x227 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x227) 1) == 1)) then (Nat.xor x226 (if x227 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x227) % 340282366920938463463374607431768211456)) else x226)
  let x229 := (if (env[7]! != 0) then ((x227 + 1) % 18446744073709551616) else x227)
  let x230 := (if ((env[7]! != 0) && ((Nat.land (if x229 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x229) 1) == 1)) then (Nat.xor x228 (if x229 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x229) % 340282366920938463463374607431768211456)) else x228)
  let x231 := (if (env[7]! != 0) then ((x229 + 1) % 18446744073709551616) else x229)
  let x232 := (if ((env[7]! != 0) && ((Nat.land (if x231 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x231) 1) == 1)) then (Nat.xor x230 (if x231 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x231) % 340282366920938463463374607431768211456)) else x230)
  let x233 := (if (env[7]! != 0) then ((x231 + 1) % 18446744073709551616) else x231)
  let x234 := (if ((env[7]! != 0) && ((Nat.land (if x233 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x233) 1) == 1)) then (Nat.xor x232 (if x233 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x233) % 340282366920938463463374607431768211456)) else x232)
  let x235 := (if (env[7]! != 0) then ((x233 + 1) % 18446744073709551616) else x233)
  let x236 := (if ((env[7]! != 0) && ((Nat.land (if x235 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x235) 1) == 1)) then (Nat.xor x234 (if x235 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x235) % 340282366920938463463374607431768211456)) else x234)
  let x237 := (if (env[7]! != 0) then ((x235 + 1) % 18446744073709551616) else x235)
  let x238 := (if ((env[7]! != 0) && ((Nat.land (if x237 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x237) 1) == 1)) then (Nat.xor x236 (if x237 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x237) % 340282366920938463463374607431768211456)) else x236)
  let x239 := (if (env[7]! != 0) then ((x237 + 1) % 18446744073709551616) else x237)
  let x240 := (if ((env[7]! != 0) && ((Nat.land (if x239 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x239) 1) == 1)) then (Nat.xor x238 (if x239 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x239) % 340282366920938463463374607431768211456)) else x238)
  let x241 := (if (env[7]! != 0) then ((x239 + 1) % 18446744073709551616) else x239)
  let x242 := (if ((env[7]! != 0) && ((Nat.land (if x241 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x241) 1) == 1)) then (Nat.xor x240 (if x241 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x241) % 340282366920938463463374607431768211456)) else x240)
  let x243 := (if (env[7]! != 0) then ((x241 + 1) % 18446744073709551616) else x241)
  let x244 := (if ((env[7]! != 0) && ((Nat.land (if x243 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x243) 1) == 1)) then (Nat.xor x242 (if x243 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x243) % 340282366920938463463374607431768211456)) else x242)
  let x245 := (if (env[7]! != 0) then ((x243 + 1) % 18446744073709551616) else x243)
  let x246 := (if ((env[7]! != 0) && ((Nat.land (if x245 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x245) 1) == 1)) then (Nat.xor x244 (if x245 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x245) % 340282366920938463463374607431768211456)) else x244)
  let x247 := (if (env[7]! != 0) then ((x245 + 1) % 18446744073709551616) else x245)
  let x248 := (if ((env[7]! != 0) && ((Nat.land (if x247 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x247) 1) == 1)) then (Nat.xor x246 (if x247 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x247) % 340282366920938463463374607431768211456)) else x246)
  let x249 := (if (env[7]! != 0) then ((x247 + 1) % 18446744073709551616) else x247)
  let x250 := (if ((env[7]! != 0) && ((Nat.land (if x249 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x249) 1) == 1)) then (Nat.xor x248 (if x249 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x249) % 340282366920938463463374607431768211456)) else x248)
  let x251 := (if (env[7]! != 0) then ((x249 + 1) % 18446744073709551616) else x249)
  let x252 := (if ((env[7]! != 0) && ((Nat.land (if x251 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x251) 1) == 1)) then (Nat.xor x250 (if x251 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x251) % 340282366920938463463374607431768211456)) else x250)
  let x253 := (if (env[7]! != 0) then ((x251 + 1) % 18446744073709551616) else x251)
  let x254 := (if ((env[7]! != 0) && ((Nat.land (if x253 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x253) 1) == 1)) then (Nat.xor x252 (if x253 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x253) % 340282366920938463463374607431768211456)) else x252)
  let x255 := (if (env[7]! != 0) then ((x253 + 1) % 18446744073709551616) else x253)
  let x256 := (if ((env[7]! != 0) && ((Nat.land (if x255 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x255) 1) == 1)) then (Nat.xor x254 (if x255 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x255) % 340282366920938463463374607431768211456)) else x254)
  let x257 := (if (env[7]! != 0) then ((x255 + 1) % 18446744073709551616) else x255)
  let x258 := (if ((env[7]! != 0) && ((Nat.land (if x257 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x257) 1) == 1)) then (Nat.xor x256 (if x257 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x257) % 340282366920938463463374607431768211456)) else x256)
  let x259 := (if (env[7]! != 0) then ((x257 + 1) % 18446744073709551616) else x257)
  let x260 := (if ((env[7]! != 0) && ((Nat.land (if x259 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x259) 1) == 1)) then (Nat.xor x258 (if x259 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x259) % 340282366920938463463374607431768211456)) else x258)
  let x261 := (if (env[7]! != 0) then ((x259 + 1) % 18446744073709551616) else x259)
  let x262 := (if ((env[7]! != 0) && ((Nat.land (if x261 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x261) 1) == 1)) then (Nat.xor x260 (if x261 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x261) % 340282366920938463463374607431768211456)) else x260)
  let x263 := (if (env[7]! != 0) then ((x261 + 1) % 18446744073709551616) else x261)
  let x264 := (if ((env[7]! != 0) && ((Nat.land (if x263 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x263) 1) == 1)) then (Nat.xor x262 (if x263 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x263) % 340282366920938463463374607431768211456)) else x262)
  let x265 := (if (env[7]! != 0) then ((x263 + 1) % 18446744073709551616) else x263)
  let x266 := (if ((env[7]! != 0) && ((Nat.land (if x265 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x265) 1) == 1)) then (Nat.xor x264 (if x265 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x265) % 340282366920938463463374607431768211456)) else x264)
  let x267 := (if (env[7]! != 0) then ((x265 + 1) % 18446744073709551616) else x265)
  let x268 := (if ((env[7]! != 0) && ((Nat.land (if x267 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x267) 1) == 1)) then (Nat.xor x266 (if x267 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x267) % 340282366920938463463374607431768211456)) else x266)
  let x269 := (if (env[7]! != 0) then ((x267 + 1) % 18446744073709551616) else x267)
  let x270 := (if ((env[7]! != 0) && ((Nat.land (if x269 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x269) 1) == 1)) then (Nat.xor x268 (if x269 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x269) % 340282366920938463463374607431768211456)) else x268)
  let x271 := (if (env[7]! != 0) then ((x269 + 1) % 18446744073709551616) else x269)
  let x272 := (if ((env[7]! != 0) && ((Nat.land (if x271 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x271) 1) == 1)) then (Nat.xor x270 (if x271 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x271) % 340282366920938463463374607431768211456)) else x270)
  let x273 := (if (env[7]! != 0) then ((x271 + 1) % 18446744073709551616) else x271)
  let x274 := (if ((env[7]! != 0) && ((Nat.land (if x273 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x273) 1) == 1)) then (Nat.xor x272 (if x273 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x273) % 340282366920938463463374607431768211456)) else x272)
  let x275 := (if (env[7]! != 0) then ((x273 + 1) % 18446744073709551616) else x273)
  let x276 := (if ((env[7]! != 0) && ((Nat.land (if x275 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x275) 1) == 1)) then (Nat.xor x274 (if x275 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x275) % 340282366920938463463374607431768211456)) else x274)
  env |>.push x213 |>.push x214 |>.push x215 |>.push x216 |>.push x217 |>.push x218 |>.push x219 |>.push x220 |>.push x221 |>.push x222 |>.push x223 |>.push x224 |>.push x225 |>.push x226 |>.push x227 |>.push x228 |>.push x229 |>.push x230 |>.push x231 |>.push x232 |>.push x233 |>.push x234 |>.push x235 |>.push x236 |>.push x237 |>.push x238 |>.push x239 |>.push x240 |>.push x241 |>.push x242 |>.push x243 |>.push x244 |>.push x245 |>.push x246 |>.push x247 |>.push x248 |>.push x249 |>.push x250 |>.push x251 |>.push x252 |>.push x253 |>.push x254 |>.push x255 |>.push x256 |>.push x257 |>.push x258 |>.push x259 |>.push x260 |>.push x261 |>.push x262 |>.push x263 |>.push x264 |>.push x265 |>.push x266 |>.push x267 |>.push x268 |>.push x269 |>.push x270 |>.push x271 |>.push x272 |>.push x273 |>.push x274 |>.push x275 |>.push x276
private def MultiplierCL_chunk4 (env cseEnv : Array Nat) : Array Nat :=
  let x277 := (if (env[7]! != 0) then (((env[275]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[275]! % 18446744073709551616))
  let x278 := (if ((env[7]! != 0) && ((Nat.land (if x277 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x277) 1) == 1)) then (Nat.xor (env[276]! % 340282366920938463463374607431768211456) (if x277 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x277) % 340282366920938463463374607431768211456)) else (env[276]! % 340282366920938463463374607431768211456))
  let x279 := (if (env[7]! != 0) then ((x277 + 1) % 18446744073709551616) else x277)
  let x280 := (if ((env[7]! != 0) && ((Nat.land (if x279 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x279) 1) == 1)) then (Nat.xor x278 (if x279 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x279) % 340282366920938463463374607431768211456)) else x278)
  let x281 := (if (env[7]! != 0) then ((x279 + 1) % 18446744073709551616) else x279)
  let x282 := (if ((env[7]! != 0) && ((Nat.land (if x281 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x281) 1) == 1)) then (Nat.xor x280 (if x281 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x281) % 340282366920938463463374607431768211456)) else x280)
  let x283 := (if (env[7]! != 0) then ((x281 + 1) % 18446744073709551616) else x281)
  let x284 := (if ((env[7]! != 0) && ((Nat.land (if x283 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x283) 1) == 1)) then (Nat.xor x282 (if x283 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x283) % 340282366920938463463374607431768211456)) else x282)
  let x285 := (if (env[7]! != 0) then ((x283 + 1) % 18446744073709551616) else x283)
  let x286 := (if ((env[7]! != 0) && ((Nat.land (if x285 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x285) 1) == 1)) then (Nat.xor x284 (if x285 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x285) % 340282366920938463463374607431768211456)) else x284)
  let x287 := (if (env[7]! != 0) then ((x285 + 1) % 18446744073709551616) else x285)
  let x288 := (if ((env[7]! != 0) && ((Nat.land (if x287 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x287) 1) == 1)) then (Nat.xor x286 (if x287 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x287) % 340282366920938463463374607431768211456)) else x286)
  let x289 := (if (env[7]! != 0) then ((x287 + 1) % 18446744073709551616) else x287)
  let x290 := (if ((env[7]! != 0) && ((Nat.land (if x289 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x289) 1) == 1)) then (Nat.xor x288 (if x289 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x289) % 340282366920938463463374607431768211456)) else x288)
  let x291 := (if (env[7]! != 0) then ((x289 + 1) % 18446744073709551616) else x289)
  let x292 := (if ((env[7]! != 0) && ((Nat.land (if x291 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x291) 1) == 1)) then (Nat.xor x290 (if x291 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x291) % 340282366920938463463374607431768211456)) else x290)
  let x293 := (if (env[7]! != 0) then ((x291 + 1) % 18446744073709551616) else x291)
  let x294 := (if ((env[7]! != 0) && ((Nat.land (if x293 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x293) 1) == 1)) then (Nat.xor x292 (if x293 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x293) % 340282366920938463463374607431768211456)) else x292)
  let x295 := (if (env[7]! != 0) then ((x293 + 1) % 18446744073709551616) else x293)
  let x296 := (if ((env[7]! != 0) && ((Nat.land (if x295 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x295) 1) == 1)) then (Nat.xor x294 (if x295 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x295) % 340282366920938463463374607431768211456)) else x294)
  let x297 := (if (env[7]! != 0) then ((x295 + 1) % 18446744073709551616) else x295)
  let x298 := (if ((env[7]! != 0) && ((Nat.land (if x297 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x297) 1) == 1)) then (Nat.xor x296 (if x297 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x297) % 340282366920938463463374607431768211456)) else x296)
  let x299 := (if (env[7]! != 0) then ((x297 + 1) % 18446744073709551616) else x297)
  let x300 := (if ((env[7]! != 0) && ((Nat.land (if x299 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x299) 1) == 1)) then (Nat.xor x298 (if x299 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x299) % 340282366920938463463374607431768211456)) else x298)
  let x301 := (if (env[7]! != 0) then ((x299 + 1) % 18446744073709551616) else x299)
  let x302 := (if ((env[7]! != 0) && ((Nat.land (if x301 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x301) 1) == 1)) then (Nat.xor x300 (if x301 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x301) % 340282366920938463463374607431768211456)) else x300)
  let x303 := (if (env[7]! != 0) then ((x301 + 1) % 18446744073709551616) else x301)
  let x304 := (if ((env[7]! != 0) && ((Nat.land (if x303 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x303) 1) == 1)) then (Nat.xor x302 (if x303 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x303) % 340282366920938463463374607431768211456)) else x302)
  let x305 := (if (env[7]! != 0) then ((x303 + 1) % 18446744073709551616) else x303)
  let x306 := (if ((env[7]! != 0) && ((Nat.land (if x305 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x305) 1) == 1)) then (Nat.xor x304 (if x305 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x305) % 340282366920938463463374607431768211456)) else x304)
  let x307 := (if (env[7]! != 0) then ((x305 + 1) % 18446744073709551616) else x305)
  let x308 := (if ((env[7]! != 0) && ((Nat.land (if x307 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x307) 1) == 1)) then (Nat.xor x306 (if x307 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x307) % 340282366920938463463374607431768211456)) else x306)
  let x309 := (if (env[7]! != 0) then ((x307 + 1) % 18446744073709551616) else x307)
  let x310 := (if ((env[7]! != 0) && ((Nat.land (if x309 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x309) 1) == 1)) then (Nat.xor x308 (if x309 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x309) % 340282366920938463463374607431768211456)) else x308)
  let x311 := (if (env[7]! != 0) then ((x309 + 1) % 18446744073709551616) else x309)
  let x312 := (if ((env[7]! != 0) && ((Nat.land (if x311 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x311) 1) == 1)) then (Nat.xor x310 (if x311 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x311) % 340282366920938463463374607431768211456)) else x310)
  let x313 := (if (env[7]! != 0) then ((x311 + 1) % 18446744073709551616) else x311)
  let x314 := (if ((env[7]! != 0) && ((Nat.land (if x313 >= 64 then 0 else (env[184]! % 18446744073709551616) / 2 ^ x313) 1) == 1)) then (Nat.xor x312 (if x313 >= 128 then 0 else ((env[186]! % 340282366920938463463374607431768211456) * 2 ^ x313) % 340282366920938463463374607431768211456)) else x312)
  let x315 := (if (env[7]! != 0) then ((x313 + 1) % 18446744073709551616) else x313)
  let x316 := (if (env[7]! != 0) then ((x314 / 9223372036854775808) % 18446744073709551616) else (env[6]! % 18446744073709551616))
  let x317 := (if (env[7]! != 0) then (env[25]! % 256) else (env[1]! % 256))
  let x318 := (if (env[7]! != 0) then (env[24]! % 4) else (env[2]! % 4))
  let x319 := (if (env[7]! != 0) then true else (env[0]! != 0))
  let x320 := (if (!(env[7]! != 0)) then false else x319)
  let x321 := (if (env[21]! != 0) then false else (env[7]! != 0))
  let x322 := (if (env[21]! != 0) then false else (env[21]! != 0))
  let x323 := (env[15]! % 18446744073709551616)
  let x324 := (env[16]! % 18446744073709551616)
  let x325 := (env[17]! % 4)
  let x326 := (env[14]! % 256)
  let x327 := (if (env[13]! != 0) then true else x321)
  let x328 := (if (env[13]! != 0) then false else x322)
  let x329 := (if (env[13]! != 0) then x323 else (env[10]! % 18446744073709551616))
  let x330 := (if (env[13]! != 0) then x324 else (env[11]! % 18446744073709551616))
  let x331 := (if (env[13]! != 0) then x325 else (env[12]! % 4))
  let x332 := (if (env[13]! != 0) then x326 else (env[9]! % 256))
  env |>.push x277 |>.push x278 |>.push x279 |>.push x280 |>.push x281 |>.push x282 |>.push x283 |>.push x284 |>.push x285 |>.push x286 |>.push x287 |>.push x288 |>.push x289 |>.push x290 |>.push x291 |>.push x292 |>.push x293 |>.push x294 |>.push x295 |>.push x296 |>.push x297 |>.push x298 |>.push x299 |>.push x300 |>.push x301 |>.push x302 |>.push x303 |>.push x304 |>.push x305 |>.push x306 |>.push x307 |>.push x308 |>.push x309 |>.push x310 |>.push x311 |>.push x312 |>.push x313 |>.push x314 |>.push x315 |>.push x316 |>.push x317 |>.push x318 |>.push (if x319 then 1 else 0) |>.push (if x320 then 1 else 0) |>.push (if x321 then 1 else 0) |>.push (if x322 then 1 else 0) |>.push x323 |>.push x324 |>.push x325 |>.push x326 |>.push (if x327 then 1 else 0) |>.push (if x328 then 1 else 0) |>.push x329 |>.push x330 |>.push x331 |>.push x332
def MultiplierCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := MultiplierCL_cse env
  let env := MultiplierCL_chunk0 env cseEnv
  let env := MultiplierCL_chunk1 env cseEnv
  let env := MultiplierCL_chunk2 env cseEnv
  let env := MultiplierCL_chunk3 env cseEnv
  let env := MultiplierCL_chunk4 env cseEnv
  let cse0 := ((env[7]! != 0) && (64 > 64))
  let cse1 := (((64 + 18446744073709551616 - 1) % 18446744073709551616) >= 64)
  let cse2 := ((env[7]! != 0) && (0 > 64))
  let cse3 := (((env[317]! % 256) == 1) || ((env[317]! % 256) == 3) || ((env[317]! % 256) == 2))
  let cse4 := (!cse3)
  ([(if (env[320]! != 0) then 1 else 0), (env[317]! % 256), (env[318]! % 4), (env[43]! % 18446744073709551616), (env[44]! % 18446744073709551616), (env[182]! % 18446744073709551616), (env[316]! % 18446744073709551616), (if (env[327]! != 0) then 1 else 0), (if (env[328]! != 0) then 1 else 0), (env[332]! % 256), (env[329]! % 18446744073709551616), (env[330]! % 18446744073709551616), (env[331]! % 4)], [(if (env[18]! != 0) then (if ((env[18]! != 0) && cse4 && (!((env[317]! % 256) == 5)) && (!((env[317]! % 256) == 6)) && (!((env[317]! % 256) == 7)) && (!((env[317]! % 256) == 4)) && ((env[317]! % 256) == 0)) then (env[44]! % 18446744073709551616) else (if ((env[18]! != 0) && cse4 && (!((env[317]! % 256) == 5)) && (!((env[317]! % 256) == 6)) && (!((env[317]! % 256) == 7)) && ((env[317]! % 256) == 4)) then (sextW 32 64 (((env[44]! % 18446744073709551616) / 1) % 4294967296)) else (if ((env[18]! != 0) && cse4 && (!((env[317]! % 256) == 5)) && (!((env[317]! % 256) == 6)) && ((env[317]! % 256) == 7)) then (env[316]! % 18446744073709551616) else (if ((env[18]! != 0) && cse4 && (!((env[317]! % 256) == 5)) && ((env[317]! % 256) == 6)) then (if 1 >= 64 then 0 else (env[316]! % 18446744073709551616) / 2 ^ 1) else (if ((env[18]! != 0) && cse4 && ((env[317]! % 256) == 5)) then (env[182]! % 18446744073709551616) else (if ((env[18]! != 0) && cse3) then (env[43]! % 18446744073709551616) else 0)))))) else 0), (if (env[19]! != 0) then (env[318]! % 4) else 0), (if (if (env[20]! != 0) then (env[320]! != 0) else false) then 1 else 0)], [(if (((env[7]! != 0) && (env[32]! != 0) && cse1) || ((env[7]! != 0) && (env[33]! != 0) && cse1) || cse0 || cse2 || ((env[7]! != 0) && ((env[51]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[53]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[55]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[57]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[59]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[61]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[63]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[65]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[67]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[69]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[71]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[73]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[75]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[77]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[79]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[81]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[83]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[85]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[87]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[89]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[91]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[93]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[95]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[97]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[99]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[101]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[103]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[105]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[107]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[109]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[111]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[113]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[115]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[117]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[119]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[121]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[123]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[125]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[127]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[129]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[131]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[133]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[135]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[137]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[139]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[141]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[143]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[145]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[147]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[149]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[151]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[153]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[155]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[157]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[159]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[161]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[163]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[165]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[167]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[169]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[171]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[173]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[175]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[177]! % 18446744073709551616) >= 64)) || cse0 || cse2 || ((env[7]! != 0) && ((env[187]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[189]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[191]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[193]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[195]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[197]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[199]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[201]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[203]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[205]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[207]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[209]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[211]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[213]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[215]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[217]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[219]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[221]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[223]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[225]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[227]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[229]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[231]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[233]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[235]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[237]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[239]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[241]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[243]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[245]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[247]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[249]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[251]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[253]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[255]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[257]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[259]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[261]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[263]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[265]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[267]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[269]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[271]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[273]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[275]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[277]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[279]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[281]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[283]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[285]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[287]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[289]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[291]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[293]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[295]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[297]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[299]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[301]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[303]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[305]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[307]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[309]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[311]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && ((env[313]! % 18446744073709551616) >= 64)) || ((env[7]! != 0) && (((64 + 18446744073709551616 - 1) % 18446744073709551616) > 64)) || ((env[18]! != 0) && cse4 && (!((env[317]! % 256) == 5)) && (!((env[317]! % 256) == 6)) && (!((env[317]! % 256) == 7)) && ((env[317]! % 256) == 4) && (0 > 32))) then 1 else 0), (if (((env[7]! != 0) && ((((env[51]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[51]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[53]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[53]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[55]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[55]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[57]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[57]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[59]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[59]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[61]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[61]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[63]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[63]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[65]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[65]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[67]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[67]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[69]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[69]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[71]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[71]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[73]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[73]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[75]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[75]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[77]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[77]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[79]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[79]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[81]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[81]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[83]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[83]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[85]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[85]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[87]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[87]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[89]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[89]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[91]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[91]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[93]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[93]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[95]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[95]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[97]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[97]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[99]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[99]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[101]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[101]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[103]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[103]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[105]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[105]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[107]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[107]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[109]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[109]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[111]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[111]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[113]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[113]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[115]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[115]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[117]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[117]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[119]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[119]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[121]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[121]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[123]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[123]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[125]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[125]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[127]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[127]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[129]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[129]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[131]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[131]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[133]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[133]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[135]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[135]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[137]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[137]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[139]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[139]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[141]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[141]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[143]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[143]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[145]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[145]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[147]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[147]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[149]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[149]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[151]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[151]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[153]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[153]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[155]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[155]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[157]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[157]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[159]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[159]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[161]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[161]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[163]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[163]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[165]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[165]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[167]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[167]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[169]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[169]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[171]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[171]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[173]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[173]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[175]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[175]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[177]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[177]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[187]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[187]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[189]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[189]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[191]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[191]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[193]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[193]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[195]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[195]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[197]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[197]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[199]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[199]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[201]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[201]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[203]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[203]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[205]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[205]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[207]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[207]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[209]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[209]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[211]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[211]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[213]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[213]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[215]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[215]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[217]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[217]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[219]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[219]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[221]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[221]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[223]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[223]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[225]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[225]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[227]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[227]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[229]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[229]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[231]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[231]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[233]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[233]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[235]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[235]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[237]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[237]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[239]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[239]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[241]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[241]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[243]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[243]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[245]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[245]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[247]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[247]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[249]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[249]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[251]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[251]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[253]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[253]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[255]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[255]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[257]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[257]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[259]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[259]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[261]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[261]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[263]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[263]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[265]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[265]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[267]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[267]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[269]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[269]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[271]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[271]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[273]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[273]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[275]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[275]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[277]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[277]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[279]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[279]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[281]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[281]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[283]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[283]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[285]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[285]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[287]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[287]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[289]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[289]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[291]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[291]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[293]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[293]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[295]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[295]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[297]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[297]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[299]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[299]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[301]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[301]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[303]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[303]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[305]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[305]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[307]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[307]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[309]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[309]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[311]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[311]! % 18446744073709551616))) || ((env[7]! != 0) && ((((env[313]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[313]! % 18446744073709551616)))) then 1 else 0), (if (((env[7]! != 0) && ((!(env[7]! != 0)) || (env[8]! != 0))) || ((env[13]! != 0) && (env[321]! != 0) && (!(env[322]! != 0)))) then 1 else 0)], (((!(env[13]! != 0)) || (!(env[321]! != 0)) || (env[322]! != 0))))
private def MultiplierCL_commitBody_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x21 := (if (reads[7]! != 0) then true else (reads[8]! != 0))
  let x22 := (reads[10]! % 18446744073709551616)
  let x23 := (reads[11]! % 18446744073709551616)
  let x24 := (reads[12]! % 4)
  let x25 := (reads[9]! % 256)
  let x26 := ((reads[7]! != 0) && (x25 == 1))
  let x27 := (if x26 then true else false)
  let x28 := ((reads[7]! != 0) && (!(x25 == 1)) && (x25 == 2))
  let x29 := ((reads[7]! != 0) && (!(x25 == 1)) && (!(x25 == 2)))
  let x30 := (if x29 then false else (if x28 then true else x27))
  let x31 := (if x29 then false else (if x28 then false else x27))
  let x32 := x30
  let x33 := x31
  let x34 := x22
  let x35 := x23
  let x36 := x34
  let x37 := x35
  let x38 := ((x36 * x37) % 340282366920938463463374607431768211456)
  let x39 := (if ((reads[7]! != 0) && x32 && ((Nat.land (if ((64 + 18446744073709551616 - 1) % 18446744073709551616) >= 64 then 0 else x34 / 2 ^ ((64 + 18446744073709551616 - 1) % 18446744073709551616)) 1) == 1)) then ((x38 + 340282366920938463463374607431768211456 - (if 64 >= 128 then 0 else (x37 * 2 ^ 64) % 340282366920938463463374607431768211456)) % 340282366920938463463374607431768211456) else x38)
  let x40 := (if ((reads[7]! != 0) && x33 && ((Nat.land (if ((64 + 18446744073709551616 - 1) % 18446744073709551616) >= 64 then 0 else x35 / 2 ^ ((64 + 18446744073709551616 - 1) % 18446744073709551616)) 1) == 1)) then ((x39 + 340282366920938463463374607431768211456 - (if 64 >= 128 then 0 else (x36 * 2 ^ 64) % 340282366920938463463374607431768211456)) % 340282366920938463463374607431768211456) else x39)
  let x41 := ((x40 / 18446744073709551616) % 18446744073709551616)
  let x42 := ((x40 / 1) % 18446744073709551616)
  let x43 := (if (reads[7]! != 0) then x41 else (reads[3]! % 18446744073709551616))
  let x44 := (if (reads[7]! != 0) then x42 else (reads[4]! % 18446744073709551616))
  let x45 := x22
  let x46 := x23
  let x47 := x45
  let x48 := x46
  let x49 := 0
  let x50 := x47
  let x51 := 0
  let x52 := (if ((reads[7]! != 0) && ((Nat.land (if x51 >= 64 then 0 else x48 / 2 ^ x51) 1) == 1)) then (Nat.xor x49 (if x51 >= 128 then 0 else (x50 * 2 ^ x51) % 340282366920938463463374607431768211456)) else x49)
  let x53 := (if (reads[7]! != 0) then ((x51 + 1) % 18446744073709551616) else x51)
  let x54 := (if ((reads[7]! != 0) && ((Nat.land (if x53 >= 64 then 0 else x48 / 2 ^ x53) 1) == 1)) then (Nat.xor x52 (if x53 >= 128 then 0 else (x50 * 2 ^ x53) % 340282366920938463463374607431768211456)) else x52)
  let x55 := (if (reads[7]! != 0) then ((x53 + 1) % 18446744073709551616) else x53)
  let x56 := (if ((reads[7]! != 0) && ((Nat.land (if x55 >= 64 then 0 else x48 / 2 ^ x55) 1) == 1)) then (Nat.xor x54 (if x55 >= 128 then 0 else (x50 * 2 ^ x55) % 340282366920938463463374607431768211456)) else x54)
  let x57 := (if (reads[7]! != 0) then ((x55 + 1) % 18446744073709551616) else x55)
  let x58 := (if ((reads[7]! != 0) && ((Nat.land (if x57 >= 64 then 0 else x48 / 2 ^ x57) 1) == 1)) then (Nat.xor x56 (if x57 >= 128 then 0 else (x50 * 2 ^ x57) % 340282366920938463463374607431768211456)) else x56)
  let x59 := (if (reads[7]! != 0) then ((x57 + 1) % 18446744073709551616) else x57)
  let x60 := (if ((reads[7]! != 0) && ((Nat.land (if x59 >= 64 then 0 else x48 / 2 ^ x59) 1) == 1)) then (Nat.xor x58 (if x59 >= 128 then 0 else (x50 * 2 ^ x59) % 340282366920938463463374607431768211456)) else x58)
  let x61 := (if (reads[7]! != 0) then ((x59 + 1) % 18446744073709551616) else x59)
  let x62 := (if ((reads[7]! != 0) && ((Nat.land (if x61 >= 64 then 0 else x48 / 2 ^ x61) 1) == 1)) then (Nat.xor x60 (if x61 >= 128 then 0 else (x50 * 2 ^ x61) % 340282366920938463463374607431768211456)) else x60)
  let x63 := (if (reads[7]! != 0) then ((x61 + 1) % 18446744073709551616) else x61)
  let x64 := (if ((reads[7]! != 0) && ((Nat.land (if x63 >= 64 then 0 else x48 / 2 ^ x63) 1) == 1)) then (Nat.xor x62 (if x63 >= 128 then 0 else (x50 * 2 ^ x63) % 340282366920938463463374607431768211456)) else x62)
  let x65 := (if (reads[7]! != 0) then ((x63 + 1) % 18446744073709551616) else x63)
  let x66 := (if ((reads[7]! != 0) && ((Nat.land (if x65 >= 64 then 0 else x48 / 2 ^ x65) 1) == 1)) then (Nat.xor x64 (if x65 >= 128 then 0 else (x50 * 2 ^ x65) % 340282366920938463463374607431768211456)) else x64)
  let x67 := (if (reads[7]! != 0) then ((x65 + 1) % 18446744073709551616) else x65)
  let x68 := (if ((reads[7]! != 0) && ((Nat.land (if x67 >= 64 then 0 else x48 / 2 ^ x67) 1) == 1)) then (Nat.xor x66 (if x67 >= 128 then 0 else (x50 * 2 ^ x67) % 340282366920938463463374607431768211456)) else x66)
  env |>.push (if x21 then 1 else 0) |>.push x22 |>.push x23 |>.push x24 |>.push x25 |>.push (if x26 then 1 else 0) |>.push (if x27 then 1 else 0) |>.push (if x28 then 1 else 0) |>.push (if x29 then 1 else 0) |>.push (if x30 then 1 else 0) |>.push (if x31 then 1 else 0) |>.push (if x32 then 1 else 0) |>.push (if x33 then 1 else 0) |>.push x34 |>.push x35 |>.push x36 |>.push x37 |>.push x38 |>.push x39 |>.push x40 |>.push x41 |>.push x42 |>.push x43 |>.push x44 |>.push x45 |>.push x46 |>.push x47 |>.push x48 |>.push x49 |>.push x50 |>.push x51 |>.push x52 |>.push x53 |>.push x54 |>.push x55 |>.push x56 |>.push x57 |>.push x58 |>.push x59 |>.push x60 |>.push x61 |>.push x62 |>.push x63 |>.push x64 |>.push x65 |>.push x66 |>.push x67 |>.push x68
private def MultiplierCL_commitBody_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x69 := (if (reads[7]! != 0) then (((env[46]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[46]! % 18446744073709551616))
  let x70 := (if ((reads[7]! != 0) && ((Nat.land (if x69 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x69) 1) == 1)) then (Nat.xor (env[47]! % 340282366920938463463374607431768211456) (if x69 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x69) % 340282366920938463463374607431768211456)) else (env[47]! % 340282366920938463463374607431768211456))
  let x71 := (if (reads[7]! != 0) then ((x69 + 1) % 18446744073709551616) else x69)
  let x72 := (if ((reads[7]! != 0) && ((Nat.land (if x71 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x71) 1) == 1)) then (Nat.xor x70 (if x71 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x71) % 340282366920938463463374607431768211456)) else x70)
  let x73 := (if (reads[7]! != 0) then ((x71 + 1) % 18446744073709551616) else x71)
  let x74 := (if ((reads[7]! != 0) && ((Nat.land (if x73 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x73) 1) == 1)) then (Nat.xor x72 (if x73 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x73) % 340282366920938463463374607431768211456)) else x72)
  let x75 := (if (reads[7]! != 0) then ((x73 + 1) % 18446744073709551616) else x73)
  let x76 := (if ((reads[7]! != 0) && ((Nat.land (if x75 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x75) 1) == 1)) then (Nat.xor x74 (if x75 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x75) % 340282366920938463463374607431768211456)) else x74)
  let x77 := (if (reads[7]! != 0) then ((x75 + 1) % 18446744073709551616) else x75)
  let x78 := (if ((reads[7]! != 0) && ((Nat.land (if x77 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x77) 1) == 1)) then (Nat.xor x76 (if x77 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x77) % 340282366920938463463374607431768211456)) else x76)
  let x79 := (if (reads[7]! != 0) then ((x77 + 1) % 18446744073709551616) else x77)
  let x80 := (if ((reads[7]! != 0) && ((Nat.land (if x79 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x79) 1) == 1)) then (Nat.xor x78 (if x79 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x79) % 340282366920938463463374607431768211456)) else x78)
  let x81 := (if (reads[7]! != 0) then ((x79 + 1) % 18446744073709551616) else x79)
  let x82 := (if ((reads[7]! != 0) && ((Nat.land (if x81 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x81) 1) == 1)) then (Nat.xor x80 (if x81 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x81) % 340282366920938463463374607431768211456)) else x80)
  let x83 := (if (reads[7]! != 0) then ((x81 + 1) % 18446744073709551616) else x81)
  let x84 := (if ((reads[7]! != 0) && ((Nat.land (if x83 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x83) 1) == 1)) then (Nat.xor x82 (if x83 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x83) % 340282366920938463463374607431768211456)) else x82)
  let x85 := (if (reads[7]! != 0) then ((x83 + 1) % 18446744073709551616) else x83)
  let x86 := (if ((reads[7]! != 0) && ((Nat.land (if x85 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x85) 1) == 1)) then (Nat.xor x84 (if x85 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x85) % 340282366920938463463374607431768211456)) else x84)
  let x87 := (if (reads[7]! != 0) then ((x85 + 1) % 18446744073709551616) else x85)
  let x88 := (if ((reads[7]! != 0) && ((Nat.land (if x87 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x87) 1) == 1)) then (Nat.xor x86 (if x87 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x87) % 340282366920938463463374607431768211456)) else x86)
  let x89 := (if (reads[7]! != 0) then ((x87 + 1) % 18446744073709551616) else x87)
  let x90 := (if ((reads[7]! != 0) && ((Nat.land (if x89 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x89) 1) == 1)) then (Nat.xor x88 (if x89 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x89) % 340282366920938463463374607431768211456)) else x88)
  let x91 := (if (reads[7]! != 0) then ((x89 + 1) % 18446744073709551616) else x89)
  let x92 := (if ((reads[7]! != 0) && ((Nat.land (if x91 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x91) 1) == 1)) then (Nat.xor x90 (if x91 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x91) % 340282366920938463463374607431768211456)) else x90)
  let x93 := (if (reads[7]! != 0) then ((x91 + 1) % 18446744073709551616) else x91)
  let x94 := (if ((reads[7]! != 0) && ((Nat.land (if x93 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x93) 1) == 1)) then (Nat.xor x92 (if x93 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x93) % 340282366920938463463374607431768211456)) else x92)
  let x95 := (if (reads[7]! != 0) then ((x93 + 1) % 18446744073709551616) else x93)
  let x96 := (if ((reads[7]! != 0) && ((Nat.land (if x95 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x95) 1) == 1)) then (Nat.xor x94 (if x95 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x95) % 340282366920938463463374607431768211456)) else x94)
  let x97 := (if (reads[7]! != 0) then ((x95 + 1) % 18446744073709551616) else x95)
  let x98 := (if ((reads[7]! != 0) && ((Nat.land (if x97 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x97) 1) == 1)) then (Nat.xor x96 (if x97 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x97) % 340282366920938463463374607431768211456)) else x96)
  let x99 := (if (reads[7]! != 0) then ((x97 + 1) % 18446744073709551616) else x97)
  let x100 := (if ((reads[7]! != 0) && ((Nat.land (if x99 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x99) 1) == 1)) then (Nat.xor x98 (if x99 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x99) % 340282366920938463463374607431768211456)) else x98)
  let x101 := (if (reads[7]! != 0) then ((x99 + 1) % 18446744073709551616) else x99)
  let x102 := (if ((reads[7]! != 0) && ((Nat.land (if x101 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x101) 1) == 1)) then (Nat.xor x100 (if x101 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x101) % 340282366920938463463374607431768211456)) else x100)
  let x103 := (if (reads[7]! != 0) then ((x101 + 1) % 18446744073709551616) else x101)
  let x104 := (if ((reads[7]! != 0) && ((Nat.land (if x103 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x103) 1) == 1)) then (Nat.xor x102 (if x103 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x103) % 340282366920938463463374607431768211456)) else x102)
  let x105 := (if (reads[7]! != 0) then ((x103 + 1) % 18446744073709551616) else x103)
  let x106 := (if ((reads[7]! != 0) && ((Nat.land (if x105 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x105) 1) == 1)) then (Nat.xor x104 (if x105 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x105) % 340282366920938463463374607431768211456)) else x104)
  let x107 := (if (reads[7]! != 0) then ((x105 + 1) % 18446744073709551616) else x105)
  let x108 := (if ((reads[7]! != 0) && ((Nat.land (if x107 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x107) 1) == 1)) then (Nat.xor x106 (if x107 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x107) % 340282366920938463463374607431768211456)) else x106)
  let x109 := (if (reads[7]! != 0) then ((x107 + 1) % 18446744073709551616) else x107)
  let x110 := (if ((reads[7]! != 0) && ((Nat.land (if x109 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x109) 1) == 1)) then (Nat.xor x108 (if x109 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x109) % 340282366920938463463374607431768211456)) else x108)
  let x111 := (if (reads[7]! != 0) then ((x109 + 1) % 18446744073709551616) else x109)
  let x112 := (if ((reads[7]! != 0) && ((Nat.land (if x111 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x111) 1) == 1)) then (Nat.xor x110 (if x111 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x111) % 340282366920938463463374607431768211456)) else x110)
  let x113 := (if (reads[7]! != 0) then ((x111 + 1) % 18446744073709551616) else x111)
  let x114 := (if ((reads[7]! != 0) && ((Nat.land (if x113 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x113) 1) == 1)) then (Nat.xor x112 (if x113 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x113) % 340282366920938463463374607431768211456)) else x112)
  let x115 := (if (reads[7]! != 0) then ((x113 + 1) % 18446744073709551616) else x113)
  let x116 := (if ((reads[7]! != 0) && ((Nat.land (if x115 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x115) 1) == 1)) then (Nat.xor x114 (if x115 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x115) % 340282366920938463463374607431768211456)) else x114)
  env |>.push x69 |>.push x70 |>.push x71 |>.push x72 |>.push x73 |>.push x74 |>.push x75 |>.push x76 |>.push x77 |>.push x78 |>.push x79 |>.push x80 |>.push x81 |>.push x82 |>.push x83 |>.push x84 |>.push x85 |>.push x86 |>.push x87 |>.push x88 |>.push x89 |>.push x90 |>.push x91 |>.push x92 |>.push x93 |>.push x94 |>.push x95 |>.push x96 |>.push x97 |>.push x98 |>.push x99 |>.push x100 |>.push x101 |>.push x102 |>.push x103 |>.push x104 |>.push x105 |>.push x106 |>.push x107 |>.push x108 |>.push x109 |>.push x110 |>.push x111 |>.push x112 |>.push x113 |>.push x114 |>.push x115 |>.push x116
private def MultiplierCL_commitBody_chunk2 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x117 := (if (reads[7]! != 0) then (((env[94]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[94]! % 18446744073709551616))
  let x118 := (if ((reads[7]! != 0) && ((Nat.land (if x117 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x117) 1) == 1)) then (Nat.xor (env[95]! % 340282366920938463463374607431768211456) (if x117 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x117) % 340282366920938463463374607431768211456)) else (env[95]! % 340282366920938463463374607431768211456))
  let x119 := (if (reads[7]! != 0) then ((x117 + 1) % 18446744073709551616) else x117)
  let x120 := (if ((reads[7]! != 0) && ((Nat.land (if x119 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x119) 1) == 1)) then (Nat.xor x118 (if x119 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x119) % 340282366920938463463374607431768211456)) else x118)
  let x121 := (if (reads[7]! != 0) then ((x119 + 1) % 18446744073709551616) else x119)
  let x122 := (if ((reads[7]! != 0) && ((Nat.land (if x121 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x121) 1) == 1)) then (Nat.xor x120 (if x121 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x121) % 340282366920938463463374607431768211456)) else x120)
  let x123 := (if (reads[7]! != 0) then ((x121 + 1) % 18446744073709551616) else x121)
  let x124 := (if ((reads[7]! != 0) && ((Nat.land (if x123 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x123) 1) == 1)) then (Nat.xor x122 (if x123 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x123) % 340282366920938463463374607431768211456)) else x122)
  let x125 := (if (reads[7]! != 0) then ((x123 + 1) % 18446744073709551616) else x123)
  let x126 := (if ((reads[7]! != 0) && ((Nat.land (if x125 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x125) 1) == 1)) then (Nat.xor x124 (if x125 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x125) % 340282366920938463463374607431768211456)) else x124)
  let x127 := (if (reads[7]! != 0) then ((x125 + 1) % 18446744073709551616) else x125)
  let x128 := (if ((reads[7]! != 0) && ((Nat.land (if x127 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x127) 1) == 1)) then (Nat.xor x126 (if x127 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x127) % 340282366920938463463374607431768211456)) else x126)
  let x129 := (if (reads[7]! != 0) then ((x127 + 1) % 18446744073709551616) else x127)
  let x130 := (if ((reads[7]! != 0) && ((Nat.land (if x129 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x129) 1) == 1)) then (Nat.xor x128 (if x129 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x129) % 340282366920938463463374607431768211456)) else x128)
  let x131 := (if (reads[7]! != 0) then ((x129 + 1) % 18446744073709551616) else x129)
  let x132 := (if ((reads[7]! != 0) && ((Nat.land (if x131 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x131) 1) == 1)) then (Nat.xor x130 (if x131 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x131) % 340282366920938463463374607431768211456)) else x130)
  let x133 := (if (reads[7]! != 0) then ((x131 + 1) % 18446744073709551616) else x131)
  let x134 := (if ((reads[7]! != 0) && ((Nat.land (if x133 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x133) 1) == 1)) then (Nat.xor x132 (if x133 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x133) % 340282366920938463463374607431768211456)) else x132)
  let x135 := (if (reads[7]! != 0) then ((x133 + 1) % 18446744073709551616) else x133)
  let x136 := (if ((reads[7]! != 0) && ((Nat.land (if x135 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x135) 1) == 1)) then (Nat.xor x134 (if x135 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x135) % 340282366920938463463374607431768211456)) else x134)
  let x137 := (if (reads[7]! != 0) then ((x135 + 1) % 18446744073709551616) else x135)
  let x138 := (if ((reads[7]! != 0) && ((Nat.land (if x137 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x137) 1) == 1)) then (Nat.xor x136 (if x137 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x137) % 340282366920938463463374607431768211456)) else x136)
  let x139 := (if (reads[7]! != 0) then ((x137 + 1) % 18446744073709551616) else x137)
  let x140 := (if ((reads[7]! != 0) && ((Nat.land (if x139 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x139) 1) == 1)) then (Nat.xor x138 (if x139 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x139) % 340282366920938463463374607431768211456)) else x138)
  let x141 := (if (reads[7]! != 0) then ((x139 + 1) % 18446744073709551616) else x139)
  let x142 := (if ((reads[7]! != 0) && ((Nat.land (if x141 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x141) 1) == 1)) then (Nat.xor x140 (if x141 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x141) % 340282366920938463463374607431768211456)) else x140)
  let x143 := (if (reads[7]! != 0) then ((x141 + 1) % 18446744073709551616) else x141)
  let x144 := (if ((reads[7]! != 0) && ((Nat.land (if x143 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x143) 1) == 1)) then (Nat.xor x142 (if x143 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x143) % 340282366920938463463374607431768211456)) else x142)
  let x145 := (if (reads[7]! != 0) then ((x143 + 1) % 18446744073709551616) else x143)
  let x146 := (if ((reads[7]! != 0) && ((Nat.land (if x145 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x145) 1) == 1)) then (Nat.xor x144 (if x145 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x145) % 340282366920938463463374607431768211456)) else x144)
  let x147 := (if (reads[7]! != 0) then ((x145 + 1) % 18446744073709551616) else x145)
  let x148 := (if ((reads[7]! != 0) && ((Nat.land (if x147 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x147) 1) == 1)) then (Nat.xor x146 (if x147 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x147) % 340282366920938463463374607431768211456)) else x146)
  let x149 := (if (reads[7]! != 0) then ((x147 + 1) % 18446744073709551616) else x147)
  let x150 := (if ((reads[7]! != 0) && ((Nat.land (if x149 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x149) 1) == 1)) then (Nat.xor x148 (if x149 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x149) % 340282366920938463463374607431768211456)) else x148)
  let x151 := (if (reads[7]! != 0) then ((x149 + 1) % 18446744073709551616) else x149)
  let x152 := (if ((reads[7]! != 0) && ((Nat.land (if x151 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x151) 1) == 1)) then (Nat.xor x150 (if x151 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x151) % 340282366920938463463374607431768211456)) else x150)
  let x153 := (if (reads[7]! != 0) then ((x151 + 1) % 18446744073709551616) else x151)
  let x154 := (if ((reads[7]! != 0) && ((Nat.land (if x153 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x153) 1) == 1)) then (Nat.xor x152 (if x153 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x153) % 340282366920938463463374607431768211456)) else x152)
  let x155 := (if (reads[7]! != 0) then ((x153 + 1) % 18446744073709551616) else x153)
  let x156 := (if ((reads[7]! != 0) && ((Nat.land (if x155 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x155) 1) == 1)) then (Nat.xor x154 (if x155 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x155) % 340282366920938463463374607431768211456)) else x154)
  let x157 := (if (reads[7]! != 0) then ((x155 + 1) % 18446744073709551616) else x155)
  let x158 := (if ((reads[7]! != 0) && ((Nat.land (if x157 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x157) 1) == 1)) then (Nat.xor x156 (if x157 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x157) % 340282366920938463463374607431768211456)) else x156)
  let x159 := (if (reads[7]! != 0) then ((x157 + 1) % 18446744073709551616) else x157)
  let x160 := (if ((reads[7]! != 0) && ((Nat.land (if x159 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x159) 1) == 1)) then (Nat.xor x158 (if x159 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x159) % 340282366920938463463374607431768211456)) else x158)
  let x161 := (if (reads[7]! != 0) then ((x159 + 1) % 18446744073709551616) else x159)
  let x162 := (if ((reads[7]! != 0) && ((Nat.land (if x161 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x161) 1) == 1)) then (Nat.xor x160 (if x161 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x161) % 340282366920938463463374607431768211456)) else x160)
  let x163 := (if (reads[7]! != 0) then ((x161 + 1) % 18446744073709551616) else x161)
  let x164 := (if ((reads[7]! != 0) && ((Nat.land (if x163 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x163) 1) == 1)) then (Nat.xor x162 (if x163 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x163) % 340282366920938463463374607431768211456)) else x162)
  env |>.push x117 |>.push x118 |>.push x119 |>.push x120 |>.push x121 |>.push x122 |>.push x123 |>.push x124 |>.push x125 |>.push x126 |>.push x127 |>.push x128 |>.push x129 |>.push x130 |>.push x131 |>.push x132 |>.push x133 |>.push x134 |>.push x135 |>.push x136 |>.push x137 |>.push x138 |>.push x139 |>.push x140 |>.push x141 |>.push x142 |>.push x143 |>.push x144 |>.push x145 |>.push x146 |>.push x147 |>.push x148 |>.push x149 |>.push x150 |>.push x151 |>.push x152 |>.push x153 |>.push x154 |>.push x155 |>.push x156 |>.push x157 |>.push x158 |>.push x159 |>.push x160 |>.push x161 |>.push x162 |>.push x163 |>.push x164
private def MultiplierCL_commitBody_chunk3 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x165 := (if (reads[7]! != 0) then (((env[142]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[142]! % 18446744073709551616))
  let x166 := (if ((reads[7]! != 0) && ((Nat.land (if x165 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x165) 1) == 1)) then (Nat.xor (env[143]! % 340282366920938463463374607431768211456) (if x165 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x165) % 340282366920938463463374607431768211456)) else (env[143]! % 340282366920938463463374607431768211456))
  let x167 := (if (reads[7]! != 0) then ((x165 + 1) % 18446744073709551616) else x165)
  let x168 := (if ((reads[7]! != 0) && ((Nat.land (if x167 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x167) 1) == 1)) then (Nat.xor x166 (if x167 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x167) % 340282366920938463463374607431768211456)) else x166)
  let x169 := (if (reads[7]! != 0) then ((x167 + 1) % 18446744073709551616) else x167)
  let x170 := (if ((reads[7]! != 0) && ((Nat.land (if x169 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x169) 1) == 1)) then (Nat.xor x168 (if x169 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x169) % 340282366920938463463374607431768211456)) else x168)
  let x171 := (if (reads[7]! != 0) then ((x169 + 1) % 18446744073709551616) else x169)
  let x172 := (if ((reads[7]! != 0) && ((Nat.land (if x171 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x171) 1) == 1)) then (Nat.xor x170 (if x171 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x171) % 340282366920938463463374607431768211456)) else x170)
  let x173 := (if (reads[7]! != 0) then ((x171 + 1) % 18446744073709551616) else x171)
  let x174 := (if ((reads[7]! != 0) && ((Nat.land (if x173 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x173) 1) == 1)) then (Nat.xor x172 (if x173 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x173) % 340282366920938463463374607431768211456)) else x172)
  let x175 := (if (reads[7]! != 0) then ((x173 + 1) % 18446744073709551616) else x173)
  let x176 := (if ((reads[7]! != 0) && ((Nat.land (if x175 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x175) 1) == 1)) then (Nat.xor x174 (if x175 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x175) % 340282366920938463463374607431768211456)) else x174)
  let x177 := (if (reads[7]! != 0) then ((x175 + 1) % 18446744073709551616) else x175)
  let x178 := (if ((reads[7]! != 0) && ((Nat.land (if x177 >= 64 then 0 else (env[27]! % 18446744073709551616) / 2 ^ x177) 1) == 1)) then (Nat.xor x176 (if x177 >= 128 then 0 else ((env[29]! % 340282366920938463463374607431768211456) * 2 ^ x177) % 340282366920938463463374607431768211456)) else x176)
  let x181 := ((x178 / 1) % 18446744073709551616)
  let x182 := (if (reads[7]! != 0) then x181 else (reads[5]! % 18446744073709551616))
  let x183 := (env[1]! % 18446744073709551616)
  let x184 := (env[2]! % 18446744073709551616)
  let x185 := 0
  let x186 := x183
  let x187 := 0
  let x188 := (if ((reads[7]! != 0) && ((Nat.land (if x187 >= 64 then 0 else x184 / 2 ^ x187) 1) == 1)) then (Nat.xor x185 (if x187 >= 128 then 0 else (x186 * 2 ^ x187) % 340282366920938463463374607431768211456)) else x185)
  let x189 := (if (reads[7]! != 0) then ((x187 + 1) % 18446744073709551616) else x187)
  let x190 := (if ((reads[7]! != 0) && ((Nat.land (if x189 >= 64 then 0 else x184 / 2 ^ x189) 1) == 1)) then (Nat.xor x188 (if x189 >= 128 then 0 else (x186 * 2 ^ x189) % 340282366920938463463374607431768211456)) else x188)
  let x191 := (if (reads[7]! != 0) then ((x189 + 1) % 18446744073709551616) else x189)
  let x192 := (if ((reads[7]! != 0) && ((Nat.land (if x191 >= 64 then 0 else x184 / 2 ^ x191) 1) == 1)) then (Nat.xor x190 (if x191 >= 128 then 0 else (x186 * 2 ^ x191) % 340282366920938463463374607431768211456)) else x190)
  let x193 := (if (reads[7]! != 0) then ((x191 + 1) % 18446744073709551616) else x191)
  let x194 := (if ((reads[7]! != 0) && ((Nat.land (if x193 >= 64 then 0 else x184 / 2 ^ x193) 1) == 1)) then (Nat.xor x192 (if x193 >= 128 then 0 else (x186 * 2 ^ x193) % 340282366920938463463374607431768211456)) else x192)
  let x195 := (if (reads[7]! != 0) then ((x193 + 1) % 18446744073709551616) else x193)
  let x196 := (if ((reads[7]! != 0) && ((Nat.land (if x195 >= 64 then 0 else x184 / 2 ^ x195) 1) == 1)) then (Nat.xor x194 (if x195 >= 128 then 0 else (x186 * 2 ^ x195) % 340282366920938463463374607431768211456)) else x194)
  let x197 := (if (reads[7]! != 0) then ((x195 + 1) % 18446744073709551616) else x195)
  let x198 := (if ((reads[7]! != 0) && ((Nat.land (if x197 >= 64 then 0 else x184 / 2 ^ x197) 1) == 1)) then (Nat.xor x196 (if x197 >= 128 then 0 else (x186 * 2 ^ x197) % 340282366920938463463374607431768211456)) else x196)
  let x199 := (if (reads[7]! != 0) then ((x197 + 1) % 18446744073709551616) else x197)
  let x200 := (if ((reads[7]! != 0) && ((Nat.land (if x199 >= 64 then 0 else x184 / 2 ^ x199) 1) == 1)) then (Nat.xor x198 (if x199 >= 128 then 0 else (x186 * 2 ^ x199) % 340282366920938463463374607431768211456)) else x198)
  let x201 := (if (reads[7]! != 0) then ((x199 + 1) % 18446744073709551616) else x199)
  let x202 := (if ((reads[7]! != 0) && ((Nat.land (if x201 >= 64 then 0 else x184 / 2 ^ x201) 1) == 1)) then (Nat.xor x200 (if x201 >= 128 then 0 else (x186 * 2 ^ x201) % 340282366920938463463374607431768211456)) else x200)
  let x203 := (if (reads[7]! != 0) then ((x201 + 1) % 18446744073709551616) else x201)
  let x204 := (if ((reads[7]! != 0) && ((Nat.land (if x203 >= 64 then 0 else x184 / 2 ^ x203) 1) == 1)) then (Nat.xor x202 (if x203 >= 128 then 0 else (x186 * 2 ^ x203) % 340282366920938463463374607431768211456)) else x202)
  let x205 := (if (reads[7]! != 0) then ((x203 + 1) % 18446744073709551616) else x203)
  let x206 := (if ((reads[7]! != 0) && ((Nat.land (if x205 >= 64 then 0 else x184 / 2 ^ x205) 1) == 1)) then (Nat.xor x204 (if x205 >= 128 then 0 else (x186 * 2 ^ x205) % 340282366920938463463374607431768211456)) else x204)
  let x207 := (if (reads[7]! != 0) then ((x205 + 1) % 18446744073709551616) else x205)
  let x208 := (if ((reads[7]! != 0) && ((Nat.land (if x207 >= 64 then 0 else x184 / 2 ^ x207) 1) == 1)) then (Nat.xor x206 (if x207 >= 128 then 0 else (x186 * 2 ^ x207) % 340282366920938463463374607431768211456)) else x206)
  let x209 := (if (reads[7]! != 0) then ((x207 + 1) % 18446744073709551616) else x207)
  let x210 := (if ((reads[7]! != 0) && ((Nat.land (if x209 >= 64 then 0 else x184 / 2 ^ x209) 1) == 1)) then (Nat.xor x208 (if x209 >= 128 then 0 else (x186 * 2 ^ x209) % 340282366920938463463374607431768211456)) else x208)
  let x211 := (if (reads[7]! != 0) then ((x209 + 1) % 18446744073709551616) else x209)
  let x212 := (if ((reads[7]! != 0) && ((Nat.land (if x211 >= 64 then 0 else x184 / 2 ^ x211) 1) == 1)) then (Nat.xor x210 (if x211 >= 128 then 0 else (x186 * 2 ^ x211) % 340282366920938463463374607431768211456)) else x210)
  let x213 := (if (reads[7]! != 0) then ((x211 + 1) % 18446744073709551616) else x211)
  let x214 := (if ((reads[7]! != 0) && ((Nat.land (if x213 >= 64 then 0 else x184 / 2 ^ x213) 1) == 1)) then (Nat.xor x212 (if x213 >= 128 then 0 else (x186 * 2 ^ x213) % 340282366920938463463374607431768211456)) else x212)
  env |>.push x165 |>.push x166 |>.push x167 |>.push x168 |>.push x169 |>.push x170 |>.push x171 |>.push x172 |>.push x173 |>.push x174 |>.push x175 |>.push x176 |>.push x177 |>.push x178 |>.push x181 |>.push x182 |>.push x183 |>.push x184 |>.push x185 |>.push x186 |>.push x187 |>.push x188 |>.push x189 |>.push x190 |>.push x191 |>.push x192 |>.push x193 |>.push x194 |>.push x195 |>.push x196 |>.push x197 |>.push x198 |>.push x199 |>.push x200 |>.push x201 |>.push x202 |>.push x203 |>.push x204 |>.push x205 |>.push x206 |>.push x207 |>.push x208 |>.push x209 |>.push x210 |>.push x211 |>.push x212 |>.push x213 |>.push x214
private def MultiplierCL_commitBody_chunk4 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x215 := (if (reads[7]! != 0) then (((env[190]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[190]! % 18446744073709551616))
  let x216 := (if ((reads[7]! != 0) && ((Nat.land (if x215 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x215) 1) == 1)) then (Nat.xor (env[191]! % 340282366920938463463374607431768211456) (if x215 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x215) % 340282366920938463463374607431768211456)) else (env[191]! % 340282366920938463463374607431768211456))
  let x217 := (if (reads[7]! != 0) then ((x215 + 1) % 18446744073709551616) else x215)
  let x218 := (if ((reads[7]! != 0) && ((Nat.land (if x217 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x217) 1) == 1)) then (Nat.xor x216 (if x217 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x217) % 340282366920938463463374607431768211456)) else x216)
  let x219 := (if (reads[7]! != 0) then ((x217 + 1) % 18446744073709551616) else x217)
  let x220 := (if ((reads[7]! != 0) && ((Nat.land (if x219 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x219) 1) == 1)) then (Nat.xor x218 (if x219 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x219) % 340282366920938463463374607431768211456)) else x218)
  let x221 := (if (reads[7]! != 0) then ((x219 + 1) % 18446744073709551616) else x219)
  let x222 := (if ((reads[7]! != 0) && ((Nat.land (if x221 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x221) 1) == 1)) then (Nat.xor x220 (if x221 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x221) % 340282366920938463463374607431768211456)) else x220)
  let x223 := (if (reads[7]! != 0) then ((x221 + 1) % 18446744073709551616) else x221)
  let x224 := (if ((reads[7]! != 0) && ((Nat.land (if x223 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x223) 1) == 1)) then (Nat.xor x222 (if x223 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x223) % 340282366920938463463374607431768211456)) else x222)
  let x225 := (if (reads[7]! != 0) then ((x223 + 1) % 18446744073709551616) else x223)
  let x226 := (if ((reads[7]! != 0) && ((Nat.land (if x225 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x225) 1) == 1)) then (Nat.xor x224 (if x225 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x225) % 340282366920938463463374607431768211456)) else x224)
  let x227 := (if (reads[7]! != 0) then ((x225 + 1) % 18446744073709551616) else x225)
  let x228 := (if ((reads[7]! != 0) && ((Nat.land (if x227 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x227) 1) == 1)) then (Nat.xor x226 (if x227 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x227) % 340282366920938463463374607431768211456)) else x226)
  let x229 := (if (reads[7]! != 0) then ((x227 + 1) % 18446744073709551616) else x227)
  let x230 := (if ((reads[7]! != 0) && ((Nat.land (if x229 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x229) 1) == 1)) then (Nat.xor x228 (if x229 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x229) % 340282366920938463463374607431768211456)) else x228)
  let x231 := (if (reads[7]! != 0) then ((x229 + 1) % 18446744073709551616) else x229)
  let x232 := (if ((reads[7]! != 0) && ((Nat.land (if x231 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x231) 1) == 1)) then (Nat.xor x230 (if x231 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x231) % 340282366920938463463374607431768211456)) else x230)
  let x233 := (if (reads[7]! != 0) then ((x231 + 1) % 18446744073709551616) else x231)
  let x234 := (if ((reads[7]! != 0) && ((Nat.land (if x233 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x233) 1) == 1)) then (Nat.xor x232 (if x233 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x233) % 340282366920938463463374607431768211456)) else x232)
  let x235 := (if (reads[7]! != 0) then ((x233 + 1) % 18446744073709551616) else x233)
  let x236 := (if ((reads[7]! != 0) && ((Nat.land (if x235 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x235) 1) == 1)) then (Nat.xor x234 (if x235 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x235) % 340282366920938463463374607431768211456)) else x234)
  let x237 := (if (reads[7]! != 0) then ((x235 + 1) % 18446744073709551616) else x235)
  let x238 := (if ((reads[7]! != 0) && ((Nat.land (if x237 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x237) 1) == 1)) then (Nat.xor x236 (if x237 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x237) % 340282366920938463463374607431768211456)) else x236)
  let x239 := (if (reads[7]! != 0) then ((x237 + 1) % 18446744073709551616) else x237)
  let x240 := (if ((reads[7]! != 0) && ((Nat.land (if x239 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x239) 1) == 1)) then (Nat.xor x238 (if x239 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x239) % 340282366920938463463374607431768211456)) else x238)
  let x241 := (if (reads[7]! != 0) then ((x239 + 1) % 18446744073709551616) else x239)
  let x242 := (if ((reads[7]! != 0) && ((Nat.land (if x241 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x241) 1) == 1)) then (Nat.xor x240 (if x241 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x241) % 340282366920938463463374607431768211456)) else x240)
  let x243 := (if (reads[7]! != 0) then ((x241 + 1) % 18446744073709551616) else x241)
  let x244 := (if ((reads[7]! != 0) && ((Nat.land (if x243 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x243) 1) == 1)) then (Nat.xor x242 (if x243 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x243) % 340282366920938463463374607431768211456)) else x242)
  let x245 := (if (reads[7]! != 0) then ((x243 + 1) % 18446744073709551616) else x243)
  let x246 := (if ((reads[7]! != 0) && ((Nat.land (if x245 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x245) 1) == 1)) then (Nat.xor x244 (if x245 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x245) % 340282366920938463463374607431768211456)) else x244)
  let x247 := (if (reads[7]! != 0) then ((x245 + 1) % 18446744073709551616) else x245)
  let x248 := (if ((reads[7]! != 0) && ((Nat.land (if x247 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x247) 1) == 1)) then (Nat.xor x246 (if x247 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x247) % 340282366920938463463374607431768211456)) else x246)
  let x249 := (if (reads[7]! != 0) then ((x247 + 1) % 18446744073709551616) else x247)
  let x250 := (if ((reads[7]! != 0) && ((Nat.land (if x249 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x249) 1) == 1)) then (Nat.xor x248 (if x249 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x249) % 340282366920938463463374607431768211456)) else x248)
  let x251 := (if (reads[7]! != 0) then ((x249 + 1) % 18446744073709551616) else x249)
  let x252 := (if ((reads[7]! != 0) && ((Nat.land (if x251 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x251) 1) == 1)) then (Nat.xor x250 (if x251 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x251) % 340282366920938463463374607431768211456)) else x250)
  let x253 := (if (reads[7]! != 0) then ((x251 + 1) % 18446744073709551616) else x251)
  let x254 := (if ((reads[7]! != 0) && ((Nat.land (if x253 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x253) 1) == 1)) then (Nat.xor x252 (if x253 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x253) % 340282366920938463463374607431768211456)) else x252)
  let x255 := (if (reads[7]! != 0) then ((x253 + 1) % 18446744073709551616) else x253)
  let x256 := (if ((reads[7]! != 0) && ((Nat.land (if x255 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x255) 1) == 1)) then (Nat.xor x254 (if x255 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x255) % 340282366920938463463374607431768211456)) else x254)
  let x257 := (if (reads[7]! != 0) then ((x255 + 1) % 18446744073709551616) else x255)
  let x258 := (if ((reads[7]! != 0) && ((Nat.land (if x257 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x257) 1) == 1)) then (Nat.xor x256 (if x257 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x257) % 340282366920938463463374607431768211456)) else x256)
  let x259 := (if (reads[7]! != 0) then ((x257 + 1) % 18446744073709551616) else x257)
  let x260 := (if ((reads[7]! != 0) && ((Nat.land (if x259 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x259) 1) == 1)) then (Nat.xor x258 (if x259 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x259) % 340282366920938463463374607431768211456)) else x258)
  let x261 := (if (reads[7]! != 0) then ((x259 + 1) % 18446744073709551616) else x259)
  let x262 := (if ((reads[7]! != 0) && ((Nat.land (if x261 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x261) 1) == 1)) then (Nat.xor x260 (if x261 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x261) % 340282366920938463463374607431768211456)) else x260)
  env |>.push x215 |>.push x216 |>.push x217 |>.push x218 |>.push x219 |>.push x220 |>.push x221 |>.push x222 |>.push x223 |>.push x224 |>.push x225 |>.push x226 |>.push x227 |>.push x228 |>.push x229 |>.push x230 |>.push x231 |>.push x232 |>.push x233 |>.push x234 |>.push x235 |>.push x236 |>.push x237 |>.push x238 |>.push x239 |>.push x240 |>.push x241 |>.push x242 |>.push x243 |>.push x244 |>.push x245 |>.push x246 |>.push x247 |>.push x248 |>.push x249 |>.push x250 |>.push x251 |>.push x252 |>.push x253 |>.push x254 |>.push x255 |>.push x256 |>.push x257 |>.push x258 |>.push x259 |>.push x260 |>.push x261 |>.push x262
private def MultiplierCL_commitBody_chunk5 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x263 := (if (reads[7]! != 0) then (((env[238]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[238]! % 18446744073709551616))
  let x264 := (if ((reads[7]! != 0) && ((Nat.land (if x263 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x263) 1) == 1)) then (Nat.xor (env[239]! % 340282366920938463463374607431768211456) (if x263 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x263) % 340282366920938463463374607431768211456)) else (env[239]! % 340282366920938463463374607431768211456))
  let x265 := (if (reads[7]! != 0) then ((x263 + 1) % 18446744073709551616) else x263)
  let x266 := (if ((reads[7]! != 0) && ((Nat.land (if x265 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x265) 1) == 1)) then (Nat.xor x264 (if x265 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x265) % 340282366920938463463374607431768211456)) else x264)
  let x267 := (if (reads[7]! != 0) then ((x265 + 1) % 18446744073709551616) else x265)
  let x268 := (if ((reads[7]! != 0) && ((Nat.land (if x267 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x267) 1) == 1)) then (Nat.xor x266 (if x267 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x267) % 340282366920938463463374607431768211456)) else x266)
  let x269 := (if (reads[7]! != 0) then ((x267 + 1) % 18446744073709551616) else x267)
  let x270 := (if ((reads[7]! != 0) && ((Nat.land (if x269 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x269) 1) == 1)) then (Nat.xor x268 (if x269 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x269) % 340282366920938463463374607431768211456)) else x268)
  let x271 := (if (reads[7]! != 0) then ((x269 + 1) % 18446744073709551616) else x269)
  let x272 := (if ((reads[7]! != 0) && ((Nat.land (if x271 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x271) 1) == 1)) then (Nat.xor x270 (if x271 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x271) % 340282366920938463463374607431768211456)) else x270)
  let x273 := (if (reads[7]! != 0) then ((x271 + 1) % 18446744073709551616) else x271)
  let x274 := (if ((reads[7]! != 0) && ((Nat.land (if x273 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x273) 1) == 1)) then (Nat.xor x272 (if x273 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x273) % 340282366920938463463374607431768211456)) else x272)
  let x275 := (if (reads[7]! != 0) then ((x273 + 1) % 18446744073709551616) else x273)
  let x276 := (if ((reads[7]! != 0) && ((Nat.land (if x275 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x275) 1) == 1)) then (Nat.xor x274 (if x275 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x275) % 340282366920938463463374607431768211456)) else x274)
  let x277 := (if (reads[7]! != 0) then ((x275 + 1) % 18446744073709551616) else x275)
  let x278 := (if ((reads[7]! != 0) && ((Nat.land (if x277 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x277) 1) == 1)) then (Nat.xor x276 (if x277 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x277) % 340282366920938463463374607431768211456)) else x276)
  let x279 := (if (reads[7]! != 0) then ((x277 + 1) % 18446744073709551616) else x277)
  let x280 := (if ((reads[7]! != 0) && ((Nat.land (if x279 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x279) 1) == 1)) then (Nat.xor x278 (if x279 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x279) % 340282366920938463463374607431768211456)) else x278)
  let x281 := (if (reads[7]! != 0) then ((x279 + 1) % 18446744073709551616) else x279)
  let x282 := (if ((reads[7]! != 0) && ((Nat.land (if x281 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x281) 1) == 1)) then (Nat.xor x280 (if x281 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x281) % 340282366920938463463374607431768211456)) else x280)
  let x283 := (if (reads[7]! != 0) then ((x281 + 1) % 18446744073709551616) else x281)
  let x284 := (if ((reads[7]! != 0) && ((Nat.land (if x283 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x283) 1) == 1)) then (Nat.xor x282 (if x283 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x283) % 340282366920938463463374607431768211456)) else x282)
  let x285 := (if (reads[7]! != 0) then ((x283 + 1) % 18446744073709551616) else x283)
  let x286 := (if ((reads[7]! != 0) && ((Nat.land (if x285 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x285) 1) == 1)) then (Nat.xor x284 (if x285 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x285) % 340282366920938463463374607431768211456)) else x284)
  let x287 := (if (reads[7]! != 0) then ((x285 + 1) % 18446744073709551616) else x285)
  let x288 := (if ((reads[7]! != 0) && ((Nat.land (if x287 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x287) 1) == 1)) then (Nat.xor x286 (if x287 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x287) % 340282366920938463463374607431768211456)) else x286)
  let x289 := (if (reads[7]! != 0) then ((x287 + 1) % 18446744073709551616) else x287)
  let x290 := (if ((reads[7]! != 0) && ((Nat.land (if x289 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x289) 1) == 1)) then (Nat.xor x288 (if x289 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x289) % 340282366920938463463374607431768211456)) else x288)
  let x291 := (if (reads[7]! != 0) then ((x289 + 1) % 18446744073709551616) else x289)
  let x292 := (if ((reads[7]! != 0) && ((Nat.land (if x291 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x291) 1) == 1)) then (Nat.xor x290 (if x291 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x291) % 340282366920938463463374607431768211456)) else x290)
  let x293 := (if (reads[7]! != 0) then ((x291 + 1) % 18446744073709551616) else x291)
  let x294 := (if ((reads[7]! != 0) && ((Nat.land (if x293 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x293) 1) == 1)) then (Nat.xor x292 (if x293 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x293) % 340282366920938463463374607431768211456)) else x292)
  let x295 := (if (reads[7]! != 0) then ((x293 + 1) % 18446744073709551616) else x293)
  let x296 := (if ((reads[7]! != 0) && ((Nat.land (if x295 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x295) 1) == 1)) then (Nat.xor x294 (if x295 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x295) % 340282366920938463463374607431768211456)) else x294)
  let x297 := (if (reads[7]! != 0) then ((x295 + 1) % 18446744073709551616) else x295)
  let x298 := (if ((reads[7]! != 0) && ((Nat.land (if x297 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x297) 1) == 1)) then (Nat.xor x296 (if x297 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x297) % 340282366920938463463374607431768211456)) else x296)
  let x299 := (if (reads[7]! != 0) then ((x297 + 1) % 18446744073709551616) else x297)
  let x300 := (if ((reads[7]! != 0) && ((Nat.land (if x299 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x299) 1) == 1)) then (Nat.xor x298 (if x299 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x299) % 340282366920938463463374607431768211456)) else x298)
  let x301 := (if (reads[7]! != 0) then ((x299 + 1) % 18446744073709551616) else x299)
  let x302 := (if ((reads[7]! != 0) && ((Nat.land (if x301 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x301) 1) == 1)) then (Nat.xor x300 (if x301 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x301) % 340282366920938463463374607431768211456)) else x300)
  let x303 := (if (reads[7]! != 0) then ((x301 + 1) % 18446744073709551616) else x301)
  let x304 := (if ((reads[7]! != 0) && ((Nat.land (if x303 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x303) 1) == 1)) then (Nat.xor x302 (if x303 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x303) % 340282366920938463463374607431768211456)) else x302)
  let x305 := (if (reads[7]! != 0) then ((x303 + 1) % 18446744073709551616) else x303)
  let x306 := (if ((reads[7]! != 0) && ((Nat.land (if x305 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x305) 1) == 1)) then (Nat.xor x304 (if x305 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x305) % 340282366920938463463374607431768211456)) else x304)
  let x307 := (if (reads[7]! != 0) then ((x305 + 1) % 18446744073709551616) else x305)
  let x308 := (if ((reads[7]! != 0) && ((Nat.land (if x307 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x307) 1) == 1)) then (Nat.xor x306 (if x307 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x307) % 340282366920938463463374607431768211456)) else x306)
  let x309 := (if (reads[7]! != 0) then ((x307 + 1) % 18446744073709551616) else x307)
  let x310 := (if ((reads[7]! != 0) && ((Nat.land (if x309 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x309) 1) == 1)) then (Nat.xor x308 (if x309 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x309) % 340282366920938463463374607431768211456)) else x308)
  env |>.push x263 |>.push x264 |>.push x265 |>.push x266 |>.push x267 |>.push x268 |>.push x269 |>.push x270 |>.push x271 |>.push x272 |>.push x273 |>.push x274 |>.push x275 |>.push x276 |>.push x277 |>.push x278 |>.push x279 |>.push x280 |>.push x281 |>.push x282 |>.push x283 |>.push x284 |>.push x285 |>.push x286 |>.push x287 |>.push x288 |>.push x289 |>.push x290 |>.push x291 |>.push x292 |>.push x293 |>.push x294 |>.push x295 |>.push x296 |>.push x297 |>.push x298 |>.push x299 |>.push x300 |>.push x301 |>.push x302 |>.push x303 |>.push x304 |>.push x305 |>.push x306 |>.push x307 |>.push x308 |>.push x309 |>.push x310
private def MultiplierCL_commitBody_chunk6 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x311 := (if (reads[7]! != 0) then (((env[286]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[286]! % 18446744073709551616))
  let x312 := (if ((reads[7]! != 0) && ((Nat.land (if x311 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x311) 1) == 1)) then (Nat.xor (env[287]! % 340282366920938463463374607431768211456) (if x311 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x311) % 340282366920938463463374607431768211456)) else (env[287]! % 340282366920938463463374607431768211456))
  let x313 := (if (reads[7]! != 0) then ((x311 + 1) % 18446744073709551616) else x311)
  let x314 := (if ((reads[7]! != 0) && ((Nat.land (if x313 >= 64 then 0 else (env[161]! % 18446744073709551616) / 2 ^ x313) 1) == 1)) then (Nat.xor x312 (if x313 >= 128 then 0 else ((env[163]! % 340282366920938463463374607431768211456) * 2 ^ x313) % 340282366920938463463374607431768211456)) else x312)
  let x316 := (if (reads[7]! != 0) then ((x314 / 9223372036854775808) % 18446744073709551616) else (reads[6]! % 18446744073709551616))
  let x317 := (if (reads[7]! != 0) then (env[4]! % 256) else (reads[1]! % 256))
  let x318 := (if (reads[7]! != 0) then (env[3]! % 4) else (reads[2]! % 4))
  let x319 := (if (reads[7]! != 0) then true else (reads[0]! != 0))
  let x320 := (if (!(reads[7]! != 0)) then false else x319)
  let x321 := (if (env[0]! != 0) then false else (reads[7]! != 0))
  let x322 := (if (env[0]! != 0) then false else (env[0]! != 0))
  env |>.push x311 |>.push x312 |>.push x313 |>.push x314 |>.push x316 |>.push x317 |>.push x318 |>.push (if x319 then 1 else 0) |>.push (if x320 then 1 else 0) |>.push (if x321 then 1 else 0) |>.push (if x322 then 1 else 0)
def MultiplierCL_commitBody : ActionBody where
  name := "MultiplierCL.commit"
  reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  writes := [0, 1, 2, 3, 4, 5, 6, 7, 8]
  runReads := (fun reads =>
    let env := MultiplierCL_commitBody_chunk0 reads #[]
    let env := MultiplierCL_commitBody_chunk1 reads env
    let env := MultiplierCL_commitBody_chunk2 reads env
    let env := MultiplierCL_commitBody_chunk3 reads env
    let env := MultiplierCL_commitBody_chunk4 reads env
    let env := MultiplierCL_commitBody_chunk5 reads env
    let env := MultiplierCL_commitBody_chunk6 reads env
    [(if (env[296]! != 0) then 1 else 0), (env[293]! % 256), (env[294]! % 4), (env[22]! % 18446744073709551616), (env[23]! % 18446744073709551616), (env[159]! % 18446744073709551616), (env[292]! % 18446744073709551616), (if (env[297]! != 0) then 1 else 0), (if (env[298]! != 0) then 1 else 0)])
def MultiplierCL_actionBodies : List ActionBody := [
  { name := "testbench(MultiplierCL.issue)",
    reads := [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17],
    writes := [7, 8, 9, 10, 11, 12],
    runReads := (fun reads =>
    let x323 := (reads[8]! % 18446744073709551616)
    let x324 := (reads[9]! % 18446744073709551616)
    let x325 := (reads[10]! % 4)
    let x326 := (reads[7]! % 256)
    let x327 := (if (reads[6]! != 0) then true else (reads[0]! != 0))
    let x328 := (if (reads[6]! != 0) then false else (reads[1]! != 0))
    let x329 := (if (reads[6]! != 0) then x323 else (reads[3]! % 18446744073709551616))
    let x330 := (if (reads[6]! != 0) then x324 else (reads[4]! % 18446744073709551616))
    let x331 := (if (reads[6]! != 0) then x325 else (reads[5]! % 4))
    let x332 := (if (reads[6]! != 0) then x326 else (reads[2]! % 256))
    [(if x327 then 1 else 0), (if x328 then 1 else 0), x332, x329, x330, x331]) },
  { name := "testbench(MultiplierCL.valid)",
    reads := [0, 20],
    writes := [23],
    runReads := (fun reads =>
    [(if (if (reads[1]! != 0) then (reads[0]! != 0) else false) then 1 else 0)]) },
  { name := "testbench(MultiplierCL.trans_id)",
    reads := [2, 19],
    writes := [22],
    runReads := (fun reads =>
    [(if (reads[1]! != 0) then (reads[0]! % 4) else 0)]) },
  { name := "testbench(MultiplierCL.result)",
    reads := [1, 3, 4, 5, 6, 18],
    writes := [21],
    runReads := (fun reads =>
    let cse0 := (((reads[0]! % 256) == 1) || ((reads[0]! % 256) == 3) || ((reads[0]! % 256) == 2))
    let cse1 := (!cse0)
    [(if (reads[5]! != 0) then (if ((reads[5]! != 0) && cse1 && (!((reads[0]! % 256) == 5)) && (!((reads[0]! % 256) == 6)) && (!((reads[0]! % 256) == 7)) && (!((reads[0]! % 256) == 4)) && ((reads[0]! % 256) == 0)) then (reads[2]! % 18446744073709551616) else (if ((reads[5]! != 0) && cse1 && (!((reads[0]! % 256) == 5)) && (!((reads[0]! % 256) == 6)) && (!((reads[0]! % 256) == 7)) && ((reads[0]! % 256) == 4)) then (sextW 32 64 (((reads[2]! % 18446744073709551616) / 1) % 4294967296)) else (if ((reads[5]! != 0) && cse1 && (!((reads[0]! % 256) == 5)) && (!((reads[0]! % 256) == 6)) && ((reads[0]! % 256) == 7)) then (reads[4]! % 18446744073709551616) else (if ((reads[5]! != 0) && cse1 && (!((reads[0]! % 256) == 5)) && ((reads[0]! % 256) == 6)) then (if 1 >= 64 then 0 else (reads[4]! % 18446744073709551616) / 2 ^ 1) else (if ((reads[5]! != 0) && cse1 && ((reads[0]! % 256) == 5)) then (reads[3]! % 18446744073709551616) else (if ((reads[5]! != 0) && cse0) then (reads[1]! % 18446744073709551616) else 0)))))) else 0)]) },
]
def MultiplierCL_summaries : List (String × Summary) :=
  MultiplierCL_actionBodies.map fun b => (b.name, b.summary)
def MultiplierCL_edgeComplete : Bool :=
  edgeCompleteBool MultiplierCL_actionBodies MultiplierCL_edges
theorem MultiplierCL_edgeComplete_true : MultiplierCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem MultiplierCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (MultiplierCL_actionBodies.map ActionBody.toAction) MultiplierCL_edges o₁)
    (h₂ : isLinearExtension (MultiplierCL_actionBodies.map ActionBody.toAction) MultiplierCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match MultiplierCL_commitBody.toAction.run s with | .ok s' => execSchedule (MultiplierCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match MultiplierCL_commitBody.toAction.run s with | .ok s' => execSchedule (MultiplierCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant MultiplierCL_commitBody MultiplierCL_actionBodies MultiplierCL_edges MultiplierCL_edgeComplete_true h₁ h₂ s
def comp_MultiplierCL : CorpusComp where
  name := "MultiplierCL"
  init := MultiplierCL_init
  step := MultiplierCL_step
  stateNames := ["valid_q", "op_q.tag", "id_q", "prod_hi_q", "prod_lo_q", "clmul_q", "clmulr_q", "req.valid", "req.consumed", "req.payload.op.tag", "req.payload.a", "req.payload.b", "req.payload.id"]
  inputNames := ["issue_called", "issue_arg0.op.tag", "issue_arg0.a", "issue_arg0.b", "issue_arg0.id", "result_called", "trans_id_called", "valid_called"]
  outputNames := ["result_ret", "trans_id_ret", "valid_ret"]
  obligationNames := ["oob", "overflow", "slot-lifecycle"]
  leaves := MultiplierCL_leaves
  summaries := MultiplierCL_summaries
  actions := MultiplierCL_actions
  edges := MultiplierCL_edges
  order := MultiplierCL_order
  commitBody := MultiplierCL_commitBody
  actionBodies := MultiplierCL_actionBodies
  extSize := 24
  scheduleTabled := none

end RatchetFormalLean.Corpus
