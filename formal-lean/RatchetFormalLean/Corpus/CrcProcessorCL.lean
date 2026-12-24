import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## CrcProcessorCL: state=6 inputs=6 step=100 schedule=["testbench(CrcProcessorCL.crc)", "testbench(CrcProcessorCL.match_detected)", "testbench(CrcProcessorCL.step)"] -/
def CrcProcessorCL_leaves : List Leaf := [
  ⟨0, "reg", .state, none⟩,
  ⟨1, "req.valid", .pendingSlot, none⟩,
  ⟨2, "req.consumed", .pendingSlot, none⟩,
  ⟨3, "req.payload.start", .state, none⟩,
  ⟨4, "req.payload.valid", .pendingSlot, none⟩,
  ⟨5, "req.payload.data", .state, none⟩,
]
def CrcProcessorCL_actions : List String := ["testbench(CrcProcessorCL.step)", "testbench(CrcProcessorCL.crc)", "testbench(CrcProcessorCL.match_detected)"]
def CrcProcessorCL_edges : List Edge := []
def CrcProcessorCL_order : List Nat := [1, 2, 0]
def CrcProcessorCL_init : List Nat := [0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0]
private def CrcProcessorCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def CrcProcessorCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x12 := (if (env[1]! != 0) then true else (env[2]! != 0))
  let x13 := (env[5]! % 256)
  let x14 := (env[3]! != 0)
  let x15 := (env[4]! != 0)
  let x16 := (if x14 then 0 else (env[0]! % 4294967296))
  let x17 := x16
  let x18 := x13
  let x19 := ((8 / 1) % 4294967296)
  let x20 := 7
  let x21 := false
  let x22 := x18
  let x23 := 8
  let x24 := 0
  let x25 := 0
  let x26 := (if ((env[1]! != 0) && x15 && x21 && ((Nat.land (if (if 64 = 0 then x25 else x25 % 64) >= 64 then 0 else x22 / 2 ^ (if 64 = 0 then x25 else x25 % 64)) 1) == 1)) then (Nat.lor x24 (if (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x25) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x25) % 18446744073709551616) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x25) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x25) % 18446744073709551616) % 32) / 1) % 4294967296)) % 4294967296)) else x24)
  let x27 := (if ((env[1]! != 0) && x15 && x21) then ((x25 + 1) % 4294967296) else x25)
  let x28 := (if ((env[1]! != 0) && x15 && x21 && ((Nat.land (if (if 64 = 0 then x27 else x27 % 64) >= 64 then 0 else x22 / 2 ^ (if 64 = 0 then x27 else x27 % 64)) 1) == 1)) then (Nat.lor x26 (if (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x27) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x27) % 18446744073709551616) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x27) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x27) % 18446744073709551616) % 32) / 1) % 4294967296)) % 4294967296)) else x26)
  let x29 := (if ((env[1]! != 0) && x15 && x21) then ((x27 + 1) % 4294967296) else x27)
  let x30 := (if ((env[1]! != 0) && x15 && x21 && ((Nat.land (if (if 64 = 0 then x29 else x29 % 64) >= 64 then 0 else x22 / 2 ^ (if 64 = 0 then x29 else x29 % 64)) 1) == 1)) then (Nat.lor x28 (if (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x29) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x29) % 18446744073709551616) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x29) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x29) % 18446744073709551616) % 32) / 1) % 4294967296)) % 4294967296)) else x28)
  let x31 := (if ((env[1]! != 0) && x15 && x21) then ((x29 + 1) % 4294967296) else x29)
  let x32 := (if ((env[1]! != 0) && x15 && x21 && ((Nat.land (if (if 64 = 0 then x31 else x31 % 64) >= 64 then 0 else x22 / 2 ^ (if 64 = 0 then x31 else x31 % 64)) 1) == 1)) then (Nat.lor x30 (if (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x31) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x31) % 18446744073709551616) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x31) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x31) % 18446744073709551616) % 32) / 1) % 4294967296)) % 4294967296)) else x30)
  let x33 := (if ((env[1]! != 0) && x15 && x21) then ((x31 + 1) % 4294967296) else x31)
  let x34 := (if ((env[1]! != 0) && x15 && x21 && ((Nat.land (if (if 64 = 0 then x33 else x33 % 64) >= 64 then 0 else x22 / 2 ^ (if 64 = 0 then x33 else x33 % 64)) 1) == 1)) then (Nat.lor x32 (if (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x33) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x33) % 18446744073709551616) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x33) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x33) % 18446744073709551616) % 32) / 1) % 4294967296)) % 4294967296)) else x32)
  let x35 := (if ((env[1]! != 0) && x15 && x21) then ((x33 + 1) % 4294967296) else x33)
  let x36 := (if ((env[1]! != 0) && x15 && x21 && ((Nat.land (if (if 64 = 0 then x35 else x35 % 64) >= 64 then 0 else x22 / 2 ^ (if 64 = 0 then x35 else x35 % 64)) 1) == 1)) then (Nat.lor x34 (if (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x35) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x35) % 18446744073709551616) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x35) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x35) % 18446744073709551616) % 32) / 1) % 4294967296)) % 4294967296)) else x34)
  let x37 := (if ((env[1]! != 0) && x15 && x21) then ((x35 + 1) % 4294967296) else x35)
  let x38 := (if ((env[1]! != 0) && x15 && x21 && ((Nat.land (if (if 64 = 0 then x37 else x37 % 64) >= 64 then 0 else x22 / 2 ^ (if 64 = 0 then x37 else x37 % 64)) 1) == 1)) then (Nat.lor x36 (if (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x37) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x37) % 18446744073709551616) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x37) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x37) % 18446744073709551616) % 32) / 1) % 4294967296)) % 4294967296)) else x36)
  let x39 := (if ((env[1]! != 0) && x15 && x21) then ((x37 + 1) % 4294967296) else x37)
  let x40 := (if ((env[1]! != 0) && x15 && x21 && ((Nat.land (if (if 64 = 0 then x39 else x39 % 64) >= 64 then 0 else x22 / 2 ^ (if 64 = 0 then x39 else x39 % 64)) 1) == 1)) then (Nat.lor x38 (if (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x39) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x39) % 18446744073709551616) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x39) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x39) % 18446744073709551616) % 32) / 1) % 4294967296)) % 4294967296)) else x38)
  let x41 := (if ((env[1]! != 0) && x15 && x21) then ((x39 + 1) % 4294967296) else x39)
  let x42 := (if x21 then x40 else x18)
  let x43 := (if (if 64 = 0 then 8 else 8 % 64) >= 64 then 0 else (x17 * 2 ^ (if 64 = 0 then 8 else 8 % 64)) % 18446744073709551616)
  let x44 := (if ((env[1]! != 0) && x15) then (Nat.xor x43 (if (if 64 = 0 then x19 else x19 % 64) >= 64 then 0 else (x42 * 2 ^ (if 64 = 0 then x19 else x19 % 64)) % 18446744073709551616)) else x43)
  let x45 := (if (if 64 = 0 then ((x19 + 7) % 18446744073709551616) else ((x19 + 7) % 18446744073709551616) % 64) >= 64 then 0 else (1 * 2 ^ (if 64 = 0 then ((x19 + 7) % 18446744073709551616) else ((x19 + 7) % 18446744073709551616) % 64)) % 18446744073709551616)
  let x46 := (((if (if 64 = 0 then ((x19 + 8) % 18446744073709551616) else ((x19 + 8) % 18446744073709551616) % 64) >= 64 then 0 else (1 * 2 ^ (if 64 = 0 then ((x19 + 8) % 18446744073709551616) else ((x19 + 8) % 18446744073709551616) % 64)) % 18446744073709551616) + 18446744073709551616 - 1) % 18446744073709551616)
  let x47 := (if (if 64 = 0 then 8 else 8 % 64) >= 64 then 0 else (x20 * 2 ^ (if 64 = 0 then 8 else 8 % 64)) % 18446744073709551616)
  let x48 := 0
  let x49 := ((Nat.land x44 x45) == 0)
  let x50 := (!x49)
  let x51 := (if ((env[1]! != 0) && x15 && x50) then (Nat.xor (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x44 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) x47) else x44)
  let x52 := (if ((env[1]! != 0) && x15 && (!x50)) then (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x51 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) else x51)
  let x53 := (if ((env[1]! != 0) && x15) then ((x48 + 1) % 4294967296) else x48)
  let x54 := ((Nat.land x52 x45) == 0)
  let x55 := (!x54)
  let x56 := (if ((env[1]! != 0) && x15 && x55) then (Nat.xor (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x52 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) x47) else x52)
  let x57 := (if ((env[1]! != 0) && x15 && (!x55)) then (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x56 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) else x56)
  let x58 := (if ((env[1]! != 0) && x15) then ((x53 + 1) % 4294967296) else x53)
  let x59 := ((Nat.land x57 x45) == 0)
  let x60 := (!x59)
  let x61 := (if ((env[1]! != 0) && x15 && x60) then (Nat.xor (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x57 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) x47) else x57)
  let x62 := (if ((env[1]! != 0) && x15 && (!x60)) then (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x61 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) else x61)
  let x63 := (if ((env[1]! != 0) && x15) then ((x58 + 1) % 4294967296) else x58)
  let x64 := ((Nat.land x62 x45) == 0)
  let x65 := (!x64)
  let x66 := (if ((env[1]! != 0) && x15 && x65) then (Nat.xor (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x62 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) x47) else x62)
  let x67 := (if ((env[1]! != 0) && x15 && (!x65)) then (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x66 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) else x66)
  let x68 := (if ((env[1]! != 0) && x15) then ((x63 + 1) % 4294967296) else x63)
  let x69 := ((Nat.land x67 x45) == 0)
  let x70 := (!x69)
  let x71 := (if ((env[1]! != 0) && x15 && x70) then (Nat.xor (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x67 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) x47) else x67)
  let x72 := (if ((env[1]! != 0) && x15 && (!x70)) then (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x71 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) else x71)
  let x73 := (if ((env[1]! != 0) && x15) then ((x68 + 1) % 4294967296) else x68)
  let x74 := ((Nat.land x72 x45) == 0)
  let x75 := (!x74)
  env |>.push (if x12 then 1 else 0) |>.push x13 |>.push (if x14 then 1 else 0) |>.push (if x15 then 1 else 0) |>.push x16 |>.push x17 |>.push x18 |>.push x19 |>.push x20 |>.push (if x21 then 1 else 0) |>.push x22 |>.push x23 |>.push x24 |>.push x25 |>.push x26 |>.push x27 |>.push x28 |>.push x29 |>.push x30 |>.push x31 |>.push x32 |>.push x33 |>.push x34 |>.push x35 |>.push x36 |>.push x37 |>.push x38 |>.push x39 |>.push x40 |>.push x41 |>.push x42 |>.push x43 |>.push x44 |>.push x45 |>.push x46 |>.push x47 |>.push x48 |>.push (if x49 then 1 else 0) |>.push (if x50 then 1 else 0) |>.push x51 |>.push x52 |>.push x53 |>.push (if x54 then 1 else 0) |>.push (if x55 then 1 else 0) |>.push x56 |>.push x57 |>.push x58 |>.push (if x59 then 1 else 0) |>.push (if x60 then 1 else 0) |>.push x61 |>.push x62 |>.push x63 |>.push (if x64 then 1 else 0) |>.push (if x65 then 1 else 0) |>.push x66 |>.push x67 |>.push x68 |>.push (if x69 then 1 else 0) |>.push (if x70 then 1 else 0) |>.push x71 |>.push x72 |>.push x73 |>.push (if x74 then 1 else 0) |>.push (if x75 then 1 else 0)
private def CrcProcessorCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x76 := (if ((env[1]! != 0) && (env[15]! != 0) && (env[75]! != 0)) then (Nat.xor (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else ((env[72]! % 18446744073709551616) * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) (env[47]! % 18446744073709551616)) else (env[72]! % 18446744073709551616))
  let x77 := (if ((env[1]! != 0) && (env[15]! != 0) && (!(env[75]! != 0))) then (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x76 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) else x76)
  let x78 := (if ((env[1]! != 0) && (env[15]! != 0)) then (((env[73]! % 4294967296) + 1) % 4294967296) else (env[73]! % 4294967296))
  let x79 := ((Nat.land x77 (env[45]! % 18446744073709551616)) == 0)
  let x80 := (!x79)
  let x81 := (if ((env[1]! != 0) && (env[15]! != 0) && x80) then (Nat.xor (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x77 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) (env[47]! % 18446744073709551616)) else x77)
  let x82 := (if ((env[1]! != 0) && (env[15]! != 0) && (!x80)) then (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x81 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) else x81)
  let x83 := (if ((env[1]! != 0) && (env[15]! != 0)) then ((x78 + 1) % 4294967296) else x78)
  let x84 := ((Nat.land x82 (env[45]! % 18446744073709551616)) == 0)
  let x85 := (!x84)
  let x86 := (if ((env[1]! != 0) && (env[15]! != 0) && x85) then (Nat.xor (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x82 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) (env[47]! % 18446744073709551616)) else x82)
  let x87 := (if ((env[1]! != 0) && (env[15]! != 0) && (!x85)) then (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x86 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) else x86)
  let x88 := (if ((env[1]! != 0) && (env[15]! != 0)) then ((x83 + 1) % 4294967296) else x83)
  let x89 := (if (if 64 = 0 then 8 else 8 % 64) >= 64 then 0 else (Nat.land x87 (env[46]! % 18446744073709551616)) / 2 ^ (if 64 = 0 then 8 else 8 % 64))
  let x90 := (if ((env[1]! != 0) && (env[15]! != 0)) then ((x89 / 1) % 4294967296) else (env[0]! % 4294967296))
  let x91 := (if ((env[1]! != 0) && (!(env[15]! != 0)) && (env[14]! != 0)) then ((0 / 1) % 4294967296) else x90)
  let x92 := (if (env[12]! != 0) then false else (env[1]! != 0))
  let x93 := (if (env[12]! != 0) then false else (env[12]! != 0))
  let x94 := x91
  let x95 := ((8 / 1) % 4294967296)
  let x96 := false
  let x97 := ((0 / 1) % 4294967296)
  let x98 := x94
  let x99 := x95
  let x100 := 0
  let x101 := 0
  let x102 := (if ((env[6]! != 0) && x96 && ((Nat.land (if (((if 32 = 0 then x101 else x101 % 32) / 1) % 4294967296) >= 32 then 0 else x98 / 2 ^ (((if 32 = 0 then x101 else x101 % 32) / 1) % 4294967296)) 1) == 1)) then (Nat.lor x100 (if (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x101) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x101) % 4294967296) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x101) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x101) % 4294967296) % 32) / 1) % 4294967296)) % 4294967296)) else x100)
  let x103 := (if ((env[6]! != 0) && x96) then ((x101 + 1) % 4294967296) else x101)
  let x104 := (if ((env[6]! != 0) && x96 && ((Nat.land (if (((if 32 = 0 then x103 else x103 % 32) / 1) % 4294967296) >= 32 then 0 else x98 / 2 ^ (((if 32 = 0 then x103 else x103 % 32) / 1) % 4294967296)) 1) == 1)) then (Nat.lor x102 (if (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x103) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x103) % 4294967296) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x103) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x103) % 4294967296) % 32) / 1) % 4294967296)) % 4294967296)) else x102)
  let x105 := (if ((env[6]! != 0) && x96) then ((x103 + 1) % 4294967296) else x103)
  let x106 := (if ((env[6]! != 0) && x96 && ((Nat.land (if (((if 32 = 0 then x105 else x105 % 32) / 1) % 4294967296) >= 32 then 0 else x98 / 2 ^ (((if 32 = 0 then x105 else x105 % 32) / 1) % 4294967296)) 1) == 1)) then (Nat.lor x104 (if (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x105) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x105) % 4294967296) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x105) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x105) % 4294967296) % 32) / 1) % 4294967296)) % 4294967296)) else x104)
  let x107 := (if ((env[6]! != 0) && x96) then ((x105 + 1) % 4294967296) else x105)
  let x108 := (if ((env[6]! != 0) && x96 && ((Nat.land (if (((if 32 = 0 then x107 else x107 % 32) / 1) % 4294967296) >= 32 then 0 else x98 / 2 ^ (((if 32 = 0 then x107 else x107 % 32) / 1) % 4294967296)) 1) == 1)) then (Nat.lor x106 (if (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x107) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x107) % 4294967296) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x107) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x107) % 4294967296) % 32) / 1) % 4294967296)) % 4294967296)) else x106)
  let x109 := (if ((env[6]! != 0) && x96) then ((x107 + 1) % 4294967296) else x107)
  let x110 := (if ((env[6]! != 0) && x96 && ((Nat.land (if (((if 32 = 0 then x109 else x109 % 32) / 1) % 4294967296) >= 32 then 0 else x98 / 2 ^ (((if 32 = 0 then x109 else x109 % 32) / 1) % 4294967296)) 1) == 1)) then (Nat.lor x108 (if (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x109) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x109) % 4294967296) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x109) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x109) % 4294967296) % 32) / 1) % 4294967296)) % 4294967296)) else x108)
  let x111 := (if ((env[6]! != 0) && x96) then ((x109 + 1) % 4294967296) else x109)
  let x112 := (if ((env[6]! != 0) && x96 && ((Nat.land (if (((if 32 = 0 then x111 else x111 % 32) / 1) % 4294967296) >= 32 then 0 else x98 / 2 ^ (((if 32 = 0 then x111 else x111 % 32) / 1) % 4294967296)) 1) == 1)) then (Nat.lor x110 (if (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x111) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x111) % 4294967296) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x111) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x111) % 4294967296) % 32) / 1) % 4294967296)) % 4294967296)) else x110)
  let x113 := (if ((env[6]! != 0) && x96) then ((x111 + 1) % 4294967296) else x111)
  let x114 := (if ((env[6]! != 0) && x96 && ((Nat.land (if (((if 32 = 0 then x113 else x113 % 32) / 1) % 4294967296) >= 32 then 0 else x98 / 2 ^ (((if 32 = 0 then x113 else x113 % 32) / 1) % 4294967296)) 1) == 1)) then (Nat.lor x112 (if (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x113) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x113) % 4294967296) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x113) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x113) % 4294967296) % 32) / 1) % 4294967296)) % 4294967296)) else x112)
  let x115 := (if ((env[6]! != 0) && x96) then ((x113 + 1) % 4294967296) else x113)
  let x116 := (if ((env[6]! != 0) && x96 && ((Nat.land (if (((if 32 = 0 then x115 else x115 % 32) / 1) % 4294967296) >= 32 then 0 else x98 / 2 ^ (((if 32 = 0 then x115 else x115 % 32) / 1) % 4294967296)) 1) == 1)) then (Nat.lor x114 (if (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x115) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x115) % 4294967296) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x115) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x115) % 4294967296) % 32) / 1) % 4294967296)) % 4294967296)) else x114)
  let x117 := (if ((env[6]! != 0) && x96) then ((x115 + 1) % 4294967296) else x115)
  let x118 := (if x96 then x116 else x94)
  let x119 := x91
  let x120 := (env[11]! % 256)
  let x121 := (env[9]! != 0)
  let x122 := (env[10]! != 0)
  let x123 := (if (env[8]! != 0) then true else x92)
  let x124 := (if (env[8]! != 0) then false else x93)
  let x125 := (if (env[8]! != 0) then x120 else (env[5]! % 256))
  let x126 := (if (env[8]! != 0) then x121 else (env[3]! != 0))
  let x127 := (if (env[8]! != 0) then x122 else (env[4]! != 0))
  env |>.push x76 |>.push x77 |>.push x78 |>.push (if x79 then 1 else 0) |>.push (if x80 then 1 else 0) |>.push x81 |>.push x82 |>.push x83 |>.push (if x84 then 1 else 0) |>.push (if x85 then 1 else 0) |>.push x86 |>.push x87 |>.push x88 |>.push x89 |>.push x90 |>.push x91 |>.push (if x92 then 1 else 0) |>.push (if x93 then 1 else 0) |>.push x94 |>.push x95 |>.push (if x96 then 1 else 0) |>.push x97 |>.push x98 |>.push x99 |>.push x100 |>.push x101 |>.push x102 |>.push x103 |>.push x104 |>.push x105 |>.push x106 |>.push x107 |>.push x108 |>.push x109 |>.push x110 |>.push x111 |>.push x112 |>.push x113 |>.push x114 |>.push x115 |>.push x116 |>.push x117 |>.push x118 |>.push x119 |>.push x120 |>.push (if x121 then 1 else 0) |>.push (if x122 then 1 else 0) |>.push (if x123 then 1 else 0) |>.push (if x124 then 1 else 0) |>.push x125 |>.push (if x126 then 1 else 0) |>.push (if x127 then 1 else 0)
def CrcProcessorCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := CrcProcessorCL_cse env
  let env := CrcProcessorCL_chunk0 env cseEnv
  let env := CrcProcessorCL_chunk1 env cseEnv
  ([(env[91]! % 4294967296), (if (env[123]! != 0) then 1 else 0), (if (env[124]! != 0) then 1 else 0), (if (env[126]! != 0) then 1 else 0), (if (env[127]! != 0) then 1 else 0), (env[125]! % 256)], [(if (env[6]! != 0) then (((Nat.xor (env[118]! % 4294967296) (env[97]! % 4294967296)) / 1) % 256) else 0), (if (if (env[7]! != 0) then ((env[119]! % 4294967296) == 0) else false) then 1 else 0)], [(if ((env[1]! != 0) && (env[15]! != 0) && (!(((env[19]! % 18446744073709551616) >= 1) && ((env[19]! % 18446744073709551616) <= 32)))) then 1 else 0), (if (((env[1]! != 0) && ((!(env[1]! != 0)) || (env[2]! != 0))) || ((env[8]! != 0) && (env[92]! != 0) && (!(env[93]! != 0)))) then 1 else 0)], (((!(env[8]! != 0)) || (!(env[92]! != 0)) || (env[93]! != 0))))
private def CrcProcessorCL_commitBody_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x12 := (if (reads[1]! != 0) then true else (reads[2]! != 0))
  let x13 := (reads[5]! % 256)
  let x14 := (reads[3]! != 0)
  let x15 := (reads[4]! != 0)
  let x16 := (if x14 then 0 else (reads[0]! % 4294967296))
  let x17 := x16
  let x18 := x13
  let x19 := ((8 / 1) % 4294967296)
  let x20 := 7
  let x21 := false
  let x22 := x18
  let x23 := 8
  let x24 := 0
  let x25 := 0
  let x26 := (if ((reads[1]! != 0) && x15 && x21 && ((Nat.land (if (if 64 = 0 then x25 else x25 % 64) >= 64 then 0 else x22 / 2 ^ (if 64 = 0 then x25 else x25 % 64)) 1) == 1)) then (Nat.lor x24 (if (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x25) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x25) % 18446744073709551616) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x25) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x25) % 18446744073709551616) % 32) / 1) % 4294967296)) % 4294967296)) else x24)
  let x27 := (if ((reads[1]! != 0) && x15 && x21) then ((x25 + 1) % 4294967296) else x25)
  let x28 := (if ((reads[1]! != 0) && x15 && x21 && ((Nat.land (if (if 64 = 0 then x27 else x27 % 64) >= 64 then 0 else x22 / 2 ^ (if 64 = 0 then x27 else x27 % 64)) 1) == 1)) then (Nat.lor x26 (if (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x27) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x27) % 18446744073709551616) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x27) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x27) % 18446744073709551616) % 32) / 1) % 4294967296)) % 4294967296)) else x26)
  let x29 := (if ((reads[1]! != 0) && x15 && x21) then ((x27 + 1) % 4294967296) else x27)
  let x30 := (if ((reads[1]! != 0) && x15 && x21 && ((Nat.land (if (if 64 = 0 then x29 else x29 % 64) >= 64 then 0 else x22 / 2 ^ (if 64 = 0 then x29 else x29 % 64)) 1) == 1)) then (Nat.lor x28 (if (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x29) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x29) % 18446744073709551616) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x29) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x29) % 18446744073709551616) % 32) / 1) % 4294967296)) % 4294967296)) else x28)
  let x31 := (if ((reads[1]! != 0) && x15 && x21) then ((x29 + 1) % 4294967296) else x29)
  let x32 := (if ((reads[1]! != 0) && x15 && x21 && ((Nat.land (if (if 64 = 0 then x31 else x31 % 64) >= 64 then 0 else x22 / 2 ^ (if 64 = 0 then x31 else x31 % 64)) 1) == 1)) then (Nat.lor x30 (if (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x31) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x31) % 18446744073709551616) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x31) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x31) % 18446744073709551616) % 32) / 1) % 4294967296)) % 4294967296)) else x30)
  let x33 := (if ((reads[1]! != 0) && x15 && x21) then ((x31 + 1) % 4294967296) else x31)
  let x34 := (if ((reads[1]! != 0) && x15 && x21 && ((Nat.land (if (if 64 = 0 then x33 else x33 % 64) >= 64 then 0 else x22 / 2 ^ (if 64 = 0 then x33 else x33 % 64)) 1) == 1)) then (Nat.lor x32 (if (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x33) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x33) % 18446744073709551616) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x33) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x33) % 18446744073709551616) % 32) / 1) % 4294967296)) % 4294967296)) else x32)
  let x35 := (if ((reads[1]! != 0) && x15 && x21) then ((x33 + 1) % 4294967296) else x33)
  let x36 := (if ((reads[1]! != 0) && x15 && x21 && ((Nat.land (if (if 64 = 0 then x35 else x35 % 64) >= 64 then 0 else x22 / 2 ^ (if 64 = 0 then x35 else x35 % 64)) 1) == 1)) then (Nat.lor x34 (if (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x35) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x35) % 18446744073709551616) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x35) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x35) % 18446744073709551616) % 32) / 1) % 4294967296)) % 4294967296)) else x34)
  let x37 := (if ((reads[1]! != 0) && x15 && x21) then ((x35 + 1) % 4294967296) else x35)
  let x38 := (if ((reads[1]! != 0) && x15 && x21 && ((Nat.land (if (if 64 = 0 then x37 else x37 % 64) >= 64 then 0 else x22 / 2 ^ (if 64 = 0 then x37 else x37 % 64)) 1) == 1)) then (Nat.lor x36 (if (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x37) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x37) % 18446744073709551616) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x37) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x37) % 18446744073709551616) % 32) / 1) % 4294967296)) % 4294967296)) else x36)
  let x39 := (if ((reads[1]! != 0) && x15 && x21) then ((x37 + 1) % 4294967296) else x37)
  let x40 := (if ((reads[1]! != 0) && x15 && x21 && ((Nat.land (if (if 64 = 0 then x39 else x39 % 64) >= 64 then 0 else x22 / 2 ^ (if 64 = 0 then x39 else x39 % 64)) 1) == 1)) then (Nat.lor x38 (if (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x39) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x39) % 18446744073709551616) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x39) % 18446744073709551616) else ((((x23 + 18446744073709551616 - 1) % 18446744073709551616) + 18446744073709551616 - x39) % 18446744073709551616) % 32) / 1) % 4294967296)) % 4294967296)) else x38)
  let x42 := (if x21 then x40 else x18)
  let x43 := (if (if 64 = 0 then 8 else 8 % 64) >= 64 then 0 else (x17 * 2 ^ (if 64 = 0 then 8 else 8 % 64)) % 18446744073709551616)
  let x44 := (if ((reads[1]! != 0) && x15) then (Nat.xor x43 (if (if 64 = 0 then x19 else x19 % 64) >= 64 then 0 else (x42 * 2 ^ (if 64 = 0 then x19 else x19 % 64)) % 18446744073709551616)) else x43)
  let x45 := (if (if 64 = 0 then ((x19 + 7) % 18446744073709551616) else ((x19 + 7) % 18446744073709551616) % 64) >= 64 then 0 else (1 * 2 ^ (if 64 = 0 then ((x19 + 7) % 18446744073709551616) else ((x19 + 7) % 18446744073709551616) % 64)) % 18446744073709551616)
  let x46 := (((if (if 64 = 0 then ((x19 + 8) % 18446744073709551616) else ((x19 + 8) % 18446744073709551616) % 64) >= 64 then 0 else (1 * 2 ^ (if 64 = 0 then ((x19 + 8) % 18446744073709551616) else ((x19 + 8) % 18446744073709551616) % 64)) % 18446744073709551616) + 18446744073709551616 - 1) % 18446744073709551616)
  let x47 := (if (if 64 = 0 then 8 else 8 % 64) >= 64 then 0 else (x20 * 2 ^ (if 64 = 0 then 8 else 8 % 64)) % 18446744073709551616)
  let x49 := ((Nat.land x44 x45) == 0)
  let x50 := (!x49)
  let x51 := (if ((reads[1]! != 0) && x15 && x50) then (Nat.xor (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x44 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) x47) else x44)
  let x52 := (if ((reads[1]! != 0) && x15 && (!x50)) then (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x51 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) else x51)
  let x54 := ((Nat.land x52 x45) == 0)
  let x55 := (!x54)
  let x56 := (if ((reads[1]! != 0) && x15 && x55) then (Nat.xor (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x52 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) x47) else x52)
  let x57 := (if ((reads[1]! != 0) && x15 && (!x55)) then (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x56 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) else x56)
  let x59 := ((Nat.land x57 x45) == 0)
  let x60 := (!x59)
  let x61 := (if ((reads[1]! != 0) && x15 && x60) then (Nat.xor (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x57 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) x47) else x57)
  let x62 := (if ((reads[1]! != 0) && x15 && (!x60)) then (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x61 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) else x61)
  let x64 := ((Nat.land x62 x45) == 0)
  env |>.push (if x12 then 1 else 0) |>.push x13 |>.push (if x14 then 1 else 0) |>.push (if x15 then 1 else 0) |>.push x16 |>.push x17 |>.push x18 |>.push x19 |>.push x20 |>.push (if x21 then 1 else 0) |>.push x22 |>.push x23 |>.push x24 |>.push x25 |>.push x26 |>.push x27 |>.push x28 |>.push x29 |>.push x30 |>.push x31 |>.push x32 |>.push x33 |>.push x34 |>.push x35 |>.push x36 |>.push x37 |>.push x38 |>.push x39 |>.push x40 |>.push x42 |>.push x43 |>.push x44 |>.push x45 |>.push x46 |>.push x47 |>.push (if x49 then 1 else 0) |>.push (if x50 then 1 else 0) |>.push x51 |>.push x52 |>.push (if x54 then 1 else 0) |>.push (if x55 then 1 else 0) |>.push x56 |>.push x57 |>.push (if x59 then 1 else 0) |>.push (if x60 then 1 else 0) |>.push x61 |>.push x62 |>.push (if x64 then 1 else 0)
private def CrcProcessorCL_commitBody_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x65 := (!(env[47]! != 0))
  let x66 := (if ((reads[1]! != 0) && (env[3]! != 0) && x65) then (Nat.xor (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else ((env[46]! % 18446744073709551616) * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) (env[34]! % 18446744073709551616)) else (env[46]! % 18446744073709551616))
  let x67 := (if ((reads[1]! != 0) && (env[3]! != 0) && (!x65)) then (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x66 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) else x66)
  let x69 := ((Nat.land x67 (env[32]! % 18446744073709551616)) == 0)
  let x70 := (!x69)
  let x71 := (if ((reads[1]! != 0) && (env[3]! != 0) && x70) then (Nat.xor (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x67 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) (env[34]! % 18446744073709551616)) else x67)
  let x72 := (if ((reads[1]! != 0) && (env[3]! != 0) && (!x70)) then (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x71 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) else x71)
  let x74 := ((Nat.land x72 (env[32]! % 18446744073709551616)) == 0)
  let x75 := (!x74)
  let x76 := (if ((reads[1]! != 0) && (env[3]! != 0) && x75) then (Nat.xor (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x72 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) (env[34]! % 18446744073709551616)) else x72)
  let x77 := (if ((reads[1]! != 0) && (env[3]! != 0) && (!x75)) then (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x76 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) else x76)
  let x79 := ((Nat.land x77 (env[32]! % 18446744073709551616)) == 0)
  let x80 := (!x79)
  let x81 := (if ((reads[1]! != 0) && (env[3]! != 0) && x80) then (Nat.xor (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x77 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) (env[34]! % 18446744073709551616)) else x77)
  let x82 := (if ((reads[1]! != 0) && (env[3]! != 0) && (!x80)) then (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x81 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) else x81)
  let x84 := ((Nat.land x82 (env[32]! % 18446744073709551616)) == 0)
  let x85 := (!x84)
  let x86 := (if ((reads[1]! != 0) && (env[3]! != 0) && x85) then (Nat.xor (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x82 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) (env[34]! % 18446744073709551616)) else x82)
  let x87 := (if ((reads[1]! != 0) && (env[3]! != 0) && (!x85)) then (if (if 64 = 0 then 1 else 1 % 64) >= 64 then 0 else (x86 * 2 ^ (if 64 = 0 then 1 else 1 % 64)) % 18446744073709551616) else x86)
  let x89 := (if (if 64 = 0 then 8 else 8 % 64) >= 64 then 0 else (Nat.land x87 (env[33]! % 18446744073709551616)) / 2 ^ (if 64 = 0 then 8 else 8 % 64))
  let x90 := (if ((reads[1]! != 0) && (env[3]! != 0)) then ((x89 / 1) % 4294967296) else (reads[0]! % 4294967296))
  let x91 := (if ((reads[1]! != 0) && (!(env[3]! != 0)) && (env[2]! != 0)) then ((0 / 1) % 4294967296) else x90)
  let x92 := (if (env[0]! != 0) then false else (reads[1]! != 0))
  let x93 := (if (env[0]! != 0) then false else (env[0]! != 0))
  env |>.push (if x65 then 1 else 0) |>.push x66 |>.push x67 |>.push (if x69 then 1 else 0) |>.push (if x70 then 1 else 0) |>.push x71 |>.push x72 |>.push (if x74 then 1 else 0) |>.push (if x75 then 1 else 0) |>.push x76 |>.push x77 |>.push (if x79 then 1 else 0) |>.push (if x80 then 1 else 0) |>.push x81 |>.push x82 |>.push (if x84 then 1 else 0) |>.push (if x85 then 1 else 0) |>.push x86 |>.push x87 |>.push x89 |>.push x90 |>.push x91 |>.push (if x92 then 1 else 0) |>.push (if x93 then 1 else 0)
def CrcProcessorCL_commitBody : ActionBody where
  name := "CrcProcessorCL.commit"
  reads := [0, 1, 2, 3, 4, 5]
  writes := [0, 1, 2]
  runReads := (fun reads =>
    let env := CrcProcessorCL_commitBody_chunk0 reads #[]
    let env := CrcProcessorCL_commitBody_chunk1 reads env
    [(env[69]! % 4294967296), (if (env[70]! != 0) then 1 else 0), (if (env[71]! != 0) then 1 else 0)])
def CrcProcessorCL_actionBodies : List ActionBody := [
  { name := "testbench(CrcProcessorCL.step)",
    reads := [1, 2, 3, 4, 5, 8, 9, 10, 11],
    writes := [1, 2, 3, 4, 5],
    runReads := (fun reads =>
    let x120 := (reads[8]! % 256)
    let x121 := (reads[6]! != 0)
    let x122 := (reads[7]! != 0)
    let x123 := (if (reads[5]! != 0) then true else (reads[0]! != 0))
    let x124 := (if (reads[5]! != 0) then false else (reads[1]! != 0))
    let x125 := (if (reads[5]! != 0) then x120 else (reads[4]! % 256))
    let x126 := (if (reads[5]! != 0) then x121 else (reads[2]! != 0))
    let x127 := (if (reads[5]! != 0) then x122 else (reads[3]! != 0))
    [(if x123 then 1 else 0), (if x124 then 1 else 0), (if x126 then 1 else 0), (if x127 then 1 else 0), x125]) },
  { name := "testbench(CrcProcessorCL.crc)",
    reads := [0, 6],
    writes := [12],
    runReads := (fun reads =>
    let x94 := (reads[0]! % 4294967296)
    let x95 := ((8 / 1) % 4294967296)
    let x96 := false
    let x97 := ((0 / 1) % 4294967296)
    let x98 := x94
    let x99 := x95
    let x100 := 0
    let x101 := 0
    let x102 := (if ((reads[1]! != 0) && x96 && ((Nat.land (if (((if 32 = 0 then x101 else x101 % 32) / 1) % 4294967296) >= 32 then 0 else x98 / 2 ^ (((if 32 = 0 then x101 else x101 % 32) / 1) % 4294967296)) 1) == 1)) then (Nat.lor x100 (if (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x101) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x101) % 4294967296) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x101) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x101) % 4294967296) % 32) / 1) % 4294967296)) % 4294967296)) else x100)
    let x103 := (if ((reads[1]! != 0) && x96) then ((x101 + 1) % 4294967296) else x101)
    let x104 := (if ((reads[1]! != 0) && x96 && ((Nat.land (if (((if 32 = 0 then x103 else x103 % 32) / 1) % 4294967296) >= 32 then 0 else x98 / 2 ^ (((if 32 = 0 then x103 else x103 % 32) / 1) % 4294967296)) 1) == 1)) then (Nat.lor x102 (if (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x103) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x103) % 4294967296) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x103) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x103) % 4294967296) % 32) / 1) % 4294967296)) % 4294967296)) else x102)
    let x105 := (if ((reads[1]! != 0) && x96) then ((x103 + 1) % 4294967296) else x103)
    let x106 := (if ((reads[1]! != 0) && x96 && ((Nat.land (if (((if 32 = 0 then x105 else x105 % 32) / 1) % 4294967296) >= 32 then 0 else x98 / 2 ^ (((if 32 = 0 then x105 else x105 % 32) / 1) % 4294967296)) 1) == 1)) then (Nat.lor x104 (if (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x105) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x105) % 4294967296) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x105) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x105) % 4294967296) % 32) / 1) % 4294967296)) % 4294967296)) else x104)
    let x107 := (if ((reads[1]! != 0) && x96) then ((x105 + 1) % 4294967296) else x105)
    let x108 := (if ((reads[1]! != 0) && x96 && ((Nat.land (if (((if 32 = 0 then x107 else x107 % 32) / 1) % 4294967296) >= 32 then 0 else x98 / 2 ^ (((if 32 = 0 then x107 else x107 % 32) / 1) % 4294967296)) 1) == 1)) then (Nat.lor x106 (if (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x107) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x107) % 4294967296) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x107) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x107) % 4294967296) % 32) / 1) % 4294967296)) % 4294967296)) else x106)
    let x109 := (if ((reads[1]! != 0) && x96) then ((x107 + 1) % 4294967296) else x107)
    let x110 := (if ((reads[1]! != 0) && x96 && ((Nat.land (if (((if 32 = 0 then x109 else x109 % 32) / 1) % 4294967296) >= 32 then 0 else x98 / 2 ^ (((if 32 = 0 then x109 else x109 % 32) / 1) % 4294967296)) 1) == 1)) then (Nat.lor x108 (if (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x109) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x109) % 4294967296) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x109) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x109) % 4294967296) % 32) / 1) % 4294967296)) % 4294967296)) else x108)
    let x111 := (if ((reads[1]! != 0) && x96) then ((x109 + 1) % 4294967296) else x109)
    let x112 := (if ((reads[1]! != 0) && x96 && ((Nat.land (if (((if 32 = 0 then x111 else x111 % 32) / 1) % 4294967296) >= 32 then 0 else x98 / 2 ^ (((if 32 = 0 then x111 else x111 % 32) / 1) % 4294967296)) 1) == 1)) then (Nat.lor x110 (if (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x111) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x111) % 4294967296) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x111) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x111) % 4294967296) % 32) / 1) % 4294967296)) % 4294967296)) else x110)
    let x113 := (if ((reads[1]! != 0) && x96) then ((x111 + 1) % 4294967296) else x111)
    let x114 := (if ((reads[1]! != 0) && x96 && ((Nat.land (if (((if 32 = 0 then x113 else x113 % 32) / 1) % 4294967296) >= 32 then 0 else x98 / 2 ^ (((if 32 = 0 then x113 else x113 % 32) / 1) % 4294967296)) 1) == 1)) then (Nat.lor x112 (if (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x113) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x113) % 4294967296) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x113) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x113) % 4294967296) % 32) / 1) % 4294967296)) % 4294967296)) else x112)
    let x115 := (if ((reads[1]! != 0) && x96) then ((x113 + 1) % 4294967296) else x113)
    let x116 := (if ((reads[1]! != 0) && x96 && ((Nat.land (if (((if 32 = 0 then x115 else x115 % 32) / 1) % 4294967296) >= 32 then 0 else x98 / 2 ^ (((if 32 = 0 then x115 else x115 % 32) / 1) % 4294967296)) 1) == 1)) then (Nat.lor x114 (if (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x115) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x115) % 4294967296) % 32) / 1) % 4294967296) >= 32 then 0 else (1 * 2 ^ (((if 32 = 0 then ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x115) % 4294967296) else ((((x99 + 4294967296 - 1) % 4294967296) + 4294967296 - x115) % 4294967296) % 32) / 1) % 4294967296)) % 4294967296)) else x114)
    let x118 := (if x96 then x116 else x94)
    [(if (reads[1]! != 0) then (((Nat.xor x118 x97) / 1) % 256) else 0)]) },
  { name := "testbench(CrcProcessorCL.match_detected)",
    reads := [0, 7],
    writes := [13],
    runReads := (fun reads =>
    let x119 := (reads[0]! % 4294967296)
    [(if (if (reads[1]! != 0) then (x119 == 0) else false) then 1 else 0)]) },
]
def CrcProcessorCL_summaries : List (String × Summary) :=
  CrcProcessorCL_actionBodies.map fun b => (b.name, b.summary)
def CrcProcessorCL_edgeComplete : Bool :=
  edgeCompleteBool CrcProcessorCL_actionBodies CrcProcessorCL_edges
theorem CrcProcessorCL_edgeComplete_true : CrcProcessorCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem CrcProcessorCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (CrcProcessorCL_actionBodies.map ActionBody.toAction) CrcProcessorCL_edges o₁)
    (h₂ : isLinearExtension (CrcProcessorCL_actionBodies.map ActionBody.toAction) CrcProcessorCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match CrcProcessorCL_commitBody.toAction.run s with | .ok s' => execSchedule (CrcProcessorCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match CrcProcessorCL_commitBody.toAction.run s with | .ok s' => execSchedule (CrcProcessorCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant CrcProcessorCL_commitBody CrcProcessorCL_actionBodies CrcProcessorCL_edges CrcProcessorCL_edgeComplete_true h₁ h₂ s
def comp_CrcProcessorCL : CorpusComp where
  name := "CrcProcessorCL"
  init := CrcProcessorCL_init
  step := CrcProcessorCL_step
  stateNames := ["reg", "req.valid", "req.consumed", "req.payload.start", "req.payload.valid", "req.payload.data"]
  inputNames := ["crc_called", "match_detected_called", "step_called", "step_arg0.start", "step_arg0.valid", "step_arg0.data"]
  outputNames := ["crc_ret", "match_detected_ret"]
  obligationNames := ["assert", "slot-lifecycle"]
  leaves := CrcProcessorCL_leaves
  summaries := CrcProcessorCL_summaries
  actions := CrcProcessorCL_actions
  edges := CrcProcessorCL_edges
  order := CrcProcessorCL_order
  commitBody := CrcProcessorCL_commitBody
  actionBodies := CrcProcessorCL_actionBodies
  extSize := 14
  scheduleTabled := none

end RatchetFormalLean.Corpus
