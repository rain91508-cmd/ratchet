import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## UpConverterCL: state=14 inputs=7 step=70 schedule=["testbench(UpConverterCL.deq)", "testbench(UpConverterCL.enq)", "testbench(UpConverterCL.peek)"] -/
def UpConverterCL_leaves : List Leaf := [
  ⟨0, "data_state", .state, none⟩,
  ⟨1, "demux", .state, none⟩,
  ⟨2, "strobe", .state, none⟩,
  ⟨3, "first_state", .state, none⟩,
  ⟨4, "last_state", .state, none⟩,
  ⟨5, "token_count", .state, none⟩,
  ⟨6, "in_req.valid", .pendingSlot, none⟩,
  ⟨7, "in_req.consumed", .pendingSlot, none⟩,
  ⟨8, "in_req.payload.first", .state, none⟩,
  ⟨9, "in_req.payload.last", .state, none⟩,
  ⟨10, "in_req.payload.payload", .state, none⟩,
  ⟨11, "in_req.payload.param", .state, none⟩,
  ⟨12, "taken.valid", .pendingSlot, none⟩,
  ⟨13, "taken.consumed", .pendingSlot, none⟩,
]
def UpConverterCL_actions : List String := ["testbench(UpConverterCL.enq)", "testbench(UpConverterCL.deq)", "testbench(UpConverterCL.peek)"]
def UpConverterCL_edges : List Edge := [(1, 0)]
def UpConverterCL_order : List Nat := [1, 0, 2]
def UpConverterCL_init : List Nat := [0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), (if false then 1 else 0)]
private def UpConverterCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def UpConverterCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x21 := (env[12]! != 0)
  let x22 := (if x21 then true else (env[13]! != 0))
  let x23 := false
  let x24 := false
  let x25 := false
  let x26 := (if (env[6]! != 0) then true else (env[7]! != 0))
  let x27 := (env[8]! != 0)
  let x28 := (env[9]! != 0)
  let x29 := (env[11]! % 18446744073709551616)
  let x30 := (env[10]! % 256)
  let x31 := (if (env[6]! != 0) then true else x23)
  let x32 := (if (env[6]! != 0) then x27 else x24)
  let x33 := (if (env[6]! != 0) then x28 else x25)
  let x34 := (env[1]! % 4294967296)
  let x35 := ((x34 * 8) % 18446744073709551616)
  let x36 := 0
  let x37 := ((Nat.land (if ((x36 / 1) % 256) >= 8 then 0 else x30 / 2 ^ ((x36 / 1) % 256)) 1) == 1)
  let x38 := (if ((((x35 + x36) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x35 + x36) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x39 := (65535 - x38)
  let x40 := (Nat.land (env[0]! % 65536) x39)
  let x41 := (if (env[6]! != 0) then (if x37 then (Nat.lor x40 x38) else x40) else (env[0]! % 65536))
  let x42 := (if (env[6]! != 0) then ((x36 + 1) % 18446744073709551616) else x36)
  let x43 := (if (env[6]! != 0) then ((Nat.land (if ((x42 / 1) % 256) >= 8 then 0 else x30 / 2 ^ ((x42 / 1) % 256)) 1) == 1) else x37)
  let x44 := (if ((((x35 + x42) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x35 + x42) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x45 := (65535 - x44)
  let x46 := (Nat.land x41 x45)
  let x47 := (if (env[6]! != 0) then (if x43 then (Nat.lor x46 x44) else x46) else x41)
  let x48 := (if (env[6]! != 0) then ((x42 + 1) % 18446744073709551616) else x42)
  let x49 := (if (env[6]! != 0) then ((Nat.land (if ((x48 / 1) % 256) >= 8 then 0 else x30 / 2 ^ ((x48 / 1) % 256)) 1) == 1) else x43)
  let x50 := (if ((((x35 + x48) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x35 + x48) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x51 := (65535 - x50)
  let x52 := (Nat.land x47 x51)
  let x53 := (if (env[6]! != 0) then (if x49 then (Nat.lor x52 x50) else x52) else x47)
  let x54 := (if (env[6]! != 0) then ((x48 + 1) % 18446744073709551616) else x48)
  let x55 := (if (env[6]! != 0) then ((Nat.land (if ((x54 / 1) % 256) >= 8 then 0 else x30 / 2 ^ ((x54 / 1) % 256)) 1) == 1) else x49)
  let x56 := (if ((((x35 + x54) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x35 + x54) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x57 := (65535 - x56)
  let x58 := (Nat.land x53 x57)
  let x59 := (if (env[6]! != 0) then (if x55 then (Nat.lor x58 x56) else x58) else x53)
  let x60 := (if (env[6]! != 0) then ((x54 + 1) % 18446744073709551616) else x54)
  let x61 := (if (env[6]! != 0) then ((Nat.land (if ((x60 / 1) % 256) >= 8 then 0 else x30 / 2 ^ ((x60 / 1) % 256)) 1) == 1) else x55)
  let x62 := (if ((((x35 + x60) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x35 + x60) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x63 := (65535 - x62)
  let x64 := (Nat.land x59 x63)
  let x65 := (if (env[6]! != 0) then (if x61 then (Nat.lor x64 x62) else x64) else x59)
  let x66 := (if (env[6]! != 0) then ((x60 + 1) % 18446744073709551616) else x60)
  let x67 := (if (env[6]! != 0) then ((Nat.land (if ((x66 / 1) % 256) >= 8 then 0 else x30 / 2 ^ ((x66 / 1) % 256)) 1) == 1) else x61)
  let x68 := (if ((((x35 + x66) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x35 + x66) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x69 := (65535 - x68)
  let x70 := (Nat.land x65 x69)
  let x71 := (if (env[6]! != 0) then (if x67 then (Nat.lor x70 x68) else x70) else x65)
  let x72 := (if (env[6]! != 0) then ((x66 + 1) % 18446744073709551616) else x66)
  let x73 := (if (env[6]! != 0) then ((Nat.land (if ((x72 / 1) % 256) >= 8 then 0 else x30 / 2 ^ ((x72 / 1) % 256)) 1) == 1) else x67)
  let x74 := (if ((((x35 + x72) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x35 + x72) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x75 := (65535 - x74)
  let x76 := (Nat.land x71 x75)
  let x77 := (if (env[6]! != 0) then (if x73 then (Nat.lor x76 x74) else x76) else x71)
  let x78 := (if (env[6]! != 0) then ((x72 + 1) % 18446744073709551616) else x72)
  let x79 := (if (env[6]! != 0) then ((Nat.land (if ((x78 / 1) % 256) >= 8 then 0 else x30 / 2 ^ ((x78 / 1) % 256)) 1) == 1) else x73)
  let x80 := (if ((((x35 + x78) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x35 + x78) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x81 := (65535 - x80)
  let x82 := (Nat.land x77 x81)
  let x83 := (if (env[6]! != 0) then (if x79 then (Nat.lor x82 x80) else x82) else x77)
  let x84 := (if (env[6]! != 0) then ((x78 + 1) % 18446744073709551616) else x78)
  env |>.push (if x21 then 1 else 0) |>.push (if x22 then 1 else 0) |>.push (if x23 then 1 else 0) |>.push (if x24 then 1 else 0) |>.push (if x25 then 1 else 0) |>.push (if x26 then 1 else 0) |>.push (if x27 then 1 else 0) |>.push (if x28 then 1 else 0) |>.push x29 |>.push x30 |>.push (if x31 then 1 else 0) |>.push (if x32 then 1 else 0) |>.push (if x33 then 1 else 0) |>.push x34 |>.push x35 |>.push x36 |>.push (if x37 then 1 else 0) |>.push x38 |>.push x39 |>.push x40 |>.push x41 |>.push x42 |>.push (if x43 then 1 else 0) |>.push x44 |>.push x45 |>.push x46 |>.push x47 |>.push x48 |>.push (if x49 then 1 else 0) |>.push x50 |>.push x51 |>.push x52 |>.push x53 |>.push x54 |>.push (if x55 then 1 else 0) |>.push x56 |>.push x57 |>.push x58 |>.push x59 |>.push x60 |>.push (if x61 then 1 else 0) |>.push x62 |>.push x63 |>.push x64 |>.push x65 |>.push x66 |>.push (if x67 then 1 else 0) |>.push x68 |>.push x69 |>.push x70 |>.push x71 |>.push x72 |>.push (if x73 then 1 else 0) |>.push x74 |>.push x75 |>.push x76 |>.push x77 |>.push x78 |>.push (if x79 then 1 else 0) |>.push x80 |>.push x81 |>.push x82 |>.push x83 |>.push x84
private def UpConverterCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x85 := (if (env[6]! != 0) then (((env[1]! % 4294967296) + 1) % 4294967296) else (env[5]! % 4294967296))
  let x86 := ((env[1]! % 4294967296) == ((2 + 18446744073709551616 - 1) % 18446744073709551616))
  let x87 := (x86 || (env[28]! != 0))
  let x88 := ((env[6]! != 0) && x87)
  let x89 := (if x88 then ((0 / 1) % 4294967296) else (env[1]! % 4294967296))
  let x90 := (if x88 then true else (env[2]! != 0))
  let x91 := (!x87)
  let x92 := (if ((env[6]! != 0) && x91) then ((x89 + 1) % 4294967296) else x89)
  let x93 := (if ((env[6]! != 0) && x91 && (env[21]! != 0)) then false else x90)
  let x94 := (if ((!(env[6]! != 0)) && (env[21]! != 0)) then false else x93)
  let x95 := (if (env[21]! != 0) then ((env[31]! != 0) && (env[32]! != 0)) else (env[3]! != 0))
  let x96 := (if (env[21]! != 0) then ((env[31]! != 0) && (env[33]! != 0)) else (env[4]! != 0))
  let x97 := (if ((!(env[21]! != 0)) && (env[31]! != 0)) then (x95 || (env[32]! != 0)) else x95)
  let x98 := (if ((!(env[21]! != 0)) && (env[31]! != 0)) then (x96 || (env[33]! != 0)) else x96)
  let x99 := (if (env[26]! != 0) then false else (env[6]! != 0))
  let x100 := (if (env[26]! != 0) then false else (env[26]! != 0))
  let x101 := (if (env[22]! != 0) then false else (env[12]! != 0))
  let x102 := (if (env[22]! != 0) then false else (env[22]! != 0))
  let x103 := x97
  let x104 := x98
  let x105 := x85
  let x106 := (env[83]! % 65536)
  let x107 := (if (env[14]! != 0) then true else x101)
  let x108 := (if (env[14]! != 0) then false else x102)
  let x109 := (env[16]! != 0)
  let x110 := (env[17]! != 0)
  let x111 := (env[19]! % 18446744073709551616)
  let x112 := (env[18]! % 256)
  let x113 := (if (env[15]! != 0) then true else x99)
  let x114 := (if (env[15]! != 0) then false else x100)
  let x115 := (if (env[15]! != 0) then x109 else (env[8]! != 0))
  let x116 := (if (env[15]! != 0) then x110 else (env[9]! != 0))
  let x117 := (if (env[15]! != 0) then x111 else (env[11]! % 18446744073709551616))
  let x118 := (if (env[15]! != 0) then x112 else (env[10]! % 256))
  env |>.push x85 |>.push (if x86 then 1 else 0) |>.push (if x87 then 1 else 0) |>.push (if x88 then 1 else 0) |>.push x89 |>.push (if x90 then 1 else 0) |>.push (if x91 then 1 else 0) |>.push x92 |>.push (if x93 then 1 else 0) |>.push (if x94 then 1 else 0) |>.push (if x95 then 1 else 0) |>.push (if x96 then 1 else 0) |>.push (if x97 then 1 else 0) |>.push (if x98 then 1 else 0) |>.push (if x99 then 1 else 0) |>.push (if x100 then 1 else 0) |>.push (if x101 then 1 else 0) |>.push (if x102 then 1 else 0) |>.push (if x103 then 1 else 0) |>.push (if x104 then 1 else 0) |>.push x105 |>.push x106 |>.push (if x107 then 1 else 0) |>.push (if x108 then 1 else 0) |>.push (if x109 then 1 else 0) |>.push (if x110 then 1 else 0) |>.push x111 |>.push x112 |>.push (if x113 then 1 else 0) |>.push (if x114 then 1 else 0) |>.push (if x115 then 1 else 0) |>.push (if x116 then 1 else 0) |>.push x117 |>.push x118
def UpConverterCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := UpConverterCL_cse env
  let env := UpConverterCL_chunk0 env cseEnv
  let env := UpConverterCL_chunk1 env cseEnv
  ([(env[83]! % 65536), (env[92]! % 4294967296), (if (env[94]! != 0) then 1 else 0), (if (env[97]! != 0) then 1 else 0), (if (env[98]! != 0) then 1 else 0), (env[85]! % 4294967296), (if (env[113]! != 0) then 1 else 0), (if (env[114]! != 0) then 1 else 0), (if (env[115]! != 0) then 1 else 0), (if (env[116]! != 0) then 1 else 0), (env[118]! % 256), (env[117]! % 18446744073709551616), (if (env[107]! != 0) then 1 else 0), (if (env[108]! != 0) then 1 else 0)], [(if (if (env[14]! != 0) then (env[103]! != 0) else false) then 1 else 0), (if (if (env[14]! != 0) then (env[104]! != 0) else false) then 1 else 0), (if (env[14]! != 0) then (env[106]! % 65536) else 0), (if (env[14]! != 0) then (env[105]! % 4294967296) else 0), (if (if (env[20]! != 0) then (env[97]! != 0) else false) then 1 else 0), (if (if (env[20]! != 0) then (env[98]! != 0) else false) then 1 else 0), (if (env[20]! != 0) then (env[83]! % 65536) else 0), (if (env[20]! != 0) then (env[85]! % 4294967296) else 0)], [(if (((env[6]! != 0) && ((env[36]! % 18446744073709551616) >= 8)) || ((env[6]! != 0) && ((((env[35]! % 18446744073709551616) + (env[36]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[6]! != 0) && ((env[42]! % 18446744073709551616) >= 8)) || ((env[6]! != 0) && ((((env[35]! % 18446744073709551616) + (env[42]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[6]! != 0) && ((env[48]! % 18446744073709551616) >= 8)) || ((env[6]! != 0) && ((((env[35]! % 18446744073709551616) + (env[48]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[6]! != 0) && ((env[54]! % 18446744073709551616) >= 8)) || ((env[6]! != 0) && ((((env[35]! % 18446744073709551616) + (env[54]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[6]! != 0) && ((env[60]! % 18446744073709551616) >= 8)) || ((env[6]! != 0) && ((((env[35]! % 18446744073709551616) + (env[60]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[6]! != 0) && ((env[66]! % 18446744073709551616) >= 8)) || ((env[6]! != 0) && ((((env[35]! % 18446744073709551616) + (env[66]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[6]! != 0) && ((env[72]! % 18446744073709551616) >= 8)) || ((env[6]! != 0) && ((((env[35]! % 18446744073709551616) + (env[72]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[6]! != 0) && ((env[78]! % 18446744073709551616) >= 8)) || ((env[6]! != 0) && ((((env[35]! % 18446744073709551616) + (env[78]! % 18446744073709551616)) % 18446744073709551616) >= 16))) then 1 else 0), (if (((env[6]! != 0) && (!(8 == 0)) && (!((if 8 = 0 then 18446744073709551615 else (((env[34]! % 18446744073709551616) * 8) % 18446744073709551616) / 8) == (env[34]! % 18446744073709551616)))) || ((env[6]! != 0) && ((((env[35]! % 18446744073709551616) + (env[36]! % 18446744073709551616)) % 18446744073709551616) < (env[35]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[36]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[36]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[35]! % 18446744073709551616) + (env[42]! % 18446744073709551616)) % 18446744073709551616) < (env[35]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[42]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[42]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[35]! % 18446744073709551616) + (env[48]! % 18446744073709551616)) % 18446744073709551616) < (env[35]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[48]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[48]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[35]! % 18446744073709551616) + (env[54]! % 18446744073709551616)) % 18446744073709551616) < (env[35]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[54]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[54]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[35]! % 18446744073709551616) + (env[60]! % 18446744073709551616)) % 18446744073709551616) < (env[35]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[60]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[60]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[35]! % 18446744073709551616) + (env[66]! % 18446744073709551616)) % 18446744073709551616) < (env[35]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[66]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[66]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[35]! % 18446744073709551616) + (env[72]! % 18446744073709551616)) % 18446744073709551616) < (env[35]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[72]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[72]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[35]! % 18446744073709551616) + (env[78]! % 18446744073709551616)) % 18446744073709551616) < (env[35]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[78]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[78]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[1]! % 4294967296) + 1) % 4294967296) < (env[1]! % 4294967296))) || ((env[6]! != 0) && (!(((env[1]! % 4294967296) == ((2 + 18446744073709551616 - 1) % 18446744073709551616)) || (env[28]! != 0))) && ((((env[89]! % 4294967296) + 1) % 4294967296) < (env[89]! % 4294967296)))) then 1 else 0), (if (((env[21]! != 0) && ((!(env[12]! != 0)) || (env[13]! != 0))) || ((env[6]! != 0) && ((!(env[6]! != 0)) || (env[7]! != 0))) || ((env[14]! != 0) && (env[101]! != 0) && (!(env[102]! != 0))) || ((env[15]! != 0) && (env[99]! != 0) && (!(env[100]! != 0)))) then 1 else 0)], (((!(env[14]! != 0)) || ((env[94]! != 0) && (!(env[101]! != 0)) && ((!(env[101]! != 0)) || (env[102]! != 0)))) && ((!(env[15]! != 0)) || (((!(env[94]! != 0)) || (env[107]! != 0)) && ((!(env[99]! != 0)) || (env[100]! != 0)))) && ((!(env[20]! != 0)) || (env[94]! != 0))))
private def UpConverterCL_commitBody_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x21 := (reads[11]! != 0)
  let x22 := (if x21 then true else (reads[12]! != 0))
  let x23 := false
  let x24 := false
  let x25 := false
  let x26 := (if (reads[6]! != 0) then true else (reads[7]! != 0))
  let x27 := (reads[8]! != 0)
  let x28 := (reads[9]! != 0)
  let x30 := (reads[10]! % 256)
  let x31 := (if (reads[6]! != 0) then true else x23)
  let x32 := (if (reads[6]! != 0) then x27 else x24)
  let x33 := (if (reads[6]! != 0) then x28 else x25)
  let x34 := (reads[1]! % 4294967296)
  let x35 := ((x34 * 8) % 18446744073709551616)
  let x36 := 0
  let x37 := ((Nat.land (if ((x36 / 1) % 256) >= 8 then 0 else x30 / 2 ^ ((x36 / 1) % 256)) 1) == 1)
  let x38 := (if ((((x35 + x36) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x35 + x36) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x39 := (65535 - x38)
  let x40 := (Nat.land (reads[0]! % 65536) x39)
  let x41 := (if (reads[6]! != 0) then (if x37 then (Nat.lor x40 x38) else x40) else (reads[0]! % 65536))
  let x42 := (if (reads[6]! != 0) then ((x36 + 1) % 18446744073709551616) else x36)
  let x43 := (if (reads[6]! != 0) then ((Nat.land (if ((x42 / 1) % 256) >= 8 then 0 else x30 / 2 ^ ((x42 / 1) % 256)) 1) == 1) else x37)
  let x44 := (if ((((x35 + x42) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x35 + x42) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x45 := (65535 - x44)
  let x46 := (Nat.land x41 x45)
  let x47 := (if (reads[6]! != 0) then (if x43 then (Nat.lor x46 x44) else x46) else x41)
  let x48 := (if (reads[6]! != 0) then ((x42 + 1) % 18446744073709551616) else x42)
  let x49 := (if (reads[6]! != 0) then ((Nat.land (if ((x48 / 1) % 256) >= 8 then 0 else x30 / 2 ^ ((x48 / 1) % 256)) 1) == 1) else x43)
  let x50 := (if ((((x35 + x48) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x35 + x48) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x51 := (65535 - x50)
  let x52 := (Nat.land x47 x51)
  let x53 := (if (reads[6]! != 0) then (if x49 then (Nat.lor x52 x50) else x52) else x47)
  let x54 := (if (reads[6]! != 0) then ((x48 + 1) % 18446744073709551616) else x48)
  let x55 := (if (reads[6]! != 0) then ((Nat.land (if ((x54 / 1) % 256) >= 8 then 0 else x30 / 2 ^ ((x54 / 1) % 256)) 1) == 1) else x49)
  let x56 := (if ((((x35 + x54) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x35 + x54) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x57 := (65535 - x56)
  let x58 := (Nat.land x53 x57)
  let x59 := (if (reads[6]! != 0) then (if x55 then (Nat.lor x58 x56) else x58) else x53)
  let x60 := (if (reads[6]! != 0) then ((x54 + 1) % 18446744073709551616) else x54)
  let x61 := (if (reads[6]! != 0) then ((Nat.land (if ((x60 / 1) % 256) >= 8 then 0 else x30 / 2 ^ ((x60 / 1) % 256)) 1) == 1) else x55)
  let x62 := (if ((((x35 + x60) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x35 + x60) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x63 := (65535 - x62)
  let x64 := (Nat.land x59 x63)
  let x65 := (if (reads[6]! != 0) then (if x61 then (Nat.lor x64 x62) else x64) else x59)
  let x66 := (if (reads[6]! != 0) then ((x60 + 1) % 18446744073709551616) else x60)
  let x67 := (if (reads[6]! != 0) then ((Nat.land (if ((x66 / 1) % 256) >= 8 then 0 else x30 / 2 ^ ((x66 / 1) % 256)) 1) == 1) else x61)
  let x68 := (if ((((x35 + x66) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x35 + x66) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x69 := (65535 - x68)
  env |>.push (if x21 then 1 else 0) |>.push (if x22 then 1 else 0) |>.push (if x23 then 1 else 0) |>.push (if x24 then 1 else 0) |>.push (if x25 then 1 else 0) |>.push (if x26 then 1 else 0) |>.push (if x27 then 1 else 0) |>.push (if x28 then 1 else 0) |>.push x30 |>.push (if x31 then 1 else 0) |>.push (if x32 then 1 else 0) |>.push (if x33 then 1 else 0) |>.push x34 |>.push x35 |>.push x36 |>.push (if x37 then 1 else 0) |>.push x38 |>.push x39 |>.push x40 |>.push x41 |>.push x42 |>.push (if x43 then 1 else 0) |>.push x44 |>.push x45 |>.push x46 |>.push x47 |>.push x48 |>.push (if x49 then 1 else 0) |>.push x50 |>.push x51 |>.push x52 |>.push x53 |>.push x54 |>.push (if x55 then 1 else 0) |>.push x56 |>.push x57 |>.push x58 |>.push x59 |>.push x60 |>.push (if x61 then 1 else 0) |>.push x62 |>.push x63 |>.push x64 |>.push x65 |>.push x66 |>.push (if x67 then 1 else 0) |>.push x68 |>.push x69
private def UpConverterCL_commitBody_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x70 := (Nat.land (env[43]! % 65536) (env[47]! % 65536))
  let x71 := (if (reads[6]! != 0) then (if (env[45]! != 0) then (Nat.lor x70 (env[46]! % 65536)) else x70) else (env[43]! % 65536))
  let x72 := (if (reads[6]! != 0) then (((env[44]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[44]! % 18446744073709551616))
  let x73 := (if (reads[6]! != 0) then ((Nat.land (if ((x72 / 1) % 256) >= 8 then 0 else (env[8]! % 256) / 2 ^ ((x72 / 1) % 256)) 1) == 1) else (env[45]! != 0))
  let x74 := (if (((((env[13]! % 18446744073709551616) + x72) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ (((((env[13]! % 18446744073709551616) + x72) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x75 := (65535 - x74)
  let x76 := (Nat.land x71 x75)
  let x77 := (if (reads[6]! != 0) then (if x73 then (Nat.lor x76 x74) else x76) else x71)
  let x78 := (if (reads[6]! != 0) then ((x72 + 1) % 18446744073709551616) else x72)
  let x79 := (if (reads[6]! != 0) then ((Nat.land (if ((x78 / 1) % 256) >= 8 then 0 else (env[8]! % 256) / 2 ^ ((x78 / 1) % 256)) 1) == 1) else x73)
  let x80 := (if (((((env[13]! % 18446744073709551616) + x78) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ (((((env[13]! % 18446744073709551616) + x78) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x81 := (65535 - x80)
  let x82 := (Nat.land x77 x81)
  let x83 := (if (reads[6]! != 0) then (if x79 then (Nat.lor x82 x80) else x82) else x77)
  let x85 := (if (reads[6]! != 0) then (((reads[1]! % 4294967296) + 1) % 4294967296) else (reads[5]! % 4294967296))
  let x86 := ((reads[1]! % 4294967296) == ((2 + 18446744073709551616 - 1) % 18446744073709551616))
  let x87 := (x86 || (env[7]! != 0))
  let x88 := ((reads[6]! != 0) && x87)
  let x89 := (if x88 then ((0 / 1) % 4294967296) else (reads[1]! % 4294967296))
  let x90 := (if x88 then true else (reads[2]! != 0))
  let x91 := (!x87)
  let x92 := (if ((reads[6]! != 0) && x91) then ((x89 + 1) % 4294967296) else x89)
  let x93 := (if ((reads[6]! != 0) && x91 && (env[0]! != 0)) then false else x90)
  let x94 := (if ((!(reads[6]! != 0)) && (env[0]! != 0)) then false else x93)
  let x95 := (if (env[0]! != 0) then ((env[9]! != 0) && (env[10]! != 0)) else (reads[3]! != 0))
  let x96 := (if (env[0]! != 0) then ((env[9]! != 0) && (env[11]! != 0)) else (reads[4]! != 0))
  let x97 := (if ((!(env[0]! != 0)) && (env[9]! != 0)) then (x95 || (env[10]! != 0)) else x95)
  let x98 := (if ((!(env[0]! != 0)) && (env[9]! != 0)) then (x96 || (env[11]! != 0)) else x96)
  let x99 := (if (env[5]! != 0) then false else (reads[6]! != 0))
  let x100 := (if (env[5]! != 0) then false else (env[5]! != 0))
  let x101 := (if (env[1]! != 0) then false else (reads[11]! != 0))
  let x102 := (if (env[1]! != 0) then false else (env[1]! != 0))
  env |>.push x70 |>.push x71 |>.push x72 |>.push (if x73 then 1 else 0) |>.push x74 |>.push x75 |>.push x76 |>.push x77 |>.push x78 |>.push (if x79 then 1 else 0) |>.push x80 |>.push x81 |>.push x82 |>.push x83 |>.push x85 |>.push (if x86 then 1 else 0) |>.push (if x87 then 1 else 0) |>.push (if x88 then 1 else 0) |>.push x89 |>.push (if x90 then 1 else 0) |>.push (if x91 then 1 else 0) |>.push x92 |>.push (if x93 then 1 else 0) |>.push (if x94 then 1 else 0) |>.push (if x95 then 1 else 0) |>.push (if x96 then 1 else 0) |>.push (if x97 then 1 else 0) |>.push (if x98 then 1 else 0) |>.push (if x99 then 1 else 0) |>.push (if x100 then 1 else 0) |>.push (if x101 then 1 else 0) |>.push (if x102 then 1 else 0)
def UpConverterCL_commitBody : ActionBody where
  name := "UpConverterCL.commit"
  reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13]
  writes := [0, 1, 2, 3, 4, 5, 6, 7, 12, 13]
  runReads := (fun reads =>
    let env := UpConverterCL_commitBody_chunk0 reads #[]
    let env := UpConverterCL_commitBody_chunk1 reads env
    [(env[61]! % 65536), (env[69]! % 4294967296), (if (env[71]! != 0) then 1 else 0), (if (env[74]! != 0) then 1 else 0), (if (env[75]! != 0) then 1 else 0), (env[62]! % 4294967296), (if (env[76]! != 0) then 1 else 0), (if (env[77]! != 0) then 1 else 0), (if (env[78]! != 0) then 1 else 0), (if (env[79]! != 0) then 1 else 0)])
def UpConverterCL_actionBodies : List ActionBody := [
  { name := "testbench(UpConverterCL.enq)",
    reads := [6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19],
    writes := [6, 7, 8, 9, 10, 11],
    runReads := (fun reads =>
    let x109 := (reads[7]! != 0)
    let x110 := (reads[8]! != 0)
    let x111 := (reads[10]! % 18446744073709551616)
    let x112 := (reads[9]! % 256)
    let x113 := (if (reads[6]! != 0) then true else (reads[0]! != 0))
    let x114 := (if (reads[6]! != 0) then false else (reads[1]! != 0))
    let x115 := (if (reads[6]! != 0) then x109 else (reads[2]! != 0))
    let x116 := (if (reads[6]! != 0) then x110 else (reads[3]! != 0))
    let x117 := (if (reads[6]! != 0) then x111 else (reads[5]! % 18446744073709551616))
    let x118 := (if (reads[6]! != 0) then x112 else (reads[4]! % 256))
    [(if x113 then 1 else 0), (if x114 then 1 else 0), (if x115 then 1 else 0), (if x116 then 1 else 0), x118, x117]) },
  { name := "testbench(UpConverterCL.deq)",
    reads := [0, 3, 4, 5, 12, 13, 14],
    writes := [12, 13, 21, 22, 23, 24],
    runReads := (fun reads =>
    let x103 := (reads[1]! != 0)
    let x104 := (reads[2]! != 0)
    let x105 := (reads[3]! % 4294967296)
    let x106 := (reads[0]! % 65536)
    let x107 := (if (reads[6]! != 0) then true else (reads[4]! != 0))
    let x108 := (if (reads[6]! != 0) then false else (reads[5]! != 0))
    [(if x107 then 1 else 0), (if x108 then 1 else 0), (if (if (reads[6]! != 0) then x103 else false) then 1 else 0), (if (if (reads[6]! != 0) then x104 else false) then 1 else 0), (if (reads[6]! != 0) then x106 else 0), (if (reads[6]! != 0) then x105 else 0)]) },
  { name := "testbench(UpConverterCL.peek)",
    reads := [0, 3, 4, 5, 20],
    writes := [25, 26, 27, 28],
    runReads := (fun reads =>
    [(if (if (reads[4]! != 0) then (reads[1]! != 0) else false) then 1 else 0), (if (if (reads[4]! != 0) then (reads[2]! != 0) else false) then 1 else 0), (if (reads[4]! != 0) then (reads[0]! % 65536) else 0), (if (reads[4]! != 0) then (reads[3]! % 4294967296) else 0)]) },
]
def UpConverterCL_summaries : List (String × Summary) :=
  UpConverterCL_actionBodies.map fun b => (b.name, b.summary)
def UpConverterCL_edgeComplete : Bool :=
  edgeCompleteBool UpConverterCL_actionBodies UpConverterCL_edges
theorem UpConverterCL_edgeComplete_true : UpConverterCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem UpConverterCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (UpConverterCL_actionBodies.map ActionBody.toAction) UpConverterCL_edges o₁)
    (h₂ : isLinearExtension (UpConverterCL_actionBodies.map ActionBody.toAction) UpConverterCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match UpConverterCL_commitBody.toAction.run s with | .ok s' => execSchedule (UpConverterCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match UpConverterCL_commitBody.toAction.run s with | .ok s' => execSchedule (UpConverterCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant UpConverterCL_commitBody UpConverterCL_actionBodies UpConverterCL_edges UpConverterCL_edgeComplete_true h₁ h₂ s
def comp_UpConverterCL : CorpusComp where
  name := "UpConverterCL"
  init := UpConverterCL_init
  step := UpConverterCL_step
  stateNames := ["data_state", "demux", "strobe", "first_state", "last_state", "token_count", "in_req.valid", "in_req.consumed", "in_req.payload.first", "in_req.payload.last", "in_req.payload.payload", "in_req.payload.param", "taken.valid", "taken.consumed"]
  inputNames := ["deq_called", "enq_called", "enq_arg0.first", "enq_arg0.last", "enq_arg0.payload", "enq_arg0.param", "peek_called"]
  outputNames := ["deq_ret.first", "deq_ret.last", "deq_ret.payload", "deq_ret.param", "peek_ret.first", "peek_ret.last", "peek_ret.payload", "peek_ret.param"]
  obligationNames := ["oob", "overflow", "slot-lifecycle"]
  leaves := UpConverterCL_leaves
  summaries := UpConverterCL_summaries
  actions := UpConverterCL_actions
  edges := UpConverterCL_edges
  order := UpConverterCL_order
  commitBody := UpConverterCL_commitBody
  actionBodies := UpConverterCL_actionBodies
  extSize := 29
  scheduleTabled := none

end RatchetFormalLean.Corpus
