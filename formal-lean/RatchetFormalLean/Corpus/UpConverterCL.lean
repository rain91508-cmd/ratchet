import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## UpConverterCL: state=13 inputs=6 step=67 schedule=["testbench(UpConverterCL.deq)", "testbench(UpConverterCL.enq)", "testbench(UpConverterCL.peek)"] -/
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
  ⟨11, "taken.valid", .pendingSlot, none⟩,
  ⟨12, "taken.consumed", .pendingSlot, none⟩,
]
def UpConverterCL_actions : List String := ["testbench(UpConverterCL.enq)", "testbench(UpConverterCL.deq)", "testbench(UpConverterCL.peek)"]
def UpConverterCL_edges : List Edge := [(1, 0)]
def UpConverterCL_order : List Nat := [1, 0, 2]
def UpConverterCL_init : List Nat := [0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0)]
private def UpConverterCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def UpConverterCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x19 := (env[11]! != 0)
  let x20 := (if x19 then true else (env[12]! != 0))
  let x21 := false
  let x22 := false
  let x23 := false
  let x24 := (if (env[6]! != 0) then true else (env[7]! != 0))
  let x25 := (env[8]! != 0)
  let x26 := (env[9]! != 0)
  let x27 := (env[10]! % 256)
  let x28 := (if (env[6]! != 0) then true else x21)
  let x29 := (if (env[6]! != 0) then x25 else x22)
  let x30 := (if (env[6]! != 0) then x26 else x23)
  let x31 := (env[1]! % 4294967296)
  let x32 := ((x31 * 8) % 18446744073709551616)
  let x33 := 0
  let x34 := ((Nat.land (if ((x33 / 1) % 256) >= 8 then 0 else x27 / 2 ^ ((x33 / 1) % 256)) 1) == 1)
  let x35 := (if ((((x32 + x33) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x32 + x33) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x36 := (65535 - x35)
  let x37 := (Nat.land (env[0]! % 65536) x36)
  let x38 := (if (env[6]! != 0) then (if x34 then (Nat.lor x37 x35) else x37) else (env[0]! % 65536))
  let x39 := (if (env[6]! != 0) then ((x33 + 1) % 18446744073709551616) else x33)
  let x40 := (if (env[6]! != 0) then ((Nat.land (if ((x39 / 1) % 256) >= 8 then 0 else x27 / 2 ^ ((x39 / 1) % 256)) 1) == 1) else x34)
  let x41 := (if ((((x32 + x39) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x32 + x39) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x42 := (65535 - x41)
  let x43 := (Nat.land x38 x42)
  let x44 := (if (env[6]! != 0) then (if x40 then (Nat.lor x43 x41) else x43) else x38)
  let x45 := (if (env[6]! != 0) then ((x39 + 1) % 18446744073709551616) else x39)
  let x46 := (if (env[6]! != 0) then ((Nat.land (if ((x45 / 1) % 256) >= 8 then 0 else x27 / 2 ^ ((x45 / 1) % 256)) 1) == 1) else x40)
  let x47 := (if ((((x32 + x45) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x32 + x45) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x48 := (65535 - x47)
  let x49 := (Nat.land x44 x48)
  let x50 := (if (env[6]! != 0) then (if x46 then (Nat.lor x49 x47) else x49) else x44)
  let x51 := (if (env[6]! != 0) then ((x45 + 1) % 18446744073709551616) else x45)
  let x52 := (if (env[6]! != 0) then ((Nat.land (if ((x51 / 1) % 256) >= 8 then 0 else x27 / 2 ^ ((x51 / 1) % 256)) 1) == 1) else x46)
  let x53 := (if ((((x32 + x51) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x32 + x51) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x54 := (65535 - x53)
  let x55 := (Nat.land x50 x54)
  let x56 := (if (env[6]! != 0) then (if x52 then (Nat.lor x55 x53) else x55) else x50)
  let x57 := (if (env[6]! != 0) then ((x51 + 1) % 18446744073709551616) else x51)
  let x58 := (if (env[6]! != 0) then ((Nat.land (if ((x57 / 1) % 256) >= 8 then 0 else x27 / 2 ^ ((x57 / 1) % 256)) 1) == 1) else x52)
  let x59 := (if ((((x32 + x57) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x32 + x57) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x60 := (65535 - x59)
  let x61 := (Nat.land x56 x60)
  let x62 := (if (env[6]! != 0) then (if x58 then (Nat.lor x61 x59) else x61) else x56)
  let x63 := (if (env[6]! != 0) then ((x57 + 1) % 18446744073709551616) else x57)
  let x64 := (if (env[6]! != 0) then ((Nat.land (if ((x63 / 1) % 256) >= 8 then 0 else x27 / 2 ^ ((x63 / 1) % 256)) 1) == 1) else x58)
  let x65 := (if ((((x32 + x63) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x32 + x63) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x66 := (65535 - x65)
  let x67 := (Nat.land x62 x66)
  let x68 := (if (env[6]! != 0) then (if x64 then (Nat.lor x67 x65) else x67) else x62)
  let x69 := (if (env[6]! != 0) then ((x63 + 1) % 18446744073709551616) else x63)
  let x70 := (if (env[6]! != 0) then ((Nat.land (if ((x69 / 1) % 256) >= 8 then 0 else x27 / 2 ^ ((x69 / 1) % 256)) 1) == 1) else x64)
  let x71 := (if ((((x32 + x69) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x32 + x69) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x72 := (65535 - x71)
  let x73 := (Nat.land x68 x72)
  let x74 := (if (env[6]! != 0) then (if x70 then (Nat.lor x73 x71) else x73) else x68)
  let x75 := (if (env[6]! != 0) then ((x69 + 1) % 18446744073709551616) else x69)
  let x76 := (if (env[6]! != 0) then ((Nat.land (if ((x75 / 1) % 256) >= 8 then 0 else x27 / 2 ^ ((x75 / 1) % 256)) 1) == 1) else x70)
  let x77 := (if ((((x32 + x75) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x32 + x75) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x78 := (65535 - x77)
  let x79 := (Nat.land x74 x78)
  let x80 := (if (env[6]! != 0) then (if x76 then (Nat.lor x79 x77) else x79) else x74)
  let x81 := (if (env[6]! != 0) then ((x75 + 1) % 18446744073709551616) else x75)
  let x82 := (if (env[6]! != 0) then (((env[1]! % 4294967296) + 1) % 4294967296) else (env[5]! % 4294967296))
  env |>.push (if x19 then 1 else 0) |>.push (if x20 then 1 else 0) |>.push (if x21 then 1 else 0) |>.push (if x22 then 1 else 0) |>.push (if x23 then 1 else 0) |>.push (if x24 then 1 else 0) |>.push (if x25 then 1 else 0) |>.push (if x26 then 1 else 0) |>.push x27 |>.push (if x28 then 1 else 0) |>.push (if x29 then 1 else 0) |>.push (if x30 then 1 else 0) |>.push x31 |>.push x32 |>.push x33 |>.push (if x34 then 1 else 0) |>.push x35 |>.push x36 |>.push x37 |>.push x38 |>.push x39 |>.push (if x40 then 1 else 0) |>.push x41 |>.push x42 |>.push x43 |>.push x44 |>.push x45 |>.push (if x46 then 1 else 0) |>.push x47 |>.push x48 |>.push x49 |>.push x50 |>.push x51 |>.push (if x52 then 1 else 0) |>.push x53 |>.push x54 |>.push x55 |>.push x56 |>.push x57 |>.push (if x58 then 1 else 0) |>.push x59 |>.push x60 |>.push x61 |>.push x62 |>.push x63 |>.push (if x64 then 1 else 0) |>.push x65 |>.push x66 |>.push x67 |>.push x68 |>.push x69 |>.push (if x70 then 1 else 0) |>.push x71 |>.push x72 |>.push x73 |>.push x74 |>.push x75 |>.push (if x76 then 1 else 0) |>.push x77 |>.push x78 |>.push x79 |>.push x80 |>.push x81 |>.push x82
private def UpConverterCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x83 := ((env[1]! % 4294967296) == ((2 + 18446744073709551616 - 1) % 18446744073709551616))
  let x84 := (x83 || (env[26]! != 0))
  let x85 := ((env[6]! != 0) && x84)
  let x86 := (if x85 then ((0 / 1) % 4294967296) else (env[1]! % 4294967296))
  let x87 := (if x85 then true else (env[2]! != 0))
  let x88 := (!x84)
  let x89 := (if ((env[6]! != 0) && x88) then ((x86 + 1) % 4294967296) else x86)
  let x90 := (if ((env[6]! != 0) && x88 && (env[19]! != 0)) then false else x87)
  let x91 := (if ((!(env[6]! != 0)) && (env[19]! != 0)) then false else x90)
  let x92 := (if (env[19]! != 0) then ((env[28]! != 0) && (env[29]! != 0)) else (env[3]! != 0))
  let x93 := (if (env[19]! != 0) then ((env[28]! != 0) && (env[30]! != 0)) else (env[4]! != 0))
  let x94 := (if ((!(env[19]! != 0)) && (env[28]! != 0)) then (x92 || (env[29]! != 0)) else x92)
  let x95 := (if ((!(env[19]! != 0)) && (env[28]! != 0)) then (x93 || (env[30]! != 0)) else x93)
  let x96 := (if (env[24]! != 0) then false else (env[6]! != 0))
  let x97 := (if (env[24]! != 0) then false else (env[24]! != 0))
  let x98 := (if (env[20]! != 0) then false else (env[11]! != 0))
  let x99 := (if (env[20]! != 0) then false else (env[20]! != 0))
  let x100 := x94
  let x101 := x95
  let x102 := (env[82]! % 4294967296)
  let x103 := (env[80]! % 65536)
  let x104 := (if (env[13]! != 0) then true else x98)
  let x105 := (if (env[13]! != 0) then false else x99)
  let x106 := (env[15]! != 0)
  let x107 := (env[16]! != 0)
  let x108 := (env[17]! % 256)
  let x109 := (if (env[14]! != 0) then true else x96)
  let x110 := (if (env[14]! != 0) then false else x97)
  let x111 := (if (env[14]! != 0) then x106 else (env[8]! != 0))
  let x112 := (if (env[14]! != 0) then x107 else (env[9]! != 0))
  let x113 := (if (env[14]! != 0) then x108 else (env[10]! % 256))
  env |>.push (if x83 then 1 else 0) |>.push (if x84 then 1 else 0) |>.push (if x85 then 1 else 0) |>.push x86 |>.push (if x87 then 1 else 0) |>.push (if x88 then 1 else 0) |>.push x89 |>.push (if x90 then 1 else 0) |>.push (if x91 then 1 else 0) |>.push (if x92 then 1 else 0) |>.push (if x93 then 1 else 0) |>.push (if x94 then 1 else 0) |>.push (if x95 then 1 else 0) |>.push (if x96 then 1 else 0) |>.push (if x97 then 1 else 0) |>.push (if x98 then 1 else 0) |>.push (if x99 then 1 else 0) |>.push (if x100 then 1 else 0) |>.push (if x101 then 1 else 0) |>.push x102 |>.push x103 |>.push (if x104 then 1 else 0) |>.push (if x105 then 1 else 0) |>.push (if x106 then 1 else 0) |>.push (if x107 then 1 else 0) |>.push x108 |>.push (if x109 then 1 else 0) |>.push (if x110 then 1 else 0) |>.push (if x111 then 1 else 0) |>.push (if x112 then 1 else 0) |>.push x113
def UpConverterCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := UpConverterCL_cse env
  let env := UpConverterCL_chunk0 env cseEnv
  let env := UpConverterCL_chunk1 env cseEnv
  ([(env[80]! % 65536), (env[89]! % 4294967296), (if (env[91]! != 0) then 1 else 0), (if (env[94]! != 0) then 1 else 0), (if (env[95]! != 0) then 1 else 0), (env[82]! % 4294967296), (if (env[109]! != 0) then 1 else 0), (if (env[110]! != 0) then 1 else 0), (if (env[111]! != 0) then 1 else 0), (if (env[112]! != 0) then 1 else 0), (env[113]! % 256), (if (env[104]! != 0) then 1 else 0), (if (env[105]! != 0) then 1 else 0)], [(if (if (env[13]! != 0) then (env[100]! != 0) else false) then 1 else 0), (if (if (env[13]! != 0) then (env[101]! != 0) else false) then 1 else 0), (if (env[13]! != 0) then (env[103]! % 65536) else 0), (if (env[13]! != 0) then (env[102]! % 4294967296) else 0), (if (if (env[18]! != 0) then (env[94]! != 0) else false) then 1 else 0), (if (if (env[18]! != 0) then (env[95]! != 0) else false) then 1 else 0), (if (env[18]! != 0) then (env[80]! % 65536) else 0), (if (env[18]! != 0) then (env[82]! % 4294967296) else 0)], [(if (((env[6]! != 0) && ((env[33]! % 18446744073709551616) >= 8)) || ((env[6]! != 0) && ((((env[32]! % 18446744073709551616) + (env[33]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[6]! != 0) && ((env[39]! % 18446744073709551616) >= 8)) || ((env[6]! != 0) && ((((env[32]! % 18446744073709551616) + (env[39]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[6]! != 0) && ((env[45]! % 18446744073709551616) >= 8)) || ((env[6]! != 0) && ((((env[32]! % 18446744073709551616) + (env[45]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[6]! != 0) && ((env[51]! % 18446744073709551616) >= 8)) || ((env[6]! != 0) && ((((env[32]! % 18446744073709551616) + (env[51]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[6]! != 0) && ((env[57]! % 18446744073709551616) >= 8)) || ((env[6]! != 0) && ((((env[32]! % 18446744073709551616) + (env[57]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[6]! != 0) && ((env[63]! % 18446744073709551616) >= 8)) || ((env[6]! != 0) && ((((env[32]! % 18446744073709551616) + (env[63]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[6]! != 0) && ((env[69]! % 18446744073709551616) >= 8)) || ((env[6]! != 0) && ((((env[32]! % 18446744073709551616) + (env[69]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[6]! != 0) && ((env[75]! % 18446744073709551616) >= 8)) || ((env[6]! != 0) && ((((env[32]! % 18446744073709551616) + (env[75]! % 18446744073709551616)) % 18446744073709551616) >= 16))) then 1 else 0), (if (((env[6]! != 0) && (!(8 == 0)) && (!((if 8 = 0 then 18446744073709551615 else (((env[31]! % 18446744073709551616) * 8) % 18446744073709551616) / 8) == (env[31]! % 18446744073709551616)))) || ((env[6]! != 0) && ((((env[32]! % 18446744073709551616) + (env[33]! % 18446744073709551616)) % 18446744073709551616) < (env[32]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[33]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[33]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[32]! % 18446744073709551616) + (env[39]! % 18446744073709551616)) % 18446744073709551616) < (env[32]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[39]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[39]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[32]! % 18446744073709551616) + (env[45]! % 18446744073709551616)) % 18446744073709551616) < (env[32]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[45]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[45]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[32]! % 18446744073709551616) + (env[51]! % 18446744073709551616)) % 18446744073709551616) < (env[32]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[51]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[51]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[32]! % 18446744073709551616) + (env[57]! % 18446744073709551616)) % 18446744073709551616) < (env[32]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[57]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[57]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[32]! % 18446744073709551616) + (env[63]! % 18446744073709551616)) % 18446744073709551616) < (env[32]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[63]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[63]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[32]! % 18446744073709551616) + (env[69]! % 18446744073709551616)) % 18446744073709551616) < (env[32]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[69]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[69]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[32]! % 18446744073709551616) + (env[75]! % 18446744073709551616)) % 18446744073709551616) < (env[32]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[75]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[75]! % 18446744073709551616))) || ((env[6]! != 0) && ((((env[1]! % 4294967296) + 1) % 4294967296) < (env[1]! % 4294967296))) || ((env[6]! != 0) && (!(((env[1]! % 4294967296) == ((2 + 18446744073709551616 - 1) % 18446744073709551616)) || (env[26]! != 0))) && ((((env[86]! % 4294967296) + 1) % 4294967296) < (env[86]! % 4294967296)))) then 1 else 0), (if (((env[19]! != 0) && ((!(env[11]! != 0)) || (env[12]! != 0))) || ((env[6]! != 0) && ((!(env[6]! != 0)) || (env[7]! != 0))) || ((env[13]! != 0) && (env[98]! != 0) && (!(env[99]! != 0))) || ((env[14]! != 0) && (env[96]! != 0) && (!(env[97]! != 0)))) then 1 else 0)], (((!(env[13]! != 0)) || ((env[91]! != 0) && (!(env[98]! != 0)) && ((!(env[98]! != 0)) || (env[99]! != 0)))) && ((!(env[14]! != 0)) || (((!(env[91]! != 0)) || (env[104]! != 0)) && ((!(env[96]! != 0)) || (env[97]! != 0)))) && ((!(env[18]! != 0)) || (env[91]! != 0))))
private def UpConverterCL_commitBody_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x19 := (reads[11]! != 0)
  let x20 := (if x19 then true else (reads[12]! != 0))
  let x21 := false
  let x22 := false
  let x23 := false
  let x24 := (if (reads[6]! != 0) then true else (reads[7]! != 0))
  let x25 := (reads[8]! != 0)
  let x26 := (reads[9]! != 0)
  let x27 := (reads[10]! % 256)
  let x28 := (if (reads[6]! != 0) then true else x21)
  let x29 := (if (reads[6]! != 0) then x25 else x22)
  let x30 := (if (reads[6]! != 0) then x26 else x23)
  let x31 := (reads[1]! % 4294967296)
  let x32 := ((x31 * 8) % 18446744073709551616)
  let x33 := 0
  let x34 := ((Nat.land (if ((x33 / 1) % 256) >= 8 then 0 else x27 / 2 ^ ((x33 / 1) % 256)) 1) == 1)
  let x35 := (if ((((x32 + x33) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x32 + x33) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x36 := (65535 - x35)
  let x37 := (Nat.land (reads[0]! % 65536) x36)
  let x38 := (if (reads[6]! != 0) then (if x34 then (Nat.lor x37 x35) else x37) else (reads[0]! % 65536))
  let x39 := (if (reads[6]! != 0) then ((x33 + 1) % 18446744073709551616) else x33)
  let x40 := (if (reads[6]! != 0) then ((Nat.land (if ((x39 / 1) % 256) >= 8 then 0 else x27 / 2 ^ ((x39 / 1) % 256)) 1) == 1) else x34)
  let x41 := (if ((((x32 + x39) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x32 + x39) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x42 := (65535 - x41)
  let x43 := (Nat.land x38 x42)
  let x44 := (if (reads[6]! != 0) then (if x40 then (Nat.lor x43 x41) else x43) else x38)
  let x45 := (if (reads[6]! != 0) then ((x39 + 1) % 18446744073709551616) else x39)
  let x46 := (if (reads[6]! != 0) then ((Nat.land (if ((x45 / 1) % 256) >= 8 then 0 else x27 / 2 ^ ((x45 / 1) % 256)) 1) == 1) else x40)
  let x47 := (if ((((x32 + x45) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x32 + x45) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x48 := (65535 - x47)
  let x49 := (Nat.land x44 x48)
  let x50 := (if (reads[6]! != 0) then (if x46 then (Nat.lor x49 x47) else x49) else x44)
  let x51 := (if (reads[6]! != 0) then ((x45 + 1) % 18446744073709551616) else x45)
  let x52 := (if (reads[6]! != 0) then ((Nat.land (if ((x51 / 1) % 256) >= 8 then 0 else x27 / 2 ^ ((x51 / 1) % 256)) 1) == 1) else x46)
  let x53 := (if ((((x32 + x51) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x32 + x51) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x54 := (65535 - x53)
  let x55 := (Nat.land x50 x54)
  let x56 := (if (reads[6]! != 0) then (if x52 then (Nat.lor x55 x53) else x55) else x50)
  let x57 := (if (reads[6]! != 0) then ((x51 + 1) % 18446744073709551616) else x51)
  let x58 := (if (reads[6]! != 0) then ((Nat.land (if ((x57 / 1) % 256) >= 8 then 0 else x27 / 2 ^ ((x57 / 1) % 256)) 1) == 1) else x52)
  let x59 := (if ((((x32 + x57) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x32 + x57) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x60 := (65535 - x59)
  let x61 := (Nat.land x56 x60)
  let x62 := (if (reads[6]! != 0) then (if x58 then (Nat.lor x61 x59) else x61) else x56)
  let x63 := (if (reads[6]! != 0) then ((x57 + 1) % 18446744073709551616) else x57)
  let x64 := (if (reads[6]! != 0) then ((Nat.land (if ((x63 / 1) % 256) >= 8 then 0 else x27 / 2 ^ ((x63 / 1) % 256)) 1) == 1) else x58)
  let x65 := (if ((((x32 + x63) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ ((((x32 + x63) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x66 := (65535 - x65)
  env |>.push (if x19 then 1 else 0) |>.push (if x20 then 1 else 0) |>.push (if x21 then 1 else 0) |>.push (if x22 then 1 else 0) |>.push (if x23 then 1 else 0) |>.push (if x24 then 1 else 0) |>.push (if x25 then 1 else 0) |>.push (if x26 then 1 else 0) |>.push x27 |>.push (if x28 then 1 else 0) |>.push (if x29 then 1 else 0) |>.push (if x30 then 1 else 0) |>.push x31 |>.push x32 |>.push x33 |>.push (if x34 then 1 else 0) |>.push x35 |>.push x36 |>.push x37 |>.push x38 |>.push x39 |>.push (if x40 then 1 else 0) |>.push x41 |>.push x42 |>.push x43 |>.push x44 |>.push x45 |>.push (if x46 then 1 else 0) |>.push x47 |>.push x48 |>.push x49 |>.push x50 |>.push x51 |>.push (if x52 then 1 else 0) |>.push x53 |>.push x54 |>.push x55 |>.push x56 |>.push x57 |>.push (if x58 then 1 else 0) |>.push x59 |>.push x60 |>.push x61 |>.push x62 |>.push x63 |>.push (if x64 then 1 else 0) |>.push x65 |>.push x66
private def UpConverterCL_commitBody_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x67 := (Nat.land (env[43]! % 65536) (env[47]! % 65536))
  let x68 := (if (reads[6]! != 0) then (if (env[45]! != 0) then (Nat.lor x67 (env[46]! % 65536)) else x67) else (env[43]! % 65536))
  let x69 := (if (reads[6]! != 0) then (((env[44]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[44]! % 18446744073709551616))
  let x70 := (if (reads[6]! != 0) then ((Nat.land (if ((x69 / 1) % 256) >= 8 then 0 else (env[8]! % 256) / 2 ^ ((x69 / 1) % 256)) 1) == 1) else (env[45]! != 0))
  let x71 := (if (((((env[13]! % 18446744073709551616) + x69) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ (((((env[13]! % 18446744073709551616) + x69) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x72 := (65535 - x71)
  let x73 := (Nat.land x68 x72)
  let x74 := (if (reads[6]! != 0) then (if x70 then (Nat.lor x73 x71) else x73) else x68)
  let x75 := (if (reads[6]! != 0) then ((x69 + 1) % 18446744073709551616) else x69)
  let x76 := (if (reads[6]! != 0) then ((Nat.land (if ((x75 / 1) % 256) >= 8 then 0 else (env[8]! % 256) / 2 ^ ((x75 / 1) % 256)) 1) == 1) else x70)
  let x77 := (if (((((env[13]! % 18446744073709551616) + x75) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (1 * 2 ^ (((((env[13]! % 18446744073709551616) + x75) % 18446744073709551616) / 1) % 65536)) % 65536)
  let x78 := (65535 - x77)
  let x79 := (Nat.land x74 x78)
  let x80 := (if (reads[6]! != 0) then (if x76 then (Nat.lor x79 x77) else x79) else x74)
  let x82 := (if (reads[6]! != 0) then (((reads[1]! % 4294967296) + 1) % 4294967296) else (reads[5]! % 4294967296))
  let x83 := ((reads[1]! % 4294967296) == ((2 + 18446744073709551616 - 1) % 18446744073709551616))
  let x84 := (x83 || (env[7]! != 0))
  let x85 := ((reads[6]! != 0) && x84)
  let x86 := (if x85 then ((0 / 1) % 4294967296) else (reads[1]! % 4294967296))
  let x87 := (if x85 then true else (reads[2]! != 0))
  let x88 := (!x84)
  let x89 := (if ((reads[6]! != 0) && x88) then ((x86 + 1) % 4294967296) else x86)
  let x90 := (if ((reads[6]! != 0) && x88 && (env[0]! != 0)) then false else x87)
  let x91 := (if ((!(reads[6]! != 0)) && (env[0]! != 0)) then false else x90)
  let x92 := (if (env[0]! != 0) then ((env[9]! != 0) && (env[10]! != 0)) else (reads[3]! != 0))
  let x93 := (if (env[0]! != 0) then ((env[9]! != 0) && (env[11]! != 0)) else (reads[4]! != 0))
  let x94 := (if ((!(env[0]! != 0)) && (env[9]! != 0)) then (x92 || (env[10]! != 0)) else x92)
  let x95 := (if ((!(env[0]! != 0)) && (env[9]! != 0)) then (x93 || (env[11]! != 0)) else x93)
  let x96 := (if (env[5]! != 0) then false else (reads[6]! != 0))
  let x97 := (if (env[5]! != 0) then false else (env[5]! != 0))
  let x98 := (if (env[1]! != 0) then false else (reads[11]! != 0))
  let x99 := (if (env[1]! != 0) then false else (env[1]! != 0))
  env |>.push x67 |>.push x68 |>.push x69 |>.push (if x70 then 1 else 0) |>.push x71 |>.push x72 |>.push x73 |>.push x74 |>.push x75 |>.push (if x76 then 1 else 0) |>.push x77 |>.push x78 |>.push x79 |>.push x80 |>.push x82 |>.push (if x83 then 1 else 0) |>.push (if x84 then 1 else 0) |>.push (if x85 then 1 else 0) |>.push x86 |>.push (if x87 then 1 else 0) |>.push (if x88 then 1 else 0) |>.push x89 |>.push (if x90 then 1 else 0) |>.push (if x91 then 1 else 0) |>.push (if x92 then 1 else 0) |>.push (if x93 then 1 else 0) |>.push (if x94 then 1 else 0) |>.push (if x95 then 1 else 0) |>.push (if x96 then 1 else 0) |>.push (if x97 then 1 else 0) |>.push (if x98 then 1 else 0) |>.push (if x99 then 1 else 0)
def UpConverterCL_commitBody : ActionBody where
  name := "UpConverterCL.commit"
  reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  writes := [0, 1, 2, 3, 4, 5, 6, 7, 11, 12]
  runReads := (fun reads =>
    let env := UpConverterCL_commitBody_chunk0 reads #[]
    let env := UpConverterCL_commitBody_chunk1 reads env
    [(env[61]! % 65536), (env[69]! % 4294967296), (if (env[71]! != 0) then 1 else 0), (if (env[74]! != 0) then 1 else 0), (if (env[75]! != 0) then 1 else 0), (env[62]! % 4294967296), (if (env[76]! != 0) then 1 else 0), (if (env[77]! != 0) then 1 else 0), (if (env[78]! != 0) then 1 else 0), (if (env[79]! != 0) then 1 else 0)])
def UpConverterCL_actionBodies : List ActionBody := [
  { name := "testbench(UpConverterCL.enq)",
    reads := [6, 7, 8, 9, 10, 14, 15, 16, 17],
    writes := [6, 7, 8, 9, 10],
    runReads := (fun reads =>
    let x106 := (reads[6]! != 0)
    let x107 := (reads[7]! != 0)
    let x108 := (reads[8]! % 256)
    let x109 := (if (reads[5]! != 0) then true else (reads[0]! != 0))
    let x110 := (if (reads[5]! != 0) then false else (reads[1]! != 0))
    let x111 := (if (reads[5]! != 0) then x106 else (reads[2]! != 0))
    let x112 := (if (reads[5]! != 0) then x107 else (reads[3]! != 0))
    let x113 := (if (reads[5]! != 0) then x108 else (reads[4]! % 256))
    [(if x109 then 1 else 0), (if x110 then 1 else 0), (if x111 then 1 else 0), (if x112 then 1 else 0), x113]) },
  { name := "testbench(UpConverterCL.deq)",
    reads := [0, 3, 4, 5, 11, 12, 13],
    writes := [11, 12, 19, 20, 21, 22],
    runReads := (fun reads =>
    let x100 := (reads[1]! != 0)
    let x101 := (reads[2]! != 0)
    let x102 := (reads[3]! % 4294967296)
    let x103 := (reads[0]! % 65536)
    let x104 := (if (reads[6]! != 0) then true else (reads[4]! != 0))
    let x105 := (if (reads[6]! != 0) then false else (reads[5]! != 0))
    [(if x104 then 1 else 0), (if x105 then 1 else 0), (if (if (reads[6]! != 0) then x100 else false) then 1 else 0), (if (if (reads[6]! != 0) then x101 else false) then 1 else 0), (if (reads[6]! != 0) then x103 else 0), (if (reads[6]! != 0) then x102 else 0)]) },
  { name := "testbench(UpConverterCL.peek)",
    reads := [0, 3, 4, 5, 18],
    writes := [23, 24, 25, 26],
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
  stateNames := ["data_state", "demux", "strobe", "first_state", "last_state", "token_count", "in_req.valid", "in_req.consumed", "in_req.payload.first", "in_req.payload.last", "in_req.payload.payload", "taken.valid", "taken.consumed"]
  inputNames := ["deq_called", "enq_called", "enq_arg0.first", "enq_arg0.last", "enq_arg0.payload", "peek_called"]
  outputNames := ["deq_ret.first", "deq_ret.last", "deq_ret.payload", "deq_ret.param", "peek_ret.first", "peek_ret.last", "peek_ret.payload", "peek_ret.param"]
  obligationNames := ["oob", "overflow", "slot-lifecycle"]
  leaves := UpConverterCL_leaves
  summaries := UpConverterCL_summaries
  actions := UpConverterCL_actions
  edges := UpConverterCL_edges
  order := UpConverterCL_order
  commitBody := UpConverterCL_commitBody
  actionBodies := UpConverterCL_actionBodies
  extSize := 27
  scheduleTabled := none

end RatchetFormalLean.Corpus
