import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## DownConverterCL: state=9 inputs=7 step=68 schedule=["testbench(DownConverterCL.enq)", "testbench(DownConverterCL.deq)", "testbench(DownConverterCL.peek)"] -/
def DownConverterCL_leaves : List Leaf := [
  ⟨0, "mux", .state, none⟩,
  ⟨1, "in_req.valid", .pendingSlot, none⟩,
  ⟨2, "in_req.consumed", .pendingSlot, none⟩,
  ⟨3, "in_req.payload.first", .state, none⟩,
  ⟨4, "in_req.payload.last", .state, none⟩,
  ⟨5, "in_req.payload.payload", .state, none⟩,
  ⟨6, "in_req.payload.param", .state, none⟩,
  ⟨7, "taken.valid", .pendingSlot, none⟩,
  ⟨8, "taken.consumed", .pendingSlot, none⟩,
]
def DownConverterCL_actions : List String := ["testbench(DownConverterCL.enq)", "testbench(DownConverterCL.deq)", "testbench(DownConverterCL.peek)"]
def DownConverterCL_edges : List Edge := [(0, 1), (0, 2)]
def DownConverterCL_order : List Nat := [0, 1, 2]
def DownConverterCL_init : List Nat := [0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), (if false then 1 else 0)]
private def DownConverterCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def DownConverterCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x16 := (if (env[7]! != 0) then true else (env[8]! != 0))
  let x17 := ((env[0]! % 4294967296) == ((2 + 18446744073709551616 - 1) % 18446744073709551616))
  let x18 := ((env[7]! != 0) && x17)
  let x19 := (if x18 then ((0 / 1) % 4294967296) else (env[0]! % 4294967296))
  let x20 := (if x18 then true else (env[2]! != 0))
  let x21 := (if ((env[7]! != 0) && (!x17)) then ((x19 + 1) % 4294967296) else x19)
  let x22 := (if x20 then false else (env[1]! != 0))
  let x23 := (if x20 then false else x20)
  let x24 := (if x16 then false else (env[7]! != 0))
  let x25 := (if x16 then false else x16)
  let x26 := (env[10]! != 0)
  let x27 := (env[11]! != 0)
  let x28 := (env[13]! % 18446744073709551616)
  let x29 := (env[12]! % 65536)
  let x30 := (if (env[9]! != 0) then true else x22)
  let x31 := (if (env[9]! != 0) then false else x23)
  let x32 := (if (env[9]! != 0) then x26 else (env[3]! != 0))
  let x33 := (if (env[9]! != 0) then x27 else (env[4]! != 0))
  let x34 := (if (env[9]! != 0) then x28 else (env[6]! % 18446744073709551616))
  let x35 := (if (env[9]! != 0) then x29 else (env[5]! % 65536))
  let x36 := x32
  let x37 := x33
  let x38 := x34
  let x39 := x35
  let x40 := x21
  let x41 := ((x40 * 8) % 18446744073709551616)
  let x42 := 0
  let x43 := 0
  let x44 := (255 - (if ((x43 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x43 / 1) % 256)) % 256))
  let x45 := (Nat.land x42 x44)
  let x46 := (if (env[14]! != 0) then (if ((Nat.land (if ((((x41 + x43) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x39 / 2 ^ ((((x41 + x43) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x45 (if ((x43 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x43 / 1) % 256)) % 256)) else x45) else x42)
  let x47 := (if (env[14]! != 0) then ((x43 + 1) % 18446744073709551616) else x43)
  let x48 := (255 - (if ((x47 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x47 / 1) % 256)) % 256))
  let x49 := (Nat.land x46 x48)
  let x50 := (if (env[14]! != 0) then (if ((Nat.land (if ((((x41 + x47) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x39 / 2 ^ ((((x41 + x47) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x49 (if ((x47 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x47 / 1) % 256)) % 256)) else x49) else x46)
  let x51 := (if (env[14]! != 0) then ((x47 + 1) % 18446744073709551616) else x47)
  let x52 := (255 - (if ((x51 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x51 / 1) % 256)) % 256))
  let x53 := (Nat.land x50 x52)
  let x54 := (if (env[14]! != 0) then (if ((Nat.land (if ((((x41 + x51) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x39 / 2 ^ ((((x41 + x51) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x53 (if ((x51 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x51 / 1) % 256)) % 256)) else x53) else x50)
  let x55 := (if (env[14]! != 0) then ((x51 + 1) % 18446744073709551616) else x51)
  let x56 := (255 - (if ((x55 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x55 / 1) % 256)) % 256))
  let x57 := (Nat.land x54 x56)
  let x58 := (if (env[14]! != 0) then (if ((Nat.land (if ((((x41 + x55) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x39 / 2 ^ ((((x41 + x55) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x57 (if ((x55 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x55 / 1) % 256)) % 256)) else x57) else x54)
  let x59 := (if (env[14]! != 0) then ((x55 + 1) % 18446744073709551616) else x55)
  let x60 := (255 - (if ((x59 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x59 / 1) % 256)) % 256))
  let x61 := (Nat.land x58 x60)
  let x62 := (if (env[14]! != 0) then (if ((Nat.land (if ((((x41 + x59) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x39 / 2 ^ ((((x41 + x59) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x61 (if ((x59 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x59 / 1) % 256)) % 256)) else x61) else x58)
  let x63 := (if (env[14]! != 0) then ((x59 + 1) % 18446744073709551616) else x59)
  let x64 := (255 - (if ((x63 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x63 / 1) % 256)) % 256))
  let x65 := (Nat.land x62 x64)
  let x66 := (if (env[14]! != 0) then (if ((Nat.land (if ((((x41 + x63) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x39 / 2 ^ ((((x41 + x63) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x65 (if ((x63 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x63 / 1) % 256)) % 256)) else x65) else x62)
  let x67 := (if (env[14]! != 0) then ((x63 + 1) % 18446744073709551616) else x63)
  let x68 := (255 - (if ((x67 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x67 / 1) % 256)) % 256))
  let x69 := (Nat.land x66 x68)
  let x70 := (if (env[14]! != 0) then (if ((Nat.land (if ((((x41 + x67) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x39 / 2 ^ ((((x41 + x67) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x69 (if ((x67 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x67 / 1) % 256)) % 256)) else x69) else x66)
  let x71 := (if (env[14]! != 0) then ((x67 + 1) % 18446744073709551616) else x67)
  let x72 := (255 - (if ((x71 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x71 / 1) % 256)) % 256))
  let x73 := (Nat.land x70 x72)
  let x74 := (if (env[14]! != 0) then (if ((Nat.land (if ((((x41 + x71) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x39 / 2 ^ ((((x41 + x71) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x73 (if ((x71 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x71 / 1) % 256)) % 256)) else x73) else x70)
  let x75 := (if (env[14]! != 0) then ((x71 + 1) % 18446744073709551616) else x71)
  let x76 := (if (env[14]! != 0) then true else x24)
  let x77 := (if (env[14]! != 0) then false else x25)
  let x78 := x32
  let x79 := x33
  env |>.push (if x16 then 1 else 0) |>.push (if x17 then 1 else 0) |>.push (if x18 then 1 else 0) |>.push x19 |>.push (if x20 then 1 else 0) |>.push x21 |>.push (if x22 then 1 else 0) |>.push (if x23 then 1 else 0) |>.push (if x24 then 1 else 0) |>.push (if x25 then 1 else 0) |>.push (if x26 then 1 else 0) |>.push (if x27 then 1 else 0) |>.push x28 |>.push x29 |>.push (if x30 then 1 else 0) |>.push (if x31 then 1 else 0) |>.push (if x32 then 1 else 0) |>.push (if x33 then 1 else 0) |>.push x34 |>.push x35 |>.push (if x36 then 1 else 0) |>.push (if x37 then 1 else 0) |>.push x38 |>.push x39 |>.push x40 |>.push x41 |>.push x42 |>.push x43 |>.push x44 |>.push x45 |>.push x46 |>.push x47 |>.push x48 |>.push x49 |>.push x50 |>.push x51 |>.push x52 |>.push x53 |>.push x54 |>.push x55 |>.push x56 |>.push x57 |>.push x58 |>.push x59 |>.push x60 |>.push x61 |>.push x62 |>.push x63 |>.push x64 |>.push x65 |>.push x66 |>.push x67 |>.push x68 |>.push x69 |>.push x70 |>.push x71 |>.push x72 |>.push x73 |>.push x74 |>.push x75 |>.push (if x76 then 1 else 0) |>.push (if x77 then 1 else 0) |>.push (if x78 then 1 else 0) |>.push (if x79 then 1 else 0)
private def DownConverterCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x80 := (env[34]! % 18446744073709551616)
  let x81 := (env[35]! % 65536)
  let x82 := (env[21]! % 4294967296)
  let x83 := ((x82 * 8) % 18446744073709551616)
  let x84 := 0
  let x85 := 0
  let x86 := (255 - (if ((x85 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x85 / 1) % 256)) % 256))
  let x87 := (Nat.land x84 x86)
  let x88 := (if (env[15]! != 0) then (if ((Nat.land (if ((((x83 + x85) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x81 / 2 ^ ((((x83 + x85) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x87 (if ((x85 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x85 / 1) % 256)) % 256)) else x87) else x84)
  let x89 := (if (env[15]! != 0) then ((x85 + 1) % 18446744073709551616) else x85)
  let x90 := (255 - (if ((x89 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x89 / 1) % 256)) % 256))
  let x91 := (Nat.land x88 x90)
  let x92 := (if (env[15]! != 0) then (if ((Nat.land (if ((((x83 + x89) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x81 / 2 ^ ((((x83 + x89) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x91 (if ((x89 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x89 / 1) % 256)) % 256)) else x91) else x88)
  let x93 := (if (env[15]! != 0) then ((x89 + 1) % 18446744073709551616) else x89)
  let x94 := (255 - (if ((x93 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x93 / 1) % 256)) % 256))
  let x95 := (Nat.land x92 x94)
  let x96 := (if (env[15]! != 0) then (if ((Nat.land (if ((((x83 + x93) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x81 / 2 ^ ((((x83 + x93) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x95 (if ((x93 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x93 / 1) % 256)) % 256)) else x95) else x92)
  let x97 := (if (env[15]! != 0) then ((x93 + 1) % 18446744073709551616) else x93)
  let x98 := (255 - (if ((x97 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x97 / 1) % 256)) % 256))
  let x99 := (Nat.land x96 x98)
  let x100 := (if (env[15]! != 0) then (if ((Nat.land (if ((((x83 + x97) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x81 / 2 ^ ((((x83 + x97) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x99 (if ((x97 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x97 / 1) % 256)) % 256)) else x99) else x96)
  let x101 := (if (env[15]! != 0) then ((x97 + 1) % 18446744073709551616) else x97)
  let x102 := (255 - (if ((x101 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x101 / 1) % 256)) % 256))
  let x103 := (Nat.land x100 x102)
  let x104 := (if (env[15]! != 0) then (if ((Nat.land (if ((((x83 + x101) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x81 / 2 ^ ((((x83 + x101) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x103 (if ((x101 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x101 / 1) % 256)) % 256)) else x103) else x100)
  let x105 := (if (env[15]! != 0) then ((x101 + 1) % 18446744073709551616) else x101)
  let x106 := (255 - (if ((x105 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x105 / 1) % 256)) % 256))
  let x107 := (Nat.land x104 x106)
  let x108 := (if (env[15]! != 0) then (if ((Nat.land (if ((((x83 + x105) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x81 / 2 ^ ((((x83 + x105) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x107 (if ((x105 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x105 / 1) % 256)) % 256)) else x107) else x104)
  let x109 := (if (env[15]! != 0) then ((x105 + 1) % 18446744073709551616) else x105)
  let x110 := (255 - (if ((x109 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x109 / 1) % 256)) % 256))
  let x111 := (Nat.land x108 x110)
  let x112 := (if (env[15]! != 0) then (if ((Nat.land (if ((((x83 + x109) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x81 / 2 ^ ((((x83 + x109) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x111 (if ((x109 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x109 / 1) % 256)) % 256)) else x111) else x108)
  let x113 := (if (env[15]! != 0) then ((x109 + 1) % 18446744073709551616) else x109)
  let x114 := (255 - (if ((x113 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x113 / 1) % 256)) % 256))
  let x115 := (Nat.land x112 x114)
  let x116 := (if (env[15]! != 0) then (if ((Nat.land (if ((((x83 + x113) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x81 / 2 ^ ((((x83 + x113) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x115 (if ((x113 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x113 / 1) % 256)) % 256)) else x115) else x112)
  let x117 := (if (env[15]! != 0) then ((x113 + 1) % 18446744073709551616) else x113)
  env |>.push x80 |>.push x81 |>.push x82 |>.push x83 |>.push x84 |>.push x85 |>.push x86 |>.push x87 |>.push x88 |>.push x89 |>.push x90 |>.push x91 |>.push x92 |>.push x93 |>.push x94 |>.push x95 |>.push x96 |>.push x97 |>.push x98 |>.push x99 |>.push x100 |>.push x101 |>.push x102 |>.push x103 |>.push x104 |>.push x105 |>.push x106 |>.push x107 |>.push x108 |>.push x109 |>.push x110 |>.push x111 |>.push x112 |>.push x113 |>.push x114 |>.push x115 |>.push x116 |>.push x117
def DownConverterCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := DownConverterCL_cse env
  let env := DownConverterCL_chunk0 env cseEnv
  let env := DownConverterCL_chunk1 env cseEnv
  let cse0 := ((env[0]! % 4294967296) == ((2 + 18446744073709551616 - 1) % 18446744073709551616))
  let cse1 := ((env[21]! % 4294967296) == ((2 + 18446744073709551616 - 1) % 18446744073709551616))
  let cse2 := (if cse1 then 1 else 0)
  ([(env[21]! % 4294967296), (if (env[30]! != 0) then 1 else 0), (if (env[31]! != 0) then 1 else 0), (if (env[32]! != 0) then 1 else 0), (if (env[33]! != 0) then 1 else 0), (env[35]! % 65536), (env[34]! % 18446744073709551616), (if (env[76]! != 0) then 1 else 0), (if (env[77]! != 0) then 1 else 0)], [(if (if (env[14]! != 0) then ((env[36]! != 0) && ((env[21]! % 4294967296) == 0)) else false) then 1 else 0), (if (if (env[14]! != 0) then ((env[37]! != 0) && cse1) else false) then 1 else 0), (if (env[14]! != 0) then (env[74]! % 256) else 0), (if (env[14]! != 0) then cse2 else 0), (if (if (env[15]! != 0) then ((env[78]! != 0) && ((env[21]! % 4294967296) == 0)) else false) then 1 else 0), (if (if (env[15]! != 0) then ((env[79]! != 0) && cse1) else false) then 1 else 0), (if (env[15]! != 0) then (env[116]! % 256) else 0), (if (env[15]! != 0) then cse2 else 0)], [(if (((env[14]! != 0) && ((((env[41]! % 18446744073709551616) + (env[43]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[14]! != 0) && ((env[43]! % 18446744073709551616) >= 8)) || ((env[14]! != 0) && ((((env[41]! % 18446744073709551616) + (env[47]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[14]! != 0) && ((env[47]! % 18446744073709551616) >= 8)) || ((env[14]! != 0) && ((((env[41]! % 18446744073709551616) + (env[51]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[14]! != 0) && ((env[51]! % 18446744073709551616) >= 8)) || ((env[14]! != 0) && ((((env[41]! % 18446744073709551616) + (env[55]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[14]! != 0) && ((env[55]! % 18446744073709551616) >= 8)) || ((env[14]! != 0) && ((((env[41]! % 18446744073709551616) + (env[59]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[14]! != 0) && ((env[59]! % 18446744073709551616) >= 8)) || ((env[14]! != 0) && ((((env[41]! % 18446744073709551616) + (env[63]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[14]! != 0) && ((env[63]! % 18446744073709551616) >= 8)) || ((env[14]! != 0) && ((((env[41]! % 18446744073709551616) + (env[67]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[14]! != 0) && ((env[67]! % 18446744073709551616) >= 8)) || ((env[14]! != 0) && ((((env[41]! % 18446744073709551616) + (env[71]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[14]! != 0) && ((env[71]! % 18446744073709551616) >= 8)) || ((env[15]! != 0) && ((((env[83]! % 18446744073709551616) + (env[85]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[15]! != 0) && ((env[85]! % 18446744073709551616) >= 8)) || ((env[15]! != 0) && ((((env[83]! % 18446744073709551616) + (env[89]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[15]! != 0) && ((env[89]! % 18446744073709551616) >= 8)) || ((env[15]! != 0) && ((((env[83]! % 18446744073709551616) + (env[93]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[15]! != 0) && ((env[93]! % 18446744073709551616) >= 8)) || ((env[15]! != 0) && ((((env[83]! % 18446744073709551616) + (env[97]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[15]! != 0) && ((env[97]! % 18446744073709551616) >= 8)) || ((env[15]! != 0) && ((((env[83]! % 18446744073709551616) + (env[101]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[15]! != 0) && ((env[101]! % 18446744073709551616) >= 8)) || ((env[15]! != 0) && ((((env[83]! % 18446744073709551616) + (env[105]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[15]! != 0) && ((env[105]! % 18446744073709551616) >= 8)) || ((env[15]! != 0) && ((((env[83]! % 18446744073709551616) + (env[109]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[15]! != 0) && ((env[109]! % 18446744073709551616) >= 8)) || ((env[15]! != 0) && ((((env[83]! % 18446744073709551616) + (env[113]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[15]! != 0) && ((env[113]! % 18446744073709551616) >= 8))) then 1 else 0), (if (((env[7]! != 0) && (!cse0) && ((((env[19]! % 4294967296) + 1) % 4294967296) < (env[19]! % 4294967296))) || ((env[14]! != 0) && (!(8 == 0)) && (!((if 8 = 0 then 18446744073709551615 else (((env[40]! % 18446744073709551616) * 8) % 18446744073709551616) / 8) == (env[40]! % 18446744073709551616)))) || ((env[14]! != 0) && ((((env[41]! % 18446744073709551616) + (env[43]! % 18446744073709551616)) % 18446744073709551616) < (env[41]! % 18446744073709551616))) || ((env[14]! != 0) && ((((env[43]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[43]! % 18446744073709551616))) || ((env[14]! != 0) && ((((env[41]! % 18446744073709551616) + (env[47]! % 18446744073709551616)) % 18446744073709551616) < (env[41]! % 18446744073709551616))) || ((env[14]! != 0) && ((((env[47]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[47]! % 18446744073709551616))) || ((env[14]! != 0) && ((((env[41]! % 18446744073709551616) + (env[51]! % 18446744073709551616)) % 18446744073709551616) < (env[41]! % 18446744073709551616))) || ((env[14]! != 0) && ((((env[51]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[51]! % 18446744073709551616))) || ((env[14]! != 0) && ((((env[41]! % 18446744073709551616) + (env[55]! % 18446744073709551616)) % 18446744073709551616) < (env[41]! % 18446744073709551616))) || ((env[14]! != 0) && ((((env[55]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[55]! % 18446744073709551616))) || ((env[14]! != 0) && ((((env[41]! % 18446744073709551616) + (env[59]! % 18446744073709551616)) % 18446744073709551616) < (env[41]! % 18446744073709551616))) || ((env[14]! != 0) && ((((env[59]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[59]! % 18446744073709551616))) || ((env[14]! != 0) && ((((env[41]! % 18446744073709551616) + (env[63]! % 18446744073709551616)) % 18446744073709551616) < (env[41]! % 18446744073709551616))) || ((env[14]! != 0) && ((((env[63]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[63]! % 18446744073709551616))) || ((env[14]! != 0) && ((((env[41]! % 18446744073709551616) + (env[67]! % 18446744073709551616)) % 18446744073709551616) < (env[41]! % 18446744073709551616))) || ((env[14]! != 0) && ((((env[67]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[67]! % 18446744073709551616))) || ((env[14]! != 0) && ((((env[41]! % 18446744073709551616) + (env[71]! % 18446744073709551616)) % 18446744073709551616) < (env[41]! % 18446744073709551616))) || ((env[14]! != 0) && ((((env[71]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[71]! % 18446744073709551616))) || ((env[15]! != 0) && (!(8 == 0)) && (!((if 8 = 0 then 18446744073709551615 else (((env[82]! % 18446744073709551616) * 8) % 18446744073709551616) / 8) == (env[82]! % 18446744073709551616)))) || ((env[15]! != 0) && ((((env[83]! % 18446744073709551616) + (env[85]! % 18446744073709551616)) % 18446744073709551616) < (env[83]! % 18446744073709551616))) || ((env[15]! != 0) && ((((env[85]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[85]! % 18446744073709551616))) || ((env[15]! != 0) && ((((env[83]! % 18446744073709551616) + (env[89]! % 18446744073709551616)) % 18446744073709551616) < (env[83]! % 18446744073709551616))) || ((env[15]! != 0) && ((((env[89]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[89]! % 18446744073709551616))) || ((env[15]! != 0) && ((((env[83]! % 18446744073709551616) + (env[93]! % 18446744073709551616)) % 18446744073709551616) < (env[83]! % 18446744073709551616))) || ((env[15]! != 0) && ((((env[93]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[93]! % 18446744073709551616))) || ((env[15]! != 0) && ((((env[83]! % 18446744073709551616) + (env[97]! % 18446744073709551616)) % 18446744073709551616) < (env[83]! % 18446744073709551616))) || ((env[15]! != 0) && ((((env[97]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[97]! % 18446744073709551616))) || ((env[15]! != 0) && ((((env[83]! % 18446744073709551616) + (env[101]! % 18446744073709551616)) % 18446744073709551616) < (env[83]! % 18446744073709551616))) || ((env[15]! != 0) && ((((env[101]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[101]! % 18446744073709551616))) || ((env[15]! != 0) && ((((env[83]! % 18446744073709551616) + (env[105]! % 18446744073709551616)) % 18446744073709551616) < (env[83]! % 18446744073709551616))) || ((env[15]! != 0) && ((((env[105]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[105]! % 18446744073709551616))) || ((env[15]! != 0) && ((((env[83]! % 18446744073709551616) + (env[109]! % 18446744073709551616)) % 18446744073709551616) < (env[83]! % 18446744073709551616))) || ((env[15]! != 0) && ((((env[109]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[109]! % 18446744073709551616))) || ((env[15]! != 0) && ((((env[83]! % 18446744073709551616) + (env[113]! % 18446744073709551616)) % 18446744073709551616) < (env[83]! % 18446744073709551616))) || ((env[15]! != 0) && ((((env[113]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[113]! % 18446744073709551616)))) then 1 else 0), (if (((env[7]! != 0) && ((!(env[7]! != 0)) || (env[8]! != 0))) || ((env[7]! != 0) && cse0 && ((!(env[1]! != 0)) || (env[2]! != 0))) || ((env[9]! != 0) && (env[22]! != 0) && (!(env[23]! != 0))) || ((env[14]! != 0) && (!(env[30]! != 0))) || ((env[14]! != 0) && (env[24]! != 0) && (!(env[25]! != 0))) || ((env[15]! != 0) && (!(env[30]! != 0)))) then 1 else 0)], (((!(env[9]! != 0)) || (!(env[22]! != 0)) || (env[23]! != 0)) && ((!(env[14]! != 0)) || ((env[30]! != 0) && (!(env[24]! != 0)) && ((!(env[24]! != 0)) || (env[25]! != 0)))) && ((!(env[15]! != 0)) || (env[30]! != 0))))
def DownConverterCL_commitBody : ActionBody where
  name := "DownConverterCL.commit"
  reads := [0, 1, 2, 7, 8]
  writes := [0, 1, 2, 7, 8]
  runReads := (fun reads =>
    let x16 := (if (reads[3]! != 0) then true else (reads[4]! != 0))
    let x17 := ((reads[0]! % 4294967296) == ((2 + 18446744073709551616 - 1) % 18446744073709551616))
    let x18 := ((reads[3]! != 0) && x17)
    let x19 := (if x18 then ((0 / 1) % 4294967296) else (reads[0]! % 4294967296))
    let x20 := (if x18 then true else (reads[2]! != 0))
    let x21 := (if ((reads[3]! != 0) && (!x17)) then ((x19 + 1) % 4294967296) else x19)
    let x22 := (if x20 then false else (reads[1]! != 0))
    let x23 := (if x20 then false else x20)
    let x24 := (if x16 then false else (reads[3]! != 0))
    let x25 := (if x16 then false else x16)
    [x21, (if x22 then 1 else 0), (if x23 then 1 else 0), (if x24 then 1 else 0), (if x25 then 1 else 0)])
def DownConverterCL_actionBodies : List ActionBody := [
  { name := "testbench(DownConverterCL.enq)",
    reads := [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13],
    writes := [1, 2, 3, 4, 5, 6],
    runReads := (fun reads =>
    let x26 := (reads[7]! != 0)
    let x27 := (reads[8]! != 0)
    let x28 := (reads[10]! % 18446744073709551616)
    let x29 := (reads[9]! % 65536)
    let x30 := (if (reads[6]! != 0) then true else (reads[0]! != 0))
    let x31 := (if (reads[6]! != 0) then false else (reads[1]! != 0))
    let x32 := (if (reads[6]! != 0) then x26 else (reads[2]! != 0))
    let x33 := (if (reads[6]! != 0) then x27 else (reads[3]! != 0))
    let x34 := (if (reads[6]! != 0) then x28 else (reads[5]! % 18446744073709551616))
    let x35 := (if (reads[6]! != 0) then x29 else (reads[4]! % 65536))
    [(if x30 then 1 else 0), (if x31 then 1 else 0), (if x32 then 1 else 0), (if x33 then 1 else 0), x35, x34]) },
  { name := "testbench(DownConverterCL.deq)",
    reads := [0, 3, 4, 5, 7, 8, 14],
    writes := [7, 8, 16, 17, 18, 19],
    runReads := (fun reads =>
    let cse0 := ((reads[0]! % 4294967296) == ((2 + 18446744073709551616 - 1) % 18446744073709551616))
    let x36 := (reads[1]! != 0)
    let x37 := (reads[2]! != 0)
    let x39 := (reads[3]! % 65536)
    let x40 := (reads[0]! % 4294967296)
    let x41 := ((x40 * 8) % 18446744073709551616)
    let x42 := 0
    let x43 := 0
    let x17 := (255 - (if ((x43 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x43 / 1) % 256)) % 256))
    let x18 := (Nat.land x42 x17)
    let x46 := (if (reads[6]! != 0) then (if ((Nat.land (if ((((x41 + x43) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x39 / 2 ^ ((((x41 + x43) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x18 (if ((x43 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x43 / 1) % 256)) % 256)) else x18) else x42)
    let x47 := (if (reads[6]! != 0) then ((x43 + 1) % 18446744073709551616) else x43)
    let x44 := (255 - (if ((x47 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x47 / 1) % 256)) % 256))
    let x45 := (Nat.land x46 x44)
    let x50 := (if (reads[6]! != 0) then (if ((Nat.land (if ((((x41 + x47) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x39 / 2 ^ ((((x41 + x47) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x45 (if ((x47 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x47 / 1) % 256)) % 256)) else x45) else x46)
    let x51 := (if (reads[6]! != 0) then ((x47 + 1) % 18446744073709551616) else x47)
    let x48 := (255 - (if ((x51 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x51 / 1) % 256)) % 256))
    let x49 := (Nat.land x50 x48)
    let x54 := (if (reads[6]! != 0) then (if ((Nat.land (if ((((x41 + x51) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x39 / 2 ^ ((((x41 + x51) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x49 (if ((x51 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x51 / 1) % 256)) % 256)) else x49) else x50)
    let x55 := (if (reads[6]! != 0) then ((x51 + 1) % 18446744073709551616) else x51)
    let x52 := (255 - (if ((x55 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x55 / 1) % 256)) % 256))
    let x53 := (Nat.land x54 x52)
    let x58 := (if (reads[6]! != 0) then (if ((Nat.land (if ((((x41 + x55) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x39 / 2 ^ ((((x41 + x55) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x53 (if ((x55 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x55 / 1) % 256)) % 256)) else x53) else x54)
    let x59 := (if (reads[6]! != 0) then ((x55 + 1) % 18446744073709551616) else x55)
    let x56 := (255 - (if ((x59 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x59 / 1) % 256)) % 256))
    let x57 := (Nat.land x58 x56)
    let x62 := (if (reads[6]! != 0) then (if ((Nat.land (if ((((x41 + x59) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x39 / 2 ^ ((((x41 + x59) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x57 (if ((x59 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x59 / 1) % 256)) % 256)) else x57) else x58)
    let x63 := (if (reads[6]! != 0) then ((x59 + 1) % 18446744073709551616) else x59)
    let x60 := (255 - (if ((x63 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x63 / 1) % 256)) % 256))
    let x61 := (Nat.land x62 x60)
    let x66 := (if (reads[6]! != 0) then (if ((Nat.land (if ((((x41 + x63) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x39 / 2 ^ ((((x41 + x63) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x61 (if ((x63 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x63 / 1) % 256)) % 256)) else x61) else x62)
    let x67 := (if (reads[6]! != 0) then ((x63 + 1) % 18446744073709551616) else x63)
    let x64 := (255 - (if ((x67 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x67 / 1) % 256)) % 256))
    let x65 := (Nat.land x66 x64)
    let x70 := (if (reads[6]! != 0) then (if ((Nat.land (if ((((x41 + x67) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x39 / 2 ^ ((((x41 + x67) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x65 (if ((x67 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x67 / 1) % 256)) % 256)) else x65) else x66)
    let x71 := (if (reads[6]! != 0) then ((x67 + 1) % 18446744073709551616) else x67)
    let x68 := (255 - (if ((x71 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x71 / 1) % 256)) % 256))
    let x69 := (Nat.land x70 x68)
    let x74 := (if (reads[6]! != 0) then (if ((Nat.land (if ((((x41 + x71) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x39 / 2 ^ ((((x41 + x71) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x69 (if ((x71 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x71 / 1) % 256)) % 256)) else x69) else x70)
    let x76 := (if (reads[6]! != 0) then true else (reads[4]! != 0))
    let x77 := (if (reads[6]! != 0) then false else (reads[5]! != 0))
    [(if x76 then 1 else 0), (if x77 then 1 else 0), (if (if (reads[6]! != 0) then (x36 && ((reads[0]! % 4294967296) == 0)) else false) then 1 else 0), (if (if (reads[6]! != 0) then (x37 && cse0) else false) then 1 else 0), (if (reads[6]! != 0) then x74 else 0), (if (reads[6]! != 0) then (if cse0 then 1 else 0) else 0)]) },
  { name := "testbench(DownConverterCL.peek)",
    reads := [0, 3, 4, 5, 15],
    writes := [20, 21, 22, 23],
    runReads := (fun reads =>
    let cse0 := ((reads[0]! % 4294967296) == ((2 + 18446744073709551616 - 1) % 18446744073709551616))
    let x78 := (reads[1]! != 0)
    let x79 := (reads[2]! != 0)
    let x81 := (reads[3]! % 65536)
    let x82 := (reads[0]! % 4294967296)
    let x83 := ((x82 * 8) % 18446744073709551616)
    let x84 := 0
    let x85 := 0
    let x17 := (255 - (if ((x85 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x85 / 1) % 256)) % 256))
    let x18 := (Nat.land x84 x17)
    let x88 := (if (reads[4]! != 0) then (if ((Nat.land (if ((((x83 + x85) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x81 / 2 ^ ((((x83 + x85) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x18 (if ((x85 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x85 / 1) % 256)) % 256)) else x18) else x84)
    let x89 := (if (reads[4]! != 0) then ((x85 + 1) % 18446744073709551616) else x85)
    let x44 := (255 - (if ((x89 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x89 / 1) % 256)) % 256))
    let x45 := (Nat.land x88 x44)
    let x92 := (if (reads[4]! != 0) then (if ((Nat.land (if ((((x83 + x89) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x81 / 2 ^ ((((x83 + x89) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x45 (if ((x89 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x89 / 1) % 256)) % 256)) else x45) else x88)
    let x93 := (if (reads[4]! != 0) then ((x89 + 1) % 18446744073709551616) else x89)
    let x48 := (255 - (if ((x93 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x93 / 1) % 256)) % 256))
    let x49 := (Nat.land x92 x48)
    let x96 := (if (reads[4]! != 0) then (if ((Nat.land (if ((((x83 + x93) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x81 / 2 ^ ((((x83 + x93) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x49 (if ((x93 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x93 / 1) % 256)) % 256)) else x49) else x92)
    let x97 := (if (reads[4]! != 0) then ((x93 + 1) % 18446744073709551616) else x93)
    let x52 := (255 - (if ((x97 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x97 / 1) % 256)) % 256))
    let x53 := (Nat.land x96 x52)
    let x100 := (if (reads[4]! != 0) then (if ((Nat.land (if ((((x83 + x97) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x81 / 2 ^ ((((x83 + x97) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x53 (if ((x97 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x97 / 1) % 256)) % 256)) else x53) else x96)
    let x101 := (if (reads[4]! != 0) then ((x97 + 1) % 18446744073709551616) else x97)
    let x56 := (255 - (if ((x101 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x101 / 1) % 256)) % 256))
    let x57 := (Nat.land x100 x56)
    let x104 := (if (reads[4]! != 0) then (if ((Nat.land (if ((((x83 + x101) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x81 / 2 ^ ((((x83 + x101) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x57 (if ((x101 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x101 / 1) % 256)) % 256)) else x57) else x100)
    let x105 := (if (reads[4]! != 0) then ((x101 + 1) % 18446744073709551616) else x101)
    let x60 := (255 - (if ((x105 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x105 / 1) % 256)) % 256))
    let x61 := (Nat.land x104 x60)
    let x108 := (if (reads[4]! != 0) then (if ((Nat.land (if ((((x83 + x105) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x81 / 2 ^ ((((x83 + x105) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x61 (if ((x105 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x105 / 1) % 256)) % 256)) else x61) else x104)
    let x109 := (if (reads[4]! != 0) then ((x105 + 1) % 18446744073709551616) else x105)
    let x64 := (255 - (if ((x109 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x109 / 1) % 256)) % 256))
    let x65 := (Nat.land x108 x64)
    let x112 := (if (reads[4]! != 0) then (if ((Nat.land (if ((((x83 + x109) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x81 / 2 ^ ((((x83 + x109) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x65 (if ((x109 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x109 / 1) % 256)) % 256)) else x65) else x108)
    let x113 := (if (reads[4]! != 0) then ((x109 + 1) % 18446744073709551616) else x109)
    let x68 := (255 - (if ((x113 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x113 / 1) % 256)) % 256))
    let x69 := (Nat.land x112 x68)
    let x116 := (if (reads[4]! != 0) then (if ((Nat.land (if ((((x83 + x113) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x81 / 2 ^ ((((x83 + x113) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x69 (if ((x113 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x113 / 1) % 256)) % 256)) else x69) else x112)
    [(if (if (reads[4]! != 0) then (x78 && ((reads[0]! % 4294967296) == 0)) else false) then 1 else 0), (if (if (reads[4]! != 0) then (x79 && cse0) else false) then 1 else 0), (if (reads[4]! != 0) then x116 else 0), (if (reads[4]! != 0) then (if cse0 then 1 else 0) else 0)]) },
]
def DownConverterCL_summaries : List (String × Summary) :=
  DownConverterCL_actionBodies.map fun b => (b.name, b.summary)
def DownConverterCL_edgeComplete : Bool :=
  edgeCompleteBool DownConverterCL_actionBodies DownConverterCL_edges
theorem DownConverterCL_edgeComplete_true : DownConverterCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem DownConverterCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (DownConverterCL_actionBodies.map ActionBody.toAction) DownConverterCL_edges o₁)
    (h₂ : isLinearExtension (DownConverterCL_actionBodies.map ActionBody.toAction) DownConverterCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match DownConverterCL_commitBody.toAction.run s with | .ok s' => execSchedule (DownConverterCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match DownConverterCL_commitBody.toAction.run s with | .ok s' => execSchedule (DownConverterCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant DownConverterCL_commitBody DownConverterCL_actionBodies DownConverterCL_edges DownConverterCL_edgeComplete_true h₁ h₂ s
def comp_DownConverterCL : CorpusComp where
  name := "DownConverterCL"
  init := DownConverterCL_init
  step := DownConverterCL_step
  stateNames := ["mux", "in_req.valid", "in_req.consumed", "in_req.payload.first", "in_req.payload.last", "in_req.payload.payload", "in_req.payload.param", "taken.valid", "taken.consumed"]
  inputNames := ["enq_called", "enq_arg0.first", "enq_arg0.last", "enq_arg0.payload", "enq_arg0.param", "deq_called", "peek_called"]
  outputNames := ["deq_ret.first", "deq_ret.last", "deq_ret.payload", "deq_ret.param", "peek_ret.first", "peek_ret.last", "peek_ret.payload", "peek_ret.param"]
  obligationNames := ["oob", "overflow", "slot-lifecycle"]
  leaves := DownConverterCL_leaves
  summaries := DownConverterCL_summaries
  actions := DownConverterCL_actions
  edges := DownConverterCL_edges
  order := DownConverterCL_order
  commitBody := DownConverterCL_commitBody
  actionBodies := DownConverterCL_actionBodies
  extSize := 24
  scheduleTabled := none

end RatchetFormalLean.Corpus
