import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## DownConverterCL: state=8 inputs=6 step=64 schedule=["testbench(DownConverterCL.enq)", "testbench(DownConverterCL.deq)", "testbench(DownConverterCL.peek)"] -/
def DownConverterCL_leaves : List Leaf := [
  ⟨0, "mux", .state, none⟩,
  ⟨1, "in_req.valid", .pendingSlot, none⟩,
  ⟨2, "in_req.consumed", .pendingSlot, none⟩,
  ⟨3, "in_req.payload.first", .state, none⟩,
  ⟨4, "in_req.payload.last", .state, none⟩,
  ⟨5, "in_req.payload.payload", .state, none⟩,
  ⟨6, "taken.valid", .pendingSlot, none⟩,
  ⟨7, "taken.consumed", .pendingSlot, none⟩,
]
def DownConverterCL_actions : List String := ["testbench(DownConverterCL.enq)", "testbench(DownConverterCL.deq)", "testbench(DownConverterCL.peek)"]
def DownConverterCL_edges : List Edge := [(0, 1), (0, 2)]
def DownConverterCL_order : List Nat := [0, 1, 2]
def DownConverterCL_init : List Nat := [0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0)]
private def DownConverterCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def DownConverterCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x14 := (if (env[6]! != 0) then true else (env[7]! != 0))
  let x15 := ((env[0]! % 4294967296) == ((2 + 18446744073709551616 - 1) % 18446744073709551616))
  let x16 := ((env[6]! != 0) && x15)
  let x17 := (if x16 then ((0 / 1) % 4294967296) else (env[0]! % 4294967296))
  let x18 := (if x16 then true else (env[2]! != 0))
  let x19 := (if ((env[6]! != 0) && (!x15)) then ((x17 + 1) % 4294967296) else x17)
  let x20 := (if x18 then false else (env[1]! != 0))
  let x21 := (if x18 then false else x18)
  let x22 := (if x14 then false else (env[6]! != 0))
  let x23 := (if x14 then false else x14)
  let x24 := (env[9]! != 0)
  let x25 := (env[10]! != 0)
  let x26 := (env[11]! % 65536)
  let x27 := (if (env[8]! != 0) then true else x20)
  let x28 := (if (env[8]! != 0) then false else x21)
  let x29 := (if (env[8]! != 0) then x24 else (env[3]! != 0))
  let x30 := (if (env[8]! != 0) then x25 else (env[4]! != 0))
  let x31 := (if (env[8]! != 0) then x26 else (env[5]! % 65536))
  let x32 := x29
  let x33 := x30
  let x34 := x31
  let x35 := x19
  let x36 := ((x35 * 8) % 18446744073709551616)
  let x37 := 0
  let x38 := 0
  let x39 := (255 - (if ((x38 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x38 / 1) % 256)) % 256))
  let x40 := (Nat.land x37 x39)
  let x41 := (if (env[12]! != 0) then (if ((Nat.land (if ((((x36 + x38) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x34 / 2 ^ ((((x36 + x38) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x40 (if ((x38 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x38 / 1) % 256)) % 256)) else x40) else x37)
  let x42 := (if (env[12]! != 0) then ((x38 + 1) % 18446744073709551616) else x38)
  let x43 := (255 - (if ((x42 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x42 / 1) % 256)) % 256))
  let x44 := (Nat.land x41 x43)
  let x45 := (if (env[12]! != 0) then (if ((Nat.land (if ((((x36 + x42) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x34 / 2 ^ ((((x36 + x42) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x44 (if ((x42 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x42 / 1) % 256)) % 256)) else x44) else x41)
  let x46 := (if (env[12]! != 0) then ((x42 + 1) % 18446744073709551616) else x42)
  let x47 := (255 - (if ((x46 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x46 / 1) % 256)) % 256))
  let x48 := (Nat.land x45 x47)
  let x49 := (if (env[12]! != 0) then (if ((Nat.land (if ((((x36 + x46) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x34 / 2 ^ ((((x36 + x46) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x48 (if ((x46 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x46 / 1) % 256)) % 256)) else x48) else x45)
  let x50 := (if (env[12]! != 0) then ((x46 + 1) % 18446744073709551616) else x46)
  let x51 := (255 - (if ((x50 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x50 / 1) % 256)) % 256))
  let x52 := (Nat.land x49 x51)
  let x53 := (if (env[12]! != 0) then (if ((Nat.land (if ((((x36 + x50) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x34 / 2 ^ ((((x36 + x50) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x52 (if ((x50 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x50 / 1) % 256)) % 256)) else x52) else x49)
  let x54 := (if (env[12]! != 0) then ((x50 + 1) % 18446744073709551616) else x50)
  let x55 := (255 - (if ((x54 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x54 / 1) % 256)) % 256))
  let x56 := (Nat.land x53 x55)
  let x57 := (if (env[12]! != 0) then (if ((Nat.land (if ((((x36 + x54) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x34 / 2 ^ ((((x36 + x54) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x56 (if ((x54 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x54 / 1) % 256)) % 256)) else x56) else x53)
  let x58 := (if (env[12]! != 0) then ((x54 + 1) % 18446744073709551616) else x54)
  let x59 := (255 - (if ((x58 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x58 / 1) % 256)) % 256))
  let x60 := (Nat.land x57 x59)
  let x61 := (if (env[12]! != 0) then (if ((Nat.land (if ((((x36 + x58) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x34 / 2 ^ ((((x36 + x58) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x60 (if ((x58 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x58 / 1) % 256)) % 256)) else x60) else x57)
  let x62 := (if (env[12]! != 0) then ((x58 + 1) % 18446744073709551616) else x58)
  let x63 := (255 - (if ((x62 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x62 / 1) % 256)) % 256))
  let x64 := (Nat.land x61 x63)
  let x65 := (if (env[12]! != 0) then (if ((Nat.land (if ((((x36 + x62) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x34 / 2 ^ ((((x36 + x62) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x64 (if ((x62 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x62 / 1) % 256)) % 256)) else x64) else x61)
  let x66 := (if (env[12]! != 0) then ((x62 + 1) % 18446744073709551616) else x62)
  let x67 := (255 - (if ((x66 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x66 / 1) % 256)) % 256))
  let x68 := (Nat.land x65 x67)
  let x69 := (if (env[12]! != 0) then (if ((Nat.land (if ((((x36 + x66) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x34 / 2 ^ ((((x36 + x66) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x68 (if ((x66 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x66 / 1) % 256)) % 256)) else x68) else x65)
  let x70 := (if (env[12]! != 0) then ((x66 + 1) % 18446744073709551616) else x66)
  let x71 := (if (env[12]! != 0) then true else x22)
  let x72 := (if (env[12]! != 0) then false else x23)
  let x73 := x29
  let x74 := x30
  let x75 := x31
  let x76 := x19
  let x77 := ((x76 * 8) % 18446744073709551616)
  env |>.push (if x14 then 1 else 0) |>.push (if x15 then 1 else 0) |>.push (if x16 then 1 else 0) |>.push x17 |>.push (if x18 then 1 else 0) |>.push x19 |>.push (if x20 then 1 else 0) |>.push (if x21 then 1 else 0) |>.push (if x22 then 1 else 0) |>.push (if x23 then 1 else 0) |>.push (if x24 then 1 else 0) |>.push (if x25 then 1 else 0) |>.push x26 |>.push (if x27 then 1 else 0) |>.push (if x28 then 1 else 0) |>.push (if x29 then 1 else 0) |>.push (if x30 then 1 else 0) |>.push x31 |>.push (if x32 then 1 else 0) |>.push (if x33 then 1 else 0) |>.push x34 |>.push x35 |>.push x36 |>.push x37 |>.push x38 |>.push x39 |>.push x40 |>.push x41 |>.push x42 |>.push x43 |>.push x44 |>.push x45 |>.push x46 |>.push x47 |>.push x48 |>.push x49 |>.push x50 |>.push x51 |>.push x52 |>.push x53 |>.push x54 |>.push x55 |>.push x56 |>.push x57 |>.push x58 |>.push x59 |>.push x60 |>.push x61 |>.push x62 |>.push x63 |>.push x64 |>.push x65 |>.push x66 |>.push x67 |>.push x68 |>.push x69 |>.push x70 |>.push (if x71 then 1 else 0) |>.push (if x72 then 1 else 0) |>.push (if x73 then 1 else 0) |>.push (if x74 then 1 else 0) |>.push x75 |>.push x76 |>.push x77
private def DownConverterCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x78 := 0
  let x79 := 0
  let x80 := (255 - (if ((x79 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x79 / 1) % 256)) % 256))
  let x81 := (Nat.land x78 x80)
  let x82 := (if (env[13]! != 0) then (if ((Nat.land (if (((((env[77]! % 18446744073709551616) + x79) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (env[75]! % 65536) / 2 ^ (((((env[77]! % 18446744073709551616) + x79) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x81 (if ((x79 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x79 / 1) % 256)) % 256)) else x81) else x78)
  let x83 := (if (env[13]! != 0) then ((x79 + 1) % 18446744073709551616) else x79)
  let x84 := (255 - (if ((x83 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x83 / 1) % 256)) % 256))
  let x85 := (Nat.land x82 x84)
  let x86 := (if (env[13]! != 0) then (if ((Nat.land (if (((((env[77]! % 18446744073709551616) + x83) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (env[75]! % 65536) / 2 ^ (((((env[77]! % 18446744073709551616) + x83) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x85 (if ((x83 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x83 / 1) % 256)) % 256)) else x85) else x82)
  let x87 := (if (env[13]! != 0) then ((x83 + 1) % 18446744073709551616) else x83)
  let x88 := (255 - (if ((x87 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x87 / 1) % 256)) % 256))
  let x89 := (Nat.land x86 x88)
  let x90 := (if (env[13]! != 0) then (if ((Nat.land (if (((((env[77]! % 18446744073709551616) + x87) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (env[75]! % 65536) / 2 ^ (((((env[77]! % 18446744073709551616) + x87) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x89 (if ((x87 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x87 / 1) % 256)) % 256)) else x89) else x86)
  let x91 := (if (env[13]! != 0) then ((x87 + 1) % 18446744073709551616) else x87)
  let x92 := (255 - (if ((x91 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x91 / 1) % 256)) % 256))
  let x93 := (Nat.land x90 x92)
  let x94 := (if (env[13]! != 0) then (if ((Nat.land (if (((((env[77]! % 18446744073709551616) + x91) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (env[75]! % 65536) / 2 ^ (((((env[77]! % 18446744073709551616) + x91) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x93 (if ((x91 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x91 / 1) % 256)) % 256)) else x93) else x90)
  let x95 := (if (env[13]! != 0) then ((x91 + 1) % 18446744073709551616) else x91)
  let x96 := (255 - (if ((x95 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x95 / 1) % 256)) % 256))
  let x97 := (Nat.land x94 x96)
  let x98 := (if (env[13]! != 0) then (if ((Nat.land (if (((((env[77]! % 18446744073709551616) + x95) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (env[75]! % 65536) / 2 ^ (((((env[77]! % 18446744073709551616) + x95) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x97 (if ((x95 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x95 / 1) % 256)) % 256)) else x97) else x94)
  let x99 := (if (env[13]! != 0) then ((x95 + 1) % 18446744073709551616) else x95)
  let x100 := (255 - (if ((x99 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x99 / 1) % 256)) % 256))
  let x101 := (Nat.land x98 x100)
  let x102 := (if (env[13]! != 0) then (if ((Nat.land (if (((((env[77]! % 18446744073709551616) + x99) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (env[75]! % 65536) / 2 ^ (((((env[77]! % 18446744073709551616) + x99) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x101 (if ((x99 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x99 / 1) % 256)) % 256)) else x101) else x98)
  let x103 := (if (env[13]! != 0) then ((x99 + 1) % 18446744073709551616) else x99)
  let x104 := (255 - (if ((x103 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x103 / 1) % 256)) % 256))
  let x105 := (Nat.land x102 x104)
  let x106 := (if (env[13]! != 0) then (if ((Nat.land (if (((((env[77]! % 18446744073709551616) + x103) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (env[75]! % 65536) / 2 ^ (((((env[77]! % 18446744073709551616) + x103) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x105 (if ((x103 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x103 / 1) % 256)) % 256)) else x105) else x102)
  let x107 := (if (env[13]! != 0) then ((x103 + 1) % 18446744073709551616) else x103)
  let x108 := (255 - (if ((x107 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x107 / 1) % 256)) % 256))
  let x109 := (Nat.land x106 x108)
  let x110 := (if (env[13]! != 0) then (if ((Nat.land (if (((((env[77]! % 18446744073709551616) + x107) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else (env[75]! % 65536) / 2 ^ (((((env[77]! % 18446744073709551616) + x107) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x109 (if ((x107 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x107 / 1) % 256)) % 256)) else x109) else x106)
  let x111 := (if (env[13]! != 0) then ((x107 + 1) % 18446744073709551616) else x107)
  env |>.push x78 |>.push x79 |>.push x80 |>.push x81 |>.push x82 |>.push x83 |>.push x84 |>.push x85 |>.push x86 |>.push x87 |>.push x88 |>.push x89 |>.push x90 |>.push x91 |>.push x92 |>.push x93 |>.push x94 |>.push x95 |>.push x96 |>.push x97 |>.push x98 |>.push x99 |>.push x100 |>.push x101 |>.push x102 |>.push x103 |>.push x104 |>.push x105 |>.push x106 |>.push x107 |>.push x108 |>.push x109 |>.push x110 |>.push x111
def DownConverterCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := DownConverterCL_cse env
  let env := DownConverterCL_chunk0 env cseEnv
  let env := DownConverterCL_chunk1 env cseEnv
  let cse0 := ((env[0]! % 4294967296) == ((2 + 18446744073709551616 - 1) % 18446744073709551616))
  let cse1 := ((env[19]! % 4294967296) == ((2 + 18446744073709551616 - 1) % 18446744073709551616))
  let cse2 := (if cse1 then 1 else 0)
  ([(env[19]! % 4294967296), (if (env[27]! != 0) then 1 else 0), (if (env[28]! != 0) then 1 else 0), (if (env[29]! != 0) then 1 else 0), (if (env[30]! != 0) then 1 else 0), (env[31]! % 65536), (if (env[71]! != 0) then 1 else 0), (if (env[72]! != 0) then 1 else 0)], [(if (if (env[12]! != 0) then ((env[32]! != 0) && ((env[19]! % 4294967296) == 0)) else false) then 1 else 0), (if (if (env[12]! != 0) then ((env[33]! != 0) && cse1) else false) then 1 else 0), (if (env[12]! != 0) then (env[69]! % 256) else 0), (if (env[12]! != 0) then cse2 else 0), (if (if (env[13]! != 0) then ((env[73]! != 0) && ((env[19]! % 4294967296) == 0)) else false) then 1 else 0), (if (if (env[13]! != 0) then ((env[74]! != 0) && cse1) else false) then 1 else 0), (if (env[13]! != 0) then (env[110]! % 256) else 0), (if (env[13]! != 0) then cse2 else 0)], [(if (((env[12]! != 0) && ((((env[36]! % 18446744073709551616) + (env[38]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[12]! != 0) && ((env[38]! % 18446744073709551616) >= 8)) || ((env[12]! != 0) && ((((env[36]! % 18446744073709551616) + (env[42]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[12]! != 0) && ((env[42]! % 18446744073709551616) >= 8)) || ((env[12]! != 0) && ((((env[36]! % 18446744073709551616) + (env[46]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[12]! != 0) && ((env[46]! % 18446744073709551616) >= 8)) || ((env[12]! != 0) && ((((env[36]! % 18446744073709551616) + (env[50]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[12]! != 0) && ((env[50]! % 18446744073709551616) >= 8)) || ((env[12]! != 0) && ((((env[36]! % 18446744073709551616) + (env[54]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[12]! != 0) && ((env[54]! % 18446744073709551616) >= 8)) || ((env[12]! != 0) && ((((env[36]! % 18446744073709551616) + (env[58]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[12]! != 0) && ((env[58]! % 18446744073709551616) >= 8)) || ((env[12]! != 0) && ((((env[36]! % 18446744073709551616) + (env[62]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[12]! != 0) && ((env[62]! % 18446744073709551616) >= 8)) || ((env[12]! != 0) && ((((env[36]! % 18446744073709551616) + (env[66]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[12]! != 0) && ((env[66]! % 18446744073709551616) >= 8)) || ((env[13]! != 0) && ((((env[77]! % 18446744073709551616) + (env[79]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[13]! != 0) && ((env[79]! % 18446744073709551616) >= 8)) || ((env[13]! != 0) && ((((env[77]! % 18446744073709551616) + (env[83]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[13]! != 0) && ((env[83]! % 18446744073709551616) >= 8)) || ((env[13]! != 0) && ((((env[77]! % 18446744073709551616) + (env[87]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[13]! != 0) && ((env[87]! % 18446744073709551616) >= 8)) || ((env[13]! != 0) && ((((env[77]! % 18446744073709551616) + (env[91]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[13]! != 0) && ((env[91]! % 18446744073709551616) >= 8)) || ((env[13]! != 0) && ((((env[77]! % 18446744073709551616) + (env[95]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[13]! != 0) && ((env[95]! % 18446744073709551616) >= 8)) || ((env[13]! != 0) && ((((env[77]! % 18446744073709551616) + (env[99]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[13]! != 0) && ((env[99]! % 18446744073709551616) >= 8)) || ((env[13]! != 0) && ((((env[77]! % 18446744073709551616) + (env[103]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[13]! != 0) && ((env[103]! % 18446744073709551616) >= 8)) || ((env[13]! != 0) && ((((env[77]! % 18446744073709551616) + (env[107]! % 18446744073709551616)) % 18446744073709551616) >= 16)) || ((env[13]! != 0) && ((env[107]! % 18446744073709551616) >= 8))) then 1 else 0), (if (((env[6]! != 0) && (!cse0) && ((((env[17]! % 4294967296) + 1) % 4294967296) < (env[17]! % 4294967296))) || ((env[12]! != 0) && (!(8 == 0)) && (!((if 8 = 0 then 18446744073709551615 else (((env[35]! % 18446744073709551616) * 8) % 18446744073709551616) / 8) == (env[35]! % 18446744073709551616)))) || ((env[12]! != 0) && ((((env[36]! % 18446744073709551616) + (env[38]! % 18446744073709551616)) % 18446744073709551616) < (env[36]! % 18446744073709551616))) || ((env[12]! != 0) && ((((env[38]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[38]! % 18446744073709551616))) || ((env[12]! != 0) && ((((env[36]! % 18446744073709551616) + (env[42]! % 18446744073709551616)) % 18446744073709551616) < (env[36]! % 18446744073709551616))) || ((env[12]! != 0) && ((((env[42]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[42]! % 18446744073709551616))) || ((env[12]! != 0) && ((((env[36]! % 18446744073709551616) + (env[46]! % 18446744073709551616)) % 18446744073709551616) < (env[36]! % 18446744073709551616))) || ((env[12]! != 0) && ((((env[46]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[46]! % 18446744073709551616))) || ((env[12]! != 0) && ((((env[36]! % 18446744073709551616) + (env[50]! % 18446744073709551616)) % 18446744073709551616) < (env[36]! % 18446744073709551616))) || ((env[12]! != 0) && ((((env[50]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[50]! % 18446744073709551616))) || ((env[12]! != 0) && ((((env[36]! % 18446744073709551616) + (env[54]! % 18446744073709551616)) % 18446744073709551616) < (env[36]! % 18446744073709551616))) || ((env[12]! != 0) && ((((env[54]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[54]! % 18446744073709551616))) || ((env[12]! != 0) && ((((env[36]! % 18446744073709551616) + (env[58]! % 18446744073709551616)) % 18446744073709551616) < (env[36]! % 18446744073709551616))) || ((env[12]! != 0) && ((((env[58]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[58]! % 18446744073709551616))) || ((env[12]! != 0) && ((((env[36]! % 18446744073709551616) + (env[62]! % 18446744073709551616)) % 18446744073709551616) < (env[36]! % 18446744073709551616))) || ((env[12]! != 0) && ((((env[62]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[62]! % 18446744073709551616))) || ((env[12]! != 0) && ((((env[36]! % 18446744073709551616) + (env[66]! % 18446744073709551616)) % 18446744073709551616) < (env[36]! % 18446744073709551616))) || ((env[12]! != 0) && ((((env[66]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[66]! % 18446744073709551616))) || ((env[13]! != 0) && (!(8 == 0)) && (!((if 8 = 0 then 18446744073709551615 else (((env[76]! % 18446744073709551616) * 8) % 18446744073709551616) / 8) == (env[76]! % 18446744073709551616)))) || ((env[13]! != 0) && ((((env[77]! % 18446744073709551616) + (env[79]! % 18446744073709551616)) % 18446744073709551616) < (env[77]! % 18446744073709551616))) || ((env[13]! != 0) && ((((env[79]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[79]! % 18446744073709551616))) || ((env[13]! != 0) && ((((env[77]! % 18446744073709551616) + (env[83]! % 18446744073709551616)) % 18446744073709551616) < (env[77]! % 18446744073709551616))) || ((env[13]! != 0) && ((((env[83]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[83]! % 18446744073709551616))) || ((env[13]! != 0) && ((((env[77]! % 18446744073709551616) + (env[87]! % 18446744073709551616)) % 18446744073709551616) < (env[77]! % 18446744073709551616))) || ((env[13]! != 0) && ((((env[87]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[87]! % 18446744073709551616))) || ((env[13]! != 0) && ((((env[77]! % 18446744073709551616) + (env[91]! % 18446744073709551616)) % 18446744073709551616) < (env[77]! % 18446744073709551616))) || ((env[13]! != 0) && ((((env[91]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[91]! % 18446744073709551616))) || ((env[13]! != 0) && ((((env[77]! % 18446744073709551616) + (env[95]! % 18446744073709551616)) % 18446744073709551616) < (env[77]! % 18446744073709551616))) || ((env[13]! != 0) && ((((env[95]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[95]! % 18446744073709551616))) || ((env[13]! != 0) && ((((env[77]! % 18446744073709551616) + (env[99]! % 18446744073709551616)) % 18446744073709551616) < (env[77]! % 18446744073709551616))) || ((env[13]! != 0) && ((((env[99]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[99]! % 18446744073709551616))) || ((env[13]! != 0) && ((((env[77]! % 18446744073709551616) + (env[103]! % 18446744073709551616)) % 18446744073709551616) < (env[77]! % 18446744073709551616))) || ((env[13]! != 0) && ((((env[103]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[103]! % 18446744073709551616))) || ((env[13]! != 0) && ((((env[77]! % 18446744073709551616) + (env[107]! % 18446744073709551616)) % 18446744073709551616) < (env[77]! % 18446744073709551616))) || ((env[13]! != 0) && ((((env[107]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[107]! % 18446744073709551616)))) then 1 else 0), (if (((env[6]! != 0) && ((!(env[6]! != 0)) || (env[7]! != 0))) || ((env[6]! != 0) && cse0 && ((!(env[1]! != 0)) || (env[2]! != 0))) || ((env[8]! != 0) && (env[20]! != 0) && (!(env[21]! != 0))) || ((env[12]! != 0) && (!(env[27]! != 0))) || ((env[12]! != 0) && (env[22]! != 0) && (!(env[23]! != 0))) || ((env[13]! != 0) && (!(env[27]! != 0)))) then 1 else 0)], (((!(env[8]! != 0)) || (!(env[20]! != 0)) || (env[21]! != 0)) && ((!(env[12]! != 0)) || ((env[27]! != 0) && (!(env[22]! != 0)) && ((!(env[22]! != 0)) || (env[23]! != 0)))) && ((!(env[13]! != 0)) || (env[27]! != 0))))
def DownConverterCL_commitBody : ActionBody where
  name := "DownConverterCL.commit"
  reads := [0, 1, 2, 6, 7]
  writes := [0, 1, 2, 6, 7]
  runReads := (fun reads =>
    let x14 := (if (reads[3]! != 0) then true else (reads[4]! != 0))
    let x15 := ((reads[0]! % 4294967296) == ((2 + 18446744073709551616 - 1) % 18446744073709551616))
    let x16 := ((reads[3]! != 0) && x15)
    let x17 := (if x16 then ((0 / 1) % 4294967296) else (reads[0]! % 4294967296))
    let x18 := (if x16 then true else (reads[2]! != 0))
    let x19 := (if ((reads[3]! != 0) && (!x15)) then ((x17 + 1) % 4294967296) else x17)
    let x20 := (if x18 then false else (reads[1]! != 0))
    let x21 := (if x18 then false else x18)
    let x22 := (if x14 then false else (reads[3]! != 0))
    let x23 := (if x14 then false else x14)
    [x19, (if x20 then 1 else 0), (if x21 then 1 else 0), (if x22 then 1 else 0), (if x23 then 1 else 0)])
def DownConverterCL_actionBodies : List ActionBody := [
  { name := "testbench(DownConverterCL.enq)",
    reads := [1, 2, 3, 4, 5, 8, 9, 10, 11],
    writes := [1, 2, 3, 4, 5],
    runReads := (fun reads =>
    let x24 := (reads[6]! != 0)
    let x25 := (reads[7]! != 0)
    let x26 := (reads[8]! % 65536)
    let x27 := (if (reads[5]! != 0) then true else (reads[0]! != 0))
    let x28 := (if (reads[5]! != 0) then false else (reads[1]! != 0))
    let x29 := (if (reads[5]! != 0) then x24 else (reads[2]! != 0))
    let x30 := (if (reads[5]! != 0) then x25 else (reads[3]! != 0))
    let x31 := (if (reads[5]! != 0) then x26 else (reads[4]! % 65536))
    [(if x27 then 1 else 0), (if x28 then 1 else 0), (if x29 then 1 else 0), (if x30 then 1 else 0), x31]) },
  { name := "testbench(DownConverterCL.deq)",
    reads := [0, 3, 4, 5, 6, 7, 12],
    writes := [6, 7, 14, 15, 16, 17],
    runReads := (fun reads =>
    let cse0 := ((reads[0]! % 4294967296) == ((2 + 18446744073709551616 - 1) % 18446744073709551616))
    let x32 := (reads[1]! != 0)
    let x33 := (reads[2]! != 0)
    let x34 := (reads[3]! % 65536)
    let x35 := (reads[0]! % 4294967296)
    let x36 := ((x35 * 8) % 18446744073709551616)
    let x37 := 0
    let x38 := 0
    let x15 := (255 - (if ((x38 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x38 / 1) % 256)) % 256))
    let x16 := (Nat.land x37 x15)
    let x41 := (if (reads[6]! != 0) then (if ((Nat.land (if ((((x36 + x38) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x34 / 2 ^ ((((x36 + x38) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x16 (if ((x38 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x38 / 1) % 256)) % 256)) else x16) else x37)
    let x42 := (if (reads[6]! != 0) then ((x38 + 1) % 18446744073709551616) else x38)
    let x39 := (255 - (if ((x42 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x42 / 1) % 256)) % 256))
    let x40 := (Nat.land x41 x39)
    let x45 := (if (reads[6]! != 0) then (if ((Nat.land (if ((((x36 + x42) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x34 / 2 ^ ((((x36 + x42) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x40 (if ((x42 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x42 / 1) % 256)) % 256)) else x40) else x41)
    let x46 := (if (reads[6]! != 0) then ((x42 + 1) % 18446744073709551616) else x42)
    let x43 := (255 - (if ((x46 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x46 / 1) % 256)) % 256))
    let x44 := (Nat.land x45 x43)
    let x49 := (if (reads[6]! != 0) then (if ((Nat.land (if ((((x36 + x46) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x34 / 2 ^ ((((x36 + x46) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x44 (if ((x46 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x46 / 1) % 256)) % 256)) else x44) else x45)
    let x50 := (if (reads[6]! != 0) then ((x46 + 1) % 18446744073709551616) else x46)
    let x47 := (255 - (if ((x50 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x50 / 1) % 256)) % 256))
    let x48 := (Nat.land x49 x47)
    let x53 := (if (reads[6]! != 0) then (if ((Nat.land (if ((((x36 + x50) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x34 / 2 ^ ((((x36 + x50) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x48 (if ((x50 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x50 / 1) % 256)) % 256)) else x48) else x49)
    let x54 := (if (reads[6]! != 0) then ((x50 + 1) % 18446744073709551616) else x50)
    let x51 := (255 - (if ((x54 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x54 / 1) % 256)) % 256))
    let x52 := (Nat.land x53 x51)
    let x57 := (if (reads[6]! != 0) then (if ((Nat.land (if ((((x36 + x54) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x34 / 2 ^ ((((x36 + x54) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x52 (if ((x54 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x54 / 1) % 256)) % 256)) else x52) else x53)
    let x58 := (if (reads[6]! != 0) then ((x54 + 1) % 18446744073709551616) else x54)
    let x55 := (255 - (if ((x58 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x58 / 1) % 256)) % 256))
    let x56 := (Nat.land x57 x55)
    let x61 := (if (reads[6]! != 0) then (if ((Nat.land (if ((((x36 + x58) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x34 / 2 ^ ((((x36 + x58) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x56 (if ((x58 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x58 / 1) % 256)) % 256)) else x56) else x57)
    let x62 := (if (reads[6]! != 0) then ((x58 + 1) % 18446744073709551616) else x58)
    let x59 := (255 - (if ((x62 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x62 / 1) % 256)) % 256))
    let x60 := (Nat.land x61 x59)
    let x65 := (if (reads[6]! != 0) then (if ((Nat.land (if ((((x36 + x62) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x34 / 2 ^ ((((x36 + x62) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x60 (if ((x62 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x62 / 1) % 256)) % 256)) else x60) else x61)
    let x66 := (if (reads[6]! != 0) then ((x62 + 1) % 18446744073709551616) else x62)
    let x63 := (255 - (if ((x66 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x66 / 1) % 256)) % 256))
    let x64 := (Nat.land x65 x63)
    let x69 := (if (reads[6]! != 0) then (if ((Nat.land (if ((((x36 + x66) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x34 / 2 ^ ((((x36 + x66) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x64 (if ((x66 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x66 / 1) % 256)) % 256)) else x64) else x65)
    let x71 := (if (reads[6]! != 0) then true else (reads[4]! != 0))
    let x72 := (if (reads[6]! != 0) then false else (reads[5]! != 0))
    [(if x71 then 1 else 0), (if x72 then 1 else 0), (if (if (reads[6]! != 0) then (x32 && ((reads[0]! % 4294967296) == 0)) else false) then 1 else 0), (if (if (reads[6]! != 0) then (x33 && cse0) else false) then 1 else 0), (if (reads[6]! != 0) then x69 else 0), (if (reads[6]! != 0) then (if cse0 then 1 else 0) else 0)]) },
  { name := "testbench(DownConverterCL.peek)",
    reads := [0, 3, 4, 5, 13],
    writes := [18, 19, 20, 21],
    runReads := (fun reads =>
    let cse0 := ((reads[0]! % 4294967296) == ((2 + 18446744073709551616 - 1) % 18446744073709551616))
    let x73 := (reads[1]! != 0)
    let x74 := (reads[2]! != 0)
    let x75 := (reads[3]! % 65536)
    let x76 := (reads[0]! % 4294967296)
    let x77 := ((x76 * 8) % 18446744073709551616)
    let x78 := 0
    let x79 := 0
    let x15 := (255 - (if ((x79 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x79 / 1) % 256)) % 256))
    let x16 := (Nat.land x78 x15)
    let x82 := (if (reads[4]! != 0) then (if ((Nat.land (if ((((x77 + x79) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x75 / 2 ^ ((((x77 + x79) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x16 (if ((x79 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x79 / 1) % 256)) % 256)) else x16) else x78)
    let x83 := (if (reads[4]! != 0) then ((x79 + 1) % 18446744073709551616) else x79)
    let x39 := (255 - (if ((x83 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x83 / 1) % 256)) % 256))
    let x40 := (Nat.land x82 x39)
    let x86 := (if (reads[4]! != 0) then (if ((Nat.land (if ((((x77 + x83) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x75 / 2 ^ ((((x77 + x83) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x40 (if ((x83 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x83 / 1) % 256)) % 256)) else x40) else x82)
    let x87 := (if (reads[4]! != 0) then ((x83 + 1) % 18446744073709551616) else x83)
    let x43 := (255 - (if ((x87 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x87 / 1) % 256)) % 256))
    let x44 := (Nat.land x86 x43)
    let x90 := (if (reads[4]! != 0) then (if ((Nat.land (if ((((x77 + x87) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x75 / 2 ^ ((((x77 + x87) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x44 (if ((x87 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x87 / 1) % 256)) % 256)) else x44) else x86)
    let x91 := (if (reads[4]! != 0) then ((x87 + 1) % 18446744073709551616) else x87)
    let x47 := (255 - (if ((x91 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x91 / 1) % 256)) % 256))
    let x48 := (Nat.land x90 x47)
    let x94 := (if (reads[4]! != 0) then (if ((Nat.land (if ((((x77 + x91) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x75 / 2 ^ ((((x77 + x91) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x48 (if ((x91 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x91 / 1) % 256)) % 256)) else x48) else x90)
    let x95 := (if (reads[4]! != 0) then ((x91 + 1) % 18446744073709551616) else x91)
    let x51 := (255 - (if ((x95 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x95 / 1) % 256)) % 256))
    let x52 := (Nat.land x94 x51)
    let x98 := (if (reads[4]! != 0) then (if ((Nat.land (if ((((x77 + x95) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x75 / 2 ^ ((((x77 + x95) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x52 (if ((x95 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x95 / 1) % 256)) % 256)) else x52) else x94)
    let x99 := (if (reads[4]! != 0) then ((x95 + 1) % 18446744073709551616) else x95)
    let x55 := (255 - (if ((x99 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x99 / 1) % 256)) % 256))
    let x56 := (Nat.land x98 x55)
    let x102 := (if (reads[4]! != 0) then (if ((Nat.land (if ((((x77 + x99) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x75 / 2 ^ ((((x77 + x99) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x56 (if ((x99 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x99 / 1) % 256)) % 256)) else x56) else x98)
    let x103 := (if (reads[4]! != 0) then ((x99 + 1) % 18446744073709551616) else x99)
    let x59 := (255 - (if ((x103 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x103 / 1) % 256)) % 256))
    let x60 := (Nat.land x102 x59)
    let x106 := (if (reads[4]! != 0) then (if ((Nat.land (if ((((x77 + x103) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x75 / 2 ^ ((((x77 + x103) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x60 (if ((x103 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x103 / 1) % 256)) % 256)) else x60) else x102)
    let x107 := (if (reads[4]! != 0) then ((x103 + 1) % 18446744073709551616) else x103)
    let x63 := (255 - (if ((x107 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x107 / 1) % 256)) % 256))
    let x64 := (Nat.land x106 x63)
    let x110 := (if (reads[4]! != 0) then (if ((Nat.land (if ((((x77 + x107) % 18446744073709551616) / 1) % 65536) >= 16 then 0 else x75 / 2 ^ ((((x77 + x107) % 18446744073709551616) / 1) % 65536)) 1) == 1) then (Nat.lor x64 (if ((x107 / 1) % 256) >= 8 then 0 else (1 * 2 ^ ((x107 / 1) % 256)) % 256)) else x64) else x106)
    [(if (if (reads[4]! != 0) then (x73 && ((reads[0]! % 4294967296) == 0)) else false) then 1 else 0), (if (if (reads[4]! != 0) then (x74 && cse0) else false) then 1 else 0), (if (reads[4]! != 0) then x110 else 0), (if (reads[4]! != 0) then (if cse0 then 1 else 0) else 0)]) },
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
  stateNames := ["mux", "in_req.valid", "in_req.consumed", "in_req.payload.first", "in_req.payload.last", "in_req.payload.payload", "taken.valid", "taken.consumed"]
  inputNames := ["enq_called", "enq_arg0.first", "enq_arg0.last", "enq_arg0.payload", "deq_called", "peek_called"]
  outputNames := ["deq_ret.first", "deq_ret.last", "deq_ret.payload", "deq_ret.param", "peek_ret.first", "peek_ret.last", "peek_ret.payload", "peek_ret.param"]
  obligationNames := ["oob", "overflow", "slot-lifecycle"]
  leaves := DownConverterCL_leaves
  summaries := DownConverterCL_summaries
  actions := DownConverterCL_actions
  edges := DownConverterCL_edges
  order := DownConverterCL_order
  commitBody := DownConverterCL_commitBody
  actionBodies := DownConverterCL_actionBodies
  extSize := 22
  scheduleTabled := none

end RatchetFormalLean.Corpus
