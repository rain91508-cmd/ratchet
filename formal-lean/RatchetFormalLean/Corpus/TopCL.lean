import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## TopCL: state=31 inputs=1 step=54 schedule=["source.send_once", "stage.up_process", "stage.up_send", "testbench(TopCL.send)"] -/
def TopCL_leaves : List Leaf := [
  ⟨0, "source.cur", .state, none⟩,
  ⟨1, "source.cur_next.valid", .pendingSlot, none⟩,
  ⟨2, "source.cur_next.value", .next, none⟩,
  ⟨3, "stage.val", .state, none⟩,
  ⟨4, "stage.req.valid", .pendingSlot, none⟩,
  ⟨5, "stage.req.consumed", .pendingSlot, none⟩,
  ⟨6, "stage.req.payload", .state, none⟩,
  ⟨7, "stage.out.valid", .pendingSlot, none⟩,
  ⟨8, "stage.out.consumed", .pendingSlot, none⟩,
  ⟨9, "stage.out.payload", .state, none⟩,
  ⟨10, "stage.val_next.valid", .pendingSlot, none⟩,
  ⟨11, "stage.val_next.value", .next, none⟩,
  ⟨12, "queue.data[0]", .state, none⟩,
  ⟨13, "queue.data[1]", .state, none⟩,
  ⟨14, "queue.data[2]", .state, none⟩,
  ⟨15, "queue.data[3]", .state, none⟩,
  ⟨16, "queue.data.init[0]", .state, none⟩,
  ⟨17, "queue.data.init[1]", .state, none⟩,
  ⟨18, "queue.data.init[2]", .state, none⟩,
  ⟨19, "queue.data.init[3]", .state, none⟩,
  ⟨20, "queue.head", .state, none⟩,
  ⟨21, "queue.tail", .state, none⟩,
  ⟨22, "queue.count", .state, none⟩,
  ⟨23, "queue.push_req.valid", .pendingSlot, none⟩,
  ⟨24, "queue.push_req.consumed", .pendingSlot, none⟩,
  ⟨25, "queue.push_req.payload", .state, none⟩,
  ⟨26, "queue.pop_req.valid", .pendingSlot, none⟩,
  ⟨27, "queue.pop_req.consumed", .pendingSlot, none⟩,
  ⟨28, "queue.bypassed.valid", .pendingSlot, none⟩,
  ⟨29, "queue.bypassed.consumed", .pendingSlot, none⟩,
  ⟨30, "queue.hist", .ghost, none⟩,
]
def TopCL_actions : List String := ["source.send_once", "stage.up_process", "stage.up_send", "testbench(TopCL.send)"]
def TopCL_edges : List Edge := [(0, 1), (1, 2), (2, 3)]
def TopCL_order : List Nat := [0, 1, 2, 3]
def TopCL_init : List Nat := [0, (if false then 1 else 0), 0, 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), 0, 0, 0, 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0]
private def TopCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def TopCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x32 := (if (env[1]! != 0) then (env[2]! % 18446744073709551616) else (env[0]! % 18446744073709551616))
  let x33 := false
  let x34 := (if (env[10]! != 0) then (env[11]! % 18446744073709551616) else (env[3]! % 18446744073709551616))
  let x35 := false
  let x36 := (if (env[26]! != 0) then true else (env[27]! != 0))
  let x37 := (if (env[26]! != 0) then (if ((4 / 1) % 4294967296) = 0 then (((env[20]! % 4294967296) + 1) % 4294967296) else (((env[20]! % 4294967296) + 1) % 4294967296) % ((4 / 1) % 4294967296)) else (env[20]! % 4294967296))
  let x38 := (if (env[26]! != 0) then (((env[22]! % 4294967296) + 4294967296 - 1) % 4294967296) else (env[22]! % 4294967296))
  let x39 := (if (env[23]! != 0) then true else (env[24]! != 0))
  let x40 := (env[25]! % 18446744073709551616)
  let x41 := (if ((env[23]! != 0) && (env[28]! != 0)) then true else (env[29]! != 0))
  let x42 := ((env[23]! != 0) && (!(env[28]! != 0)) && ((env[21]! % 4294967296) == 0))
  let x43 := (if x42 then x40 else (env[12]! % 18446744073709551616))
  let x44 := (if x42 then true else (env[16]! != 0))
  let x45 := ((env[23]! != 0) && (!(env[28]! != 0)) && ((env[21]! % 4294967296) == 1))
  let x46 := (if x45 then x40 else (env[13]! % 18446744073709551616))
  let x47 := (if x45 then true else (env[17]! != 0))
  let x48 := ((env[23]! != 0) && (!(env[28]! != 0)) && ((env[21]! % 4294967296) == 2))
  let x49 := (if x48 then x40 else (env[14]! % 18446744073709551616))
  let x50 := (if x48 then true else (env[18]! != 0))
  let x51 := ((env[23]! != 0) && (!(env[28]! != 0)) && ((env[21]! % 4294967296) == 3))
  let x52 := (if x51 then x40 else (env[15]! % 18446744073709551616))
  let x53 := (if x51 then true else (env[19]! != 0))
  let x54 := (if ((env[23]! != 0) && (!(env[28]! != 0))) then (if ((4 / 1) % 4294967296) = 0 then (((env[21]! % 4294967296) + 1) % 4294967296) else (((env[21]! % 4294967296) + 1) % 4294967296) % ((4 / 1) % 4294967296)) else (env[21]! % 4294967296))
  let x55 := (if ((env[23]! != 0) && (!(env[28]! != 0))) then ((x38 + 1) % 4294967296) else x38)
  let x56 := (if (env[5]! != 0) then false else (env[4]! != 0))
  let x57 := (if (env[5]! != 0) then false else (env[5]! != 0))
  let x58 := (if (env[8]! != 0) then false else (env[7]! != 0))
  let x59 := (if (env[8]! != 0) then false else (env[8]! != 0))
  let x60 := (if x39 then false else (env[23]! != 0))
  let x61 := (if x39 then false else x39)
  let x62 := (if x36 then false else (env[26]! != 0))
  let x63 := (if x36 then false else x36)
  let x64 := (if x41 then false else (env[28]! != 0))
  let x65 := (if x41 then false else x41)
  let x66 := ((0 + x32) % 18446744073709551616)
  let x67 := ((x32 < 16) && ((!x56) || x57))
  let x68 := (if x67 then true else x56)
  let x69 := (if x67 then false else x57)
  let x70 := (if x67 then x66 else (env[6]! % 18446744073709551616))
  let x71 := (if x67 then ((x32 + 1) % 18446744073709551616) else (env[2]! % 18446744073709551616))
  let x72 := (if x67 then true else x33)
  let x73 := (if (x68 && (!x58)) then true else x69)
  let x74 := ((x70 + 1) % 18446744073709551616)
  let x75 := (if (x68 && (!x58)) then true else x58)
  let x76 := (if (x68 && (!x58)) then false else x59)
  let x77 := (if (x68 && (!x58)) then x74 else (env[9]! % 18446744073709551616))
  let x78 := (if (x68 && (!x58)) then x74 else (env[11]! % 18446744073709551616))
  let x79 := (if (x68 && (!x58)) then true else x35)
  let x80 := x77
  let x81 := (x75 && (x55 < ((4 / 1) % 4294967296)) && ((!x60) || x61))
  let x82 := (if x81 then true else x60)
  let x83 := (if x81 then false else x61)
  let x84 := (if x81 then x80 else (env[25]! % 18446744073709551616))
  let x85 := (if x81 then (((env[30]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[30]! % 18446744073709551616))
  let x86 := (if x81 then true else x76)
  let x87 := (if (env[31]! != 0) then ((x85 + 18446744073709551616 - 1) % 18446744073709551616) else x85)
  let x88 := ((env[31]! != 0) && (x55 == 0))
  let x89 := (if x88 then true else x64)
  let x90 := (if x88 then false else x65)
  let x91 := ((env[31]! != 0) && (!(x55 == 0)))
  let x92 := (if x91 then true else x62)
  let x93 := (if x91 then false else x63)
  env |>.push x32 |>.push (if x33 then 1 else 0) |>.push x34 |>.push (if x35 then 1 else 0) |>.push (if x36 then 1 else 0) |>.push x37 |>.push x38 |>.push (if x39 then 1 else 0) |>.push x40 |>.push (if x41 then 1 else 0) |>.push (if x42 then 1 else 0) |>.push x43 |>.push (if x44 then 1 else 0) |>.push (if x45 then 1 else 0) |>.push x46 |>.push (if x47 then 1 else 0) |>.push (if x48 then 1 else 0) |>.push x49 |>.push (if x50 then 1 else 0) |>.push (if x51 then 1 else 0) |>.push x52 |>.push (if x53 then 1 else 0) |>.push x54 |>.push x55 |>.push (if x56 then 1 else 0) |>.push (if x57 then 1 else 0) |>.push (if x58 then 1 else 0) |>.push (if x59 then 1 else 0) |>.push (if x60 then 1 else 0) |>.push (if x61 then 1 else 0) |>.push (if x62 then 1 else 0) |>.push (if x63 then 1 else 0) |>.push (if x64 then 1 else 0) |>.push (if x65 then 1 else 0) |>.push x66 |>.push (if x67 then 1 else 0) |>.push (if x68 then 1 else 0) |>.push (if x69 then 1 else 0) |>.push x70 |>.push x71 |>.push (if x72 then 1 else 0) |>.push (if x73 then 1 else 0) |>.push x74 |>.push (if x75 then 1 else 0) |>.push (if x76 then 1 else 0) |>.push x77 |>.push x78 |>.push (if x79 then 1 else 0) |>.push x80 |>.push (if x81 then 1 else 0) |>.push (if x82 then 1 else 0) |>.push (if x83 then 1 else 0) |>.push x84 |>.push x85 |>.push (if x86 then 1 else 0) |>.push x87 |>.push (if x88 then 1 else 0) |>.push (if x89 then 1 else 0) |>.push (if x90 then 1 else 0) |>.push (if x91 then 1 else 0) |>.push (if x92 then 1 else 0) |>.push (if x93 then 1 else 0)
def TopCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := TopCL_cse env
  let env := TopCL_chunk0 env cseEnv
  ([(env[32]! % 18446744073709551616), (if (env[72]! != 0) then 1 else 0), (env[71]! % 18446744073709551616), (env[34]! % 18446744073709551616), (if (env[68]! != 0) then 1 else 0), (if (env[73]! != 0) then 1 else 0), (env[70]! % 18446744073709551616), (if (env[75]! != 0) then 1 else 0), (if (env[86]! != 0) then 1 else 0), (env[77]! % 18446744073709551616), (if (env[79]! != 0) then 1 else 0), (env[78]! % 18446744073709551616), (env[43]! % 18446744073709551616), (env[46]! % 18446744073709551616), (env[49]! % 18446744073709551616), (env[52]! % 18446744073709551616), (if (env[44]! != 0) then 1 else 0), (if (env[47]! != 0) then 1 else 0), (if (env[50]! != 0) then 1 else 0), (if (env[53]! != 0) then 1 else 0), (env[37]! % 4294967296), (env[54]! % 4294967296), (env[55]! % 4294967296), (if (env[82]! != 0) then 1 else 0), (if (env[83]! != 0) then 1 else 0), (env[84]! % 18446744073709551616), (if (env[92]! != 0) then 1 else 0), (if (env[93]! != 0) then 1 else 0), (if (env[89]! != 0) then 1 else 0), (if (env[90]! != 0) then 1 else 0), (env[87]! % 18446744073709551616)], [(if (env[31]! != 0) then (if ((env[55]! % 4294967296) == 0) then (env[84]! % 18446744073709551616) else (if ((env[37]! % 4294967296) == 0) then (env[43]! % 18446744073709551616) else (if ((env[37]! % 4294967296) == 1) then (env[46]! % 18446744073709551616) else (if ((env[37]! % 4294967296) == 2) then (env[49]! % 18446744073709551616) else (env[52]! % 18446744073709551616))))) else 0)], [(if (((env[26]! != 0) && (((4 / 1) % 4294967296) == 0)) || ((env[23]! != 0) && (!(env[28]! != 0)) && (((4 / 1) % 4294967296) == 0))) then 1 else 0), (if (((env[26]! != 0) && ((((env[20]! % 4294967296) + 1) % 4294967296) < (env[20]! % 4294967296))) || ((env[26]! != 0) && ((env[22]! % 4294967296) < 1)) || ((env[23]! != 0) && (!(env[28]! != 0)) && ((((env[21]! % 4294967296) + 1) % 4294967296) < (env[21]! % 4294967296))) || ((env[23]! != 0) && (!(env[28]! != 0)) && ((((env[38]! % 4294967296) + 1) % 4294967296) < (env[38]! % 4294967296))) || (((env[32]! % 18446744073709551616) < 16) && (((0 + (env[32]! % 18446744073709551616)) % 18446744073709551616) < 0)) || (((env[32]! % 18446744073709551616) < 16) && ((!(env[56]! != 0)) || (env[57]! != 0)) && ((((env[32]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[32]! % 18446744073709551616))) || ((env[68]! != 0) && (!(env[58]! != 0)) && ((((env[70]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[70]! % 18446744073709551616))) || ((env[75]! != 0) && ((env[55]! % 4294967296) < ((4 / 1) % 4294967296)) && ((!(env[60]! != 0)) || (env[61]! != 0)) && ((toSignedW 65 (((sextW 64 65 (env[30]! % 18446744073709551616)) + 1) % 36893488147419103232) < toSignedW 65 27670116110564327424) || (toSignedW 65 (((sextW 64 65 (env[30]! % 18446744073709551616)) + 1) % 36893488147419103232) > toSignedW 65 9223372036854775807))) || ((env[31]! != 0) && ((toSignedW 65 (((sextW 64 65 (env[85]! % 18446744073709551616)) + 36893488147419103232 - 1) % 36893488147419103232) < toSignedW 65 27670116110564327424) || (toSignedW 65 (((sextW 64 65 (env[85]! % 18446744073709551616)) + 36893488147419103232 - 1) % 36893488147419103232) > toSignedW 65 9223372036854775807)))) then 1 else 0), (if ((env[31]! != 0) && (!((env[55]! % 4294967296) == 0)) && (!(if ((env[37]! % 4294967296) == 0) then (env[44]! != 0) else (if ((env[37]! % 4294967296) == 1) then (env[47]! != 0) else (if ((env[37]! % 4294967296) == 2) then (env[50]! != 0) else (env[53]! != 0)))))) then 1 else 0), (if (((env[26]! != 0) && ((!(env[26]! != 0)) || (env[27]! != 0))) || ((env[23]! != 0) && ((!(env[23]! != 0)) || (env[24]! != 0))) || ((env[23]! != 0) && (env[28]! != 0) && ((!(env[28]! != 0)) || (env[29]! != 0))) || (((env[32]! % 18446744073709551616) < 16) && ((!(env[56]! != 0)) || (env[57]! != 0)) && (env[56]! != 0) && (!(env[57]! != 0))) || ((env[68]! != 0) && (!(env[58]! != 0)) && ((!(env[68]! != 0)) || (env[69]! != 0))) || ((env[68]! != 0) && (!(env[58]! != 0)) && (env[58]! != 0) && (!(env[59]! != 0))) || ((env[75]! != 0) && (!(env[75]! != 0))) || ((env[75]! != 0) && ((env[55]! % 4294967296) < ((4 / 1) % 4294967296)) && ((!(env[60]! != 0)) || (env[61]! != 0)) && (env[60]! != 0) && (!(env[61]! != 0))) || ((env[75]! != 0) && ((env[55]! % 4294967296) < ((4 / 1) % 4294967296)) && ((!(env[60]! != 0)) || (env[61]! != 0)) && ((!(env[75]! != 0)) || (env[76]! != 0))) || ((env[31]! != 0) && ((env[55]! % 4294967296) == 0) && (env[64]! != 0) && (!(env[65]! != 0))) || ((env[31]! != 0) && ((env[55]! % 4294967296) == 0) && (!(env[82]! != 0))) || ((env[31]! != 0) && (!((env[55]! % 4294967296) == 0)) && (env[62]! != 0) && (!(env[63]! != 0)))) then 1 else 0)], (((!(env[31]! != 0)) || ((((env[55]! % 4294967296) > 0) || ((env[82]! != 0) && (!(env[64]! != 0)))) && ((!(env[64]! != 0)) || (env[65]! != 0)) && ((!(env[62]! != 0)) || (env[63]! != 0))))))
def TopCL_commitBody : ActionBody where
  name := "TopCL.commit"
  reads := [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
  writes := [0, 1, 3, 4, 5, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29]
  runReads := (fun reads =>
    let x32 := (if (reads[1]! != 0) then (reads[2]! % 18446744073709551616) else (reads[0]! % 18446744073709551616))
    let x33 := false
    let x34 := (if (reads[8]! != 0) then (reads[9]! % 18446744073709551616) else (reads[3]! % 18446744073709551616))
    let x35 := false
    let x36 := (if (reads[24]! != 0) then true else (reads[25]! != 0))
    let x37 := (if (reads[24]! != 0) then (if ((4 / 1) % 4294967296) = 0 then (((reads[18]! % 4294967296) + 1) % 4294967296) else (((reads[18]! % 4294967296) + 1) % 4294967296) % ((4 / 1) % 4294967296)) else (reads[18]! % 4294967296))
    let x38 := (if (reads[24]! != 0) then (((reads[20]! % 4294967296) + 4294967296 - 1) % 4294967296) else (reads[20]! % 4294967296))
    let x39 := (if (reads[21]! != 0) then true else (reads[22]! != 0))
    let x40 := (reads[23]! % 18446744073709551616)
    let x41 := (if ((reads[21]! != 0) && (reads[26]! != 0)) then true else (reads[27]! != 0))
    let x42 := ((reads[21]! != 0) && (!(reads[26]! != 0)) && ((reads[19]! % 4294967296) == 0))
    let x43 := (if x42 then x40 else (reads[10]! % 18446744073709551616))
    let x44 := (if x42 then true else (reads[14]! != 0))
    let x45 := ((reads[21]! != 0) && (!(reads[26]! != 0)) && ((reads[19]! % 4294967296) == 1))
    let x46 := (if x45 then x40 else (reads[11]! % 18446744073709551616))
    let x47 := (if x45 then true else (reads[15]! != 0))
    let x48 := ((reads[21]! != 0) && (!(reads[26]! != 0)) && ((reads[19]! % 4294967296) == 2))
    let x49 := (if x48 then x40 else (reads[12]! % 18446744073709551616))
    let x50 := (if x48 then true else (reads[16]! != 0))
    let x51 := ((reads[21]! != 0) && (!(reads[26]! != 0)) && ((reads[19]! % 4294967296) == 3))
    let x52 := (if x51 then x40 else (reads[13]! % 18446744073709551616))
    let x53 := (if x51 then true else (reads[17]! != 0))
    let x54 := (if ((reads[21]! != 0) && (!(reads[26]! != 0))) then (if ((4 / 1) % 4294967296) = 0 then (((reads[19]! % 4294967296) + 1) % 4294967296) else (((reads[19]! % 4294967296) + 1) % 4294967296) % ((4 / 1) % 4294967296)) else (reads[19]! % 4294967296))
    let x55 := (if ((reads[21]! != 0) && (!(reads[26]! != 0))) then ((x38 + 1) % 4294967296) else x38)
    let x56 := (if (reads[5]! != 0) then false else (reads[4]! != 0))
    let x57 := (if (reads[5]! != 0) then false else (reads[5]! != 0))
    let x58 := (if (reads[7]! != 0) then false else (reads[6]! != 0))
    let x59 := (if (reads[7]! != 0) then false else (reads[7]! != 0))
    let x60 := (if x39 then false else (reads[21]! != 0))
    let x61 := (if x39 then false else x39)
    let x62 := (if x36 then false else (reads[24]! != 0))
    let x63 := (if x36 then false else x36)
    let x64 := (if x41 then false else (reads[26]! != 0))
    let x65 := (if x41 then false else x41)
    [x32, (if x33 then 1 else 0), x34, (if x56 then 1 else 0), (if x57 then 1 else 0), (if x58 then 1 else 0), (if x59 then 1 else 0), (if x35 then 1 else 0), x43, x46, x49, x52, (if x44 then 1 else 0), (if x47 then 1 else 0), (if x50 then 1 else 0), (if x53 then 1 else 0), x37, x54, x55, (if x60 then 1 else 0), (if x61 then 1 else 0), (if x62 then 1 else 0), (if x63 then 1 else 0), (if x64 then 1 else 0), (if x65 then 1 else 0)])
def TopCL_actionBodies : List ActionBody := [
  { name := "source.send_once",
    reads := [0, 1, 2, 4, 5, 6],
    writes := [1, 2, 4, 5, 6],
    runReads := (fun reads =>
    let x66 := ((0 + (reads[0]! % 18446744073709551616)) % 18446744073709551616)
    let x42 := (((reads[0]! % 18446744073709551616) < 16) && ((!(reads[3]! != 0)) || (reads[4]! != 0)))
    let x68 := (if x42 then true else (reads[3]! != 0))
    let x69 := (if x42 then false else (reads[4]! != 0))
    let x70 := (if x42 then x66 else (reads[5]! % 18446744073709551616))
    let x71 := (if x42 then (((reads[0]! % 18446744073709551616) + 1) % 18446744073709551616) else (reads[2]! % 18446744073709551616))
    let x72 := (if x42 then true else (reads[1]! != 0))
    [(if x72 then 1 else 0), x71, (if x68 then 1 else 0), (if x69 then 1 else 0), x70]) },
  { name := "stage.up_process",
    reads := [4, 5, 6, 7, 8, 9, 10, 11],
    writes := [5, 7, 8, 9, 10, 11],
    runReads := (fun reads =>
    let x73 := (if ((reads[0]! != 0) && (!(reads[3]! != 0))) then true else (reads[1]! != 0))
    let x74 := (((reads[2]! % 18446744073709551616) + 1) % 18446744073709551616)
    let x75 := (if ((reads[0]! != 0) && (!(reads[3]! != 0))) then true else (reads[3]! != 0))
    let x76 := (if ((reads[0]! != 0) && (!(reads[3]! != 0))) then false else (reads[4]! != 0))
    let x77 := (if ((reads[0]! != 0) && (!(reads[3]! != 0))) then x74 else (reads[5]! % 18446744073709551616))
    let x78 := (if ((reads[0]! != 0) && (!(reads[3]! != 0))) then x74 else (reads[7]! % 18446744073709551616))
    let x79 := (if ((reads[0]! != 0) && (!(reads[3]! != 0))) then true else (reads[6]! != 0))
    [(if x73 then 1 else 0), (if x75 then 1 else 0), (if x76 then 1 else 0), x77, (if x79 then 1 else 0), x78]) },
  { name := "stage.up_send",
    reads := [7, 8, 9, 22, 23, 24, 25, 30],
    writes := [8, 23, 24, 25, 30],
    runReads := (fun reads =>
    let x80 := (reads[2]! % 18446744073709551616)
    let x42 := ((reads[0]! != 0) && ((reads[3]! % 4294967296) < ((4 / 1) % 4294967296)) && ((!(reads[4]! != 0)) || (reads[5]! != 0)))
    let x82 := (if x42 then true else (reads[4]! != 0))
    let x83 := (if x42 then false else (reads[5]! != 0))
    let x84 := (if x42 then x80 else (reads[6]! % 18446744073709551616))
    let x85 := (if x42 then (((reads[7]! % 18446744073709551616) + 1) % 18446744073709551616) else (reads[7]! % 18446744073709551616))
    let x86 := (if x42 then true else (reads[1]! != 0))
    [(if x86 then 1 else 0), (if x82 then 1 else 0), (if x83 then 1 else 0), x84, x85]) },
  { name := "testbench(TopCL.send)",
    reads := [12, 13, 14, 15, 20, 22, 25, 26, 27, 28, 29, 30, 31],
    writes := [26, 27, 28, 29, 30, 32],
    runReads := (fun reads =>
    let x87 := (if (reads[12]! != 0) then (((reads[11]! % 18446744073709551616) + 18446744073709551616 - 1) % 18446744073709551616) else (reads[11]! % 18446744073709551616))
    let x42 := ((reads[12]! != 0) && ((reads[5]! % 4294967296) == 0))
    let x89 := (if x42 then true else (reads[9]! != 0))
    let x90 := (if x42 then false else (reads[10]! != 0))
    let x45 := ((reads[12]! != 0) && (!((reads[5]! % 4294967296) == 0)))
    let x92 := (if x45 then true else (reads[7]! != 0))
    let x93 := (if x45 then false else (reads[8]! != 0))
    [(if x92 then 1 else 0), (if x93 then 1 else 0), (if x89 then 1 else 0), (if x90 then 1 else 0), x87, (if (reads[12]! != 0) then (if ((reads[5]! % 4294967296) == 0) then (reads[6]! % 18446744073709551616) else (if ((reads[4]! % 4294967296) == 0) then (reads[0]! % 18446744073709551616) else (if ((reads[4]! % 4294967296) == 1) then (reads[1]! % 18446744073709551616) else (if ((reads[4]! % 4294967296) == 2) then (reads[2]! % 18446744073709551616) else (reads[3]! % 18446744073709551616))))) else 0)]) },
]
def TopCL_summaries : List (String × Summary) :=
  TopCL_actionBodies.map fun b => (b.name, b.summary)
def TopCL_edgeComplete : Bool :=
  edgeCompleteBool TopCL_actionBodies TopCL_edges
theorem TopCL_edgeComplete_true : TopCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem TopCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (TopCL_actionBodies.map ActionBody.toAction) TopCL_edges o₁)
    (h₂ : isLinearExtension (TopCL_actionBodies.map ActionBody.toAction) TopCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match TopCL_commitBody.toAction.run s with | .ok s' => execSchedule (TopCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match TopCL_commitBody.toAction.run s with | .ok s' => execSchedule (TopCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant TopCL_commitBody TopCL_actionBodies TopCL_edges TopCL_edgeComplete_true h₁ h₂ s
def comp_TopCL : CorpusComp where
  name := "TopCL"
  init := TopCL_init
  step := TopCL_step
  stateNames := ["source.cur", "source.cur_next.valid", "source.cur_next.value", "stage.val", "stage.req.valid", "stage.req.consumed", "stage.req.payload", "stage.out.valid", "stage.out.consumed", "stage.out.payload", "stage.val_next.valid", "stage.val_next.value", "queue.data[0]", "queue.data[1]", "queue.data[2]", "queue.data[3]", "queue.data.init[0]", "queue.data.init[1]", "queue.data.init[2]", "queue.data.init[3]", "queue.head", "queue.tail", "queue.count", "queue.push_req.valid", "queue.push_req.consumed", "queue.push_req.payload", "queue.pop_req.valid", "queue.pop_req.consumed", "queue.bypassed.valid", "queue.bypassed.consumed", "queue.hist"]
  inputNames := ["send_called"]
  outputNames := ["send_ret"]
  obligationNames := ["div-zero", "overflow", "poison", "slot-lifecycle"]
  leaves := TopCL_leaves
  summaries := TopCL_summaries
  actions := TopCL_actions
  edges := TopCL_edges
  order := TopCL_order
  commitBody := TopCL_commitBody
  actionBodies := TopCL_actionBodies
  extSize := 33
  scheduleTabled := none

end RatchetFormalLean.Corpus
