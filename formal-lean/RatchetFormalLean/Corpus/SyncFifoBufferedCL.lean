import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## SyncFifoBufferedCL: state=19 inputs=7 step=38 schedule=["testbench(SyncFifoBufferedCL.deq)", "testbench(SyncFifoBufferedCL.enq)", "testbench(SyncFifoBufferedCL.level)", "testbench(SyncFifoBufferedCL.peek)", "testbench(SyncFifoBufferedCL.readable)", "testbench(SyncFifoBufferedCL.writable)"] -/
def SyncFifoBufferedCL_leaves : List Leaf := [
  ⟨0, "data[0]", .state, none⟩,
  ⟨1, "data[1]", .state, none⟩,
  ⟨2, "data[2]", .state, none⟩,
  ⟨3, "data[3]", .state, none⟩,
  ⟨4, "data.init[0]", .state, none⟩,
  ⟨5, "data.init[1]", .state, none⟩,
  ⟨6, "data.init[2]", .state, none⟩,
  ⟨7, "data.init[3]", .state, none⟩,
  ⟨8, "head", .state, none⟩,
  ⟨9, "tail", .state, none⟩,
  ⟨10, "inner_level", .state, none⟩,
  ⟨11, "out_valid", .state, none⟩,
  ⟨12, "out_data", .state, none⟩,
  ⟨13, "out_data.init", .state, none⟩,
  ⟨14, "push_req.valid", .pendingSlot, none⟩,
  ⟨15, "push_req.consumed", .pendingSlot, none⟩,
  ⟨16, "push_req.payload", .state, none⟩,
  ⟨17, "pop_req.valid", .pendingSlot, none⟩,
  ⟨18, "pop_req.consumed", .pendingSlot, none⟩,
]
def SyncFifoBufferedCL_actions : List String := ["testbench(SyncFifoBufferedCL.enq)", "testbench(SyncFifoBufferedCL.deq)", "testbench(SyncFifoBufferedCL.peek)", "testbench(SyncFifoBufferedCL.level)", "testbench(SyncFifoBufferedCL.writable)", "testbench(SyncFifoBufferedCL.readable)"]
def SyncFifoBufferedCL_edges : List Edge := []
def SyncFifoBufferedCL_order : List Nat := [1, 0, 3, 2, 5, 4]
def SyncFifoBufferedCL_init : List Nat := [0, 0, 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, 0, (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0)]
private def SyncFifoBufferedCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def SyncFifoBufferedCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x26 := ((4 == 1) && (env[17]! != 0))
  let x27 := (if x26 then true else (env[18]! != 0))
  let x28 := (if x26 then false else (env[11]! != 0))
  let x29 := ((4 == 1) && (env[14]! != 0))
  let x30 := (if x29 then true else (env[15]! != 0))
  let x31 := (env[16]! % 18446744073709551616)
  let x32 := (if x29 then x31 else (env[12]! % 18446744073709551616))
  let x33 := (if x29 then true else (env[13]! != 0))
  let x34 := (if x29 then true else x28)
  let x35 := (((env[10]! % 4294967296) > 0) && ((!x34) || (env[17]! != 0)))
  let x36 := ((!(4 == 1)) && (4 >= 2) && x35)
  let x37 := (if x36 then (if ((env[8]! % 4294967296) == 0) then (env[0]! % 18446744073709551616) else (if ((env[8]! % 4294967296) == 1) then (env[1]! % 18446744073709551616) else (if ((env[8]! % 4294967296) == 2) then (env[2]! % 18446744073709551616) else (env[3]! % 18446744073709551616)))) else x31)
  let x38 := (if x36 then x37 else x32)
  let x39 := (if x36 then true else x33)
  let x40 := (if x36 then (((if ((((env[8]! % 4294967296) + 1) % 4294967296) == ((((4 + 18446744073709551616 - 1) % 18446744073709551616) / 1) % 4294967296)) then 0 else (((env[8]! % 4294967296) + 1) % 4294967296)) / 1) % 4294967296) else (env[8]! % 4294967296))
  let x41 := (if x36 then (((env[10]! % 4294967296) + 4294967296 - 1) % 4294967296) else (env[10]! % 4294967296))
  let x42 := (if x36 then true else x34)
  let x43 := (if ((!(4 == 1)) && (4 >= 2) && (!x35) && (env[17]! != 0)) then false else x42)
  let x44 := (if ((!(4 == 1)) && (4 >= 2) && (env[17]! != 0)) then true else x27)
  let x45 := ((!(4 == 1)) && (4 >= 2) && (env[14]! != 0))
  let x46 := (if x45 then true else x30)
  let x47 := (if x45 then (env[16]! % 18446744073709551616) else x37)
  let x48 := ((!(4 == 1)) && (4 >= 2) && (env[14]! != 0) && ((env[9]! % 4294967296) == 0))
  let x49 := (if x48 then x47 else (env[0]! % 18446744073709551616))
  let x50 := (if x48 then true else (env[4]! != 0))
  let x51 := ((!(4 == 1)) && (4 >= 2) && (env[14]! != 0) && ((env[9]! % 4294967296) == 1))
  let x52 := (if x51 then x47 else (env[1]! % 18446744073709551616))
  let x53 := (if x51 then true else (env[5]! != 0))
  let x54 := ((!(4 == 1)) && (4 >= 2) && (env[14]! != 0) && ((env[9]! % 4294967296) == 2))
  let x55 := (if x54 then x47 else (env[2]! % 18446744073709551616))
  let x56 := (if x54 then true else (env[6]! != 0))
  let x57 := ((!(4 == 1)) && (4 >= 2) && (env[14]! != 0) && ((env[9]! % 4294967296) == 3))
  let x58 := (if x57 then x47 else (env[3]! % 18446744073709551616))
  let x59 := (if x57 then true else (env[7]! != 0))
  let x60 := (if x45 then (((if ((((env[9]! % 4294967296) + 1) % 4294967296) == ((((4 + 18446744073709551616 - 1) % 18446744073709551616) / 1) % 4294967296)) then 0 else (((env[9]! % 4294967296) + 1) % 4294967296)) / 1) % 4294967296) else (env[9]! % 4294967296))
  let x61 := (if x45 then ((x41 + 1) % 4294967296) else x41)
  let x62 := (if x46 then false else (env[14]! != 0))
  let x63 := (if x46 then false else x46)
  let x64 := (if x44 then false else (env[17]! != 0))
  let x65 := (if x44 then false else x44)
  let x66 := (if (env[19]! != 0) then true else x64)
  let x67 := (if (env[19]! != 0) then false else x65)
  let x68 := (env[21]! % 18446744073709551616)
  let x69 := (if (env[20]! != 0) then true else x62)
  let x70 := (if (env[20]! != 0) then false else x63)
  let x71 := (if (env[20]! != 0) then x68 else (env[16]! % 18446744073709551616))
  env |>.push (if x26 then 1 else 0) |>.push (if x27 then 1 else 0) |>.push (if x28 then 1 else 0) |>.push (if x29 then 1 else 0) |>.push (if x30 then 1 else 0) |>.push x31 |>.push x32 |>.push (if x33 then 1 else 0) |>.push (if x34 then 1 else 0) |>.push (if x35 then 1 else 0) |>.push (if x36 then 1 else 0) |>.push x37 |>.push x38 |>.push (if x39 then 1 else 0) |>.push x40 |>.push x41 |>.push (if x42 then 1 else 0) |>.push (if x43 then 1 else 0) |>.push (if x44 then 1 else 0) |>.push (if x45 then 1 else 0) |>.push (if x46 then 1 else 0) |>.push x47 |>.push (if x48 then 1 else 0) |>.push x49 |>.push (if x50 then 1 else 0) |>.push (if x51 then 1 else 0) |>.push x52 |>.push (if x53 then 1 else 0) |>.push (if x54 then 1 else 0) |>.push x55 |>.push (if x56 then 1 else 0) |>.push (if x57 then 1 else 0) |>.push x58 |>.push (if x59 then 1 else 0) |>.push x60 |>.push x61 |>.push (if x62 then 1 else 0) |>.push (if x63 then 1 else 0) |>.push (if x64 then 1 else 0) |>.push (if x65 then 1 else 0) |>.push (if x66 then 1 else 0) |>.push (if x67 then 1 else 0) |>.push x68 |>.push (if x69 then 1 else 0) |>.push (if x70 then 1 else 0) |>.push x71
def SyncFifoBufferedCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := SyncFifoBufferedCL_cse env
  let env := SyncFifoBufferedCL_chunk0 env cseEnv
  let cse0 := ((((env[9]! % 4294967296) + 1) % 4294967296) < (env[9]! % 4294967296))
  let cse1 := ((((env[8]! % 4294967296) + 1) % 4294967296) < (env[8]! % 4294967296))
  let cse2 := ((((env[61]! % 4294967296) + 1) % 4294967296) < (env[61]! % 4294967296))
  let cse3 := ((((env[61]! % 4294967296) + 1) % 4294967296) < ((4 / 1) % 4294967296))
  let cse4 := (((env[61]! % 4294967296) + (if (env[43]! != 0) then 1 else 0)) % 4294967296)
  let cse5 := ((4 == 1) && (!(env[43]! != 0)))
  let cse6 := (cse3 || cse5)
  ([(env[49]! % 18446744073709551616), (env[52]! % 18446744073709551616), (env[55]! % 18446744073709551616), (env[58]! % 18446744073709551616), (if (env[50]! != 0) then 1 else 0), (if (env[53]! != 0) then 1 else 0), (if (env[56]! != 0) then 1 else 0), (if (env[59]! != 0) then 1 else 0), (env[40]! % 4294967296), (env[60]! % 4294967296), (env[61]! % 4294967296), (if (env[43]! != 0) then 1 else 0), (env[38]! % 18446744073709551616), (if (env[39]! != 0) then 1 else 0), (if (env[69]! != 0) then 1 else 0), (if (env[70]! != 0) then 1 else 0), (env[71]! % 18446744073709551616), (if (env[66]! != 0) then 1 else 0), (if (env[67]! != 0) then 1 else 0)], [(if (env[19]! != 0) then (env[38]! % 18446744073709551616) else 0), (if (env[22]! != 0) then cse4 else 0), (if (env[23]! != 0) then (env[38]! % 18446744073709551616) else 0), (if (if (env[24]! != 0) then (env[43]! != 0) else false) then 1 else 0), (if (if (env[25]! != 0) then cse6 else false) then 1 else 0)], [(if cse2 then 1 else 0), (if (((!(4 == 1)) && (4 >= 2) && (env[35]! != 0) && cse1) || ((!(4 == 1)) && (4 >= 2) && (env[35]! != 0) && (!((((env[8]! % 4294967296) + 1) % 4294967296) == ((((4 + 18446744073709551616 - 1) % 18446744073709551616) / 1) % 4294967296))) && cse1) || ((!(4 == 1)) && (4 >= 2) && (env[35]! != 0) && ((env[10]! % 4294967296) < 1)) || ((!(4 == 1)) && (4 >= 2) && (env[14]! != 0) && cse0) || ((!(4 == 1)) && (4 >= 2) && (env[14]! != 0) && (!((((env[9]! % 4294967296) + 1) % 4294967296) == ((((4 + 18446744073709551616 - 1) % 18446744073709551616) / 1) % 4294967296))) && cse0) || ((!(4 == 1)) && (4 >= 2) && (env[14]! != 0) && ((((env[41]! % 4294967296) + 1) % 4294967296) < (env[41]! % 4294967296))) || ((env[22]! != 0) && (cse4 < (env[61]! % 4294967296))) || ((env[25]! != 0) && cse2)) then 1 else 0), (if (((!(4 == 1)) && (4 >= 2) && (env[35]! != 0) && (!(if ((env[8]! % 4294967296) == 0) then (env[4]! != 0) else (if ((env[8]! % 4294967296) == 1) then (env[5]! != 0) else (if ((env[8]! % 4294967296) == 2) then (env[6]! != 0) else (env[7]! != 0)))))) || ((env[19]! != 0) && (!(env[39]! != 0))) || ((env[23]! != 0) && (!(env[39]! != 0)))) then 1 else 0), (if (((4 == 1) && (env[17]! != 0) && ((!(env[17]! != 0)) || (env[18]! != 0))) || ((4 == 1) && (env[14]! != 0) && ((!(env[14]! != 0)) || (env[15]! != 0))) || ((!(4 == 1)) && (4 >= 2) && (env[17]! != 0) && ((!(env[17]! != 0)) || (env[27]! != 0))) || ((!(4 == 1)) && (4 >= 2) && (env[14]! != 0) && ((!(env[14]! != 0)) || (env[30]! != 0))) || ((env[19]! != 0) && (env[64]! != 0) && (!(env[65]! != 0))) || ((env[20]! != 0) && (env[62]! != 0) && (!(env[63]! != 0)))) then 1 else 0)], (((!(env[19]! != 0)) || ((env[43]! != 0) && ((!(env[64]! != 0)) || (env[65]! != 0)))) && ((!(env[20]! != 0)) || (cse6 && ((!(env[62]! != 0)) || (env[63]! != 0)))) && ((!(env[23]! != 0)) || (env[43]! != 0))))
def SyncFifoBufferedCL_commitBody : ActionBody where
  name := "SyncFifoBufferedCL.commit"
  reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
  writes := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18]
  runReads := (fun reads =>
    let x26 := ((4 == 1) && (reads[17]! != 0))
    let x27 := (if x26 then true else (reads[18]! != 0))
    let x28 := (if x26 then false else (reads[11]! != 0))
    let x29 := ((4 == 1) && (reads[14]! != 0))
    let x30 := (if x29 then true else (reads[15]! != 0))
    let x31 := (reads[16]! % 18446744073709551616)
    let x32 := (if x29 then x31 else (reads[12]! % 18446744073709551616))
    let x33 := (if x29 then true else (reads[13]! != 0))
    let x34 := (if x29 then true else x28)
    let x35 := (((reads[10]! % 4294967296) > 0) && ((!x34) || (reads[17]! != 0)))
    let x36 := ((!(4 == 1)) && (4 >= 2) && x35)
    let x37 := (if x36 then (if ((reads[8]! % 4294967296) == 0) then (reads[0]! % 18446744073709551616) else (if ((reads[8]! % 4294967296) == 1) then (reads[1]! % 18446744073709551616) else (if ((reads[8]! % 4294967296) == 2) then (reads[2]! % 18446744073709551616) else (reads[3]! % 18446744073709551616)))) else x31)
    let x38 := (if x36 then x37 else x32)
    let x39 := (if x36 then true else x33)
    let x40 := (if x36 then (((if ((((reads[8]! % 4294967296) + 1) % 4294967296) == ((((4 + 18446744073709551616 - 1) % 18446744073709551616) / 1) % 4294967296)) then 0 else (((reads[8]! % 4294967296) + 1) % 4294967296)) / 1) % 4294967296) else (reads[8]! % 4294967296))
    let x41 := (if x36 then (((reads[10]! % 4294967296) + 4294967296 - 1) % 4294967296) else (reads[10]! % 4294967296))
    let x42 := (if x36 then true else x34)
    let x43 := (if ((!(4 == 1)) && (4 >= 2) && (!x35) && (reads[17]! != 0)) then false else x42)
    let x44 := (if ((!(4 == 1)) && (4 >= 2) && (reads[17]! != 0)) then true else x27)
    let x45 := ((!(4 == 1)) && (4 >= 2) && (reads[14]! != 0))
    let x46 := (if x45 then true else x30)
    let x47 := (if x45 then (reads[16]! % 18446744073709551616) else x37)
    let x48 := ((!(4 == 1)) && (4 >= 2) && (reads[14]! != 0) && ((reads[9]! % 4294967296) == 0))
    let x49 := (if x48 then x47 else (reads[0]! % 18446744073709551616))
    let x50 := (if x48 then true else (reads[4]! != 0))
    let x51 := ((!(4 == 1)) && (4 >= 2) && (reads[14]! != 0) && ((reads[9]! % 4294967296) == 1))
    let x52 := (if x51 then x47 else (reads[1]! % 18446744073709551616))
    let x53 := (if x51 then true else (reads[5]! != 0))
    let x54 := ((!(4 == 1)) && (4 >= 2) && (reads[14]! != 0) && ((reads[9]! % 4294967296) == 2))
    let x55 := (if x54 then x47 else (reads[2]! % 18446744073709551616))
    let x56 := (if x54 then true else (reads[6]! != 0))
    let x57 := ((!(4 == 1)) && (4 >= 2) && (reads[14]! != 0) && ((reads[9]! % 4294967296) == 3))
    let x58 := (if x57 then x47 else (reads[3]! % 18446744073709551616))
    let x59 := (if x57 then true else (reads[7]! != 0))
    let x60 := (if x45 then (((if ((((reads[9]! % 4294967296) + 1) % 4294967296) == ((((4 + 18446744073709551616 - 1) % 18446744073709551616) / 1) % 4294967296)) then 0 else (((reads[9]! % 4294967296) + 1) % 4294967296)) / 1) % 4294967296) else (reads[9]! % 4294967296))
    let x61 := (if x45 then ((x41 + 1) % 4294967296) else x41)
    let x62 := (if x46 then false else (reads[14]! != 0))
    let x63 := (if x46 then false else x46)
    let x64 := (if x44 then false else (reads[17]! != 0))
    let x65 := (if x44 then false else x44)
    [x49, x52, x55, x58, (if x50 then 1 else 0), (if x53 then 1 else 0), (if x56 then 1 else 0), (if x59 then 1 else 0), x40, x60, x61, (if x43 then 1 else 0), x38, (if x39 then 1 else 0), (if x62 then 1 else 0), (if x63 then 1 else 0), (if x64 then 1 else 0), (if x65 then 1 else 0)])
def SyncFifoBufferedCL_actionBodies : List ActionBody := [
  { name := "testbench(SyncFifoBufferedCL.enq)",
    reads := [14, 15, 16, 20, 21],
    writes := [14, 15, 16],
    runReads := (fun reads =>
    let x68 := (reads[4]! % 18446744073709551616)
    let x69 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x70 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x71 := (if (reads[3]! != 0) then x68 else (reads[2]! % 18446744073709551616))
    [(if x69 then 1 else 0), (if x70 then 1 else 0), x71]) },
  { name := "testbench(SyncFifoBufferedCL.deq)",
    reads := [12, 17, 18, 19],
    writes := [17, 18, 26],
    runReads := (fun reads =>
    let x66 := (if (reads[3]! != 0) then true else (reads[1]! != 0))
    let x67 := (if (reads[3]! != 0) then false else (reads[2]! != 0))
    [(if x66 then 1 else 0), (if x67 then 1 else 0), (if (reads[3]! != 0) then (reads[0]! % 18446744073709551616) else 0)]) },
  { name := "testbench(SyncFifoBufferedCL.peek)",
    reads := [12, 23],
    writes := [28],
    runReads := (fun reads =>
    [(if (reads[1]! != 0) then (reads[0]! % 18446744073709551616) else 0)]) },
  { name := "testbench(SyncFifoBufferedCL.level)",
    reads := [10, 11, 22],
    writes := [27],
    runReads := (fun reads =>
    [(if (reads[2]! != 0) then (((reads[0]! % 4294967296) + (if (reads[1]! != 0) then 1 else 0)) % 4294967296) else 0)]) },
  { name := "testbench(SyncFifoBufferedCL.writable)",
    reads := [10, 11, 25],
    writes := [30],
    runReads := (fun reads =>
    [(if (if (reads[2]! != 0) then (((((reads[0]! % 4294967296) + 1) % 4294967296) < ((4 / 1) % 4294967296)) || ((4 == 1) && (!(reads[1]! != 0)))) else false) then 1 else 0)]) },
  { name := "testbench(SyncFifoBufferedCL.readable)",
    reads := [11, 24],
    writes := [29],
    runReads := (fun reads =>
    [(if (if (reads[1]! != 0) then (reads[0]! != 0) else false) then 1 else 0)]) },
]
def SyncFifoBufferedCL_summaries : List (String × Summary) :=
  SyncFifoBufferedCL_actionBodies.map fun b => (b.name, b.summary)
def SyncFifoBufferedCL_edgeComplete : Bool :=
  edgeCompleteBool SyncFifoBufferedCL_actionBodies SyncFifoBufferedCL_edges
theorem SyncFifoBufferedCL_edgeComplete_true : SyncFifoBufferedCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem SyncFifoBufferedCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (SyncFifoBufferedCL_actionBodies.map ActionBody.toAction) SyncFifoBufferedCL_edges o₁)
    (h₂ : isLinearExtension (SyncFifoBufferedCL_actionBodies.map ActionBody.toAction) SyncFifoBufferedCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match SyncFifoBufferedCL_commitBody.toAction.run s with | .ok s' => execSchedule (SyncFifoBufferedCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match SyncFifoBufferedCL_commitBody.toAction.run s with | .ok s' => execSchedule (SyncFifoBufferedCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant SyncFifoBufferedCL_commitBody SyncFifoBufferedCL_actionBodies SyncFifoBufferedCL_edges SyncFifoBufferedCL_edgeComplete_true h₁ h₂ s
def comp_SyncFifoBufferedCL : CorpusComp where
  name := "SyncFifoBufferedCL"
  init := SyncFifoBufferedCL_init
  step := SyncFifoBufferedCL_step
  stateNames := ["data[0]", "data[1]", "data[2]", "data[3]", "data.init[0]", "data.init[1]", "data.init[2]", "data.init[3]", "head", "tail", "inner_level", "out_valid", "out_data", "out_data.init", "push_req.valid", "push_req.consumed", "push_req.payload", "pop_req.valid", "pop_req.consumed"]
  inputNames := ["deq_called", "enq_called", "enq_arg0", "level_called", "peek_called", "readable_called", "writable_called"]
  outputNames := ["deq_ret", "level_ret", "peek_ret", "readable_ret", "writable_ret"]
  obligationNames := ["guard-overflow", "overflow", "poison", "slot-lifecycle"]
  leaves := SyncFifoBufferedCL_leaves
  summaries := SyncFifoBufferedCL_summaries
  actions := SyncFifoBufferedCL_actions
  edges := SyncFifoBufferedCL_edges
  order := SyncFifoBufferedCL_order
  commitBody := SyncFifoBufferedCL_commitBody
  actionBodies := SyncFifoBufferedCL_actionBodies
  extSize := 31
  scheduleTabled := none

end RatchetFormalLean.Corpus
