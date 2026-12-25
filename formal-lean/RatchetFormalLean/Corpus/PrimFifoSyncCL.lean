import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## PrimFifoSyncCL: state=16 inputs=11 step=50 schedule=["testbench(PrimFifoSyncCL.clr)", "testbench(PrimFifoSyncCL.depth)", "testbench(PrimFifoSyncCL.enq)", "testbench(PrimFifoSyncCL.deq)", "testbench(PrimFifoSyncCL.err)", "testbench(PrimFifoSyncCL.full)", "testbench(PrimFifoSyncCL.peek)", "testbench(PrimFifoSyncCL.rdata)", "testbench(PrimFifoSyncCL.rvalid)", "testbench(PrimFifoSyncCL.wready)"] -/
def PrimFifoSyncCL_leaves : List Leaf := [
  ⟨0, "data[0]", .state, none⟩,
  ⟨1, "data[1]", .state, none⟩,
  ⟨2, "data[2]", .state, none⟩,
  ⟨3, "data[3]", .state, none⟩,
  ⟨4, "head", .state, none⟩,
  ⟨5, "tail", .state, none⟩,
  ⟨6, "count", .state, none⟩,
  ⟨7, "under_rst", .state, none⟩,
  ⟨8, "count_inv", .state, none⟩,
  ⟨9, "err_q", .state, none⟩,
  ⟨10, "push_batch.len", .pendingBatch, none⟩,
  ⟨11, "push_batch.entry[0]", .pendingBatch, none⟩,
  ⟨12, "pop_req.valid", .pendingSlot, none⟩,
  ⟨13, "pop_req.consumed", .pendingSlot, none⟩,
  ⟨14, "clr_req.valid", .pendingSlot, none⟩,
  ⟨15, "clr_req.consumed", .pendingSlot, none⟩,
]
def PrimFifoSyncCL_actions : List String := ["testbench(PrimFifoSyncCL.enq)", "testbench(PrimFifoSyncCL.deq)", "testbench(PrimFifoSyncCL.peek)", "testbench(PrimFifoSyncCL.clr)", "testbench(PrimFifoSyncCL.wready)", "testbench(PrimFifoSyncCL.rvalid)", "testbench(PrimFifoSyncCL.rdata)", "testbench(PrimFifoSyncCL.full)", "testbench(PrimFifoSyncCL.depth)", "testbench(PrimFifoSyncCL.err)"]
def PrimFifoSyncCL_edges : List Edge := [(0, 1), (0, 2), (0, 5), (0, 6)]
def PrimFifoSyncCL_order : List Nat := [3, 8, 0, 1, 9, 7, 2, 6, 5, 4]
def PrimFifoSyncCL_init : List Nat := [0, 0, 0, 0, 0, 0, 0, 2, 4294967295, (if false then 1 else 0), (Int.emod 0 340282366920938463463374607431768211456).toNat, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0)]
private def PrimFifoSyncCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def PrimFifoSyncCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x27 := false
  let x28 := (if (env[14]! != 0) then true else (env[15]! != 0))
  let x29 := (env[14]! != 0)
  let x30 := (if (env[12]! != 0) then true else (env[13]! != 0))
  let x31 := (env[12]! != 0)
  let x32 := false
  let x33 := 0
  let x34 := 0
  let x35 := (env[11]! % 256)
  let x36 := (if (0 < (toSigned128 env[10]!)) then true else x32)
  let x37 := (if (0 < (toSigned128 env[10]!)) then x35 else x33)
  let x38 := (if (x29 && x36) then x37 else x35)
  let x39 := (if (x29 && x36 && ((env[5]! % 4294967296) == 0)) then x38 else (env[0]! % 256))
  let x40 := (if (x29 && x36 && ((env[5]! % 4294967296) == 1)) then x38 else (env[1]! % 256))
  let x41 := (if (x29 && x36 && ((env[5]! % 4294967296) == 2)) then x38 else (env[2]! % 256))
  let x42 := (if (x29 && x36 && ((env[5]! % 4294967296) == 3)) then x38 else (env[3]! % 256))
  let x43 := (if x29 then ((0 / 1) % 4294967296) else (env[4]! % 4294967296))
  let x44 := (if x29 then ((0 / 1) % 4294967296) else (env[5]! % 4294967296))
  let x45 := (if x29 then ((0 / 1) % 4294967296) else (env[6]! % 4294967296))
  let x46 := ((!x29) && x31 && (x45 > 0))
  let x47 := (if x46 then (((if (((x43 + 1) % 4294967296) == ((4 / 1) % 4294967296)) then 0 else ((x43 + 1) % 4294967296)) / 1) % 4294967296) else x43)
  let x48 := (if x46 then ((x45 + 4294967296 - 1) % 4294967296) else x45)
  let x49 := ((!x29) && x31 && (!(x45 > 0)) && x36)
  let x50 := (if x49 then x37 else x38)
  let x51 := (if ((!x29) && x31 && (!(x45 > 0)) && x36 && (x44 == 0)) then x50 else x39)
  let x52 := (if ((!x29) && x31 && (!(x45 > 0)) && x36 && (x44 == 1)) then x50 else x40)
  let x53 := (if ((!x29) && x31 && (!(x45 > 0)) && x36 && (x44 == 2)) then x50 else x41)
  let x54 := (if ((!x29) && x31 && (!(x45 > 0)) && x36 && (x44 == 3)) then x50 else x42)
  let x55 := (if x49 then (((if (((x47 + 1) % 4294967296) == ((4 / 1) % 4294967296)) then 0 else ((x47 + 1) % 4294967296)) / 1) % 4294967296) else x47)
  let x56 := (if x49 then (((if (((x44 + 1) % 4294967296) == ((4 / 1) % 4294967296)) then 0 else ((x44 + 1) % 4294967296)) / 1) % 4294967296) else x44)
  let x57 := (if x49 then false else x36)
  let x58 := (if x49 then 0 else x37)
  let x59 := (if ((!x29) && x57) then x58 else x50)
  let x60 := (if ((!x29) && x57 && (x56 == 0)) then x59 else x51)
  let x61 := (if ((!x29) && x57 && (x56 == 1)) then x59 else x52)
  let x62 := (if ((!x29) && x57 && (x56 == 2)) then x59 else x53)
  let x63 := (if ((!x29) && x57 && (x56 == 3)) then x59 else x54)
  let x64 := (if ((!x29) && x57) then (((if (((x56 + 1) % 4294967296) == ((4 / 1) % 4294967296)) then 0 else ((x56 + 1) % 4294967296)) / 1) % 4294967296) else x56)
  let x65 := (if ((!x29) && x57) then ((x48 + 1) % 4294967296) else x48)
  let x66 := (Nat.xor x65 4294967295)
  let x67 := (if ((env[7]! % 4294967296) > 0) then (((env[7]! % 4294967296) + 4294967296 - 1) % 4294967296) else (env[7]! % 4294967296))
  let x68 := (if x30 then false else (env[12]! != 0))
  let x69 := (if x30 then false else x30)
  let x70 := (if x28 then false else (env[14]! != 0))
  let x71 := (if x28 then false else x28)
  let x72 := (if (env[16]! != 0) then true else x70)
  let x73 := (if (env[16]! != 0) then false else x71)
  let x74 := (env[19]! % 256)
  let x75 := (if ((env[18]! != 0) && (x34 == 0)) then x74 else (env[11]! % 256))
  let x76 := (if (env[18]! != 0) then (x34 + 1) else x34)
  let x77 := (if (env[20]! != 0) then true else x68)
  let x78 := (if (env[20]! != 0) then false else x69)
  env |>.push (if x27 then 1 else 0) |>.push (if x28 then 1 else 0) |>.push (if x29 then 1 else 0) |>.push (if x30 then 1 else 0) |>.push (if x31 then 1 else 0) |>.push (if x32 then 1 else 0) |>.push x33 |>.push (Int.emod x34 340282366920938463463374607431768211456).toNat |>.push x35 |>.push (if x36 then 1 else 0) |>.push x37 |>.push x38 |>.push x39 |>.push x40 |>.push x41 |>.push x42 |>.push x43 |>.push x44 |>.push x45 |>.push (if x46 then 1 else 0) |>.push x47 |>.push x48 |>.push (if x49 then 1 else 0) |>.push x50 |>.push x51 |>.push x52 |>.push x53 |>.push x54 |>.push x55 |>.push x56 |>.push (if x57 then 1 else 0) |>.push x58 |>.push x59 |>.push x60 |>.push x61 |>.push x62 |>.push x63 |>.push x64 |>.push x65 |>.push x66 |>.push x67 |>.push (if x68 then 1 else 0) |>.push (if x69 then 1 else 0) |>.push (if x70 then 1 else 0) |>.push (if x71 then 1 else 0) |>.push (if x72 then 1 else 0) |>.push (if x73 then 1 else 0) |>.push x74 |>.push x75 |>.push (Int.emod x76 340282366920938463463374607431768211456).toNat |>.push (if x77 then 1 else 0) |>.push (if x78 then 1 else 0)
def PrimFifoSyncCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := PrimFifoSyncCL_cse env
  let env := PrimFifoSyncCL_chunk0 env cseEnv
  let cse0 := ((((env[56]! % 4294967296) + 1) % 4294967296) < (env[56]! % 4294967296))
  let cse1 := ((((env[43]! % 4294967296) + 1) % 4294967296) < (env[43]! % 4294967296))
  let cse2 := ((((env[47]! % 4294967296) + 1) % 4294967296) < (env[47]! % 4294967296))
  let cse3 := ((((env[44]! % 4294967296) + 1) % 4294967296) < (env[44]! % 4294967296))
  let cse4 := (if (0 == 64) then 64 else 65)
  let cse5 := ((4 < 2) || ((env[67]! % 4294967296) == 0))
  let cse6 := (if ((env[55]! % 4294967296) == 2) then (env[62]! % 256) else (env[63]! % 256))
  let cse7 := (if (0 == 63) then 63 else cse4)
  let cse8 := (((env[65]! % 4294967296) > 0) && cse5)
  let cse9 := (if ((env[55]! % 4294967296) == 1) then (env[61]! % 256) else cse6)
  let cse10 := (if (0 == 62) then 62 else cse7)
  let cse11 := (if ((env[55]! % 4294967296) == 0) then (env[60]! % 256) else cse9)
  let cse12 := (if (0 == 61) then 61 else cse10)
  let cse13 := (if ((env[65]! % 4294967296) > 0) then cse11 else (env[75]! % 256))
  let cse14 := (if (0 == 60) then 60 else cse12)
  let cse15 := (if (0 == 59) then 59 else cse14)
  let cse16 := (if (0 == 58) then 58 else cse15)
  let cse17 := (if (0 == 57) then 57 else cse16)
  let cse18 := (if (0 == 56) then 56 else cse17)
  let cse19 := (if (0 == 55) then 55 else cse18)
  let cse20 := (if (0 == 54) then 54 else cse19)
  let cse21 := (if (0 == 53) then 53 else cse20)
  let cse22 := (if (0 == 52) then 52 else cse21)
  let cse23 := (if (0 == 51) then 51 else cse22)
  let cse24 := (if (0 == 50) then 50 else cse23)
  let cse25 := (if (0 == 49) then 49 else cse24)
  let cse26 := (if (0 == 48) then 48 else cse25)
  let cse27 := (if (0 == 47) then 47 else cse26)
  let cse28 := (if (0 == 46) then 46 else cse27)
  let cse29 := (if (0 == 45) then 45 else cse28)
  let cse30 := (if (0 == 44) then 44 else cse29)
  let cse31 := (if (0 == 43) then 43 else cse30)
  let cse32 := (if (0 == 42) then 42 else cse31)
  let cse33 := (if (0 == 41) then 41 else cse32)
  let cse34 := (if (0 == 40) then 40 else cse33)
  let cse35 := (if (0 == 39) then 39 else cse34)
  let cse36 := (if (0 == 38) then 38 else cse35)
  let cse37 := (if (0 == 37) then 37 else cse36)
  let cse38 := (if (0 == 36) then 36 else cse37)
  let cse39 := (if (0 == 35) then 35 else cse38)
  let cse40 := (if (0 == 34) then 34 else cse39)
  let cse41 := (if (0 == 33) then 33 else cse40)
  let cse42 := (if (0 == 32) then 32 else cse41)
  let cse43 := (if (0 == 31) then 31 else cse42)
  let cse44 := (if (0 == 30) then 30 else cse43)
  let cse45 := (if (0 == 29) then 29 else cse44)
  let cse46 := (if (0 == 28) then 28 else cse45)
  let cse47 := (if (0 == 27) then 27 else cse46)
  let cse48 := (if (0 == 26) then 26 else cse47)
  let cse49 := (if (0 == 25) then 25 else cse48)
  let cse50 := (if (0 == 24) then 24 else cse49)
  let cse51 := (if (0 == 23) then 23 else cse50)
  let cse52 := (if (0 == 22) then 22 else cse51)
  let cse53 := (if (0 == 21) then 21 else cse52)
  let cse54 := (if (0 == 20) then 20 else cse53)
  let cse55 := (if (0 == 19) then 19 else cse54)
  let cse56 := (if (0 == 18) then 18 else cse55)
  let cse57 := (if (0 == 17) then 17 else cse56)
  let cse58 := (if (0 == 16) then 16 else cse57)
  let cse59 := (if (0 == 15) then 15 else cse58)
  let cse60 := (if (0 == 14) then 14 else cse59)
  let cse61 := (if (0 == 13) then 13 else cse60)
  let cse62 := (if (0 == 12) then 12 else cse61)
  let cse63 := (if (0 == 11) then 11 else cse62)
  let cse64 := (if (0 == 10) then 10 else cse63)
  let cse65 := (if (0 == 9) then 9 else cse64)
  let cse66 := (if (0 == 8) then 8 else cse65)
  let cse67 := (if (0 == 7) then 7 else cse66)
  let cse68 := (if (0 == 6) then 6 else cse67)
  let cse69 := (if (0 == 5) then 5 else cse68)
  let cse70 := (if (0 == 4) then 4 else cse69)
  let cse71 := (if (0 == 3) then 3 else cse70)
  let cse72 := (if (0 == 2) then 2 else cse71)
  let cse73 := (if (0 == 1) then 1 else cse72)
  let cse74 := (if (0 == 0) then 0 else cse73)
  let cse75 := (cse74 >= (toSigned128 env[76]!))
  ([(env[60]! % 256), (env[61]! % 256), (env[62]! % 256), (env[63]! % 256), (env[55]! % 4294967296), (env[64]! % 4294967296), (env[65]! % 4294967296), (env[67]! % 4294967296), (env[66]! % 4294967296), (if (env[27]! != 0) then 1 else 0), (Int.emod (toSigned128 env[76]!) 340282366920938463463374607431768211456).toNat, (env[75]! % 256), (if (env[77]! != 0) then 1 else 0), (if (env[78]! != 0) then 1 else 0), (if (env[72]! != 0) then 1 else 0), (if (env[73]! != 0) then 1 else 0)], [(if (env[17]! != 0) then (env[65]! % 4294967296) else 0), (if (env[20]! != 0) then cse13 else 0), (if (if (env[21]! != 0) then (env[27]! != 0) else false) then 1 else 0), (if (if (env[22]! != 0) then ((env[65]! % 4294967296) == ((4 / 1) % 4294967296)) else false) then 1 else 0), (if (env[23]! != 0) then cse13 else 0), (if (env[24]! != 0) then (if ((env[65]! % 4294967296) > 0) then cse11 else (if (4 > 0) then cse11 else 0)) else 0), (if (if (env[25]! != 0) then cse8 else false) then 1 else 0), (if (if (env[26]! != 0) then (((env[65]! % 4294967296) < ((4 / 1) % 4294967296)) && cse5) else false) then 1 else 0)], [(if ((env[18]! != 0) && ((toSigned128 env[34]!) >= 1)) then 1 else 0), (if (((env[29]! != 0) && (env[36]! != 0) && ((env[5]! % 4294967296) >= 4)) || ((!(env[29]! != 0)) && (env[31]! != 0) && (!((env[45]! % 4294967296) > 0)) && (env[36]! != 0) && ((env[44]! % 4294967296) >= 4)) || ((!(env[29]! != 0)) && (env[57]! != 0) && ((env[56]! % 4294967296) >= 4)) || ((env[20]! != 0) && ((env[65]! % 4294967296) > 0) && ((env[55]! % 4294967296) >= 4)) || ((env[20]! != 0) && (!((env[65]! % 4294967296) > 0)) && cse75) || ((env[23]! != 0) && ((env[65]! % 4294967296) > 0) && ((env[55]! % 4294967296) >= 4)) || ((env[23]! != 0) && (!((env[65]! % 4294967296) > 0)) && cse75) || ((env[24]! != 0) && ((env[65]! % 4294967296) > 0) && ((env[55]! % 4294967296) >= 4)) || ((env[24]! != 0) && (!((env[65]! % 4294967296) > 0)) && (4 > 0) && ((env[55]! % 4294967296) >= 4))) then 1 else 0), (if (((!(env[29]! != 0)) && (env[31]! != 0) && ((env[45]! % 4294967296) > 0) && cse1) || ((!(env[29]! != 0)) && (env[31]! != 0) && ((env[45]! % 4294967296) > 0) && (!((((env[43]! % 4294967296) + 1) % 4294967296) == ((4 / 1) % 4294967296))) && cse1) || ((!(env[29]! != 0)) && (env[31]! != 0) && ((env[45]! % 4294967296) > 0) && ((env[45]! % 4294967296) < 1)) || ((!(env[29]! != 0)) && (env[31]! != 0) && (!((env[45]! % 4294967296) > 0)) && (env[36]! != 0) && cse2) || ((!(env[29]! != 0)) && (env[31]! != 0) && (!((env[45]! % 4294967296) > 0)) && (env[36]! != 0) && (!((((env[47]! % 4294967296) + 1) % 4294967296) == ((4 / 1) % 4294967296))) && cse2) || ((!(env[29]! != 0)) && (env[31]! != 0) && (!((env[45]! % 4294967296) > 0)) && (env[36]! != 0) && cse3) || ((!(env[29]! != 0)) && (env[31]! != 0) && (!((env[45]! % 4294967296) > 0)) && (env[36]! != 0) && (!((((env[44]! % 4294967296) + 1) % 4294967296) == ((4 / 1) % 4294967296))) && cse3) || ((!(env[29]! != 0)) && (env[57]! != 0) && cse0) || ((!(env[29]! != 0)) && (env[57]! != 0) && (!((((env[56]! % 4294967296) + 1) % 4294967296) == ((4 / 1) % 4294967296))) && cse0) || ((!(env[29]! != 0)) && (env[57]! != 0) && ((((env[48]! % 4294967296) + 1) % 4294967296) < (env[48]! % 4294967296))) || (((env[7]! % 4294967296) > 0) && ((env[7]! % 4294967296) < 1))) then 1 else 0), (if (((env[14]! != 0) && (env[15]! != 0)) || ((env[12]! != 0) && (env[13]! != 0)) || ((env[16]! != 0) && (env[70]! != 0) && (!(env[71]! != 0))) || ((env[20]! != 0) && (env[68]! != 0) && (!(env[69]! != 0)))) then 1 else 0)], (((!(env[16]! != 0)) || (!(env[70]! != 0)) || (env[71]! != 0)) && ((!(env[18]! != 0)) || (((env[65]! % 4294967296) < ((4 / 1) % 4294967296)) && cse5 && (((toSigned128 env[34]!) + 1) <= 1))) && ((!(env[20]! != 0)) || (((env[65]! % 4294967296) > 0) && cse5 && ((!(env[68]! != 0)) || (env[69]! != 0)))) && ((!(env[23]! != 0)) || cse8)))
def PrimFifoSyncCL_commitBody : ActionBody where
  name := "PrimFifoSyncCL.commit"
  reads := [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15]
  writes := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15]
  runReads := (fun reads =>
    let x27 := false
    let x28 := (if (reads[12]! != 0) then true else (reads[13]! != 0))
    let x29 := (reads[12]! != 0)
    let x30 := (if (reads[10]! != 0) then true else (reads[11]! != 0))
    let x31 := (reads[10]! != 0)
    let x32 := false
    let x33 := 0
    let x34 := 0
    let x35 := (reads[9]! % 256)
    let x36 := (if (0 < (toSigned128 reads[8]!)) then true else x32)
    let x37 := (if (0 < (toSigned128 reads[8]!)) then x35 else x33)
    let x38 := (if (x29 && x36) then x37 else x35)
    let x39 := (if (x29 && x36 && ((reads[5]! % 4294967296) == 0)) then x38 else (reads[0]! % 256))
    let x40 := (if (x29 && x36 && ((reads[5]! % 4294967296) == 1)) then x38 else (reads[1]! % 256))
    let x41 := (if (x29 && x36 && ((reads[5]! % 4294967296) == 2)) then x38 else (reads[2]! % 256))
    let x42 := (if (x29 && x36 && ((reads[5]! % 4294967296) == 3)) then x38 else (reads[3]! % 256))
    let x43 := (if x29 then ((0 / 1) % 4294967296) else (reads[4]! % 4294967296))
    let x44 := (if x29 then ((0 / 1) % 4294967296) else (reads[5]! % 4294967296))
    let x45 := (if x29 then ((0 / 1) % 4294967296) else (reads[6]! % 4294967296))
    let x46 := ((!x29) && x31 && (x45 > 0))
    let x47 := (if x46 then (((if (((x43 + 1) % 4294967296) == ((4 / 1) % 4294967296)) then 0 else ((x43 + 1) % 4294967296)) / 1) % 4294967296) else x43)
    let x48 := (if x46 then ((x45 + 4294967296 - 1) % 4294967296) else x45)
    let x49 := ((!x29) && x31 && (!(x45 > 0)) && x36)
    let x50 := (if x49 then x37 else x38)
    let x51 := (if ((!x29) && x31 && (!(x45 > 0)) && x36 && (x44 == 0)) then x50 else x39)
    let x52 := (if ((!x29) && x31 && (!(x45 > 0)) && x36 && (x44 == 1)) then x50 else x40)
    let x53 := (if ((!x29) && x31 && (!(x45 > 0)) && x36 && (x44 == 2)) then x50 else x41)
    let x54 := (if ((!x29) && x31 && (!(x45 > 0)) && x36 && (x44 == 3)) then x50 else x42)
    let x55 := (if x49 then (((if (((x47 + 1) % 4294967296) == ((4 / 1) % 4294967296)) then 0 else ((x47 + 1) % 4294967296)) / 1) % 4294967296) else x47)
    let x56 := (if x49 then (((if (((x44 + 1) % 4294967296) == ((4 / 1) % 4294967296)) then 0 else ((x44 + 1) % 4294967296)) / 1) % 4294967296) else x44)
    let x57 := (if x49 then false else x36)
    let x58 := (if x49 then 0 else x37)
    let x59 := (if ((!x29) && x57) then x58 else x50)
    let x60 := (if ((!x29) && x57 && (x56 == 0)) then x59 else x51)
    let x61 := (if ((!x29) && x57 && (x56 == 1)) then x59 else x52)
    let x62 := (if ((!x29) && x57 && (x56 == 2)) then x59 else x53)
    let x63 := (if ((!x29) && x57 && (x56 == 3)) then x59 else x54)
    let x64 := (if ((!x29) && x57) then (((if (((x56 + 1) % 4294967296) == ((4 / 1) % 4294967296)) then 0 else ((x56 + 1) % 4294967296)) / 1) % 4294967296) else x56)
    let x65 := (if ((!x29) && x57) then ((x48 + 1) % 4294967296) else x48)
    let x66 := (Nat.xor x65 4294967295)
    let x67 := (if ((reads[7]! % 4294967296) > 0) then (((reads[7]! % 4294967296) + 4294967296 - 1) % 4294967296) else (reads[7]! % 4294967296))
    let x68 := (if x30 then false else (reads[10]! != 0))
    let x69 := (if x30 then false else x30)
    let x70 := (if x28 then false else (reads[12]! != 0))
    let x71 := (if x28 then false else x28)
    [x60, x61, x62, x63, x55, x64, x65, x67, x66, (if x27 then 1 else 0), (Int.emod x34 340282366920938463463374607431768211456).toNat, (if x68 then 1 else 0), (if x69 then 1 else 0), (if x70 then 1 else 0), (if x71 then 1 else 0)])
def PrimFifoSyncCL_actionBodies : List ActionBody := [
  { name := "testbench(PrimFifoSyncCL.enq)",
    reads := [10, 11, 18, 19],
    writes := [10, 11],
    runReads := (fun reads =>
    let x74 := (reads[3]! % 256)
    let x75 := (if ((reads[2]! != 0) && ((toSigned128 reads[0]!) == 0)) then x74 else (reads[1]! % 256))
    let x76 := (if (reads[2]! != 0) then ((toSigned128 reads[0]!) + 1) else (toSigned128 reads[0]!))
    [(Int.emod x76 340282366920938463463374607431768211456).toNat, x75]) },
  { name := "testbench(PrimFifoSyncCL.deq)",
    reads := [0, 1, 2, 3, 4, 6, 11, 12, 13, 20],
    writes := [12, 13, 28],
    runReads := (fun reads =>
    let x77 := (if (reads[9]! != 0) then true else (reads[7]! != 0))
    let x78 := (if (reads[9]! != 0) then false else (reads[8]! != 0))
    [(if x77 then 1 else 0), (if x78 then 1 else 0), (if (reads[9]! != 0) then (if ((reads[5]! % 4294967296) > 0) then (if ((reads[4]! % 4294967296) == 0) then (reads[0]! % 256) else (if ((reads[4]! % 4294967296) == 1) then (reads[1]! % 256) else (if ((reads[4]! % 4294967296) == 2) then (reads[2]! % 256) else (reads[3]! % 256)))) else (reads[6]! % 256)) else 0)]) },
  { name := "testbench(PrimFifoSyncCL.peek)",
    reads := [0, 1, 2, 3, 4, 6, 11, 23],
    writes := [31],
    runReads := (fun reads =>
    [(if (reads[7]! != 0) then (if ((reads[5]! % 4294967296) > 0) then (if ((reads[4]! % 4294967296) == 0) then (reads[0]! % 256) else (if ((reads[4]! % 4294967296) == 1) then (reads[1]! % 256) else (if ((reads[4]! % 4294967296) == 2) then (reads[2]! % 256) else (reads[3]! % 256)))) else (reads[6]! % 256)) else 0)]) },
  { name := "testbench(PrimFifoSyncCL.clr)",
    reads := [14, 15, 16],
    writes := [14, 15],
    runReads := (fun reads =>
    let x72 := (if (reads[2]! != 0) then true else (reads[0]! != 0))
    let x73 := (if (reads[2]! != 0) then false else (reads[1]! != 0))
    [(if x72 then 1 else 0), (if x73 then 1 else 0)]) },
  { name := "testbench(PrimFifoSyncCL.wready)",
    reads := [6, 7, 26],
    writes := [34],
    runReads := (fun reads =>
    [(if (if (reads[2]! != 0) then (((reads[0]! % 4294967296) < ((4 / 1) % 4294967296)) && ((4 < 2) || ((reads[1]! % 4294967296) == 0))) else false) then 1 else 0)]) },
  { name := "testbench(PrimFifoSyncCL.rvalid)",
    reads := [6, 7, 25],
    writes := [33],
    runReads := (fun reads =>
    [(if (if (reads[2]! != 0) then (((reads[0]! % 4294967296) > 0) && ((4 < 2) || ((reads[1]! % 4294967296) == 0))) else false) then 1 else 0)]) },
  { name := "testbench(PrimFifoSyncCL.rdata)",
    reads := [0, 1, 2, 3, 4, 6, 24],
    writes := [32],
    runReads := (fun reads =>
    let cse0 := (if ((reads[4]! % 4294967296) == 2) then (reads[2]! % 256) else (reads[3]! % 256))
    let cse1 := (if ((reads[4]! % 4294967296) == 1) then (reads[1]! % 256) else cse0)
    let cse2 := (if ((reads[4]! % 4294967296) == 0) then (reads[0]! % 256) else cse1)
    [(if (reads[6]! != 0) then (if ((reads[5]! % 4294967296) > 0) then cse2 else (if (4 > 0) then cse2 else 0)) else 0)]) },
  { name := "testbench(PrimFifoSyncCL.full)",
    reads := [6, 22],
    writes := [30],
    runReads := (fun reads =>
    [(if (if (reads[1]! != 0) then ((reads[0]! % 4294967296) == ((4 / 1) % 4294967296)) else false) then 1 else 0)]) },
  { name := "testbench(PrimFifoSyncCL.depth)",
    reads := [6, 17],
    writes := [27],
    runReads := (fun reads =>
    [(if (reads[1]! != 0) then (reads[0]! % 4294967296) else 0)]) },
  { name := "testbench(PrimFifoSyncCL.err)",
    reads := [9, 21],
    writes := [29],
    runReads := (fun reads =>
    [(if (if (reads[1]! != 0) then (reads[0]! != 0) else false) then 1 else 0)]) },
]
def PrimFifoSyncCL_summaries : List (String × Summary) :=
  PrimFifoSyncCL_actionBodies.map fun b => (b.name, b.summary)
def PrimFifoSyncCL_edgeComplete : Bool :=
  edgeCompleteBool PrimFifoSyncCL_actionBodies PrimFifoSyncCL_edges
theorem PrimFifoSyncCL_edgeComplete_true : PrimFifoSyncCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem PrimFifoSyncCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (PrimFifoSyncCL_actionBodies.map ActionBody.toAction) PrimFifoSyncCL_edges o₁)
    (h₂ : isLinearExtension (PrimFifoSyncCL_actionBodies.map ActionBody.toAction) PrimFifoSyncCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match PrimFifoSyncCL_commitBody.toAction.run s with | .ok s' => execSchedule (PrimFifoSyncCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match PrimFifoSyncCL_commitBody.toAction.run s with | .ok s' => execSchedule (PrimFifoSyncCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant PrimFifoSyncCL_commitBody PrimFifoSyncCL_actionBodies PrimFifoSyncCL_edges PrimFifoSyncCL_edgeComplete_true h₁ h₂ s
def comp_PrimFifoSyncCL : CorpusComp where
  name := "PrimFifoSyncCL"
  init := PrimFifoSyncCL_init
  step := PrimFifoSyncCL_step
  stateNames := ["data[0]", "data[1]", "data[2]", "data[3]", "head", "tail", "count", "under_rst", "count_inv", "err_q", "push_batch.len", "push_batch.entry[0]", "pop_req.valid", "pop_req.consumed", "clr_req.valid", "clr_req.consumed"]
  inputNames := ["clr_called", "depth_called", "enq_called", "enq_arg0", "deq_called", "err_called", "full_called", "peek_called", "rdata_called", "rvalid_called", "wready_called"]
  outputNames := ["depth_ret", "deq_ret", "err_ret", "full_ret", "peek_ret", "rdata_ret", "rvalid_ret", "wready_ret"]
  obligationNames := ["batch-full", "oob", "overflow", "slot-lifecycle"]
  leaves := PrimFifoSyncCL_leaves
  summaries := PrimFifoSyncCL_summaries
  actions := PrimFifoSyncCL_actions
  edges := PrimFifoSyncCL_edges
  order := PrimFifoSyncCL_order
  commitBody := PrimFifoSyncCL_commitBody
  actionBodies := PrimFifoSyncCL_actionBodies
  extSize := 35
  scheduleTabled := none

end RatchetFormalLean.Corpus
