import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## CcStreamFifoFallThroughCL: state=19 inputs=9 step=54 schedule=["testbench(CcStreamFifoFallThroughCL.clr)", "testbench(CcStreamFifoFallThroughCL.enq)", "testbench(CcStreamFifoFallThroughCL.deq)", "testbench(CcStreamFifoFallThroughCL.flush)", "testbench(CcStreamFifoFallThroughCL.peek)", "testbench(CcStreamFifoFallThroughCL.ready)", "testbench(CcStreamFifoFallThroughCL.usage)", "testbench(CcStreamFifoFallThroughCL.valid)"] -/
def CcStreamFifoFallThroughCL_leaves : List Leaf := [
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
  ⟨10, "count", .state, none⟩,
  ⟨11, "push_batch.len", .pendingBatch, none⟩,
  ⟨12, "push_batch.entry[0]", .pendingBatch, none⟩,
  ⟨13, "pop_req.valid", .pendingSlot, none⟩,
  ⟨14, "pop_req.consumed", .pendingSlot, none⟩,
  ⟨15, "flush_req.valid", .pendingSlot, none⟩,
  ⟨16, "flush_req.consumed", .pendingSlot, none⟩,
  ⟨17, "clr_req.valid", .pendingSlot, none⟩,
  ⟨18, "clr_req.consumed", .pendingSlot, none⟩,
]
def CcStreamFifoFallThroughCL_actions : List String := ["testbench(CcStreamFifoFallThroughCL.enq)", "testbench(CcStreamFifoFallThroughCL.deq)", "testbench(CcStreamFifoFallThroughCL.peek)", "testbench(CcStreamFifoFallThroughCL.flush)", "testbench(CcStreamFifoFallThroughCL.clr)", "testbench(CcStreamFifoFallThroughCL.usage)", "testbench(CcStreamFifoFallThroughCL.ready)", "testbench(CcStreamFifoFallThroughCL.valid)"]
def CcStreamFifoFallThroughCL_edges : List Edge := [(0, 1), (0, 2), (0, 7)]
def CcStreamFifoFallThroughCL_order : List Nat := [4, 0, 1, 3, 2, 6, 5, 7]
def CcStreamFifoFallThroughCL_init : List Nat := [0, 0, 0, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, 0, 0, (Int.emod 0 340282366920938463463374607431768211456).toNat, 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0)]
private def CcStreamFifoFallThroughCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def CcStreamFifoFallThroughCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x28 := (if (env[15]! != 0) then true else (env[16]! != 0))
  let x29 := (env[15]! != 0)
  let x30 := (if (env[17]! != 0) then true else (env[18]! != 0))
  let x31 := (env[17]! != 0)
  let x32 := (if (env[13]! != 0) then true else (env[14]! != 0))
  let x33 := (env[13]! != 0)
  let x34 := false
  let x35 := 0
  let x36 := 0
  let x37 := (env[12]! % 18446744073709551616)
  let x38 := (if (0 < (toSigned128 env[11]!)) then true else x34)
  let x39 := (if (0 < (toSigned128 env[11]!)) then x37 else x35)
  let x40 := (if ((x29 || x31) && x38) then x39 else x37)
  let x41 := ((x29 || x31) && x38 && ((env[9]! % 4294967296) == 0))
  let x42 := (if x41 then x40 else (env[0]! % 18446744073709551616))
  let x43 := (if x41 then true else (env[4]! != 0))
  let x44 := ((x29 || x31) && x38 && ((env[9]! % 4294967296) == 1))
  let x45 := (if x44 then x40 else (env[1]! % 18446744073709551616))
  let x46 := (if x44 then true else (env[5]! != 0))
  let x47 := ((x29 || x31) && x38 && ((env[9]! % 4294967296) == 2))
  let x48 := (if x47 then x40 else (env[2]! % 18446744073709551616))
  let x49 := (if x47 then true else (env[6]! != 0))
  let x50 := ((x29 || x31) && x38 && ((env[9]! % 4294967296) == 3))
  let x51 := (if x50 then x40 else (env[3]! % 18446744073709551616))
  let x52 := (if x50 then true else (env[7]! != 0))
  let x53 := (if (x29 || x31) then ((0 / 1) % 4294967296) else (env[8]! % 4294967296))
  let x54 := (if (x29 || x31) then ((0 / 1) % 4294967296) else (env[9]! % 4294967296))
  let x55 := (if (x29 || x31) then ((0 / 1) % 4294967296) else (env[10]! % 4294967296))
  let x56 := ((!(x29 || x31)) && x33 && (x55 > 0))
  let x57 := (if x56 then (((if (((x53 + 1) % 4294967296) == ((4 / 1) % 4294967296)) then 0 else ((x53 + 1) % 4294967296)) / 1) % 4294967296) else x53)
  let x58 := (if x56 then ((x55 + 4294967296 - 1) % 4294967296) else x55)
  let x59 := ((!(x29 || x31)) && x33 && (!(x55 > 0)))
  let x60 := (if x59 then false else x38)
  let x61 := (if x59 then 0 else x39)
  let x62 := ((!(x29 || x31)) && x60)
  let x63 := (if x62 then x61 else x40)
  let x64 := ((!(x29 || x31)) && x60 && (x54 == 0))
  let x65 := (if x64 then x63 else x42)
  let x66 := (if x64 then true else x43)
  let x67 := ((!(x29 || x31)) && x60 && (x54 == 1))
  let x68 := (if x67 then x63 else x45)
  let x69 := (if x67 then true else x46)
  let x70 := ((!(x29 || x31)) && x60 && (x54 == 2))
  let x71 := (if x70 then x63 else x48)
  let x72 := (if x70 then true else x49)
  let x73 := ((!(x29 || x31)) && x60 && (x54 == 3))
  let x74 := (if x73 then x63 else x51)
  let x75 := (if x73 then true else x52)
  let x76 := (if x62 then (((if (((x54 + 1) % 4294967296) == ((4 / 1) % 4294967296)) then 0 else ((x54 + 1) % 4294967296)) / 1) % 4294967296) else x54)
  let x77 := (if x62 then ((x58 + 1) % 4294967296) else x58)
  let x78 := (if x32 then false else (env[13]! != 0))
  let x79 := (if x32 then false else x32)
  let x80 := (if x28 then false else (env[15]! != 0))
  let x81 := (if x28 then false else x28)
  let x82 := (if x30 then false else (env[17]! != 0))
  let x83 := (if x30 then false else x30)
  let x84 := (if (env[19]! != 0) then true else x82)
  let x85 := (if (env[19]! != 0) then false else x83)
  let x86 := (env[21]! % 18446744073709551616)
  let x87 := (if ((env[20]! != 0) && (x36 == 0)) then x86 else (env[12]! % 18446744073709551616))
  let x88 := (if (env[20]! != 0) then (x36 + 1) else x36)
  let x89 := (if (env[22]! != 0) then true else x78)
  let x90 := (if (env[22]! != 0) then false else x79)
  let x91 := (if (env[23]! != 0) then true else x80)
  env |>.push (if x28 then 1 else 0) |>.push (if x29 then 1 else 0) |>.push (if x30 then 1 else 0) |>.push (if x31 then 1 else 0) |>.push (if x32 then 1 else 0) |>.push (if x33 then 1 else 0) |>.push (if x34 then 1 else 0) |>.push x35 |>.push (Int.emod x36 340282366920938463463374607431768211456).toNat |>.push x37 |>.push (if x38 then 1 else 0) |>.push x39 |>.push x40 |>.push (if x41 then 1 else 0) |>.push x42 |>.push (if x43 then 1 else 0) |>.push (if x44 then 1 else 0) |>.push x45 |>.push (if x46 then 1 else 0) |>.push (if x47 then 1 else 0) |>.push x48 |>.push (if x49 then 1 else 0) |>.push (if x50 then 1 else 0) |>.push x51 |>.push (if x52 then 1 else 0) |>.push x53 |>.push x54 |>.push x55 |>.push (if x56 then 1 else 0) |>.push x57 |>.push x58 |>.push (if x59 then 1 else 0) |>.push (if x60 then 1 else 0) |>.push x61 |>.push (if x62 then 1 else 0) |>.push x63 |>.push (if x64 then 1 else 0) |>.push x65 |>.push (if x66 then 1 else 0) |>.push (if x67 then 1 else 0) |>.push x68 |>.push (if x69 then 1 else 0) |>.push (if x70 then 1 else 0) |>.push x71 |>.push (if x72 then 1 else 0) |>.push (if x73 then 1 else 0) |>.push x74 |>.push (if x75 then 1 else 0) |>.push x76 |>.push x77 |>.push (if x78 then 1 else 0) |>.push (if x79 then 1 else 0) |>.push (if x80 then 1 else 0) |>.push (if x81 then 1 else 0) |>.push (if x82 then 1 else 0) |>.push (if x83 then 1 else 0) |>.push (if x84 then 1 else 0) |>.push (if x85 then 1 else 0) |>.push x86 |>.push x87 |>.push (Int.emod x88 340282366920938463463374607431768211456).toNat |>.push (if x89 then 1 else 0) |>.push (if x90 then 1 else 0) |>.push (if x91 then 1 else 0)
private def CcStreamFifoFallThroughCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x92 := (if (env[23]! != 0) then false else (env[81]! != 0))
  env |>.push (if x92 then 1 else 0)
def CcStreamFifoFallThroughCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := CcStreamFifoFallThroughCL_cse env
  let env := CcStreamFifoFallThroughCL_chunk0 env cseEnv
  let env := CcStreamFifoFallThroughCL_chunk1 env cseEnv
  let cse0 := ((((env[54]! % 4294967296) + 1) % 4294967296) < (env[54]! % 4294967296))
  let cse1 := ((((env[53]! % 4294967296) + 1) % 4294967296) < (env[53]! % 4294967296))
  let cse2 := (if (0 == 64) then 64 else 65)
  let cse3 := (if ((env[57]! % 4294967296) == 2) then (env[71]! % 18446744073709551616) else (env[74]! % 18446744073709551616))
  let cse4 := (if ((env[57]! % 4294967296) == 2) then (env[72]! != 0) else (env[75]! != 0))
  let cse5 := (((env[77]! % 4294967296) > 0) || (!((toSigned128 env[88]!) == 0)))
  let cse6 := (if (0 == 63) then 63 else cse2)
  let cse7 := (if ((env[57]! % 4294967296) == 1) then (env[68]! % 18446744073709551616) else cse3)
  let cse8 := (if ((env[57]! % 4294967296) == 1) then (env[69]! != 0) else cse4)
  let cse9 := (if (0 == 62) then 62 else cse6)
  let cse10 := (if ((env[57]! % 4294967296) == 0) then (env[66]! != 0) else cse8)
  let cse11 := (if ((env[57]! % 4294967296) == 0) then (env[65]! % 18446744073709551616) else cse7)
  let cse12 := (!cse10)
  let cse13 := (if (0 == 61) then 61 else cse9)
  let cse14 := (if ((env[77]! % 4294967296) > 0) then cse11 else (env[87]! % 18446744073709551616))
  let cse15 := (if (0 == 60) then 60 else cse13)
  let cse16 := (if (0 == 59) then 59 else cse15)
  let cse17 := (if (0 == 58) then 58 else cse16)
  let cse18 := (if (0 == 57) then 57 else cse17)
  let cse19 := (if (0 == 56) then 56 else cse18)
  let cse20 := (if (0 == 55) then 55 else cse19)
  let cse21 := (if (0 == 54) then 54 else cse20)
  let cse22 := (if (0 == 53) then 53 else cse21)
  let cse23 := (if (0 == 52) then 52 else cse22)
  let cse24 := (if (0 == 51) then 51 else cse23)
  let cse25 := (if (0 == 50) then 50 else cse24)
  let cse26 := (if (0 == 49) then 49 else cse25)
  let cse27 := (if (0 == 48) then 48 else cse26)
  let cse28 := (if (0 == 47) then 47 else cse27)
  let cse29 := (if (0 == 46) then 46 else cse28)
  let cse30 := (if (0 == 45) then 45 else cse29)
  let cse31 := (if (0 == 44) then 44 else cse30)
  let cse32 := (if (0 == 43) then 43 else cse31)
  let cse33 := (if (0 == 42) then 42 else cse32)
  let cse34 := (if (0 == 41) then 41 else cse33)
  let cse35 := (if (0 == 40) then 40 else cse34)
  let cse36 := (if (0 == 39) then 39 else cse35)
  let cse37 := (if (0 == 38) then 38 else cse36)
  let cse38 := (if (0 == 37) then 37 else cse37)
  let cse39 := (if (0 == 36) then 36 else cse38)
  let cse40 := (if (0 == 35) then 35 else cse39)
  let cse41 := (if (0 == 34) then 34 else cse40)
  let cse42 := (if (0 == 33) then 33 else cse41)
  let cse43 := (if (0 == 32) then 32 else cse42)
  let cse44 := (if (0 == 31) then 31 else cse43)
  let cse45 := (if (0 == 30) then 30 else cse44)
  let cse46 := (if (0 == 29) then 29 else cse45)
  let cse47 := (if (0 == 28) then 28 else cse46)
  let cse48 := (if (0 == 27) then 27 else cse47)
  let cse49 := (if (0 == 26) then 26 else cse48)
  let cse50 := (if (0 == 25) then 25 else cse49)
  let cse51 := (if (0 == 24) then 24 else cse50)
  let cse52 := (if (0 == 23) then 23 else cse51)
  let cse53 := (if (0 == 22) then 22 else cse52)
  let cse54 := (if (0 == 21) then 21 else cse53)
  let cse55 := (if (0 == 20) then 20 else cse54)
  let cse56 := (if (0 == 19) then 19 else cse55)
  let cse57 := (if (0 == 18) then 18 else cse56)
  let cse58 := (if (0 == 17) then 17 else cse57)
  let cse59 := (if (0 == 16) then 16 else cse58)
  let cse60 := (if (0 == 15) then 15 else cse59)
  let cse61 := (if (0 == 14) then 14 else cse60)
  let cse62 := (if (0 == 13) then 13 else cse61)
  let cse63 := (if (0 == 12) then 12 else cse62)
  let cse64 := (if (0 == 11) then 11 else cse63)
  let cse65 := (if (0 == 10) then 10 else cse64)
  let cse66 := (if (0 == 9) then 9 else cse65)
  let cse67 := (if (0 == 8) then 8 else cse66)
  let cse68 := (if (0 == 7) then 7 else cse67)
  let cse69 := (if (0 == 6) then 6 else cse68)
  let cse70 := (if (0 == 5) then 5 else cse69)
  let cse71 := (if (0 == 4) then 4 else cse70)
  let cse72 := (if (0 == 3) then 3 else cse71)
  let cse73 := (if (0 == 2) then 2 else cse72)
  let cse74 := (if (0 == 1) then 1 else cse73)
  let cse75 := (if (0 == 0) then 0 else cse74)
  let cse76 := (cse75 >= (toSigned128 env[88]!))
  ([(env[65]! % 18446744073709551616), (env[68]! % 18446744073709551616), (env[71]! % 18446744073709551616), (env[74]! % 18446744073709551616), (if (env[66]! != 0) then 1 else 0), (if (env[69]! != 0) then 1 else 0), (if (env[72]! != 0) then 1 else 0), (if (env[75]! != 0) then 1 else 0), (env[57]! % 4294967296), (env[76]! % 4294967296), (env[77]! % 4294967296), (Int.emod (toSigned128 env[88]!) 340282366920938463463374607431768211456).toNat, (env[87]! % 18446744073709551616), (if (env[89]! != 0) then 1 else 0), (if (env[90]! != 0) then 1 else 0), (if (env[91]! != 0) then 1 else 0), (if (env[92]! != 0) then 1 else 0), (if (env[84]! != 0) then 1 else 0), (if (env[85]! != 0) then 1 else 0)], [(if (env[22]! != 0) then cse14 else 0), (if (env[24]! != 0) then cse14 else 0), (if (if (env[25]! != 0) then ((env[77]! % 4294967296) < ((4 / 1) % 4294967296)) else false) then 1 else 0), (if (env[26]! != 0) then (env[77]! % 4294967296) else 0), (if (if (env[27]! != 0) then cse5 else false) then 1 else 0)], [(if ((env[20]! != 0) && ((toSigned128 env[36]!) >= 1)) then 1 else 0), (if (((env[22]! != 0) && (!((env[77]! % 4294967296) > 0)) && cse76) || ((env[24]! != 0) && (!((env[77]! % 4294967296) > 0)) && cse76)) then 1 else 0), (if (((!((env[29]! != 0) || (env[31]! != 0))) && (env[33]! != 0) && ((env[55]! % 4294967296) > 0) && cse1) || ((!((env[29]! != 0) || (env[31]! != 0))) && (env[33]! != 0) && ((env[55]! % 4294967296) > 0) && (!((((env[53]! % 4294967296) + 1) % 4294967296) == ((4 / 1) % 4294967296))) && cse1) || ((!((env[29]! != 0) || (env[31]! != 0))) && (env[33]! != 0) && ((env[55]! % 4294967296) > 0) && ((env[55]! % 4294967296) < 1)) || ((!((env[29]! != 0) || (env[31]! != 0))) && (env[60]! != 0) && cse0) || ((!((env[29]! != 0) || (env[31]! != 0))) && (env[60]! != 0) && (!((((env[54]! % 4294967296) + 1) % 4294967296) == ((4 / 1) % 4294967296))) && cse0) || ((!((env[29]! != 0) || (env[31]! != 0))) && (env[60]! != 0) && ((((env[58]! % 4294967296) + 1) % 4294967296) < (env[58]! % 4294967296)))) then 1 else 0), (if (((env[22]! != 0) && ((env[77]! % 4294967296) > 0) && cse12) || ((env[24]! != 0) && ((env[77]! % 4294967296) > 0) && cse12)) then 1 else 0), (if (((env[15]! != 0) && (env[16]! != 0)) || ((env[17]! != 0) && (env[18]! != 0)) || ((env[13]! != 0) && (env[14]! != 0)) || ((env[19]! != 0) && (env[82]! != 0) && (!(env[83]! != 0))) || ((env[22]! != 0) && (env[78]! != 0) && (!(env[79]! != 0))) || ((env[23]! != 0) && (env[80]! != 0) && (!(env[81]! != 0)))) then 1 else 0)], (((!(env[19]! != 0)) || (!(env[82]! != 0)) || (env[83]! != 0)) && ((!(env[20]! != 0)) || (((env[77]! % 4294967296) < ((4 / 1) % 4294967296)) && (((toSigned128 env[36]!) + 1) <= 1))) && ((!(env[22]! != 0)) || (cse5 && ((!(env[78]! != 0)) || (env[79]! != 0)))) && ((!(env[23]! != 0)) || (!(env[80]! != 0)) || (env[81]! != 0)) && ((!(env[24]! != 0)) || ((env[77]! % 4294967296) > 0) || (!((toSigned128 env[88]!) == 0)))))
private def CcStreamFifoFallThroughCL_commitBody_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x28 := (if (reads[15]! != 0) then true else (reads[16]! != 0))
  let x29 := (reads[15]! != 0)
  let x30 := (if (reads[17]! != 0) then true else (reads[18]! != 0))
  let x31 := (reads[17]! != 0)
  let x32 := (if (reads[13]! != 0) then true else (reads[14]! != 0))
  let x33 := (reads[13]! != 0)
  let x34 := false
  let x35 := 0
  let x36 := 0
  let x37 := (reads[12]! % 18446744073709551616)
  let x38 := (if (0 < (toSigned128 reads[11]!)) then true else x34)
  let x39 := (if (0 < (toSigned128 reads[11]!)) then x37 else x35)
  let x40 := (if ((x29 || x31) && x38) then x39 else x37)
  let x41 := ((x29 || x31) && x38 && ((reads[9]! % 4294967296) == 0))
  let x42 := (if x41 then x40 else (reads[0]! % 18446744073709551616))
  let x43 := (if x41 then true else (reads[4]! != 0))
  let x44 := ((x29 || x31) && x38 && ((reads[9]! % 4294967296) == 1))
  let x45 := (if x44 then x40 else (reads[1]! % 18446744073709551616))
  let x46 := (if x44 then true else (reads[5]! != 0))
  let x47 := ((x29 || x31) && x38 && ((reads[9]! % 4294967296) == 2))
  let x48 := (if x47 then x40 else (reads[2]! % 18446744073709551616))
  let x49 := (if x47 then true else (reads[6]! != 0))
  let x50 := ((x29 || x31) && x38 && ((reads[9]! % 4294967296) == 3))
  let x51 := (if x50 then x40 else (reads[3]! % 18446744073709551616))
  let x52 := (if x50 then true else (reads[7]! != 0))
  let x53 := (if (x29 || x31) then ((0 / 1) % 4294967296) else (reads[8]! % 4294967296))
  let x54 := (if (x29 || x31) then ((0 / 1) % 4294967296) else (reads[9]! % 4294967296))
  let x55 := (if (x29 || x31) then ((0 / 1) % 4294967296) else (reads[10]! % 4294967296))
  let x56 := ((!(x29 || x31)) && x33 && (x55 > 0))
  let x57 := (if x56 then (((if (((x53 + 1) % 4294967296) == ((4 / 1) % 4294967296)) then 0 else ((x53 + 1) % 4294967296)) / 1) % 4294967296) else x53)
  let x58 := (if x56 then ((x55 + 4294967296 - 1) % 4294967296) else x55)
  let x59 := ((!(x29 || x31)) && x33 && (!(x55 > 0)))
  let x60 := (if x59 then false else x38)
  let x61 := (if x59 then 0 else x39)
  let x62 := ((!(x29 || x31)) && x60)
  let x63 := (if x62 then x61 else x40)
  let x64 := ((!(x29 || x31)) && x60 && (x54 == 0))
  let x65 := (if x64 then x63 else x42)
  let x66 := (if x64 then true else x43)
  let x67 := ((!(x29 || x31)) && x60 && (x54 == 1))
  let x68 := (if x67 then x63 else x45)
  let x69 := (if x67 then true else x46)
  let x70 := ((!(x29 || x31)) && x60 && (x54 == 2))
  let x71 := (if x70 then x63 else x48)
  let x72 := (if x70 then true else x49)
  let x73 := ((!(x29 || x31)) && x60 && (x54 == 3))
  let x74 := (if x73 then x63 else x51)
  let x75 := (if x73 then true else x52)
  env |>.push (if x28 then 1 else 0) |>.push (if x29 then 1 else 0) |>.push (if x30 then 1 else 0) |>.push (if x31 then 1 else 0) |>.push (if x32 then 1 else 0) |>.push (if x33 then 1 else 0) |>.push (if x34 then 1 else 0) |>.push x35 |>.push (Int.emod x36 340282366920938463463374607431768211456).toNat |>.push x37 |>.push (if x38 then 1 else 0) |>.push x39 |>.push x40 |>.push (if x41 then 1 else 0) |>.push x42 |>.push (if x43 then 1 else 0) |>.push (if x44 then 1 else 0) |>.push x45 |>.push (if x46 then 1 else 0) |>.push (if x47 then 1 else 0) |>.push x48 |>.push (if x49 then 1 else 0) |>.push (if x50 then 1 else 0) |>.push x51 |>.push (if x52 then 1 else 0) |>.push x53 |>.push x54 |>.push x55 |>.push (if x56 then 1 else 0) |>.push x57 |>.push x58 |>.push (if x59 then 1 else 0) |>.push (if x60 then 1 else 0) |>.push x61 |>.push (if x62 then 1 else 0) |>.push x63 |>.push (if x64 then 1 else 0) |>.push x65 |>.push (if x66 then 1 else 0) |>.push (if x67 then 1 else 0) |>.push x68 |>.push (if x69 then 1 else 0) |>.push (if x70 then 1 else 0) |>.push x71 |>.push (if x72 then 1 else 0) |>.push (if x73 then 1 else 0) |>.push x74 |>.push (if x75 then 1 else 0)
private def CcStreamFifoFallThroughCL_commitBody_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x76 := (if (env[34]! != 0) then (((if ((((env[26]! % 4294967296) + 1) % 4294967296) == ((4 / 1) % 4294967296)) then 0 else (((env[26]! % 4294967296) + 1) % 4294967296)) / 1) % 4294967296) else (env[26]! % 4294967296))
  let x77 := (if (env[34]! != 0) then (((env[30]! % 4294967296) + 1) % 4294967296) else (env[30]! % 4294967296))
  let x78 := (if (env[4]! != 0) then false else (reads[13]! != 0))
  let x79 := (if (env[4]! != 0) then false else (env[4]! != 0))
  let x80 := (if (env[0]! != 0) then false else (reads[15]! != 0))
  let x81 := (if (env[0]! != 0) then false else (env[0]! != 0))
  let x82 := (if (env[2]! != 0) then false else (reads[17]! != 0))
  let x83 := (if (env[2]! != 0) then false else (env[2]! != 0))
  env |>.push x76 |>.push x77 |>.push (if x78 then 1 else 0) |>.push (if x79 then 1 else 0) |>.push (if x80 then 1 else 0) |>.push (if x81 then 1 else 0) |>.push (if x82 then 1 else 0) |>.push (if x83 then 1 else 0)
def CcStreamFifoFallThroughCL_commitBody : ActionBody where
  name := "CcStreamFifoFallThroughCL.commit"
  reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
  writes := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18]
  runReads := (fun reads =>
    let env := CcStreamFifoFallThroughCL_commitBody_chunk0 reads #[]
    let env := CcStreamFifoFallThroughCL_commitBody_chunk1 reads env
    [(env[37]! % 18446744073709551616), (env[40]! % 18446744073709551616), (env[43]! % 18446744073709551616), (env[46]! % 18446744073709551616), (if (env[38]! != 0) then 1 else 0), (if (env[41]! != 0) then 1 else 0), (if (env[44]! != 0) then 1 else 0), (if (env[47]! != 0) then 1 else 0), (env[29]! % 4294967296), (env[48]! % 4294967296), (env[49]! % 4294967296), (Int.emod (toSigned128 env[8]!) 340282366920938463463374607431768211456).toNat, (if (env[50]! != 0) then 1 else 0), (if (env[51]! != 0) then 1 else 0), (if (env[52]! != 0) then 1 else 0), (if (env[53]! != 0) then 1 else 0), (if (env[54]! != 0) then 1 else 0), (if (env[55]! != 0) then 1 else 0)])
def CcStreamFifoFallThroughCL_actionBodies : List ActionBody := [
  { name := "testbench(CcStreamFifoFallThroughCL.enq)",
    reads := [11, 12, 20, 21],
    writes := [11, 12],
    runReads := (fun reads =>
    let x86 := (reads[3]! % 18446744073709551616)
    let x87 := (if ((reads[2]! != 0) && ((toSigned128 reads[0]!) == 0)) then x86 else (reads[1]! % 18446744073709551616))
    let x88 := (if (reads[2]! != 0) then ((toSigned128 reads[0]!) + 1) else (toSigned128 reads[0]!))
    [(Int.emod x88 340282366920938463463374607431768211456).toNat, x87]) },
  { name := "testbench(CcStreamFifoFallThroughCL.deq)",
    reads := [0, 1, 2, 3, 8, 10, 12, 13, 14, 22],
    writes := [13, 14, 28],
    runReads := (fun reads =>
    let x89 := (if (reads[9]! != 0) then true else (reads[7]! != 0))
    let x90 := (if (reads[9]! != 0) then false else (reads[8]! != 0))
    [(if x89 then 1 else 0), (if x90 then 1 else 0), (if (reads[9]! != 0) then (if ((reads[5]! % 4294967296) > 0) then (if ((reads[4]! % 4294967296) == 0) then (reads[0]! % 18446744073709551616) else (if ((reads[4]! % 4294967296) == 1) then (reads[1]! % 18446744073709551616) else (if ((reads[4]! % 4294967296) == 2) then (reads[2]! % 18446744073709551616) else (reads[3]! % 18446744073709551616)))) else (reads[6]! % 18446744073709551616)) else 0)]) },
  { name := "testbench(CcStreamFifoFallThroughCL.peek)",
    reads := [0, 1, 2, 3, 8, 10, 12, 24],
    writes := [29],
    runReads := (fun reads =>
    [(if (reads[7]! != 0) then (if ((reads[5]! % 4294967296) > 0) then (if ((reads[4]! % 4294967296) == 0) then (reads[0]! % 18446744073709551616) else (if ((reads[4]! % 4294967296) == 1) then (reads[1]! % 18446744073709551616) else (if ((reads[4]! % 4294967296) == 2) then (reads[2]! % 18446744073709551616) else (reads[3]! % 18446744073709551616)))) else (reads[6]! % 18446744073709551616)) else 0)]) },
  { name := "testbench(CcStreamFifoFallThroughCL.flush)",
    reads := [15, 16, 23],
    writes := [15, 16],
    runReads := (fun reads =>
    let x91 := (if (reads[2]! != 0) then true else (reads[0]! != 0))
    let x92 := (if (reads[2]! != 0) then false else (reads[1]! != 0))
    [(if x91 then 1 else 0), (if x92 then 1 else 0)]) },
  { name := "testbench(CcStreamFifoFallThroughCL.clr)",
    reads := [17, 18, 19],
    writes := [17, 18],
    runReads := (fun reads =>
    let x84 := (if (reads[2]! != 0) then true else (reads[0]! != 0))
    let x85 := (if (reads[2]! != 0) then false else (reads[1]! != 0))
    [(if x84 then 1 else 0), (if x85 then 1 else 0)]) },
  { name := "testbench(CcStreamFifoFallThroughCL.usage)",
    reads := [10, 26],
    writes := [31],
    runReads := (fun reads =>
    [(if (reads[1]! != 0) then (reads[0]! % 4294967296) else 0)]) },
  { name := "testbench(CcStreamFifoFallThroughCL.ready)",
    reads := [10, 25],
    writes := [30],
    runReads := (fun reads =>
    [(if (if (reads[1]! != 0) then ((reads[0]! % 4294967296) < ((4 / 1) % 4294967296)) else false) then 1 else 0)]) },
  { name := "testbench(CcStreamFifoFallThroughCL.valid)",
    reads := [10, 11, 27],
    writes := [32],
    runReads := (fun reads =>
    [(if (if (reads[2]! != 0) then (((reads[0]! % 4294967296) > 0) || (!((toSigned128 reads[1]!) == 0))) else false) then 1 else 0)]) },
]
def CcStreamFifoFallThroughCL_summaries : List (String × Summary) :=
  CcStreamFifoFallThroughCL_actionBodies.map fun b => (b.name, b.summary)
def CcStreamFifoFallThroughCL_edgeComplete : Bool :=
  edgeCompleteBool CcStreamFifoFallThroughCL_actionBodies CcStreamFifoFallThroughCL_edges
theorem CcStreamFifoFallThroughCL_edgeComplete_true : CcStreamFifoFallThroughCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem CcStreamFifoFallThroughCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (CcStreamFifoFallThroughCL_actionBodies.map ActionBody.toAction) CcStreamFifoFallThroughCL_edges o₁)
    (h₂ : isLinearExtension (CcStreamFifoFallThroughCL_actionBodies.map ActionBody.toAction) CcStreamFifoFallThroughCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match CcStreamFifoFallThroughCL_commitBody.toAction.run s with | .ok s' => execSchedule (CcStreamFifoFallThroughCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match CcStreamFifoFallThroughCL_commitBody.toAction.run s with | .ok s' => execSchedule (CcStreamFifoFallThroughCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant CcStreamFifoFallThroughCL_commitBody CcStreamFifoFallThroughCL_actionBodies CcStreamFifoFallThroughCL_edges CcStreamFifoFallThroughCL_edgeComplete_true h₁ h₂ s
def comp_CcStreamFifoFallThroughCL : CorpusComp where
  name := "CcStreamFifoFallThroughCL"
  init := CcStreamFifoFallThroughCL_init
  step := CcStreamFifoFallThroughCL_step
  stateNames := ["data[0]", "data[1]", "data[2]", "data[3]", "data.init[0]", "data.init[1]", "data.init[2]", "data.init[3]", "head", "tail", "count", "push_batch.len", "push_batch.entry[0]", "pop_req.valid", "pop_req.consumed", "flush_req.valid", "flush_req.consumed", "clr_req.valid", "clr_req.consumed"]
  inputNames := ["clr_called", "enq_called", "enq_arg0", "deq_called", "flush_called", "peek_called", "ready_called", "usage_called", "valid_called"]
  outputNames := ["deq_ret", "peek_ret", "ready_ret", "usage_ret", "valid_ret"]
  obligationNames := ["batch-full", "oob", "overflow", "poison", "slot-lifecycle"]
  leaves := CcStreamFifoFallThroughCL_leaves
  summaries := CcStreamFifoFallThroughCL_summaries
  actions := CcStreamFifoFallThroughCL_actions
  edges := CcStreamFifoFallThroughCL_edges
  order := CcStreamFifoFallThroughCL_order
  commitBody := CcStreamFifoFallThroughCL_commitBody
  actionBodies := CcStreamFifoFallThroughCL_actionBodies
  extSize := 33
  scheduleTabled := none

end RatchetFormalLean.Corpus
