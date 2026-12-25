import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## DecodeCL: state=17 inputs=10 step=74 schedule=["DecodeCL.up_decode"] -/
def DecodeCL_leaves : List Leaf := [
  ⟨0, "held.valid", .pendingSlot, none⟩,
  ⟨1, "held.consumed", .pendingSlot, none⟩,
  ⟨2, "held.payload.pc", .state, none⟩,
  ⟨3, "held.payload.instr.op.tag", .state, none⟩,
  ⟨4, "held.payload.instr.rd", .state, none⟩,
  ⟨5, "held.payload.instr.rs1", .state, none⟩,
  ⟨6, "held.payload.instr.rs2", .state, none⟩,
  ⟨7, "held.payload.instr.imm", .state, none⟩,
  ⟨8, "held.payload.instr.target", .state, none⟩,
  ⟨9, "held.payload.fresh", .state, none⟩,
  ⟨10, "held.payload.latency", .state, none⟩,
  ⟨11, "forwarded", .state, none⟩,
  ⟨12, "forwarded_next.valid", .pendingSlot, none⟩,
  ⟨13, "forwarded_next.value", .next, none⟩,
  ⟨14, "stall_cycles", .state, none⟩,
  ⟨15, "stall_cycles_next.valid", .pendingSlot, none⟩,
  ⟨16, "stall_cycles_next.value", .next, none⟩,
]
def DecodeCL_actions : List String := ["DecodeCL.up_decode"]
def DecodeCL_edges : List Edge := []
def DecodeCL_order : List Nat := [0]
def DecodeCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0, 0, 0, 0, 0, 0, 0, (if false then 1 else 0), 0, 0, (if false then 1 else 0), 0, 0, (if false then 1 else 0), 0]
private def DecodeCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def DecodeCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x27 := (if (env[12]! != 0) then (env[13]! % 18446744073709551616) else (env[11]! % 18446744073709551616))
  let x28 := false
  let x29 := (if (env[15]! != 0) then (env[16]! % 18446744073709551616) else (env[14]! % 18446744073709551616))
  let x30 := false
  let x31 := (if (env[1]! != 0) then false else (env[0]! != 0))
  let x32 := (if (env[1]! != 0) then false else (env[1]! != 0))
  let x33 := false
  let x34 := false
  let x35 := 0
  let x36 := 0
  let x37 := 0
  let x38 := 0
  let x39 := 0
  let x40 := 0
  let x41 := 0
  let x42 := 0
  let x43 := false
  let x44 := (if x31 then true else x33)
  let x45 := (if x31 then (env[9]! != 0) else x34)
  let x46 := (if x31 then (env[7]! % 18446744073709551616) else x35)
  let x47 := (if x31 then (env[3]! % 256) else x36)
  let x48 := (if x31 then (env[4]! % 256) else x37)
  let x49 := (if x31 then (env[5]! % 256) else x38)
  let x50 := (if x31 then (env[6]! % 256) else x39)
  let x51 := (if x31 then (env[8]! % 4294967296) else x40)
  let x52 := (if x31 then (env[10]! % 4294967296) else x41)
  let x53 := (if x31 then (env[2]! % 4294967296) else x42)
  let x54 := (if x31 then true else x43)
  let x55 := (env[25]! != 0)
  let x56 := (env[23]! % 18446744073709551616)
  let x57 := (env[19]! % 256)
  let x58 := (env[20]! % 256)
  let x59 := (env[21]! % 256)
  let x60 := (env[22]! % 256)
  let x61 := (env[24]! % 4294967296)
  let x62 := (env[18]! % 4294967296)
  let x63 := (if ((!x31) && (env[17]! != 0) && (!(x57 == 3))) then 1 else (if ((!x31) && (env[17]! != 0) && (x57 == 3)) then 6 else 0))
  let x64 := (if ((!x31) && (env[17]! != 0)) then true else x44)
  let x65 := (if ((!x31) && (env[17]! != 0)) then x55 else x45)
  let x66 := (if ((!x31) && (env[17]! != 0)) then x56 else x46)
  let x67 := (if ((!x31) && (env[17]! != 0)) then x57 else x47)
  let x68 := (if ((!x31) && (env[17]! != 0)) then x58 else x48)
  let x69 := (if ((!x31) && (env[17]! != 0)) then x59 else x49)
  let x70 := (if ((!x31) && (env[17]! != 0)) then x60 else x50)
  let x71 := (if ((!x31) && (env[17]! != 0)) then x61 else x51)
  let x72 := (if ((!x31) && (env[17]! != 0)) then ((x63 / 1) % 4294967296) else x52)
  let x73 := (if ((!x31) && (env[17]! != 0)) then x62 else x53)
  let x74 := x65
  let x75 := x66
  let x76 := x67
  let x77 := x68
  let x78 := x69
  let x79 := x70
  let x80 := x71
  let x81 := x72
  let x82 := x73
  let x83 := (if (x64 && (env[26]! != 0)) then ((x27 + 1) % 18446744073709551616) else (env[13]! % 18446744073709551616))
  let x84 := (if (x64 && (env[26]! != 0)) then true else x28)
  let x85 := (if (x64 && (env[26]! != 0) && x54) then true else x32)
  let x86 := (x64 && (!(env[26]! != 0)) && x54)
  let x87 := (if x86 then ((x29 + 1) % 18446744073709551616) else (env[16]! % 18446744073709551616))
  let x88 := (if x86 then true else x30)
  let x89 := (x64 && (!(env[26]! != 0)) && (!x54))
  let x90 := (if x89 then true else x31)
  env |>.push x27 |>.push (if x28 then 1 else 0) |>.push x29 |>.push (if x30 then 1 else 0) |>.push (if x31 then 1 else 0) |>.push (if x32 then 1 else 0) |>.push (if x33 then 1 else 0) |>.push (if x34 then 1 else 0) |>.push x35 |>.push x36 |>.push x37 |>.push x38 |>.push x39 |>.push x40 |>.push x41 |>.push x42 |>.push (if x43 then 1 else 0) |>.push (if x44 then 1 else 0) |>.push (if x45 then 1 else 0) |>.push x46 |>.push x47 |>.push x48 |>.push x49 |>.push x50 |>.push x51 |>.push x52 |>.push x53 |>.push (if x54 then 1 else 0) |>.push (if x55 then 1 else 0) |>.push x56 |>.push x57 |>.push x58 |>.push x59 |>.push x60 |>.push x61 |>.push x62 |>.push x63 |>.push (if x64 then 1 else 0) |>.push (if x65 then 1 else 0) |>.push x66 |>.push x67 |>.push x68 |>.push x69 |>.push x70 |>.push x71 |>.push x72 |>.push x73 |>.push (if x74 then 1 else 0) |>.push x75 |>.push x76 |>.push x77 |>.push x78 |>.push x79 |>.push x80 |>.push x81 |>.push x82 |>.push x83 |>.push (if x84 then 1 else 0) |>.push (if x85 then 1 else 0) |>.push (if x86 then 1 else 0) |>.push x87 |>.push (if x88 then 1 else 0) |>.push (if x89 then 1 else 0) |>.push (if x90 then 1 else 0)
private def DecodeCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x91 := (if (env[89]! != 0) then false else (env[85]! != 0))
  let x92 := (if (env[89]! != 0) then (env[74]! != 0) else (env[9]! != 0))
  let x93 := (if (env[89]! != 0) then (env[75]! % 18446744073709551616) else (env[7]! % 18446744073709551616))
  let x94 := (if (env[89]! != 0) then (env[76]! % 256) else (env[3]! % 256))
  let x95 := (if (env[89]! != 0) then (env[77]! % 256) else (env[4]! % 256))
  let x96 := (if (env[89]! != 0) then (env[78]! % 256) else (env[5]! % 256))
  let x97 := (if (env[89]! != 0) then (env[79]! % 256) else (env[6]! % 256))
  let x98 := (if (env[89]! != 0) then (env[80]! % 4294967296) else (env[8]! % 4294967296))
  let x99 := (if (env[89]! != 0) then (env[81]! % 4294967296) else (env[10]! % 4294967296))
  let x100 := (if (env[89]! != 0) then (env[82]! % 4294967296) else (env[2]! % 4294967296))
  let x101 := (if (env[89]! != 0) then (((env[29]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[87]! % 18446744073709551616))
  let x102 := (if (env[89]! != 0) then true else (env[88]! != 0))
  env |>.push (if x91 then 1 else 0) |>.push (if x92 then 1 else 0) |>.push x93 |>.push x94 |>.push x95 |>.push x96 |>.push x97 |>.push x98 |>.push x99 |>.push x100 |>.push x101 |>.push (if x102 then 1 else 0)
def DecodeCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := DecodeCL_cse env
  let env := DecodeCL_chunk0 env cseEnv
  let env := DecodeCL_chunk1 env cseEnv
  let cse0 := ((((env[29]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[29]! % 18446744073709551616))
  ([(if (env[90]! != 0) then 1 else 0), (if (env[91]! != 0) then 1 else 0), (env[100]! % 4294967296), (env[94]! % 256), (env[95]! % 256), (env[96]! % 256), (env[97]! % 256), (env[93]! % 18446744073709551616), (env[98]! % 4294967296), (if (env[92]! != 0) then 1 else 0), (env[99]! % 4294967296), (env[27]! % 18446744073709551616), (if (env[84]! != 0) then 1 else 0), (env[83]! % 18446744073709551616), (env[29]! % 18446744073709551616), (if (env[102]! != 0) then 1 else 0), (env[101]! % 18446744073709551616)], [], [(if (((env[64]! != 0) && (env[26]! != 0) && ((((env[27]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[27]! % 18446744073709551616))) || ((env[64]! != 0) && (!(env[26]! != 0)) && (env[54]! != 0) && cse0) || ((env[64]! != 0) && (!(env[26]! != 0)) && (!(env[54]! != 0)) && cse0)) then 1 else 0), (if (((env[31]! != 0) && (!(env[31]! != 0))) || ((env[64]! != 0) && (env[26]! != 0) && (env[54]! != 0) && ((!(env[31]! != 0)) || (env[32]! != 0))) || ((env[64]! != 0) && (!(env[26]! != 0)) && (!(env[54]! != 0)) && (env[31]! != 0) && (!(env[85]! != 0)))) then 1 else 0)], true)
private def DecodeCL_body0_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x33 := false
  let x34 := false
  let x35 := 0
  let x36 := 0
  let x37 := 0
  let x38 := 0
  let x39 := 0
  let x40 := 0
  let x41 := 0
  let x42 := 0
  let x43 := false
  let x44 := (if (reads[0]! != 0) then true else x33)
  let x45 := (if (reads[0]! != 0) then (reads[9]! != 0) else x34)
  let x46 := (if (reads[0]! != 0) then (reads[7]! % 18446744073709551616) else x35)
  let x47 := (if (reads[0]! != 0) then (reads[3]! % 256) else x36)
  let x48 := (if (reads[0]! != 0) then (reads[4]! % 256) else x37)
  let x49 := (if (reads[0]! != 0) then (reads[5]! % 256) else x38)
  let x50 := (if (reads[0]! != 0) then (reads[6]! % 256) else x39)
  let x51 := (if (reads[0]! != 0) then (reads[8]! % 4294967296) else x40)
  let x52 := (if (reads[0]! != 0) then (reads[10]! % 4294967296) else x41)
  let x53 := (if (reads[0]! != 0) then (reads[2]! % 4294967296) else x42)
  let x54 := (if (reads[0]! != 0) then true else x43)
  let x55 := (reads[25]! != 0)
  let x56 := (reads[23]! % 18446744073709551616)
  let x57 := (reads[19]! % 256)
  let x58 := (reads[20]! % 256)
  let x59 := (reads[21]! % 256)
  let x60 := (reads[22]! % 256)
  let x61 := (reads[24]! % 4294967296)
  let x62 := (reads[18]! % 4294967296)
  let x63 := (if ((!(reads[0]! != 0)) && (reads[17]! != 0) && (!(x57 == 3))) then 1 else (if ((!(reads[0]! != 0)) && (reads[17]! != 0) && (x57 == 3)) then 6 else 0))
  let x64 := (if ((!(reads[0]! != 0)) && (reads[17]! != 0)) then true else x44)
  let x65 := (if ((!(reads[0]! != 0)) && (reads[17]! != 0)) then x55 else x45)
  let x66 := (if ((!(reads[0]! != 0)) && (reads[17]! != 0)) then x56 else x46)
  let x67 := (if ((!(reads[0]! != 0)) && (reads[17]! != 0)) then x57 else x47)
  let x68 := (if ((!(reads[0]! != 0)) && (reads[17]! != 0)) then x58 else x48)
  let x69 := (if ((!(reads[0]! != 0)) && (reads[17]! != 0)) then x59 else x49)
  let x70 := (if ((!(reads[0]! != 0)) && (reads[17]! != 0)) then x60 else x50)
  let x71 := (if ((!(reads[0]! != 0)) && (reads[17]! != 0)) then x61 else x51)
  let x72 := (if ((!(reads[0]! != 0)) && (reads[17]! != 0)) then ((x63 / 1) % 4294967296) else x52)
  let x73 := (if ((!(reads[0]! != 0)) && (reads[17]! != 0)) then x62 else x53)
  let x74 := x65
  let x75 := x66
  let x76 := x67
  let x77 := x68
  let x78 := x69
  let x79 := x70
  let x80 := x71
  env |>.push (if x33 then 1 else 0) |>.push (if x34 then 1 else 0) |>.push x35 |>.push x36 |>.push x37 |>.push x38 |>.push x39 |>.push x40 |>.push x41 |>.push x42 |>.push (if x43 then 1 else 0) |>.push (if x44 then 1 else 0) |>.push (if x45 then 1 else 0) |>.push x46 |>.push x47 |>.push x48 |>.push x49 |>.push x50 |>.push x51 |>.push x52 |>.push x53 |>.push (if x54 then 1 else 0) |>.push (if x55 then 1 else 0) |>.push x56 |>.push x57 |>.push x58 |>.push x59 |>.push x60 |>.push x61 |>.push x62 |>.push x63 |>.push (if x64 then 1 else 0) |>.push (if x65 then 1 else 0) |>.push x66 |>.push x67 |>.push x68 |>.push x69 |>.push x70 |>.push x71 |>.push x72 |>.push x73 |>.push (if x74 then 1 else 0) |>.push x75 |>.push x76 |>.push x77 |>.push x78 |>.push x79 |>.push x80
private def DecodeCL_body0_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x81 := (env[39]! % 4294967296)
  let x82 := (env[40]! % 4294967296)
  let x83 := (if ((env[31]! != 0) && (reads[26]! != 0)) then (((reads[11]! % 18446744073709551616) + 1) % 18446744073709551616) else (reads[13]! % 18446744073709551616))
  let x84 := (if ((env[31]! != 0) && (reads[26]! != 0)) then true else (reads[12]! != 0))
  let x85 := (if ((env[31]! != 0) && (reads[26]! != 0) && (env[21]! != 0)) then true else (reads[1]! != 0))
  let x86 := ((env[31]! != 0) && (!(reads[26]! != 0)) && (env[21]! != 0))
  let x87 := (if x86 then (((reads[14]! % 18446744073709551616) + 1) % 18446744073709551616) else (reads[16]! % 18446744073709551616))
  let x88 := (if x86 then true else (reads[15]! != 0))
  let x89 := ((env[31]! != 0) && (!(reads[26]! != 0)) && (!(env[21]! != 0)))
  let x90 := (if x89 then true else (reads[0]! != 0))
  let x91 := (if x89 then false else x85)
  let x92 := (if x89 then (env[41]! != 0) else (reads[9]! != 0))
  let x93 := (if x89 then (env[42]! % 18446744073709551616) else (reads[7]! % 18446744073709551616))
  let x94 := (if x89 then (env[43]! % 256) else (reads[3]! % 256))
  let x95 := (if x89 then (env[44]! % 256) else (reads[4]! % 256))
  let x96 := (if x89 then (env[45]! % 256) else (reads[5]! % 256))
  let x97 := (if x89 then (env[46]! % 256) else (reads[6]! % 256))
  let x98 := (if x89 then (env[47]! % 4294967296) else (reads[8]! % 4294967296))
  let x99 := (if x89 then x81 else (reads[10]! % 4294967296))
  let x100 := (if x89 then x82 else (reads[2]! % 4294967296))
  let x101 := (if x89 then (((reads[14]! % 18446744073709551616) + 1) % 18446744073709551616) else x87)
  let x102 := (if x89 then true else x88)
  env |>.push x81 |>.push x82 |>.push x83 |>.push (if x84 then 1 else 0) |>.push (if x85 then 1 else 0) |>.push (if x86 then 1 else 0) |>.push x87 |>.push (if x88 then 1 else 0) |>.push (if x89 then 1 else 0) |>.push (if x90 then 1 else 0) |>.push (if x91 then 1 else 0) |>.push (if x92 then 1 else 0) |>.push x93 |>.push x94 |>.push x95 |>.push x96 |>.push x97 |>.push x98 |>.push x99 |>.push x100 |>.push x101 |>.push (if x102 then 1 else 0)
def DecodeCL_commitBody : ActionBody where
  name := "DecodeCL.commit"
  reads := [0, 1, 11, 12, 13, 14, 15, 16]
  writes := [0, 1, 11, 12, 14, 15]
  runReads := (fun reads =>
    let x27 := (if (reads[3]! != 0) then (reads[4]! % 18446744073709551616) else (reads[2]! % 18446744073709551616))
    let x28 := false
    let x29 := (if (reads[6]! != 0) then (reads[7]! % 18446744073709551616) else (reads[5]! % 18446744073709551616))
    let x30 := false
    let x31 := (if (reads[1]! != 0) then false else (reads[0]! != 0))
    let x32 := (if (reads[1]! != 0) then false else (reads[1]! != 0))
    [(if x31 then 1 else 0), (if x32 then 1 else 0), x27, (if x28 then 1 else 0), x29, (if x30 then 1 else 0)])
def DecodeCL_actionBodies : List ActionBody := [
  { name := "DecodeCL.up_decode",
    reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    writes := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16],
    runReads := (fun reads =>
    let env := DecodeCL_body0_chunk0 reads #[]
    let env := DecodeCL_body0_chunk1 reads env
    [(if (env[57]! != 0) then 1 else 0), (if (env[58]! != 0) then 1 else 0), (env[67]! % 4294967296), (env[61]! % 256), (env[62]! % 256), (env[63]! % 256), (env[64]! % 256), (env[60]! % 18446744073709551616), (env[65]! % 4294967296), (if (env[59]! != 0) then 1 else 0), (env[66]! % 4294967296), (if (env[51]! != 0) then 1 else 0), (env[50]! % 18446744073709551616), (if (env[69]! != 0) then 1 else 0), (env[68]! % 18446744073709551616)]) },
]
def DecodeCL_summaries : List (String × Summary) :=
  DecodeCL_actionBodies.map fun b => (b.name, b.summary)
def DecodeCL_edgeComplete : Bool :=
  edgeCompleteBool DecodeCL_actionBodies DecodeCL_edges
theorem DecodeCL_edgeComplete_true : DecodeCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem DecodeCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (DecodeCL_actionBodies.map ActionBody.toAction) DecodeCL_edges o₁)
    (h₂ : isLinearExtension (DecodeCL_actionBodies.map ActionBody.toAction) DecodeCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match DecodeCL_commitBody.toAction.run s with | .ok s' => execSchedule (DecodeCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match DecodeCL_commitBody.toAction.run s with | .ok s' => execSchedule (DecodeCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant DecodeCL_commitBody DecodeCL_actionBodies DecodeCL_edges DecodeCL_edgeComplete_true h₁ h₂ s
def comp_DecodeCL : CorpusComp where
  name := "DecodeCL"
  init := DecodeCL_init
  step := DecodeCL_step
  stateNames := ["held.valid", "held.consumed", "held.payload.pc", "held.payload.instr.op.tag", "held.payload.instr.rd", "held.payload.instr.rs1", "held.payload.instr.rs2", "held.payload.instr.imm", "held.payload.instr.target", "held.payload.fresh", "held.payload.latency", "forwarded", "forwarded_next.valid", "forwarded_next.value", "stall_cycles", "stall_cycles_next.valid", "stall_cycles_next.value"]
  inputNames := ["deq_in_site0_ok", "deq_in_site0_ret.pc", "deq_in_site0_ret.instr.op.tag", "deq_in_site0_ret.instr.rd", "deq_in_site0_ret.instr.rs1", "deq_in_site0_ret.instr.rs2", "deq_in_site0_ret.instr.imm", "deq_in_site0_ret.instr.target", "deq_in_site0_ret.fresh", "send_site0_ok"]
  outputNames := []
  obligationNames := ["overflow", "slot-lifecycle"]
  leaves := DecodeCL_leaves
  summaries := DecodeCL_summaries
  actions := DecodeCL_actions
  edges := DecodeCL_edges
  order := DecodeCL_order
  commitBody := DecodeCL_commitBody
  actionBodies := DecodeCL_actionBodies
  extSize := 27
  scheduleTabled := none

end RatchetFormalLean.Corpus
