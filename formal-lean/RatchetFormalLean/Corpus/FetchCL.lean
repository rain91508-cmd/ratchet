import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## FetchCL: state=18 inputs=3 step=48 schedule=["testbench(FetchCL.redirect)", "FetchCL.up_fetch"] -/
def FetchCL_leaves : List Leaf := [
  ⟨0, "pc", .state, none⟩,
  ⟨1, "pc_next.valid", .pendingSlot, none⟩,
  ⟨2, "pc_next.value", .next, none⟩,
  ⟨3, "halted", .state, none⟩,
  ⟨4, "halted_next.valid", .pendingSlot, none⟩,
  ⟨5, "halted_next.value", .next, none⟩,
  ⟨6, "need_fresh", .state, none⟩,
  ⟨7, "need_fresh_next.valid", .pendingSlot, none⟩,
  ⟨8, "need_fresh_next.value", .next, none⟩,
  ⟨9, "stall_cycles", .state, none⟩,
  ⟨10, "stall_cycles_next.valid", .pendingSlot, none⟩,
  ⟨11, "stall_cycles_next.value", .next, none⟩,
  ⟨12, "issued", .state, none⟩,
  ⟨13, "issued_next.valid", .pendingSlot, none⟩,
  ⟨14, "issued_next.value", .next, none⟩,
  ⟨15, "redir.valid", .pendingSlot, none⟩,
  ⟨16, "redir.consumed", .pendingSlot, none⟩,
  ⟨17, "redir.payload", .state, none⟩,
]
def FetchCL_actions : List String := ["testbench(FetchCL.redirect)", "FetchCL.up_fetch"]
def FetchCL_edges : List Edge := [(0, 1)]
def FetchCL_order : List Nat := [0, 1]
def FetchCL_init : List Nat := [0, (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), 0, 0, (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0]
private def FetchCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def FetchCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x21 := (if (env[1]! != 0) then (env[2]! % 4294967296) else (env[0]! % 4294967296))
  let x22 := false
  let x23 := (if (env[4]! != 0) then (env[5]! != 0) else (env[3]! != 0))
  let x24 := false
  let x25 := (if (env[7]! != 0) then (env[8]! != 0) else (env[6]! != 0))
  let x26 := false
  let x27 := (if (env[10]! != 0) then (env[11]! % 18446744073709551616) else (env[9]! % 18446744073709551616))
  let x28 := false
  let x29 := (if (env[13]! != 0) then (env[14]! % 18446744073709551616) else (env[12]! % 18446744073709551616))
  let x30 := false
  let x31 := (if (env[16]! != 0) then false else (env[15]! != 0))
  let x32 := (if (env[16]! != 0) then false else (env[16]! != 0))
  let x33 := (env[19]! % 4294967296)
  let x34 := (if (env[18]! != 0) then true else x31)
  let x35 := (if (env[18]! != 0) then false else x32)
  let x36 := (if (env[18]! != 0) then x33 else (env[17]! % 4294967296))
  let x37 := (if x34 then true else x35)
  let x38 := x36
  let x39 := (if x34 then x38 else (env[2]! % 4294967296))
  let x40 := (if x34 then true else x22)
  let x41 := (if x34 then true else (env[8]! != 0))
  let x42 := (if x34 then true else x26)
  let x43 := ((!x34) && (!x23) && (x21 >= 16))
  let x44 := (if x43 then true else (env[5]! != 0))
  let x45 := (if x43 then true else x24)
  let x46 := (if (x21 == 0) then 0 else (if (x21 == 1) then 0 else (if (x21 == 2) then 0 else (if (x21 == 3) then 0 else (if (x21 == 4) then 0 else (if (x21 == 5) then 0 else (if (x21 == 6) then 0 else (if (x21 == 7) then 0 else (if (x21 == 8) then 0 else (if (x21 == 9) then 0 else (if (x21 == 10) then 0 else (if (x21 == 11) then 0 else (if (x21 == 12) then 0 else (if (x21 == 13) then 0 else (if (x21 == 14) then 0 else 0)))))))))))))))
  let x47 := (if (x21 == 0) then 6 else (if (x21 == 1) then 6 else (if (x21 == 2) then 6 else (if (x21 == 3) then 6 else (if (x21 == 4) then 6 else (if (x21 == 5) then 6 else (if (x21 == 6) then 6 else (if (x21 == 7) then 6 else (if (x21 == 8) then 6 else (if (x21 == 9) then 6 else (if (x21 == 10) then 6 else (if (x21 == 11) then 6 else (if (x21 == 12) then 6 else (if (x21 == 13) then 6 else (if (x21 == 14) then 6 else 6)))))))))))))))
  let x48 := (if (x21 == 14) then ((0 / 1) % 256) else ((0 / 1) % 256))
  let x49 := (if (x21 == 13) then ((0 / 1) % 256) else x48)
  let x50 := (if (x21 == 12) then ((0 / 1) % 256) else x49)
  let x51 := (if (x21 == 11) then ((0 / 1) % 256) else x50)
  let x52 := (if (x21 == 10) then ((0 / 1) % 256) else x51)
  let x53 := (if (x21 == 9) then ((0 / 1) % 256) else x52)
  let x54 := (if (x21 == 8) then ((0 / 1) % 256) else x53)
  let x55 := (if (x21 == 7) then ((0 / 1) % 256) else x54)
  let x56 := (if (x21 == 6) then ((0 / 1) % 256) else x55)
  let x57 := (if (x21 == 5) then ((0 / 1) % 256) else x56)
  let x58 := (if (x21 == 4) then ((0 / 1) % 256) else x57)
  let x59 := (if (x21 == 3) then ((0 / 1) % 256) else x58)
  let x60 := (if (x21 == 2) then ((0 / 1) % 256) else x59)
  let x61 := (if (x21 == 1) then ((0 / 1) % 256) else x60)
  let x62 := (if (x21 == 0) then ((0 / 1) % 256) else x61)
  let x63 := x62
  let x64 := x62
  let x65 := x62
  let x66 := (if (x21 == 0) then ((0 / 1) % 4294967296) else (if (x21 == 1) then ((0 / 1) % 4294967296) else (if (x21 == 2) then ((0 / 1) % 4294967296) else (if (x21 == 3) then ((0 / 1) % 4294967296) else (if (x21 == 4) then ((0 / 1) % 4294967296) else (if (x21 == 5) then ((0 / 1) % 4294967296) else (if (x21 == 6) then ((0 / 1) % 4294967296) else (if (x21 == 7) then ((0 / 1) % 4294967296) else (if (x21 == 8) then ((0 / 1) % 4294967296) else (if (x21 == 9) then ((0 / 1) % 4294967296) else (if (x21 == 10) then ((0 / 1) % 4294967296) else (if (x21 == 11) then ((0 / 1) % 4294967296) else (if (x21 == 12) then ((0 / 1) % 4294967296) else (if (x21 == 13) then ((0 / 1) % 4294967296) else (if (x21 == 14) then ((0 / 1) % 4294967296) else ((0 / 1) % 4294967296))))))))))))))))
  let x67 := x25
  let x68 := x46
  let x69 := x47
  let x70 := x63
  let x71 := x64
  let x72 := x65
  let x73 := x66
  let x74 := x21
  let x75 := (!(x21 >= 16))
  let x76 := ((!x34) && (!x23) && x75 && (env[20]! != 0))
  let x77 := (if x76 then ((x21 + 1) % 4294967296) else x39)
  let x78 := (if x76 then true else x40)
  let x79 := (if x76 then ((x29 + 1) % 18446744073709551616) else (env[14]! % 18446744073709551616))
  let x80 := (if x76 then true else x30)
  let x81 := ((!x34) && (!x23) && x75 && (env[20]! != 0) && x25)
  let x82 := (if x81 then false else x41)
  let x83 := (if x81 then true else x42)
  let x84 := ((!x34) && (!x23) && x75 && (env[20]! != 0) && (x47 == 6))
  env |>.push x21 |>.push (if x22 then 1 else 0) |>.push (if x23 then 1 else 0) |>.push (if x24 then 1 else 0) |>.push (if x25 then 1 else 0) |>.push (if x26 then 1 else 0) |>.push x27 |>.push (if x28 then 1 else 0) |>.push x29 |>.push (if x30 then 1 else 0) |>.push (if x31 then 1 else 0) |>.push (if x32 then 1 else 0) |>.push x33 |>.push (if x34 then 1 else 0) |>.push (if x35 then 1 else 0) |>.push x36 |>.push (if x37 then 1 else 0) |>.push x38 |>.push x39 |>.push (if x40 then 1 else 0) |>.push (if x41 then 1 else 0) |>.push (if x42 then 1 else 0) |>.push (if x43 then 1 else 0) |>.push (if x44 then 1 else 0) |>.push (if x45 then 1 else 0) |>.push x46 |>.push x47 |>.push x48 |>.push x49 |>.push x50 |>.push x51 |>.push x52 |>.push x53 |>.push x54 |>.push x55 |>.push x56 |>.push x57 |>.push x58 |>.push x59 |>.push x60 |>.push x61 |>.push x62 |>.push x63 |>.push x64 |>.push x65 |>.push x66 |>.push (if x67 then 1 else 0) |>.push x68 |>.push x69 |>.push x70 |>.push x71 |>.push x72 |>.push x73 |>.push x74 |>.push (if x75 then 1 else 0) |>.push (if x76 then 1 else 0) |>.push x77 |>.push (if x78 then 1 else 0) |>.push x79 |>.push (if x80 then 1 else 0) |>.push (if x81 then 1 else 0) |>.push (if x82 then 1 else 0) |>.push (if x83 then 1 else 0) |>.push (if x84 then 1 else 0)
private def FetchCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x85 := (if (env[84]! != 0) then true else (env[44]! != 0))
  let x86 := (if (env[84]! != 0) then true else (env[45]! != 0))
  let x87 := ((!(env[34]! != 0)) && (!(env[23]! != 0)) && (env[75]! != 0) && (!(env[20]! != 0)))
  let x88 := (if x87 then (((env[27]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[11]! % 18446744073709551616))
  let x89 := (if x87 then true else (env[28]! != 0))
  env |>.push (if x85 then 1 else 0) |>.push (if x86 then 1 else 0) |>.push (if x87 then 1 else 0) |>.push x88 |>.push (if x89 then 1 else 0)
def FetchCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := FetchCL_cse env
  let env := FetchCL_chunk0 env cseEnv
  let env := FetchCL_chunk1 env cseEnv
  let cse0 := (!((env[21]! % 4294967296) >= 16))
  ([(env[21]! % 4294967296), (if (env[78]! != 0) then 1 else 0), (env[77]! % 4294967296), (if (env[23]! != 0) then 1 else 0), (if (env[86]! != 0) then 1 else 0), (if (env[85]! != 0) then 1 else 0), (if (env[25]! != 0) then 1 else 0), (if (env[83]! != 0) then 1 else 0), (if (env[82]! != 0) then 1 else 0), (env[27]! % 18446744073709551616), (if (env[89]! != 0) then 1 else 0), (env[88]! % 18446744073709551616), (env[29]! % 18446744073709551616), (if (env[80]! != 0) then 1 else 0), (env[79]! % 18446744073709551616), (if (env[34]! != 0) then 1 else 0), (if (env[37]! != 0) then 1 else 0), (env[36]! % 4294967296)], [], [(if ((!(env[34]! != 0)) && (!(env[23]! != 0)) && cse0 && ((env[21]! % 4294967296) >= 16)) then 1 else 0), (if (((!(env[34]! != 0)) && (!(env[23]! != 0)) && cse0 && (env[20]! != 0) && ((((env[21]! % 4294967296) + 1) % 4294967296) < (env[21]! % 4294967296))) || ((!(env[34]! != 0)) && (!(env[23]! != 0)) && cse0 && (env[20]! != 0) && ((((env[29]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[29]! % 18446744073709551616))) || ((!(env[34]! != 0)) && (!(env[23]! != 0)) && cse0 && (!(env[20]! != 0)) && ((((env[27]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[27]! % 18446744073709551616)))) then 1 else 0), (if (((env[18]! != 0) && (env[31]! != 0) && (!(env[32]! != 0))) || ((env[34]! != 0) && ((!(env[34]! != 0)) || (env[35]! != 0)))) then 1 else 0)], (((!(env[18]! != 0)) || (!(env[31]! != 0)) || (env[32]! != 0))))
def FetchCL_commitBody : ActionBody where
  name := "FetchCL.commit"
  reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
  writes := [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16]
  runReads := (fun reads =>
    let x21 := (if (reads[1]! != 0) then (reads[2]! % 4294967296) else (reads[0]! % 4294967296))
    let x22 := false
    let x23 := (if (reads[4]! != 0) then (reads[5]! != 0) else (reads[3]! != 0))
    let x24 := false
    let x25 := (if (reads[7]! != 0) then (reads[8]! != 0) else (reads[6]! != 0))
    let x26 := false
    let x27 := (if (reads[10]! != 0) then (reads[11]! % 18446744073709551616) else (reads[9]! % 18446744073709551616))
    let x28 := false
    let x29 := (if (reads[13]! != 0) then (reads[14]! % 18446744073709551616) else (reads[12]! % 18446744073709551616))
    let x30 := false
    let x31 := (if (reads[16]! != 0) then false else (reads[15]! != 0))
    let x32 := (if (reads[16]! != 0) then false else (reads[16]! != 0))
    [x21, (if x22 then 1 else 0), (if x23 then 1 else 0), (if x24 then 1 else 0), (if x25 then 1 else 0), (if x26 then 1 else 0), x27, (if x28 then 1 else 0), x29, (if x30 then 1 else 0), (if x31 then 1 else 0), (if x32 then 1 else 0)])
def FetchCL_actionBodies : List ActionBody := [
  { name := "testbench(FetchCL.redirect)",
    reads := [15, 16, 17, 18, 19],
    writes := [15, 16, 17],
    runReads := (fun reads =>
    let x33 := (reads[4]! % 4294967296)
    let x34 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x35 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x36 := (if (reads[3]! != 0) then x33 else (reads[2]! % 4294967296))
    [(if x34 then 1 else 0), (if x35 then 1 else 0), x36]) },
  { name := "FetchCL.up_fetch",
    reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20],
    writes := [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16],
    runReads := (fun reads =>
    let x37 := (if (reads[15]! != 0) then true else (reads[16]! != 0))
    let x38 := (reads[17]! % 4294967296)
    let x39 := (if (reads[15]! != 0) then x38 else (reads[2]! % 4294967296))
    let x40 := (if (reads[15]! != 0) then true else (reads[1]! != 0))
    let x41 := (if (reads[15]! != 0) then true else (reads[8]! != 0))
    let x42 := (if (reads[15]! != 0) then true else (reads[7]! != 0))
    let x43 := ((!(reads[15]! != 0)) && (!(reads[3]! != 0)) && ((reads[0]! % 4294967296) >= 16))
    let x44 := (if x43 then true else (reads[5]! != 0))
    let x45 := (if x43 then true else (reads[4]! != 0))
    let x47 := (if ((reads[0]! % 4294967296) == 0) then 6 else (if ((reads[0]! % 4294967296) == 1) then 6 else (if ((reads[0]! % 4294967296) == 2) then 6 else (if ((reads[0]! % 4294967296) == 3) then 6 else (if ((reads[0]! % 4294967296) == 4) then 6 else (if ((reads[0]! % 4294967296) == 5) then 6 else (if ((reads[0]! % 4294967296) == 6) then 6 else (if ((reads[0]! % 4294967296) == 7) then 6 else (if ((reads[0]! % 4294967296) == 8) then 6 else (if ((reads[0]! % 4294967296) == 9) then 6 else (if ((reads[0]! % 4294967296) == 10) then 6 else (if ((reads[0]! % 4294967296) == 11) then 6 else (if ((reads[0]! % 4294967296) == 12) then 6 else (if ((reads[0]! % 4294967296) == 13) then 6 else (if ((reads[0]! % 4294967296) == 14) then 6 else 6)))))))))))))))
    let x48 := (!((reads[0]! % 4294967296) >= 16))
    let x49 := ((!(reads[15]! != 0)) && (!(reads[3]! != 0)) && x48 && (reads[18]! != 0))
    let x77 := (if x49 then (((reads[0]! % 4294967296) + 1) % 4294967296) else x39)
    let x78 := (if x49 then true else x40)
    let x79 := (if x49 then (((reads[12]! % 18446744073709551616) + 1) % 18446744073709551616) else (reads[14]! % 18446744073709551616))
    let x80 := (if x49 then true else (reads[13]! != 0))
    let x50 := ((!(reads[15]! != 0)) && (!(reads[3]! != 0)) && x48 && (reads[18]! != 0) && (reads[6]! != 0))
    let x82 := (if x50 then false else x41)
    let x83 := (if x50 then true else x42)
    let x51 := ((!(reads[15]! != 0)) && (!(reads[3]! != 0)) && x48 && (reads[18]! != 0) && (x47 == 6))
    let x85 := (if x51 then true else x44)
    let x86 := (if x51 then true else x45)
    let x52 := ((!(reads[15]! != 0)) && (!(reads[3]! != 0)) && x48 && (!(reads[18]! != 0)))
    let x88 := (if x52 then (((reads[9]! % 18446744073709551616) + 1) % 18446744073709551616) else (reads[11]! % 18446744073709551616))
    let x89 := (if x52 then true else (reads[10]! != 0))
    [(if x78 then 1 else 0), x77, (if x86 then 1 else 0), (if x85 then 1 else 0), (if x83 then 1 else 0), (if x82 then 1 else 0), (if x89 then 1 else 0), x88, (if x80 then 1 else 0), x79, (if x37 then 1 else 0)]) },
]
def FetchCL_summaries : List (String × Summary) :=
  FetchCL_actionBodies.map fun b => (b.name, b.summary)
def FetchCL_edgeComplete : Bool :=
  edgeCompleteBool FetchCL_actionBodies FetchCL_edges
theorem FetchCL_edgeComplete_true : FetchCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem FetchCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (FetchCL_actionBodies.map ActionBody.toAction) FetchCL_edges o₁)
    (h₂ : isLinearExtension (FetchCL_actionBodies.map ActionBody.toAction) FetchCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match FetchCL_commitBody.toAction.run s with | .ok s' => execSchedule (FetchCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match FetchCL_commitBody.toAction.run s with | .ok s' => execSchedule (FetchCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant FetchCL_commitBody FetchCL_actionBodies FetchCL_edges FetchCL_edgeComplete_true h₁ h₂ s
def comp_FetchCL : CorpusComp where
  name := "FetchCL"
  init := FetchCL_init
  step := FetchCL_step
  stateNames := ["pc", "pc_next.valid", "pc_next.value", "halted", "halted_next.valid", "halted_next.value", "need_fresh", "need_fresh_next.valid", "need_fresh_next.value", "stall_cycles", "stall_cycles_next.valid", "stall_cycles_next.value", "issued", "issued_next.valid", "issued_next.value", "redir.valid", "redir.consumed", "redir.payload"]
  inputNames := ["redirect_called", "redirect_arg0", "send_site0_ok"]
  outputNames := []
  obligationNames := ["oob", "overflow", "slot-lifecycle"]
  leaves := FetchCL_leaves
  summaries := FetchCL_summaries
  actions := FetchCL_actions
  edges := FetchCL_edges
  order := FetchCL_order
  commitBody := FetchCL_commitBody
  actionBodies := FetchCL_actionBodies
  extSize := 21
  scheduleTabled := none

end RatchetFormalLean.Corpus
