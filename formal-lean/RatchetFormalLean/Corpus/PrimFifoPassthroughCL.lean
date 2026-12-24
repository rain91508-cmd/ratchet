import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## PrimFifoPassthroughCL: state=4 inputs=9 step=10 schedule=["testbench(PrimFifoPassthroughCL.depth)", "testbench(PrimFifoPassthroughCL.enq)", "testbench(PrimFifoPassthroughCL.deq)", "testbench(PrimFifoPassthroughCL.err)", "testbench(PrimFifoPassthroughCL.full)", "testbench(PrimFifoPassthroughCL.peek)", "testbench(PrimFifoPassthroughCL.rvalid)", "testbench(PrimFifoPassthroughCL.wready)"] -/
def PrimFifoPassthroughCL_leaves : List Leaf := [
  ⟨0, "push_batch.len", .pendingBatch, none⟩,
  ⟨1, "push_batch.entry[0]", .pendingBatch, none⟩,
  ⟨2, "pop_req.valid", .pendingSlot, none⟩,
  ⟨3, "pop_req.consumed", .pendingSlot, none⟩,
]
def PrimFifoPassthroughCL_actions : List String := ["testbench(PrimFifoPassthroughCL.enq)", "testbench(PrimFifoPassthroughCL.deq)", "testbench(PrimFifoPassthroughCL.peek)", "testbench(PrimFifoPassthroughCL.wready)", "testbench(PrimFifoPassthroughCL.rvalid)", "testbench(PrimFifoPassthroughCL.full)", "testbench(PrimFifoPassthroughCL.depth)", "testbench(PrimFifoPassthroughCL.err)"]
def PrimFifoPassthroughCL_edges : List Edge := [(0, 1), (0, 2), (0, 4)]
def PrimFifoPassthroughCL_order : List Nat := [6, 0, 1, 7, 5, 2, 4, 3]
def PrimFifoPassthroughCL_init : List Nat := [(Int.emod 0 340282366920938463463374607431768211456).toNat, 0, (if false then 1 else 0), (if false then 1 else 0)]
private def PrimFifoPassthroughCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def PrimFifoPassthroughCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x13 := (if (env[2]! != 0) then true else (env[3]! != 0))
  let x14 := 0
  let x15 := (env[1]! % 256)
  let x16 := (if x13 then false else (env[2]! != 0))
  let x17 := (if x13 then false else x13)
  let x18 := (env[6]! % 256)
  let x19 := (if ((env[5]! != 0) && (x14 == 0)) then x18 else (env[1]! % 256))
  let x20 := (if (env[5]! != 0) then (x14 + 1) else x14)
  let x21 := (if (env[7]! != 0) then true else x16)
  let x22 := (if (env[7]! != 0) then false else x17)
  env |>.push (if x13 then 1 else 0) |>.push (Int.emod x14 340282366920938463463374607431768211456).toNat |>.push x15 |>.push (if x16 then 1 else 0) |>.push (if x17 then 1 else 0) |>.push x18 |>.push x19 |>.push (Int.emod x20 340282366920938463463374607431768211456).toNat |>.push (if x21 then 1 else 0) |>.push (if x22 then 1 else 0)
def PrimFifoPassthroughCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := PrimFifoPassthroughCL_cse env
  let env := PrimFifoPassthroughCL_chunk0 env cseEnv
  let cse0 := (if (0 == 64) then 64 else 65)
  let cse1 := (if (0 == 63) then 63 else cse0)
  let cse2 := (if (0 == 62) then 62 else cse1)
  let cse3 := (if (0 == 61) then 61 else cse2)
  let cse4 := (if (0 == 60) then 60 else cse3)
  let cse5 := (if (0 == 59) then 59 else cse4)
  let cse6 := (if (0 == 58) then 58 else cse5)
  let cse7 := (if (0 == 57) then 57 else cse6)
  let cse8 := (if (0 == 56) then 56 else cse7)
  let cse9 := (if (0 == 55) then 55 else cse8)
  let cse10 := (if (0 == 54) then 54 else cse9)
  let cse11 := (if (0 == 53) then 53 else cse10)
  let cse12 := (if (0 == 52) then 52 else cse11)
  let cse13 := (if (0 == 51) then 51 else cse12)
  let cse14 := (if (0 == 50) then 50 else cse13)
  let cse15 := (if (0 == 49) then 49 else cse14)
  let cse16 := (if (0 == 48) then 48 else cse15)
  let cse17 := (if (0 == 47) then 47 else cse16)
  let cse18 := (if (0 == 46) then 46 else cse17)
  let cse19 := (if (0 == 45) then 45 else cse18)
  let cse20 := (if (0 == 44) then 44 else cse19)
  let cse21 := (if (0 == 43) then 43 else cse20)
  let cse22 := (if (0 == 42) then 42 else cse21)
  let cse23 := (if (0 == 41) then 41 else cse22)
  let cse24 := (if (0 == 40) then 40 else cse23)
  let cse25 := (if (0 == 39) then 39 else cse24)
  let cse26 := (if (0 == 38) then 38 else cse25)
  let cse27 := (if (0 == 37) then 37 else cse26)
  let cse28 := (if (0 == 36) then 36 else cse27)
  let cse29 := (if (0 == 35) then 35 else cse28)
  let cse30 := (if (0 == 34) then 34 else cse29)
  let cse31 := (if (0 == 33) then 33 else cse30)
  let cse32 := (if (0 == 32) then 32 else cse31)
  let cse33 := (if (0 == 31) then 31 else cse32)
  let cse34 := (if (0 == 30) then 30 else cse33)
  let cse35 := (if (0 == 29) then 29 else cse34)
  let cse36 := (if (0 == 28) then 28 else cse35)
  let cse37 := (if (0 == 27) then 27 else cse36)
  let cse38 := (if (0 == 26) then 26 else cse37)
  let cse39 := (if (0 == 25) then 25 else cse38)
  let cse40 := (if (0 == 24) then 24 else cse39)
  let cse41 := (if (0 == 23) then 23 else cse40)
  let cse42 := (if (0 == 22) then 22 else cse41)
  let cse43 := (if (0 == 21) then 21 else cse42)
  let cse44 := (if (0 == 20) then 20 else cse43)
  let cse45 := (if (0 == 19) then 19 else cse44)
  let cse46 := (if (0 == 18) then 18 else cse45)
  let cse47 := (if (0 == 17) then 17 else cse46)
  let cse48 := (if (0 == 16) then 16 else cse47)
  let cse49 := (if (0 == 15) then 15 else cse48)
  let cse50 := (if (0 == 14) then 14 else cse49)
  let cse51 := (if (0 == 13) then 13 else cse50)
  let cse52 := (if (0 == 12) then 12 else cse51)
  let cse53 := (if (0 == 11) then 11 else cse52)
  let cse54 := (if (0 == 10) then 10 else cse53)
  let cse55 := (if (0 == 9) then 9 else cse54)
  let cse56 := (if (0 == 8) then 8 else cse55)
  let cse57 := (if (0 == 7) then 7 else cse56)
  let cse58 := (if (0 == 6) then 6 else cse57)
  let cse59 := (if (0 == 5) then 5 else cse58)
  let cse60 := (if (0 == 4) then 4 else cse59)
  let cse61 := (if (0 == 3) then 3 else cse60)
  let cse62 := (if (0 == 2) then 2 else cse61)
  let cse63 := (if (0 == 1) then 1 else cse62)
  let cse64 := (if (0 == 0) then 0 else cse63)
  let cse65 := (cse64 >= (toSigned128 env[20]!))
  ([(Int.emod (toSigned128 env[20]!) 340282366920938463463374607431768211456).toNat, (env[19]! % 256), (if (env[21]! != 0) then 1 else 0), (if (env[22]! != 0) then 1 else 0)], [(if (env[4]! != 0) then ((0 / 1) % 4294967296) else 0), (if (env[7]! != 0) then (env[19]! % 256) else 0), (if (if (env[8]! != 0) then false else false) then 1 else 0), (if (if (env[9]! != 0) then true else false) then 1 else 0), (if (env[10]! != 0) then (env[19]! % 256) else 0), (if (if (env[11]! != 0) then (!((toSigned128 env[20]!) == 0)) else false) then 1 else 0), (if (if (env[12]! != 0) then true else false) then 1 else 0)], [(if ((env[5]! != 0) && ((toSigned128 env[14]!) >= 1)) then 1 else 0), (if (((env[7]! != 0) && cse65) || ((env[10]! != 0) && cse65)) then 1 else 0), (if (((env[2]! != 0) && (env[3]! != 0)) || ((env[7]! != 0) && (env[16]! != 0) && (!(env[17]! != 0)))) then 1 else 0)], (((!(env[5]! != 0)) || (((toSigned128 env[14]!) + 1) <= 1)) && ((!(env[7]! != 0)) || ((!((toSigned128 env[20]!) == 0)) && ((!(env[16]! != 0)) || (env[17]! != 0)))) && ((!(env[10]! != 0)) || (!((toSigned128 env[20]!) == 0)))))
def PrimFifoPassthroughCL_commitBody : ActionBody where
  name := "PrimFifoPassthroughCL.commit"
  reads := [2, 3]
  writes := [0, 2, 3]
  runReads := (fun reads =>
    let x13 := (if (reads[0]! != 0) then true else (reads[1]! != 0))
    let x14 := 0
    let x16 := (if x13 then false else (reads[0]! != 0))
    let x17 := (if x13 then false else x13)
    [(Int.emod x14 340282366920938463463374607431768211456).toNat, (if x16 then 1 else 0), (if x17 then 1 else 0)])
def PrimFifoPassthroughCL_actionBodies : List ActionBody := [
  { name := "testbench(PrimFifoPassthroughCL.enq)",
    reads := [0, 1, 5, 6],
    writes := [0, 1],
    runReads := (fun reads =>
    let x18 := (reads[3]! % 256)
    let x19 := (if ((reads[2]! != 0) && ((toSigned128 reads[0]!) == 0)) then x18 else (reads[1]! % 256))
    let x20 := (if (reads[2]! != 0) then ((toSigned128 reads[0]!) + 1) else (toSigned128 reads[0]!))
    [(Int.emod x20 340282366920938463463374607431768211456).toNat, x19]) },
  { name := "testbench(PrimFifoPassthroughCL.deq)",
    reads := [1, 2, 3, 7],
    writes := [2, 3, 14],
    runReads := (fun reads =>
    let x21 := (if (reads[3]! != 0) then true else (reads[1]! != 0))
    let x22 := (if (reads[3]! != 0) then false else (reads[2]! != 0))
    [(if x21 then 1 else 0), (if x22 then 1 else 0), (if (reads[3]! != 0) then (reads[0]! % 256) else 0)]) },
  { name := "testbench(PrimFifoPassthroughCL.peek)",
    reads := [1, 10],
    writes := [17],
    runReads := (fun reads =>
    [(if (reads[1]! != 0) then (reads[0]! % 256) else 0)]) },
  { name := "testbench(PrimFifoPassthroughCL.wready)",
    reads := [12],
    writes := [19],
    runReads := (fun reads =>
    [(if (if (reads[0]! != 0) then true else false) then 1 else 0)]) },
  { name := "testbench(PrimFifoPassthroughCL.rvalid)",
    reads := [0, 11],
    writes := [18],
    runReads := (fun reads =>
    [(if (if (reads[1]! != 0) then (!((toSigned128 reads[0]!) == 0)) else false) then 1 else 0)]) },
  { name := "testbench(PrimFifoPassthroughCL.full)",
    reads := [9],
    writes := [16],
    runReads := (fun reads =>
    [(if (if (reads[0]! != 0) then true else false) then 1 else 0)]) },
  { name := "testbench(PrimFifoPassthroughCL.depth)",
    reads := [4],
    writes := [13],
    runReads := (fun reads =>
    [(if (reads[0]! != 0) then ((0 / 1) % 4294967296) else 0)]) },
  { name := "testbench(PrimFifoPassthroughCL.err)",
    reads := [8],
    writes := [15],
    runReads := (fun reads =>
    [(if (if (reads[0]! != 0) then false else false) then 1 else 0)]) },
]
def PrimFifoPassthroughCL_summaries : List (String × Summary) :=
  PrimFifoPassthroughCL_actionBodies.map fun b => (b.name, b.summary)
def PrimFifoPassthroughCL_edgeComplete : Bool :=
  edgeCompleteBool PrimFifoPassthroughCL_actionBodies PrimFifoPassthroughCL_edges
theorem PrimFifoPassthroughCL_edgeComplete_true : PrimFifoPassthroughCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem PrimFifoPassthroughCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (PrimFifoPassthroughCL_actionBodies.map ActionBody.toAction) PrimFifoPassthroughCL_edges o₁)
    (h₂ : isLinearExtension (PrimFifoPassthroughCL_actionBodies.map ActionBody.toAction) PrimFifoPassthroughCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match PrimFifoPassthroughCL_commitBody.toAction.run s with | .ok s' => execSchedule (PrimFifoPassthroughCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match PrimFifoPassthroughCL_commitBody.toAction.run s with | .ok s' => execSchedule (PrimFifoPassthroughCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant PrimFifoPassthroughCL_commitBody PrimFifoPassthroughCL_actionBodies PrimFifoPassthroughCL_edges PrimFifoPassthroughCL_edgeComplete_true h₁ h₂ s
def comp_PrimFifoPassthroughCL : CorpusComp where
  name := "PrimFifoPassthroughCL"
  init := PrimFifoPassthroughCL_init
  step := PrimFifoPassthroughCL_step
  stateNames := ["push_batch.len", "push_batch.entry[0]", "pop_req.valid", "pop_req.consumed"]
  inputNames := ["depth_called", "enq_called", "enq_arg0", "deq_called", "err_called", "full_called", "peek_called", "rvalid_called", "wready_called"]
  outputNames := ["depth_ret", "deq_ret", "err_ret", "full_ret", "peek_ret", "rvalid_ret", "wready_ret"]
  obligationNames := ["batch-full", "oob", "slot-lifecycle"]
  leaves := PrimFifoPassthroughCL_leaves
  summaries := PrimFifoPassthroughCL_summaries
  actions := PrimFifoPassthroughCL_actions
  edges := PrimFifoPassthroughCL_edges
  order := PrimFifoPassthroughCL_order
  commitBody := PrimFifoPassthroughCL_commitBody
  actionBodies := PrimFifoPassthroughCL_actionBodies
  extSize := 20
  scheduleTabled := none

end RatchetFormalLean.Corpus
