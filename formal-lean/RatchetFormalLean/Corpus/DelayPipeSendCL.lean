import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl

/-! ## DelayPipeSendCL: state=14 inputs=3 step=36 schedule=["DelayPipeSendCL.advance", "DelayPipeSendCL.forward", "testbench(DelayPipeSendCL.enq)"] -/
def DelayPipeSendCL_leaves : List Leaf := [
  ⟨0, "push_req.valid", .pendingSlot, none⟩,
  ⟨1, "push_req.consumed", .pendingSlot, none⟩,
  ⟨2, "push_req.payload", .state, none⟩,
  ⟨3, "slots[0].valid", .pendingSlot, none⟩,
  ⟨4, "slots[0].consumed", .pendingSlot, none⟩,
  ⟨5, "slots[0].payload", .state, none⟩,
  ⟨6, "slots[1].valid", .pendingSlot, none⟩,
  ⟨7, "slots[1].consumed", .pendingSlot, none⟩,
  ⟨8, "slots[1].payload", .state, none⟩,
  ⟨9, "slots[2].valid", .pendingSlot, none⟩,
  ⟨10, "slots[2].consumed", .pendingSlot, none⟩,
  ⟨11, "slots[2].payload", .state, none⟩,
  ⟨12, "taken.valid", .pendingSlot, none⟩,
  ⟨13, "taken.consumed", .pendingSlot, none⟩,
]
def DelayPipeSendCL_summaries : List (String × Summary) := [
  ("enq", { reads := [(1, .stateRead), (2, .stateRead), (0, .stateRead), (4, .stateRead), (5, .stateRead), (3, .stateRead), (7, .stateRead), (8, .stateRead), (6, .stateRead), (10, .stateRead), (11, .stateRead), (9, .stateRead), (13, .stateRead), (12, .stateRead)], writes := [(1, .setWrite), (2, .setWrite), (0, .setWrite), (4, .setWrite), (5, .setWrite), (3, .setWrite), (7, .setWrite), (8, .setWrite), (6, .setWrite), (10, .setWrite), (11, .setWrite), (9, .setWrite), (13, .setWrite), (12, .setWrite)] }),
]
def DelayPipeSendCL_actions : List String := ["testbench(DelayPipeSendCL.enq)", "DelayPipeSendCL.advance", "DelayPipeSendCL.forward"]
def DelayPipeSendCL_edges : List Edge := [(1, 0), (1, 2)]
def DelayPipeSendCL_order : List Nat := [1, 2, 0]
def DelayPipeSendCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0), 0, (if false then 1 else 0), (if false then 1 else 0)]
private def DelayPipeSendCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def DelayPipeSendCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x17 := (if (env[1]! != 0) then false else (env[0]! != 0))
  let x18 := (if (env[1]! != 0) then false else (env[1]! != 0))
  let x19 := (if (env[4]! != 0) then false else (env[3]! != 0))
  let x20 := (if (env[4]! != 0) then false else (env[4]! != 0))
  let x21 := (if (env[7]! != 0) then false else (env[6]! != 0))
  let x22 := (if (env[7]! != 0) then false else (env[7]! != 0))
  let x23 := (if (env[10]! != 0) then false else (env[9]! != 0))
  let x24 := (if (env[10]! != 0) then false else (env[10]! != 0))
  let x25 := (if (env[13]! != 0) then false else (env[12]! != 0))
  let x26 := (if (env[13]! != 0) then false else (env[13]! != 0))
  let x27 := (if x25 then true else x26)
  let x28 := (if x25 then true else x22)
  let x29 := ((2 + 18446744073709551616 - 1) % 18446744073709551616)
  let x30 := ((x29 + 18446744073709551616 - 1) % 18446744073709551616)
  let x31 := (((x30 + 1) % 18446744073709551616) == 1)
  let x32 := (((x30 + 1) % 18446744073709551616) == 0)
  let x33 := (if x31 then x21 else x23)
  let x34 := (if x32 then x19 else x33)
  let x35 := (!x34)
  let x36 := (if (x19 && x35) then true else x20)
  let x37 := (env[5]! % 18446744073709551616)
  let x38 := (x19 && x35 && x32)
  let x39 := (if x38 then true else x19)
  let x40 := (if x38 then false else x36)
  let x41 := (if x38 then x37 else (env[5]! % 18446744073709551616))
  let x42 := (x19 && x35 && x31)
  let x43 := (if x42 then true else x21)
  let x44 := (if x42 then false else x28)
  let x45 := (if x42 then x37 else (env[8]! % 18446744073709551616))
  let x46 := (((x30 + 1) % 18446744073709551616) == 2)
  let x47 := (x19 && x35 && x46)
  let x48 := (if x47 then true else x23)
  let x49 := (if x47 then false else x24)
  let x50 := (if x47 then x37 else (env[11]! % 18446744073709551616))
  let x51 := (if (x17 && (!x39)) then true else x18)
  let x52 := (if (x17 && (!x39)) then (env[2]! % 18446744073709551616) else x37)
  let x53 := (if (x17 && (!x39)) then true else x39)
  let x54 := (if (x17 && (!x39)) then false else x40)
  let x55 := (if (x17 && (!x39)) then x52 else x41)
  let x56 := (x43 && (!x25) && (env[14]! != 0))
  let x57 := (if x56 then true else x25)
  let x58 := (if x56 then false else x27)
  let x59 := (env[16]! % 18446744073709551616)
  let x60 := (if (env[15]! != 0) then true else x17)
  let x61 := (if (env[15]! != 0) then false else x51)
  let x62 := (if (env[15]! != 0) then x59 else (env[2]! % 18446744073709551616))
  env |>.push (if x17 then 1 else 0) |>.push (if x18 then 1 else 0) |>.push (if x19 then 1 else 0) |>.push (if x20 then 1 else 0) |>.push (if x21 then 1 else 0) |>.push (if x22 then 1 else 0) |>.push (if x23 then 1 else 0) |>.push (if x24 then 1 else 0) |>.push (if x25 then 1 else 0) |>.push (if x26 then 1 else 0) |>.push (if x27 then 1 else 0) |>.push (if x28 then 1 else 0) |>.push x29 |>.push x30 |>.push (if x31 then 1 else 0) |>.push (if x32 then 1 else 0) |>.push (if x33 then 1 else 0) |>.push (if x34 then 1 else 0) |>.push (if x35 then 1 else 0) |>.push (if x36 then 1 else 0) |>.push x37 |>.push (if x38 then 1 else 0) |>.push (if x39 then 1 else 0) |>.push (if x40 then 1 else 0) |>.push x41 |>.push (if x42 then 1 else 0) |>.push (if x43 then 1 else 0) |>.push (if x44 then 1 else 0) |>.push x45 |>.push (if x46 then 1 else 0) |>.push (if x47 then 1 else 0) |>.push (if x48 then 1 else 0) |>.push (if x49 then 1 else 0) |>.push x50 |>.push (if x51 then 1 else 0) |>.push x52 |>.push (if x53 then 1 else 0) |>.push (if x54 then 1 else 0) |>.push x55 |>.push (if x56 then 1 else 0) |>.push (if x57 then 1 else 0) |>.push (if x58 then 1 else 0) |>.push x59 |>.push (if x60 then 1 else 0) |>.push (if x61 then 1 else 0) |>.push x62
def DelayPipeSendCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := DelayPipeSendCL_cse env
  let env := DelayPipeSendCL_chunk0 env cseEnv
  let cse0 := ((((env[30]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[30]! % 18446744073709551616))
  let cse1 := ((((env[30]! % 18446744073709551616) + 1) % 18446744073709551616) == 1)
  let cse2 := ((((env[30]! % 18446744073709551616) + 1) % 18446744073709551616) == 0)
  let cse3 := ((((env[30]! % 18446744073709551616) + 1) % 18446744073709551616) >= 3)
  let cse4 := (if cse1 then (env[21]! != 0) else (env[23]! != 0))
  let cse5 := (if cse2 then (env[19]! != 0) else cse4)
  let cse6 := (!cse5)
  ([(if (env[60]! != 0) then 1 else 0), (if (env[61]! != 0) then 1 else 0), (env[62]! % 18446744073709551616), (if (env[53]! != 0) then 1 else 0), (if (env[54]! != 0) then 1 else 0), (env[55]! % 18446744073709551616), (if (env[43]! != 0) then 1 else 0), (if (env[44]! != 0) then 1 else 0), (env[45]! % 18446744073709551616), (if (env[48]! != 0) then 1 else 0), (if (env[49]! != 0) then 1 else 0), (env[50]! % 18446744073709551616), (if (env[57]! != 0) then 1 else 0), (if (env[58]! != 0) then 1 else 0)], [], [(if (((env[25]! != 0) && (1 >= 3)) || (0 >= 3) || ((env[19]! != 0) && cse3) || ((env[19]! != 0) && cse6 && (0 >= 3)) || ((env[19]! != 0) && cse6 && cse3) || ((env[17]! != 0) && (0 >= 3)) || ((env[17]! != 0) && (!(env[39]! != 0)) && (0 >= 3)) || (1 >= 3) || ((env[43]! != 0) && (!(env[25]! != 0)) && (1 >= 3))) then 1 else 0), (if (((env[29]! % 18446744073709551616) < 1) || ((env[19]! != 0) && cse0) || ((env[19]! != 0) && cse6 && cse0)) then 1 else 0), (if (((env[25]! != 0) && ((!(env[25]! != 0)) || (env[26]! != 0))) || ((env[25]! != 0) && ((!(env[21]! != 0)) || (env[22]! != 0))) || ((env[19]! != 0) && cse6 && ((!(env[19]! != 0)) || (env[20]! != 0))) || ((env[19]! != 0) && cse6 && cse5 && (!(if cse2 then (env[36]! != 0) else (if cse1 then (env[28]! != 0) else (env[24]! != 0))))) || ((env[17]! != 0) && (!(env[39]! != 0)) && ((!(env[17]! != 0)) || (env[18]! != 0))) || ((env[17]! != 0) && (!(env[39]! != 0)) && (env[39]! != 0) && (!(env[40]! != 0))) || ((env[43]! != 0) && (!(env[25]! != 0)) && (!(env[43]! != 0))) || ((env[43]! != 0) && (!(env[25]! != 0)) && (env[14]! != 0) && (env[25]! != 0) && (!(env[27]! != 0))) || ((env[15]! != 0) && (env[17]! != 0) && (!(env[51]! != 0)))) then 1 else 0)], (((!(env[15]! != 0)) || (!(env[17]! != 0)) || (env[51]! != 0))))
def comp_DelayPipeSendCL : CorpusComp where
  name := "DelayPipeSendCL"
  init := DelayPipeSendCL_init
  step := DelayPipeSendCL_step
  stateNames := ["push_req.valid", "push_req.consumed", "push_req.payload", "slots[0].valid", "slots[0].consumed", "slots[0].payload", "slots[1].valid", "slots[1].consumed", "slots[1].payload", "slots[2].valid", "slots[2].consumed", "slots[2].payload", "taken.valid", "taken.consumed"]
  inputNames := ["send_site0_ok", "enq_called", "enq_arg0"]
  outputNames := []
  obligationNames := ["oob", "overflow", "slot-lifecycle"]
  leaves := DelayPipeSendCL_leaves
  summaries := DelayPipeSendCL_summaries
  actions := DelayPipeSendCL_actions
  edges := DelayPipeSendCL_edges
  order := DelayPipeSendCL_order

end RatchetFormalLean.Corpus
