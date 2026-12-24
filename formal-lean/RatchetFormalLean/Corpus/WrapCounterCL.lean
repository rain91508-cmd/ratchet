import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl

/-! ## WrapCounterCL: state=5 inputs=4 step=32 schedule=["testbench(WrapCounterCL.step)", "testbench(WrapCounterCL.value)"] -/
def WrapCounterCL_leaves : List Leaf := [
  ⟨0, "value", .state, none⟩,
  ⟨1, "req.valid", .pendingSlot, none⟩,
  ⟨2, "req.consumed", .pendingSlot, none⟩,
  ⟨3, "req.payload.enable", .state, none⟩,
  ⟨4, "req.payload.reset", .state, none⟩,
]
def WrapCounterCL_summaries : List (String × Summary) := [
  ("step", { reads := [(2, .stateRead), (3, .stateRead), (4, .stateRead), (1, .stateRead), (0, .stateRead)], writes := [(2, .setWrite), (3, .setWrite), (4, .setWrite), (1, .setWrite), (0, .setWrite)] }),
  ("value", { reads := [(2, .stateRead), (3, .stateRead), (4, .stateRead), (1, .stateRead), (0, .stateRead)], writes := [(2, .setWrite), (3, .setWrite), (4, .setWrite), (1, .setWrite), (0, .setWrite)] }),
]
def WrapCounterCL_actions : List String := ["testbench(WrapCounterCL.step)", "testbench(WrapCounterCL.value)"]
def WrapCounterCL_edges : List Edge := []
def WrapCounterCL_order : List Nat := [0, 1]
def WrapCounterCL_init : List Nat := [0, (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0), (if false then 1 else 0)]
private def WrapCounterCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def WrapCounterCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x9 := (if (env[1]! != 0) then true else (env[2]! != 0))
  let x10 := (env[3]! != 0)
  let x11 := (env[4]! != 0)
  let x12 := ((((4 + 18446744073709551616 - 1) % 18446744073709551616) / 1) % 4294967296)
  let x13 := (if (4 <= 1) then 0 else x12)
  let x14 := x13
  let x15 := (env[0]! % 4294967296)
  let x16 := ((0 / 1) % 4294967296)
  let x17 := ((x14 / 1) % 4294967296)
  let x18 := ((1 / 1) % 4294967296)
  let x19 := false
  let x20 := x10
  let x21 := x11
  let x22 := ((env[1]! != 0) && (!((env[1]! != 0) && x21)) && (!x20) && (!((env[1]! != 0) && x21)))
  let x23 := (((env[1]! != 0) && x21) || x22)
  let x24 := (if (!x23) then (if (x15 == x17) then x16 else (if x19 then ((x15 + 4294967296 - x18) % 4294967296) else ((x15 + x18) % 4294967296))) else (if x22 then x15 else (if ((env[1]! != 0) && x21) then x16 else 0)))
  let x25 := (if (env[1]! != 0) then x24 else (env[0]! % 4294967296))
  let x26 := (if x9 then false else (env[1]! != 0))
  let x27 := (if x9 then false else x9)
  let x28 := (env[6]! != 0)
  let x29 := (env[7]! != 0)
  let x30 := (if (env[5]! != 0) then true else x26)
  let x31 := (if (env[5]! != 0) then false else x27)
  let x32 := (if (env[5]! != 0) then x28 else (env[3]! != 0))
  let x33 := (if (env[5]! != 0) then x29 else (env[4]! != 0))
  let x34 := x13
  let x35 := x25
  let x36 := ((0 / 1) % 4294967296)
  let x37 := ((x34 / 1) % 4294967296)
  let x38 := ((1 / 1) % 4294967296)
  let x39 := false
  let x40 := x28
  let x41 := x29
  let x42 := ((env[5]! != 0) && (!((env[5]! != 0) && x41)) && (!x40) && (!((env[5]! != 0) && x41)))
  let x43 := (((env[5]! != 0) && x41) || x42)
  let x44 := (if (!x43) then (if (x35 == x37) then true else (if x39 then false else false)) else (if x42 then false else (if ((env[5]! != 0) && x41) then false else false)))
  env |>.push (if x9 then 1 else 0) |>.push (if x10 then 1 else 0) |>.push (if x11 then 1 else 0) |>.push x12 |>.push x13 |>.push x14 |>.push x15 |>.push x16 |>.push x17 |>.push x18 |>.push (if x19 then 1 else 0) |>.push (if x20 then 1 else 0) |>.push (if x21 then 1 else 0) |>.push (if x22 then 1 else 0) |>.push (if x23 then 1 else 0) |>.push x24 |>.push x25 |>.push (if x26 then 1 else 0) |>.push (if x27 then 1 else 0) |>.push (if x28 then 1 else 0) |>.push (if x29 then 1 else 0) |>.push (if x30 then 1 else 0) |>.push (if x31 then 1 else 0) |>.push (if x32 then 1 else 0) |>.push (if x33 then 1 else 0) |>.push x34 |>.push x35 |>.push x36 |>.push x37 |>.push x38 |>.push (if x39 then 1 else 0) |>.push (if x40 then 1 else 0) |>.push (if x41 then 1 else 0) |>.push (if x42 then 1 else 0) |>.push (if x43 then 1 else 0) |>.push (if x44 then 1 else 0)
def WrapCounterCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := WrapCounterCL_cse env
  let env := WrapCounterCL_chunk0 env cseEnv
  ([(env[25]! % 4294967296), (if (env[30]! != 0) then 1 else 0), (if (env[31]! != 0) then 1 else 0), (if (env[32]! != 0) then 1 else 0), (if (env[33]! != 0) then 1 else 0)], [(if (if (env[5]! != 0) then (env[44]! != 0) else false) then 1 else 0), (if (env[8]! != 0) then (env[25]! % 4294967296) else 0)], [(if (((env[1]! != 0) && (!(env[23]! != 0)) && (!((env[15]! % 4294967296) == (env[17]! % 4294967296))) && (env[19]! != 0) && (!(env[23]! != 0)) && ((env[15]! % 4294967296) < (env[18]! % 4294967296))) || ((env[1]! != 0) && (!(env[23]! != 0)) && (!((env[15]! % 4294967296) == (env[17]! % 4294967296))) && (!(env[19]! != 0)) && (!(env[23]! != 0)) && ((((env[15]! % 4294967296) + (env[18]! % 4294967296)) % 4294967296) < (env[15]! % 4294967296))) || ((env[5]! != 0) && (!(env[43]! != 0)) && (!((env[35]! % 4294967296) == (env[37]! % 4294967296))) && (env[39]! != 0) && (!(env[43]! != 0)) && ((env[35]! % 4294967296) < (env[38]! % 4294967296))) || ((env[5]! != 0) && (!(env[43]! != 0)) && (!((env[35]! % 4294967296) == (env[37]! % 4294967296))) && (!(env[39]! != 0)) && (!(env[43]! != 0)) && ((((env[35]! % 4294967296) + (env[38]! % 4294967296)) % 4294967296) < (env[35]! % 4294967296)))) then 1 else 0), (if (((env[1]! != 0) && ((!(env[1]! != 0)) || (env[2]! != 0))) || ((env[5]! != 0) && (env[26]! != 0) && (!(env[27]! != 0)))) then 1 else 0)], (((!(env[5]! != 0)) || (!(env[26]! != 0)) || (env[27]! != 0))))
def comp_WrapCounterCL : CorpusComp where
  name := "WrapCounterCL"
  init := WrapCounterCL_init
  step := WrapCounterCL_step
  stateNames := ["value", "req.valid", "req.consumed", "req.payload.enable", "req.payload.reset"]
  inputNames := ["step_called", "step_arg0.enable", "step_arg0.reset", "value_called"]
  outputNames := ["step_ret", "value_ret"]
  obligationNames := ["overflow", "slot-lifecycle"]
  leaves := WrapCounterCL_leaves
  summaries := WrapCounterCL_summaries
  actions := WrapCounterCL_actions
  edges := WrapCounterCL_edges
  order := WrapCounterCL_order

end RatchetFormalLean.Corpus
