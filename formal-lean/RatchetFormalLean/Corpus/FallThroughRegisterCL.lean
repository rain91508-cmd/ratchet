import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl

/-! ## FallThroughRegisterCL: state=3 inputs=4 step=7 schedule=["testbench(FallThroughRegisterCL.enq)", "testbench(FallThroughRegisterCL.deq)", "testbench(FallThroughRegisterCL.peek)"] -/
def FallThroughRegisterCL_leaves : List Leaf := [
  ⟨0, "out.valid", .pendingSlot, none⟩,
  ⟨1, "out.consumed", .pendingSlot, none⟩,
  ⟨2, "out.payload", .state, none⟩,
]
def FallThroughRegisterCL_summaries : List (String × Summary) := [
  ("enq", { reads := [(1, .stateRead), (2, .stateRead), (0, .stateRead)], writes := [(1, .setWrite), (2, .setWrite), (0, .setWrite)] }),
  ("deq", { reads := [(1, .stateRead), (2, .stateRead), (0, .stateRead)], writes := [(1, .setWrite), (2, .setWrite), (0, .setWrite)] }),
  ("peek", { reads := [(1, .stateRead), (2, .stateRead), (0, .stateRead)], writes := [(1, .setWrite), (2, .setWrite), (0, .setWrite)] }),
]
def FallThroughRegisterCL_actions : List String := ["testbench(FallThroughRegisterCL.enq)", "testbench(FallThroughRegisterCL.deq)", "testbench(FallThroughRegisterCL.peek)"]
def FallThroughRegisterCL_edges : List Edge := [(0, 1), (0, 2)]
def FallThroughRegisterCL_order : List Nat := [0, 1, 2]
def FallThroughRegisterCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0]
private def FallThroughRegisterCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def FallThroughRegisterCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x7 := (if (env[1]! != 0) then false else (env[0]! != 0))
  let x8 := (if (env[1]! != 0) then false else (env[1]! != 0))
  let x9 := (env[4]! % 18446744073709551616)
  let x10 := (if (env[3]! != 0) then true else x7)
  let x11 := (if (env[3]! != 0) then false else x8)
  let x12 := (if (env[3]! != 0) then x9 else (env[2]! % 18446744073709551616))
  let x13 := (if (env[5]! != 0) then true else x11)
  env |>.push (if x7 then 1 else 0) |>.push (if x8 then 1 else 0) |>.push x9 |>.push (if x10 then 1 else 0) |>.push (if x11 then 1 else 0) |>.push x12 |>.push (if x13 then 1 else 0)
def FallThroughRegisterCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := FallThroughRegisterCL_cse env
  let env := FallThroughRegisterCL_chunk0 env cseEnv
  ([(if (env[10]! != 0) then 1 else 0), (if (env[13]! != 0) then 1 else 0), (env[12]! % 18446744073709551616)], [(if (env[5]! != 0) then (env[12]! % 18446744073709551616) else 0), (if (env[6]! != 0) then (env[12]! % 18446744073709551616) else 0)], [(if (((env[3]! != 0) && (env[7]! != 0) && (!(env[8]! != 0))) || ((env[5]! != 0) && ((!(env[10]! != 0)) || (env[11]! != 0))) || ((env[6]! != 0) && (!(env[10]! != 0)))) then 1 else 0)], (((!(env[3]! != 0)) || (!(env[7]! != 0)) || (env[8]! != 0)) && ((!(env[5]! != 0)) || ((env[10]! != 0) && (!(env[11]! != 0)))) && ((!(env[6]! != 0)) || (env[10]! != 0))))
def comp_FallThroughRegisterCL : CorpusComp where
  name := "FallThroughRegisterCL"
  init := FallThroughRegisterCL_init
  step := FallThroughRegisterCL_step
  stateNames := ["out.valid", "out.consumed", "out.payload"]
  inputNames := ["enq_called", "enq_arg0", "deq_called", "peek_called"]
  outputNames := ["deq_ret", "peek_ret"]
  obligationNames := ["slot-lifecycle"]
  leaves := FallThroughRegisterCL_leaves
  summaries := FallThroughRegisterCL_summaries
  actions := FallThroughRegisterCL_actions
  edges := FallThroughRegisterCL_edges
  order := FallThroughRegisterCL_order

end RatchetFormalLean.Corpus
