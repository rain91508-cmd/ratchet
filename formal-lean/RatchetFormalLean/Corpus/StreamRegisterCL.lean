import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl

/-! ## StreamRegisterCL: state=3 inputs=4 step=7 schedule=["testbench(StreamRegisterCL.deq)", "testbench(StreamRegisterCL.peek)", "testbench(StreamRegisterCL.enq)"] -/
def StreamRegisterCL_leaves : List Leaf := [
  ⟨0, "out.valid", .pendingSlot, none⟩,
  ⟨1, "out.consumed", .pendingSlot, none⟩,
  ⟨2, "out.payload", .state, none⟩,
]
def StreamRegisterCL_summaries : List (String × Summary) := [
  ("deq", { reads := [(1, .stateRead), (2, .stateRead), (0, .stateRead)], writes := [(1, .setWrite), (2, .setWrite), (0, .setWrite)] }),
  ("peek", { reads := [(1, .stateRead), (2, .stateRead), (0, .stateRead)], writes := [(1, .setWrite), (2, .setWrite), (0, .setWrite)] }),
  ("enq", { reads := [(1, .stateRead), (2, .stateRead), (0, .stateRead)], writes := [(1, .setWrite), (2, .setWrite), (0, .setWrite)] }),
]
def StreamRegisterCL_actions : List String := ["testbench(StreamRegisterCL.enq)", "testbench(StreamRegisterCL.deq)", "testbench(StreamRegisterCL.peek)"]
def StreamRegisterCL_edges : List Edge := [(1, 0), (2, 0)]
def StreamRegisterCL_order : List Nat := [1, 2, 0]
def StreamRegisterCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0]
private def StreamRegisterCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def StreamRegisterCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x7 := (if (env[1]! != 0) then false else (env[0]! != 0))
  let x8 := (if (env[1]! != 0) then false else (env[1]! != 0))
  let x9 := (if (env[3]! != 0) then true else x8)
  let x10 := (env[6]! % 18446744073709551616)
  let x11 := (if (env[5]! != 0) then true else x7)
  let x12 := (if (env[5]! != 0) then false else x9)
  let x13 := (if (env[5]! != 0) then x10 else (env[2]! % 18446744073709551616))
  env |>.push (if x7 then 1 else 0) |>.push (if x8 then 1 else 0) |>.push (if x9 then 1 else 0) |>.push x10 |>.push (if x11 then 1 else 0) |>.push (if x12 then 1 else 0) |>.push x13
def StreamRegisterCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := StreamRegisterCL_cse env
  let env := StreamRegisterCL_chunk0 env cseEnv
  ([(if (env[11]! != 0) then 1 else 0), (if (env[12]! != 0) then 1 else 0), (env[13]! % 18446744073709551616)], [(if (env[3]! != 0) then (env[2]! % 18446744073709551616) else 0), (if (env[4]! != 0) then (env[2]! % 18446744073709551616) else 0)], [(if (((env[3]! != 0) && ((!(env[7]! != 0)) || (env[8]! != 0))) || ((env[4]! != 0) && (!(env[7]! != 0))) || ((env[5]! != 0) && (env[7]! != 0) && (!(env[9]! != 0)))) then 1 else 0)], (((!(env[3]! != 0)) || ((env[7]! != 0) && (!(env[8]! != 0)))) && ((!(env[4]! != 0)) || (env[7]! != 0)) && ((!(env[5]! != 0)) || (!(env[7]! != 0)) || (env[9]! != 0))))
def comp_StreamRegisterCL : CorpusComp where
  name := "StreamRegisterCL"
  init := StreamRegisterCL_init
  step := StreamRegisterCL_step
  stateNames := ["out.valid", "out.consumed", "out.payload"]
  inputNames := ["deq_called", "peek_called", "enq_called", "enq_arg0"]
  outputNames := ["deq_ret", "peek_ret"]
  obligationNames := ["slot-lifecycle"]
  leaves := StreamRegisterCL_leaves
  summaries := StreamRegisterCL_summaries
  actions := StreamRegisterCL_actions
  edges := StreamRegisterCL_edges
  order := StreamRegisterCL_order

end RatchetFormalLean.Corpus
