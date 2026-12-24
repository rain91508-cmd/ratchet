import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl

/-! ## PseudoLruCL: state=4 inputs=4 step=3999 schedule=["testbench(PseudoLruCL.access)", "testbench(PseudoLruCL.state_read)", "testbench(PseudoLruCL.way)"] -/
def PseudoLruCL_leaves : List Leaf := [
  ⟨0, "state", .state, none⟩,
  ⟨1, "req.valid", .pendingSlot, none⟩,
  ⟨2, "req.consumed", .pendingSlot, none⟩,
  ⟨3, "req.payload", .state, none⟩,
]
def PseudoLruCL_summaries : List (String × Summary) := [
  ("access", { reads := [(2, .stateRead), (3, .stateRead), (1, .stateRead), (0, .stateRead)], writes := [(2, .setWrite), (3, .setWrite), (1, .setWrite), (0, .setWrite)] }),
  ("state_read", { reads := [(2, .stateRead), (3, .stateRead), (1, .stateRead), (0, .stateRead)], writes := [(2, .setWrite), (3, .setWrite), (1, .setWrite), (0, .setWrite)] }),
  ("way", { reads := [(2, .stateRead), (3, .stateRead), (1, .stateRead), (0, .stateRead)], writes := [(2, .setWrite), (3, .setWrite), (1, .setWrite), (0, .setWrite)] }),
]
def PseudoLruCL_actions : List String := ["testbench(PseudoLruCL.access)", "testbench(PseudoLruCL.way)", "testbench(PseudoLruCL.state_read)"]
def PseudoLruCL_edges : List Edge := []
def PseudoLruCL_order : List Nat := [0, 2, 1]
def PseudoLruCL_init : List Nat := [0, (if false then 1 else 0), (if false then 1 else 0), 0]
private def bitAt (s i : Nat) : Nat := (s / 2 ^ i) % 2
private def setBit (s i : Nat) (v : Bool) : Nat :=
  if v then Nat.lor s (2 ^ i) else s - Nat.land s (2 ^ i)
private def plruWay4 (s : Nat) : Nat :=
  (if bitAt s 2 = 1 then 2 + bitAt s 1 else bitAt s 0)
private def plruNext4 (s touch : Nat) : Nat :=
  let t := touch % 4
  let r := setBit (s % 8) 2 (t < 2)
  if t < 2 then setBit r 0 (t % 2 = 0)
  else setBit r 1 ((t - 2) % 2 = 0)
def PseudoLruCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  match state, inputs with
  | [st, rv, _rc, rp], [ac, arg, src, wc] =>
    let committed := if rv != 0 then plruNext4 st rp else st
    ([committed, ac % 2, 0, if ac != 0 then arg else rp],
     [if src != 0 then committed else 0, if wc != 0 then plruWay4 committed else 0],
     [0, 0], true)
  | _, _ => ([], [], [], false)
def comp_PseudoLruCL : CorpusComp where
  name := "PseudoLruCL"
  init := PseudoLruCL_init
  step := PseudoLruCL_step
  stateNames := ["state", "req.valid", "req.consumed", "req.payload"]
  inputNames := ["access_called", "access_arg0", "state_read_called", "way_called"]
  outputNames := ["state_read_ret", "way_ret"]
  obligationNames := ["oob", "slot-lifecycle"]
  leaves := PseudoLruCL_leaves
  summaries := PseudoLruCL_summaries
  actions := PseudoLruCL_actions
  edges := PseudoLruCL_edges
  order := PseudoLruCL_order

end RatchetFormalLean.Corpus
