import Auto.Tactic
import RatchetFormalLean.BypassQueue
open RatchetFormalLean.BypassQueue
set_option auto.smt true
set_option auto.smt.trust true
set_option auto.smt.solver.name "z3"
example (n : Nat) (hn : 0 < n) (s : State) (inp : Input) (v : Nat)
    (hI : QueueInvariant n s) (henq : inp.enq = some v)
    (hR : queueHasRoom (commit n s).count n) :
    1 ≤ queueRoom (commit n s).count n := by
  auto [hR] u[queueHasRoom, queueRoom]
