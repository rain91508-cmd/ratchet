import Smt
import RatchetFormalLean.BypassQueue
open RatchetFormalLean.BypassQueue
-- queueRoom arithmetic conjunct of enq_vc, leaves abstracted: discharges.
theorem g2a (count cap : Nat) (h : queueHasRoom count cap) :
    1 ≤ queueRoom count cap := by
  unfold queueHasRoom queueRoom at *
  smt [h]
#print axioms g2a
