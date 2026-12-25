import Adopt.Conjuncts

/-! Axiom gate for lean-smt adoption: every adopted
conjunct must depend only on the allowlisted axioms
`{propext, Classical.choice, Quot.sound}` — in
particular no `sorryAx` and no `autoSMTSorry` (trusted
oracle mode is not adopted). `check.sh` fails on any
other axiom line. -/

open RatchetFormalLean.Adopt.Conjuncts

#print axioms enq_room
#print axioms deq_nonempty
#print axioms hist_step
#print axioms ccfifo_fifo_room
#print axioms ccfifo_batch
#print axioms arbiter_index
#print axioms arbiter_slot_free
#print axioms breadth_queue_deq_ready
#print axioms breadth_normal_enq_ready
#print axioms breadth_sink_room
