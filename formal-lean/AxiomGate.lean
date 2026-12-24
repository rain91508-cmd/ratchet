-- Axiom gate: every Tier 3 verdict theorem lists its axioms.
-- check_axioms.sh parses this output and fails on any axiom
-- outside the allowlist (propext, Classical.choice, Quot.sound),
-- in particular sorryAx and custom axioms.
-- Add one #print axioms line per new verdict theorem.
import RatchetFormalLean

#print axioms RatchetFormalLean.BypassQueue.step_inv
#print axioms RatchetFormalLean.BypassQueue.reachable_init_inv
#print axioms RatchetFormalLean.BypassQueue.enq_vc
#print axioms RatchetFormalLean.BypassQueue.deq_vc
#print axioms RatchetFormalLean.Cl.Slot.set_ok_of_free
#print axioms RatchetFormalLean.Cl.execActions_append
#print axioms RatchetFormalLean.Cl.execActions_fault
#print axioms RatchetFormalLean.Cl.tryCall_not_ready
#print axioms RatchetFormalLean.GeneratedVc.BypassQueue.enq_vc_generated
#print axioms RatchetFormalLean.GeneratedVc.BypassQueue.deq_vc_generated
#print axioms RatchetFormalLean.GeneratedVcGate.queueHasRoomSpec_iff
#print axioms RatchetFormalLean.GeneratedVcGate.queueRoomSpec_eq
#print axioms RatchetFormalLean.GeneratedVcGate.queueNonemptySpec_iff
#print axioms RatchetFormalLean.GeneratedVcGate.enq_mutated_ensures_false
#print axioms RatchetFormalLean.GeneratedSpecSurface.BypassQueue.enq_queue_invariant_vc
#print axioms RatchetFormalLean.Schedule.swap_independent
#print axioms RatchetFormalLean.Schedule.linearExtension_invariant
#print axioms RatchetFormalLean.Schedule.linearExtension_observables
#print axioms RatchetFormalLean.Schedule.tick_order_invariant
#print axioms RatchetFormalLean.Schedule.ccFifo_edgeComplete
#print axioms RatchetFormalLean.Schedule.arbiter_edgeComplete
#print axioms RatchetFormalLean.Schedule.top_edgeComplete
#print axioms RatchetFormalLean.Schedule.dropped_edge_counterexample
#print axioms RatchetFormalLean.Proofs.ccfifo_enq_vc_generic
#print axioms RatchetFormalLean.Proofs.arbiter_recv_vc_generic
#print axioms RatchetFormalLean.Proofs.ccfifo_enq_mutated_ensures_false
#print axioms RatchetFormalLean.Proofs.arbiter_recv_mutated_ensures_false
#print axioms RatchetFormalLean.GeneratedVc.CcFifo.enq_vc_generated
#print axioms RatchetFormalLean.GeneratedVc.Arbiter.recv_vc_generated
#print axioms RatchetFormalLean.Top.step_deq_decomp
#print axioms RatchetFormalLean.Top.preSend_preserves
#print axioms RatchetFormalLean.Top.preSend_queueInvariant
#print axioms RatchetFormalLean.Proofs.top_send_vc_generic
#print axioms RatchetFormalLean.Proofs.top_send_mutated_ensures_false
#print axioms RatchetFormalLean.GeneratedVc.Top.send_vc_generated
#print axioms RatchetFormalLean.Elaboration.Cc.sound_all
#print axioms RatchetFormalLean.Elaboration.Cc.subSummary_all
#print axioms RatchetFormalLean.Elaboration.Cc.edgeComplete_derived
#print axioms RatchetFormalLean.Elaboration.Cc.invariant
#print axioms RatchetFormalLean.Elaboration.Arb.sound_all
#print axioms RatchetFormalLean.Elaboration.Arb.recv_subSummary
#print axioms RatchetFormalLean.Elaboration.Arb.arb_subSummary
#print axioms RatchetFormalLean.Elaboration.Arb.edgeComplete_four
#print axioms RatchetFormalLean.Elaboration.Arb.invariant_four
#print axioms RatchetFormalLean.Elaboration.TopElab.sound
#print axioms RatchetFormalLean.Elaboration.TopElab.subSummary_derived
#print axioms RatchetFormalLean.Elaboration.TopElab.edgeComplete_derived
#print axioms RatchetFormalLean.Elaboration.TopElab.invariant
