(set-logic QF_BV)
(declare-const valid Bool)
(declare-const consumed Bool)
(define-fun spec__slotFree__c7d1bd852982fbe0 ((specparam_slotFree_0 Bool) (specparam_slotFree_1 Bool)) Bool (or (not (= specparam_slotFree_0 true)) (= specparam_slotFree_1 true)))
; lean+smt query for arbiter_slot_free: assert negation, UNSAT = goal holds
(define-fun lean_goal () Bool (=> (spec__slotFree__c7d1bd852982fbe0 valid consumed) (= (or (not valid) consumed) true)))
(assert (not lean_goal))
(check-sat)
(get-model)
