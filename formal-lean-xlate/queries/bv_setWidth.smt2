(set-logic QF_BV)
(declare-const x (_ BitVec 8))
; lean+smt query for RatchetFormalLean.Xlate.Goals.bv_setWidth: assert negation, UNSAT = goal holds
(define-fun lean_goal () Bool (and (= ((_ extract 3 0) x) ((_ extract 3 0) x)) (= ((_ zero_extend 8) x) ((_ zero_extend 8) x))))
(assert (not lean_goal))
(check-sat)
(get-model)
