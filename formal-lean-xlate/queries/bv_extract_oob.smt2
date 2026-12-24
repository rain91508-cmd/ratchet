(set-logic QF_BV)
(declare-const x (_ BitVec 8))
; lean+smt query for RatchetFormalLean.Xlate.Goals.bv_extract_oob: assert negation, UNSAT = goal holds
(define-fun lean_goal () Bool (= (concat (_ bv0 4) ((_ extract 7 4) x)) ((_ zero_extend 4) ((_ extract 7 4) x))))
(assert (not lean_goal))
(check-sat)
(get-model)
