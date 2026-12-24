(set-logic QF_BV)
(declare-const x (_ BitVec 16))
; lean+smt query for RatchetFormalLean.Xlate.Goals.bv_concat_extract: assert negation, UNSAT = goal holds
(define-fun lean_goal () Bool (= (concat ((_ extract 15 8) x) ((_ extract 7 0) x)) x))
(assert (not lean_goal))
(check-sat)
(get-model)
