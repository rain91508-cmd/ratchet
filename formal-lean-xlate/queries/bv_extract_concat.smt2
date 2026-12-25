(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(declare-const y (_ BitVec 8))
; lean+smt query for RatchetFormalLean.Xlate.Goals.bv_extract_concat: assert negation, UNSAT = goal holds
(define-fun lean_goal () Bool (and (= ((_ extract 15 8) (concat x y)) x) (= ((_ extract 7 0) (concat x y)) y)))
(assert (not lean_goal))
(check-sat)
(get-model)
