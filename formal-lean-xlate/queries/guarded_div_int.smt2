(set-logic QF_NIA)
(declare-const a Int)
(declare-const b Int)
; lean+smt query for RatchetFormalLean.Xlate.Goals.guarded_div_int: assert negation, UNSAT = goal holds
(define-fun lean_goal () Bool (=> (not (= b 0)) (<= 0 (ite (= b 0) a (mod a b)))))
(assert (not lean_goal))
(check-sat)
(get-model)
