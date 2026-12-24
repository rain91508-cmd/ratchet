(set-logic QF_LIA)
(declare-const count Int)
(assert (>= count 0))
; lean+smt query for RatchetFormalLean.Xlate.Goals.bounded_exists: assert negation, UNSAT = goal holds
(define-fun lean_goal () Bool (=> (or (= 0 count) (= 1 count) (= 2 count) (= 3 count)) (< count 4)))
(assert (not lean_goal))
(check-sat)
(get-model)
