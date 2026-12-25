(set-logic QF_LIA)
(declare-const count Int)
(assert (>= count 0))
; lean+smt query for breadth_sink_room: assert negation, UNSAT = goal holds
(define-fun lean_goal () Bool (=> (< count 64) (<= (+ count 1) 64)))
(assert (not lean_goal))
(check-sat)
(get-model)
