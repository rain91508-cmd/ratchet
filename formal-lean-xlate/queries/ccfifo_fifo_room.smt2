(set-logic QF_LIA)
(declare-const count Int)
(define-fun spec__fifoHasRoom__ba1f9334c4875ba5 ((specparam_fifoHasRoom_0 Int) (specparam_fifoHasRoom_1 Int)) Bool (< specparam_fifoHasRoom_0 specparam_fifoHasRoom_1))
(assert (>= count 0))
; lean+smt query for ccfifo_fifo_room: assert negation, UNSAT = goal holds
(define-fun lean_goal () Bool (=> (spec__fifoHasRoom__ba1f9334c4875ba5 count 4) (<= (+ count 1) 4)))
(assert (not lean_goal))
(check-sat)
(get-model)
