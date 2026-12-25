(set-logic QF_LIA)
(declare-const idx Int)
(define-fun spec__indexInRange__a9d3fefd57ab731d ((specparam_indexInRange_0 Int) (specparam_indexInRange_1 Int)) Bool (< specparam_indexInRange_0 specparam_indexInRange_1))
(assert (>= idx 0))
; lean+smt query for arbiter_index: assert negation, UNSAT = goal holds
(define-fun lean_goal () Bool (=> (spec__indexInRange__a9d3fefd57ab731d idx 4) (<= (+ idx 1) 4)))
(assert (not lean_goal))
(check-sat)
(get-model)
