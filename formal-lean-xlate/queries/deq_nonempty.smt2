(set-logic QF_LIA)
(declare-const count Int)
(define-fun spec__queueNonempty__f30654770c12862d ((specparam_queueNonempty_0 Int)) Bool (< 0 specparam_queueNonempty_0))
(assert (>= count 0))
; lean+smt query for RatchetFormalLean.Xlate.Goals.deq_nonempty: assert negation, UNSAT = goal holds
(define-fun lean_goal () Bool (=> (spec__queueNonempty__f30654770c12862d count) (< (ite (>= count 1) (- count 1) 0) count)))
(assert (not lean_goal))
(check-sat)
(get-model)
