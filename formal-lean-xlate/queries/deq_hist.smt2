(set-logic QF_LIA)
(declare-const count Int)
(declare-const hist Int)
(assert (>= count 0))
; lean+smt query for RatchetFormalLean.Xlate.Goals.deq_hist: assert negation, UNSAT = goal holds
(define-fun lean_goal () Bool (=> (= hist (+ count 1)) (= (- hist 1) count)))
(assert (not lean_goal))
(check-sat)
(get-model)
