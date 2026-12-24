(set-logic QF_BV)
(declare-const c Bool)
(declare-const x (_ BitVec 32))
(declare-const y (_ BitVec 32))
; lean+smt query for RatchetFormalLean.Xlate.Goals.bv32_mux: assert negation, UNSAT = goal holds
(define-fun lean_goal () Bool (or (= (ite (= c true) x y) x) (= (ite (= c true) x y) y)))
(assert (not lean_goal))
(check-sat)
(get-model)
