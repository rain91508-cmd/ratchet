(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(declare-const y (_ BitVec 8))
; lean+smt query for RatchetFormalLean.Xlate.Goals.bv8_add_comm: assert negation, UNSAT = goal holds
(define-fun lean_goal () Bool (= (bvadd x y) (bvadd y x)))
(assert (not lean_goal))
(check-sat)
(get-model)
