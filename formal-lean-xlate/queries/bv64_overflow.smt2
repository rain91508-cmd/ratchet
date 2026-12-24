(set-logic QF_BV)
(declare-const x (_ BitVec 64))
; lean+smt query for RatchetFormalLean.Xlate.Goals.bv64_overflow: assert negation, UNSAT = goal holds
(define-fun lean_goal () Bool (=> (= (bvult x (_ bv100 64)) true) (= (bvult (bvadd x (_ bv1 64)) (_ bv101 64)) true)))
(assert (not lean_goal))
(check-sat)
(get-model)
