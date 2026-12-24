(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const y (_ BitVec 64))
; lean+smt query for RatchetFormalLean.Xlate.Goals.bv_sdiv_guard: assert negation, UNSAT = goal holds
(define-fun lean_goal () Bool (=> (and (not (= y (_ bv0 64))) (not (and (= x (_ bv9223372036854775808 64)) (= y (_ bv18446744073709551615 64))))) (= (ite (= y (_ bv0 64)) (_ bv0 64) (bvsdiv x y)) (ite (= y (_ bv0 64)) (_ bv0 64) (bvsdiv x y)))))
(assert (not lean_goal))
(check-sat)
(get-model)
