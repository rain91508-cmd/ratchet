(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(declare-const n (_ BitVec 8))
; lean+smt query for RatchetFormalLean.Xlate.Goals.shift_bv_eq_zero_prop: assert negation, UNSAT = goal holds
(define-fun lean_goal () Bool (= (bvshl x n) (_ bv0 8)))
(assert (not lean_goal))
(check-sat)
(get-model)
