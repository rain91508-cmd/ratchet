(set-logic QF_AUFBVLIA)
(declare-const x (_ BitVec 8))
(declare-const n Int)
(assert (>= n 0))
; lean+smt query for RatchetFormalLean.Xlate.Goals.shift_nat_eq_zero_prop: assert negation, UNSAT = goal holds
(define-fun lean_goal () Bool (= (ite (= n 0) (bvshl x (_ bv0 8)) (ite (= n 1) (bvshl x (_ bv1 8)) (ite (= n 2) (bvshl x (_ bv2 8)) (ite (= n 3) (bvshl x (_ bv3 8)) (ite (= n 4) (bvshl x (_ bv4 8)) (ite (= n 5) (bvshl x (_ bv5 8)) (ite (= n 6) (bvshl x (_ bv6 8)) (ite (= n 7) (bvshl x (_ bv7 8)) (_ bv0 8))))))))) (_ bv0 8)))
(assert (not lean_goal))
(check-sat)
(get-model)
