(set-logic QF_AUFBVLIA)
(declare-const x (_ BitVec 8))
(declare-const n Int)
(assert (>= n 0))
; lean+smt query for RatchetFormalLean.Xlate.Goals.bv_sshiftRight_ge: assert negation, UNSAT = goal holds
(define-fun lean_goal () Bool (=> (<= 8 n) (or (= (ite (= n 0) (bvashr x (_ bv0 8)) (ite (= n 1) (bvashr x (_ bv1 8)) (ite (= n 2) (bvashr x (_ bv2 8)) (ite (= n 3) (bvashr x (_ bv3 8)) (ite (= n 4) (bvashr x (_ bv4 8)) (ite (= n 5) (bvashr x (_ bv5 8)) (ite (= n 6) (bvashr x (_ bv6 8)) (ite (= n 7) (bvashr x (_ bv7 8)) (ite (bvslt x (_ bv0 8)) (_ bv255 8) (_ bv0 8)))))))))) (_ bv0 8)) (= (ite (= n 0) (bvashr x (_ bv0 8)) (ite (= n 1) (bvashr x (_ bv1 8)) (ite (= n 2) (bvashr x (_ bv2 8)) (ite (= n 3) (bvashr x (_ bv3 8)) (ite (= n 4) (bvashr x (_ bv4 8)) (ite (= n 5) (bvashr x (_ bv5 8)) (ite (= n 6) (bvashr x (_ bv6 8)) (ite (= n 7) (bvashr x (_ bv7 8)) (ite (bvslt x (_ bv0 8)) (_ bv255 8) (_ bv0 8)))))))))) (bvneg (_ bv1 8))))))
(assert (not lean_goal))
(check-sat)
(get-model)
