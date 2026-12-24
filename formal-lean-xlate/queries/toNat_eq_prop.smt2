(set-logic QF_AUFBVLIA)
(declare-const x (_ BitVec 8))
(declare-const n Int)
(assert (>= n 0))
; lean+smt query for RatchetFormalLean.Xlate.Goals.toNat_eq_prop: assert negation, UNSAT = goal holds
(define-fun lean_goal () Bool (= (+ (ite (= ((_ extract 0 0) x) (_ bv1 1)) 1 0) (ite (= ((_ extract 1 1) x) (_ bv1 1)) 2 0) (ite (= ((_ extract 2 2) x) (_ bv1 1)) 4 0) (ite (= ((_ extract 3 3) x) (_ bv1 1)) 8 0) (ite (= ((_ extract 4 4) x) (_ bv1 1)) 16 0) (ite (= ((_ extract 5 5) x) (_ bv1 1)) 32 0) (ite (= ((_ extract 6 6) x) (_ bv1 1)) 64 0) (ite (= ((_ extract 7 7) x) (_ bv1 1)) 128 0)) n))
(assert (not lean_goal))
(check-sat)
(get-model)
