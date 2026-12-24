(set-logic QF_AUFBVLIA)
(declare-const x (_ BitVec 8))
(declare-const y (_ BitVec 8))
; lean+smt query for RatchetFormalLean.Xlate.Goals.bv_toNat_inj: assert negation, UNSAT = goal holds
(define-fun lean_goal () Bool (=> (= (+ (ite (= ((_ extract 0 0) x) (_ bv1 1)) 1 0) (ite (= ((_ extract 1 1) x) (_ bv1 1)) 2 0) (ite (= ((_ extract 2 2) x) (_ bv1 1)) 4 0) (ite (= ((_ extract 3 3) x) (_ bv1 1)) 8 0) (ite (= ((_ extract 4 4) x) (_ bv1 1)) 16 0) (ite (= ((_ extract 5 5) x) (_ bv1 1)) 32 0) (ite (= ((_ extract 6 6) x) (_ bv1 1)) 64 0) (ite (= ((_ extract 7 7) x) (_ bv1 1)) 128 0)) (+ (ite (= ((_ extract 0 0) y) (_ bv1 1)) 1 0) (ite (= ((_ extract 1 1) y) (_ bv1 1)) 2 0) (ite (= ((_ extract 2 2) y) (_ bv1 1)) 4 0) (ite (= ((_ extract 3 3) y) (_ bv1 1)) 8 0) (ite (= ((_ extract 4 4) y) (_ bv1 1)) 16 0) (ite (= ((_ extract 5 5) y) (_ bv1 1)) 32 0) (ite (= ((_ extract 6 6) y) (_ bv1 1)) 64 0) (ite (= ((_ extract 7 7) y) (_ bv1 1)) 128 0))) (= x y)))
(assert (not lean_goal))
(check-sat)
(get-model)
