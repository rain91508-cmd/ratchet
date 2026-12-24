(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const y (_ BitVec 64))
(assert (not (= y (_ bv0 64))))
(assert (not (and (= x (_ bv9223372036854775808 64)) (= y (_ bv18446744073709551615 64)))))
; obligation sdiv-no-overflow for RatchetFormalLean.Xlate.Goals.bv_sdiv_guard: UNSAT = guard holds under hypotheses
(assert (not (not (and (= x (_ bv9223372036854775808 64)) (= y (_ bv18446744073709551615 64))))))
(check-sat)
(get-model)
