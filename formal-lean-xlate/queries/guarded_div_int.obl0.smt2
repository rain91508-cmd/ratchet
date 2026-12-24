(set-logic QF_NIA)
(declare-const a Int)
(declare-const b Int)
(assert (not (= b 0)))
; obligation divisor-nonzero (mod) for RatchetFormalLean.Xlate.Goals.guarded_div_int: UNSAT = guard holds under hypotheses
(assert (not (not (= b 0))))
(check-sat)
(get-model)
