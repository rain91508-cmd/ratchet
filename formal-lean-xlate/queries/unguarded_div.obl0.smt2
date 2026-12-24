(set-logic QF_NIA)
(declare-const a Int)
(declare-const d Int)
(assert (>= a 0))
(assert (>= d 0))
; obligation divisor-nonzero (mod) for RatchetFormalLean.Xlate.Goals.unguarded_div: UNSAT = guard holds under hypotheses
(assert (not (not (= d 0))))
(check-sat)
(get-model)
