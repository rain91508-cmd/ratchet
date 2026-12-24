import Auto.Tactic
set_option auto.smt true
set_option auto.smt.trust true
set_option auto.smt.solver.name "z3"
theorem a1 (count cap : Nat) (h : count < cap) : 1 ≤ cap - count := by
  auto [h]
theorem a2 (x y : BitVec 8) : x + y = y + x := by
  auto
#print axioms a1
#print axioms a2
