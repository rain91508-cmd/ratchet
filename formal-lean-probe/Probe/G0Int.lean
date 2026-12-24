import Smt
theorem g0a (count cap : Nat) (h : count < cap) : 1 ≤ cap - count := by
  smt [h]
theorem g0b (count : Nat) (hist : Int) (h : hist = (count : Int) + 1) :
    hist - 1 = (count : Int) := by
  smt [h]
theorem g0c (a b : Int) (h : a < b) : a + 1 ≤ b := by
  smt [h]
#print axioms g0a
#print axioms g0b
#print axioms g0c
