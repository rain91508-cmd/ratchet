import Smt
theorem h1 {x y : BitVec 8} : ¬(x = 11#8 ∧ y = 11#8 ∧ x + y = 15#8) := by smt
theorem h2 (x y : BitVec 4) : (x.smtUDiv y).ule x ∨ y = 0#4 := by smt
theorem h4 (x : BitVec 64) (h : x.ult 100) : (x + 1).ult 101 := by smt [h]
#print axioms h1
#print axioms h2
#print axioms h4
