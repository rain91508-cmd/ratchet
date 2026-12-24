-- expect-refusal: recursive spec definition `countdown`
import Xlate.Translate
def countdown : Nat → Nat
  | 0 => 0
  | n + 1 => countdown n
theorem recursive_goal (n : Nat) : countdown n ≤ n := by
  induction n with
  | zero => simp [countdown]
  | succ n ih => simp only [countdown]; omega
#smt_query "queries/refuse_recursive" recursive_goal
