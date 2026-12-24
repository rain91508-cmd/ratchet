-- expect-refusal: unbounded quantifier over `i`
import Xlate.Translate
theorem unbounded_goal (count : Nat) (h : ∀ i, i ≤ count + i) : 0 ≤ count := by
  omega
#smt_query "queries/refuse_unbounded" unbounded_goal
