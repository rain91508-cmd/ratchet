-- expect-refusal: binder `f` of non-leaf type `function type`
import Xlate.Translate
theorem function_goal (f : Nat → Nat) (n : Nat) : f n = f n := rfl
#smt_query "queries/refuse_function" function_goal
