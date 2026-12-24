-- expect-refusal: binder `α` of non-leaf type `universe (Type/Sort)`
import Xlate.Translate
theorem dependent_goal (α : Type) (x : α) : x = x := rfl
#smt_query "queries/refuse_dependent" dependent_goal
