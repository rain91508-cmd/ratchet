-- expect-refusal: binder `x` of non-leaf type `Option`
import Xlate.Translate
theorem option_goal (x : Option Nat) (h : x.isSome = true) : x.isSome = true := h
#smt_query "queries/refuse_option" option_goal
