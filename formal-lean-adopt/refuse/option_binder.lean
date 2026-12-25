-- expect-refusal: binder `x` of non-leaf type `Option`
import Adopt.Fragment
theorem option_goal (x : Option Nat) (h : x.isSome = true) : x.isSome = true := h
#adopt_check option_goal
