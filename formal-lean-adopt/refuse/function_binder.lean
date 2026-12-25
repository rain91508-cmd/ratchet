-- expect-refusal: binder `f` of non-leaf type `function type`
import Adopt.Fragment
theorem fun_goal (f : Nat → Nat) (h : f 0 = 0) : f 0 = 0 := h
#adopt_check fun_goal
