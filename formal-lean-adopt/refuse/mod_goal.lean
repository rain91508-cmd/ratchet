-- expect-refusal: modulo in goal
import Adopt.Fragment
theorem mod_goal (a n : Nat) (hn : 0 < n) : a % n < n := Nat.mod_lt a hn
#adopt_check mod_goal
