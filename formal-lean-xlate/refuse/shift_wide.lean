-- expect-refusal: symbolic Nat shift amount on BitVec 256 exceeds width cap 128
import Xlate.Translate
theorem shift_wide_goal (x : BitVec 256) (n : Nat) : x <<< n = x <<< n := rfl
#smt_query "queries/refuse_shift_wide" shift_wide_goal
