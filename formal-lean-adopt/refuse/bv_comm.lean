-- expect-refusal: binder `x` of non-leaf type `BitVec`
import Adopt.Fragment
theorem bv_goal (x y : BitVec 8) : x + y = y + x := BitVec.add_comm x y
#adopt_check bv_goal
