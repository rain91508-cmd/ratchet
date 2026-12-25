-- expect-refusal: BitVec.toNat on BitVec 256 exceeds width cap 128
import Xlate.Translate
theorem toNat_wide_goal (x : BitVec 256) : x.toNat < 2 ^ 256 := x.isLt
#smt_query "queries/refuse_toNat_wide" toNat_wide_goal
