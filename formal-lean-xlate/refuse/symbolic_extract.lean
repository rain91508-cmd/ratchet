-- expect-refusal: BitVec.extractLsb with symbolic hi bound
import Xlate.Translate
theorem symbolic_extract_goal (x : BitVec 16) (hi : Nat) :
    x.extractLsb hi 0 = x.extractLsb hi 0 := rfl
#smt_query "queries/refuse_symbolic_extract" symbolic_extract_goal
