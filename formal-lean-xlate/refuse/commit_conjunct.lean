-- expect-refusal: binder `s` of non-leaf type `RatchetFormalLean.BypassQueue.State`
import Xlate.Translate
import RatchetFormalLean.BypassQueue
open RatchetFormalLean.BypassQueue
theorem commit_conjunct (n : Nat) (s : State)
    (h : queueHasRoom (commit n s).count n) :
    1 ≤ queueRoom (commit n s).count n := by
  unfold queueHasRoom queueRoom at *
  omega
#smt_query "queries/refuse_commit_conjunct" commit_conjunct
