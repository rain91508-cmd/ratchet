-- expect-refusal: binder `s` of non-leaf type `RatchetFormalLean.BypassQueue.State`
import Xlate.Translate
import RatchetFormalLean.BypassQueue
#smt_query "queries/refuse_deq_vc" RatchetFormalLean.BypassQueue.deq_vc
