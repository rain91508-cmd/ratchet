import RatchetFormalLean.Scanner

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace RatchetFormalLean.ScannerCorpus

open RatchetFormalLean.Scanner

/-! PrimFifoPassthroughCL: fields=2 methods=10 helpers=0 actions=8 edges=3 -/
def PrimFifoPassthroughCL_fields : List CensusField := [⟨"push_batch", .batch, none, none, (some 1)⟩, ⟨"pop_req", .pending, (some .bypass), none, none⟩]
def PrimFifoPassthroughCL_methods : List Method := [⟨"construct", .plain, none, false, none, false, .noneE, (.cons (.stmtExpr (.call (some "cl_new") .nil)) .nil)⟩, ⟨"enq", .callee, (some .bypass), false, none, true, .noneE, (.cons (.stmtExpr (.methodCall "push" (.field (.path "self" true) "push_batch") (.cons (.path "msg" true) .nil))) .nil)⟩, ⟨"deq", .callee, none, false, none, true, (.someE (.unary false (.methodCall "is_empty" (.field (.path "self" true) "push_batch") .nil))), (.cons (.stmtExpr (.methodCall "set" (.field (.path "self" true) "pop_req") (.cons (.tuple .nil) .nil))) (.cons (.stmtExpr (.index (.field (.path "self" true) "push_batch") (.litInt 0))) .nil))⟩, ⟨"peek", .callee, none, false, none, true, (.someE (.unary false (.methodCall "is_empty" (.field (.path "self" true) "push_batch") .nil))), (.cons (.stmtExpr (.index (.field (.path "self" true) "push_batch") (.litInt 0))) .nil)⟩, ⟨"wready", .callee, none, false, none, true, .noneE, (.cons (.stmtExpr .other) .nil)⟩, ⟨"rvalid", .callee, none, false, none, true, .noneE, (.cons (.stmtExpr (.unary false (.methodCall "is_empty" (.field (.path "self" true) "push_batch") .nil))) .nil)⟩, ⟨"full", .callee, none, false, none, true, .noneE, (.cons (.stmtExpr .other) .nil)⟩, ⟨"depth", .callee, none, false, none, true, .noneE, (.cons (.stmtExpr (.litInt 0)) .nil)⟩, ⟨"err", .callee, none, false, none, true, .noneE, (.cons (.stmtExpr .other) .nil)⟩, ⟨"up_state", .commit, none, false, none, true, .noneE, (.cons (.stmtLocal (.someE (.methodCall "try_consume" (.field (.path "self" true) "pop_req") .nil)) .noneE) (.cons (.stmtExpr (.forLoop (.methodCall "drain" (.field (.path "self" true) "push_batch") .nil) .nil)) .nil))⟩]
def PrimFifoPassthroughCL_helpers : List Helper := []
def PrimFifoPassthroughCL_binds : List (String × String) := []
def PrimFifoPassthroughCL_actions : List ActionInput := [⟨"enq", "testbench(PrimFifoPassthroughCL.enq)", .callee, none, 0⟩, ⟨"deq", "testbench(PrimFifoPassthroughCL.deq)", .callee, none, 0⟩, ⟨"peek", "testbench(PrimFifoPassthroughCL.peek)", .callee, none, 0⟩, ⟨"wready", "testbench(PrimFifoPassthroughCL.wready)", .callee, none, 0⟩, ⟨"rvalid", "testbench(PrimFifoPassthroughCL.rvalid)", .callee, none, 0⟩, ⟨"full", "testbench(PrimFifoPassthroughCL.full)", .callee, none, 0⟩, ⟨"depth", "testbench(PrimFifoPassthroughCL.depth)", .callee, none, 0⟩, ⟨"err", "testbench(PrimFifoPassthroughCL.err)", .callee, none, 0⟩]
def PrimFifoPassthroughCL_orderBefore : List (String × String) := []
def PrimFifoPassthroughCL_expected : Derivation := ⟨[⟨[⟨"push_batch", .whole, .set⟩], [], []⟩, ⟨[⟨"push_batch", .whole, .controlTest⟩, ⟨"pop_req", .whole, .set⟩, ⟨"push_batch", (.index 0), .peek⟩], [], []⟩, ⟨[⟨"push_batch", .whole, .controlTest⟩, ⟨"push_batch", (.index 0), .peek⟩], [], []⟩, ⟨[], [], []⟩, ⟨[⟨"push_batch", .whole, .controlTest⟩], [], []⟩, ⟨[], [], []⟩, ⟨[], [], []⟩, ⟨[], [], []⟩], [("pop_req", .bypass), ("push_batch", .bypass)], [(0, 1), (0, 2), (0, 4)], [6, 0, 1, 7, 5, 2, 4, 3]⟩
theorem PrimFifoPassthroughCL_derive : deriveAll PrimFifoPassthroughCL_fields PrimFifoPassthroughCL_methods PrimFifoPassthroughCL_helpers PrimFifoPassthroughCL_binds PrimFifoPassthroughCL_actions PrimFifoPassthroughCL_orderBefore = some PrimFifoPassthroughCL_expected := by decide

end RatchetFormalLean.ScannerCorpus
