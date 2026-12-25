import RatchetFormalLean.Scanner

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace RatchetFormalLean.ScannerCorpus

open RatchetFormalLean.Scanner

/-! FallThroughRegisterCL: fields=1 methods=4 helpers=0 actions=3 edges=2 -/
def FallThroughRegisterCL_fields : List CensusField := [⟨"out", .pending, none, none, none⟩]
def FallThroughRegisterCL_methods : List Method := [⟨"construct", .plain, none, false, none, false, .noneE, (.cons (.stmtExpr (.call (some "cl_new") .nil)) .nil)⟩, ⟨"enq", .callee, (some .bypass), false, none, true, .noneE, (.cons (.stmtExpr (.methodCall "set" (.field (.path "self" true) "out") (.cons (.path "msg" true) .nil))) .nil)⟩, ⟨"deq", .callee, none, false, none, true, (.someE (.binary false (.methodCall "valid" (.field (.path "self" true) "out") .nil) (.unary false (.methodCall "consumed" (.field (.path "self" true) "out") .nil)))), (.cons (.stmtExpr (.methodCall "consume" (.field (.path "self" true) "out") .nil)) .nil)⟩, ⟨"peek", .callee, none, false, none, true, (.someE (.methodCall "valid" (.field (.path "self" true) "out") .nil)), (.cons (.stmtExpr (.methodCall "peek" (.field (.path "self" true) "out") .nil)) .nil)⟩]
def FallThroughRegisterCL_helpers : List Helper := []
def FallThroughRegisterCL_binds : List (String × String) := []
def FallThroughRegisterCL_actions : List ActionInput := [⟨"enq", "testbench(FallThroughRegisterCL.enq)", .callee, none, 0⟩, ⟨"deq", "testbench(FallThroughRegisterCL.deq)", .callee, none, 0⟩, ⟨"peek", "testbench(FallThroughRegisterCL.peek)", .callee, none, 0⟩]
def FallThroughRegisterCL_orderBefore : List (String × String) := []
def FallThroughRegisterCL_expected : Derivation := ⟨[⟨[⟨"out", .whole, .set⟩], [], []⟩, ⟨[⟨"out", .whole, .validTest⟩, ⟨"out", .whole, .consumedTest⟩, ⟨"out", .whole, .consume⟩], [], []⟩, ⟨[⟨"out", .whole, .validTest⟩, ⟨"out", .whole, .peek⟩], [], []⟩], [("out", .bypass)], [(0, 1), (0, 2)], [0, 1, 2]⟩
theorem FallThroughRegisterCL_derive : deriveAll FallThroughRegisterCL_fields FallThroughRegisterCL_methods FallThroughRegisterCL_helpers FallThroughRegisterCL_binds FallThroughRegisterCL_actions FallThroughRegisterCL_orderBefore = some FallThroughRegisterCL_expected := by decide

end RatchetFormalLean.ScannerCorpus
