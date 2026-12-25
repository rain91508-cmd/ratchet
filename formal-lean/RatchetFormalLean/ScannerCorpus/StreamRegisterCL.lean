import RatchetFormalLean.Scanner

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace RatchetFormalLean.ScannerCorpus

open RatchetFormalLean.Scanner

/-! StreamRegisterCL: fields=1 methods=4 helpers=0 actions=3 edges=2 -/
def StreamRegisterCL_fields : List CensusField := [⟨"out", .pending, none, none, none⟩]
def StreamRegisterCL_methods : List Method := [⟨"construct", .plain, none, false, none, false, .noneE, (.cons (.stmtExpr (.call (some "cl_new") .nil)) .nil)⟩, ⟨"enq", .callee, (some .pipe), false, none, true, .noneE, (.cons (.stmtExpr (.methodCall "set" (.field (.path "self" true) "out") (.cons (.path "msg" true) .nil))) .nil)⟩, ⟨"deq", .callee, none, false, none, true, (.someE (.binary false (.methodCall "valid" (.field (.path "self" true) "out") .nil) (.unary false (.methodCall "consumed" (.field (.path "self" true) "out") .nil)))), (.cons (.stmtExpr (.methodCall "consume" (.field (.path "self" true) "out") .nil)) .nil)⟩, ⟨"peek", .callee, none, false, none, true, (.someE (.methodCall "valid" (.field (.path "self" true) "out") .nil)), (.cons (.stmtExpr (.methodCall "peek" (.field (.path "self" true) "out") .nil)) .nil)⟩]
def StreamRegisterCL_helpers : List Helper := []
def StreamRegisterCL_binds : List (String × String) := []
def StreamRegisterCL_actions : List ActionInput := [⟨"enq", "testbench(StreamRegisterCL.enq)", .callee, none, 0⟩, ⟨"deq", "testbench(StreamRegisterCL.deq)", .callee, none, 0⟩, ⟨"peek", "testbench(StreamRegisterCL.peek)", .callee, none, 0⟩]
def StreamRegisterCL_orderBefore : List (String × String) := []
def StreamRegisterCL_expected : Derivation := ⟨[⟨[⟨"out", .whole, .set⟩], [], []⟩, ⟨[⟨"out", .whole, .validTest⟩, ⟨"out", .whole, .consumedTest⟩, ⟨"out", .whole, .consume⟩], [], []⟩, ⟨[⟨"out", .whole, .validTest⟩, ⟨"out", .whole, .peek⟩], [], []⟩], [("out", .pipe)], [(1, 0), (2, 0)], [1, 2, 0]⟩
theorem StreamRegisterCL_derive : deriveAll StreamRegisterCL_fields StreamRegisterCL_methods StreamRegisterCL_helpers StreamRegisterCL_binds StreamRegisterCL_actions StreamRegisterCL_orderBefore = some StreamRegisterCL_expected := by decide

end RatchetFormalLean.ScannerCorpus
