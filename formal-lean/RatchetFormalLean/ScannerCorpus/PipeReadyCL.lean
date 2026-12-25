import RatchetFormalLean.Scanner

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace RatchetFormalLean.ScannerCorpus

open RatchetFormalLean.Scanner

/-! PipeReadyCL: fields=1 methods=4 helpers=0 actions=3 edges=2 -/
def PipeReadyCL_fields : List CensusField := [⟨"out", .pending, none, none, none⟩]
def PipeReadyCL_methods : List Method := [⟨"construct", .plain, none, false, none, false, .noneE, (.cons (.stmtExpr (.call (some "cl_new") .nil)) .nil)⟩, ⟨"enq", .callee, (some .bypass), false, none, true, .noneE, (.cons (.stmtExpr (.methodCall "set" (.field (.path "self" true) "out") (.cons (.path "msg" true) .nil))) .nil)⟩, ⟨"deq", .callee, none, false, none, true, (.someE (.binary false (.methodCall "valid" (.field (.path "self" true) "out") .nil) (.unary false (.methodCall "consumed" (.field (.path "self" true) "out") .nil)))), (.cons (.stmtExpr (.methodCall "consume" (.field (.path "self" true) "out") .nil)) .nil)⟩, ⟨"peek", .callee, none, false, none, true, (.someE (.methodCall "valid" (.field (.path "self" true) "out") .nil)), (.cons (.stmtExpr (.methodCall "peek" (.field (.path "self" true) "out") .nil)) .nil)⟩]
def PipeReadyCL_helpers : List Helper := []
def PipeReadyCL_binds : List (String × String) := []
def PipeReadyCL_actions : List ActionInput := [⟨"enq", "testbench(PipeReadyCL.enq)", .callee, none, 0⟩, ⟨"deq", "testbench(PipeReadyCL.deq)", .callee, none, 0⟩, ⟨"peek", "testbench(PipeReadyCL.peek)", .callee, none, 0⟩]
def PipeReadyCL_orderBefore : List (String × String) := []
def PipeReadyCL_expected : Derivation := ⟨[⟨[⟨"out", .whole, .set⟩], [], []⟩, ⟨[⟨"out", .whole, .validTest⟩, ⟨"out", .whole, .consumedTest⟩, ⟨"out", .whole, .consume⟩], [], []⟩, ⟨[⟨"out", .whole, .validTest⟩, ⟨"out", .whole, .peek⟩], [], []⟩], [("out", .bypass)], [(0, 1), (0, 2)], [0, 1, 2]⟩
theorem PipeReadyCL_derive : deriveAll PipeReadyCL_fields PipeReadyCL_methods PipeReadyCL_helpers PipeReadyCL_binds PipeReadyCL_actions PipeReadyCL_orderBefore = some PipeReadyCL_expected := by decide

end RatchetFormalLean.ScannerCorpus
