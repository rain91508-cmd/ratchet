import RatchetFormalLean.Scanner

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace RatchetFormalLean.ScannerCorpus

open RatchetFormalLean.Scanner

/-! SinkCL: fields=6 methods=4 helpers=0 actions=1 edges=0 -/
def SinkCL_fields : List CensusField := [⟨"req", .pending, none, none, none⟩, ⟨"ready", .state, none, none, none⟩, ⟨"count", .state, none, none, none⟩, ⟨"last", .state, none, none, none⟩, ⟨"sum", .state, none, none, none⟩, ⟨"log", .state, none, none, none⟩]
def SinkCL_methods : List Method := [⟨"construct", .plain, none, false, none, false, .noneE, (.cons (.stmtExpr (.call (some "cl_new") .nil)) .nil)⟩, ⟨"received", .plain, none, false, none, false, .noneE, (.cons (.stmtExpr (.methodCall "to_vec" (.index (.field (.path "self" true) "log") (.range .noneE (.someE (.cast (.field (.path "self" true) "count"))))) .nil)) .nil)⟩, ⟨"recv", .callee, none, false, none, true, (.someE (.field (.path "self" true) "ready")), (.cons (.stmtExpr (.methodCall "set" (.field (.path "self" true) "req") (.cons (.path "msg" true) .nil))) .nil)⟩, ⟨"up_log", .commit, none, false, none, true, .noneE, (.cons (.stmtExpr (.ifE (.methodCall "valid" (.field (.path "self" true) "req") .nil) (.cons (.stmtLocal (.someE (.methodCall "consume" (.field (.path "self" true) "req") .nil)) .noneE) (.cons (.stmtExpr (.assign (.index (.field (.path "self" true) "log") (.cast (.field (.path "self" true) "count"))) (.path "v" true))) (.cons (.stmtExpr (.binary true (.field (.path "self" true) "count") (.litInt 1))) (.cons (.stmtExpr (.assign (.field (.path "self" true) "last") (.path "v" true))) (.cons (.stmtExpr (.binary true (.field (.path "self" true) "sum") (.path "v" true))) .nil))))) .noneE)) .nil)⟩]
def SinkCL_helpers : List Helper := []
def SinkCL_binds : List (String × String) := []
def SinkCL_actions : List ActionInput := [⟨"recv", "testbench(SinkCL.recv)", .callee, none, 0⟩]
def SinkCL_orderBefore : List (String × String) := []
def SinkCL_expected : Derivation := ⟨[⟨[⟨"req", .whole, .set⟩], ["ready"], []⟩], [], [], [0]⟩
theorem SinkCL_derive : deriveAll SinkCL_fields SinkCL_methods SinkCL_helpers SinkCL_binds SinkCL_actions SinkCL_orderBefore = some SinkCL_expected := by decide

end RatchetFormalLean.ScannerCorpus
