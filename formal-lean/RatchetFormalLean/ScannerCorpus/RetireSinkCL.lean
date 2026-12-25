import RatchetFormalLean.Scanner

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace RatchetFormalLean.ScannerCorpus

open RatchetFormalLean.Scanner

/-! RetireSinkCL: fields=5 methods=5 helpers=0 actions=2 edges=0 -/
def RetireSinkCL_fields : List CensusField := [⟨"req", .pending, none, none, none⟩, ⟨"count", .state, none, none, none⟩, ⟨"halted", .state, none, none, none⟩, ⟨"log_pc", .state, none, none, none⟩, ⟨"log_result", .state, none, none, none⟩]
def RetireSinkCL_methods : List Method := [⟨"construct", .plain, none, false, none, false, .noneE, (.cons (.stmtExpr (.call (some "cl_new") .nil)) .nil)⟩, ⟨"trace", .plain, none, false, none, false, .noneE, (.cons (.stmtExpr (.methodCall "collect" (.methodCall "map" (.paren (.range (.someE (.litInt 0)) (.someE (.cast (.field (.path "self" true) "count"))))) (.cons .other .nil)) .nil)) .nil)⟩, ⟨"recv", .callee, none, false, none, true, .noneE, (.cons (.stmtExpr (.methodCall "set" (.field (.path "self" true) "req") (.cons (.path "pkt" true) .nil))) .nil)⟩, ⟨"retired_count", .callee, none, false, none, true, .noneE, (.cons (.stmtExpr (.field (.path "self" true) "count")) .nil)⟩, ⟨"up_log", .commit, none, false, none, true, .noneE, (.cons (.stmtExpr (.ifE (.methodCall "valid" (.field (.path "self" true) "req") .nil) (.cons (.stmtLocal (.someE (.methodCall "consume" (.field (.path "self" true) "req") .nil)) .noneE) (.cons (.stmtExpr (.assign (.index (.field (.path "self" true) "log_pc") (.cast (.field (.path "self" true) "count"))) (.field (.path "p" true) "pc"))) (.cons (.stmtExpr (.assign (.index (.field (.path "self" true) "log_result") (.cast (.field (.path "self" true) "count"))) (.field (.path "p" true) "result"))) (.cons (.stmtExpr (.binary true (.field (.path "self" true) "count") (.litInt 1))) (.cons (.stmtExpr (.ifE (.field (.path "p" true) "halt") (.cons (.stmtExpr (.assign (.field (.path "self" true) "halted") .other)) .nil) .noneE)) .nil))))) .noneE)) .nil)⟩]
def RetireSinkCL_helpers : List Helper := []
def RetireSinkCL_binds : List (String × String) := []
def RetireSinkCL_actions : List ActionInput := [⟨"recv", "testbench(RetireSinkCL.recv)", .callee, none, 0⟩, ⟨"retired_count", "testbench(RetireSinkCL.retired_count)", .callee, none, 0⟩]
def RetireSinkCL_orderBefore : List (String × String) := []
def RetireSinkCL_expected : Derivation := ⟨[⟨[⟨"req", .whole, .set⟩], [], []⟩, ⟨[], ["count"], []⟩], [], [], [0, 1]⟩
theorem RetireSinkCL_derive : deriveAll RetireSinkCL_fields RetireSinkCL_methods RetireSinkCL_helpers RetireSinkCL_binds RetireSinkCL_actions RetireSinkCL_orderBefore = some RetireSinkCL_expected := by decide

end RatchetFormalLean.ScannerCorpus
