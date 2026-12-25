import RatchetFormalLean.Scanner

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace RatchetFormalLean.ScannerCorpus

open RatchetFormalLean.Scanner

/-! ArbiterCL: fields=5 methods=3 helpers=0 actions=5 edges=4 -/
def ArbiterCL_fields : List CensusField := [⟨"req", .pending, none, (some 4), none⟩, ⟨"rr_ptr", .state, none, none, none⟩, ⟨"rr_ptr_next", .next, none, none, none⟩, ⟨"send", .caller, none, none, none⟩, ⟨"policy", .plain, none, none, none⟩]
def ArbiterCL_methods : List Method := [⟨"construct", .plain, none, false, none, false, .noneE, (.cons (.stmtLocal (.someE (.call (some "cl_new") (.cons (.path "policy" true) .nil))) .noneE) (.cons (.stmtExpr (.assign (.field (.path "s" true) "req") (.methodCall "collect" (.methodCall "map" (.paren (.range (.someE (.litInt 0)) (.someE (.path "N" true)))) (.cons .other .nil)) .nil))) (.cons (.stmtExpr (.path "s" true)) .nil)))⟩, ⟨"recv", .callee, (some .bypass), true, (some "idx"), true, .noneE, (.cons (.stmtExpr (.methodCall "set" (.index (.field (.path "self" true) "req") (.path "idx" true)) (.cons (.path "msg" true) .nil))) .nil)⟩, ⟨"arbitrate", .once, none, false, none, true, .noneE, (.cons (.stmtLocal (.someE (.matchE (.field (.path "self" true) "policy") (.cons (.arm "path:FixedPriority" .noneE (.litInt 0)) (.cons (.arm "path:RoundRobin" .noneE (.field (.path "self" true) "rr_ptr")) .nil)))) .noneE) (.cons (.stmtLocal (.someE (.litInt 0)) .noneE) (.cons (.stmtExpr (.whileE (.binary false (.paren (.cast (.path "k" true))) (.path "N" true)) (.cons (.stmtLocal (.someE (.binary false (.paren (.cast (.paren (.binary false (.path "start" true) (.path "k" true))))) (.path "N" true))) .noneE) (.cons (.stmtExpr (.ifE (.methodCall "valid" (.index (.field (.path "self" true) "req") (.path "i" true)) .nil) (.cons (.stmtExpr (.ifE (.methodCall "is_some" (.methodCall "try_call" (.field (.path "self" true) "send") (.cons (.methodCall "peek" (.index (.field (.path "self" true) "req") (.path "i" true)) .nil) .nil)) .nil) (.cons (.stmtExpr (.methodCall "consume" (.index (.field (.path "self" true) "req") (.path "i" true)) .nil)) (.cons (.stmtExpr (.methodCall "set" (.field (.path "self" true) "rr_ptr_next") (.cons (.cast (.paren (.binary false (.paren (.binary false (.path "i" true) (.litInt 1))) (.path "N" true)))) .nil))) .nil)) .noneE)) (.cons (.stmtExpr .other) .nil)) .noneE)) (.cons (.stmtExpr (.binary true (.path "k" true) (.litInt 1))) .nil))))) .nil)))⟩]
def ArbiterCL_helpers : List Helper := []
def ArbiterCL_binds : List (String × String) := []
def ArbiterCL_actions : List ActionInput := [⟨"recv", "testbench(ArbiterCL.recv[0])", .callee, (some 0), 0⟩, ⟨"recv", "testbench(ArbiterCL.recv[1])", .callee, (some 1), 0⟩, ⟨"recv", "testbench(ArbiterCL.recv[2])", .callee, (some 2), 0⟩, ⟨"recv", "testbench(ArbiterCL.recv[3])", .callee, (some 3), 0⟩, ⟨"arbitrate", "ArbiterCL.arbitrate", .once, none, 0⟩]
def ArbiterCL_orderBefore : List (String × String) := []
def ArbiterCL_expected : Derivation := ⟨[⟨[⟨"req", (.index 0), .set⟩], [], []⟩, ⟨[⟨"req", (.index 1), .set⟩], [], []⟩, ⟨[⟨"req", (.index 2), .set⟩], [], []⟩, ⟨[⟨"req", (.index 3), .set⟩], [], []⟩, ⟨[⟨"req", .dynamic, .validTest⟩, ⟨"req", .dynamic, .peek⟩, ⟨"req", .dynamic, .consume⟩, ⟨"rr_ptr_next", .whole, .nextWrite⟩], ["rr_ptr"], []⟩], [("req", .bypass)], [(0, 4), (1, 4), (2, 4), (3, 4)], [0, 1, 2, 3, 4]⟩
theorem ArbiterCL_derive : deriveAll ArbiterCL_fields ArbiterCL_methods ArbiterCL_helpers ArbiterCL_binds ArbiterCL_actions ArbiterCL_orderBefore = some ArbiterCL_expected := by decide

end RatchetFormalLean.ScannerCorpus
