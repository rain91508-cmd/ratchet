import RatchetFormalLean.Scanner

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace RatchetFormalLean.ScannerCorpus

open RatchetFormalLean.Scanner

/-! IncrStage: fields=5 methods=4 helpers=0 actions=3 edges=2 -/
def IncrStage_fields : List CensusField := [⟨"val", .state, none, none, none⟩, ⟨"req", .pending, none, none, none⟩, ⟨"out", .pending, (some .bypass), none, none⟩, ⟨"val_next", .next, none, none, none⟩, ⟨"send", .caller, none, none, none⟩]
def IncrStage_methods : List Method := [⟨"construct", .plain, none, false, none, false, .noneE, (.cons (.stmtExpr (.call (some "cl_new") .nil)) .nil)⟩, ⟨"recv_req", .callee, (some .bypass), false, none, true, .noneE, (.cons (.stmtExpr (.methodCall "set" (.field (.path "self" true) "req") (.cons (.path "msg" true) .nil))) .nil)⟩, ⟨"up_process", .once, none, false, none, true, .noneE, (.cons (.stmtExpr (.ifE (.binary false (.methodCall "valid" (.field (.path "self" true) "req") .nil) (.unary false (.methodCall "valid" (.field (.path "self" true) "out") .nil))) (.cons (.stmtLocal (.someE (.binary false (.methodCall "consume" (.field (.path "self" true) "req") .nil) (.litInt 1))) .noneE) (.cons (.stmtExpr (.methodCall "set" (.field (.path "self" true) "out") (.cons (.path "v" true) .nil))) (.cons (.stmtExpr (.methodCall "set" (.field (.path "self" true) "val_next") (.cons (.path "v" true) .nil))) .nil))) .noneE)) .nil)⟩, ⟨"up_send", .once, none, false, none, true, .noneE, (.cons (.stmtExpr (.ifE (.binary false (.methodCall "valid" (.field (.path "self" true) "out") .nil) (.methodCall "is_some" (.methodCall "try_call" (.field (.path "self" true) "send") (.cons (.methodCall "peek" (.field (.path "self" true) "out") .nil) .nil)) .nil)) (.cons (.stmtExpr (.methodCall "consume" (.field (.path "self" true) "out") .nil)) .nil) .noneE)) .nil)⟩]
def IncrStage_helpers : List Helper := []
def IncrStage_binds : List (String × String) := []
def IncrStage_actions : List ActionInput := [⟨"recv_req", "testbench(IncrStage.recv_req)", .callee, none, 0⟩, ⟨"up_process", "IncrStage.up_process", .once, none, 0⟩, ⟨"up_send", "IncrStage.up_send", .once, none, 0⟩]
def IncrStage_orderBefore : List (String × String) := []
def IncrStage_expected : Derivation := ⟨[⟨[⟨"req", .whole, .set⟩], [], []⟩, ⟨[⟨"req", .whole, .validTest⟩, ⟨"out", .whole, .validTest⟩, ⟨"req", .whole, .consume⟩, ⟨"out", .whole, .set⟩, ⟨"val_next", .whole, .nextWrite⟩], [], []⟩, ⟨[⟨"out", .whole, .validTest⟩, ⟨"out", .whole, .peek⟩, ⟨"out", .whole, .consume⟩], [], []⟩], [("out", .bypass), ("req", .bypass)], [(0, 1), (1, 2)], [0, 1, 2]⟩
theorem IncrStage_derive : deriveAll IncrStage_fields IncrStage_methods IncrStage_helpers IncrStage_binds IncrStage_actions IncrStage_orderBefore = some IncrStage_expected := by decide

end RatchetFormalLean.ScannerCorpus
