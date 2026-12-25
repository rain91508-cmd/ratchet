import RatchetFormalLean.Scanner

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace RatchetFormalLean.ScannerCorpus

open RatchetFormalLean.Scanner

/-! DelayPipeSend0CL: fields=3 methods=4 helpers=0 actions=2 edges=1 -/
def DelayPipeSend0CL_fields : List CensusField := [⟨"push_req", .pending, (some .bypass), none, none⟩, ⟨"taken", .pending, (some .pipe), none, none⟩, ⟨"send", .caller, none, none, none⟩]
def DelayPipeSend0CL_methods : List Method := [⟨"construct", .plain, none, false, none, false, .noneE, (.cons (.stmtExpr (.call (some "cl_new") .nil)) .nil)⟩, ⟨"enq", .callee, none, false, none, true, .noneE, (.cons (.stmtExpr (.methodCall "set" (.field (.path "self" true) "push_req") (.cons (.path "msg" true) .nil))) .nil)⟩, ⟨"up_clear", .commit, none, false, none, true, .noneE, (.cons (.stmtExpr (.ifE (.methodCall "valid" (.field (.path "self" true) "taken") .nil) (.cons (.stmtExpr (.methodCall "consume" (.field (.path "self" true) "taken") .nil)) (.cons (.stmtExpr (.methodCall "consume" (.field (.path "self" true) "push_req") .nil)) .nil)) .noneE)) .nil)⟩, ⟨"forward", .once, none, false, none, true, .noneE, (.cons (.stmtExpr (.ifE (.binary false (.methodCall "valid" (.field (.path "self" true) "push_req") .nil) (.unary false (.methodCall "valid" (.field (.path "self" true) "taken") .nil))) (.cons (.stmtExpr (.ifE (.methodCall "is_some" (.methodCall "try_call" (.field (.path "self" true) "send") (.cons (.methodCall "peek" (.field (.path "self" true) "push_req") .nil) .nil)) .nil) (.cons (.stmtExpr (.methodCall "set" (.field (.path "self" true) "taken") (.cons (.tuple .nil) .nil))) .nil) .noneE)) .nil) .noneE)) .nil)⟩]
def DelayPipeSend0CL_helpers : List Helper := []
def DelayPipeSend0CL_binds : List (String × String) := []
def DelayPipeSend0CL_actions : List ActionInput := [⟨"enq", "testbench(DelayPipeSend0CL.enq)", .callee, none, 0⟩, ⟨"forward", "DelayPipeSend0CL.forward", .once, none, 0⟩]
def DelayPipeSend0CL_orderBefore : List (String × String) := []
def DelayPipeSend0CL_expected : Derivation := ⟨[⟨[⟨"push_req", .whole, .set⟩], [], []⟩, ⟨[⟨"push_req", .whole, .validTest⟩, ⟨"taken", .whole, .validTest⟩, ⟨"push_req", .whole, .peek⟩, ⟨"taken", .whole, .set⟩], [], []⟩], [("push_req", .bypass), ("taken", .pipe)], [(0, 1)], [0, 1]⟩
theorem DelayPipeSend0CL_derive : deriveAll DelayPipeSend0CL_fields DelayPipeSend0CL_methods DelayPipeSend0CL_helpers DelayPipeSend0CL_binds DelayPipeSend0CL_actions DelayPipeSend0CL_orderBefore = some DelayPipeSend0CL_expected := by decide

end RatchetFormalLean.ScannerCorpus
