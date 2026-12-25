import RatchetFormalLean.Scanner

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace RatchetFormalLean.ScannerCorpus

open RatchetFormalLean.Scanner

/-! DelayPipeDeq0CL: fields=2 methods=5 helpers=0 actions=3 edges=3 -/
def DelayPipeDeq0CL_fields : List CensusField := [⟨"push_req", .pending, (some .bypass), none, none⟩, ⟨"taken", .pending, (some .pipe), none, none⟩]
def DelayPipeDeq0CL_methods : List Method := [⟨"construct", .plain, none, false, none, false, .noneE, (.cons (.stmtExpr (.call (some "cl_new") .nil)) .nil)⟩, ⟨"enq", .callee, none, false, none, true, .noneE, (.cons (.stmtExpr (.methodCall "set" (.field (.path "self" true) "push_req") (.cons (.path "msg" true) .nil))) .nil)⟩, ⟨"deq", .callee, none, false, none, true, (.someE (.binary false (.methodCall "valid" (.field (.path "self" true) "push_req") .nil) (.unary false (.methodCall "valid" (.field (.path "self" true) "taken") .nil)))), (.cons (.stmtExpr (.methodCall "set" (.field (.path "self" true) "taken") (.cons (.tuple .nil) .nil))) (.cons (.stmtExpr (.methodCall "peek" (.field (.path "self" true) "push_req") .nil)) .nil))⟩, ⟨"peek", .callee, none, false, none, true, (.someE (.binary false (.methodCall "valid" (.field (.path "self" true) "push_req") .nil) (.unary false (.methodCall "valid" (.field (.path "self" true) "taken") .nil)))), (.cons (.stmtExpr (.methodCall "peek" (.field (.path "self" true) "push_req") .nil)) .nil)⟩, ⟨"up_clear", .commit, none, false, none, true, .noneE, (.cons (.stmtExpr (.ifE (.methodCall "valid" (.field (.path "self" true) "taken") .nil) (.cons (.stmtExpr (.methodCall "consume" (.field (.path "self" true) "taken") .nil)) (.cons (.stmtExpr (.methodCall "consume" (.field (.path "self" true) "push_req") .nil)) .nil)) .noneE)) .nil)⟩]
def DelayPipeDeq0CL_helpers : List Helper := []
def DelayPipeDeq0CL_binds : List (String × String) := []
def DelayPipeDeq0CL_actions : List ActionInput := [⟨"enq", "testbench(DelayPipeDeq0CL.enq)", .callee, none, 0⟩, ⟨"deq", "testbench(DelayPipeDeq0CL.deq)", .callee, none, 0⟩, ⟨"peek", "testbench(DelayPipeDeq0CL.peek)", .callee, none, 0⟩]
def DelayPipeDeq0CL_orderBefore : List (String × String) := []
def DelayPipeDeq0CL_expected : Derivation := ⟨[⟨[⟨"push_req", .whole, .set⟩], [], []⟩, ⟨[⟨"push_req", .whole, .validTest⟩, ⟨"taken", .whole, .validTest⟩, ⟨"taken", .whole, .set⟩, ⟨"push_req", .whole, .peek⟩], [], []⟩, ⟨[⟨"push_req", .whole, .validTest⟩, ⟨"taken", .whole, .validTest⟩, ⟨"push_req", .whole, .peek⟩], [], []⟩], [("push_req", .bypass), ("taken", .pipe)], [(0, 1), (0, 2), (2, 1)], [0, 2, 1]⟩
theorem DelayPipeDeq0CL_derive : deriveAll DelayPipeDeq0CL_fields DelayPipeDeq0CL_methods DelayPipeDeq0CL_helpers DelayPipeDeq0CL_binds DelayPipeDeq0CL_actions DelayPipeDeq0CL_orderBefore = some DelayPipeDeq0CL_expected := by decide

end RatchetFormalLean.ScannerCorpus
