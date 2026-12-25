import RatchetFormalLean.Scanner

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace RatchetFormalLean.ScannerCorpus

open RatchetFormalLean.Scanner

/-! SourceCL: fields=5 methods=2 helpers=0 actions=1 edges=0 -/
def SourceCL_fields : List CensusField := [⟨"cur", .state, none, none, none⟩, ⟨"cur_next", .next, none, none, none⟩, ⟨"out", .caller, none, none, none⟩, ⟨"base", .plain, none, none, none⟩, ⟨"limit", .plain, none, none, none⟩]
def SourceCL_methods : List Method := [⟨"construct", .plain, none, false, none, false, .noneE, (.cons (.stmtExpr (.call (some "cl_new") (.cons (.path "base" true) (.cons (.path "limit" true) .nil)))) .nil)⟩, ⟨"send_once", .once, none, false, none, true, .noneE, (.cons (.stmtExpr (.ifE (.binary false (.field (.path "self" true) "cur") (.field (.path "self" true) "limit")) (.cons (.stmtExpr (.ifE (.methodCall "is_some" (.methodCall "try_call" (.field (.path "self" true) "out") (.cons (.binary false (.field (.path "self" true) "base") (.field (.path "self" true) "cur")) .nil)) .nil) (.cons (.stmtExpr (.methodCall "set" (.field (.path "self" true) "cur_next") (.cons (.binary false (.field (.path "self" true) "cur") (.litInt 1)) .nil))) .nil) .noneE)) .nil) .noneE)) .nil)⟩]
def SourceCL_helpers : List Helper := []
def SourceCL_binds : List (String × String) := []
def SourceCL_actions : List ActionInput := [⟨"send_once", "SourceCL.send_once", .once, none, 0⟩]
def SourceCL_orderBefore : List (String × String) := []
def SourceCL_expected : Derivation := ⟨[⟨[⟨"cur_next", .whole, .nextWrite⟩], ["cur"], []⟩], [], [], [0]⟩
theorem SourceCL_derive : deriveAll SourceCL_fields SourceCL_methods SourceCL_helpers SourceCL_binds SourceCL_actions SourceCL_orderBefore = some SourceCL_expected := by decide

end RatchetFormalLean.ScannerCorpus
