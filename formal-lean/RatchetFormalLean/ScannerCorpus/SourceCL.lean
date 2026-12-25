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
def SourceCL_rawFields : List RawFieldDecl := [⟨"cur", [⟨["state"], "list", [(.ident "default"), (.punct '='), (.literal "0")], "default = 0"⟩], (.path ["u64"] []), "u64", false, none, []⟩, ⟨"cur_next", [⟨["next"], "path", [], ""⟩], (.path ["Next"] [(.typeArg (.path ["u64"] []))]), "Next<u64>", false, none, []⟩, ⟨"out", [⟨["caller"], "path", [], ""⟩], (.path ["Caller"] [(.typeArg (.path ["u64"] [])), (.typeArg (.tuple []))]), "Caller<u64,()>", false, none, []⟩, ⟨"base", [], (.path ["u64"] []), "u64", true, none, []⟩, ⟨"limit", [], (.path ["u64"] []), "u64", true, none, []⟩]
def SourceCL_constEnv : ConstEnv := ⟨[("COUNT", 2), ("D", 2), ("DEPTH", 4), ("ENTROPY_W", 4), ("EXP", 4), ("FROM", 8), ("IDW", 2), ("INIT", 0), ("I_DW", 8), ("LCM", 32), ("MAN", 3), ("N", 4), ("OUT_W", 4), ("O_DW", 16), ("PARAM_DEPTH", 2), ("PAYLOAD_DEPTH", 4), ("POLY", 7), ("RATIO", 2), ("RESIDUE", 0), ("TO", 16), ("W", 8), ("WAYS", 4), ("WIDTH", 8), ("XLEN", 8), ("XOROUT", 0), ("XOR_OUT", 0)], [("BUFFERED", false), ("EN_DATA", false), ("FALL_THROUGH", false), ("FIB", false), ("MSB_FIRST", false), ("ONE_HOT", false), ("OUTPUT_ZERO", false), ("PASS", false), ("PERM", false), ("REFLECT_IN", false), ("REFLECT_OUT", false), ("REVERSE", false), ("SECURE", false), ("STICKY", false)], []⟩
def SourceCL_rawBodies : List (Raw × Raw) := [(.noneR, (.cons (.stmtExpr (.call (.path (.cons (.seg "Self") (.cons (.seg "cl_new") .nil)) false) (.cons (.path (.cons (.seg "base") .nil) false) (.cons (.path (.cons (.seg "limit") .nil) false) .nil)))) .nil)), (.noneR, (.cons (.stmtExpr (.ifE (.binary "Lt" (.field (.path (.cons (.seg "self") .nil) false) "cur" true) (.field (.path (.cons (.seg "self") .nil) false) "limit" true)) (.cons (.stmtExpr (.ifE (.methodCall "is_some" (.methodCall "try_call" (.field (.path (.cons (.seg "self") .nil) false) "out" true) (.cons (.binary "Add" (.field (.path (.cons (.seg "self") .nil) false) "base" true) (.field (.path (.cons (.seg "self") .nil) false) "cur" true)) .nil)) .nil) (.cons (.stmtExpr (.methodCall "set" (.field (.path (.cons (.seg "self") .nil) false) "cur_next" true) (.cons (.binary "Add" (.field (.path (.cons (.seg "self") .nil) false) "cur" true) (.lit "int" "1")) .nil))) .nil) .noneR)) .nil) .noneR)) .nil))]
def SourceCL_rawHelpers : List Raw := []
theorem SourceCL_census : checkRaw SourceCL_constEnv SourceCL_rawFields SourceCL_fields SourceCL_rawBodies SourceCL_methods SourceCL_rawHelpers SourceCL_helpers = true := by decide

end RatchetFormalLean.ScannerCorpus
