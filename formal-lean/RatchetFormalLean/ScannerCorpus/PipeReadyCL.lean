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
def PipeReadyCL_rawFields : List RawFieldDecl := [⟨"out", [⟨["pending"], "path", [], ""⟩], (.path ["Pending"] [(.typeArg (.path ["T"] []))]), "Pending<T>", false, none, []⟩]
def PipeReadyCL_constEnv : ConstEnv := ⟨[("COUNT", 2), ("D", 2), ("DEPTH", 4), ("ENTROPY_W", 4), ("EXP", 4), ("FROM", 8), ("IDW", 2), ("INIT", 0), ("I_DW", 8), ("LCM", 32), ("MAN", 3), ("N", 4), ("OUT_W", 4), ("O_DW", 16), ("PARAM_DEPTH", 2), ("PAYLOAD_DEPTH", 4), ("POLY", 7), ("RATIO", 2), ("RESIDUE", 0), ("TO", 16), ("W", 8), ("WAYS", 4), ("WIDTH", 8), ("XLEN", 8), ("XOROUT", 0), ("XOR_OUT", 0)], [("BUFFERED", false), ("EN_DATA", false), ("FALL_THROUGH", false), ("FIB", false), ("MSB_FIRST", false), ("ONE_HOT", false), ("OUTPUT_ZERO", false), ("PASS", false), ("PERM", false), ("REFLECT_IN", false), ("REFLECT_OUT", false), ("REVERSE", false), ("SECURE", false), ("STICKY", false)], []⟩
def PipeReadyCL_rawBodies : List (Raw × Raw) := [(.noneR, (.cons (.stmtExpr (.call (.path (.cons (.seg "Self") (.cons (.seg "cl_new") .nil)) false) .nil)) .nil)), (.noneR, (.cons (.stmtExpr (.methodCall "set" (.field (.path (.cons (.seg "self") .nil) false) "out" true) (.cons (.path (.cons (.seg "msg") .nil) false) .nil))) .nil)), ((.someR (.binary "And" (.methodCall "valid" (.field (.path (.cons (.seg "self") .nil) false) "out" true) .nil) (.unary "Not" (.methodCall "consumed" (.field (.path (.cons (.seg "self") .nil) false) "out" true) .nil)))), (.cons (.stmtExpr (.methodCall "consume" (.field (.path (.cons (.seg "self") .nil) false) "out" true) .nil)) .nil)), ((.someR (.methodCall "valid" (.field (.path (.cons (.seg "self") .nil) false) "out" true) .nil)), (.cons (.stmtExpr (.methodCall "peek" (.field (.path (.cons (.seg "self") .nil) false) "out" true) .nil)) .nil))]
def PipeReadyCL_rawHelpers : List Raw := []
theorem PipeReadyCL_census : checkRaw PipeReadyCL_constEnv PipeReadyCL_rawFields PipeReadyCL_fields PipeReadyCL_rawBodies PipeReadyCL_methods PipeReadyCL_rawHelpers PipeReadyCL_helpers = true := by decide

end RatchetFormalLean.ScannerCorpus
