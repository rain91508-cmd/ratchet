import RatchetFormalLean.Scanner

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace RatchetFormalLean.ScannerCorpus

open RatchetFormalLean.Scanner

/-! PipeValidCL: fields=1 methods=4 helpers=0 actions=3 edges=2 -/
def PipeValidCL_fields : List CensusField := [⟨"out", .pending, none, none, none⟩]
def PipeValidCL_methods : List Method := [⟨"construct", .plain, none, false, none, false, .noneE, (.cons (.stmtExpr (.call (some "cl_new") .nil)) .nil)⟩, ⟨"enq", .callee, (some .pipe), false, none, true, .noneE, (.cons (.stmtExpr (.methodCall "set" (.field (.path "self" true) "out") (.cons (.path "msg" true) .nil))) .nil)⟩, ⟨"deq", .callee, none, false, none, true, (.someE (.binary false (.methodCall "valid" (.field (.path "self" true) "out") .nil) (.unary false (.methodCall "consumed" (.field (.path "self" true) "out") .nil)))), (.cons (.stmtExpr (.methodCall "consume" (.field (.path "self" true) "out") .nil)) .nil)⟩, ⟨"peek", .callee, none, false, none, true, (.someE (.methodCall "valid" (.field (.path "self" true) "out") .nil)), (.cons (.stmtExpr (.methodCall "peek" (.field (.path "self" true) "out") .nil)) .nil)⟩]
def PipeValidCL_helpers : List Helper := []
def PipeValidCL_binds : List (String × String) := []
def PipeValidCL_actions : List ActionInput := [⟨"enq", "testbench(PipeValidCL.enq)", .callee, none, 0⟩, ⟨"deq", "testbench(PipeValidCL.deq)", .callee, none, 0⟩, ⟨"peek", "testbench(PipeValidCL.peek)", .callee, none, 0⟩]
def PipeValidCL_orderBefore : List (String × String) := []
def PipeValidCL_expected : Derivation := ⟨[⟨[⟨"out", .whole, .set⟩], [], []⟩, ⟨[⟨"out", .whole, .validTest⟩, ⟨"out", .whole, .consumedTest⟩, ⟨"out", .whole, .consume⟩], [], []⟩, ⟨[⟨"out", .whole, .validTest⟩, ⟨"out", .whole, .peek⟩], [], []⟩], [("out", .pipe)], [(1, 0), (2, 0)], [1, 2, 0]⟩
theorem PipeValidCL_derive : deriveAll PipeValidCL_fields PipeValidCL_methods PipeValidCL_helpers PipeValidCL_binds PipeValidCL_actions PipeValidCL_orderBefore = some PipeValidCL_expected := by decide
def PipeValidCL_rawFields : List RawFieldDecl := [⟨"out", [⟨["pending"], "path", [], ""⟩], (.path ["Pending"] [(.typeArg (.path ["T"] []))]), "Pending<T>", false, none, []⟩]
def PipeValidCL_constEnv : ConstEnv := ⟨[("COUNT", 2), ("D", 2), ("DEPTH", 4), ("ENTROPY_W", 4), ("EXP", 4), ("FROM", 8), ("IDW", 2), ("INIT", 0), ("I_DW", 8), ("LCM", 32), ("MAN", 3), ("N", 4), ("OUT_W", 4), ("O_DW", 16), ("PARAM_DEPTH", 2), ("PAYLOAD_DEPTH", 4), ("POLY", 7), ("RATIO", 2), ("RESIDUE", 0), ("TO", 16), ("W", 8), ("WAYS", 4), ("WIDTH", 8), ("XLEN", 8), ("XOROUT", 0), ("XOR_OUT", 0)], [("BUFFERED", false), ("EN_DATA", false), ("FALL_THROUGH", false), ("FIB", false), ("MSB_FIRST", false), ("ONE_HOT", false), ("OUTPUT_ZERO", false), ("PASS", false), ("PERM", false), ("REFLECT_IN", false), ("REFLECT_OUT", false), ("REVERSE", false), ("SECURE", false), ("STICKY", false)], []⟩
def PipeValidCL_rawBodies : List (Raw × Raw) := [(.noneR, (.cons (.stmtExpr (.call (.path (.cons (.seg "Self") (.cons (.seg "cl_new") .nil)) false) .nil)) .nil)), (.noneR, (.cons (.stmtExpr (.methodCall "set" (.field (.path (.cons (.seg "self") .nil) false) "out" true) (.cons (.path (.cons (.seg "msg") .nil) false) .nil))) .nil)), ((.someR (.binary "And" (.methodCall "valid" (.field (.path (.cons (.seg "self") .nil) false) "out" true) .nil) (.unary "Not" (.methodCall "consumed" (.field (.path (.cons (.seg "self") .nil) false) "out" true) .nil)))), (.cons (.stmtExpr (.methodCall "consume" (.field (.path (.cons (.seg "self") .nil) false) "out" true) .nil)) .nil)), ((.someR (.methodCall "valid" (.field (.path (.cons (.seg "self") .nil) false) "out" true) .nil)), (.cons (.stmtExpr (.methodCall "peek" (.field (.path (.cons (.seg "self") .nil) false) "out" true) .nil)) .nil))]
def PipeValidCL_rawHelpers : List Raw := []
theorem PipeValidCL_census : checkRaw PipeValidCL_constEnv PipeValidCL_rawFields PipeValidCL_fields PipeValidCL_rawBodies PipeValidCL_methods PipeValidCL_rawHelpers PipeValidCL_helpers = true := by decide

end RatchetFormalLean.ScannerCorpus
