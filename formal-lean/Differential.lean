import RatchetFormalLean.BypassQueue

/-!
Differential gate for the Tier 3 spike semantics:
replay a trace produced by the Rust harness
(`crates/ratchet-formal/tests/tier3_differential.rs`,
which cross-checks the Rust simulator against the formal
encoder on the same cycles) through the Lean `step`
function and compare acceptance, return values, and
boundary state (count/head/tail/pending valids/ghost
hist) every cycle. Any disagreement exits nonzero:
proofs about a wrong model are worse than none.

Trace format (one event per line):
  reset <n>
  cycle <enqAtt> <enqVal> <deqAtt> <peekAtt> <enqOk>
        <deqRet|-1> <peekRet|-1> <count> <head> <tail>
        <pushValid> <popValid> <bypassedValid> <hist>
-/

open RatchetFormalLean.BypassQueue

def parseInts (line : String) : List Int :=
  (line.splitOn " ").filterMap String.toInt?

def optOf (i : Int) : Option Nat :=
  if i < 0 then none else some i.toNat

def boolOf (i : Int) : Bool := i != 0

structure ReplayAcc where
  n : Nat
  state : State
  cycles : Nat
  resets : Nat

def checkLine (acc : ReplayAcc) (line : String) :
    Except String ReplayAcc := do
  let parts := line.splitOn " "
  match parts with
  | "reset" :: _ =>
    match parseInts line with
    | [n] => return { acc with n := n.toNat, state := init,
                               resets := acc.resets + 1 }
    | _ => throw s!"bad reset line: {line}"
  | "cycle" :: _ =>
    match parseInts line with
    | [enqAtt, enqVal, deqAtt, peekAtt, enqOk, deqRet,
       peekRet, count, head, tail, pushV, popV, bypV, hist] =>
      let inp : Input :=
        { enq := if boolOf enqAtt then some enqVal.toNat
                 else none
          deq := boolOf deqAtt
          peek := boolOf peekAtt }
      let (s', out) := step acc.n acc.state inp
      let expect : List (String × Int × Int) :=
        [ ("enqOk", if out.enqOk then 1 else 0, enqOk),
          ("deqRet", out.deqRet.map Int.ofNat |>.getD (-1),
           deqRet),
          ("peekRet", out.peekRet.map Int.ofNat |>.getD (-1),
           peekRet),
          ("count", s'.count, count),
          ("head", s'.head, head),
          ("tail", s'.tail, tail),
          ("pushValid", if s'.push.isSome then 1 else 0, pushV),
          ("popValid", if s'.pop then 1 else 0, popV),
          ("bypassedValid", if s'.bypassed then 1 else 0, bypV),
          ("hist", s'.hist, hist) ]
      for (name, got, want) in expect do
        if got != want then
          throw s!"mismatch cycle {acc.cycles} field {name}: \
            lean={got} trace={want} line: {line}"
      return { acc with state := s', cycles := acc.cycles + 1 }
    | _ => throw s!"bad cycle line: {line}"
  | _ => throw s!"unknown line: {line}"

def main (args : List String) : IO UInt32 := do
  let path := args.headD "traces/bypass_queue.txt"
  let content ← IO.FS.readFile path
  let lines := content.splitOn "\n" |>.filter (·.length > 0)
  let initAcc : ReplayAcc :=
    { n := 0, state := init, cycles := 0, resets := 0 }
  match lines.foldlM checkLine initAcc with
  | .ok acc =>
    IO.println s!"differential: {acc.cycles} cycles, \
      {acc.resets} resets agree (lean step = trace)"
    return 0
  | .error msg =>
    IO.eprintln s!"differential FAIL: {msg}"
    return 1
