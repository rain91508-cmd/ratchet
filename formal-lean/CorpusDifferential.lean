import RatchetFormalLean.Corpus

/-!
Tier 3 corpus differential gate (Lean leg): replay
`traces/corpus.txt` (encoder concrete stepping, legal
random stimulus; simulator leg for gated components is in
the Rust harness) through every generated corpus
instantiation, comparing next boundary state, outputs,
obligation flags, and legality every cycle. The per-action
body composition (COMMIT + ONCE bodies in derived order
over the extended census) is replayed on the same cycle
and compared on next state and outputs, gating the bodies
against the encoder trace. Mismatch
exits nonzero naming component, cycle, and field.
Mutation control: `--mutation-control` flips the first
expected next-state field in memory and requires the
replay to reject it naming that field.
-/

open RatchetFormalLean.Corpus

def parseNats (s : String) : List Nat :=
  (s.splitOn " ").filterMap String.toNat?

structure CorpusAcc where
  comp : Option CorpusComp := none
  state : List Nat := []
  cycles : Nat := 0
  resets : Nat := 0
  perComp : List (String × Nat) := []
  refused : List String := []

def bump (l : List (String × Nat)) (name : String) :
    List (String × Nat) :=
  match l with
  | [] => [(name, 1)]
  | (n, c) :: rest =>
    if n = name then (n, c + 1) :: rest
    else (n, c) :: bump rest name

def checkList (comp : String) (cycle : Nat) (what : String)
    (names : List String) (got want : List Nat) :
    Except String Unit := do
  if got.length != want.length then
    throw s!"{comp} cycle {cycle} {what}: length lean={got.length} trace={want.length}"
  for i in List.range got.length do
    if got[i]! != want[i]! then
      let field := names[i]?.getD s!"{what}[{i}]"
      throw s!"{comp} cycle {cycle} field {field}: lean={got[i]!} trace={want[i]!}"

def corpusLine (mutate : Bool) (acc : CorpusAcc) (l : String) :
    Except String CorpusAcc := do
  match l.splitOn " " with
  | "reset" :: name :: _ =>
    match components.find? (·.name = name) with
    | some c =>
      return { acc with comp := some c, state := c.init,
                        resets := acc.resets + 1 }
    | none => throw s!"unknown component in trace: {name}"
  | "refused" :: name :: _ =>
    return { acc with refused := acc.refused ++ [name] }
  | "cycle" :: _ =>
    let some c := acc.comp | throw "cycle before reset"
    match l.splitOn "|" with
    | [inp, nxt, out, oblig, legal] =>
      let inputs := parseNats (inp.drop 6).toString
      let wantNext0 := parseNats nxt
      let wantNext :=
        if mutate && acc.cycles = 0 then
          match wantNext0 with
          | x :: rest => (x + 1) :: rest
          | [] => [1]
        else wantNext0
      let (next, outputs, flags, legalGot) :=
        c.step acc.state inputs
      checkList c.name acc.cycles "next" c.stateNames next wantNext
      checkList c.name acc.cycles "output" c.outputNames
        outputs (parseNats out)
      let ext0 := acc.state ++ inputs ++
        List.replicate c.outputNames.length 0
      let bodyResult := execBodies c.commitBody c.actionBodies
        c.order (fun i => ext0[i]!)
      let bodyNext := (List.range c.stateNames.length).map
        bodyResult
      let bodyOutputs := (List.range c.outputNames.length).map
        fun i => bodyResult
          (c.stateNames.length + c.inputNames.length + i)
      checkList c.name acc.cycles "next-body" c.stateNames
        bodyNext wantNext
      checkList c.name acc.cycles "output-body" c.outputNames
        bodyOutputs (parseNats out)
      checkList c.name acc.cycles "obligation"
        c.obligationNames flags (parseNats oblig)
      let wantLegal := (parseNats legal).headD 0 != 0
      if legalGot != wantLegal then
        throw s!"{c.name} cycle {acc.cycles} field legal: lean={legalGot} trace={wantLegal}"
      return { acc with state := next,
                        cycles := acc.cycles + 1,
                        perComp := bump acc.perComp c.name }
    | _ => throw s!"bad corpus cycle line: {l}"
  | _ => throw s!"unknown corpus line: {l}"

def main (args : List String) : IO UInt32 := do
  let mutate := args.contains "--mutation-control"
  let path := (args.filter (· != "--mutation-control")).headD
    "traces/corpus.txt"
  let content ← IO.FS.readFile path
  let lines := content.splitOn "\n" |>.filter (·.length > 0)
  match lines.foldlM (corpusLine mutate) ({} : CorpusAcc) with
  | .ok acc =>
    if mutate then
      IO.eprintln "corpus mutation control FAIL: mutated trace accepted"
      return 1
    IO.println s!"corpus differential: {acc.cycles} cycles, {acc.resets} resets, {acc.perComp.length} components agree (lean step + action bodies = encoder trace); refused-named {acc.refused}"
    for (name, n) in acc.perComp do
      IO.println s!"corpus differential {name}: {n} cycles agree"
    return 0
  | .error msg =>
    if mutate then
      IO.println s!"corpus mutation control: mutated trace rejected naming field: {msg}"
      return 0
    IO.eprintln s!"corpus differential FAIL: {msg}"
    return 1
