import RatchetFormalLean.CcFifo
import RatchetFormalLean.Arbiter
import RatchetFormalLean.Top

/-!
Tier 3 step 2 differential gate (Lean leg): replay traces
produced by `crates/ratchet-formal/tests/
tier3_semantics_differential.rs` (simulator = encoder
asserted there) through the Lean general-semantics
instantiations and compare acceptance, returns, and
boundary state every cycle. Any disagreement or Lean
fault exits nonzero naming the field.

Trace formats (one event per line; see the Rust harness
for field order):
  cc_fifo:  reset <depth> / cycle <24 ints>
  arbiter:  reset <n> <rr?> <encoder?> / cycle <36 ints>
  top:      reset <base> <limit> <encoder?> / cycle <21 ints>
-/

open RatchetFormalLean

def parseInts (line : String) : List Int :=
  (line.splitOn " ").filterMap String.toInt?

def boolOf (i : Int) : Bool := i != 0
def optOf (i : Int) : Option Nat :=
  if i < 0 then none else some i.toNat
def intOfOpt (o : Option Nat) : Int :=
  o.map Int.ofNat |>.getD (-1)
def intOfBool (b : Bool) : Int := if b then 1 else 0
def intOfOptBool (o : Option Bool) : Int :=
  match o with
  | some b => intOfBool b
  | none => -1

def checkFields (cycle : Nat)
    (expect : List (String × Int × Int)) :
    Except String Unit := do
  for (name, got, want) in expect do
    if got != want then
      throw s!"mismatch cycle {cycle} field {name}: \
        lean={got} trace={want}"

/-! ## CcFifo replay -/

structure CcAcc where
  depth : Nat := 0
  state : CcFifo.State := CcFifo.init 0
  cycles : Nat := 0
  resets : Nat := 0

def ccLine (acc : CcAcc) (line : String) :
    Except String CcAcc := do
  match line.splitOn " " with
  | "reset" :: _ =>
    match parseInts line with
    | [d] => return { depth := d.toNat,
                      state := CcFifo.init d.toNat,
                      cycles := acc.cycles,
                      resets := acc.resets + 1 }
    | _ => throw s!"bad cc reset: {line}"
  | "cycle" :: _ =>
    match parseInts line with
    | [enqAtt, enqVal, deqAtt, peekAtt, flushAtt, clrAtt,
       emptyAtt, fullAtt, usageAtt, enqOk, deqRet, peekRet,
       flushOk, clrOk, emptyRet, fullRet, usageRet, count,
       head, tail, batchLen, batch0, popV, flushV, clrV] =>
      let inp : CcFifo.Input :=
        { enq := if boolOf enqAtt then some enqVal.toNat
                 else none
          deq := boolOf deqAtt, peek := boolOf peekAtt
          flush := boolOf flushAtt, clr := boolOf clrAtt
          empty := boolOf emptyAtt, full := boolOf fullAtt
          usage := boolOf usageAtt }
      match CcFifo.step acc.depth acc.state inp with
      | .error f =>
        throw s!"cc fault cycle {acc.cycles}: {repr f}"
      | .ok s' =>
        checkFields acc.cycles
          [ ("enqOk", intOfBool s'.outEnqOk, enqOk),
            ("deqRet", intOfOpt s'.outDeq, deqRet),
            ("peekRet", intOfOpt s'.outPeek, peekRet),
            ("flushOk", intOfBool s'.outFlushOk, flushOk),
            ("clrOk", intOfBool s'.outClrOk, clrOk),
            ("emptyRet", intOfOptBool s'.outEmpty, emptyRet),
            ("fullRet", intOfOptBool s'.outFull, fullRet),
            ("usageRet", intOfOpt s'.outUsage, usageRet),
            ("count", s'.count, count),
            ("head", s'.head, head),
            ("tail", s'.tail, tail),
            ("batchLen", s'.pushBatch.len, batchLen),
            ("batch0", intOfOpt s'.pushBatch.entries.head?,
              batch0),
            ("popV", intOfBool s'.popReq.valid, popV),
            ("flushV", intOfBool s'.flushReq.valid, flushV),
            ("clrV", intOfBool s'.clrReq.valid, clrV) ]
        return { acc with state := s',
                          cycles := acc.cycles + 1 }
    | _ => throw s!"bad cc cycle: {line}"
  | _ => throw s!"unknown cc line: {line}"

/-! ## Arbiter replay -/

structure ArbAcc where
  n : Nat := 0
  state : Arbiter.State := Arbiter.init .fixedPriority
  cycles : Nat := 0
  resets : Nat := 0

def arbLine (acc : ArbAcc) (line : String) :
    Except String ArbAcc := do
  match line.splitOn " " with
  | "reset" :: _ =>
    match parseInts line with
    | [n, rr, _enc] =>
      let policy := if boolOf rr then Arbiter.Policy.roundRobin
                    else Arbiter.Policy.fixedPriority
      return { n := n.toNat, state := Arbiter.init policy,
               cycles := acc.cycles,
               resets := acc.resets + 1 }
    | _ => throw s!"bad arb reset: {line}"
  | "cycle" :: _ =>
    match parseInts line with
    | [ready, a0, a1, a2, a3, v0, v1, v2, v3,
       ok0, ok1, ok2, ok3, rv0, rv1, rv2, rv3,
       rc0, rc1, rc2, rc3, rp0, rp1, rp2, rp3,
       rr, rrNextV, rrNextVal, sinkCount, sinkLast,
       sinkReqV, sinkReqP] =>
      let atts : List (Bool × Int) :=
        [(boolOf a0, v0), (boolOf a1, v1),
         (boolOf a2, v2), (boolOf a3, v3)]
      let inp : Arbiter.Input :=
        { recv := fun i =>
            match atts[i]? with
            | some (true, v) => some v.toNat
            | _ => none
          sinkReady := boolOf ready }
      match Arbiter.step acc.n acc.state inp with
      | .error f =>
        throw s!"arb fault cycle {acc.cycles}: {repr f}"
      | .ok s' =>
        let oks := [ok0, ok1, ok2, ok3]
        let rvs := [rv0, rv1, rv2, rv3]
        let rcs := [rc0, rc1, rc2, rc3]
        let rps := [rp0, rp1, rp2, rp3]
        let mut fields : List (String × Int × Int) := []
        for i in List.range 4 do
          fields := fields ++
            [ (s!"recvOk[{i}]", intOfBool (s'.outRecvOk i),
               oks[i]!),
              (s!"reqValid[{i}]",
               intOfBool (s'.req i).valid, rvs[i]!),
              (s!"reqConsumed[{i}]",
               intOfBool (s'.req i).consumed, rcs[i]!),
              (s!"reqPayload[{i}]",
               if (s'.req i).valid then
                 intOfOpt (s'.req i).payload else -1,
               rps[i]!) ]
        checkFields acc.cycles (fields ++
          [ ("rrPtr", (s'.rrPtr : Int), rr),
            ("rrNextV", intOfBool s'.rrPtrNext.valid,
             rrNextV),
            ("rrNextVal", intOfOpt s'.rrPtrNext.value,
             rrNextVal),
            ("sinkCount", (s'.sinkCount : Int), sinkCount),
            ("sinkLast", (s'.sinkLast : Int), sinkLast),
            ("sinkReqV", intOfBool s'.sinkReq.valid,
             sinkReqV),
            ("sinkReqP",
             if s'.sinkReq.valid then
               intOfOpt s'.sinkReq.payload else -1,
             sinkReqP) ])
        return { acc with state := s',
                          cycles := acc.cycles + 1 }
    | _ => throw s!"bad arb cycle: {line}"
  | _ => throw s!"unknown arb line: {line}"

/-! ## Top replay -/

structure TopAcc where
  state : Top.State := Top.init 0 16
  cycles : Nat := 0
  resets : Nat := 0

def topLine (acc : TopAcc) (line : String) :
    Except String TopAcc := do
  match line.splitOn " " with
  | "reset" :: _ =>
    match parseInts line with
    | [base, limit, _enc] =>
      return { state := Top.init base.toNat limit.toNat,
               cycles := acc.cycles,
               resets := acc.resets + 1 }
    | _ => throw s!"bad top reset: {line}"
  | "cycle" :: _ =>
    match parseInts line with
    | [deqAtt, deqRet, cur, curNextV, curNextVal, val,
       reqV, reqC, reqP, outV, outC, outP, valNextV,
       valNextVal, qcount, qhead, qtail, pushV, popV,
       bypV, hist] =>
      match Top.step acc.state (boolOf deqAtt) with
      | .error f =>
        throw s!"top fault cycle {acc.cycles}: {repr f}"
      | .ok s' =>
        checkFields acc.cycles
          [ ("deqRet", intOfOpt s'.outDeq, deqRet),
            ("cur", s'.cur, cur),
            ("curNextV", intOfBool s'.curNext.valid,
             curNextV),
            ("curNextVal", intOfOpt s'.curNext.value,
             curNextVal),
            ("val", s'.val, val),
            ("reqV", intOfBool s'.req.valid, reqV),
            ("reqC", intOfBool s'.req.consumed, reqC),
            ("reqP", if s'.req.valid then
               intOfOpt s'.req.payload else -1, reqP),
            ("outV", intOfBool s'.out.valid, outV),
            ("outC", intOfBool s'.out.consumed, outC),
            ("outP", if s'.out.valid then
               intOfOpt s'.out.payload else -1, outP),
            ("valNextV", intOfBool s'.valNext.valid,
             valNextV),
            ("valNextVal", intOfOpt s'.valNext.value,
             valNextVal),
            ("qcount", s'.queue.count, qcount),
            ("qhead", s'.queue.head, qhead),
            ("qtail", s'.queue.tail, qtail),
            ("pushV", intOfBool s'.queue.push.isSome, pushV),
            ("popV", intOfBool s'.queue.pop, popV),
            ("bypV", intOfBool s'.queue.bypassed, bypV),
            ("hist", s'.queue.hist, hist) ]
        return { acc with state := s',
                          cycles := acc.cycles + 1 }
    | _ => throw s!"bad top cycle: {line}"
  | _ => throw s!"unknown top line: {line}"

def replay {α : Type} (name path : String) (initAcc : α)
    (stepLine : α → String → Except String α)
    (summary : α → String) : IO UInt32 := do
  let content ← IO.FS.readFile path
  let lines := content.splitOn "\n" |>.filter (·.length > 0)
  match lines.foldlM stepLine initAcc with
  | .ok acc =>
    IO.println s!"semantics differential {name}: {summary acc} agree (lean step = trace)"
    return 0
  | .error msg =>
    IO.eprintln s!"semantics differential {name} FAIL: {msg}"
    return 1

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "traces"
  let r1 ← replay "cc_fifo" s!"{dir}/cc_fifo.txt"
    ({} : CcAcc) ccLine
    (fun a => s!"{a.cycles} cycles, {a.resets} resets")
  if r1 != 0 then return r1
  let r2 ← replay "arbiter" s!"{dir}/arbiter.txt"
    ({} : ArbAcc) arbLine
    (fun a => s!"{a.cycles} cycles, {a.resets} resets")
  if r2 != 0 then return r2
  replay "top" s!"{dir}/top.txt"
    ({} : TopAcc) topLine
    (fun a => s!"{a.cycles} cycles, {a.resets} resets")
