import RatchetFormalLean.ClSemantics

/-!
Tier 3 step 2 instantiation: `CcFifoCL<T, DEPTH>`
(PULP cc_fifo, FallThrough = 0) over the general CL
semantics core. Batch component: `push_batch` is a
`PendingBatch<T, 1>` drained in `#[commit]`, enq is
`vis = pipe` so the external schedule is
clr → deq → empty → flush → full → peek → enq → usage
(encoder/simulator schedule listing), and a same-cycle
deq/peek never sees the same-cycle push. Flush/clr are
synchronous claims applied at the next COMMIT: claimed
push discarded (still written to storage, pointers reset),
same-cycle pop return already delivered.

Abstractions: payload `Nat` for `u64` (no arithmetic);
head/tail/count `Nat` (wrap unreachable at gated depths);
poison data slots are `Option Nat`, reading one faults
`poisonRead`. Differentially gated: simulator = encoder
= this step (see `docs/FORMAL_TIER3_SEMANTICS.md`).
-/

namespace RatchetFormalLean.CcFifo

open RatchetFormalLean.Cl

structure State where
  data : Nat → Option Nat
  head : Nat := 0
  tail : Nat := 0
  count : Nat := 0
  pushBatch : Batch Nat
  popReq : Slot Unit := {}
  flushReq : Slot Unit := {}
  clrReq : Slot Unit := {}
  -- Cycle inputs (attempts) and observable outputs.
  inEnq : Option Nat := none
  inDeq : Bool := false
  inPeek : Bool := false
  inFlush : Bool := false
  inClr : Bool := false
  inEmpty : Bool := false
  inFull : Bool := false
  inUsage : Bool := false
  outEnqOk : Bool := false
  outDeq : Option Nat := none
  outPeek : Option Nat := none
  outFlushOk : Bool := false
  outClrOk : Bool := false
  outEmpty : Option Bool := none
  outFull : Option Bool := none
  outUsage : Option Nat := none

def init (_depth : Nat) : State where
  data := fun _ => none
  pushBatch := { cap := 1 }

def update (f : Nat → Option Nat) (i : Nat) (v : Option Nat) :
    Nat → Option Nat :=
  fun j => if j = i then v else f j

/-- `#[commit] up_state`, then end-of-COMMIT clearing of
consumed slots. The batch is drained here every tick, so
occupancy at ONCE start is always 0 in this component. -/
def commit (depth : Nat) (s : State) : Exec State :=
  let (flushReq, flushed) := s.flushReq.tryConsume
  let (clrReq, cleared) := s.clrReq.tryConsume
  let (popReq, pop) := s.popReq.tryConsume
  let (pushBatch, drained) := s.pushBatch.drain
  let pushed := drained.getLast?
  let s1 : State :=
    { s with flushReq, clrReq, popReq, pushBatch }
  let s2 : State :=
    if flushed.isSome || cleared.isSome then
      let data := match pushed with
        | some v => update s1.data s1.tail (some v)
        | none => s1.data
      { s1 with data, head := 0, tail := 0, count := 0 }
    else
      let (sA, pushed') :=
        if pop.isSome then
          if 0 < s1.count then
            ({ s1 with
               head := if s1.head + 1 = depth then 0
                       else s1.head + 1,
               count := s1.count - 1 }, pushed)
          else (s1, none)
        else (s1, pushed)
      match pushed' with
      | some v =>
        { sA with data := update sA.data sA.tail (some v),
                  tail := if sA.tail + 1 = depth then 0
                          else sA.tail + 1,
                  count := sA.count + 1 }
      | none => sA
  .ok { s2 with popReq := s2.popReq.clearAtCommit,
                flushReq := s2.flushReq.clearAtCommit,
                clrReq := s2.clrReq.clearAtCommit }

/-! Callee bodies, each executed through `tryCall` with
derived readiness at its schedule point. -/

def clrAction : Action State where
  name := "testbench(CcFifoCL.clr)"
  summary := { writes := [(6, .setWrite)] }
  run s :=
    if s.inClr then
      match tryCall (fun s => derivedRdy [s.clrReq.freeForSet] [] true)
          (fun s => s.clrReq.set () |>.map fun slot =>
            ({ s with clrReq := slot }, ())) s with
      | .ok (s', ok) => .ok { s' with outClrOk := ok.isSome }
      | .error f => .error f
    else .ok s

def deqAction : Action State where
  name := "testbench(CcFifoCL.deq)"
  summary := { reads := [(2, .stateRead), (3, .lenTest), (3, .peek)],
               writes := [(4, .setWrite)] }
  run s :=
    if s.inDeq then
      match tryCall (fun s => derivedRdy [s.popReq.freeForSet] []
            (0 < s.count))
          (fun s => do
            let slot ← s.popReq.set ()
            let v ← if 0 < s.count then
                      match s.data s.head with
                      | some v => .ok v
                      | none => .error .poisonRead
                    else s.pushBatch.get 0
            return ({ s with popReq := slot }, v)) s with
      | .ok (s', ret) => .ok { s' with outDeq := ret }
      | .error f => .error f
    else .ok s

def emptyAction : Action State where
  name := "testbench(CcFifoCL.empty)"
  run s := .ok { s with outEmpty :=
    if s.inEmpty then some (s.count = 0) else none }

def flushAction : Action State where
  name := "testbench(CcFifoCL.flush)"
  summary := { writes := [(5, .setWrite)] }
  run s :=
    if s.inFlush then
      match tryCall (fun s => derivedRdy [s.flushReq.freeForSet] [] true)
          (fun s => s.flushReq.set () |>.map fun slot =>
            ({ s with flushReq := slot }, ())) s with
      | .ok (s', ok) => .ok { s' with outFlushOk := ok.isSome }
      | .error f => .error f
    else .ok s

def fullAction (depth : Nat) : Action State where
  name := "testbench(CcFifoCL.full)"
  run s := .ok { s with outFull :=
    if s.inFull then some (s.count = depth) else none }

def peekAction : Action State where
  name := "testbench(CcFifoCL.peek)"
  summary := { reads := [(2, .stateRead), (3, .lenTest), (3, .peek)] }
  run s :=
    if s.inPeek then
      match tryCall (fun _ => derivedRdy [] [] (0 < s.count))
          (fun s =>
            (if 0 < s.count then
               match s.data s.head with
               | some v => .ok (s, v)
               | none => .error .poisonRead
             else (s.pushBatch.get 0).map fun v => (s, v))) s with
      | .ok (s', ret) => .ok { s' with outPeek := ret }
      | .error f => .error f
    else .ok s

/-- enq, `vis = pipe`: sequenced after deq/peek batch
readers by the vis edges below. -/
def enqAction (depth : Nat) : Action State where
  name := "testbench(CcFifoCL.enq)"
  summary := { reads := [(2, .stateRead), (3, .lenTest)],
               writes := [(3, .batchPush)] }
  run s :=
    match s.inEnq with
    | none => .ok s
    | some v =>
      match tryCall
          (fun s => derivedRdy [] [s.pushBatch.roomFor 1]
            (s.count < depth))
          (fun s => s.pushBatch.push v |>.map fun b =>
            ({ s with pushBatch := b }, ())) s with
      | .ok (s', ok) => .ok { s' with outEnqOk := ok.isSome }
      | .error f => .error f

def usageAction : Action State where
  name := "testbench(CcFifoCL.usage)"
  run s := .ok { s with outUsage :=
    if s.inUsage then some s.count else none }

/-- Flattened component: leaf census, commit, external
pseudo-actions in derived schedule order. -/
def component (depth : Nat) : Component State where
  init := init depth
  leaves :=
    [ ⟨0, "data", .state, none⟩,
      ⟨1, "head", .state, none⟩,
      ⟨2, "count", .state, none⟩,
      ⟨3, "push_batch", .pendingBatch, some .pipe⟩,
      ⟨4, "pop_req", .pendingSlot, some .bypass⟩,
      ⟨5, "flush_req", .pendingSlot, some .bypass⟩,
      ⟨6, "clr_req", .pendingSlot, some .bypass⟩ ]
  commit := commit depth
  actions :=
    [clrAction, deqAction, emptyAction, flushAction,
     fullAction depth, peekAction, enqAction depth,
     usageAction]
  edges := visEdges
    [clrAction, deqAction, emptyAction, flushAction,
     fullAction depth, peekAction, enqAction depth,
     usageAction] 3 .pipe
  order := List.range 8

structure Input where
  enq : Option Nat := none
  deq : Bool := false
  peek : Bool := false
  flush : Bool := false
  clr : Bool := false
  empty : Bool := false
  full : Bool := false
  usage : Bool := false
deriving Repr

/-- One tick with the given attempts; outputs land in the
returned state's `out*` fields. -/
def step (depth : Nat) (s : State) (inp : Input) :
    Exec State :=
  tick (component depth)
    { s with inEnq := inp.enq, inDeq := inp.deq,
             inPeek := inp.peek, inFlush := inp.flush,
             inClr := inp.clr, inEmpty := inp.empty,
             inFull := inp.full, inUsage := inp.usage,
             outEnqOk := false, outDeq := none,
             outPeek := none, outFlushOk := false,
             outClrOk := false, outEmpty := none,
             outFull := none, outUsage := none }

end RatchetFormalLean.CcFifo
