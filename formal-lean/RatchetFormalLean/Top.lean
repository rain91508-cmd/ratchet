import RatchetFormalLean.ClSemantics
import RatchetFormalLean.BypassQueue

/-!
Tier 3 step 2 instantiation: `TopCL` hierarchy
(SourceCL → IncrStage → BypassQueueCL<u64, 4>, queue deq
forwarded to the testbench as `send`), flattened over
the general CL semantics core. Binds: source.out →
stage.recv_req, stage.send → queue.enq, top.send →
queue.deq (forwarded interface, the only external
pseudo-action). Derived schedule: source.send_once →
stage.up_process → stage.up_send → testbench deq
(encoder/simulator schedule listing); the bypass enq
inside up_send sequences before the external deq, so a
same-cycle deq can take the just-enqueued value through
the bypass path.

Boundary lags the gate checks: `source.cur` and
`stage.val` auto-commit from their `#[next]` fields at
the next tick's COMMIT; stage req/out slots are
valid+consumed at the boundary in the cycle they were
processed/sent and clear at the next COMMIT.

Encoder leg: corpus specialization base=0, limit=16.
Other base/limit trials are simulator = Lean only.
Payload `Nat`; stage `+1` cannot wrap at gated values.
-/

namespace RatchetFormalLean.Top

open RatchetFormalLean.Cl
open RatchetFormalLean.BypassQueue (deqReady deqPhase)

structure State where
  base : Nat := 0
  limit : Nat := 16
  -- SourceCL
  cur : Nat := 0
  curNext : Next Nat := {}
  -- IncrStage
  val : Nat := 0
  req : Slot Nat := {}
  out : Slot Nat := {}
  valNext : Next Nat := {}
  -- BypassQueueCL<u64, 4> (spike state, incl. ghost hist)
  queue : BypassQueue.State := BypassQueue.init
  -- Cycle input/output: forwarded deq attempt/result.
  inDeq : Bool := false
  outDeq : Option Nat := none

def init (base limit : Nat) : State where
  base := base
  limit := limit

/-- COMMIT across the flattened hierarchy: auto-commits
(source cur, stage val), queue commit, end-of-COMMIT
clearing (next valid bits, consumed stage slots). Commit
blocks access only own fields, so instance order here is
irrelevant by construction (SPEC §6). -/
def commit (s : State) : Exec State :=
  .ok { s with
        cur := s.curNext.autoCommit s.cur,
        curNext := {},
        val := s.valNext.autoCommit s.val,
        valNext := {},
        req := s.req.clearAtCommit,
        out := s.out.clearAtCommit,
        queue := BypassQueue.commit 4 s.queue }

/-- SourceCL.send_once: try_call stage.recv_req
(derived rdy: req slot invalid-or-consumed); on accept,
cur_next := cur + 1. -/
def sendOnceAction : Action State where
  name := "source.send_once"
  summary := { reads := [(0, .stateRead)],
               writes := [(3, .setWrite), (1, .nextWrite)] }
  run s :=
    if s.cur < s.limit then
      match tryCall (fun s => derivedRdy [s.req.freeForSet] [] true)
          (fun s => s.req.set (s.base + s.cur) |>.map fun slot =>
            ({ s with req := slot,
                      curNext := Next.set (s.cur + 1) }, ())) s with
      | .ok (s', _) => .ok s'
      | .error f => .error f
    else .ok s

/-- IncrStage.up_process: consume req, set out/val_next
to v + 1, only while out is invalid (held output blocks
processing; req holds). -/
def upProcessAction : Action State where
  name := "stage.up_process"
  summary := { reads := [(3, .validTest), (3, .peek),
                         (4, .validTest)],
               writes := [(3, .consumeWrite), (4, .setWrite),
                          (5, .nextWrite)] }
  run s :=
    if s.req.valid && !s.out.valid then
      match s.req.consume with
      | .error f => .error f
      | .ok (slot, v) =>
        match s.out.set (v + 1) with
        | .error f => .error f
        | .ok outSlot =>
          .ok { s with req := slot, out := outSlot,
                       valNext := Next.set (v + 1) }
    else .ok s

/-- IncrStage.up_send: try_call queue.enq (guard
count < 4, vis = bypass); on accept consume out. -/
def upSendAction : Action State where
  name := "stage.up_send"
  summary := { reads := [(4, .validTest), (4, .peek),
                         (9, .stateRead)],
               writes := [(4, .consumeWrite), (6, .setWrite),
                          (10, .setWrite)] }
  run s :=
    if s.out.valid then
      match s.out.peek with
      | .error f => .error f
      | .ok v =>
        match tryCall
            (fun s => derivedRdy
              [s.queue.push.isNone || s.queue.bypassed] []
              (s.queue.count < 4))
            (fun s => .ok
              ({ s with queue :=
                  { s.queue with push := some v,
                                 hist := s.queue.hist + 1 } },
               ())) s with
        | .error f => .error f
        | .ok (s', some _) =>
          match s'.out.consume with
          | .error f => .error f
          | .ok (slot, _) => .ok { s' with out := slot }
        | .ok (s', none) => .ok s'
    else .ok s

/-- Forwarded external deq (top.send → queue.deq). -/
def deqAction : Action State where
  name := "testbench(TopCL.send)"
  summary := { reads := [(6, .validTest), (6, .peek),
                         (9, .stateRead)],
               writes := [(7, .setWrite), (8, .setWrite),
                          (10, .setWrite)] }
  run s :=
    if s.inDeq then
      let (q', ret) := deqPhase s.queue true
      .ok { s with queue := q', outDeq := ret }
    else .ok s

def binds : List Bind :=
  [ ⟨"source.out", "stage", "recv_req"⟩,
    ⟨"stage.send", "queue", "enq"⟩,
    ⟨"top.send", "queue", "deq"⟩ ]

/-- Flattened hierarchy component. -/
def component (base limit : Nat) : Component State where
  init := init base limit
  leaves :=
    [ ⟨0, "source.cur", .state, none⟩,
      ⟨1, "source.cur_next", .next, none⟩,
      ⟨2, "stage.val", .state, none⟩,
      ⟨3, "stage.req", .pendingSlot, some .bypass⟩,
      ⟨4, "stage.out", .pendingSlot, some .bypass⟩,
      ⟨5, "stage.val_next", .next, none⟩,
      ⟨6, "queue.push_req", .pendingSlot, some .bypass⟩,
      ⟨7, "queue.pop_req", .pendingSlot, some .bypass⟩,
      ⟨8, "queue.bypassed", .pendingSlot, some .bypass⟩,
      ⟨9, "queue.count", .state, none⟩,
      ⟨10, "queue.hist", .ghost, none⟩ ]
  commit := commit
  actions :=
    [sendOnceAction, upProcessAction, upSendAction, deqAction]
  edges := [(0, 1), (1, 2), (2, 3)]
  order := List.range 4

def step (s : State) (deqAttempt : Bool) : Exec State :=
  tick (component s.base s.limit)
    { s with inDeq := deqAttempt, outDeq := none }

end RatchetFormalLean.Top
