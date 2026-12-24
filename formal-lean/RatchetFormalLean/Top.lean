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

/-- Hierarchy snapshot binding for the forwarded `send`
interface: the state at the queue-deq schedule point,
after COMMIT and the three internal flattened actions
(source send, stage process, stage send / bypass enq),
before the external deq pseudo-action. This is the
`pre` snapshot for the callee (BypassQueue deq) contract
at the forwarded site; `post` is the tick boundary state
after `deqAction`. Generic in `base`/`limit`: they are
state fields carried through the snapshot, not parameters
of the queue contract. -/
def preSend (s : State) : Exec State :=
  match commit { s with inDeq := true, outDeq := none } with
  | .ok s' =>
    execActions [sendOnceAction, upProcessAction, upSendAction] s'
  | .error f => .error f

/-- Tick decomposition at the forwarded interface: a
`send` tick is exactly the pre-send snapshot followed by
the deq pseudo-action (or the same fault, earlier). -/
theorem step_deq_decomp (s : State) :
    step s true =
      match preSend s with
      | .ok pre => deqAction.run pre
      | .error f => .error f := by
  unfold step tick component preSend execSchedule
  have horder :
      (List.range 4).filterMap
          (fun x =>
            [sendOnceAction, upProcessAction, upSendAction,
              deqAction][x]?) =
        [sendOnceAction, upProcessAction, upSendAction,
          deqAction] := rfl
  rw [horder]
  cases hc : commit { s with inDeq := true, outDeq := none } with
  | error f => simp [hc]
  | ok s0 =>
    simp only [hc]
    cases h1 : sendOnceAction.run s0 with
    | error f => simp [execActions, h1]
    | ok s1 =>
      cases h2 : upProcessAction.run s1 with
      | error f => simp [execActions, h1, h2]
      | ok s2 =>
        cases h3 : upSendAction.run s2 with
        | error f => simp [execActions, h1, h2, h3]
        | ok s3 => cases h4 : deqAction.run s3 <;> simp [execActions, h1, h2, h3, h4]

/-- Snapshot decomposition: COMMIT, then the three
internal actions in schedule order. -/
theorem preSend_decomp {s pre : State}
    (h : preSend s = .ok pre) :
    ∃ s0 s1 s2,
      commit { s with inDeq := true, outDeq := none } = .ok s0 ∧
      sendOnceAction.run s0 = .ok s1 ∧
      upProcessAction.run s1 = .ok s2 ∧
      upSendAction.run s2 = .ok pre := by
  unfold preSend at h
  cases hc : commit { s with inDeq := true, outDeq := none } with
  | error f => simp [hc] at h
  | ok s0 =>
    simp only [hc] at h
    cases h1 : sendOnceAction.run s0 with
    | error f => simp [execActions, h1] at h
    | ok s1 =>
      cases h2 : upProcessAction.run s1 with
      | error f => simp [execActions, h1, h2] at h
      | ok s2 =>
        cases h3 : upSendAction.run s2 with
        | error f => simp [execActions, h1, h2, h3] at h
        | ok s3 =>
          simp [execActions, h1, h2, h3] at h
          subst h
          refine ⟨s0, s1, s2, ?_, h1, h2, h3⟩
          simp [commit] at hc ⊢

theorem sendOnce_preserves {s s' : State}
    (h : sendOnceAction.run s = .ok s') :
    s'.inDeq = s.inDeq ∧ s'.base = s.base ∧
      s'.limit = s.limit ∧ s'.queue = s.queue := by
  by_cases hcur : s.cur < s.limit
  · by_cases hrdy : s.req.freeForSet = true
    · cases hset : s.req.set (s.base + s.cur) with
      | error f =>
        simp [sendOnceAction, tryCall, derivedRdy, Except.map,
          hcur, hrdy, hset] at h
      | ok slot =>
        simp [sendOnceAction, tryCall, derivedRdy, Except.map,
          hcur, hrdy, hset] at h
        subst h; exact ⟨rfl, rfl, rfl, rfl⟩
    · simp [sendOnceAction, tryCall, derivedRdy, hcur, hrdy] at h
      obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
  · simp [sendOnceAction, hcur] at h
    subst h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem upProcess_preserves {s s' : State}
    (h : upProcessAction.run s = .ok s') :
    s'.inDeq = s.inDeq ∧ s'.base = s.base ∧
      s'.limit = s.limit ∧ s'.queue = s.queue := by
  by_cases hcond : s.req.valid = true ∧ s.out.valid = false
  · cases hcons : s.req.consume with
    | error f => simp [upProcessAction, hcond.1, hcond.2, hcons] at h
    | ok p =>
      obtain ⟨slot, v⟩ := p
      cases hset : s.out.set (v + 1) with
      | error f =>
        simp [upProcessAction, hcond.1, hcond.2, hcons, hset] at h
      | ok outSlot =>
        simp [upProcessAction, hcond.1, hcond.2, hcons, hset] at h
        subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  · have hcond' : ¬ (s.req.valid = true ∧
        s.out.valid = false) := hcond
    simp [upProcessAction, hcond'] at h
    subst h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- up_send either leaves the queue untouched or performs
exactly the BypassQueue enq phase update (push set,
ghost hist + 1) under the enq guard. -/
theorem upSend_preserves {s s' : State}
    (h : upSendAction.run s = .ok s') :
    s'.inDeq = s.inDeq ∧ s'.base = s.base ∧
      s'.limit = s.limit ∧
      (s'.queue = s.queue ∨
        ∃ v, s.queue.count < 4 ∧
          s'.queue = { s.queue with
            push := some v, hist := s.queue.hist + 1 }) := by
  by_cases hout : s.out.valid = true
  · cases hpeek : s.out.peek with
    | error f => simp [upSendAction, hout, hpeek] at h
    | ok v =>
      by_cases hrdy :
          ((s.queue.push.isNone || s.queue.bypassed) &&
            (s.queue.count < 4)) = true
      · have hrdy' : (s.queue.push = none ∨
            s.queue.bypassed = true) ∧
            s.queue.count < 4 := by
          simpa using hrdy
        have hcount : s.queue.count < 4 := hrdy'.2
        cases hcons : s.out.consume with
        | error f =>
          simp [upSendAction, tryCall, derivedRdy, hout, hpeek,
            hrdy', hcons] at h
        | ok p =>
          obtain ⟨slot, w⟩ := p
          simp [upSendAction, tryCall, derivedRdy, hout, hpeek,
            hrdy', hcons] at h
          subst h
          exact ⟨rfl, rfl, rfl, Or.inr ⟨v, hcount, rfl⟩⟩
      · have hrdy' : ¬ ((s.queue.push = none ∨
            s.queue.bypassed = true) ∧
            s.queue.count < 4) := by
          simpa using hrdy
        simp [upSendAction, tryCall, derivedRdy, hout, hpeek,
          hrdy'] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
  · simp [upSendAction, hout] at h
    subst h; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩

/-- The pre-send snapshot carries the forwarded attempt
and the hierarchy parameters unchanged, for any
base/limit. -/
theorem preSend_preserves {s pre : State}
    (h : preSend s = .ok pre) :
    pre.inDeq = true ∧ pre.base = s.base ∧
      pre.limit = s.limit := by
  obtain ⟨s0, s1, s2, hc, h1, h2, h3⟩ := preSend_decomp h
  have h0 : s0.inDeq = true ∧ s0.base = s.base ∧
      s0.limit = s.limit := by
    simp [commit] at hc
    subst hc; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨a1, b1, c1, -⟩ := sendOnce_preserves h1
  obtain ⟨a2, b2, c2, -⟩ := upProcess_preserves h2
  obtain ⟨a3, b3, c3, -⟩ := upSend_preserves h3
  exact ⟨by rw [a3, a2, a1]; exact h0.1,
    by rw [b3, b2, b1]; exact h0.2.1,
    by rw [c3, c2, c1]; exact h0.2.2⟩

/-- The queue invariant at the boundary transports to the
pre-send snapshot, with pop/bypassed clear: COMMIT
clears them, source/stage actions do not touch the
queue, and up_send is the enq phase. So the callee
invariant assumed by the forwarded-deq VC is reachable,
not vacuous. -/
theorem preSend_queueInvariant {s pre : State}
    (hI : BypassQueue.QueueInvariant 4 s.queue)
    (h : preSend s = .ok pre) :
    BypassQueue.QueueInvariant 4 pre.queue ∧
      pre.queue.pop = false ∧ pre.queue.bypassed = false := by
  obtain ⟨s0, s1, s2, hc, h1, h2, h3⟩ := preSend_decomp h
  obtain ⟨-, -, -, hq1⟩ := sendOnce_preserves h1
  obtain ⟨-, -, -, hq2⟩ := upProcess_preserves h2
  obtain ⟨-, -, -, hq3⟩ := upSend_preserves h3
  have hs0q : s0.queue = BypassQueue.commit 4 s.queue := by
    simp [commit] at hc; subst hc; rfl
  obtain ⟨h0I, h0push, h0pop, h0byp, h0hist⟩ :=
    BypassQueue.commit_spec 4 (by omega) s.queue hI
  have hs2q : s2.queue = BypassQueue.commit 4 s.queue := by
    rw [hq2, hq1, hs0q]
  cases hq3 with
  | inl hq =>
    rw [hq, hs2q]
    exact ⟨h0I, h0pop, h0byp⟩
  | inr hup =>
    obtain ⟨v, hcount, hq⟩ := hup
    have hcount2 : s2.queue.count < 4 := hcount
    have henq : pre.queue =
        (BypassQueue.enqPhase 4 s2.queue (some v)).1 := by
      simp [BypassQueue.enqPhase, hcount2, hq]
    rw [henq]
    have hI2 : BypassQueue.QueueInvariant 4 s2.queue := by
      rw [hs2q]; exact h0I
    obtain ⟨hI', hpop', hbyp'⟩ :=
      BypassQueue.enqPhase_inv 4 s2.queue (some v) hI2
        (by rw [hs2q]; exact h0push)
        (by rw [hs2q]; exact h0pop)
        (by rw [hs2q]; exact h0byp)
        (by rw [hs2q]; exact h0hist)
    exact ⟨hI', hpop', hbyp'⟩

end RatchetFormalLean.Top
