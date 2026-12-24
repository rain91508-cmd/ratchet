import RatchetFormalLean.ClSemantics

/-!
Tier 3 step 2 instantiation: `ArbiterCL<T, N>` (family
component) bound to a `SinkCL` downstream, over the
general CL semantics core. Family: one `recv[i]` callee
entry per requester, `vis = bypass`, so external recv
pseudo-actions sequence before the `#[once] arbitrate`
block (encoder/simulator schedule: recv[0..N-1] →
arbitrate). Policy is plain config (fixed-priority /
round-robin); round-robin state `rr_ptr` updates through
`rr_ptr_next` auto-commit, so the boundary `rr_ptr` lags
the arbitrate choice by one tick — the differential gate
checks exactly that. Selected requester holds until the
downstream accepts; `rr_ptr` does not advance on a failed
send.

Downstream sink is modeled in-state (ready is a per-cycle
environment input poked before the tick, as the harness
does; sink req slot / count / last are boundary state).
Encoder leg: corpus specialization is fixed-priority with
downstream readiness as environment inputs; round-robin
trials are simulator = Lean only, named as such.

Abstractions: payload `Nat`; sink log abstracted to
count/last (log contents are count/last history, checked
in Rust acceptance tests, not here).
-/

namespace RatchetFormalLean.Arbiter

open RatchetFormalLean.Cl

inductive Policy where
  | fixedPriority
  | roundRobin
deriving DecidableEq, Repr

structure State where
  req : Nat → Slot Nat
  rrPtr : Nat := 0
  rrPtrNext : Next Nat := {}
  policy : Policy := .fixedPriority
  -- Downstream sink (bound caller target).
  sinkReady : Bool := true
  sinkReq : Slot Nat := {}
  sinkCount : Nat := 0
  sinkLast : Nat := 0
  -- Cycle inputs/outputs.
  inRecv : Nat → Option Nat := fun _ => none
  outRecvOk : Nat → Bool := fun _ => false

def init (policy : Policy) : State where
  req := fun _ => {}
  policy := policy

def updateReq (f : Nat → Slot Nat) (i : Nat)
    (v : Slot Nat) : Nat → Slot Nat :=
  fun j => if j = i then v else f j

/-- COMMIT: auto-commit `rr_ptr := rr_ptr_next` iff valid
(clearing the next valid bit), sink commit logs its req,
end-of-COMMIT clearing of consumed slots (arbiter req
family and sink req). Commit blocks access only own
fields, so arbiter/sink commit order is irrelevant. -/
def commit (n : Nat) (s : State) : Exec State :=
  let rrPtr := s.rrPtrNext.autoCommit s.rrPtr
  let (sinkReq, logged) := s.sinkReq.tryConsume
  let s1 : State :=
    { s with rrPtr, rrPtrNext := {},
             sinkReq := sinkReq.clearAtCommit,
             sinkCount := s.sinkCount +
               (if logged.isSome then 1 else 0),
             sinkLast := logged.getD s.sinkLast }
  .ok { s1 with req := fun i =>
          if i < n then (s1.req i).clearAtCommit
          else s1.req i }

/-- `recv[i]` external pseudo-action, `vis = bypass`.
Derived readiness: slot invalid-or-consumed. -/
def recvAction (i : Nat) : Action State where
  name := s!"testbench(ArbiterCL.recv[{i}])"
  summary := { writes := [(i, .setWrite)] }
  run s :=
    match s.inRecv i with
    | none => .ok s
    | some v =>
      match tryCall
          (fun s => derivedRdy [(s.req i).freeForSet] [] true)
          (fun s => (s.req i).set v |>.map fun slot =>
            ({ s with req := updateReq s.req i slot }, ())) s with
      | .ok (s', ok) =>
        .ok { s' with outRecvOk :=
                fun j => if j = i then ok.isSome
                         else s'.outRecvOk j }
      | .error f => .error f

/-- Downstream send readiness: sink guard `ready` and
derived slot-free conjunct. -/
def sendRdy (s : State) : Bool :=
  derivedRdy [s.sinkReq.freeForSet] [] s.sinkReady

/-- Scan from `start`, wrapping: first valid requester
wins; send attempted once; break either way. -/
def arbitrateScan (n : Nat) (s : State) (start k : Nat) :
    Exec State :=
  if k < n then
    let i := (start + k) % n
    if (s.req i).valid then
      match (s.req i).peek with
      | .error f => .error f
      | .ok v =>
        match tryCall sendRdy
            (fun s => s.sinkReq.set v |>.map fun slot =>
              ({ s with sinkReq := slot }, ())) s with
        | .error f => .error f
        | .ok (s', some _) =>
          match (s'.req i).consume with
          | .error f => .error f
          | .ok (slot, _) =>
            .ok { s' with req := updateReq s'.req i slot,
                          rrPtrNext := Next.set ((i + 1) % n) }
        | .ok (s', none) => .ok s'
    else arbitrateScan n s start (k + 1)
  else .ok s
termination_by n - k

def arbitrateAction (n : Nat) : Action State where
  name := "ArbiterCL.arbitrate"
  summary :=
    { reads := (List.range n).map (fun i => (i, .validTest)),
      writes := (List.range n).map (fun i => (i, .consumeWrite)) ++
        [(n, .nextWrite)] }
  run s :=
    let start := match s.policy with
      | .fixedPriority => 0
      | .roundRobin => s.rrPtr
    arbitrateScan n s start 0

/-- Flattened component (arbiter + bound sink): family
leaf ids 0..n-1, `rr_ptr_next` leaf n, sink leaves after. -/
def component (n : Nat) (policy : Policy) : Component State where
  init := init policy
  leaves :=
    (List.range n).map (fun i =>
      ⟨i, s!"req[{i}]", .pendingSlot, some .bypass⟩) ++
    [ ⟨n, "rr_ptr_next", .next, none⟩,
      ⟨n + 1, "rr_ptr", .state, none⟩,
      ⟨n + 2, "sink.req", .pendingSlot, none⟩,
      ⟨n + 3, "sink.count", .state, none⟩ ]
  commit := commit n
  actions :=
    (List.range n).map recvAction ++ [arbitrateAction n]
  edges := (List.range n).map (fun i => (i, n))
  order := List.range (n + 1)

structure Input where
  recv : Nat → Option Nat := fun _ => none
  sinkReady : Bool := true

def step (n : Nat) (s : State) (inp : Input) : Exec State :=
  tick (component n s.policy)
    { s with inRecv := inp.recv, sinkReady := inp.sinkReady,
             outRecvOk := fun _ => false }

end RatchetFormalLean.Arbiter
