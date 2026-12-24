/-!
Tier 3 step 2: general CL semantics core.

Formal tick definition for the CL language (SPEC §1, §3–§6),
parameterized so a corpus component instantiates it by
declaring its leaf census, its actions with derived-summary
shapes, and its commit function. This module defines the
language machinery only; component bodies live in the
instantiation modules (`CcFifo`, `Arbiter`, `Top`), which are
differentially gated against the Rust simulator and the
formal encoder (see `docs/FORMAL_TIER3_SEMANTICS.md`).

Modeled, per SPEC:
- field classes: `#[state]`, `#[pending]` slot, pending
  batch, `#[next]`, `#[ghost]`, plain config;
- pending slot two-bit lifecycle (valid / consumed are
  independent; consume is a claim, cleared at end of
  COMMIT; set on valid-unconsumed faults, set on
  valid-consumed starts a new lifecycle);
- pending batch occupancy as control state, persist until
  drained/cleared, no COMMIT clearing;
- `Next<T>` valid bit, auto-commit before `#[commit]`,
  valid bits cleared at end of COMMIT;
- derived readiness (§3): set-write slots invalid-or-
  consumed ∧ batch room ∧ explicit guard; `try_call`
  rejection has no side effects, `call` on not-ready faults;
- visibility classes (§1/§5): `bypass` sequences the setter
  before every other toucher, `pipe` after; observable
  pairs stated over read kinds (§4);
- schedule as a DAG (derived RAW edges + vis edges +
  accepted witnesses); execution is a linear extension;
  unordered actions are independent by ambiguity rejection
  (the invariance theorem over extensions is step 8 of the
  Tier 3 plan, not claimed here);
- tick = COMMIT (auto-commit, then commit blocks, then
  clear consumed slots / next valid bits) then ONCE actions
  in schedule order; boundary state is after ONCE, before
  the next tick's COMMIT, so pending/next/ghost values set
  this cycle are visible in the boundary state;
- hierarchy flattening: instance leaf ids are qualified by
  an instance offset, bind resolves a caller field to the
  target callee action in the flattened action list;
  forwarded interfaces are the only external actions;
- faults as named outcomes (`Fault`), never silent
  undefined behavior: slot lifecycle, batch full, call
  not ready, poison read, index out of bounds, arithmetic
  fault classes (div-zero / overflow are named here; the
  arithmetic semantics that raises them is the encoder's
  obligation classes, abstracted at this layer).

Abstracted at this layer (named exclusions):
- payload arithmetic and widths: payloads are the
  instantiation's type (corpus instantiations use `Nat`
  for `u64` payloads with no arithmetic, or small values
  where `+1` cannot wrap); `Bits<N>` masking, float, and
  blackbox/FFI bodies are not modeled;
- reset tick: boundary state starts at field defaults
  (matching the encoder assumption); generated reset is
  `init` re-application, not a modeled tick;
- probe force/release, latency units, parallel execution
  (observably equivalent to serial by SPEC §6);
- elaboration itself: summaries, ambiguity rejection, and
  schedule derivation are inputs to this semantics (the
  derived DAG), not re-derived here. VC generation over
  this semantics is Tier 3 step 3.

Trusted base: Lean kernel + this encoding, differentially
gated per instantiation. Lean core only.
-/

namespace RatchetFormalLean.Cl

/-! ## Faults: named outcomes -/

/-- Hard-error classes of the CL semantics. A faulting
action aborts the tick; post-fault state is not part of
the semantics (SPEC §6 parallel-execution note states the
same for the simulator). -/
inductive Fault where
  | slotSetValidUnconsumed
  | slotConsumeInvalid
  | slotConsumeTwice
  | slotPeekInvalid
  | slotPeekMutConsumed
  | batchFull
  | batchIndexOob
  | nextPeekInvalid
  | callNotReady
  | poisonRead
  | indexOob
  | divZero
  | overflow
  | assertFailed
deriving DecidableEq, Repr

/-- Action execution result: new state or a named fault. -/
abbrev Exec (σ : Type) := Except Fault σ

/-! ## Field classes and leaf census -/

/-- Storage field classes (SPEC §1). -/
inductive FieldClass where
  | state
  | pendingSlot
  | pendingBatch
  | next
  | ghost
  | config
deriving DecidableEq, Repr

/-- Visibility class of a pending slot/batch (SPEC §1):
whether same-cycle readers see the new value (`bypass`)
or the carried-over one (`pipe`). -/
inductive Vis where
  | bypass
  | pipe
deriving DecidableEq, Repr

/-- A census leaf. `id` is unique in the flattened
hierarchy; `path` is the qualified name (`queue.count`). -/
structure Leaf where
  id : Nat
  path : String
  cls : FieldClass
  vis : Option Vis := none
deriving Repr

/-! ## Pending slot lifecycle (SPEC §1)

Two independent bits. `consume` claims without clearing;
validity ends at end of COMMIT if consumed. -/

structure Slot (α : Type) where
  valid : Bool := false
  consumed : Bool := false
  payload : Option α := none
deriving Repr

namespace Slot

def empty : Slot α := {}

/-- `slot.set(v)`: requires invalid-or-consumed; starts a
new lifecycle (consumed bit cleared). -/
def set (s : Slot α) (v : α) : Exec (Slot α) :=
  if s.valid && !s.consumed then
    .error .slotSetValidUnconsumed
  else
    .ok { valid := true, consumed := false, payload := some v }

/-- `slot.consume()`: claim; valid stays set. -/
def consume (s : Slot α) : Except Fault (Slot α × α) :=
  if !s.valid then .error .slotConsumeInvalid
  else if s.consumed then .error .slotConsumeTwice
  else match s.payload with
    | some v => .ok ({ s with consumed := true }, v)
    | none => .error .poisonRead

/-- `slot.try_consume()`: consume iff valid and unconsumed;
on an invalid slot a no-op. (A valid consumed slot is the
unique-consumer violation shape; the model bodies in the
corpus call it only where consumed implies the claim was
this action's own, so the no-op reading is the gated one.) -/
def tryConsume (s : Slot α) : Slot α × Option α :=
  if s.valid && !s.consumed then
    match s.payload with
    | some v => ({ s with consumed := true }, some v)
    | none => (s, none)
  else (s, none)

/-- `slot.peek()`: read before or after consumption. -/
def peek (s : Slot α) : Except Fault α :=
  if !s.valid then .error .slotPeekInvalid
  else match s.payload with
    | some v => .ok v
    | none => .error .poisonRead

/-- End-of-COMMIT clearing: a consumed slot is invalidated;
an unconsumed valid slot carries to the next cycle. -/
def clearAtCommit (s : Slot α) : Slot α :=
  if s.consumed then empty else s

/-- Derived-readiness conjunct for a set-write slot (§3):
invalid or consumed. -/
def freeForSet (s : Slot α) : Bool := !s.valid || s.consumed

theorem set_ok_of_free {s : Slot α} {v : α}
    (h : s.freeForSet = true) :
    ∃ s', s.set v = .ok s' ∧ s'.valid = true ∧
      s'.consumed = false ∧ s'.payload = some v := by
  cases hv : s.valid <;> cases hc : s.consumed <;>
    simp [set, freeForSet, hv, hc] at h ⊢

theorem consume_preserves_valid {s : Slot α} {s' : Slot α}
    {v : α} (h : s.consume = .ok (s', v)) :
    s'.valid = s.valid ∧ s'.consumed = true ∧
      s'.payload = s.payload := by
  unfold consume at h
  by_cases h1 : !s.valid
  · simp [h1] at h
  · by_cases h2 : s.consumed
    · simp [h1, h2] at h
    · cases hp : s.payload with
      | none => simp [h1, h2, hp] at h
      | some w =>
        simp [h1, h2, hp] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨rfl, rfl, rfl⟩

theorem clearAtCommit_consumed {s : Slot α}
    (h : s.consumed = true) :
    s.clearAtCommit = empty := by
  unfold clearAtCommit; simp [h]

theorem clearAtCommit_unconsumed {s : Slot α}
    (h : s.consumed = false) :
    s.clearAtCommit = s := by
  unfold clearAtCommit; simp [h]

end Slot

/-! ## Pending batch (SPEC §1 ruling A)

Occupancy is control state; entries persist until the
unique consumer drains/clears; no COMMIT clearing. -/

structure Batch (α : Type) where
  cap : Nat
  entries : List α := []
deriving Repr

namespace Batch

def len (b : Batch α) : Nat := b.entries.length
def isEmpty (b : Batch α) : Bool := b.entries.isEmpty
def isFull (b : Batch α) : Bool := b.cap ≤ b.len

/-- `batch.push(v)`: append; full batch faults. -/
def push (b : Batch α) (v : α) : Exec (Batch α) :=
  if b.isFull then .error .batchFull
  else .ok { b with entries := b.entries ++ [v] }

/-- `batch.drain()`: claim all entries oldest-first, empty. -/
def drain (b : Batch α) : Batch α × List α :=
  ({ b with entries := [] }, b.entries)

/-- `batch.clear()`: discard unread, explicit drop. -/
def clear (b : Batch α) : Batch α := { b with entries := [] }

/-- `batch[i]`: entry read, faults out of range. -/
def get (b : Batch α) (i : Nat) : Except Fault α :=
  match b.entries[i]? with
  | some v => .ok v
  | none => .error .batchIndexOob

/-- Derived-readiness conjunct for a pushing callee (§3):
room for the body's pushes. -/
def roomFor (b : Batch α) (pushes : Nat) : Bool :=
  b.len + pushes ≤ b.cap

theorem push_len {b : Batch α} {v : α} {b' : Batch α}
    (h : b.push v = .ok b') : b'.len = b.len + 1 := by
  unfold push at h
  by_cases hf : b.isFull
  · simp [hf] at h
  · simp [hf] at h
    subst h
    simp [len]

theorem drain_len (b : Batch α) : b.drain.1.len = 0 := rfl

theorem push_ok_of_room {b : Batch α} {v : α}
    (h : b.roomFor 1 = true) : ∃ b', b.push v = .ok b' := by
  unfold push roomFor isFull len at *
  simp only [decide_eq_true_eq] at h
  by_cases hf : b.cap ≤ b.entries.length
  · omega
  · simp [hf]

end Batch

/-! ## Next fields (SPEC §1)

Value plus valid bit; auto-commit before `#[commit]`
blocks; valid bit cleared at end of COMMIT. -/

structure Next (α : Type) where
  value : Option α := none
deriving Repr

namespace Next

def valid (n : Next α) : Bool := n.value.isSome

def set (v : α) : Next α := ⟨some v⟩

/-- `x_next.peek()`: requires valid. -/
def peek (n : Next α) : Except Fault α :=
  match n.value with
  | some v => .ok v
  | none => .error .nextPeekInvalid

/-- `x_next.take()`: value and clear; suppresses
auto-commit. -/
def take (n : Next α) : Except Fault (Next α × α) :=
  match n.value with
  | some v => .ok (⟨none⟩, v)
  | none => .error .nextPeekInvalid

/-- Auto-commit: `x := x_next` iff valid, else hold. -/
def autoCommit (x : α) (n : Next α) : α :=
  n.value.getD x

/-- End-of-COMMIT: valid bit cleared. -/
def clearAtCommit (_ : Next α) : Next α := ⟨none⟩

theorem autoCommit_set (x v : α) :
    autoCommit x (set v) = v := rfl

theorem autoCommit_unwritten (x : α) :
    autoCommit x ⟨none⟩ = x := rfl

end Next

/-! ## Derived summaries and observable pairs (§4, §5) -/

/-- Read kinds: observable pairs are stated over kinds. -/
inductive ReadKind where
  | validTest
  | consumedTest
  | peek
  | lenTest
  | stateRead
  | nextRead
deriving DecidableEq, Repr

/-- Write kinds in a derived summary. -/
inductive WriteKind where
  | setWrite
  | consumeWrite
  | payloadWrite
  | nextWrite
  | nextTake
  | batchPush
  | batchDrain
deriving DecidableEq, Repr

/-- Derived summary of one action over leaf ids (§4):
reads split by kind, writes split by kind. Call sites
contribute the callee interface summary to the containing
action; external calls are pseudo-actions. -/
structure Summary where
  reads : List (Nat × ReadKind) := []
  writes : List (Nat × WriteKind) := []
deriving Repr

namespace Summary

def touches (s : Summary) (leaf : Nat) : Bool :=
  s.reads.any (·.1 == leaf) || s.writes.any (·.1 == leaf)

def setsLeaf (s : Summary) (leaf : Nat) : Bool :=
  s.writes.any (fun w => w.1 == leaf &&
    (w.2 == .setWrite || w.2 == .batchPush))

/-- Shift leaf ids by an instance offset (hierarchy
flattening: instance-qualified census). -/
def shift (s : Summary) (off : Nat) : Summary where
  reads := s.reads.map (fun r => (r.1 + off, r.2))
  writes := s.writes.map (fun w => (w.1 + off, w.2))

end Summary

/-- Observable ordering pairs on one slot (§5), stated
completely: set vs every reader kind and vs
payload-write/consume; payload-write vs peek /
payload-write / consume; consume vs consumed-test, vs
rdy evaluation, vs later set. Valid-tests and peeks are
unobservable against consume and each other. The batch
adds len-test/entry-peek vs drain/clear. This predicate
is the specification of when an unwitnessed order is
ambiguity; elaboration rejects it, this semantics takes
the resulting DAG as input. -/
def observablePair : WriteKind → ReadKind → Bool
  | .setWrite, _ => true
  | .batchPush, _ => true
  | .payloadWrite, .peek => true
  | .consumeWrite, .consumedTest => true
  | .batchDrain, .lenTest => true
  | .batchDrain, .peek => true
  | _, _ => false

/-! ## Actions, schedule DAG, execution -/

/-- One schedule entry: a `#[once]` block or an external
pseudo-action. Callee bodies execute inside their call
site's action, never as separate entries (§5). -/
structure Action (σ : Type) where
  name : String
  summary : Summary := {}
  run : σ → Exec σ

/-- Schedule DAG edge: `before` precedes `after` in every
linear extension. Derived RAW edges + vis edges +
accepted witnesses (§5.1). -/
abbrev Edge := Nat × Nat

/-- Vis-generated edges for one slot/batch leaf (§5):
`bypass` sequences the setting action before every other
toucher; `pipe` sequences every other toucher before the
setter. An action's own operations are program order,
never a self-edge. -/
def visEdges {σ : Type} (actions : List (Action σ))
    (leaf : Nat) (vis : Vis) : List Edge :=
  let indexed := actions.zipIdx
  indexed.flatMap fun (a, i) =>
    if a.summary.setsLeaf leaf then
      indexed.filterMap fun (b, j) =>
        if i != j && b.summary.touches leaf then
          some (match vis with
            | .bypass => (i, j)
            | .pipe => (j, i))
        else none
    else []

/-- Execute actions in the given order; first fault aborts
the tick with that fault named. -/
def execActions {σ : Type} : List (Action σ) → σ → Exec σ
  | [], s => .ok s
  | a :: rest, s =>
    match a.run s with
    | .ok s' => execActions rest s'
    | .error f => .error f

theorem execActions_append {σ : Type}
    (l₁ l₂ : List (Action σ)) (s s' : σ)
    (h : execActions l₁ s = .ok s') :
    execActions (l₁ ++ l₂) s = execActions l₂ s' := by
  induction l₁ generalizing s with
  | nil =>
    simp only [List.nil_append] at *
    cases h; rfl
  | cons a rest ih =>
    simp only [List.cons_append, execActions] at *
    cases hr : a.run s with
    | error f => simp [hr] at h
    | ok s'' => simp only [hr] at h; exact ih s'' h

theorem execActions_fault {σ : Type}
    (l : List (Action σ)) (s : σ) (f : Fault)
    (h : execActions l s = .error f) :
    ∃ pre a post s',
      l = pre ++ a :: post ∧
      execActions pre s = .ok s' ∧ a.run s' = .error f := by
  induction l generalizing s with
  | nil => simp [execActions] at h
  | cons a rest ih =>
    cases hr : a.run s with
    | error f' =>
      simp [execActions, hr] at h
      exact ⟨[], a, rest, s, rfl, rfl, by rw [hr, h]⟩
    | ok s' =>
      simp only [execActions, hr] at h
      obtain ⟨pre, b, post, s'', hsplit, hpre, hrun⟩ := ih s' h
      exact ⟨a :: pre, b, post, s'', by simp [hsplit],
        by simp [execActions, hr, hpre], hrun⟩

/-- A schedule is a linear extension of the DAG: a
permutation of the actions respecting every edge.
Positions are by action index in the census list. -/
def isLinearExtension {σ : Type} (actions : List (Action σ))
    (edges : List Edge) (order : List Nat) : Prop :=
  order.Perm (List.range actions.length) ∧
  ∀ e ∈ edges, ∀ i j : Nat,
    order[i]? = some e.1 → order[j]? = some e.2 → i < j

/-- Execute a tick's ONCE phase in schedule order. -/
def execSchedule {σ : Type} (actions : List (Action σ))
    (order : List Nat) (s : σ) : Exec σ :=
  execActions (order.filterMap (actions[·]?)) s

/-! ## Derived readiness and call forms (§3) -/

/-- Derived `rdy`: every set-write slot free, every pushed
batch has room, and the explicit guard. The guard can
only narrow readiness, never relax it. -/
def derivedRdy (slotsFree : List Bool) (batchesRoom : List Bool)
    (guard : Bool) : Bool :=
  slotsFree.all id && batchesRoom.all id && guard

/-- `try_call`: atomic test-and-transfer; not-ready is
`none` with no side effects. -/
def tryCall {σ α : Type} (rdy : σ → Bool)
    (body : σ → Except Fault (σ × α)) (s : σ) :
    Except Fault (σ × Option α) :=
  if rdy s then
    match body s with
    | .ok (s', v) => .ok (s', some v)
    | .error f => .error f
  else .ok (s, none)

/-- `call`: requires readiness at the call point; faults
otherwise (formal layer: proof obligation). -/
def call {σ α : Type} (rdy : σ → Bool)
    (body : σ → Except Fault (σ × α)) (s : σ) :
    Except Fault (σ × α) :=
  if rdy s then body s else .error .callNotReady

theorem tryCall_not_ready {σ α : Type} {rdy : σ → Bool}
    {body : σ → Except Fault (σ × α)} {s : σ}
    (h : rdy s = false) :
    tryCall rdy body s = .ok (s, none) := by
  unfold tryCall; simp [h]

theorem call_not_ready {σ α : Type} {rdy : σ → Bool}
    {body : σ → Except Fault (σ × α)} {s : σ}
    (h : rdy s = false) :
    call rdy body s = .error .callNotReady := by
  unfold call; simp [h]

/-! ## Tick (§6)

COMMIT first (auto-commit inside the component's commit
function, explicit writes override; consumed slots and
next valid bits cleared at end of COMMIT by the
component's clear function), then ONCE actions in
schedule order. Boundary state is after ONCE. -/

structure Component (σ : Type) where
  /-- Field defaults: boundary state at construction and
  after generated reset. -/
  init : σ
  /-- Leaf census of the flattened hierarchy. -/
  leaves : List Leaf := []
  /-- COMMIT phase: auto-commit, commit blocks, then
  end-of-COMMIT clearing, as one function per component
  (commit blocks access only own fields, so cross-
  component commit order is irrelevant by construction). -/
  commit : σ → Exec σ
  /-- ONCE actions in census order; `order` is the derived
  schedule (a linear extension of `edges`). -/
  actions : List (Action σ)
  edges : List Edge := []
  order : List Nat

/-- One tick. External attempts for this cycle are part of
the state the actions read (instantiations carry attempt
inputs and observable outputs in `σ`, set before the tick
and read after it), matching the encoder's input shape:
at most one attempt per external site per tick, at its
schedule point. -/
def tick {σ : Type} (c : Component σ) (s : σ) : Exec σ :=
  match c.commit s with
  | .ok s' => execSchedule c.actions c.order s'
  | .error f => .error f

/-- Run a trace of ticks, threading boundary state. -/
def runTicks {σ : Type} (c : Component σ) :
    List (σ → σ) → σ → Exec σ
  | [], s => .ok s
  | prep :: rest, s =>
    match tick c (prep s) with
    | .ok s' => runTicks c rest s'
    | .error f => .error f

/-! ## Hierarchy flattening (§3, §5)

A subcomponent instance contributes its actions with
leaf ids shifted by the instance offset and names
qualified by the instance path. Bind resolves a caller
field to the target callee body inside the calling
action; only forwarded interfaces remain external
pseudo-actions. The flattened schedule is one DAG over
all instances. -/

/-- Qualify an instance's actions for flattening. -/
def qualifyActions {σ : Type} (path : String) (off : Nat)
    (actions : List (Action σ)) : List (Action σ) :=
  actions.map fun a =>
    { a with name := path ++ "." ++ a.name,
             summary := a.summary.shift off }

theorem qualifyActions_length {σ : Type} (path : String)
    (off : Nat) (actions : List (Action σ)) :
    (qualifyActions path off actions).length =
      actions.length := by
  simp [qualifyActions]

/-- A bind: caller field in the parent resolves to this
callee action of the named instance. Recorded so the
flattened census names every internal call site's target;
execution inlines the callee body in the calling action. -/
structure Bind where
  callerPath : String
  targetPath : String
  callee : String
deriving Repr

end RatchetFormalLean.Cl

-- Axiom accounting for the semantics core theorems.
#print axioms RatchetFormalLean.Cl.Slot.set_ok_of_free
#print axioms RatchetFormalLean.Cl.execActions_append
#print axioms RatchetFormalLean.Cl.execActions_fault
#print axioms RatchetFormalLean.Cl.tryCall_not_ready
