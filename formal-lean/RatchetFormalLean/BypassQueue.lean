/-!
Tier 3 spike: Lean semantics slice for `BypassQueueCL`
(single pending push slot, bypass deq), the queue count
invariant as a Lean spec definition, and contract VCs in
the C2 composition form `I ∧ R ⇒ E`.

Semantics slice, stated explicitly (what is modeled and
what is abstracted):

- Tick = `#[commit] up_state` first (consumes the pending
  slots set last tick), then external callees in schedule
  order `enq → deq → peek` (push_req bypass vis edge
  enq→deq/peek, bypassed-marker vis edge deq→peek).
  Boundary state is after the callees, before the next
  tick's commit; pending slots are therefore visible in
  the boundary state.
- At most one attempt per callee per tick (the encoded
  transition system's input shape). A second same-cycle
  call is prevented by derived readiness in the model and
  is outside this slice.
- Payload is `Nat` (the corpus `u64` payload abstracted;
  no arithmetic is performed on payloads). `data` slots
  are `Option Nat`: `none` is the uninitialized (poison)
  slot. Deq/peek return the slot contents; poison faults
  are a totality obligation discharged SMT-side, not
  modeled here.
- `head`/`tail`/`count` are `Nat`, not `u32`: wrap is
  unreachable under the invariant (`count ≤ n`, indices
  `< n`), which is part of what is proved.
- `hist` is the Tier 2 ghost field (accepted enq minus
  accepted deq), `Int` as in the model.
- Readiness (`ok` at the schedule point): enq ready iff
  `count < n` at its call point (after commit; the push
  slot is always free then, commit having consumed it);
  deq/peek ready iff `count > 0 ∨ (push valid ∧ ¬bypassed)`.
  An attempt while not ready is rejected (`try_call`
  returns `none`), matching the simulator differential.

Trusted base for verdicts in this file: Lean kernel,
this semantics encoding (differentially gated against
the Rust simulator and the formal encoder; see
`Differential.lean` and `docs/FORMAL_TIER3_SPIKE.md`).
No Mathlib: Lean core only.
-/

namespace RatchetFormalLean.BypassQueue

/-- Boundary state of the queue (after callees, before
the next tick's commit). -/
structure State where
  data : Nat → Option Nat
  head : Nat
  tail : Nat
  count : Nat
  push : Option Nat
  pop : Bool
  bypassed : Bool
  hist : Int

/-- One tick of external attempts. -/
structure Input where
  enq : Option Nat
  deq : Bool
  peek : Bool

/-- Observable call results for one tick. -/
structure Output where
  enqOk : Bool
  deqRet : Option Nat
  peekRet : Option Nat
deriving DecidableEq, Repr

def init : State where
  data := fun _ => none
  head := 0
  tail := 0
  count := 0
  push := none
  pop := false
  bypassed := false
  hist := 0

def update (f : Nat → Option Nat) (i : Nat) (v : Option Nat) :
    Nat → Option Nat :=
  fun j => if j = i then v else f j

/-- `#[commit] up_state`: consume pop, then push. A
bypassed push never enters `data`. -/
def commit (n : Nat) (s : State) : State :=
  let s1 : State :=
    if s.pop then
      { s with head := (s.head + 1) % n, count := s.count - 1,
               pop := false }
    else s
  match s1.push with
  | none => s1
  | some v =>
    if s1.bypassed then
      { s1 with push := none, bypassed := false }
    else
      { s1 with data := update s1.data s1.tail (some v),
                tail := (s1.tail + 1) % n,
                count := s1.count + 1, push := none }

/-- deq/peek readiness at the schedule point. -/
def deqReady (s : State) : Bool :=
  (0 < s.count) || (s.push.isSome && !s.bypassed)

/-- enq callee phase: rdy = count < n (vis = bypass).
Returns post-call snapshot state and acceptance (`ok`). -/
def enqPhase (n : Nat) (s : State) (e : Option Nat) :
    State × Bool :=
  match e with
  | some v =>
    if s.count < n then
      ({ s with push := some v, hist := s.hist + 1 }, true)
    else (s, false)
  | none => (s, false)

/-- deq callee phase. Returns post-call snapshot state
and the dequeued value if accepted. -/
def deqPhase (s : State) (d : Bool) : State × Option Nat :=
  if d && deqReady s then
    if s.count = 0 then
      ({ s with bypassed := true, hist := s.hist - 1 }, s.push)
    else
      ({ s with pop := true, hist := s.hist - 1 }, s.data s.head)
  else (s, none)

/-- peek callee (pure). -/
def peekPhase (s : State) (p : Bool) : Option Nat :=
  if p && deqReady s then
    if s.count = 0 then s.push else s.data s.head
  else none

/-- One full tick: commit, then enq, deq, peek. -/
def step (n : Nat) (s : State) (inp : Input) : State × Output :=
  let s0 := commit n s
  let (s1, enqOk) := enqPhase n s0 inp.enq
  let (s2, deqRet) := deqPhase s1 inp.deq
  (s2, ⟨enqOk, deqRet, peekPhase s2 inp.peek⟩)

/-! ## Spec definitions

The count invariant, mirroring the SMT-side
`bypass_queue_invariant` plus the ghost history equation
from `bypass_queue_totality_invariant`, stated once as a
Lean definition and referenced from the VCs below. -/

/-- Ghost adjustment for an accepted-but-uncommitted enq. -/
def pushAdj (s : State) : Int :=
  if s.push.isSome && !s.bypassed then 1 else 0

/-- Ghost adjustment for an accepted-but-uncommitted deq
through the pop path. (A bypass deq is already netted
in `pushAdj`: bypassed makes it 0.) -/
def popAdj (s : State) : Int :=
  if s.pop then 1 else 0

/-- The queue invariant at the tick boundary. -/
def QueueInvariant (n : Nat) (s : State) : Prop :=
  s.count ≤ n ∧
  s.head < n ∧
  s.tail < n ∧
  s.tail = (s.head + s.count) % n ∧
  (s.push.isSome → s.count < n) ∧
  (s.pop = true → 0 < s.count) ∧
  (s.bypassed = true → s.count = 0 ∧ s.push.isSome) ∧
  s.hist = (s.count : Int) + pushAdj s - popAdj s

/-- Tier 1/2 spec helpers, as Lean definitions:
`queue_has_room`, `queue_nonempty`, `queue_room`. -/
def queueHasRoom (count cap : Nat) : Prop := count < cap
def queueNonempty (count : Nat) : Prop := 0 < count
def queueRoom (count cap : Nat) : Nat := cap - count

/-! ## Proof

Commit is the only phase that moves count/head/tail;
callees only set pending slots and ghost. The proof
splits accordingly. -/

/-- Tail-relation arithmetic for the push commit. -/
theorem tail_push {n head tail count : Nat}
    (hrel : tail = (head + count) % n) :
    (tail + 1) % n = (head + (count + 1)) % n := by
  rw [hrel, Nat.mod_add_mod]
  rw [show head + count + 1 = head + (count + 1) by omega]

/-- Tail-relation arithmetic for the pop commit. -/
theorem tail_pop {n head tail count : Nat} (hc : 0 < count)
    (hrel : tail = (head + count) % n) :
    tail = ((head + 1) % n + (count - 1)) % n := by
  rw [Nat.mod_add_mod, show head + 1 + (count - 1) = head + count by omega, ← hrel]

/-- Tail-relation arithmetic for pop+push commit
(count unchanged net). -/
theorem tail_pop_push {n head tail count : Nat}
    (hrel : tail = (head + count) % n) :
    (tail + 1) % n = ((head + 1) % n + count) % n := by
  rw [hrel, Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1
  omega

/-- After commit, all pending slots are clear and the
ghost equation collapses to `hist = count`. -/
theorem commit_spec (n : Nat) (hn : 0 < n) (s : State)
    (h : QueueInvariant n s) :
    QueueInvariant n (commit n s) ∧
    (commit n s).push = none ∧
    (commit n s).pop = false ∧
    (commit n s).bypassed = false ∧
    (commit n s).hist = ((commit n s).count : Int) := by
  obtain ⟨hcount, hhead, htail, hrel, hpush, hpop, hbyp, hhist⟩ := h
  have hpo : popAdj s = if s.pop then 1 else 0 := rfl
  unfold commit QueueInvariant at *
  by_cases hpopb : s.pop = true
  · have hc0 : 0 < s.count := hpop hpopb
    have hpo1 : popAdj s = 1 := by simp [popAdj, hpopb]
    simp only [hpopb, ite_true]
    by_cases hpushb : s.push.isSome
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hpushb
      have hcn : s.count < n := hpush hpushb
      by_cases hbypb : s.bypassed = true
      · have := (hbyp hbypb).1
        omega
      · have hbypf : s.bypassed = false := by
          cases hb : s.bypassed with
          | false => rfl
          | true => exact absurd hb hbypb
        have hpa1 : pushAdj s = 1 := by simp [pushAdj, hv, hbypf]
        simp only [hv, hbypf, Bool.false_eq_true, ite_false]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, trivial, trivial, trivial, ?_⟩
        · omega
        · exact Nat.mod_lt _ hn
        · exact Nat.mod_lt _ hn
        · show (s.tail + 1) % n = ((s.head + 1) % n + (s.count - 1 + 1)) % n
          have : s.count - 1 + 1 = s.count := by omega
          rw [this]
          exact tail_pop_push hrel
        · simp
        · simp
        · simp
        · simp [pushAdj, popAdj]
          omega
        · omega
    · have hv : s.push = none := by
        cases hp : s.push with
        | none => rfl
        | some v => exact absurd (by simp [hp]) hpushb
      have hbypf : s.bypassed = false := by
        cases hb : s.bypassed with
        | false => rfl
        | true =>
          have := (hbyp hb).2
          simp [hv] at this
      have hpa0 : pushAdj s = 0 := by simp [pushAdj, hv]
      simp only [hv]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, trivial, trivial, hbypf, ?_⟩
      · omega
      · exact Nat.mod_lt _ hn
      · exact htail
      · exact tail_pop hc0 hrel
      · simp
      · simp
      · simp [hbypf]
      · simp [pushAdj, popAdj]
        omega
      · omega
  · have hpopf : s.pop = false := by
      cases hp : s.pop with
      | false => rfl
      | true => exact absurd hp hpopb
    have hpo0 : popAdj s = 0 := by simp [popAdj, hpopf]
    simp only [hpopf, Bool.false_eq_true, ite_false]
    by_cases hpushb : s.push.isSome
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hpushb
      have hcn : s.count < n := hpush hpushb
      by_cases hbypb : s.bypassed = true
      · have hc00 : s.count = 0 := (hbyp hbypb).1
        have hpa0 : pushAdj s = 0 := by simp [pushAdj, hv, hbypb]
        simp only [hv, hbypb, ite_true]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, trivial, trivial, trivial, ?_⟩
        · omega
        · exact hhead
        · exact htail
        · exact hrel
        · simp
        · simp
        · simp
        · simp [pushAdj, popAdj]
          omega
        · omega
      · have hbypf : s.bypassed = false := by
          cases hb : s.bypassed with
          | false => rfl
          | true => exact absurd hb hbypb
        have hpa1 : pushAdj s = 1 := by simp [pushAdj, hv, hbypf]
        simp only [hv, hbypf, Bool.false_eq_true, ite_false]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, trivial, trivial, trivial, ?_⟩
        · omega
        · exact hhead
        · exact Nat.mod_lt _ hn
        · exact tail_push hrel
        · simp
        · simp
        · simp
        · simp [pushAdj, popAdj]
          omega
        · omega
    · have hv : s.push = none := by
        cases hp : s.push with
        | none => rfl
        | some v => exact absurd (by simp [hp]) hpushb
      have hbypf : s.bypassed = false := by
        cases hb : s.bypassed with
        | false => rfl
        | true =>
          have := (hbyp hb).2
          simp [hv] at this
      have hpa0 : pushAdj s = 0 := by simp [pushAdj, hv]
      simp only [hv]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, trivial, hpopf, hbypf, ?_⟩
      · exact hcount
      · exact hhead
      · exact htail
      · exact hrel
      · simp
      · simp [hpopf]
      · simp [hbypf]
      · simp [pushAdj, popAdj, hv, hpopf, hbypf]
        omega
      · omega

/-- enq phase preserves the invariant from a post-commit
state (pending clear, `hist = count`). -/
theorem enqPhase_inv (n : Nat) (s : State) (e : Option Nat)
    (h : QueueInvariant n s) (hpush : s.push = none)
    (hpop : s.pop = false) (hbyp : s.bypassed = false)
    (hhist : s.hist = (s.count : Int)) :
    QueueInvariant n (enqPhase n s e).1 ∧
    (enqPhase n s e).1.pop = false ∧
    (enqPhase n s e).1.bypassed = false := by
  obtain ⟨hcount, hhead, htail, hrel, -, -, -, -⟩ := h
  unfold enqPhase QueueInvariant
  cases e with
  | none =>
    refine ⟨⟨hcount, hhead, htail, hrel, ?_, ?_, ?_, ?_⟩, hpop, hbyp⟩
    · simp [hpush]
    · simp [hpop]
    · simp [hbyp]
    · simp [pushAdj, popAdj, hpush, hpop]
      omega
  | some v =>
    by_cases hcn : s.count < n
    · simp only [hcn, ite_true]
      refine ⟨⟨hcount, hhead, htail, hrel, ?_, ?_, ?_, ?_⟩, hpop, hbyp⟩
      · simp
      · simp [hpop]
      · simp [hbyp]
      · simp [pushAdj, popAdj, hbyp, hpop]
        omega
    · simp only [hcn, ite_false]
      refine ⟨⟨hcount, hhead, htail, hrel, ?_, ?_, ?_, ?_⟩, hpop, hbyp⟩
      · simp [hpush]
      · simp [hpop]
      · simp [hbyp]
      · simp [pushAdj, popAdj, hpush, hpop]
        omega

/-- deq phase preserves the invariant from a state with
pop/bypassed clear (post-commit, possibly post-enq). -/
theorem deqPhase_inv (n : Nat) (s : State) (d : Bool)
    (h : QueueInvariant n s)
    (hpop : s.pop = false) (hbyp : s.bypassed = false) :
    QueueInvariant n (deqPhase s d).1 := by
  obtain ⟨hcount, hhead, htail, hrel, hpush, -, -, hhist⟩ := h
  by_cases hacc : (d && deqReady s) = true
  · unfold deqPhase QueueInvariant
    simp only [hacc]
    by_cases hc0 : s.count = 0
    · -- bypass path: readiness + count = 0 ⇒ push valid
      have hrdy : deqReady s = true := by
        cases hd : d with
        | false => simp [hd] at hacc
        | true => simpa [hd] using hacc
      have hpushsome : s.push.isSome := by
        unfold deqReady at hrdy
        simp only [hc0, Nat.lt_irrefl, decide_false, Bool.false_or,
          hbyp, Bool.not_false, Bool.and_true] at hrdy
        exact hrdy
      rw [ite_eq_left hc0]
      refine ⟨hcount, hhead, htail, hrel, ?_, ?_, ?_, ?_⟩
      · intro _
        exact hpush hpushsome
      · simp [hpop]
      · intro _
        exact ⟨hc0, hpushsome⟩
      · simp [pushAdj, popAdj, hpop, hpushsome, hbyp] at hhist ⊢
        omega
    · simp only [hc0, ite_false]
      have hcpos : 0 < s.count := Nat.pos_of_ne_zero hc0
      refine ⟨hcount, hhead, htail, hrel, hpush, ?_, ?_, ?_⟩
      · simp [hcpos]
      · simp [hbyp]
      · by_cases hp : s.push.isSome
        · simp [pushAdj, popAdj, hp, hbyp, hpop] at hhist ⊢
          omega
        · have hv : s.push = none := by
            cases hpp : s.push with
            | none => rfl
            | some v => exact absurd (by simp [hpp]) hp
          simp [pushAdj, popAdj, hv, hpop] at hhist ⊢
          omega
  · unfold deqPhase QueueInvariant
    simp only [hacc]
    refine ⟨hcount, hhead, htail, hrel, hpush, ?_, ?_, hhist⟩
    · intro hp
      simp [hpop] at hp
    · intro hb
      simp [hbyp] at hb

/-- Main invariant preservation: one full tick. -/
theorem step_inv (n : Nat) (hn : 0 < n) (s : State)
    (inp : Input) (h : QueueInvariant n s) :
    QueueInvariant n (step n s inp).1 := by
  obtain ⟨h0, hpush0, hpop0, hbyp0, hhist0⟩ := commit_spec n hn s h
  obtain ⟨h1, hpop1, hbyp1⟩ :=
    enqPhase_inv n (commit n s) inp.enq h0 hpush0 hpop0 hbyp0 hhist0
  have h2 := deqPhase_inv n (enqPhase n (commit n s) inp.enq).1
    inp.deq h1 hpop1 hbyp1
  exact h2

theorem init_inv (n : Nat) (hn : 0 < n) :
    QueueInvariant n init := by
  refine ⟨by simp [init], hn, hn, by simp [init], ?_, ?_, ?_, ?_⟩ <;>
    simp [init, pushAdj, popAdj]

/-- Reachable-state invariant over a trace of inputs,
from any invariant state. -/
theorem reachable_inv (n : Nat) (hn : 0 < n)
    (inputs : List Input) (s : State)
    (h : QueueInvariant n s) :
    QueueInvariant n
      (inputs.foldl (fun s inp => (step n s inp).1) s) := by
  induction inputs generalizing s with
  | nil => exact h
  | cons inp rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (step_inv n hn s inp h)

theorem reachable_init_inv (n : Nat) (hn : 0 < n)
    (inputs : List Input) :
    QueueInvariant n
      (inputs.foldl (fun s inp => (step n s inp).1) init) :=
  reachable_inv n hn inputs init (init_inv n hn)

/-! ## Contract VCs (C2 composition form `I ∧ R ⇒ E`)

`R` is evaluated at the callee's schedule point
(post-commit snapshot for enq; post-enq snapshot for
deq), `E` over the post-call snapshot, mirroring the
SMT-side contract discharge. The tick-end invariant is
included so the VC composes with `step_inv`. -/

/-- enq contract: `requires queue_has_room(count, N)`,
`ensures ok ∧ post(push.valid) ∧ post(hist) = hist + 1
∧ queue_room(count, N) ≥ 1`. -/
theorem enq_vc (n : Nat) (hn : 0 < n) (s : State)
    (inp : Input) (v : Nat)
    (hI : QueueInvariant n s)
    (henq : inp.enq = some v)
    (hR : queueHasRoom (commit n s).count n) :
    (step n s inp).2.enqOk = true ∧
    (enqPhase n (commit n s) inp.enq).1.push = some v ∧
    (enqPhase n (commit n s) inp.enq).1.hist =
      (commit n s).hist + 1 ∧
    1 ≤ queueRoom (commit n s).count n ∧
    QueueInvariant n (step n s inp).1 := by
  have hlt : (commit n s).count < n := hR
  refine ⟨?_, ?_, ?_, by unfold queueRoom; omega,
    step_inv n hn s inp hI⟩ <;>
    simp [step, enqPhase, henq, hlt]

/-- deq contract: `requires queue_nonempty(count)`,
`ensures ok ∧ post(pop.valid) ∧ post(hist) = hist - 1`,
plus the returned head value. (The bypass path is
outside this contract's requires, as in the model:
rdy admits it, the contract does not.) -/
theorem deq_vc (n : Nat) (hn : 0 < n) (s : State)
    (inp : Input)
    (hI : QueueInvariant n s)
    (hdeq : inp.deq = true)
    (hR : queueNonempty
      (enqPhase n (commit n s) inp.enq).1.count) :
    (step n s inp).2.deqRet =
      (enqPhase n (commit n s) inp.enq).1.data
        (enqPhase n (commit n s) inp.enq).1.head ∧
    (deqPhase (enqPhase n (commit n s) inp.enq).1 inp.deq).1.pop
      = true ∧
    (deqPhase (enqPhase n (commit n s) inp.enq).1 inp.deq).1.hist
      = (enqPhase n (commit n s) inp.enq).1.hist - 1 ∧
    QueueInvariant n (step n s inp).1 := by
  have hcpos : 0 < (enqPhase n (commit n s) inp.enq).1.count := hR
  have hrdy :
      deqReady (enqPhase n (commit n s) inp.enq).1 = true := by
    unfold deqReady
    simp [hcpos]
  have hc0 :
      ¬ (enqPhase n (commit n s) inp.enq).1.count = 0 := by omega
  refine ⟨?_, ?_, ?_, step_inv n hn s inp hI⟩ <;>
    simp [step, deqPhase, hdeq, hrdy, hc0]

end RatchetFormalLean.BypassQueue

-- Axiom accounting for the spike verdicts (trusted base).
#print axioms RatchetFormalLean.BypassQueue.step_inv
#print axioms RatchetFormalLean.BypassQueue.reachable_init_inv
#print axioms RatchetFormalLean.BypassQueue.enq_vc
#print axioms RatchetFormalLean.BypassQueue.deq_vc
