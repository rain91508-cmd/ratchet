import RatchetFormalLean.Schedule

/-!
Per-action corpus bodies (Tier 3 elaboration, corpus
breadth): an action body is a function from the values of
its derived read leaves to the values of its derived write
leaves, over the extended census (boundary state leaves,
then cycle inputs, then callee outputs). Locality and frame
hold by construction for every such body — the body cannot
observe a leaf outside `reads`, and the executor writes
exactly `writes` — so `SummarySound` is a generic theorem,
not a per-component proof. Edge completeness over the
derived summaries is a decidable check per component.
Together with the step-8 schedule theorem this gives
hypothesis-free linear-extension invariance per component
whose check passes; components whose check fails are
tabled by name in the generated ledger, never assumed.
-/

namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-- One per-action body over the extended leaf census:
`runReads` maps read-leaf values (in `reads` order) to
write-leaf values (in `writes` order). -/
structure ActionBody where
  name : String
  reads : List Nat
  writes : List Nat
  runReads : List Nat → List Nat

namespace ActionBody

/-- Derived summary of a body: reads/writes as stated. -/
def summary (b : ActionBody) : Summary where
  reads := b.reads.map fun i => (i, .stateRead)
  writes := b.writes.map fun i => (i, .setWrite)

/-- Write `values` to `writes` in order; a short value
list writes zero to the remaining leaves (generated
bodies always return exactly one value per write, gated
by composition replay), so frame and locality hold for
every body without a length side condition. -/
def applyWrites (s : Nat → Nat) :
    List Nat → List Nat → Nat → Nat
  | [], _ => s
  | w :: rest, v :: vs =>
    applyWrites (fun l => if l = w then v else s l) rest vs
  | w :: rest, [] =>
    applyWrites (fun l => if l = w then 0 else s l) rest []

theorem applyWrites_frame (s : Nat → Nat)
    (writes values : List Nat) (l : Nat)
    (hl : l ∉ writes) :
    applyWrites s writes values l = s l := by
  induction writes generalizing s values with
  | nil => rfl
  | cons w rest ih =>
    have hw : l ≠ w := fun h => hl (h ▸ List.mem_cons_self)
    have hrest : l ∉ rest :=
      fun h => hl (List.mem_cons_of_mem w h)
    cases values with
    | nil =>
      show applyWrites _ rest [] l = s l
      rw [ih _ [] hrest]
      simp [hw]
    | cons v vs =>
      show applyWrites _ rest vs l = s l
      rw [ih _ vs hrest]
      simp [hw]

theorem applyWrites_eqOn_writes (s t : Nat → Nat)
    (writes values : List Nat) (l : Nat)
    (hl : l ∈ writes) :
    applyWrites s writes values l =
      applyWrites t writes values l := by
  induction writes generalizing s t values with
  | nil => cases hl
  | cons w rest ih =>
    by_cases hrest : l ∈ rest
    · cases values with
      | nil => exact ih _ _ [] hrest
      | cons v vs => exact ih _ _ vs hrest
    · have hlw : l = w := by
        cases List.mem_cons.mp hl with
        | inl h => exact h
        | inr h => exact absurd h hrest
      cases values with
      | nil =>
        show applyWrites _ rest [] l = applyWrites _ rest [] l
        rw [applyWrites_frame _ rest [] l hrest,
          applyWrites_frame _ rest [] l hrest]
        simp [hlw]
      | cons v vs =>
        show applyWrites _ rest vs l = applyWrites _ rest vs l
        rw [applyWrites_frame _ rest vs l hrest,
          applyWrites_frame _ rest vs l hrest]
        simp [hlw]

/-- The schedule action of a body over leaf-function state.
Never faults: obligation flags are observations of the
tick, not control flow of the body. -/
def toAction (b : ActionBody) : Action (Nat → Nat) where
  name := b.name
  summary := b.summary
  run := fun s =>
    .ok (applyWrites s b.writes (b.runReads (b.reads.map s)))

theorem summary_readLeaves (b : ActionBody) :
    readLeaves b.summary = b.reads := by
  unfold summary readLeaves
  induction b.reads with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem summary_writeLeaves (b : ActionBody) :
    writeLeaves b.summary = b.writes := by
  unfold summary writeLeaves
  induction b.writes with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem toAction_summary (b : ActionBody) :
    b.toAction.summary = b.summary := rfl

theorem summary_touchLeaves (b : ActionBody) :
    touchLeaves b.summary = b.reads ++ b.writes := by
  simp [touchLeaves, summary_readLeaves, summary_writeLeaves]

/-- Summary soundness of every action body, by construction:
frame from `applyWrites_frame`, locality because the body
only receives read-leaf values. -/
theorem summarySound (b : ActionBody) :
    SummarySound (fun s l => s l) b.toAction := by
  constructor
  · intro s s' hrun l hl
    simp only [toAction, Except.ok.injEq] at hrun
    rw [← hrun]
    apply applyWrites_frame
    rwa [toAction_summary, summary_writeLeaves] at hl
  · intro s t hEq
    have hreads : b.reads.map s = b.reads.map t := by
      apply List.map_congr_left
      intro l hl
      exact hEq l (by
        rw [toAction_summary, summary_touchLeaves]
        exact List.mem_append_left _ hl)
    constructor
    · intro f
      simp [toAction]
    · intro s' hrun
      refine ⟨applyWrites t b.writes
        (b.runReads (b.reads.map t)), rfl, ?_⟩
      simp only [toAction, Except.ok.injEq] at hrun
      rw [← hrun, hreads]
      intro l hl
      rw [toAction_summary, summary_writeLeaves] at hl
      exact applyWrites_eqOn_writes s t b.writes _ l hl

end ActionBody

/-- Decidable edge-completeness check over derived body
summaries: every non-independent pair is ordered by a DAG
edge in one direction. -/
def edgeCompleteBool (bodies : List ActionBody)
    (edges : List Edge) : Bool :=
  (List.range bodies.length).all fun i =>
    (List.range bodies.length).all fun j =>
      i == j ||
      match bodies[i]?, bodies[j]? with
      | some a, some b =>
        independentBool a.summary b.summary ||
        edges.contains (i, j) || edges.contains (j, i)
      | _, _ => false

theorem edgeComplete_of_bool (bodies : List ActionBody)
    (edges : List Edge)
    (h : edgeCompleteBool bodies edges = true) :
    EdgeComplete (bodies.map ActionBody.toAction) edges := by
  intro i j a b ha hb hij
  have hi : i < bodies.length := by
    have := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hlen, -⟩ := this
    simpa using hlen
  have hj : j < bodies.length := by
    have := List.getElem?_eq_some_iff.mp hb
    obtain ⟨hlen, -⟩ := this
    simpa using hlen
  have hai : bodies[i]? = some (bodies[i]'hi) := by
    simp [hi]
  have hbj : bodies[j]? = some (bodies[j]'hj) := by
    simp [hj]
  have ha' : a = (bodies[i]'hi).toAction := by
    have e1 : (bodies.map ActionBody.toAction)[i]? =
        some ((bodies[i]'hi).toAction) := by
      simp [hi]
    rw [ha] at e1
    exact Option.some.inj e1
  have hb' : b = (bodies[j]'hj).toAction := by
    have e1 : (bodies.map ActionBody.toAction)[j]? =
        some ((bodies[j]'hj).toAction) := by
      simp [hj]
    rw [hb] at e1
    exact Option.some.inj e1
  unfold edgeCompleteBool at h
  simp only [List.all_eq_true, List.mem_range] at h
  have hij' := h i hi j hj
  simp only [hai, hbj, hij, beq_iff_eq,
    false_or, Bool.or_eq_true, List.contains_eq_mem,
    decide_eq_true_eq] at hij'
  subst ha'; subst hb'
  show Independent (bodies[i]'hi).summary
      (bodies[j]'hj).summary ∨ _
  cases hij' with
  | inl hleft =>
    cases hleft with
    | inl hind => exact Or.inl (independent_of_bool hind)
    | inr he => exact Or.inr (Or.inl he)
  | inr he => exact Or.inr (Or.inr he)

/-- Hypothesis-free schedule invariance for a component
whose derived bodies pass the edge-completeness check:
any two linear extensions of the DAG yield the same
extended boundary outcome after COMMIT. -/
theorem bodies_invariant (commit : ActionBody)
    (bodies : List ActionBody) (edges : List Edge)
    (hcomplete : edgeCompleteBool bodies edges = true)
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension
      (bodies.map ActionBody.toAction) edges o₁)
    (h₂ : isLinearExtension
      (bodies.map ActionBody.toAction) edges o₂)
    (s : Nat → Nat) :
    SameOutcome
      (match commit.toAction.run s with
       | .ok s' =>
         execSchedule (bodies.map ActionBody.toAction) o₁ s'
       | .error f => .error f)
      (match commit.toAction.run s with
       | .ok s' =>
         execSchedule (bodies.map ActionBody.toAction) o₂ s'
       | .error f => .error f) := by
  cases hc : commit.toAction.run s with
  | error f => exact SameOutcome.refl _
  | ok s' =>
    exact linearExtension_invariant
      (bodies.map ActionBody.toAction) edges
      (fun s l => s l) (fun s t h => funext h)
      (by
        intro a ha
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
        exact ActionBody.summarySound b)
      (edgeComplete_of_bool bodies edges hcomplete)
      h₁ h₂ s'

/-- Execute COMMIT + ONCE bodies in a given order over
leaf-function state (differential replay form). -/
def execBodies (commit : ActionBody)
    (bodies : List ActionBody) (order : List Nat)
    (s : Nat → Nat) : Nat → Nat :=
  match commit.toAction.run s with
  | .ok s' =>
    match execSchedule (bodies.map ActionBody.toAction)
        order s' with
    | .ok s'' => s''
    | .error _ => s
  | .error _ => s

end RatchetFormalLean.Corpus
