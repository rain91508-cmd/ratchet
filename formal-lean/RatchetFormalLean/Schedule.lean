import RatchetFormalLean.ClSemantics
import RatchetFormalLean.CcFifo
import RatchetFormalLean.Arbiter
import RatchetFormalLean.Top

/-!
Tier 3 step 8: general schedule theorem.

Any two linear extensions of the schedule DAG (derived RAW
edges + vis edges + accepted witnesses) yield the same
boundary state and the same observables, under named
hypotheses:

- **summary soundness** (`SummarySound`): each action's
  body is local to its derived summary — it preserves
  every leaf outside its write set (frame), and its
  outcome (fault class, written leaves) is determined by
  the leaves it touches (reads ∪ writes). This is the
  hypothesis elaboration's summary derivation must
  discharge; it is *not* re-derived here (see
  `docs/FORMAL_TIER3_SCHEDULE.md` for the price).
- **edge completeness** (`EdgeComplete`): every pair of
  actions that is not summary-independent is ordered by
  a DAG edge in one direction. This is the hypothesis
  the vis-edge rules + RAW derivation + ambiguity
  rejection must discharge.
- **leaf extensionality**: boundary states agreeing on
  every census leaf are equal (observables are functions
  of boundary state, so they agree too).

Fault identity is deliberately not claimed: two
independent faulting actions name whichever fault runs
first. The theorem claims identical success state, and
fault-vs-success agreement (`SameOutcome`).

Proof: adjacent-swap lemma for summary-independent
actions, then induction transforming one linear
extension into the other by swapping the head action
past the (necessarily independent) actions preceding it
in the other extension.
-/

namespace RatchetFormalLean.Schedule

open RatchetFormalLean.Cl

/-! ## Summary leaf sets and independence -/

def readLeaves (s : Summary) : List Nat := s.reads.map Prod.fst
def writeLeaves (s : Summary) : List Nat := s.writes.map Prod.fst
def touchLeaves (s : Summary) : List Nat :=
  readLeaves s ++ writeLeaves s

def Disjoint (l₁ l₂ : List Nat) : Prop := ∀ x ∈ l₁, x ∉ l₂

/-- Two summaries are independent when neither writes a
leaf the other touches. Read/read sharing is independent. -/
def Independent (a b : Summary) : Prop :=
  Disjoint (writeLeaves a) (touchLeaves b) ∧
  Disjoint (writeLeaves b) (touchLeaves a)

theorem Independent.symm {a b : Summary}
    (h : Independent a b) : Independent b a := ⟨h.2, h.1⟩

/-- Decidable independence check over summary leaf sets,
for census hypothesis checks on concrete components. -/
def independentBool (a b : Summary) : Bool :=
  (writeLeaves a).all (fun x => !(touchLeaves b).contains x) &&
  (writeLeaves b).all (fun x => !(touchLeaves a).contains x)

theorem independent_of_bool {a b : Summary}
    (h : independentBool a b = true) : Independent a b := by
  unfold independentBool at h
  simp only [Bool.and_eq_true, List.all_eq_true,
    List.contains_eq_mem] at h
  constructor
  · intro x hx hmem
    have := h.1 x hx
    simp [hmem] at this
  · intro x hx hmem
    have := h.2 x hx
    simp [hmem] at this

/-! ## Outcomes, locality, summary soundness -/

/-- Same success state; fault identity may differ. -/
def SameOutcome {σ : Type} (x y : Exec σ) : Prop :=
  ∀ s', x = .ok s' ↔ y = .ok s'

theorem SameOutcome.refl {σ : Type} (x : Exec σ) :
    SameOutcome x x := fun _ => Iff.rfl

theorem SameOutcome.trans {σ : Type} {x y z : Exec σ}
    (h₁ : SameOutcome x y) (h₂ : SameOutcome y z) :
    SameOutcome x z := fun s' => (h₁ s').trans (h₂ s')

theorem SameOutcome.symm {σ : Type} {x y : Exec σ}
    (h : SameOutcome x y) : SameOutcome y x :=
  fun s' => (h s').symm

/-- Leaf agreement on a leaf set, under a leaf projection
`get` (census leaf id → leaf value). -/
def EqOn {σ β : Type} (get : σ → Nat → β)
    (leaves : List Nat) (s t : σ) : Prop :=
  ∀ l ∈ leaves, get s l = get t l

/-- Summary soundness of one action body: frame
(preserves leaves outside the write set) and locality
(outcome determined by touched leaves). The hypothesis
elaboration must discharge; not re-derived here. -/
theorem EqOn.symm {σ β : Type} {get : σ → Nat → β}
    {leaves : List Nat} {s t : σ}
    (h : EqOn get leaves s t) : EqOn get leaves t s :=
  fun l hl => (h l hl).symm

def SummarySound {σ β : Type} (get : σ → Nat → β)
    (a : Action σ) : Prop :=
  (∀ s s', a.run s = .ok s' →
    ∀ l, l ∉ writeLeaves a.summary → get s' l = get s l) ∧
  (∀ s t, EqOn get (touchLeaves a.summary) s t →
    (∀ f, a.run s = .error f ↔ a.run t = .error f) ∧
    ∀ s', a.run s = .ok s' →
      ∃ t', a.run t = .ok t' ∧
        EqOn get (writeLeaves a.summary) s' t')

/-! ## Adjacent-swap lemma -/

/-- Independent, summary-sound actions commute up to
fault identity. -/
theorem swap_independent {σ β : Type} (get : σ → Nat → β)
    (ext : ∀ s t : σ, (∀ l, get s l = get t l) → s = t)
    {a b : Action σ}
    (ha : SummarySound get a) (hb : SummarySound get b)
    (hind : Independent a.summary b.summary) (s : σ) :
    SameOutcome (execActions [a, b] s)
      (execActions [b, a] s) := by
  -- b preserves every leaf a touches, and vice versa.
  have hpres_a : ∀ t t', b.run t = .ok t' →
      EqOn get (touchLeaves a.summary) t' t := by
    intro t t' hb' l hl
    exact hb.1 t t' hb' l (fun hmem => hind.2 l hmem hl)
  have hpres_b : ∀ t t', a.run t = .ok t' →
      EqOn get (touchLeaves b.summary) t' t := by
    intro t t' ha' l hl
    exact ha.1 t t' ha' l (fun hmem => hind.1 l hmem hl)
  intro s'
  cases ha_run : a.run s with
  | error f =>
    cases hb_run : b.run s with
    | error g =>
      simp [execActions, ha_run, hb_run]
    | ok t1 =>
      -- a still faults after b: b preserved a's touched leaves.
      have hfault : a.run t1 = .error f :=
        ((ha.2 t1 s (hpres_a s t1 hb_run)).1 f).mpr ha_run
      simp [execActions, ha_run, hb_run, hfault]
  | ok s1 =>
    cases hb_run : b.run s with
    | error g =>
      have hfault : b.run s1 = .error g :=
        ((hb.2 s1 s (hpres_b s s1 ha_run)).1 g).mpr hb_run
      simp [execActions, ha_run, hb_run, hfault]
    | ok t1 =>
      -- Both succeed in either order; final states agree
      -- leaf by leaf: a-written leaves from a's locality,
      -- b-written from b's, the rest by frame.
      obtain ⟨s2, hs2, hs2eq⟩ :=
        (hb.2 s s1 (hpres_b s s1 ha_run).symm).2 t1 hb_run
      obtain ⟨t2, ht2, ht2eq⟩ :=
        (ha.2 s t1 (hpres_a s t1 hb_run).symm).2 s1 ha_run
      have hfin : s2 = t2 := by
        apply ext
        intro l
        by_cases hla : l ∈ writeLeaves a.summary
        · have h1 : get s2 l = get s1 l :=
            hb.1 s1 s2 hs2 l (fun hmem => hind.2 l hmem
              (List.mem_append_right _ hla))
          have h2 : get t2 l = get s1 l := (ht2eq l hla).symm
          rw [h1, h2]
        by_cases hlb : l ∈ writeLeaves b.summary
        · have h1 : get s2 l = get t1 l := (hs2eq l hlb).symm
          have h2 : get t2 l = get t1 l :=
            ha.1 t1 t2 ht2 l (fun hmem => hind.1 l hmem
              (List.mem_append_right _ hlb))
          rw [h1, h2]
        · have h1 : get s2 l = get s l :=
            (hb.1 s1 s2 hs2 l hlb).trans (ha.1 s s1 ha_run l hla)
          have h2 : get t2 l = get s l :=
            (ha.1 t1 t2 ht2 l hla).trans (hb.1 s t1 hb_run l hlb)
          rw [h1, h2]
      simp [execActions, ha_run, hb_run, hs2, ht2]
      constructor
      · intro h; cases h; exact hfin.symm
      · intro h; cases h; exact hfin

/-! ## Permutation machinery -/

theorem SameOutcome.of_eq {σ : Type} {x y : Exec σ}
    (h : x = y) : SameOutcome x y := h ▸ SameOutcome.refl x

theorem execActions_append' {σ : Type}
    (l₁ l₂ : List (Action σ)) (s : σ) :
    execActions (l₁ ++ l₂) s =
      execActions l₁ s >>= fun s' => execActions l₂ s' := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons a rest ih =>
    cases hr : a.run s with
    | error f =>
      simp only [List.cons_append, execActions, hr]
      rfl
    | ok s' => simp [execActions, hr, ih]

theorem SameOutcome.append {σ : Type} {x y : Exec σ}
    (h : SameOutcome x y) (r : List (Action σ)) :
    SameOutcome (x >>= fun s' => execActions r s')
      (y >>= fun s' => execActions r s') := by
  intro s'
  cases x with
  | error f =>
    cases y with
    | error g =>
      show (Except.error f : Exec σ) = .ok s' ↔
        (Except.error g : Exec σ) = .ok s'
      simp
    | ok t =>
      have := (h t).mpr rfl
      simp at this
  | ok t =>
    cases y with
    | error g =>
      have := (h t).mp rfl
      simp at this
    | ok u =>
      have htu : t = u := by
        have := (h t).mp rfl
        cases this; rfl
      subst htu; rfl

/-- Commuting adjacent actions commute in any context. -/
theorem commute_context {σ : Type} {a b : Action σ}
    (h : ∀ s, SameOutcome (execActions [a, b] s)
      (execActions [b, a] s))
    (r : List (Action σ)) (s : σ) :
    SameOutcome (execActions (a :: b :: r) s)
      (execActions (b :: a :: r) s) := by
  have h1 : execActions (a :: b :: r) s =
      execActions [a, b] s >>= fun s' => execActions r s' :=
    execActions_append' [a, b] r s
  have h2 : execActions (b :: a :: r) s =
      execActions [b, a] s >>= fun s' => execActions r s' :=
    execActions_append' [b, a] r s
  exact (SameOutcome.of_eq h1).trans
    ((SameOutcome.append (h s) r).trans
      (SameOutcome.of_eq h2.symm))

/-- Swap an action left past a list of actions each
commuting with it. -/
theorem swap_past {σ : Type} :
    ∀ (l : List (Action σ)) (a : Action σ)
      (r : List (Action σ)),
      (∀ b ∈ l, ∀ s, SameOutcome (execActions [b, a] s)
        (execActions [a, b] s)) →
      ∀ s, SameOutcome (execActions (l ++ a :: r) s)
        (execActions (a :: (l ++ r)) s) := by
  intro l
  induction l with
  | nil => intro a r _ s; exact SameOutcome.refl _
  | cons b l ih =>
    intro a r hcomm s
    have step1 : SameOutcome
        (execActions (b :: (l ++ a :: r)) s)
        (execActions (b :: (a :: (l ++ r))) s) := by
      cases hr : b.run s with
      | error f =>
        simp only [execActions, hr]
        exact SameOutcome.refl _
      | ok s' =>
        simp only [execActions, hr]
        exact ih a r (fun c hc => hcomm c (List.mem_cons_of_mem b hc)) s'
    have step2 : SameOutcome
        (execActions (b :: a :: (l ++ r)) s)
        (execActions (a :: b :: (l ++ r)) s) :=
      commute_context (hcomm b List.mem_cons_self) (l ++ r) s
    exact step1.trans step2

/-! ## Before, respects, edge completeness -/

/-- `i` occurs strictly before `j` in the order. -/
def Before (o : List Nat) (i j : Nat) : Prop :=
  ∃ p q : Nat, p < q ∧ o[p]? = some i ∧ o[q]? = some j

theorem mem_split {α : Type} {a : α} {l : List α}
    (h : a ∈ l) : ∃ pre post, l = pre ++ a :: post := by
  induction l with
  | nil => cases h
  | cons b rest ih =>
    cases h with
    | head => exact ⟨[], rest, rfl⟩
    | tail _ hmem =>
      obtain ⟨pre, post, rfl⟩ := ih hmem
      exact ⟨b :: pre, post, rfl⟩

theorem before_head {i j : Nat} {rest : List Nat}
    (hj : j ∈ rest) : Before (i :: rest) i j := by
  obtain ⟨q, hq⟩ := List.getElem?_of_mem hj
  exact ⟨0, q + 1, Nat.zero_lt_succ q, rfl, by
    simp [List.getElem?_cons_succ, hq]⟩

theorem before_pre {i j : Nat} {pre post : List Nat}
    (hj : j ∈ pre) : Before (pre ++ i :: post) j i := by
  obtain ⟨p, hp⟩ := List.getElem?_of_mem hj
  have hp_len : p < pre.length := by
    rcases Nat.lt_or_ge p pre.length with h | h
    · exact h
    · rw [List.getElem?_eq_none_iff.mpr h] at hp
      cases hp
  refine ⟨p, pre.length, hp_len, ?_, ?_⟩
  · have e : (pre ++ i :: post)[p]? = pre[p]? := by
      rw [List.getElem?_append]; simp [hp_len]
    rw [e]; exact hp
  · simp

theorem before_antisymm {o : List Nat} (hnodup : o.Nodup)
    {i j : Nat} (h₁ : Before o i j) (h₂ : Before o j i) :
    i = j := by
  obtain ⟨p, q, hpq, hp, hq⟩ := h₁
  obtain ⟨p', q', hpq', hp', hq'⟩ := h₂
  have hp_len : p < o.length := by
    rcases Nat.lt_or_ge p o.length with h | h
    · exact h
    · rw [List.getElem?_eq_none_iff.mpr h] at hp
      cases hp
  have hq_len : q < o.length := by
    rcases Nat.lt_or_ge q o.length with h | h
    · exact h
    · rw [List.getElem?_eq_none_iff.mpr h] at hq
      cases hq
  have e1 : p = q' := by
    have h := (List.Nodup.getElem?_inj (i := p) (j := q')
      hp_len hnodup).mp (hp.trans hq'.symm)
    exact h
  have e2 : q = p' := by
    have h := (List.Nodup.getElem?_inj (i := q) (j := p')
      hq_len hnodup).mp (hq.trans hp'.symm)
    exact h
  have hcontra : p < p := by omega
  exact (Nat.lt_irrefl p hcontra).elim

theorem before_cons_inv {i x y : Nat} {rest : List Nat}
    (h : Before (i :: rest) x y) (hx : x ≠ i) :
    Before rest x y := by
  obtain ⟨p, q, hpq, hp, hq⟩ := h
  cases p with
  | zero =>
    simp at hp
    exact absurd hp.symm hx
  | succ p =>
    cases q with
    | zero => omega
    | succ q =>
      exact ⟨p, q, by omega,
        by simpa [List.getElem?_cons_succ] using hp,
        by simpa [List.getElem?_cons_succ] using hq⟩

theorem before_mid_inv {i x y : Nat} {pre post : List Nat}
    (h : Before (pre ++ i :: post) x y)
    (hx : x ≠ i) (hy : y ≠ i) :
    Before (pre ++ post) x y := by
  obtain ⟨p, q, hpq, hp, hq⟩ := h
  have hmap : ∀ (p : Nat) (x : Nat),
      (pre ++ i :: post)[p]? = some x → x ≠ i →
      (pre ++ post)[if p < pre.length then p else p - 1]? =
        some x := by
    intro p x hp hx
    by_cases hlt : p < pre.length
    · simp only [hlt, ite_true]
      simp [List.getElem?_append, hlt] at hp ⊢
      exact hp
    · simp only [hlt, ite_false]
      have hne : p ≠ pre.length := by
        intro heq
        subst heq
        simp at hp
        exact hx hp.symm
      have hgt : pre.length < p := by omega
      have e1 : p - pre.length = (p - 1 - pre.length) + 1 := by
        omega
      simp [List.getElem?_append, hlt] at hp ⊢
      rw [e1, List.getElem?_cons_succ] at hp
      have hlt2 : ¬ p - 1 < pre.length := by omega
      simp [hlt2]
      exact hp
  have hp_ne : p ≠ pre.length := by
    intro heq; subst heq
    simp at hp
    exact hx hp.symm
  have hq_ne : q ≠ pre.length := by
    intro heq; subst heq
    simp at hq
    exact hy hq.symm
  refine ⟨if p < pre.length then p else p - 1,
    if q < pre.length then q else q - 1, ?_,
    hmap p x hp hx, hmap q y hq hy⟩
  by_cases hp_len : p < pre.length <;>
    by_cases hq_len : q < pre.length <;>
    simp only [hp_len, hq_len, ite_true, ite_false] <;> omega

/-- An order respects the DAG edges (both endpoints
present, distinct). -/
def Respects (o : List Nat) (edges : List Edge) : Prop :=
  ∀ i j, (i, j) ∈ edges → i ∈ o → j ∈ o → i ≠ j →
    Before o i j

theorem respects_of_linearExtension {σ : Type}
    {A : List (Action σ)} {edges : List Edge}
    {o : List Nat} (h : isLinearExtension A edges o) :
    Respects o edges := by
  intro i j he hi hj _
  obtain ⟨p, hp⟩ := List.getElem?_of_mem hi
  obtain ⟨q, hq⟩ := List.getElem?_of_mem hj
  exact ⟨p, q, h.2 (i, j) he p q hp hq, hp, hq⟩

/-- Edge completeness: every non-independent pair is
ordered by a DAG edge in one direction. The hypothesis
vis-edge generation + RAW derivation + ambiguity
rejection must discharge. -/
def EdgeComplete {σ : Type} (A : List (Action σ))
    (edges : List Edge) : Prop :=
  ∀ i j a b, A[i]? = some a → A[j]? = some b → i ≠ j →
    Independent a.summary b.summary ∨
    (i, j) ∈ edges ∨ (j, i) ∈ edges

/-! ## Main invariance theorem -/

theorem mem_of_getElem? {α : Type} {l : List α} {i : Nat}
    {a : α} (h : l[i]? = some a) : a ∈ l :=
  List.mem_iff_getElem?.mpr ⟨i, h⟩

theorem invariant_aux {σ β : Type} (A : List (Action σ))
    (edges : List Edge) (get : σ → Nat → β)
    (ext : ∀ s t : σ, (∀ l, get s l = get t l) → s = t)
    (sound : ∀ a ∈ A, SummarySound get a)
    (complete : EdgeComplete A edges) :
    ∀ o₁ o₂ : List Nat, o₁.Nodup → o₂.Perm o₁ →
      Respects o₁ edges → Respects o₂ edges →
      (∀ i ∈ o₁, i < A.length) →
      ∀ s, SameOutcome (execSchedule A o₁ s)
        (execSchedule A o₂ s) := by
  intro o₁
  induction o₁ with
  | nil =>
    intro o₂ _ hperm _ _ _ s
    cases o₂ with
    | nil => exact SameOutcome.refl _
    | cons b rest =>
      have hlen := hperm.length_eq
      simp at hlen
  | cons i rest ih =>
    intro o₂ hnodup hperm hresp₁ hresp₂ hlen s
    have hi_len : i < A.length :=
      hlen i List.mem_cons_self
    obtain ⟨a, ha⟩ : ∃ a, A[i]? = some a :=
      ⟨A[i], by simp [hi_len]⟩
    have hi_o₂ : i ∈ o₂ :=
      hperm.mem_iff.mpr List.mem_cons_self
    obtain ⟨pre, post, ho₂⟩ := mem_split hi_o₂
    have hnodup₂ : o₂.Nodup := hperm.nodup_iff.mpr hnodup
    have hi_rest : i ∉ rest := by
      have h := (List.nodup_cons.mp hnodup).1
      exact h
    have hnodup_rest : rest.Nodup :=
      (List.nodup_cons.mp hnodup).2
    have hi_pre : i ∉ pre := by
      intro hmem
      rw [ho₂] at hnodup₂
      have h := List.nodup_append.mp hnodup₂
      exact h.2.2 i hmem i List.mem_cons_self rfl
    have hi_post : i ∉ post := by
      intro hmem
      rw [ho₂] at hnodup₂
      have h := (List.nodup_append.mp hnodup₂).2.1
      exact (List.nodup_cons.mp h).1 hmem
    have hperm_rest : rest.Perm (pre ++ post) := by
      have h1 : (i :: rest).Perm (i :: (pre ++ post)) := by
        apply List.Perm.trans hperm.symm
        rw [ho₂]
        exact List.perm_middle
      exact List.Perm.cons_inv h1
    have hresp_rest : Respects rest edges := by
      intro x y he hx hy hxy
      apply before_cons_inv
        (hresp₁ x y he (List.mem_cons_of_mem i hx)
          (List.mem_cons_of_mem i hy) hxy)
      intro hxi
      subst hxi
      exact hi_rest hx
    have hresp_mid : Respects (pre ++ post) edges := by
      intro x y he hx hy hxy
      have hx₂ : x ∈ o₂ := by
        rw [ho₂]
        cases List.mem_append.mp hx with
        | inl h => exact List.mem_append_left _ h
        | inr h =>
          exact List.mem_append_right _
            (List.mem_cons_of_mem i h)
      have hy₂ : y ∈ o₂ := by
        rw [ho₂]
        cases List.mem_append.mp hy with
        | inl h => exact List.mem_append_left _ h
        | inr h =>
          exact List.mem_append_right _
            (List.mem_cons_of_mem i h)
      have hx_i : x ≠ i := by
        intro hxi; subst hxi
        cases List.mem_append.mp hx with
        | inl h => exact hi_pre h
        | inr h => exact hi_post h
      have hy_i : y ≠ i := by
        intro hyi; subst hyi
        cases List.mem_append.mp hy with
        | inl h => exact hi_pre h
        | inr h => exact hi_post h
      have hb := hresp₂ x y he hx₂ hy₂ hxy
      rw [ho₂] at hb
      exact before_mid_inv hb hx_i hy_i
    have hlen_rest : ∀ j ∈ rest, j < A.length :=
      fun j hj => hlen j (List.mem_cons_of_mem i hj)
    -- Every action before i in o₂ is independent of a:
    -- an edge either way contradicts one extension.
    have hcomm : ∀ b ∈ pre.filterMap (A[·]?),
        ∀ t, SameOutcome (execActions [b, a] t)
          (execActions [a, b] t) := by
      intro b hb t
      rw [List.mem_filterMap] at hb
      obtain ⟨j, hj_pre, hjb⟩ := hb
      have hj_o₁ : j ∈ i :: rest :=
        hperm.mem_iff.mp (by
          rw [ho₂]
          exact List.mem_append_left _ hj_pre)
      have hj_rest : j ∈ rest := by
        cases hj_o₁ with
        | head => exact absurd hj_pre hi_pre
        | tail _ h => exact h
      have hji : j ≠ i := by
        intro h; subst h; exact hi_pre hj_pre
      have hind : Independent b.summary a.summary := by
        cases complete j i b a hjb ha hji with
        | inl h => exact h
        | inr h =>
          cases h with
          | inl hedge =>
            -- edge j→i contradicts o₁ (i head, j in rest)
            have hb1 : Before (i :: rest) j i :=
              hresp₁ j i hedge hj_o₁ List.mem_cons_self hji
            have hb2 : Before (i :: rest) i j :=
              before_head hj_rest
            exact absurd (before_antisymm hnodup hb2 hb1)
              (Ne.symm hji)
          | inr hedge =>
            -- edge i→j contradicts o₂ (j in pre, i after)
            have hj_o₂ : j ∈ o₂ := by
              rw [ho₂]; exact List.mem_append_left _ hj_pre
            have hb1 : Before o₂ i j :=
              hresp₂ i j hedge hi_o₂ hj_o₂ (Ne.symm hji)
            have hb2 : Before o₂ j i := by
              rw [ho₂]; exact before_pre hj_pre
            exact absurd (before_antisymm hnodup₂ hb1 hb2)
              (Ne.symm hji)
      exact swap_independent get ext
        (sound b (mem_of_getElem? hjb))
        (sound a (mem_of_getElem? ha)) hind t
    -- Assemble: o₂ swaps a past pre; then IH on the rest.
    have hswap : SameOutcome (execSchedule A o₂ s)
        (execActions
          (a :: (pre.filterMap (A[·]?) ++
            post.filterMap (A[·]?))) s) := by
      have e1 : execSchedule A o₂ s =
          execActions (pre.filterMap (A[·]?) ++
            a :: post.filterMap (A[·]?)) s := by
        simp [execSchedule, ho₂, List.filterMap_append, ha]
      rw [e1]
      exact swap_past _ a _ hcomm s
    have hhead : SameOutcome
        (execActions
          (a :: (pre.filterMap (A[·]?) ++
            post.filterMap (A[·]?))) s)
        (execSchedule A (i :: rest) s) := by
      have e_mid : pre.filterMap (A[·]?) ++
            post.filterMap (A[·]?) =
          (pre ++ post).filterMap (A[·]?) :=
        (List.filterMap_append ..).symm
      cases hr : a.run s with
      | error f =>
        have e : execSchedule A (i :: rest) s = .error f := by
          show execActions ((i :: rest).filterMap (A[·]?)) s =
            .error f
          have hf : (i :: rest).filterMap (A[·]?) =
              a :: rest.filterMap (A[·]?) := by simp [ha]
          rw [hf]
          simp [execActions, hr]
        intro s'
        rw [e]
        simp [execActions, hr]
      | ok s' =>
        have h1 : execActions
            (a :: (pre.filterMap (A[·]?) ++
              post.filterMap (A[·]?))) s =
            execSchedule A (pre ++ post) s' := by
          show execActions
              (a :: (pre.filterMap (A[·]?) ++
                post.filterMap (A[·]?))) s =
            execActions ((pre ++ post).filterMap (A[·]?)) s'
          rw [← e_mid]
          simp [execActions, hr]
        have h2 : execSchedule A (i :: rest) s =
            execSchedule A rest s' := by
          show execActions ((i :: rest).filterMap (A[·]?)) s =
            execActions (rest.filterMap (A[·]?)) s'
          have hf : (i :: rest).filterMap (A[·]?) =
              a :: rest.filterMap (A[·]?) := by simp [ha]
          rw [hf]
          simp [execActions, hr]
        rw [h1, h2]
        exact (ih (pre ++ post) hnodup_rest hperm_rest.symm
          hresp_rest hresp_mid hlen_rest s').symm
    exact (hswap.trans hhead).symm

/-- **General schedule theorem.** Any two linear
extensions of the schedule DAG yield the same boundary
state (identical success state; fault-vs-success
agreement), under summary soundness and edge
completeness. -/
theorem linearExtension_invariant {σ β : Type}
    (A : List (Action σ)) (edges : List Edge)
    (get : σ → Nat → β)
    (ext : ∀ s t : σ, (∀ l, get s l = get t l) → s = t)
    (sound : ∀ a ∈ A, SummarySound get a)
    (complete : EdgeComplete A edges)
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension A edges o₁)
    (h₂ : isLinearExtension A edges o₂) (s : σ) :
    SameOutcome (execSchedule A o₁ s)
      (execSchedule A o₂ s) := by
  apply invariant_aux A edges get ext sound complete
  · rw [h₁.1.nodup_iff]
    exact List.nodup_range
  · exact h₂.1.trans h₁.1.symm
  · exact respects_of_linearExtension h₁
  · exact respects_of_linearExtension h₂
  · intro i hi
    have : i ∈ List.range A.length := h₁.1.mem_iff.mp hi
    exact List.mem_range.mp this

/-- Observables agree: any function of boundary state
takes the same value under either extension. -/
theorem linearExtension_observables {σ β γ : Type}
    (A : List (Action σ)) (edges : List Edge)
    (get : σ → Nat → β)
    (ext : ∀ s t : σ, (∀ l, get s l = get t l) → s = t)
    (sound : ∀ a ∈ A, SummarySound get a)
    (complete : EdgeComplete A edges)
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension A edges o₁)
    (h₂ : isLinearExtension A edges o₂) (s : σ)
    (obs : σ → γ) :
    ∀ v, (execSchedule A o₁ s).map obs = .ok v ↔
      (execSchedule A o₂ s).map obs = .ok v := by
  have h := linearExtension_invariant A edges get ext
    sound complete h₁ h₂ s
  intro v
  cases e1 : execSchedule A o₁ s with
  | error f =>
    cases e2 : execSchedule A o₂ s with
    | error g =>
      constructor <;> intro h <;> cases h
    | ok t =>
      have := (h t).mpr e2
      rw [e1] at this
      cases this
  | ok t =>
    have e2 : execSchedule A o₂ s = .ok t := (h t).mp e1
    simp [e2]

/-- Tick form: replacing the component's derived order
by any other linear extension of its DAG preserves the
boundary outcome. -/
theorem tick_order_invariant {σ β : Type}
    (c : Component σ) (get : σ → Nat → β)
    (ext : ∀ s t : σ, (∀ l, get s l = get t l) → s = t)
    (sound : ∀ a ∈ c.actions, SummarySound get a)
    (complete : EdgeComplete c.actions c.edges)
    (horder : isLinearExtension c.actions c.edges c.order)
    {o : List Nat}
    (ho : isLinearExtension c.actions c.edges o) (s : σ) :
    SameOutcome (tick c s)
      (match c.commit s with
       | .ok s' => execSchedule c.actions o s'
       | .error f => .error f) := by
  unfold tick
  cases hc : c.commit s with
  | error f => exact SameOutcome.refl _
  | ok s' =>
    exact linearExtension_invariant c.actions c.edges get
      ext sound complete horder ho s'

/-! ## Census hypothesis checks

Edge completeness is decidable over concrete summary
lists: every pair independent or edge-ordered. Checking
it on the gated instantiations validates the hypothesis
against the census summaries + generated vis edges
actually in the semantics. Summary soundness of the
bodies remains the named elaboration hypothesis. -/

def summaryAt {σ : Type} (A : List (Action σ)) (i : Nat) :
    Summary :=
  match A[i]? with
  | some a => a.summary
  | none => {}

def edgeCompleteBool {σ : Type} (A : List (Action σ))
    (edges : List Edge) : Bool :=
  (List.range A.length).all fun i =>
    (List.range A.length).all fun j =>
      i == j || independentBool (summaryAt A i)
        (summaryAt A j) ||
      edges.contains (i, j) || edges.contains (j, i)

theorem edgeComplete_of_bool {σ : Type}
    {A : List (Action σ)} {edges : List Edge}
    (h : edgeCompleteBool A edges = true) :
    EdgeComplete A edges := by
  intro i j a b ha hb hij
  have hi : i < A.length := by
    rcases Nat.lt_or_ge i A.length with h | h
    · exact h
    · rw [List.getElem?_eq_none_iff.mpr h] at ha
      cases ha
  have hj : j < A.length := by
    rcases Nat.lt_or_ge j A.length with h | h
    · exact h
    · rw [List.getElem?_eq_none_iff.mpr h] at hb
      cases hb
  unfold edgeCompleteBool at h
  simp only [List.all_eq_true, List.mem_range] at h
  have hpair := h i hi j hj
  simp only [Bool.or_eq_true, beq_iff_eq,
    List.contains_eq_mem, decide_eq_true_eq] at hpair
  have hsa : summaryAt A i = a.summary := by
    unfold summaryAt; rw [ha]
  have hsb : summaryAt A j = b.summary := by
    unfold summaryAt; rw [hb]
  cases hpair with
  | inl h1 =>
    cases h1 with
    | inl h2 =>
      cases h2 with
      | inl heq => exact absurd heq hij
      | inr hind =>
        left
        rw [hsa, hsb] at hind
        exact independent_of_bool hind
    | inr hedge => exact Or.inr (Or.inl hedge)
  | inr hedge => exact Or.inr (Or.inr hedge)

/-- CcFifo census: pipe vis edges order enq after the
batch readers; all other pairs summary-independent. -/
theorem ccFifo_edgeComplete (depth : Nat) :
    EdgeComplete (CcFifo.component depth).actions
      (CcFifo.component depth).edges :=
  edgeComplete_of_bool (by rfl)

/-- Arbiter census at N=4: bypass edges recv[i] →
arbitrate; recv/recv pairs independent (disjoint family
leaves). -/
theorem arbiter_edgeComplete (policy : Arbiter.Policy) :
    EdgeComplete (Arbiter.component 4 policy).actions
      (Arbiter.component 4 policy).edges :=
  edgeComplete_of_bool (by rfl)

/-- Top census: chain edges order every dependent pair;
non-adjacent pairs summary-independent. -/
theorem top_edgeComplete (base limit : Nat) :
    EdgeComplete (Top.component base limit).actions
      (Top.component base limit).edges :=
  edgeComplete_of_bool (by rfl)

/-! ## Dropped-edge counterexample

Edge completeness is load-bearing: drop the ordering
edge between a setter and a reader of the same leaf and
the two linear extensions of the remaining DAG disagree
on boundary state. -/

def ceSetter : Action Nat where
  name := "setter"
  summary := { writes := [(0, .setWrite)] }
  run _ := .ok 1

def ceReader : Action Nat where
  name := "reader"
  summary := { reads := [(0, .stateRead)],
               writes := [(1, .setWrite)] }
  run s := .ok (s + 10)

theorem dropped_edge_counterexample :
    isLinearExtension [ceSetter, ceReader] [] [0, 1] ∧
    isLinearExtension [ceSetter, ceReader] [] [1, 0] ∧
    ¬ isLinearExtension [ceSetter, ceReader] [(0, 1)]
      [1, 0] ∧
    execSchedule [ceSetter, ceReader] [0, 1] 0 = .ok 11 ∧
    execSchedule [ceSetter, ceReader] [1, 0] 0 = .ok 1 ∧
    ¬ Independent ceSetter.summary ceReader.summary := by
  refine ⟨⟨by decide, by simp⟩, ⟨by decide, by simp⟩,
    ?_, rfl, rfl, ?_⟩
  · intro h
    have hlt := h.2 (0, 1) (by simp) 1 0 rfl rfl
    omega
  · intro hind
    exact hind.1 0 (by simp [writeLeaves, ceSetter])
      (by simp [touchLeaves, readLeaves, writeLeaves,
        ceReader])

end RatchetFormalLean.Schedule

#print axioms RatchetFormalLean.Schedule.swap_independent
#print axioms RatchetFormalLean.Schedule.linearExtension_invariant
#print axioms RatchetFormalLean.Schedule.linearExtension_observables
#print axioms RatchetFormalLean.Schedule.tick_order_invariant
#print axioms RatchetFormalLean.Schedule.ccFifo_edgeComplete
#print axioms RatchetFormalLean.Schedule.arbiter_edgeComplete
#print axioms RatchetFormalLean.Schedule.top_edgeComplete
#print axioms RatchetFormalLean.Schedule.dropped_edge_counterexample
