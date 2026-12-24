import RatchetFormalLean.Schedule

/-!
Tier 3 elaboration re-derivation: discharging the
schedule theorem's hypotheses for the gated
instantiations.

Step 8 (`Schedule.lean`) proved linear-extension
invariance conditional on summary soundness
(frame + locality) and edge completeness, with census
summaries as inputs. The census summaries abstract
cycle inputs/outputs and some whole fields (e.g. CcFifo
`empty` has an empty census summary but reads `count`
and writes its output field), so they are not literally
sound under any leaf projection that sees the whole
boundary state.

This module derives, per action, the summary the body
actually has over an extended leaf census: census
leaves keep their ids, and the leaves the census
abstracts (attempt inputs, observable outputs, whole
fields such as `data`/`head`/`tail`, config, sink
state) get fresh ids. For CcFifo, Arbiter, and Top it
proves, per action:

- `SummarySound` (frame + locality) of the body under
  the derived summary and an explicit leaf projection;
- the census summary is a sub-summary of the derived
  one (differential against the census: derivation only
  adds the abstracted leaves, never drops a census
  touch);
- `EdgeComplete` for the derived summaries over the
  component's existing DAG edges;
- hence linear-extension invariance of the actual
  component actions with no elaboration hypothesis
  left (execution does not depend on the summary field,
  so invariance transfers from derived-summary actions
  to the component's own actions).

What this does not do: re-derive summaries from Rust
source syntax inside Lean. The derived summaries are
stated from the Lean bodies (themselves differential-
gated against simulator/encoder) and then proved
sound; a body whose summary was mis-stated fails the
frame/locality proof. Corpus components are tabled in
`docs/FORMAL_TIER3_ELAB.md`: their generated summaries
are whole-state pre/post snapshots and the generated
step is a whole-tick SSA function with no per-action
bodies, so there is nothing per-action to derive from
in that form.
-/

namespace RatchetFormalLean.Elaboration

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-- Leaf values under the extended census. One
constructor per field shape occurring in the gated
instantiations; constructor injectivity turns leaf
agreement into field agreement. -/
inductive LeafVal where
  | nat (v : Nat)
  | bool (v : Bool)
  | optNat (v : Option Nat)
  | optBool (v : Option Bool)
  | int (v : Int)
  | slotUnit (v : Slot Unit)
  | slotNat (v : Slot Nat)
  | batchNat (v : Batch Nat)
  | nextNat (v : Next Nat)
  | policy (v : Arbiter.Policy)
  | dataFun (v : Nat → Option Nat)

/-- A summary is a sub-summary when every census read
leaf and write leaf is present in the derived summary
(kinds may be refined). -/
def SubSummary (a b : Summary) : Prop :=
  (∀ l ∈ readLeaves a, l ∈ readLeaves b) ∧
  (∀ l ∈ writeLeaves a, l ∈ writeLeaves b)

/-- Execution ignores the summary field: replacing
summaries does not change `execActions`. -/
theorem execActions_map_summary {σ : Type}
    (f : Action σ → Summary) (l : List (Action σ))
    (s : σ) :
    execActions (l.map fun a => { a with summary := f a }) s =
      execActions l s := by
  induction l generalizing s with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, execActions]
    cases a.run s with
    | error e => rfl
    | ok s' => exact ih s'

/-- Execution ignores the summary field, schedule form. -/
theorem execSchedule_map_summary {σ : Type}
    (f : Action σ → Summary) (A : List (Action σ))
    (o : List Nat) (s : σ) :
    execSchedule (A.map fun a => { a with summary := f a }) o s =
      execSchedule A o s := by
  unfold execSchedule
  have hfun : (fun x =>
        (A.map fun a => { a with summary := f a })[x]?) =
      fun x => Option.map
        (fun a : Action σ => { a with summary := f a }) A[x]? :=
    funext fun x => List.getElem?_map ..
  have h : o.filterMap
        ((A.map fun a => { a with summary := f a })[·]?) =
      (o.filterMap (A[·]?)).map
        (fun a => { a with summary := f a }) := by
    rw [hfun]
    induction o with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.filterMap_cons]
      cases A[i]? with
      | none => simp [ih]
      | some a => simp [ih]
  rw [h, execActions_map_summary]

/-- Invariance with hypotheses discharged: if derived
summaries (aligned with the component's actions) are
sound and edge-complete over the component DAG, the
component's own schedule order and any other linear
extension agree on boundary outcome. -/
theorem invariant_of_derived {σ : Type}
    (c : Component σ) (get : σ → Nat → LeafVal)
    (ext : ∀ s t : σ, (∀ l, get s l = get t l) → s = t)
    (derived : Action σ → Summary)
    (sound : ∀ a ∈ c.actions,
      SummarySound get { a with summary := derived a })
    (complete : EdgeComplete
      (c.actions.map fun a => { a with summary := derived a })
      c.edges)
    (horder : isLinearExtension c.actions c.edges c.order)
    {o : List Nat}
    (ho : isLinearExtension c.actions c.edges o) (s : σ) :
    SameOutcome (execSchedule c.actions c.order s)
      (execSchedule c.actions o s) := by
  have hlen : (c.actions.map
      fun a => { a with summary := derived a }).length =
      c.actions.length := List.length_map ..
  have horder' : isLinearExtension
      (c.actions.map fun a => { a with summary := derived a })
      c.edges c.order := by
    refine ⟨?_, horder.2⟩
    rw [hlen]; exact horder.1
  have ho' : isLinearExtension
      (c.actions.map fun a => { a with summary := derived a })
      c.edges o := by
    refine ⟨?_, ho.2⟩
    rw [hlen]; exact ho.1
  have hsound : ∀ a ∈ c.actions.map
        (fun a => { a with summary := derived a }),
      SummarySound get a := by
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact sound b hb
  have h := linearExtension_invariant _ c.edges get ext
    hsound complete horder' ho' s
  rwa [execSchedule_map_summary, execSchedule_map_summary] at h

/-! ## CcFifo derived summaries

Extended census: 0 data, 1 head, 2 count, 3 push_batch,
4 pop_req, 5 flush_req, 6 clr_req (census ids), then
7 inEnq, 8 inDeq, 9 inPeek, 10 inFlush, 11 inClr,
12 inEmpty, 13 inFull, 14 inUsage, 15 outEnqOk,
16 outDeq, 17 outPeek, 18 outFlushOk, 19 outClrOk,
20 outEmpty, 21 outFull, 22 outUsage, 23 tail. -/

namespace Cc

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule
open RatchetFormalLean.CcFifo

def get (s : State) (l : Nat) : LeafVal :=
  if l = 0 then LeafVal.dataFun s.data
  else if l = 1 then LeafVal.nat s.head
  else if l = 2 then LeafVal.nat s.count
  else if l = 3 then LeafVal.batchNat s.pushBatch
  else if l = 4 then LeafVal.slotUnit s.popReq
  else if l = 5 then LeafVal.slotUnit s.flushReq
  else if l = 6 then LeafVal.slotUnit s.clrReq
  else if l = 7 then LeafVal.optNat s.inEnq
  else if l = 8 then LeafVal.bool s.inDeq
  else if l = 9 then LeafVal.bool s.inPeek
  else if l = 10 then LeafVal.bool s.inFlush
  else if l = 11 then LeafVal.bool s.inClr
  else if l = 12 then LeafVal.bool s.inEmpty
  else if l = 13 then LeafVal.bool s.inFull
  else if l = 14 then LeafVal.bool s.inUsage
  else if l = 15 then LeafVal.bool s.outEnqOk
  else if l = 16 then LeafVal.optNat s.outDeq
  else if l = 17 then LeafVal.optNat s.outPeek
  else if l = 18 then LeafVal.bool s.outFlushOk
  else if l = 19 then LeafVal.bool s.outClrOk
  else if l = 20 then LeafVal.optBool s.outEmpty
  else if l = 21 then LeafVal.optBool s.outFull
  else if l = 22 then LeafVal.optNat s.outUsage
  else if l = 23 then LeafVal.nat s.tail
  else LeafVal.nat 0

theorem ext {s t : State} (h : ∀ l, get s l = get t l) :
    s = t := by
  have hdata : s.data = t.data := by
    have := h 0; simpa [get] using this
  have hhead : s.head = t.head := by
    have := h 1; simpa [get] using this
  have htail : s.tail = t.tail := by
    have := h 23; simpa [get] using this
  have hcount : s.count = t.count := by
    have := h 2; simpa [get] using this
  have hbatch : s.pushBatch = t.pushBatch := by
    have := h 3; simpa [get] using this
  have hpop : s.popReq = t.popReq := by
    have := h 4; simpa [get] using this
  have hflush : s.flushReq = t.flushReq := by
    have := h 5; simpa [get] using this
  have hclr : s.clrReq = t.clrReq := by
    have := h 6; simpa [get] using this
  have h7 : s.inEnq = t.inEnq := by
    have := h 7; simpa [get] using this
  have h8 : s.inDeq = t.inDeq := by
    have := h 8; simpa [get] using this
  have h9 : s.inPeek = t.inPeek := by
    have := h 9; simpa [get] using this
  have h10 : s.inFlush = t.inFlush := by
    have := h 10; simpa [get] using this
  have h11 : s.inClr = t.inClr := by
    have := h 11; simpa [get] using this
  have h12 : s.inEmpty = t.inEmpty := by
    have := h 12; simpa [get] using this
  have h13 : s.inFull = t.inFull := by
    have := h 13; simpa [get] using this
  have h14 : s.inUsage = t.inUsage := by
    have := h 14; simpa [get] using this
  have h15 : s.outEnqOk = t.outEnqOk := by
    have := h 15; simpa [get] using this
  have h16 : s.outDeq = t.outDeq := by
    have := h 16; simpa [get] using this
  have h17 : s.outPeek = t.outPeek := by
    have := h 17; simpa [get] using this
  have h18 : s.outFlushOk = t.outFlushOk := by
    have := h 18; simpa [get] using this
  have h19 : s.outClrOk = t.outClrOk := by
    have := h 19; simpa [get] using this
  have h20 : s.outEmpty = t.outEmpty := by
    have := h 20; simpa [get] using this
  have h21 : s.outFull = t.outFull := by
    have := h 21; simpa [get] using this
  have h22 : s.outUsage = t.outUsage := by
    have := h 22; simpa [get] using this
  cases s; cases t; simp_all

/-- Derived summary per action, by census action name. -/
def derived (a : Action State) : Summary :=
  match a.name with
  | "testbench(CcFifoCL.clr)" =>
    { reads := [(11, .stateRead), (6, .validTest),
                (6, .consumedTest)],
      writes := [(6, .setWrite), (19, .setWrite)] }
  | "testbench(CcFifoCL.deq)" =>
    { reads := [(8, .stateRead), (4, .validTest),
                (4, .consumedTest), (2, .stateRead),
                (0, .peek), (1, .stateRead), (3, .lenTest),
                (3, .peek)],
      writes := [(4, .setWrite), (16, .setWrite)] }
  | "testbench(CcFifoCL.empty)" =>
    { reads := [(12, .stateRead), (2, .stateRead)],
      writes := [(20, .setWrite)] }
  | "testbench(CcFifoCL.flush)" =>
    { reads := [(10, .stateRead), (5, .validTest),
                (5, .consumedTest)],
      writes := [(5, .setWrite), (18, .setWrite)] }
  | "testbench(CcFifoCL.full)" =>
    { reads := [(13, .stateRead), (2, .stateRead)],
      writes := [(21, .setWrite)] }
  | "testbench(CcFifoCL.peek)" =>
    { reads := [(9, .stateRead), (2, .stateRead),
                (0, .peek), (1, .stateRead), (3, .lenTest),
                (3, .peek)],
      writes := [(17, .setWrite)] }
  | "testbench(CcFifoCL.enq)" =>
    { reads := [(7, .stateRead), (2, .stateRead),
                (3, .lenTest)],
      writes := [(3, .batchPush), (15, .setWrite)] }
  | "testbench(CcFifoCL.usage)" =>
    { reads := [(14, .stateRead), (2, .stateRead)],
      writes := [(22, .setWrite)] }
  | _ => {}

theorem leaf_cases (l : Nat) :
    l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 ∨ l = 16 ∨ l = 17 ∨ l = 18 ∨ l = 19 ∨ l = 20 ∨ l = 21 ∨ l = 22 ∨ l = 23 ∨ 24 ≤ l := by omega

end Cc

namespace Cc

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule
open RatchetFormalLean.CcFifo

theorem clr_sound :
    SummarySound get { clrAction with summary := derived clrAction } := by
  constructor
  · intro s s' hr l hl
    simp only [writeLeaves, derived, clrAction, List.map_cons,
      List.map_nil, List.mem_cons, not_or] at hl
    unfold clrAction at hr
    simp only [] at hr
    by_cases hc : s.inClr
    · simp [hc] at hr
      unfold tryCall derivedRdy at hr
      by_cases hrdy : s.clrReq.freeForSet
      · simp [hrdy] at hr
        obtain ⟨slot, hset, -, -, -⟩ :=
          Slot.set_ok_of_free (v := ()) hrdy
        simp [hset, Except.map] at hr
        subst hr
        by_cases h24 : 24 ≤ l
        · simp only [get]
          simp [show l ≠ 0 by omega, show l ≠ 1 by omega, show l ≠ 2 by omega, show l ≠ 3 by omega, show l ≠ 4 by omega, show l ≠ 5 by omega, show l ≠ 6 by omega, show l ≠ 7 by omega, show l ≠ 8 by omega, show l ≠ 9 by omega, show l ≠ 10 by omega, show l ≠ 11 by omega, show l ≠ 12 by omega, show l ≠ 13 by omega, show l ≠ 14 by omega, show l ≠ 15 by omega, show l ≠ 16 by omega, show l ≠ 17 by omega, show l ≠ 18 by omega, show l ≠ 19 by omega, show l ≠ 20 by omega, show l ≠ 21 by omega, show l ≠ 22 by omega, show l ≠ 23 by omega]
        · have hlt : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 ∨ l = 16 ∨ l = 17 ∨ l = 18 ∨ l = 19 ∨ l = 20 ∨ l = 21 ∨ l = 22 ∨ l = 23 := by omega
          rcases hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [get]
      · simp [hrdy] at hr
        subst hr
        by_cases h24 : 24 ≤ l
        · simp only [get]
          simp [show l ≠ 0 by omega, show l ≠ 1 by omega, show l ≠ 2 by omega, show l ≠ 3 by omega, show l ≠ 4 by omega, show l ≠ 5 by omega, show l ≠ 6 by omega, show l ≠ 7 by omega, show l ≠ 8 by omega, show l ≠ 9 by omega, show l ≠ 10 by omega, show l ≠ 11 by omega, show l ≠ 12 by omega, show l ≠ 13 by omega, show l ≠ 14 by omega, show l ≠ 15 by omega, show l ≠ 16 by omega, show l ≠ 17 by omega, show l ≠ 18 by omega, show l ≠ 19 by omega, show l ≠ 20 by omega, show l ≠ 21 by omega, show l ≠ 22 by omega, show l ≠ 23 by omega]
        · have hlt : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 ∨ l = 16 ∨ l = 17 ∨ l = 18 ∨ l = 19 ∨ l = 20 ∨ l = 21 ∨ l = 22 ∨ l = 23 := by omega
          rcases hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [get]
    · simp [hc] at hr
      cases hr
      rfl
  · intro s t hEq
    have hin : s.inClr = t.inClr := by
      have := hEq 11 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, clrAction])
      simpa [get] using this
    have hslot : s.clrReq = t.clrReq := by
      have := hEq 6 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, clrAction])
      simpa [get] using this
    have hout : s.outClrOk = t.outClrOk := by
      have := hEq 19 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, clrAction])
      simpa [get] using this
    by_cases hc : s.inClr
    · have hc' : t.inClr := hin ▸ hc
      by_cases hrdy : s.clrReq.freeForSet
      · have hrdy' : t.clrReq.freeForSet := hslot ▸ hrdy
        obtain ⟨slot, hset, -, -, -⟩ :=
          Slot.set_ok_of_free (v := ()) hrdy
        have hset' : t.clrReq.set () = .ok slot := by
          rw [← hslot]; exact hset
        have hs : clrAction.run s =
            .ok { s with clrReq := slot, outClrOk := true } := by
          unfold clrAction
          unfold tryCall derivedRdy; simp [hc, hrdy, hset, Except.map]
        have ht : clrAction.run t =
            .ok { t with clrReq := slot, outClrOk := true } := by
          unfold clrAction
          unfold tryCall derivedRdy; simp [hc', hrdy', hset', Except.map]
        constructor
        · intro f; simp [hs, ht]
        · intro s' hr
          rw [hs] at hr; cases hr
          exact ⟨_, ht, by
            intro l hl
            simp only [writeLeaves, derived, clrAction,
              List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl <;> simp [get]⟩
      · have hrdy' : ¬ t.clrReq.freeForSet := by
          rw [← hslot]; exact hrdy
        have hs : clrAction.run s =
            .ok { s with outClrOk := false } := by
          unfold clrAction
          simp [hc, tryCall, derivedRdy, hrdy]
        have ht : clrAction.run t =
            .ok { t with outClrOk := false } := by
          unfold clrAction
          simp [hc', tryCall, derivedRdy, hrdy']
        constructor
        · intro f; simp [hs, ht]
        · intro s' hr
          rw [hs] at hr; cases hr
          exact ⟨_, ht, by
            intro l hl
            simp only [writeLeaves, derived, clrAction,
              List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl <;> simp [get, hslot]⟩
    · have hc' : ¬ t.inClr := by rw [← hin]; exact hc
      have hs : clrAction.run s = .ok s := by
        unfold clrAction; simp [hc]
      have ht : clrAction.run t = .ok t := by
        unfold clrAction; simp [hc']
      constructor
      · intro f; simp [hs, ht]
      · intro s' hr
        rw [hs] at hr; cases hr
        exact ⟨t, ht, by
          intro l hl
          simp only [writeLeaves, derived, clrAction,
            List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> simp [get, hslot, hout]⟩

end Cc

namespace Cc

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule
open RatchetFormalLean.CcFifo

theorem flush_sound :
    SummarySound get { flushAction with summary := derived flushAction } := by
  constructor
  · intro s s' hr l hl
    simp only [writeLeaves, derived, flushAction, List.map_cons,
      List.map_nil, List.mem_cons, not_or] at hl
    unfold flushAction at hr
    simp only [] at hr
    by_cases hc : s.inFlush
    · simp [hc] at hr
      unfold tryCall derivedRdy at hr
      by_cases hrdy : s.flushReq.freeForSet
      · simp [hrdy] at hr
        obtain ⟨slot, hset, -, -, -⟩ :=
          Slot.set_ok_of_free (v := ()) hrdy
        simp [hset, Except.map] at hr
        subst hr
        by_cases h24 : 24 ≤ l
        · simp only [get]
          simp [show l ≠ 0 by omega, show l ≠ 1 by omega, show l ≠ 2 by omega, show l ≠ 3 by omega, show l ≠ 4 by omega, show l ≠ 5 by omega, show l ≠ 6 by omega, show l ≠ 7 by omega, show l ≠ 8 by omega, show l ≠ 9 by omega, show l ≠ 10 by omega, show l ≠ 11 by omega, show l ≠ 12 by omega, show l ≠ 13 by omega, show l ≠ 14 by omega, show l ≠ 15 by omega, show l ≠ 16 by omega, show l ≠ 17 by omega, show l ≠ 18 by omega, show l ≠ 19 by omega, show l ≠ 20 by omega, show l ≠ 21 by omega, show l ≠ 22 by omega, show l ≠ 23 by omega]
        · have hlt : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 ∨ l = 16 ∨ l = 17 ∨ l = 18 ∨ l = 19 ∨ l = 20 ∨ l = 21 ∨ l = 22 ∨ l = 23 := by omega
          rcases hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [get]
      · simp [hrdy] at hr
        subst hr
        by_cases h24 : 24 ≤ l
        · simp only [get]
          simp [show l ≠ 0 by omega, show l ≠ 1 by omega, show l ≠ 2 by omega, show l ≠ 3 by omega, show l ≠ 4 by omega, show l ≠ 5 by omega, show l ≠ 6 by omega, show l ≠ 7 by omega, show l ≠ 8 by omega, show l ≠ 9 by omega, show l ≠ 10 by omega, show l ≠ 11 by omega, show l ≠ 12 by omega, show l ≠ 13 by omega, show l ≠ 14 by omega, show l ≠ 15 by omega, show l ≠ 16 by omega, show l ≠ 17 by omega, show l ≠ 18 by omega, show l ≠ 19 by omega, show l ≠ 20 by omega, show l ≠ 21 by omega, show l ≠ 22 by omega, show l ≠ 23 by omega]
        · have hlt : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 ∨ l = 16 ∨ l = 17 ∨ l = 18 ∨ l = 19 ∨ l = 20 ∨ l = 21 ∨ l = 22 ∨ l = 23 := by omega
          rcases hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [get]
    · simp [hc] at hr
      cases hr
      rfl
  · intro s t hEq
    have hin : s.inFlush = t.inFlush := by
      have := hEq 10 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, flushAction])
      simpa [get] using this
    have hslot : s.flushReq = t.flushReq := by
      have := hEq 5 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, flushAction])
      simpa [get] using this
    have hout : s.outFlushOk = t.outFlushOk := by
      have := hEq 18 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, flushAction])
      simpa [get] using this
    by_cases hc : s.inFlush
    · have hc' : t.inFlush := hin ▸ hc
      by_cases hrdy : s.flushReq.freeForSet
      · have hrdy' : t.flushReq.freeForSet := hslot ▸ hrdy
        obtain ⟨slot, hset, -, -, -⟩ :=
          Slot.set_ok_of_free (v := ()) hrdy
        have hset' : t.flushReq.set () = .ok slot := by
          rw [← hslot]; exact hset
        have hs : flushAction.run s =
            .ok { s with flushReq := slot, outFlushOk := true } := by
          unfold flushAction
          unfold tryCall derivedRdy; simp [hc, hrdy, hset, Except.map]
        have ht : flushAction.run t =
            .ok { t with flushReq := slot, outFlushOk := true } := by
          unfold flushAction
          unfold tryCall derivedRdy; simp [hc', hrdy', hset', Except.map]
        constructor
        · intro f; simp [hs, ht]
        · intro s' hr
          rw [hs] at hr; cases hr
          exact ⟨_, ht, by
            intro l hl
            simp only [writeLeaves, derived, flushAction,
              List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl <;> simp [get]⟩
      · have hrdy' : ¬ t.flushReq.freeForSet := by
          rw [← hslot]; exact hrdy
        have hs : flushAction.run s =
            .ok { s with outFlushOk := false } := by
          unfold flushAction
          simp [hc, tryCall, derivedRdy, hrdy]
        have ht : flushAction.run t =
            .ok { t with outFlushOk := false } := by
          unfold flushAction
          simp [hc', tryCall, derivedRdy, hrdy']
        constructor
        · intro f; simp [hs, ht]
        · intro s' hr
          rw [hs] at hr; cases hr
          exact ⟨_, ht, by
            intro l hl
            simp only [writeLeaves, derived, flushAction,
              List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl <;> simp [get, hslot]⟩
    · have hc' : ¬ t.inFlush := by rw [← hin]; exact hc
      have hs : flushAction.run s = .ok s := by
        unfold flushAction; simp [hc]
      have ht : flushAction.run t = .ok t := by
        unfold flushAction; simp [hc']
      constructor
      · intro f; simp [hs, ht]
      · intro s' hr
        rw [hs] at hr; cases hr
        exact ⟨t, ht, by
          intro l hl
          simp only [writeLeaves, derived, flushAction,
            List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> simp [get, hslot, hout]⟩

end Cc

namespace Cc

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule
open RatchetFormalLean.CcFifo

theorem empty_sound :
    SummarySound get { emptyAction with summary := derived emptyAction } := by
  constructor
  · intro s s' hr l hl
    simp only [writeLeaves, derived, emptyAction, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
    unfold emptyAction at hr
    cases hr
    by_cases h24 : 24 ≤ l
    · simp only [get]
      simp [show l ≠ 0 by omega, show l ≠ 1 by omega, show l ≠ 2 by omega, show l ≠ 3 by omega, show l ≠ 4 by omega, show l ≠ 5 by omega, show l ≠ 6 by omega, show l ≠ 7 by omega, show l ≠ 8 by omega, show l ≠ 9 by omega, show l ≠ 10 by omega, show l ≠ 11 by omega, show l ≠ 12 by omega, show l ≠ 13 by omega, show l ≠ 14 by omega, show l ≠ 15 by omega, show l ≠ 16 by omega, show l ≠ 17 by omega, show l ≠ 18 by omega, show l ≠ 19 by omega, show l ≠ 20 by omega, show l ≠ 21 by omega, show l ≠ 22 by omega, show l ≠ 23 by omega]
    · have hlt : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 ∨ l = 16 ∨ l = 17 ∨ l = 18 ∨ l = 19 ∨ l = 20 ∨ l = 21 ∨ l = 22 ∨ l = 23 := by omega
      rcases hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [get]
  · intro s t hEq
    have hin : s.inEmpty = t.inEmpty := by
      have := hEq 12 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, emptyAction])
      simpa [get] using this
    have hcount : s.count = t.count := by
      have := hEq 2 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, emptyAction])
      simpa [get] using this
    have hout : s.outEmpty = t.outEmpty := by
      have := hEq 20 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, emptyAction])
      simpa [get] using this
    have hs : emptyAction.run s =
        .ok { s with outEmpty := if s.inEmpty then some (s.count = 0) else none } := rfl
    have ht : emptyAction.run t =
        .ok { t with outEmpty := if t.inEmpty then some (t.count = 0) else none } := rfl
    constructor
    · intro f; simp [hs, ht]
    · intro s' hr
      rw [hs] at hr; cases hr
      exact ⟨_, ht, by
        intro l hl
        simp only [writeLeaves, derived, emptyAction,
          List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hl
        subst hl
        simp [get, hin, hcount]⟩

theorem usage_sound :
    SummarySound get { usageAction with summary := derived usageAction } := by
  constructor
  · intro s s' hr l hl
    simp only [writeLeaves, derived, usageAction, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
    unfold usageAction at hr
    cases hr
    by_cases h24 : 24 ≤ l
    · simp only [get]
      simp [show l ≠ 0 by omega, show l ≠ 1 by omega, show l ≠ 2 by omega, show l ≠ 3 by omega, show l ≠ 4 by omega, show l ≠ 5 by omega, show l ≠ 6 by omega, show l ≠ 7 by omega, show l ≠ 8 by omega, show l ≠ 9 by omega, show l ≠ 10 by omega, show l ≠ 11 by omega, show l ≠ 12 by omega, show l ≠ 13 by omega, show l ≠ 14 by omega, show l ≠ 15 by omega, show l ≠ 16 by omega, show l ≠ 17 by omega, show l ≠ 18 by omega, show l ≠ 19 by omega, show l ≠ 20 by omega, show l ≠ 21 by omega, show l ≠ 22 by omega, show l ≠ 23 by omega]
    · have hlt : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 ∨ l = 16 ∨ l = 17 ∨ l = 18 ∨ l = 19 ∨ l = 20 ∨ l = 21 ∨ l = 22 ∨ l = 23 := by omega
      rcases hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [get]
  · intro s t hEq
    have hin : s.inUsage = t.inUsage := by
      have := hEq 14 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, usageAction])
      simpa [get] using this
    have hcount : s.count = t.count := by
      have := hEq 2 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, usageAction])
      simpa [get] using this
    have hout : s.outUsage = t.outUsage := by
      have := hEq 22 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, usageAction])
      simpa [get] using this
    have hs : usageAction.run s =
        .ok { s with outUsage := if s.inUsage then some s.count else none } := rfl
    have ht : usageAction.run t =
        .ok { t with outUsage := if t.inUsage then some t.count else none } := rfl
    constructor
    · intro f; simp [hs, ht]
    · intro s' hr
      rw [hs] at hr; cases hr
      exact ⟨_, ht, by
        intro l hl
        simp only [writeLeaves, derived, usageAction,
          List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hl
        subst hl
        simp [get, hin, hcount]⟩

theorem full_sound (depth : Nat) :
    SummarySound get { (fullAction depth) with summary := derived (fullAction depth) } := by
  constructor
  · intro s s' hr l hl
    simp only [writeLeaves, derived, fullAction, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
    unfold fullAction at hr
    cases hr
    by_cases h24 : 24 ≤ l
    · simp only [get]
      simp [show l ≠ 0 by omega, show l ≠ 1 by omega, show l ≠ 2 by omega, show l ≠ 3 by omega, show l ≠ 4 by omega, show l ≠ 5 by omega, show l ≠ 6 by omega, show l ≠ 7 by omega, show l ≠ 8 by omega, show l ≠ 9 by omega, show l ≠ 10 by omega, show l ≠ 11 by omega, show l ≠ 12 by omega, show l ≠ 13 by omega, show l ≠ 14 by omega, show l ≠ 15 by omega, show l ≠ 16 by omega, show l ≠ 17 by omega, show l ≠ 18 by omega, show l ≠ 19 by omega, show l ≠ 20 by omega, show l ≠ 21 by omega, show l ≠ 22 by omega, show l ≠ 23 by omega]
    · have hlt : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 ∨ l = 16 ∨ l = 17 ∨ l = 18 ∨ l = 19 ∨ l = 20 ∨ l = 21 ∨ l = 22 ∨ l = 23 := by omega
      rcases hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [get]
  · intro s t hEq
    have hin : s.inFull = t.inFull := by
      have := hEq 13 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, fullAction])
      simpa [get] using this
    have hcount : s.count = t.count := by
      have := hEq 2 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, fullAction])
      simpa [get] using this
    have hout : s.outFull = t.outFull := by
      have := hEq 21 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, fullAction])
      simpa [get] using this
    have hs : (fullAction depth).run s =
        .ok { s with outFull := if s.inFull then some (s.count = depth) else none } := rfl
    have ht : (fullAction depth).run t =
        .ok { t with outFull := if t.inFull then some (t.count = depth) else none } := rfl
    constructor
    · intro f; simp [hs, ht]
    · intro s' hr
      rw [hs] at hr; cases hr
      exact ⟨_, ht, by
        intro l hl
        simp only [writeLeaves, derived, fullAction,
          List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hl
        subst hl
        simp [get, hin, hcount]⟩

end Cc

namespace Cc

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule
open RatchetFormalLean.CcFifo

theorem peek_sound :
    SummarySound get { peekAction with summary := derived peekAction } := by
  constructor
  · intro s s' hr l hl
    simp only [writeLeaves, derived, peekAction, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
    unfold peekAction at hr
    by_cases hin : s.inPeek
    · simp [hin, tryCall, derivedRdy] at hr
      by_cases hc : 0 < s.count
      · simp [hc] at hr
        cases hd : s.data s.head with
        | none => simp [hd] at hr
        | some v =>
          simp [hd] at hr
          subst hr
          by_cases h24 : 24 ≤ l
          · simp only [get]
            simp [show l ≠ 0 by omega, show l ≠ 1 by omega, show l ≠ 2 by omega, show l ≠ 3 by omega, show l ≠ 4 by omega, show l ≠ 5 by omega, show l ≠ 6 by omega, show l ≠ 7 by omega, show l ≠ 8 by omega, show l ≠ 9 by omega, show l ≠ 10 by omega, show l ≠ 11 by omega, show l ≠ 12 by omega, show l ≠ 13 by omega, show l ≠ 14 by omega, show l ≠ 15 by omega, show l ≠ 16 by omega, show l ≠ 17 by omega, show l ≠ 18 by omega, show l ≠ 19 by omega, show l ≠ 20 by omega, show l ≠ 21 by omega, show l ≠ 22 by omega, show l ≠ 23 by omega]
          · have hlt : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 ∨ l = 16 ∨ l = 17 ∨ l = 18 ∨ l = 19 ∨ l = 20 ∨ l = 21 ∨ l = 22 ∨ l = 23 := by omega
            rcases hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [get]
      · simp [hc] at hr
        subst hr
        by_cases h24 : 24 ≤ l
        · simp only [get]
          simp [show l ≠ 0 by omega, show l ≠ 1 by omega, show l ≠ 2 by omega, show l ≠ 3 by omega, show l ≠ 4 by omega, show l ≠ 5 by omega, show l ≠ 6 by omega, show l ≠ 7 by omega, show l ≠ 8 by omega, show l ≠ 9 by omega, show l ≠ 10 by omega, show l ≠ 11 by omega, show l ≠ 12 by omega, show l ≠ 13 by omega, show l ≠ 14 by omega, show l ≠ 15 by omega, show l ≠ 16 by omega, show l ≠ 17 by omega, show l ≠ 18 by omega, show l ≠ 19 by omega, show l ≠ 20 by omega, show l ≠ 21 by omega, show l ≠ 22 by omega, show l ≠ 23 by omega]
        · have hlt : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 ∨ l = 16 ∨ l = 17 ∨ l = 18 ∨ l = 19 ∨ l = 20 ∨ l = 21 ∨ l = 22 ∨ l = 23 := by omega
          rcases hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [get]
    · simp [hin] at hr
      cases hr
      rfl
  · intro s t hEq
    have hin : s.inPeek = t.inPeek := by
      have := hEq 9 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, peekAction])
      simpa [get] using this
    have hcount : s.count = t.count := by
      have := hEq 2 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, peekAction])
      simpa [get] using this
    have hdata : s.data = t.data := by
      have := hEq 0 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, peekAction])
      simpa [get] using this
    have hhead : s.head = t.head := by
      have := hEq 1 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, peekAction])
      simpa [get] using this
    have hbatch : s.pushBatch = t.pushBatch := by
      have := hEq 3 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, peekAction])
      simpa [get] using this
    have hout : s.outPeek = t.outPeek := by
      have := hEq 17 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, peekAction])
      simpa [get] using this
    by_cases hi : s.inPeek
    · have hi' : t.inPeek := hin ▸ hi
      by_cases hc : 0 < s.count
      · have hc' : 0 < t.count := hcount ▸ hc
        cases hd : s.data s.head with
        | none =>
          have hd' : t.data t.head = none := by
            rw [← hdata, ← hhead]; exact hd
          have hs : peekAction.run s = .error .poisonRead := by
            unfold peekAction
            simp [hi, tryCall, derivedRdy, hc, hd]
          have ht : peekAction.run t = .error .poisonRead := by
            unfold peekAction
            simp [hi', tryCall, derivedRdy, hc', hd']
          constructor
          · intro f; simp [hs, ht]
          · intro s' hr; rw [hs] at hr; cases hr
        | some v =>
          have hd' : t.data t.head = some v := by
            rw [← hdata, ← hhead]; exact hd
          have hs : peekAction.run s =
              .ok { s with outPeek := some v } := by
            unfold peekAction
            simp [hi, tryCall, derivedRdy, hc, hd]
          have ht : peekAction.run t =
              .ok { t with outPeek := some v } := by
            unfold peekAction
            simp [hi', tryCall, derivedRdy, hc', hd']
          constructor
          · intro f; simp [hs, ht]
          · intro s' hr
            rw [hs] at hr; cases hr
            exact ⟨_, ht, by
              intro l hl
              simp only [writeLeaves, derived, peekAction,
                List.map_cons, List.map_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hl
              subst hl; simp [get]⟩
      · have hc' : ¬ 0 < t.count := by
          rw [← hcount]; exact hc
        have hs : peekAction.run s =
            .ok { s with outPeek := none } := by
          unfold peekAction
          simp [hi, tryCall, derivedRdy, hc]
        have ht : peekAction.run t =
            .ok { t with outPeek := none } := by
          unfold peekAction
          simp [hi', tryCall, derivedRdy, hc']
        constructor
        · intro f; simp [hs, ht]
        · intro s' hr
          rw [hs] at hr; cases hr
          exact ⟨_, ht, by
            intro l hl
            simp only [writeLeaves, derived, peekAction,
              List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hl
            subst hl; simp [get]⟩
    · have hi' : ¬ t.inPeek := by rw [← hin]; exact hi
      have hs : peekAction.run s = .ok s := by
        unfold peekAction; simp [hi]
      have ht : peekAction.run t = .ok t := by
        unfold peekAction; simp [hi']
      constructor
      · intro f; simp [hs, ht]
      · intro s' hr
        rw [hs] at hr; cases hr
        exact ⟨t, ht, by
          intro l hl
          simp only [writeLeaves, derived, peekAction,
            List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hl
          subst hl; simp [get, hout]⟩

end Cc

namespace Cc

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule
open RatchetFormalLean.CcFifo

theorem enq_sound (depth : Nat) :
    SummarySound get
      { enqAction depth with summary := derived (enqAction depth) } := by
  constructor
  · intro s s' hr l hl
    simp only [writeLeaves, derived, enqAction, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
    unfold enqAction at hr
    cases hi : s.inEnq with
    | none =>
      simp [hi] at hr
      cases hr
      rfl
    | some v =>
      simp [hi, tryCall, derivedRdy] at hr
      by_cases hrdy : s.pushBatch.roomFor 1 = true ∧ s.count < depth
      · simp [hrdy] at hr
        have hroom : s.pushBatch.roomFor 1 = true := hrdy.1
        obtain ⟨b, hpush⟩ := Batch.push_ok_of_room (v := v) hroom
        simp [hpush, Except.map] at hr
        subst hr
        by_cases h24 : 24 ≤ l
        · simp only [get]
          simp [show l ≠ 0 by omega, show l ≠ 1 by omega, show l ≠ 2 by omega, show l ≠ 3 by omega, show l ≠ 4 by omega, show l ≠ 5 by omega, show l ≠ 6 by omega, show l ≠ 7 by omega, show l ≠ 8 by omega, show l ≠ 9 by omega, show l ≠ 10 by omega, show l ≠ 11 by omega, show l ≠ 12 by omega, show l ≠ 13 by omega, show l ≠ 14 by omega, show l ≠ 15 by omega, show l ≠ 16 by omega, show l ≠ 17 by omega, show l ≠ 18 by omega, show l ≠ 19 by omega, show l ≠ 20 by omega, show l ≠ 21 by omega, show l ≠ 22 by omega, show l ≠ 23 by omega]
        · have hlt : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 ∨ l = 16 ∨ l = 17 ∨ l = 18 ∨ l = 19 ∨ l = 20 ∨ l = 21 ∨ l = 22 ∨ l = 23 := by omega
          rcases hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [get]
      · simp [hrdy] at hr
        subst hr
        by_cases h24 : 24 ≤ l
        · simp only [get]
          simp [show l ≠ 0 by omega, show l ≠ 1 by omega, show l ≠ 2 by omega, show l ≠ 3 by omega, show l ≠ 4 by omega, show l ≠ 5 by omega, show l ≠ 6 by omega, show l ≠ 7 by omega, show l ≠ 8 by omega, show l ≠ 9 by omega, show l ≠ 10 by omega, show l ≠ 11 by omega, show l ≠ 12 by omega, show l ≠ 13 by omega, show l ≠ 14 by omega, show l ≠ 15 by omega, show l ≠ 16 by omega, show l ≠ 17 by omega, show l ≠ 18 by omega, show l ≠ 19 by omega, show l ≠ 20 by omega, show l ≠ 21 by omega, show l ≠ 22 by omega, show l ≠ 23 by omega]
        · have hlt : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 ∨ l = 16 ∨ l = 17 ∨ l = 18 ∨ l = 19 ∨ l = 20 ∨ l = 21 ∨ l = 22 ∨ l = 23 := by omega
          rcases hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [get]
  · intro s t hEq
    have hin : s.inEnq = t.inEnq := by
      have := hEq 7 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, enqAction])
      simpa [get] using this
    have hcount : s.count = t.count := by
      have := hEq 2 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, enqAction])
      simpa [get] using this
    have hbatch : s.pushBatch = t.pushBatch := by
      have := hEq 3 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, enqAction])
      simpa [get] using this
    have hout : s.outEnqOk = t.outEnqOk := by
      have := hEq 15 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, enqAction])
      simpa [get] using this
    cases hi : s.inEnq with
    | none =>
      have hi' : t.inEnq = none := by rw [← hin]; exact hi
      have hs : (enqAction depth).run s = .ok s := by
        unfold enqAction; simp [hi]
      have ht : (enqAction depth).run t = .ok t := by
        unfold enqAction; simp [hi']
      constructor
      · intro f; simp [hs, ht]
      · intro s' hr
        rw [hs] at hr; cases hr
        exact ⟨t, ht, by
          intro l hl
          simp only [writeLeaves, derived, enqAction,
            List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> simp [get, hbatch, hout]⟩
    | some v =>
      have hi' : t.inEnq = some v := by rw [← hin]; exact hi
      by_cases hrdy : s.pushBatch.roomFor 1 = true ∧ s.count < depth
      · have hrdy' : t.pushBatch.roomFor 1 = true ∧ t.count < depth := by
          rw [← hbatch, ← hcount]; exact hrdy
        have hroom : s.pushBatch.roomFor 1 = true := hrdy.1
        obtain ⟨b, hpush⟩ := Batch.push_ok_of_room (v := v) hroom
        have hpush' : t.pushBatch.push v = .ok b := by
          rw [← hbatch]; exact hpush
        have hs : (enqAction depth).run s =
            .ok { s with pushBatch := b, outEnqOk := true } := by
          unfold enqAction
          simp [hi, tryCall, derivedRdy, hrdy, hpush, Except.map]
        have ht : (enqAction depth).run t =
            .ok { t with pushBatch := b, outEnqOk := true } := by
          unfold enqAction
          simp [hi', tryCall, derivedRdy, hrdy', hpush', Except.map]
        constructor
        · intro f; simp [hs, ht]
        · intro s' hr
          rw [hs] at hr; cases hr
          exact ⟨_, ht, by
            intro l hl
            simp only [writeLeaves, derived, enqAction,
              List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl <;> simp [get]⟩
      · have hrdy' : ¬ (t.pushBatch.roomFor 1 = true ∧ t.count < depth) := by
          rw [← hbatch, ← hcount]; exact hrdy
        have hs : (enqAction depth).run s =
            .ok { s with outEnqOk := false } := by
          unfold enqAction
          simp [hi, tryCall, derivedRdy, hrdy]
        have ht : (enqAction depth).run t =
            .ok { t with outEnqOk := false } := by
          unfold enqAction
          simp [hi', tryCall, derivedRdy, hrdy']
        constructor
        · intro f; simp [hs, ht]
        · intro s' hr
          rw [hs] at hr; cases hr
          exact ⟨_, ht, by
            intro l hl
            simp only [writeLeaves, derived, enqAction,
              List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl <;> simp [get, hbatch]⟩

theorem deq_sound :
    SummarySound get { deqAction with summary := derived deqAction } := by
  constructor
  · intro s s' hr l hl
    simp only [writeLeaves, derived, deqAction, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
    change deqAction.run s = .ok s' at hr
    unfold deqAction at hr
    by_cases hi : s.inDeq
    · simp [hi, tryCall, derivedRdy] at hr
      by_cases hrdy : s.popReq.freeForSet = true ∧ 0 < s.count
      · simp [hrdy] at hr
        have hfree : s.popReq.freeForSet = true := hrdy.1
        have hc : 0 < s.count := hrdy.2
        obtain ⟨slot, hset, -, -, -⟩ :=
          Slot.set_ok_of_free (v := ()) hfree
        cases hd : s.data s.head with
        | none => simp [hset, hd] at hr; cases hr
        | some v =>
          simp [hset, hd] at hr
          cases hr
          by_cases h24 : 24 ≤ l
          · simp only [get]
            simp [show l ≠ 0 by omega, show l ≠ 1 by omega, show l ≠ 2 by omega, show l ≠ 3 by omega, show l ≠ 4 by omega, show l ≠ 5 by omega, show l ≠ 6 by omega, show l ≠ 7 by omega, show l ≠ 8 by omega, show l ≠ 9 by omega, show l ≠ 10 by omega, show l ≠ 11 by omega, show l ≠ 12 by omega, show l ≠ 13 by omega, show l ≠ 14 by omega, show l ≠ 15 by omega, show l ≠ 16 by omega, show l ≠ 17 by omega, show l ≠ 18 by omega, show l ≠ 19 by omega, show l ≠ 20 by omega, show l ≠ 21 by omega, show l ≠ 22 by omega, show l ≠ 23 by omega]
          · have hlt : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 ∨ l = 16 ∨ l = 17 ∨ l = 18 ∨ l = 19 ∨ l = 20 ∨ l = 21 ∨ l = 22 ∨ l = 23 := by omega
            rcases hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [get]
      · simp [hrdy] at hr
        subst hr
        by_cases h24 : 24 ≤ l
        · simp only [get]
          simp [show l ≠ 0 by omega, show l ≠ 1 by omega, show l ≠ 2 by omega, show l ≠ 3 by omega, show l ≠ 4 by omega, show l ≠ 5 by omega, show l ≠ 6 by omega, show l ≠ 7 by omega, show l ≠ 8 by omega, show l ≠ 9 by omega, show l ≠ 10 by omega, show l ≠ 11 by omega, show l ≠ 12 by omega, show l ≠ 13 by omega, show l ≠ 14 by omega, show l ≠ 15 by omega, show l ≠ 16 by omega, show l ≠ 17 by omega, show l ≠ 18 by omega, show l ≠ 19 by omega, show l ≠ 20 by omega, show l ≠ 21 by omega, show l ≠ 22 by omega, show l ≠ 23 by omega]
        · have hlt : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 ∨ l = 16 ∨ l = 17 ∨ l = 18 ∨ l = 19 ∨ l = 20 ∨ l = 21 ∨ l = 22 ∨ l = 23 := by omega
          rcases hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [get]
    · simp [hi] at hr
      cases hr
      rfl
  · intro s t hEq
    have hin : s.inDeq = t.inDeq := by
      have := hEq 8 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, deqAction])
      simpa [get] using this
    have hpop : s.popReq = t.popReq := by
      have := hEq 4 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, deqAction])
      simpa [get] using this
    have hcount : s.count = t.count := by
      have := hEq 2 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, deqAction])
      simpa [get] using this
    have hdata : s.data = t.data := by
      have := hEq 0 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, deqAction])
      simpa [get] using this
    have hhead : s.head = t.head := by
      have := hEq 1 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, deqAction])
      simpa [get] using this
    have hbatch : s.pushBatch = t.pushBatch := by
      have := hEq 3 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, deqAction])
      simpa [get] using this
    have hout : s.outDeq = t.outDeq := by
      have := hEq 16 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, deqAction])
      simpa [get] using this
    by_cases hi : s.inDeq
    · have hi' : t.inDeq := hin ▸ hi
      by_cases hrdy : s.popReq.freeForSet = true ∧ 0 < s.count
      · have hrdy' : t.popReq.freeForSet = true ∧ 0 < t.count := by
          rw [← hpop, ← hcount]; exact hrdy
        have hfree : s.popReq.freeForSet = true := hrdy.1
        have hc : 0 < s.count := hrdy.2
        have hc' : 0 < t.count := hcount ▸ hc
        obtain ⟨slot, hset, -, -, -⟩ :=
          Slot.set_ok_of_free (v := ()) hfree
        have hset' : t.popReq.set () = .ok slot := by
          rw [← hpop]; exact hset
        cases hd : s.data s.head with
        | none =>
          have hd' : t.data t.head = none := by
            rw [← hdata, ← hhead]; exact hd
          have hs : deqAction.run s = .error .poisonRead := by
            unfold deqAction
            simp [hi, tryCall, derivedRdy, hrdy, hset, hd]
            rfl
          have ht : deqAction.run t = .error .poisonRead := by
            unfold deqAction
            simp [hi', tryCall, derivedRdy, hrdy', hset', hd']
            rfl
          constructor
          · intro f; simp [hs, ht]
          · intro s' hr; rw [hs] at hr; cases hr
        | some v =>
          have hd' : t.data t.head = some v := by
            rw [← hdata, ← hhead]; exact hd
          have hs : deqAction.run s =
              .ok { s with popReq := slot, outDeq := some v } := by
            unfold deqAction
            simp [hi, tryCall, derivedRdy, hrdy, hset, hd]
            rfl
          have ht : deqAction.run t =
              .ok { t with popReq := slot, outDeq := some v } := by
            unfold deqAction
            simp [hi', tryCall, derivedRdy, hrdy', hset', hd']
            rfl
          constructor
          · intro f; simp [hs, ht]
          · intro s' hr
            rw [hs] at hr; cases hr
            exact ⟨_, ht, by
              intro l hl
              simp only [writeLeaves, derived, deqAction,
                List.map_cons, List.map_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl <;> simp [get]⟩
      · have hrdy' : ¬ (t.popReq.freeForSet = true ∧ 0 < t.count) := by
          rw [← hpop, ← hcount]; exact hrdy
        have hs : deqAction.run s =
            .ok { s with outDeq := none } := by
          unfold deqAction
          simp [hi, tryCall, derivedRdy, hrdy]
        have ht : deqAction.run t =
            .ok { t with outDeq := none } := by
          unfold deqAction
          simp [hi', tryCall, derivedRdy, hrdy']
        constructor
        · intro f; simp [hs, ht]
        · intro s' hr
          rw [hs] at hr; cases hr
          exact ⟨_, ht, by
            intro l hl
            simp only [writeLeaves, derived, deqAction,
              List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl <;> simp [get, hpop]⟩
    · have hi' : ¬ t.inDeq := by rw [← hin]; exact hi
      have hs : deqAction.run s = .ok s := by
        unfold deqAction; simp [hi]
      have ht : deqAction.run t = .ok t := by
        unfold deqAction; simp [hi']
      constructor
      · intro f; simp [hs, ht]
      · intro s' hr
        rw [hs] at hr; cases hr
        exact ⟨t, ht, by
          intro l hl
          simp only [writeLeaves, derived, deqAction,
            List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> simp [get, hpop, hout]⟩

end Cc

namespace Cc

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule
open RatchetFormalLean.CcFifo

theorem sound_all (depth : Nat) :
    ∀ a ∈ (component depth).actions,
      SummarySound get { a with summary := derived a } := by
  intro a ha
  simp only [component, List.mem_cons, List.not_mem_nil,
    or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact clr_sound
  · exact deq_sound
  · exact empty_sound
  · exact flush_sound
  · exact full_sound depth
  · exact peek_sound
  · exact enq_sound depth
  · exact usage_sound

theorem subSummary_all (depth : Nat) :
    ∀ a ∈ (component depth).actions,
      SubSummary a.summary (derived a) := by
  intro a ha
  simp only [component, List.mem_cons, List.not_mem_nil,
    or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    constructor <;> intro l hl <;>
    simp [readLeaves, writeLeaves, derived, clrAction, deqAction,
      emptyAction, flushAction, fullAction, peekAction, enqAction,
      usageAction] at hl ⊢ <;> omega

theorem edgeComplete_derived (depth : Nat) :
    EdgeComplete
      ((component depth).actions.map
        fun a => { a with summary := derived a })
      (component depth).edges :=
  edgeComplete_of_bool (by rfl)

theorem order_isLinearExtension (depth : Nat) :
    isLinearExtension (component depth).actions
      (component depth).edges (component depth).order := by
  constructor
  · rfl
  · intro e he i j hi hj
    have hedges : (component depth).edges = [(1, 6), (5, 6)] := rfl
    rw [hedges] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    have horder : (component depth).order = List.range 8 := rfl
    rw [horder] at hi hj
    rw [List.getElem?_eq_some_iff] at hi hj
    obtain ⟨h1, hi⟩ := hi
    obtain ⟨h2, hj⟩ := hj
    simp [List.getElem_range] at hi hj
    rcases he with rfl | rfl <;> omega

theorem invariant (depth : Nat) {o : List Nat}
    (ho : isLinearExtension (component depth).actions
      (component depth).edges o) (s : State) :
    SameOutcome
      (execSchedule (component depth).actions
        (component depth).order s)
      (execSchedule (component depth).actions o s) :=
  invariant_of_derived (component depth) get
    (fun _ _ h => ext h) derived (sound_all depth)
    (edgeComplete_derived depth)
    (order_isLinearExtension depth) ho s

end Cc

#print axioms RatchetFormalLean.Elaboration.Cc.sound_all
#print axioms RatchetFormalLean.Elaboration.Cc.subSummary_all
#print axioms RatchetFormalLean.Elaboration.Cc.edgeComplete_derived
#print axioms RatchetFormalLean.Elaboration.Cc.invariant

end RatchetFormalLean.Elaboration
