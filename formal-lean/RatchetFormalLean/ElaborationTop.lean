import RatchetFormalLean.Elaboration

/-!
Top derived summaries: extended census 0 cur, 1 curNext,
2 val, 3 req, 4 out, 5 valNext, 6 queue.push, 7 queue.pop,
8 queue.bypassed, 9 queue.count, 10 queue.hist (census ids),
then 11 queue.data, 12 queue.head, 13 queue.tail, 14 base,
15 limit, 16 inDeq, 17 outDeq.
-/

namespace RatchetFormalLean.Elaboration.TopElab

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule
open RatchetFormalLean.Top

def get (s : State) (l : Nat) : LeafVal :=
  if l = 0 then LeafVal.nat s.cur
  else if l = 1 then LeafVal.nextNat s.curNext
  else if l = 2 then LeafVal.nat s.val
  else if l = 3 then LeafVal.slotNat s.req
  else if l = 4 then LeafVal.slotNat s.out
  else if l = 5 then LeafVal.nextNat s.valNext
  else if l = 6 then LeafVal.optNat s.queue.push
  else if l = 7 then LeafVal.bool s.queue.pop
  else if l = 8 then LeafVal.bool s.queue.bypassed
  else if l = 9 then LeafVal.nat s.queue.count
  else if l = 10 then LeafVal.int s.queue.hist
  else if l = 11 then LeafVal.dataFun s.queue.data
  else if l = 12 then LeafVal.nat s.queue.head
  else if l = 13 then LeafVal.nat s.queue.tail
  else if l = 14 then LeafVal.nat s.base
  else if l = 15 then LeafVal.nat s.limit
  else if l = 16 then LeafVal.bool s.inDeq
  else if l = 17 then LeafVal.optNat s.outDeq
  else LeafVal.nat 0

theorem ext {s t : State} (h : ∀ l, get s l = get t l) :
    s = t := by
  have hcur : s.cur = t.cur := by
    have := h 0; simpa [get] using this
  have hcurNext : s.curNext = t.curNext := by
    have := h 1; simpa [get] using this
  have hval : s.val = t.val := by
    have := h 2; simpa [get] using this
  have hreq : s.req = t.req := by
    have := h 3; simpa [get] using this
  have hout : s.out = t.out := by
    have := h 4; simpa [get] using this
  have hvalNext : s.valNext = t.valNext := by
    have := h 5; simpa [get] using this
  have hpush : s.queue.push = t.queue.push := by
    have := h 6; simpa [get] using this
  have hpop : s.queue.pop = t.queue.pop := by
    have := h 7; simpa [get] using this
  have hbyp : s.queue.bypassed = t.queue.bypassed := by
    have := h 8; simpa [get] using this
  have hcount : s.queue.count = t.queue.count := by
    have := h 9; simpa [get] using this
  have hhist : s.queue.hist = t.queue.hist := by
    have := h 10; simpa [get] using this
  have hdata : s.queue.data = t.queue.data := by
    have := h 11; simpa [get] using this
  have hhead : s.queue.head = t.queue.head := by
    have := h 12; simpa [get] using this
  have htail : s.queue.tail = t.queue.tail := by
    have := h 13; simpa [get] using this
  have hbase : s.base = t.base := by
    have := h 14; simpa [get] using this
  have hlimit : s.limit = t.limit := by
    have := h 15; simpa [get] using this
  have hinDeq : s.inDeq = t.inDeq := by
    have := h 16; simpa [get] using this
  have houtDeq : s.outDeq = t.outDeq := by
    have := h 17; simpa [get] using this
  have hqueue : s.queue = t.queue := by
    show (⟨s.queue.data, s.queue.head, s.queue.tail,
      s.queue.count, s.queue.push, s.queue.pop,
      s.queue.bypassed, s.queue.hist⟩ :
      RatchetFormalLean.BypassQueue.State) = t.queue
    rw [hdata, hhead, htail, hcount, hpush, hpop, hbyp, hhist]
  show (⟨s.base, s.limit, s.cur, s.curNext, s.val, s.req,
    s.out, s.valNext, s.queue, s.inDeq, s.outDeq⟩ : State) = t
  rw [hbase, hlimit, hcur, hcurNext, hval, hreq, hout,
    hvalNext, hqueue, hinDeq, houtDeq]

/-- Derived summary per action, by census action name. -/
def derived (a : Action State) : Summary :=
  match a.name with
  | "source.send_once" =>
    { reads := [(0, .stateRead), (14, .stateRead),
                (15, .stateRead), (3, .validTest),
                (3, .consumedTest)],
      writes := [(3, .setWrite), (1, .nextWrite)] }
  | "stage.up_process" =>
    { reads := [(3, .validTest), (3, .peek),
                (4, .validTest)],
      writes := [(3, .consumeWrite), (4, .setWrite),
                 (5, .nextWrite)] }
  | "stage.up_send" =>
    { reads := [(4, .validTest), (4, .peek),
                (6, .validTest), (8, .consumedTest),
                (9, .stateRead)],
      writes := [(4, .consumeWrite), (6, .setWrite),
                 (10, .setWrite)] }
  | "testbench(TopCL.send)" =>
    { reads := [(16, .stateRead), (9, .stateRead),
                (6, .validTest), (8, .consumedTest),
                (11, .peek), (12, .stateRead)],
      writes := [(7, .setWrite), (8, .setWrite),
                 (10, .setWrite), (17, .setWrite)] }
  | _ => {}

theorem leaf_cases (l : Nat) :
    l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨
    l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨
    l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 ∨ l = 16 ∨ l = 17 ∨
    18 ≤ l := by omega

/-! ## Explicit run forms -/

theorem sendOnce_run (s : State) :
    sendOnceAction.run s =
      if s.cur < s.limit ∧ s.req.freeForSet then
        .ok { s with
          req := ⟨true, false, some (s.base + s.cur)⟩,
          curNext := Next.set (s.cur + 1) }
      else .ok s := by
  by_cases hlt : s.cur < s.limit
  · by_cases hfree : s.req.freeForSet
    · have hset : s.req.set (s.base + s.cur) =
          .ok ⟨true, false, some (s.base + s.cur)⟩ := by
        cases hv : s.req.valid <;> cases hc : s.req.consumed <;>
          simp [Slot.set, Slot.freeForSet, hv, hc] at hfree ⊢
      simp [sendOnceAction, hlt, hfree, tryCall, derivedRdy,
        hset, Except.map]
    · simp [sendOnceAction, hlt, hfree, tryCall, derivedRdy]
  · simp [sendOnceAction, hlt]

theorem upProcess_run (s : State) :
    upProcessAction.run s =
      if s.req.valid && !s.out.valid then
        if s.req.consumed then .error .slotConsumeTwice
        else match s.req.payload with
          | none => .error .poisonRead
          | some v =>
            .ok { s with
              req := { s.req with consumed := true },
              out := ⟨true, false, some (v + 1)⟩,
              valNext := Next.set (v + 1) }
      else .ok s := by
  by_cases hcond : s.req.valid && !s.out.valid
  · simp only [Bool.and_eq_true] at hcond
    obtain ⟨hvalid, hnot⟩ := hcond
    have houtvalid : s.out.valid = false := by
      cases hv : s.out.valid with
      | false => rfl
      | true => simp [hv] at hnot
    by_cases hcons : s.req.consumed
    · simp [upProcessAction, hcons, Slot.consume,
        hvalid]
    · cases hp : s.req.payload with
      | none =>
        simp [upProcessAction, hcons, Slot.consume,
          hvalid, hp]
      | some v =>
        have hset : s.out.set (v + 1) =
            .ok ⟨true, false, some (v + 1)⟩ := by
          simp [Slot.set, houtvalid]
        simp [upProcessAction, hcons, Slot.consume,
          hvalid, hp, hset]
  · unfold upProcessAction
    simp only []
    rw [ite_eq_right hcond, ite_eq_right hcond]

theorem upSend_run (s : State) :
    upSendAction.run s =
      if s.out.valid then
        match s.out.payload with
        | none => .error .poisonRead
        | some v =>
          if derivedRdy
              [s.queue.push.isNone || s.queue.bypassed] []
              (s.queue.count < 4) then
            if s.out.consumed then .error .slotConsumeTwice
            else .ok { s with
              queue := { s.queue with push := some v,
                                      hist := s.queue.hist + 1 },
              out := { s.out with consumed := true } }
          else .ok s
      else .ok s := by
  by_cases hvalid : s.out.valid
  · cases hp : s.out.payload with
    | none => simp [upSendAction, hvalid, hp, Slot.peek]
    | some v =>
      by_cases hrdy : derivedRdy
          [s.queue.push.isNone || s.queue.bypassed] []
          (s.queue.count < 4)
      · by_cases hcons : s.out.consumed
        · simp [upSendAction, hvalid, hp, Slot.peek, tryCall,
            hrdy, Slot.consume, hcons]
        · simp [upSendAction, hvalid, hp, Slot.peek, tryCall,
            hrdy, Slot.consume, hcons]
      · simp [upSendAction, hvalid, hp, Slot.peek, tryCall,
          hrdy]
  · simp [upSendAction, hvalid]

theorem deq_run (s : State) :
    deqAction.run s =
      if s.inDeq then
        if RatchetFormalLean.BypassQueue.deqReady s.queue then
          if s.queue.count = 0 then
            .ok { s with
              queue := { s.queue with bypassed := true,
                                      hist := s.queue.hist - 1 },
              outDeq := s.queue.push }
          else
            .ok { s with
              queue := { s.queue with pop := true,
                                      hist := s.queue.hist - 1 },
              outDeq := s.queue.data s.queue.head }
        else .ok { s with outDeq := none }
      else .ok s := by
  by_cases hin : s.inDeq
  · by_cases hrdy :
        RatchetFormalLean.BypassQueue.deqReady s.queue
    · by_cases hcount : s.queue.count = 0
      · simp [deqAction, hin, hrdy, hcount,
          RatchetFormalLean.BypassQueue.deqPhase]
      · simp [deqAction, hin, hrdy, hcount,
          RatchetFormalLean.BypassQueue.deqPhase]
    · simp [deqAction, hin, hrdy,
        RatchetFormalLean.BypassQueue.deqPhase]
  · simp [deqAction, hin]

/-! ## Per-action summary soundness -/

theorem sendOnce_sound :
    SummarySound get
      { sendOnceAction with summary := derived sendOnceAction } := by
  constructor
  · intro s s' hr l hl
    simp only [writeLeaves, derived, sendOnceAction,
      List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hl
    change sendOnceAction.run s = .ok s' at hr
    rw [sendOnce_run] at hr
    split at hr <;> (try split at hr) <;> (try split at hr) <;> (try split at hr) <;> cases hr <;>
      rcases leaf_cases l with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;>
      simp [get] at hl ⊢
    all_goals simp [show l ≠ 0 by omega,
      show l ≠ 1 by omega, show l ≠ 2 by omega,
      show l ≠ 3 by omega, show l ≠ 4 by omega,
      show l ≠ 5 by omega, show l ≠ 6 by omega,
      show l ≠ 7 by omega, show l ≠ 8 by omega,
      show l ≠ 9 by omega, show l ≠ 10 by omega,
      show l ≠ 11 by omega, show l ≠ 12 by omega,
      show l ≠ 13 by omega, show l ≠ 14 by omega,
      show l ≠ 15 by omega, show l ≠ 16 by omega,
      show l ≠ 17 by omega]
  · intro s t hEq
    have hcur : s.cur = t.cur := by
      have := hEq 0 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, sendOnceAction])
      simpa [get] using this
    have hbase : s.base = t.base := by
      have := hEq 14 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, sendOnceAction])
      simpa [get] using this
    have hlimit : s.limit = t.limit := by
      have := hEq 15 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, sendOnceAction])
      simpa [get] using this
    have hreq : s.req = t.req := by
      have := hEq 3 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, sendOnceAction])
      simpa [get] using this
    have hcurNext : s.curNext = t.curNext := by
      have := hEq 1 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, sendOnceAction])
      simpa [get] using this
    constructor
    · intro f
      change sendOnceAction.run s = .error f ↔
        sendOnceAction.run t = .error f
      rw [sendOnce_run, sendOnce_run, hcur, hlimit, hreq, hbase]
      by_cases h : t.cur < t.limit ∧ t.req.freeForSet <;>
        simp [h]
    · intro s' hr
      change sendOnceAction.run s = .ok s' at hr
      rw [sendOnce_run, hcur, hlimit, hreq, hbase] at hr
      split at hr <;> (try split at hr) <;> (try split at hr) <;> (try split at hr) <;> cases hr <;> refine ⟨?_, ?_, ?_⟩ <;>
        (try change sendOnceAction.run t = .ok _
             rw [sendOnce_run]
             split <;> (try split) <;> (try split) <;> (try split) <;> simp_all <;> exact rfl) <;>
        (try intro l hl
             simp only [writeLeaves, derived, sendOnceAction,
               List.map_cons, List.map_nil, List.mem_cons,
               List.not_mem_nil, or_false] at hl
             rcases hl with rfl | rfl <;>
               simp_all [get])

theorem upProcess_sound :
    SummarySound get
      { upProcessAction with
        summary := derived upProcessAction } := by
  constructor
  · intro s s' hr l hl
    simp only [writeLeaves, derived, upProcessAction,
      List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hl
    change upProcessAction.run s = .ok s' at hr
    rw [upProcess_run] at hr
    split at hr <;> (try split at hr) <;> (try split at hr) <;> (try split at hr) <;> cases hr <;>
      rcases leaf_cases l with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;>
      simp [get] at hl ⊢
    all_goals simp [show l ≠ 0 by omega,
      show l ≠ 1 by omega, show l ≠ 2 by omega,
      show l ≠ 3 by omega, show l ≠ 4 by omega,
      show l ≠ 5 by omega, show l ≠ 6 by omega,
      show l ≠ 7 by omega, show l ≠ 8 by omega,
      show l ≠ 9 by omega, show l ≠ 10 by omega,
      show l ≠ 11 by omega, show l ≠ 12 by omega,
      show l ≠ 13 by omega, show l ≠ 14 by omega,
      show l ≠ 15 by omega, show l ≠ 16 by omega,
      show l ≠ 17 by omega]
  · intro s t hEq
    have hreq : s.req = t.req := by
      have := hEq 3 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, upProcessAction])
      simpa [get] using this
    have hout : s.out = t.out := by
      have := hEq 4 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, upProcessAction])
      simpa [get] using this
    have hvalNext : s.valNext = t.valNext := by
      have := hEq 5 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, upProcessAction])
      simpa [get] using this
    constructor
    · intro f
      change upProcessAction.run s = .error f ↔
        upProcessAction.run t = .error f
      rw [upProcess_run, upProcess_run, hreq, hout]
      by_cases h1 : t.req.valid && !t.out.valid <;>
        by_cases h2 : t.req.consumed <;>
        cases hp : t.req.payload <;> simp [h1, h2, hp]
    · intro s' hr
      change upProcessAction.run s = .ok s' at hr
      rw [upProcess_run, hreq, hout] at hr
      split at hr <;> (try split at hr) <;> (try split at hr) <;> (try split at hr) <;> cases hr <;> refine ⟨?_, ?_, ?_⟩ <;>
        (try change upProcessAction.run t = .ok _
             rw [upProcess_run]
             split <;> (try split) <;> (try split) <;> (try split) <;> simp_all <;> exact rfl) <;>
        (try intro l hl
             simp only [writeLeaves, derived, upProcessAction,
               List.map_cons, List.map_nil, List.mem_cons,
               List.not_mem_nil, or_false] at hl
             rcases hl with rfl | rfl | rfl <;>
               simp_all [get])

theorem upSend_sound :
    SummarySound get
      { upSendAction with summary := derived upSendAction } := by
  constructor
  · intro s s' hr l hl
    simp only [writeLeaves, derived, upSendAction,
      List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hl
    change upSendAction.run s = .ok s' at hr
    rw [upSend_run] at hr
    split at hr <;> (try split at hr) <;> (try split at hr) <;> (try split at hr) <;> cases hr <;>
      rcases leaf_cases l with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;>
      simp [get] at hl ⊢
    all_goals simp [show l ≠ 0 by omega,
      show l ≠ 1 by omega, show l ≠ 2 by omega,
      show l ≠ 3 by omega, show l ≠ 4 by omega,
      show l ≠ 5 by omega, show l ≠ 6 by omega,
      show l ≠ 7 by omega, show l ≠ 8 by omega,
      show l ≠ 9 by omega, show l ≠ 10 by omega,
      show l ≠ 11 by omega, show l ≠ 12 by omega,
      show l ≠ 13 by omega, show l ≠ 14 by omega,
      show l ≠ 15 by omega, show l ≠ 16 by omega,
      show l ≠ 17 by omega]
  · intro s t hEq
    have hout : s.out = t.out := by
      have := hEq 4 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, upSendAction])
      simpa [get] using this
    have hpush : s.queue.push = t.queue.push := by
      have := hEq 6 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, upSendAction])
      simpa [get] using this
    have hbyp : s.queue.bypassed = t.queue.bypassed := by
      have := hEq 8 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, upSendAction])
      simpa [get] using this
    have hcount : s.queue.count = t.queue.count := by
      have := hEq 9 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, upSendAction])
      simpa [get] using this
    have hhist : s.queue.hist = t.queue.hist := by
      have := hEq 10 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, upSendAction])
      simpa [get] using this
    constructor
    · intro f
      change upSendAction.run s = .error f ↔
        upSendAction.run t = .error f
      rw [upSend_run, upSend_run, hout, hpush, hbyp, hcount,
        hhist]
      by_cases h1 : t.out.valid <;>
        cases hp : t.out.payload <;>
        by_cases h2 : derivedRdy
          [t.queue.push.isNone || t.queue.bypassed] []
          (t.queue.count < 4) <;>
        by_cases h3 : t.out.consumed <;> simp [h1, hp, h2, h3]
    · intro s' hr
      change upSendAction.run s = .ok s' at hr
      rw [upSend_run, hout, hpush, hbyp, hcount, hhist] at hr
      split at hr <;> (try split at hr) <;> (try split at hr) <;> (try split at hr) <;> cases hr <;> refine ⟨?_, ?_, ?_⟩ <;>
        (try change upSendAction.run t = .ok _
             rw [upSend_run]
             split <;> (try split) <;> (try split) <;> (try split) <;> simp_all <;> exact rfl) <;>
        (try intro l hl
             simp only [writeLeaves, derived, upSendAction,
               List.map_cons, List.map_nil, List.mem_cons,
               List.not_mem_nil, or_false] at hl
             rcases hl with rfl | rfl | rfl <;>
               simp_all [get])

theorem deq_sound :
    SummarySound get
      { deqAction with summary := derived deqAction } := by
  constructor
  · intro s s' hr l hl
    simp only [writeLeaves, derived, deqAction,
      List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hl
    change deqAction.run s = .ok s' at hr
    rw [deq_run] at hr
    split at hr <;> (try split at hr) <;> (try split at hr) <;> (try split at hr) <;> cases hr <;>
      rcases leaf_cases l with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;>
      simp [get] at hl ⊢
    all_goals simp [show l ≠ 0 by omega,
      show l ≠ 1 by omega, show l ≠ 2 by omega,
      show l ≠ 3 by omega, show l ≠ 4 by omega,
      show l ≠ 5 by omega, show l ≠ 6 by omega,
      show l ≠ 7 by omega, show l ≠ 8 by omega,
      show l ≠ 9 by omega, show l ≠ 10 by omega,
      show l ≠ 11 by omega, show l ≠ 12 by omega,
      show l ≠ 13 by omega, show l ≠ 14 by omega,
      show l ≠ 15 by omega, show l ≠ 16 by omega,
      show l ≠ 17 by omega]
  · intro s t hEq
    have hinDeq : s.inDeq = t.inDeq := by
      have := hEq 16 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, deqAction])
      simpa [get] using this
    have hcount : s.queue.count = t.queue.count := by
      have := hEq 9 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, deqAction])
      simpa [get] using this
    have hpush : s.queue.push = t.queue.push := by
      have := hEq 6 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, deqAction])
      simpa [get] using this
    have hbyp : s.queue.bypassed = t.queue.bypassed := by
      have := hEq 8 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, deqAction])
      simpa [get] using this
    have hdata : s.queue.data = t.queue.data := by
      have := hEq 11 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, deqAction])
      simpa [get] using this
    have hhead : s.queue.head = t.queue.head := by
      have := hEq 12 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, deqAction])
      simpa [get] using this
    have hpop : s.queue.pop = t.queue.pop := by
      have := hEq 7 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, deqAction])
      simpa [get] using this
    have hhist : s.queue.hist = t.queue.hist := by
      have := hEq 10 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, deqAction])
      simpa [get] using this
    have houtDeq : s.outDeq = t.outDeq := by
      have := hEq 17 (by simp [touchLeaves, readLeaves,
        writeLeaves, derived, deqAction])
      simpa [get] using this
    have hrdy : RatchetFormalLean.BypassQueue.deqReady s.queue =
        RatchetFormalLean.BypassQueue.deqReady t.queue := by
      simp [RatchetFormalLean.BypassQueue.deqReady, hcount,
        hpush, hbyp]
    constructor
    · intro f
      change deqAction.run s = .error f ↔
        deqAction.run t = .error f
      rw [deq_run, deq_run, hinDeq, hrdy, hcount, hpush,
        hdata, hhead, hhist]
      by_cases h1 : t.inDeq <;>
        by_cases h2 :
          RatchetFormalLean.BypassQueue.deqReady t.queue <;>
        by_cases h3 : t.queue.count = 0 <;> simp [h1, h2, h3]
    · intro s' hr
      change deqAction.run s = .ok s' at hr
      rw [deq_run, hinDeq, hrdy, hcount, hpush, hdata,
        hhead, hhist] at hr
      split at hr <;> (try split at hr) <;> (try split at hr) <;> (try split at hr) <;> cases hr <;> refine ⟨?_, ?_, ?_⟩ <;>
        (try change deqAction.run t = .ok _
             rw [deq_run]
             split <;> (try split) <;> (try split) <;> (try split) <;> simp_all <;> exact rfl) <;>
        (try intro l hl
             simp only [writeLeaves, derived, deqAction,
               List.map_cons, List.map_nil, List.mem_cons,
               List.not_mem_nil, or_false] at hl
             rcases hl with rfl | rfl | rfl | rfl <;>
               simp_all [get])

/-! ## Component-level discharge -/

theorem sound (base limit : Nat) :
    ∀ a ∈ (component base limit).actions,
      SummarySound get { a with summary := derived a } := by
  intro a ha
  have hactions : (component base limit).actions =
      [sendOnceAction, upProcessAction, upSendAction,
       deqAction] := rfl
  rw [hactions] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact sendOnce_sound
  · exact upProcess_sound
  · exact upSend_sound
  · exact deq_sound

/-- Census summary is a sub-summary of the derived one,
per action: derivation only adds abstracted leaves. -/
theorem subSummary_derived (base limit : Nat) :
    ∀ a ∈ (component base limit).actions,
      SubSummary a.summary (derived a) := by
  intro a ha
  have hactions : (component base limit).actions =
      [sendOnceAction, upProcessAction, upSendAction,
       deqAction] := rfl
  rw [hactions] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · constructor <;> intro l hl <;>
      simp [readLeaves, writeLeaves, derived,
        sendOnceAction] at hl ⊢ <;> omega
  · constructor <;> intro l hl <;>
      simp [readLeaves, writeLeaves, derived,
        upProcessAction] at hl ⊢ <;> omega
  · constructor <;> intro l hl <;>
      simp [readLeaves, writeLeaves, derived,
        upSendAction] at hl ⊢ <;> omega
  · constructor <;> intro l hl <;>
      simp [readLeaves, writeLeaves, derived,
        deqAction] at hl ⊢ <;> omega

theorem edgeComplete_derived (base limit : Nat) :
    EdgeComplete
      ((component base limit).actions.map
        fun a => { a with summary := derived a })
      (component base limit).edges :=
  edgeComplete_of_bool (by rfl)

theorem order_isLinearExtension (base limit : Nat) :
    isLinearExtension (component base limit).actions
      (component base limit).edges
      (component base limit).order := by
  constructor
  · simp [component]
  · intro e he i j hi hj
    have horder : (component base limit).order =
        List.range 4 := rfl
    rw [horder] at hi hj
    have hi2 : i = e.1 := by
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
      rwa [List.getElem_range] at hget
    have hj2 : j = e.2 := by
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hj
      rwa [List.getElem_range] at hget
    have hedge : (component base limit).edges =
        [(0, 1), (1, 2), (2, 3)] := rfl
    rw [hedge] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> omega

/-- Linear-extension invariance for Top with all
elaboration hypotheses discharged. -/
theorem invariant (base limit : Nat) {o : List Nat}
    (ho : isLinearExtension (component base limit).actions
      (component base limit).edges o) (s : State) :
    SameOutcome
      (execSchedule (component base limit).actions
        (component base limit).order s)
      (execSchedule (component base limit).actions o s) :=
  invariant_of_derived (component base limit) get
    (fun _s _t h => ext h) derived (sound base limit)
    (edgeComplete_derived base limit)
    (order_isLinearExtension base limit) ho s

#print axioms ext
#print axioms sound
#print axioms subSummary_derived
#print axioms edgeComplete_derived
#print axioms invariant

end RatchetFormalLean.Elaboration.TopElab
