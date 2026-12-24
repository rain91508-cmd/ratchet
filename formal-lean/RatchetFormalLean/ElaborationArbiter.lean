import RatchetFormalLean.Elaboration

/-!
Arbiter elaboration: derived summaries for `recv[i]`
(`i < n`) and `arbitrate`, proved sound over an extended
leaf census, with edge completeness and linear-extension
invariance at `n = 4`.

Extended census: census ids kept (`req[i] = i` for
`i < n`, `rrPtrNext = n`, `rrPtr = n + 1`,
`sinkReq = n + 2`, `sinkCount = n + 3`), then
`sinkLast = n + 4`, `policy = n + 5`,
`sinkReady = n + 6`, `inRecv i = n + 7 + 2 * i`,
`outRecvOk i = n + 8 + 2 * i`.

Leaf extensionality needs the whole boundary state, but
`req j` for `j ≥ n` has no census leaf and every id
`≥ n + 7` is taken by the in/out family. So the
`inRecv i` leaf packs `req (n + i)` alongside
`inRecv i` in a `dataFun` value (slot encoded as a
natural); all other leaves carry their field directly.
No action writes an `inRecv` leaf, and neither action
changes `req j` for `j ≥ n` or `inRecv`, so the packing
is invisible to frame/locality except that locality of
`recv[i]` reads `inRecv i` out of the packed leaf.
-/

namespace RatchetFormalLean.Elaboration.Arb

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule
open RatchetFormalLean.Arbiter

/-! ## Leaf projection -/

/-- Injective code of a slot as a natural: two lifecycle
bits below a payload code (`0` = none, `v + 1` = some v). -/
def slotCode (s : Slot Nat) : Nat :=
  (if s.valid then 1 else 0) +
    2 * (if s.consumed then 1 else 0) +
    4 * (match s.payload with
         | none => 0
         | some v => v + 1)

theorem slotCode_inj {a b : Slot Nat}
    (h : slotCode a = slotCode b) : a = b := by
  obtain ⟨av, ac, ap⟩ := a
  obtain ⟨bv, bc, bp⟩ := b
  cases av <;> cases ac <;> cases bv <;> cases bc <;>
    cases ap <;> cases bp <;>
    simp_all [slotCode] <;> omega

/-- Packed `inRecv i` leaf: index 0 is the attempt input,
index 1 codes `req (n + i)` (see module doc). -/
def inLeaf (n : Nat) (s : State) (i : Nat) : LeafVal :=
  .dataFun fun k => match k with
    | 0 => s.inRecv i
    | 1 => some (slotCode (s.req (n + i)))
    | _ => none

def get (n : Nat) (s : State) (l : Nat) : LeafVal :=
  if l < n then .slotNat (s.req l)
  else if l = n then .nextNat s.rrPtrNext
  else if l = n + 1 then .nat s.rrPtr
  else if l = n + 2 then .slotNat s.sinkReq
  else if l = n + 3 then .nat s.sinkCount
  else if l = n + 4 then .nat s.sinkLast
  else if l = n + 5 then .policy s.policy
  else if l = n + 6 then .bool s.sinkReady
  else if (l - (n + 7)) % 2 = 0 then
    inLeaf n s ((l - (n + 7)) / 2)
  else .bool (s.outRecvOk ((l - (n + 8)) / 2))

theorem get_req {n : Nat} {s : State} {j : Nat} (hj : j < n) :
    get n s j = .slotNat (s.req j) := by
  simp [get, hj]

theorem get_next (n : Nat) (s : State) :
    get n s n = .nextNat s.rrPtrNext := by
  simp [get]

theorem get_rrPtr (n : Nat) (s : State) :
    get n s (n + 1) = .nat s.rrPtr := by
  simp [get]

theorem get_sinkReq (n : Nat) (s : State) :
    get n s (n + 2) = .slotNat s.sinkReq := by
  simp [get, show ¬ n + 2 < n by omega]

theorem get_sinkCount (n : Nat) (s : State) :
    get n s (n + 3) = .nat s.sinkCount := by
  simp [get]

theorem get_sinkLast (n : Nat) (s : State) :
    get n s (n + 4) = .nat s.sinkLast := by
  simp [get]

theorem get_policy (n : Nat) (s : State) :
    get n s (n + 5) = .policy s.policy := by
  simp [get]

theorem get_sinkReady (n : Nat) (s : State) :
    get n s (n + 6) = .bool s.sinkReady := by
  simp [get]

theorem get_in (n : Nat) (s : State) (i : Nat) :
    get n s (n + 7 + 2 * i) = inLeaf n s i := by
  have hsub : n + 7 + 2 * i - (n + 7) = 2 * i := by omega
  simp [get, hsub, show ¬ n + 7 + 2 * i < n by omega,
    show n + 7 + 2 * i ≠ n by omega,
    show n + 7 + 2 * i ≠ n + 1 by omega,
    show n + 7 + 2 * i ≠ n + 2 by omega,
    show n + 7 + 2 * i ≠ n + 3 by omega,
    show n + 7 + 2 * i ≠ n + 4 by omega,
    show n + 7 + 2 * i ≠ n + 5 by omega,
    show n + 7 + 2 * i ≠ n + 6 by omega,
    show (2 * i) % 2 = 0 by omega,
    show (2 * i) / 2 = i by omega]

theorem get_out (n : Nat) (s : State) (i : Nat) :
    get n s (n + 8 + 2 * i) = .bool (s.outRecvOk i) := by
  have hsub7 : n + 8 + 2 * i - (n + 7) = 2 * i + 1 := by omega
  have hsub8 : n + 8 + 2 * i - (n + 8) = 2 * i := by omega
  simp [get, hsub7, hsub8, show ¬ n + 8 + 2 * i < n by omega,
    show n + 8 + 2 * i ≠ n by omega,
    show n + 8 + 2 * i ≠ n + 1 by omega,
    show n + 8 + 2 * i ≠ n + 2 by omega,
    show n + 8 + 2 * i ≠ n + 3 by omega,
    show n + 8 + 2 * i ≠ n + 4 by omega,
    show n + 8 + 2 * i ≠ n + 5 by omega,
    show n + 8 + 2 * i ≠ n + 6 by omega,
    show (2 * i) / 2 = i by omega]

theorem inRecv_of_get_in {n : Nat} {s t : State} {i : Nat}
    (h : get n s (n + 7 + 2 * i) = get n t (n + 7 + 2 * i)) :
    s.inRecv i = t.inRecv i := by
  rw [get_in, get_in] at h
  unfold inLeaf at h
  injection h with hfun
  have := congrFun hfun 0
  simpa using this

theorem req_tail_of_get_in {n : Nat} {s t : State} {i : Nat}
    (h : get n s (n + 7 + 2 * i) = get n t (n + 7 + 2 * i)) :
    s.req (n + i) = t.req (n + i) := by
  rw [get_in, get_in] at h
  unfold inLeaf at h
  injection h with hfun
  have h1 := congrFun hfun 1
  simp only [] at h1
  exact slotCode_inj (Option.some.inj h1)

theorem leaf_cases (n l : Nat) :
    l < n ∨ l = n ∨ l = n + 1 ∨ l = n + 2 ∨ l = n + 3 ∨
    l = n + 4 ∨ l = n + 5 ∨ l = n + 6 ∨
    (∃ i, l = n + 7 + 2 * i) ∨ (∃ i, l = n + 8 + 2 * i) := by
  by_cases hlt : l < n + 7
  · omega
  · by_cases hpar : (l - (n + 7)) % 2 = 0
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨(l - (n + 7)) / 2, by omega⟩))))))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨(l - (n + 8)) / 2, by omega⟩))))))))

theorem ext (n : Nat) (s t : State)
    (h : ∀ l, get n s l = get n t l) : s = t := by
  have hreq : s.req = t.req := by
    funext j
    by_cases hj : j < n
    · have hj' := h j
      rw [get_req hj, get_req hj] at hj'
      injection hj'
    · obtain ⟨i, rfl⟩ : ∃ i, j = n + i := ⟨j - n, by omega⟩
      exact req_tail_of_get_in (h (n + 7 + 2 * i))
  have hin : s.inRecv = t.inRecv :=
    funext fun i => inRecv_of_get_in (h (n + 7 + 2 * i))
  have hout : s.outRecvOk = t.outRecvOk := by
    funext i
    have hi := h (n + 8 + 2 * i)
    rw [get_out, get_out] at hi
    injection hi
  have hnext : s.rrPtrNext = t.rrPtrNext := by
    have := h n; rw [get_next, get_next] at this
    injection this
  have hrr : s.rrPtr = t.rrPtr := by
    have := h (n + 1); rw [get_rrPtr, get_rrPtr] at this
    injection this
  have hsink : s.sinkReq = t.sinkReq := by
    have := h (n + 2); rw [get_sinkReq, get_sinkReq] at this
    injection this
  have hcount : s.sinkCount = t.sinkCount := by
    have := h (n + 3); rw [get_sinkCount, get_sinkCount] at this
    injection this
  have hlast : s.sinkLast = t.sinkLast := by
    have := h (n + 4); rw [get_sinkLast, get_sinkLast] at this
    injection this
  have hpol : s.policy = t.policy := by
    have := h (n + 5); rw [get_policy, get_policy] at this
    injection this
  have hready : s.sinkReady = t.sinkReady := by
    have := h (n + 6); rw [get_sinkReady, get_sinkReady] at this
    injection this
  cases s; cases t; simp_all

/-! ## Derived summaries and actions -/

def recvDerived (n i : Nat) : Summary where
  reads := [(n + 7 + 2 * i, .stateRead), (i, .validTest),
            (i, .consumedTest)]
  writes := [(i, .setWrite), (n + 8 + 2 * i, .setWrite)]

def arbDerived (n : Nat) : Summary where
  reads := (List.range n).map (fun i => (i, .validTest)) ++
    [(n + 1, .stateRead), (n + 2, .validTest),
     (n + 2, .consumedTest), (n + 5, .stateRead),
     (n + 6, .stateRead)]
  writes := (List.range n).map (fun i => (i, .consumeWrite)) ++
    [(n, .nextWrite), (n + 2, .setWrite)]

def derivedActions (n : Nat) : List (Action State) :=
  (List.range n).map
    (fun i => { recvAction i with summary := recvDerived n i }) ++
    [{ arbitrateAction n with summary := arbDerived n }]

theorem derivedActions_length (n : Nat) :
    (derivedActions n).length = n + 1 := by
  simp [derivedActions]

theorem recv_subSummary (n i : Nat) :
    SubSummary (recvAction i).summary (recvDerived n i) := by
  constructor <;> intro l hl <;>
    simp [readLeaves, writeLeaves, recvAction, recvDerived] at hl ⊢
  exact Or.inl hl

theorem arb_subSummary (n : Nat) :
    SubSummary (arbitrateAction n).summary (arbDerived n) := by
  constructor <;> intro l hl
  · have hl' : l < n := by
      simpa [readLeaves, arbitrateAction] using hl
    simp [readLeaves, arbDerived, hl']
  · have hl' : l < n ∨ l = n := by
      simpa [writeLeaves, arbitrateAction] using hl
    simp [writeLeaves, arbDerived]
    rcases hl' with hl' | hl'
    · exact Or.inl hl'
    · exact Or.inr (Or.inl hl')

/-! ## Execution depends only on runs, by index -/

theorem execSchedule_congr_run {A B : List (Action State)}
    (h : ∀ i : Nat, Option.map Action.run A[i]? =
      Option.map Action.run B[i]?)
    (o : List Nat) (s : State) :
    execSchedule A o s = execSchedule B o s := by
  have aux : ∀ (o : List Nat) (s : State),
      execActions (o.filterMap (A[·]?)) s =
        execActions (o.filterMap (B[·]?)) s := by
    intro o
    induction o with
    | nil => intro s; rfl
    | cons i rest ih =>
      intro s
      simp only [List.filterMap_cons]
      cases hA : A[i]? with
      | none =>
        have hB : B[i]? = none := by
          have hi := h i
          rw [hA] at hi
          cases hB : B[i]? with
          | none => rfl
          | some b => simp [hB] at hi
        simp [hB, ih]
      | some a =>
        cases hB : B[i]? with
        | none =>
          have hi := h i
          simp [hA, hB] at hi
        | some b =>
          have hrun : a.run = b.run := by
            have hi := h i
            simp [hA, hB] at hi
            exact hi
          show execActions (a :: rest.filterMap (A[·]?)) s =
            execActions (b :: rest.filterMap (B[·]?)) s
          unfold execActions
          rw [hrun]
          cases b.run s with
          | error f => rfl
          | ok s' => exact ih s'
  exact aux o s

theorem derivedActions_lookup_run (n : Nat) (policy : Policy)
    (i : Nat) :
    Option.map Action.run (derivedActions n)[i]? =
      Option.map Action.run (component n policy).actions[i]? := by
  by_cases hi : i < n
  · simp [derivedActions, component, List.getElem?_append, hi]
  · by_cases hin : i = n
    · subst hin
      simp [derivedActions, component]
    · have hgt : n + 1 ≤ i := by omega
      have hlen1 : (derivedActions n).length = n + 1 :=
        derivedActions_length n
      have hlen2 : (component n policy).actions.length = n + 1 := by
        simp [component]
      rw [List.getElem?_eq_none_iff.mpr (by omega),
        List.getElem?_eq_none_iff.mpr (by omega)]

theorem execSchedule_derivedActions (n : Nat) (policy : Policy)
    (o : List Nat) (s : State) :
    execSchedule (derivedActions n) o s =
      execSchedule (component n policy).actions o s :=
  execSchedule_congr_run
    (derivedActions_lookup_run n policy) o s

/-! ## Frame helpers over the leaf projection -/

theorem get_eq_frame_recv {n i : Nat} {s s' : State} {l : Nat}
    (hi : i < n) (hl1 : l ≠ i) (hl2 : l ≠ n + 8 + 2 * i)
    (hreq : ∀ j, j ≠ i → s'.req j = s.req j)
    (hout : ∀ j, j ≠ i → s'.outRecvOk j = s.outRecvOk j)
    (hnext : s'.rrPtrNext = s.rrPtrNext)
    (hrr : s'.rrPtr = s.rrPtr)
    (hsink : s'.sinkReq = s.sinkReq)
    (hcount : s'.sinkCount = s.sinkCount)
    (hlast : s'.sinkLast = s.sinkLast)
    (hpol : s'.policy = s.policy)
    (hready : s'.sinkReady = s.sinkReady)
    (hin : s'.inRecv = s.inRecv) :
    get n s' l = get n s l := by
  rcases leaf_cases n l with h | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [get_req h, get_req h, hreq l hl1]
  · rw [get_next, get_next, hnext]
  · rw [get_rrPtr, get_rrPtr, hrr]
  · rw [get_sinkReq, get_sinkReq, hsink]
  · rw [get_sinkCount, get_sinkCount, hcount]
  · rw [get_sinkLast, get_sinkLast, hlast]
  · rw [get_policy, get_policy, hpol]
  · rw [get_sinkReady, get_sinkReady, hready]
  · rw [get_in, get_in]
    unfold inLeaf
    congr 1
    funext k
    cases k with
    | zero => simp [hin]
    | succ k =>
      cases k with
      | zero =>
        simp only []
        rw [hreq (n + j) (by omega)]
      | succ k => rfl
  · have hji : j ≠ i := by
      intro hji; apply hl2; rw [hji]
    rw [get_out, get_out, hout j hji]

theorem get_eq_frame_arb {n : Nat} {s s' : State} {l : Nat}
    (hl : l ∉ writeLeaves (arbDerived n))
    (hreqTail : ∀ j, s'.req (n + j) = s.req (n + j))
    (hrr : s'.rrPtr = s.rrPtr)
    (hcount : s'.sinkCount = s.sinkCount)
    (hlast : s'.sinkLast = s.sinkLast)
    (hpol : s'.policy = s.policy)
    (hready : s'.sinkReady = s.sinkReady)
    (hin : s'.inRecv = s.inRecv)
    (hout : s'.outRecvOk = s.outRecvOk) :
    get n s' l = get n s l := by
  have hnot : ¬ (l < n ∨ l = n ∨ l = n + 2) := by
    intro h
    apply hl
    simp [writeLeaves, arbDerived]
    exact h
  rcases leaf_cases n l with h | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact absurd (Or.inl h) hnot
  · exact absurd (Or.inr (Or.inl rfl)) hnot
  · rw [get_rrPtr, get_rrPtr, hrr]
  · exact absurd (Or.inr (Or.inr rfl)) hnot
  · rw [get_sinkCount, get_sinkCount, hcount]
  · rw [get_sinkLast, get_sinkLast, hlast]
  · rw [get_policy, get_policy, hpol]
  · rw [get_sinkReady, get_sinkReady, hready]
  · rw [get_in, get_in]
    unfold inLeaf
    congr 1
    funext k
    cases k with
    | zero => simp [hin]
    | succ k =>
      cases k with
      | zero => simp only []; rw [hreqTail j]
      | succ k => rfl
  · rw [get_out, get_out, hout]

/-! ## `recv[i]` soundness -/

theorem recv_run_none {i : Nat} {s : State}
    (h : s.inRecv i = none) :
    (recvAction i).run s = .ok s := by
  unfold recvAction
  simp [h]

theorem recv_run_some_free {i : Nat} {s : State} {v : Nat}
    {slot : Slot Nat}
    (h : s.inRecv i = some v)
    (hrdy : (s.req i).freeForSet = true)
    (hset : (s.req i).set v = .ok slot) :
    (recvAction i).run s =
      .ok { s with req := updateReq s.req i slot,
                   outRecvOk := fun j =>
                     if j = i then true else s.outRecvOk j } := by
  unfold recvAction
  simp [h, tryCall, derivedRdy, hrdy, hset, Except.map]

theorem recv_run_some_notfree {i : Nat} {s : State} {v : Nat}
    (h : s.inRecv i = some v)
    (hrdy : (s.req i).freeForSet = false) :
    (recvAction i).run s =
      .ok { s with outRecvOk := fun j =>
              if j = i then false else s.outRecvOk j } := by
  unfold recvAction
  simp [h, tryCall, derivedRdy, hrdy]

theorem recv_sound {n i : Nat} (hi : i < n) :
    SummarySound (get n)
      { recvAction i with summary := recvDerived n i } := by
  constructor
  · intro s s' hr l hl
    have hl' : l ≠ i ∧ l ≠ n + 8 + 2 * i := by
      simpa [writeLeaves, recvDerived] using hl
    cases hin : s.inRecv i with
    | none =>
      rw [recv_run_none hin] at hr
      cases hr
      rfl
    | some v =>
      by_cases hrdy : (s.req i).freeForSet = true
      · obtain ⟨slot, hset, -, -, -⟩ :=
          Slot.set_ok_of_free (v := v) hrdy
        rw [recv_run_some_free hin hrdy hset] at hr
        cases hr
        apply get_eq_frame_recv hi hl'.1 hl'.2 <;>
          simp [updateReq]
        · intro j hj; simp [hj]
        · intro j hj; simp [hj]
      · have hrdy' : (s.req i).freeForSet = false := by
          cases hf : (s.req i).freeForSet with
          | false => rfl
          | true => exact absurd hf hrdy
        rw [recv_run_some_notfree hin hrdy'] at hr
        cases hr
        apply get_eq_frame_recv hi hl'.1 hl'.2 <;> simp
        intro j hj; simp [hj]
  · intro s t hEq
    have hin : s.inRecv i = t.inRecv i :=
      inRecv_of_get_in (hEq (n + 7 + 2 * i) (by
        simp [touchLeaves, readLeaves, writeLeaves, recvDerived]))
    have hreqi : s.req i = t.req i := by
      have h := hEq i (by
        simp [touchLeaves, readLeaves, writeLeaves, recvDerived])
      rw [get_req hi, get_req hi] at h
      injection h
    have houti : s.outRecvOk i = t.outRecvOk i := by
      have h := hEq (n + 8 + 2 * i) (by
        simp [touchLeaves, readLeaves, writeLeaves, recvDerived])
      rw [get_out, get_out] at h
      injection h
    cases hinS : s.inRecv i with
    | none =>
      have hinT : t.inRecv i = none := by rw [← hin, hinS]
      have hs := recv_run_none hinS
      have ht := recv_run_none hinT
      constructor
      · intro f; simp [hs, ht]
      · intro s' hr
        rw [hs] at hr; cases hr
        refine ⟨t, ht, fun l hl => ?_⟩
        simp only [writeLeaves, recvDerived, List.map_cons,
          List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hl
        rcases hl with rfl | rfl
        · rw [get_req hi, get_req hi, hreqi]
        · rw [get_out, get_out, houti]
    | some v =>
      have hinT : t.inRecv i = some v := by rw [← hin, hinS]
      by_cases hrdy : (s.req i).freeForSet = true
      · have hrdyT : (t.req i).freeForSet = true := by
          rw [← hreqi]; exact hrdy
        obtain ⟨slot, hset, -, -, -⟩ :=
          Slot.set_ok_of_free (v := v) hrdy
        have hsetT : (t.req i).set v = .ok slot := by
          rw [← hreqi]; exact hset
        have hs := recv_run_some_free hinS hrdy hset
        have ht := recv_run_some_free hinT hrdyT hsetT
        constructor
        · intro f; simp [hs, ht]
        · intro s' hr
          rw [hs] at hr; cases hr
          refine ⟨_, ht, fun l hl => ?_⟩
          simp only [writeLeaves, recvDerived, List.map_cons,
            List.map_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hl
          rcases hl with rfl | rfl
          · simp only [get_req hi]
            simp [updateReq]
          · simp only [get_out]
            simp
      · have hrdy' : (s.req i).freeForSet = false := by
          cases hf : (s.req i).freeForSet with
          | false => rfl
          | true => exact absurd hf hrdy
        have hrdyT : (t.req i).freeForSet = false := by
          rw [← hreqi]; exact hrdy'
        have hs := recv_run_some_notfree hinS hrdy'
        have ht := recv_run_some_notfree hinT hrdyT
        constructor
        · intro f; simp [hs, ht]
        · intro s' hr
          rw [hs] at hr; cases hr
          refine ⟨_, ht, fun l hl => ?_⟩
          simp only [writeLeaves, recvDerived, List.map_cons,
            List.map_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hl
          rcases hl with rfl | rfl
          · rw [get_req hi, get_req hi, hreqi]
          · simp only [get_out]
            simp

/-! ## `arbitrate` scan lemmas -/

theorem tryCall_none {σ α : Type} {rdy : σ → Bool}
    {body : σ → Except Fault (σ × α)} {s s1 : σ}
    (h : tryCall rdy body s = .ok (s1, none)) : s1 = s := by
  unfold tryCall at h
  by_cases hrdy : rdy s = true
  · simp [hrdy] at h
    cases hb : body s with
    | error f => simp [hb] at h
    | ok p => obtain ⟨s2, a⟩ := p; simp [hb] at h
  · have hrdy' : rdy s = false := by
      cases hf : rdy s with
      | false => rfl
      | true => exact absurd hf hrdy
    simp [hrdy'] at h
    exact h.symm

theorem tryCall_some {σ α : Type} {rdy : σ → Bool}
    {body : σ → Except Fault (σ × α)} {s s1 : σ} {a : α}
    (h : tryCall rdy body s = .ok (s1, some a)) :
    body s = .ok (s1, a) := by
  unfold tryCall at h
  by_cases hrdy : rdy s = true
  · simp [hrdy] at h
    cases hb : body s with
    | error f => simp [hb] at h
    | ok p =>
      obtain ⟨s2, b⟩ := p
      simp [hb] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  · have hrdy' : rdy s = false := by
      cases hf : rdy s with
      | false => rfl
      | true => exact absurd hf hrdy
    simp [hrdy'] at h

/-- Frame fields of the scan: only `req j` (`j < n`),
`sinkReq`, and `rrPtrNext` may change. -/
theorem scan_frame_aux : ∀ (d n : Nat) (s : State)
    (start k : Nat), n - k ≤ d → ∀ s' : State,
    arbitrateScan n s start k = .ok s' →
    s'.rrPtr = s.rrPtr ∧ s'.policy = s.policy ∧
    s'.sinkReady = s.sinkReady ∧ s'.sinkCount = s.sinkCount ∧
    s'.sinkLast = s.sinkLast ∧ s'.inRecv = s.inRecv ∧
    s'.outRecvOk = s.outRecvOk ∧
    ∀ j, s'.req (n + j) = s.req (n + j) := by
  intro d
  induction d with
  | zero =>
    intro n s start k hd s' h
    have hk : ¬ k < n := by omega
    rw [arbitrateScan.eq_def] at h
    simp [hk] at h
    cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j => rfl⟩
  | succ d ih =>
    intro n s start k hd s' h
    by_cases hk : k < n
    · by_cases hv : (s.req ((start + k) % n)).valid = true
      · rw [arbitrateScan.eq_def] at h
        simp only [hk, ite_true, hv] at h
        cases hpeek : (s.req ((start + k) % n)).peek with
        | error f => simp [hpeek] at h
        | ok v =>
          simp only [hpeek] at h
          cases htry : tryCall sendRdy
              (fun s => s.sinkReq.set v |>.map fun slot =>
                ({ s with sinkReq := slot }, ())) s with
          | error f => simp [htry] at h
          | ok p =>
            obtain ⟨s1, opt⟩ := p
            cases opt with
            | none =>
              simp only [htry] at h
              have hs1 : s1 = s := tryCall_none htry
              subst hs1
              cases h
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                fun j => rfl⟩
            | some val =>
              simp only [htry] at h
              have hbody := tryCall_some htry
              cases hset : s.sinkReq.set v with
              | error f => simp [hset, Except.map] at hbody
              | ok slot =>
                simp only [hset, Except.map] at hbody
                have hs1 : s1 = { s with sinkReq := slot } := by
                  injection hbody with hpair
                  have hfst := congrArg Prod.fst hpair
                  exact hfst.symm
                subst hs1
                cases hconsume : (s.req ((start + k) % n)).consume with
                | error f => simp [hconsume] at h
                | ok p2 =>
                  obtain ⟨slot2, w⟩ := p2
                  simp only [hconsume] at h
                  cases h
                  have hi_lt : (start + k) % n < n :=
                    Nat.mod_lt _ (by omega)
                  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    fun j => ?_⟩
                  simp [updateReq, show n + j ≠ (start + k) % n by omega]
      · have hv' : (s.req ((start + k) % n)).valid = false := by
          cases hf : (s.req ((start + k) % n)).valid with
          | false => rfl
          | true => exact absurd hf hv
        rw [arbitrateScan.eq_def] at h
        simp [hk, hv'] at h
        exact ih n s start (k + 1) (by omega) s' h
    · rw [arbitrateScan.eq_def] at h
      simp [hk] at h
      cases h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j => rfl⟩

theorem scan_frame {n : Nat} {s : State} {start k : Nat}
    {s' : State} (h : arbitrateScan n s start k = .ok s') :
    s'.rrPtr = s.rrPtr ∧ s'.policy = s.policy ∧
    s'.sinkReady = s.sinkReady ∧ s'.sinkCount = s.sinkCount ∧
    s'.sinkLast = s.sinkLast ∧ s'.inRecv = s.inRecv ∧
    s'.outRecvOk = s.outRecvOk ∧
    ∀ j, s'.req (n + j) = s.req (n + j) :=
  scan_frame_aux (n - k) n s start k (Nat.le_refl _) s' h

/-- Locality of the scan: outcome determined by
`req j` (`j < n`), `sinkReq`, `sinkReady` (and the
start index, itself determined by `policy`/`rrPtr`);
written leaves are `req j` (`j < n`), `sinkReq`,
`rrPtrNext`. -/
theorem scan_local_aux : ∀ (d n : Nat) (s t : State)
    (start k : Nat), n - k ≤ d →
    (∀ j, j < n → s.req j = t.req j) →
    s.sinkReq = t.sinkReq → s.sinkReady = t.sinkReady →
    s.rrPtrNext = t.rrPtrNext →
    (∀ f, arbitrateScan n s start k = .error f ↔
      arbitrateScan n t start k = .error f) ∧
    ∀ s', arbitrateScan n s start k = .ok s' →
      ∃ t', arbitrateScan n t start k = .ok t' ∧
        (∀ j, j < n → s'.req j = t'.req j) ∧
        s'.sinkReq = t'.sinkReq ∧
        s'.rrPtrNext = t'.rrPtrNext := by
  intro d
  induction d with
  | zero =>
    intro n s t start k hd hreq hsink hready hnext
    have hk : ¬ k < n := by omega
    have hs : arbitrateScan n s start k = .ok s := by
      rw [arbitrateScan.eq_def]; simp [hk]
    have ht : arbitrateScan n t start k = .ok t := by
      rw [arbitrateScan.eq_def]; simp [hk]
    constructor
    · intro f; simp [hs, ht]
    · intro s' h
      rw [hs] at h; cases h
      exact ⟨t, ht, hreq, hsink, hnext⟩
  | succ d ih =>
    intro n s t start k hd hreq hsink hready hnext
    by_cases hk : k < n
    · have hi_lt : (start + k) % n < n := Nat.mod_lt _ (by omega)
      have hreqi : s.req ((start + k) % n) =
          t.req ((start + k) % n) := hreq _ hi_lt
      by_cases hv : (s.req ((start + k) % n)).valid = true
      · have hvT : (t.req ((start + k) % n)).valid = true := by
          rw [← hreqi]; exact hv
        cases hpeek : (s.req ((start + k) % n)).peek with
        | error f =>
          have hpeekT : (t.req ((start + k) % n)).peek =
              .error f := by rw [← hreqi]; exact hpeek
          have hs : arbitrateScan n s start k = .error f := by
            rw [arbitrateScan.eq_def]; simp [hk, hv, hpeek]
          have ht : arbitrateScan n t start k = .error f := by
            rw [arbitrateScan.eq_def]; simp [hk, hvT, hpeekT]
          constructor
          · intro g; simp [hs, ht]
          · intro s' h; rw [hs] at h; cases h
        | ok v =>
          have hpeekT : (t.req ((start + k) % n)).peek =
              .ok v := by rw [← hreqi]; exact hpeek
          have hrdy_eq : sendRdy s = sendRdy t := by
            unfold sendRdy derivedRdy
            rw [hsink, hready]
          by_cases hrdy : sendRdy s = true
          · have hrdyT : sendRdy t = true := by
              rw [← hrdy_eq]; exact hrdy
            have hfree : s.sinkReq.freeForSet = true := by
              unfold sendRdy derivedRdy at hrdy
              simp at hrdy
              exact hrdy.1
            obtain ⟨slot, hset, -, -, -⟩ :=
              Slot.set_ok_of_free (v := v) hfree
            have hsetT : t.sinkReq.set v = .ok slot := by
              rw [← hsink]; exact hset
            have htryS : tryCall sendRdy
                (fun s => s.sinkReq.set v |>.map fun slot =>
                  ({ s with sinkReq := slot }, ())) s =
                .ok ({ s with sinkReq := slot }, some ()) := by
              unfold tryCall
              simp [hrdy, hset, Except.map]
            have htryT : tryCall sendRdy
                (fun s => s.sinkReq.set v |>.map fun slot =>
                  ({ s with sinkReq := slot }, ())) t =
                .ok ({ t with sinkReq := slot }, some ()) := by
              unfold tryCall
              simp [hrdyT, hsetT, Except.map]
            cases hconsume : (s.req ((start + k) % n)).consume with
            | error f =>
              have hconsumeT :
                  (t.req ((start + k) % n)).consume =
                    .error f := by
                rw [← hreqi]; exact hconsume
              have hs : arbitrateScan n s start k = .error f := by
                rw [arbitrateScan.eq_def]
                simp [hk, hv, hpeek, htryS, hconsume]
              have ht : arbitrateScan n t start k = .error f := by
                rw [arbitrateScan.eq_def]
                simp [hk, hvT, hpeekT, htryT, hconsumeT]
              constructor
              · intro g; simp [hs, ht]
              · intro s' h; rw [hs] at h; cases h
            | ok p2 =>
              obtain ⟨slot2, w⟩ := p2
              have hconsumeT :
                  (t.req ((start + k) % n)).consume =
                    .ok (slot2, w) := by
                rw [← hreqi]; exact hconsume
              have hs : arbitrateScan n s start k =
                  .ok { s with sinkReq := slot,
                               req := updateReq s.req
                                 ((start + k) % n) slot2,
                               rrPtrNext := Next.set
                                 (((start + k) % n + 1) % n) } := by
                rw [arbitrateScan.eq_def]
                simp [hk, hv, hpeek, htryS, hconsume]
              have ht : arbitrateScan n t start k =
                  .ok { t with sinkReq := slot,
                               req := updateReq t.req
                                 ((start + k) % n) slot2,
                               rrPtrNext := Next.set
                                 (((start + k) % n + 1) % n) } := by
                rw [arbitrateScan.eq_def]
                simp [hk, hvT, hpeekT, htryT, hconsumeT]
              constructor
              · intro g; simp [hs, ht]
              · intro s' h
                rw [hs] at h; cases h
                refine ⟨_, ht, ?_, rfl, rfl⟩
                intro j hj
                by_cases hji : j = (start + k) % n
                · subst hji; simp [updateReq]
                · simp [updateReq, hji, hreq j hj]
          · have hrdy' : sendRdy s = false := by
              cases hf : sendRdy s with
              | false => rfl
              | true => exact absurd hf hrdy
            have hrdyT : sendRdy t = false := by
              rw [← hrdy_eq]; exact hrdy'
            have hs : arbitrateScan n s start k = .ok s := by
              rw [arbitrateScan.eq_def]
              simp [hk, hv, hpeek, tryCall, hrdy']
            have ht : arbitrateScan n t start k = .ok t := by
              rw [arbitrateScan.eq_def]
              simp [hk, hvT, hpeekT, tryCall, hrdyT]
            constructor
            · intro g; simp [hs, ht]
            · intro s' h
              rw [hs] at h; cases h
              exact ⟨t, ht, hreq, hsink, hnext⟩
      · have hv' : (s.req ((start + k) % n)).valid = false := by
          cases hf : (s.req ((start + k) % n)).valid with
          | false => rfl
          | true => exact absurd hf hv
        have hvT : (t.req ((start + k) % n)).valid = false := by
          rw [← hreqi]; exact hv'
        have hs : arbitrateScan n s start k =
            arbitrateScan n s start (k + 1) := by
          rw [arbitrateScan.eq_def]; simp [hk, hv']
        have ht : arbitrateScan n t start k =
            arbitrateScan n t start (k + 1) := by
          rw [arbitrateScan.eq_def]; simp [hk, hvT]
        rw [hs, ht]
        exact ih n s t start (k + 1) (by omega)
          hreq hsink hready hnext
    · have hs : arbitrateScan n s start k = .ok s := by
        rw [arbitrateScan.eq_def]; simp [hk]
      have ht : arbitrateScan n t start k = .ok t := by
        rw [arbitrateScan.eq_def]; simp [hk]
      constructor
      · intro f; simp [hs, ht]
      · intro s' h
        rw [hs] at h; cases h
        exact ⟨t, ht, hreq, hsink, hnext⟩

theorem scan_local {n : Nat} {s t : State} {start k : Nat}
    (hreq : ∀ j, j < n → s.req j = t.req j)
    (hsink : s.sinkReq = t.sinkReq)
    (hready : s.sinkReady = t.sinkReady)
    (hnext : s.rrPtrNext = t.rrPtrNext) :
    (∀ f, arbitrateScan n s start k = .error f ↔
      arbitrateScan n t start k = .error f) ∧
    ∀ s', arbitrateScan n s start k = .ok s' →
      ∃ t', arbitrateScan n t start k = .ok t' ∧
        (∀ j, j < n → s'.req j = t'.req j) ∧
        s'.sinkReq = t'.sinkReq ∧
        s'.rrPtrNext = t'.rrPtrNext :=
  scan_local_aux (n - k) n s t start k (Nat.le_refl _)
    hreq hsink hready hnext

/-! ## `arbitrate` soundness -/

theorem arb_run (n : Nat) (s : State) :
    (arbitrateAction n).run s =
      arbitrateScan n s
        (match s.policy with
         | .fixedPriority => 0
         | .roundRobin => s.rrPtr) 0 := rfl

theorem arb_sound (n : Nat) :
    SummarySound (get n)
      { arbitrateAction n with summary := arbDerived n } := by
  constructor
  · intro s s' hr l hl
    rw [arb_run] at hr
    obtain ⟨hrr, hpol, hready, hcount, hlast, hin, hout,
      htail⟩ := scan_frame hr
    exact get_eq_frame_arb hl htail hrr hcount hlast hpol
      hready hin hout
  · intro s t hEq
    have hmem : ∀ l, l ∈ touchLeaves (arbDerived n) →
        get n s l = get n t l := hEq
    have hreq : ∀ j, j < n → s.req j = t.req j := by
      intro j hj
      have h := hmem j (by
        simp [touchLeaves, readLeaves, writeLeaves, arbDerived,
          hj])
      rw [get_req hj, get_req hj] at h
      injection h
    have hrr : s.rrPtr = t.rrPtr := by
      have h := hmem (n + 1) (by
        simp [touchLeaves, readLeaves, writeLeaves, arbDerived])
      rw [get_rrPtr, get_rrPtr] at h
      injection h
    have hsink : s.sinkReq = t.sinkReq := by
      have h := hmem (n + 2) (by
        simp [touchLeaves, readLeaves, writeLeaves, arbDerived])
      rw [get_sinkReq, get_sinkReq] at h
      injection h
    have hpol : s.policy = t.policy := by
      have h := hmem (n + 5) (by
        simp [touchLeaves, readLeaves, writeLeaves, arbDerived])
      rw [get_policy, get_policy] at h
      injection h
    have hready : s.sinkReady = t.sinkReady := by
      have h := hmem (n + 6) (by
        simp [touchLeaves, readLeaves, writeLeaves, arbDerived])
      rw [get_sinkReady, get_sinkReady] at h
      injection h
    have hnext : s.rrPtrNext = t.rrPtrNext := by
      have h := hmem n (by
        simp [touchLeaves, readLeaves, writeLeaves, arbDerived])
      rw [get_next, get_next] at h
      injection h
    have hstart :
        (match s.policy with
         | .fixedPriority => 0
         | .roundRobin => s.rrPtr) =
        (match t.policy with
         | .fixedPriority => 0
         | .roundRobin => t.rrPtr) := by
      cases hp : s.policy with
      | fixedPriority =>
        have ht : t.policy = .fixedPriority := by
          rw [← hpol, hp]
        simp [ht]
      | roundRobin =>
        have ht : t.policy = .roundRobin := by
          rw [← hpol, hp]
        simp [ht, hrr]
    have hlocal := scan_local (n := n) (s := s) (t := t)
      (start := match s.policy with
        | .fixedPriority => 0
        | .roundRobin => s.rrPtr) (k := 0)
      hreq hsink hready hnext
    constructor
    · intro f
      rw [arb_run, arb_run, ← hstart]
      exact hlocal.1 f
    · intro s' hr
      rw [arb_run] at hr
      obtain ⟨t', ht', hreq', hsink', hnext'⟩ := hlocal.2 s' hr
      refine ⟨t', ?_, fun l hl => ?_⟩
      · rw [arb_run, ← hstart]; exact ht'
      · have hl' : l < n ∨ l = n ∨ l = n + 2 := by
          simpa [writeLeaves, arbDerived] using hl
        rcases hl' with hl' | rfl | rfl
        · rw [get_req hl', get_req hl', hreq' l hl']
        · rw [get_next, get_next, hnext']
        · rw [get_sinkReq, get_sinkReq, hsink']

theorem sound_all (n : Nat) :
    ∀ a ∈ derivedActions n, SummarySound (get n) a := by
  intro a ha
  simp only [derivedActions, List.mem_append, List.mem_map,
    List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at ha
  rcases ha with ⟨i, hi, rfl⟩ | rfl
  · exact recv_sound hi
  · exact arb_sound n

/-! ## Edge completeness and invariance at `n = 4` -/

theorem edgeComplete_four (policy : Policy) :
    EdgeComplete (derivedActions 4) (component 4 policy).edges :=
  edgeComplete_of_bool (by rfl)

theorem order_isLinearExtension (n : Nat) (policy : Policy) :
    isLinearExtension (derivedActions n)
      (component n policy).edges (component n policy).order := by
  constructor
  · simp [component, derivedActions_length]
  · intro e he i j hi hj
    simp only [component, List.mem_map, List.mem_range] at he
    obtain ⟨a, ha, rfl⟩ := he
    simp only [component] at hi hj
    by_cases hi' : i < n + 1 <;> by_cases hj' : j < n + 1 <;>
      simp [hi', hj'] at hi hj
    omega

theorem invariant_four (policy : Policy) {o : List Nat}
    (ho : isLinearExtension (component 4 policy).actions
      (component 4 policy).edges o) (s : State) :
    SameOutcome
      (execSchedule (component 4 policy).actions
        (component 4 policy).order s)
      (execSchedule (component 4 policy).actions o s) := by
  have hlen : (derivedActions 4).length =
      (component 4 policy).actions.length := by
    simp [derivedActions_length, component]
  have ho' : isLinearExtension (derivedActions 4)
      (component 4 policy).edges o := by
    refine ⟨?_, ho.2⟩
    rw [hlen]; exact ho.1
  have h := linearExtension_invariant (derivedActions 4)
    (component 4 policy).edges (get 4) (ext 4)
    (sound_all 4) (edgeComplete_four policy)
    (order_isLinearExtension 4 policy) ho' s
  rwa [execSchedule_derivedActions, execSchedule_derivedActions] at h

theorem tick_invariant_four (policy : Policy) {o : List Nat}
    (ho : isLinearExtension (component 4 policy).actions
      (component 4 policy).edges o) (s : State) :
    SameOutcome (tick (component 4 policy) s)
      (match (component 4 policy).commit s with
       | .ok s' =>
         execSchedule (component 4 policy).actions o s'
       | .error f => .error f) := by
  unfold tick
  cases hc : (component 4 policy).commit s with
  | error f => exact SameOutcome.refl _
  | ok s' => exact invariant_four policy ho s'

end RatchetFormalLean.Elaboration.Arb

#print axioms RatchetFormalLean.Elaboration.Arb.ext
#print axioms RatchetFormalLean.Elaboration.Arb.recv_sound
#print axioms RatchetFormalLean.Elaboration.Arb.arb_sound
#print axioms RatchetFormalLean.Elaboration.Arb.sound_all
#print axioms RatchetFormalLean.Elaboration.Arb.recv_subSummary
#print axioms RatchetFormalLean.Elaboration.Arb.arb_subSummary
#print axioms RatchetFormalLean.Elaboration.Arb.execSchedule_derivedActions
#print axioms RatchetFormalLean.Elaboration.Arb.edgeComplete_four
#print axioms RatchetFormalLean.Elaboration.Arb.invariant_four
#print axioms RatchetFormalLean.Elaboration.Arb.tick_invariant_four
