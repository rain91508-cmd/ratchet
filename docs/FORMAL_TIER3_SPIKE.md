# Formal Tier 3 spike — Lean proof-assistant discharge

2026-12-23. Spike verdict: **PASS** against the spike
gates in the contract tiers plan. One queue invariant
end-to-end in Lean: semantics slice, differential gate,
spec definition, contract VCs in C2 form, kernel-checked
proof, SMT cross-check of the same invariant/contracts.
No corpus verdict changes; nothing in the SMT discharge
path is altered. CI wiring for Lean is **deferred**
(adding a Lean toolchain job to CI is a separate ruling);
`formal-lean/check.sh` is the local check, skip-with-lines
when the toolchain is absent.

## Toolchain

Lean 4.37.1 (elan, `leanprover/lean4:v4.37.1` pinned in
`formal-lean/lean-toolchain`), Lake 5.0.0. Lean core
only — no Mathlib, no other dependencies. The spike
proof uses core tactics (`omega`, `simp`, `rcases`-free
case splits); two Mathlib/Std-isms were hit and removed
(`set ... with`, `Nat.ModEq`), which is itself a data
point: core-only Lean is workable for this class, and
adopting Mathlib later is a dependency ruling, not a
prerequisite.

## What was built

`formal-lean/` (Lake project):

- `RatchetFormalLean/BypassQueue.lean` (520 lines):
  - Semantics slice (~150 lines): boundary state
    (data slots as `Option Nat`, head/tail/count,
    push/pop/bypassed pending, ghost `hist`), tick =
    commit (`up_state`) then callees in schedule order
    enq → deq → peek, readiness (`ok`) at each schedule
    point, one attempt per callee per tick. Payload
    abstracted to `Nat`; indices/count `Nat` (wrap
    unreachable under the invariant, proved).
    Abstractions are stated in the file header.
  - Spec definitions (~40 lines): `QueueInvariant`
    (mirrors SMT `bypass_queue_invariant` + ghost
    history equation), `queueHasRoom` /
    `queueNonempty` / `queueRoom` mirroring the
    Tier 1/2 `#[spec]` helpers.
  - Proof (~330 lines): `commit_spec` (pending clear,
    `hist = count` after commit), `enqPhase_inv`,
    `deqPhase_inv`, `step_inv` (generic capacity `n`,
    any `n > 0` — stronger than the SMT corpus
    specialization), `reachable_init_inv` over input
    traces, and contract VCs `enq_vc` / `deq_vc` in
    C2 form `I ∧ R ⇒ E` with `R`/`E` at the callee
    schedule-point snapshots, mirroring the model's
    `#[requires]`/`#[ensures]`.
- `Differential.lean` (90 lines): trace replay checker.
- `check.sh`: lake build + trace regeneration + replay;
  skip-with-lines without a toolchain.

`crates/ratchet-formal/tests/tier3_differential.rs`
(199 lines): drives the Rust simulator and the formal
encoder on identical attempt traces, asserts agreement
every cycle, writes `formal-lean/traces/bypass_queue.txt`.

## Differential gate (before proof counts)

9,626 cycles, 402 resets: directed prefix (bypass,
fill, drain, peek-after-deq) + 200×24 random at `N=2`
and the same at `N=4`, fixed seed. Three-way agreement
every cycle on acceptance, deq/peek returns, boundary
count/head/tail, push/pop/bypassed valids, ghost hist:

- Rust simulator = formal encoder (asserted in the
  Rust harness while generating the trace);
- Lean `step` = trace (replay checker, exit nonzero on
  any field mismatch).

Negative control: a one-field trace mutation
(count 0→1) fails replay at cycle 0 naming the field.
The semantics slice is therefore evidence-backed, not
assumed: tick order (commit before callees, pending
visible at the boundary) was established empirically
from the simulator before encoding it in Lean.

## Proof and cross-engine comparison

- `lake build` clean (one deprecation warning class
  fixed; no `sorry`). Clean build ~2.8 s wall under
  load; proof checking is not a cost factor at this
  scale.
- Axioms (`#print axioms` on all four verdicts):
  `propext`, `Classical.choice`, `Quot.sound` — the
  standard Lean core axioms, no `sorryAx`, no custom
  axioms. Trusted base per verdict: Lean kernel +
  this semantics encoding (differentially gated above).
- SMT path for the same contract/invariant: existing
  machinery, **not** a Lean→SMT translator (that remains
  the +2–4 pw item beyond the spike). Re-run under
  pair-required, solvers required:
  `g2_bypass_queue_invariant` (N=2) base/step/safety
  UNSAT both solvers (~0.02–0.04 s per leg);
  `c2_g1_contract_discharge_corpus` PASS incl.
  BypassQueue enq/deq ensures + non-vacuity +
  never-panics. Same invariant, same contracts, two
  engines, agreeing verdicts. The Lean verdict is
  generic-`n`; the SMT verdict is at corpus
  specialization — stated, not conflated.

## Measurement

- Semantics slice: ~150 lines for one component class
  (single pending slot + bypass + ghost). The tick
  structure (commit → callees in schedule order,
  boundary pending) is the reusable part; per-component
  state/callee bodies are not.
- Spec + VC statement: ~40 lines spec, VCs stated
  directly in C2 form with no VC generator — statement
  effort is small once the semantics exists; a
  generator from the `#[requires]`/`#[ensures]` surface
  is unbuilt and unmeasured.
- Proof: ~330 lines, mostly case splits
  (pop × push × bypassed) with `omega` closing
  arithmetic and three explicit tail-relation mod
  lemmas. No interactive proof search was needed;
  agent-written, kernel-checked.
- Differential harness: ~290 lines total (Rust + Lean),
  reusable shape per component (trace format is
  queue-specific in its fields).
- Wall time for the spike session: toolchain install
  ~4.5 min download; the rest dominated by proof
  iteration against Lean core lemma names, not by
  proof difficulty.

## Re-priced Tier 3 coverage

Spike supports the lower half of the plan's 25–50 pw,
conditional on semantics being shared/generated rather
than hand-written per component:

- General CL semantics in Lean (pending batches,
  families, hierarchy, schedule DAG, all leaf kinds):
  the long pole, **8–16 pw**. The spike covers one
  pending-slot shape; batch/family/hierarchy are
  unmeasured.
- VC generation from the contract surface + leaf
  binding tables: **3–6 pw** (unmeasured; statements
  were hand-written here).
- Lean→SMT translator + fragment checker: **+2–4 pw**
  (unchanged from plan; not attempted).
- Proof engineering: invariant-class properties at
  this difficulty are cheap (sub-day per component
  once semantics exists); quantified/recursive specs
  are the actual Tier 3 customer and remain unmeasured
  by this spike — no corpus contract needs one today.
- Differential gating per component: trace harness
  shape generalizes; budget inside semantics work.

Meaningful coverage re-price: **20–40 pw**, vs plan
25–50. Kill criteria check: semantics differential
gate PASS (no irreconcilable disagreement); proof cost
well under any plausible budget for this property
class. Neither kill criterion fired.

## Named limitations / refusals

- One attempt per callee per tick (encoded-TS input
  shape); second same-cycle call readiness is outside
  the slice.
- Poison/fault behavior abstracted (totality stays an
  SMT-side obligation class).
- No VC generator, no Lean→SMT translator, no CI job —
  each a separate ruling.
- Spec definitions are hand-mirrored from the Rust
  `#[spec]` helpers; no mechanical link yet (a renamed
  Rust spec would not break the Lean build — the
  differential gate covers semantics, not spec text).
