# Formal Tier 3 step 2 — general CL semantics in Lean

2026-12-24. Semantics core + three instantiations,
differentially gated. Companion to
`docs/FORMAL_TIER3_SPIKE.md` (BypassQueue slice) and the
contract tiers plan (Tier 3 steps: 1 lean-smt probe,
2 general semantics — this file, 3 VC generation,
4 spec surface, 5 translator, 6 proof workflow/CI,
7 corpus coverage, 8 general schedule theorem).
No corpus verdict changes; nothing in the SMT discharge
path is altered.

## What was built

`formal-lean/RatchetFormalLean/ClSemantics.lean` (~605
lines, Lean core only): the language machinery a corpus
component instantiates —

- field classes (`#[state]` / `#[pending]` slot / pending
  batch / `#[next]` / `#[ghost]` / config) and leaf census
  with visibility class;
- pending slot two-bit lifecycle: valid/consumed
  independent, consume is a claim cleared at end of
  COMMIT, set on valid-unconsumed faults, set on
  valid-consumed starts a new lifecycle;
- pending batch: occupancy as control state, persist
  until drained/cleared, no COMMIT clearing;
- `Next<T>`: valid bit, auto-commit before `#[commit]`,
  cleared at end of COMMIT;
- derived readiness (SPEC §3): set-write slots
  invalid-or-consumed, batch room, explicit guard;
  `tryCall` rejection side-effect-free, `call` on
  not-ready faults `callNotReady`;
- derived summaries (reads by kind, writes by kind),
  observable pairs stated over kinds (SPEC §5), vis-edge
  generation (bypass setter-first, pipe setter-last);
- schedule as DAG + linear-extension execution; tick =
  COMMIT then ONCE actions in schedule order, boundary
  state after ONCE (pending/next/ghost set this cycle
  visible at the boundary);
- hierarchy flattening: instance-qualified leaf ids and
  action names, bind records; only forwarded interfaces
  remain external pseudo-actions;
- faults as named outcomes (`Fault`): slot lifecycle,
  batch full/index, next peek, call not ready, poison,
  index, div-zero, overflow, assert.
- core theorems (axioms: propext/Quot.sound only):
  slot set succeeds under free-for-set, consume
  preserves valid, COMMIT clearing, batch push/drain
  occupancy, next auto-commit, exec append/fault
  decomposition, tryCall/call not-ready.

Instantiations (each over the core, spike untouched):

- `CcFifo.lean` — batch component. External schedule
  clr, deq, empty, flush, full, peek, enq (vis=pipe),
  usage. Flush/clr synchronous claims applied at next
  COMMIT (claimed push discarded, still written to
  storage, pointers reset).
- `Arbiter.lean` — family component, recv[0..N-1]
  vis=bypass before `#[once] arbitrate`, bound SinkCL
  downstream in-state. Round-robin `rr_ptr` auto-commit
  lag is boundary-visible and gated.
- `Top.lean` — hierarchy SourceCL, IncrStage,
  BypassQueueCL<4> flattened; binds source.out,
  stage.send, forwarded top.send; schedule send_once,
  up_process, up_send, external deq. Queue state reuses
  the spike slice (incl. ghost hist).

## Differential gate (acceptance criterion)

Rust harness `crates/ratchet-formal/tests/tier3_semantics_differential.rs`:
simulator = encoder asserted every cycle (acceptance,
returns, boundary state), traces written to
`formal-lean/traces/`. Lean leg
`formal-lean/SemDifferential.lean` replays the traces
through the Lean step functions. `check.sh` runs both
legs plus the spike gate; skip-with-lines without a
Lean toolchain.

Results (directed + random, resets between trials):

| Component | Cycles | Resets | Legs |
|---|---|---|---|
| CcFifoCL DEPTH 2+4 | 6,424 | 202 | sim = encoder = Lean |
| ArbiterCL N=4 | 6,424 | 202 | fixed: sim = encoder = Lean; round-robin: sim = Lean |
| TopCL | 6,048 | 152 | base0/limit16: sim = encoder = Lean; base100/limit6: sim = Lean |

Named encoder-leg limits: ArbiterCL corpus encoding is
fixed-priority with downstream readiness as per-site
environment inputs (harness sets every unrolled send
site to the same ready); TopCL corpus encoding is
base=0/limit=16. The Lean semantics is parameterized
past both limits and gated against the simulator there.

Mutation control: one-field trace mutation fails Lean
replay naming the field (`count: lean=0 trace=1`).
Spike BypassQueue proofs still green; axiom lists
unchanged (propext, Classical.choice, Quot.sound).

## Abstractions and exclusions (named)

- Payloads `Nat` for `u64` (no arithmetic, or small
  values where +1 cannot wrap); `Bits<N>` masking,
  float, blackbox/FFI bodies not modeled.
- Arithmetic fault semantics (div-zero/overflow raising)
  named in `Fault` but not modeled at this layer; the
  encoder obligation classes own it.
- Reset tick not modeled: boundary state starts at field
  defaults (encoder assumption); generated reset is
  init re-application.
- Probe force/release, latency units, parallel execution
  (observably serial-equivalent, SPEC §6) not modeled.
- Elaboration is input, not re-derived: summaries,
  ambiguity rejection, and the schedule DAG are taken
  as given; schedule-invariance over linear extensions
  is Tier 3 step 8, not claimed here.
- Sink log abstracted to count/last; poison data slots
  are `Option Nat` and reading one faults.

## Remaining price to full coverage

Semantics core + batch/family/hierarchy instantiations
landed inside the 8–16 pw step-2 envelope. Remaining,
priced from this landing: instantiating the remaining
corpus shapes (elastic buffers, delay pipes, counters,
packet/gearbox composites, pipeline tops) is per-shape
work against a now-fixed core, estimated 4–8 pw for
corpus-wide instantiation with differential gates;
VC generation over this semantics (step 3) 3–6 pw as
planned; spec surface integration (step 4) unchanged.
No kill criterion fired: no simulator/encoder/Lean
disagreement was found in 18,896 gated cycles.
