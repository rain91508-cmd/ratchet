# Formal-layer spike verdict

Spike scope: C0 transition-semantics encoding for single-slot
components, C1 safety/invariant discharge on two corpus blocks,
and the SVA-style assertion surface with monitor synthesis.
Local-only branch; nothing here is merged or released.

## What was built

- `ratchet-formal` crate (new): SMT-LIB generation and solver
  subprocess driver (z3 + cvc5, two-solver agreement required on
  every final verdict, per-query timeout reported as Unknown),
  transition-system unrolling / BMC / one-step induction,
  source-text encoder for the single-slot subset, property AST
  with concrete evaluator and monitor compiler, corpus
  projections.
- Assertion surface, three spellings of one AST:
  - `sva!` macro DSL (primary): near-verbatim SVA statements,
    canonical clock `@(posedge clk)` checked against the single
    tick, `census(...);` leaf declaration validated at macro
    time, named sequences, `disable iff`, `##n`, `##[m:n]`,
    `[*n]`, `|->`, `|=>`, boolean `!`/`&&`/`||`/`->`,
    `$past`/`$rose`/`$fell`/`$stable`.
  - Attribute form (`#[invariant]`, `#[assert_prop]`,
    `#[assume_prop]`, `#[cover_prop]`) above `#[cl_component]`,
    census-validated at macro time against component fields plus
    declared `events(...)`.
  - Combinator API in `ratchet-formal::prop` (programmatic AST
    construction; the evaluator and monitor compiler consume
    the AST, never the syntax).
- Refused loudly, naming the construct and the fragment:
  unbounded `##[m:$]`, goto/non-consecutive repetition
  `[->n]`/`[=n]`, `[*]`/`[*m:n]`, strong/weak until, any
  clocking other than `@(posedge clk)`, unknown leaves.
- Counterexample rendering: CL cycle trace (per-cycle state and
  inputs in source terms). FST marking not built; trace text
  was the requirement.

Existing-crate changes (complete list): workspace member added;
`ratchet` re-exports the formal attributes and `sva`;
`ratchet-macros` gains the attribute/`sva!` proc-macros;
`ratchet-derive` gains the census expander and the SVA parser.
No new external dependencies (syn/proc-macro2/quote already in
the workspace).

## Gate evidence

All in `crates/ratchet-formal/tests/spike.rs`, 11 tests, solver
verdicts always z3+cvc5 agreeing.

- **G1 differential.** BypassQueueCL encoded from stdlib source
  text: 200 trials x 24 cycles = 4,800 cycles, encoded vs
  simulator agree on deq/peek returns and count/head/tail and
  pending valid bits every cycle. StorageManager count
  projection vs simulator (corpus fixture copy of the Nova
  block, clearly marked, original untouched): 60 x 24 = 1,440
  cycles agree on count and free+count conservation.
- **G2 invariant discharge.** BypassQueueCL invariant
  (count/head/tail bounds, tail=(head+count)%N, pending-slot
  implications): base/step/safety UNSAT, each solver
  0.02–0.04 s. StorageManager free-count invariant
  (free+count=DEPTH, bounds, reservations <= free, pending
  caps, non-negativity): base/step/safety UNSAT, 0.02–0.07 s;
  BMC depth 10 UNSAT (z3 0.04 s, cvc5 0.26 s). Negative
  control: mutated BypassQueueCL (`count += 2` in commit)
  BMC SAT both solvers (0.07/0.17 s), witness replayed
  concretely, count>2 at cycle 5.
- **G3 SVA.** P1/P2 stated in `sva!` on StorageManager
  (`pop_accepted |-> count_at_pop > 0`,
  `reset |=> count == 0`), AST-identical to combinator forms.
  Hold in simulation over the corpus (1,440 cycles); planted
  P1' (`count_at_pop > 1`) violated in 33/60 sim trials
  (non-vacuity). Monitor compiler differentially gated against
  the concrete evaluator: 12 traces x 3 properties agree.
  Discharge: P1/P2 strengthened BMC depth 8 UNSAT
  (z3 0.04 s, cvc5 0.19–0.22 s) and induction over the proven
  invariant + monitor window UNSAT (0.02–0.06 s). Planted P1'
  BMC SAT both solvers; counterexample trace rendered and
  replayed, evaluator flags cycle 1. Census hard errors
  verified at macro time (attribute and `sva!`) and bind time.
  Grammar test covers disable-iff, `##[1:3]`, sequence
  declarations, `[*2]`, `$rose`, assume/cover; refusal tests
  cover unbounded delay, goto repetition, negedge clocking,
  unknown leaf, strong.

## Judgment calls (recorded, smallest-choice)

1. Source-text encoder in `ratchet-formal` following the SV
   emitter's D10 shape, rather than exposing ratchet-sv parse /
   lowering internals. The emitter is not forked; schedule
   versioning is re-derived in the encoder. Revisit if C1
   widens the subset: shared parse is the right long-term seam.
2. StorageManager checked via a count projection abstraction
   (free/count/pending-batch occupancies), not a full encoding
   of the block: batch occupancy and linked-list payload are
   outside the single-slot subset. The projection is
   differentially gated against the simulator, so the
   abstraction itself is evidence-backed, but proofs are about
   the projection. Full-block encoding is C1/C2 work.
3. Corpus fixture copy of StorageManager inside ratchet-formal
   tests (marked as corpus), instead of a path dependency on
   the Nova tree.
4. P1 leaf definitions: the block's pop has no readiness guard
   and an empty pop is dropped, so `pop_accepted` = pop applied
   at COMMIT freeing an entry, `count_at_pop` = committed
   count at that application point.
5. Count projection encoded in Int (QF_LIA), not bit-vectors:
   measured — the BV8 encoding of the same BMC query did not
   finish in 30 s on either solver (subtraction-chain
   bit-blasting), the Int encoding solves in ~0.04 s. BV
   remains the encoding for the general single-slot subset.
6. Derived readiness approximated as guard plus may-set slots
   settable at the call point; once blocks encoded after
   callees rather than fully interleaved in the derived
   schedule. Both are differentially gated on the corpus;
   neither is proven schedule-exact in general.
7. `disable iff` simplified: disable true at the attempt cycle
   aborts the attempt (not full SVA disable-throughout-window).
8. Signed div/rem/shr refused by name in the encoder subset
   (unsigned lowering would be unsound); signed comparisons
   are supported. Helper calls, caller fields, PendingBatch,
   and plain-field reads are likewise named refusals.
9. Attribute census is a token scan in the derive crate with
   bind-time revalidation in ratchet-formal; formal attributes
   must sit above `#[cl_component]`.
10. Negative-control and planted-property witnesses replay in
    the encoded transition system's concrete evaluation (plus
    evaluator), not by re-driving the simulator with the
    witness inputs. The simulator differential separately
    exercises the same violation classes.

## Kill-criteria assessment

- VC generation breaking summary derivation: **not fired.**
  The encoder needed no body-grammar extensions; unsupported
  forms refuse by name.
- Solver explosion on batch occupancy: **fired in BV form,
  resolved by encoding choice.** Batch-occupancy counts as
  bit-vectors explode at BMC depth 8 on both solvers; as Int
  they are trivial. Any C1 design that bit-blasts count-like
  state will hit this wall; the encoding must sort counts as
  integers (or bound widths aggressively) from the start.
- Census validation at macro/driver time: **not fired.**
  Both surfaces validate; unknown leaf is a compile error
  naming the leaf.
- Window-2 monitor blowing the budget: **not fired.**
  Window-0/1 monitors discharge in tens of milliseconds;
  `##[1:3]` and `[*2]` parse and compile (not separately
  discharged in the spike).

## Repricing

- C1 (safety + invariants, usable per-component): spike
  evidence supports the low end of the priced range. The
  encoder subset, induction, and counterexample path all work
  as priced; the open costs are subset widening (helpers,
  batches, hierarchy leaves) and schedule-exact readiness,
  not solver capacity — provided count state is Int-sorted.
- C2 (interface contracts / composition): unchanged price;
  nothing in the spike touched composition, and the projection
  abstraction (judgment call 2) is exactly the seam C2 must
  replace with contract-backed refinement.
- Assertion layer: surface + parser + evaluator + monitor
  compiler all landed inside the spike; the SV emission
  backend (monitor RTL for downstream formal tools) remains
  the unbuilt priced item.
