# Tier 3 step 8: general schedule theorem

Status: landed. Lean core only, axiom-clean
(`propext`, `Classical.choice`, `Quot.sound`), in the CI
axiom gate. Module:
`formal-lean/RatchetFormalLean/Schedule.lean`.

## Statement

`linearExtension_invariant`: for any action list `A`,
schedule DAG `edges`, and two linear extensions `o₁`,
`o₂` of the DAG, execution from any boundary state
yields the same outcome — identical success state, and
fault-vs-success agreement (`SameOutcome`).
`linearExtension_observables` lifts this to any
observable function of boundary state;
`tick_order_invariant` is the component form: replacing
the derived order by any other linear extension
preserves the tick boundary outcome.

Fault identity is deliberately not claimed: two
independent faulting actions name whichever fault runs
first. Post-fault state is not part of the semantics.

## Hypotheses (named, exact)

1. **Summary soundness** (`SummarySound`, per action):
   frame — the body preserves every leaf outside its
   summary write set; locality — fault class and
   written leaves are determined by the touched leaves
   (reads ∪ writes) under the leaf projection `get`.
2. **Edge completeness** (`EdgeComplete`): every pair
   of actions that is not summary-independent (neither
   writes a leaf the other touches) is ordered by a DAG
   edge in one direction. This is what vis-edge
   generation + RAW derivation + ambiguity rejection
   must discharge.
3. **Leaf extensionality**: states agreeing on every
   census leaf are equal.

Proof: adjacent-swap lemma for independent
summary-sound actions (`swap_independent`), then
induction swapping the head action of one extension
past the actions preceding it in the other — those are
necessarily independent, since an edge either way
contradicts one extension.

## Hypothesis checks on gated instantiations

Edge completeness is decidable over concrete summary
lists (`edgeCompleteBool` → `EdgeComplete`), checked
against the census summaries and generated vis edges
in the semantics:

- `ccFifo_edgeComplete` (any depth): pipe edges order
  enq after the batch readers; other pairs independent.
- `arbiter_edgeComplete` (N=4, either policy): bypass
  edges `recv[i] → arbitrate`; recv/recv independent.
- `top_edgeComplete` (any base/limit): chain edges
  order every dependent pair.

Summary soundness of the bodies is *not* checked here;
it remains the elaboration hypothesis (below). Note
the census summaries abstract cycle inputs/outputs:
actions whose summary is empty (e.g. CcFifo
empty/full/usage) write distinct output fields and read
never-written-in-ONCE state, so independence holds of
the bodies, but that argument lives in the summary
derivation, not in this check.

## Counterexample control

`dropped_edge_counterexample`: setter/reader of one
leaf with the ordering edge dropped — both orders are
linear extensions of the remaining DAG and boundary
states disagree (11 vs 1); with the edge present the
reader-first order is not a linear extension. Edge
completeness is load-bearing, not decorative.

## What C4 per-design still owns

C4 proves schedule invariance per design by SMT over
the encoder's transition system (55/56, pair-required).
This theorem is the general statement over the Lean
semantics, conditional on the two elaboration
hypotheses. Neither subsumes the other today: C4 needs
no summary-soundness hypothesis but is per-design and
encoder-bound; the general theorem quantifies over all
components/extensions but trusts summary derivation
and edge generation. If elaboration re-derivation
(below) lands, C4 becomes a differential check of the
encoder against the theorem's hypotheses rather than
the only schedule-invariance evidence.

## Elaboration re-derivation: priced, not assumed

Discharging the hypotheses inside Lean means deriving,
from method bodies: leaf census, read/write summaries
with kinds, vis edges, RAW edges, ambiguity rejection
— i.e. re-implementing elaboration's summary/schedule
derivation as Lean definitions and proving
`SummarySound` + `EdgeComplete` for the derived
artifacts, differentially gated against the Rust
elaborator's output on the corpus.

Estimate: **6–12 pw**. Summary derivation over the
census/fragment the encoder already handles is the
bulk (call-site interface summaries, family indices,
batch/slot kinds); the soundness proof per body shape
(frame + locality from a body interpreter or from
generated step functions) is the risk item — if bodies
must be interpreted rather than compiled to step
functions, add the interpreter differential gate.
Until then the hypotheses are named assumptions at
exactly the elaboration boundary, and C4 remains the
per-design discharge.
