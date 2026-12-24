# Tier 3 elaboration re-derivation

Status: landed for the gated instantiations. Lean core
only, axiom-clean (`propext`, `Classical.choice`,
`Quot.sound`), in the CI axiom gate. Modules:
`formal-lean/RatchetFormalLean/Elaboration.lean`
(common + CcFifo), `ElaborationArbiter.lean`,
`ElaborationTop.lean`.

## What was discharged

Step 8 (`docs/FORMAL_TIER3_SCHEDULE.md`) proved
linear-extension invariance conditional on two
elaboration hypotheses: summary soundness (frame +
locality per action) and edge completeness. This
landing discharges both for CcFifo (any depth),
Arbiter (soundness any `n`, edge completeness and
invariance at the gated `n = 4`, either policy), and
Top (any base/limit).

The census summaries are not literally sound: they
abstract cycle inputs/outputs and some whole fields
(CcFifo `empty`/`full`/`usage` have empty census
summaries but read `count` and write output fields;
Arbiter `arbitrate` census omits the sink slot,
policy, and ready input it touches; Top `deq` census
omits queue data/head and the attempt/output leaves).
So each action gets a **derived summary** over an
extended leaf census: census leaf ids are kept, the
abstracted leaves (attempt inputs, observable outputs,
whole fields, config, sink state) get fresh ids.
Per component, proved:

- `SummarySound` (frame + locality) for every action
  body under its derived summary and an explicit leaf
  projection (`LeafVal`-valued `get`), with leaf
  extensionality for the projection;
- census ⊆ derived (`SubSummary`): derivation only
  adds the abstracted leaves, never drops a census
  touch — the differential against the census;
- `EdgeComplete` for the derived summaries over the
  component's existing DAG edges (decidable check);
- hence linear-extension invariance of the actual
  component actions with no elaboration hypothesis
  left. Execution does not depend on the summary
  field, so invariance transfers from derived-summary
  actions to the component's own actions
  (`invariant_of_derived`).

Arbiter encoding note: family leaves beyond the
census (`req j` for `j ≥ n`) have no free leaf id in
the extended census, so the `inRecv i` leaf packs
`req (n+i)` with the attempt value (injective slot
code) to keep the projection extensional. No action
writes that leaf, so frame/locality are unaffected;
documented in `ElaborationArbiter.lean`.

## What this is not

Summaries are not re-derived from Rust source syntax
inside Lean. The derived summaries are stated from
the Lean bodies — themselves differential-gated
against simulator and encoder — and then proved
sound; a mis-stated summary fails the frame/locality
proof. Re-implementing the Rust syntactic scanner
(`encode.rs` summary scan: field kinds, family
indices, caller-call expansion, helper aliasing) as a
Lean definition over a Rust AST, and proving it
produces these summaries, remains unbuilt. The trust
boundary moved from "summaries are sound" (assumed)
to "Lean bodies match the model" (differential-gated)
plus "derived summary stated correctly" (proved).

## Corpus: tabled by name

The 55 generated corpus instantiations cannot be
discharged in their current form, for a structural
reason measured across all of them: their summaries
are whole-state pre/post snapshots (every summary
reads and writes every census leaf; three components
— DecodeCL, ExecuteCL, SourceCL — have empty summary
lists for internal actions), and the generated step
is a whole-tick SSA function with no per-action
bodies. There is no per-action body to derive a
summary from, and whole-state summaries make every
pair dependent, so edge completeness over the
schedule DAG is false as stated. Closing this needs
per-action bodies in the generated instantiation
(encoder emitting action-level step functions) or
summary derivation in the generator from the Rust
scanner's touches rather than snapshots. Tabled:
all 55 corpus components except the three hand
instantiations above (CcFifoCL, ArbiterCL, TopCL are
discharged via their hand instantiations, not their
generated corpus forms). FpDivSqrtCL remains
refused-named at encode.

## Remaining price

- Corpus per-action bodies + derivation: generator
  work in `ratchet-formal` plus per-shape soundness
  proofs; the CcFifo/Arbiter/Top proofs are the
  template (frame by leaf cases, locality by explicit
  run forms). Estimate 4–8 pw for shape-class
  coverage, breadth mechanical after.
- Rust-syntax scanner re-derivation in Lean: not
  priced separately; only worth it if the scanner
  itself enters the trusted base, which C4 per-design
  SMT schedule checks currently cover from the other
  side.
