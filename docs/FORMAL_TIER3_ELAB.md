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

## Corpus per-action bodies addendum (2026-12-24)

The corpus table above is superseded. The encoder now
records per-action SSA program slices
(`Encoded::action_programs`: COMMIT first, then ONCE
actions in executed order; assign range in the tick step,
boundary-leaf pre/post snapshots, outputs produced), and
the Lean corpus generator backward-slices each action from
its changed boundary leaves plus outputs into a body over
the extended census (boundary state leaves, then cycle
inputs, then callee outputs). A body is a function from
derived read-leaf values to write-leaf values
(`RatchetFormalLean/CorpusActions.lean`), so summary
soundness (frame + locality) is a generic theorem by
construction: the body cannot observe a leaf outside its
derived reads, and the executor writes exactly its derived
writes (a short value list writes zero to remaining
leaves, so no length side condition; generated bodies
return exactly one value per write, replay-gated). Derived summaries replace the former whole-state
snapshot summaries in every generated module.

Measured across the 60 corpus components: no cross-action
SSA temp (every free variable of every slice is a boundary
leaf, a cycle input, or a pre-action leaf version; a
cross-action temp would refuse generation by name), and
edge completeness over the derived summaries holds for
every component (decidable Lean check per module,
`by decide`; Rust mirror in the generator tables a named
reason instead of emitting the theorem if it ever fails).
Every component therefore carries a hypothesis-free
`<Comp>_schedule_invariant` theorem: any two linear
extensions of its derived DAG yield the same extended
boundary outcome after COMMIT, via the step-8 theorem.
All 60 theorems are in the CI axiom gate. The four LRU
components use hand bodies decomposing their hand tick
steps (encoder SSA slices are the Lean-compile blowup
class); their reads/writes are the derived touches and
composition replay gates them identically.

Differential gate unchanged in stimulus and strengthened
in comparison: corpus replay now also executes COMMIT +
ONCE bodies in derived order on every trace cycle and
compares next state and outputs against the encoder trace
(7,680 cycles, 60 components), in addition to the existing
whole-tick step comparison. Generated corpus modules are
byte-compared against regeneration; the Rust suite asserts
action slices partition the tick step and all 60 invariance
theorems are present with no tabled reason. Ledger:
**60 = 60 gated + 0 refused-named, 60 hypothesis-free
schedule invariance, 0 tabled.**

Remaining: Rust-syntax scanner re-derivation in Lean
(above) is still unbuilt and still only worth it if the
scanner itself enters the trusted base. Trust boundary for
corpus bodies: encoder slice/summary derivation is
differential-gated (composition replay = encoder trace,
simulator leg per the corpus ledger); locality/frame and
edge completeness are proved/checked in Lean.

## Rust-scanner re-derivation addendum (2026-12-24)

The Rust-syntax scanner re-derivation above is now built
as a verified mirror. `Encoded::scanner` exposes the
actual derivation: census fields (kind/vis/family/cap),
method/helper abstract ASTs (exactly the distinctions
`Scanner::scan_expr`/`place` make; unhandled syn kinds as
`other`, match pattern class recorded including
`bare-ident:None`), binds, actions, order witnesses, and
the actual outputs (per-action summaries, resolved slot
vis, DAG edges, order).

`formal-lean/RatchetFormalLean/Scanner.lean` mirrors the
scan (caller/plain/helper expansion at depth < 8, macro
token expression lists with `ghost!` carrying no touches,
every match arm scanned regardless of pattern), slot-vis
resolution with conflict refusal, next-RAW + vis +
witness edge derivation, cycle/ambiguity refusal checks,
and display-tie-break topological order. The AST is
binary-encoded as a single inductive and sorting is
stable insertion sort, both so the derivation
kernel-reduces (`List.mergeSort` and mutual/nested
inductives compile through well-founded recursion and do
not).

Generated modules `RatchetFormalLean/ScannerCorpus/*`
(61 files, 477,526 bytes, byte-compared against
regeneration in `tests/tier3_scanner.rs`) carry the
serialized inputs and actual outputs per corpus
component; each proves by `decide` that `deriveAll`
recomputes exactly those outputs. Measured: **60/60
components exact, 275 actions, 216 edges, 462 summary
touches, 0 divergences, 0 tabled.** All 60 theorems plus
the macro/bare-`None` fixture theorems are in the CI
axiom gate. Mutation controls: Rust-side synthetic
components assert a touch inside `assert!(...)` reaches
summary + vis edge and a later match arm after bare
`None` reaches the summary; Lean-side fixture theorems
assert the same shapes in the mirror.

Trust boundary, updated and named: census field
classification (`parse_field` from Rust field
declarations + config specialization) and AST
serialization (`expr_ast`, syn -> abstract AST) remain
inputs. Everything downstream — summaries, slot vis, DAG
edges, ambiguity/cycle refusal, order — is recomputed in
Lean and differentially exact on the corpus. A scanner
change altering a summary/edge now fails either the
byte-compare (stale generated modules) or a `decide`
theorem (mirror divergence), instead of surfacing as a
later asterisk.
