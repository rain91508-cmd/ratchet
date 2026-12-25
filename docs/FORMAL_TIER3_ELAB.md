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

## Census/AST trust closure addendum (2026-12-25)

The two named inputs above — census field classification
and AST serialization — are now re-derived. The encoder
exposes, per component, the raw field declarations
(attribute path segments, meta form, token trees and
rendered token text, type shape, config context:
config-value presence, frozen `Vec` family length,
instance const substitution), the raw syn
expression/statement/pattern shapes of every method
guard/block and helper block (variant-for-variant
transcription, unhandled variants named with no
children), and the const environment (config consts,
bool params, world const expressions).

`Scanner.lean::classifyField` mirrors `parse_field`
census classification: attribute fold with
last-class-wins and default carry-over, vis substring
precedence, family shape (array length, frozen `Vec`
length), `Pending`/`PendingBatch` (capacity through
`generic_parts` including the uppercase const shape,
evaluated by a `const_eval_int` mirror), `Next`,
`Caller`/`ContractCaller`, ghost default/wiring
refusals, probe, and plain config/handle refusals.
`Scanner.lean::abstractRaw` mirrors `expr_ast` /
`stmt_ast` / `pattern_class`: compound-assign operator
set, path last segment and single-segment flag, literal
parsing as syn `base10_parse` (radix prefixes included —
the corpus gate caught a decimal-only first mirror on
hex literals), struct field names dropped, macro parse
outcome selection, unhandled variants to `other`.
Generated modules (61 files, 1,122,308 bytes,
byte-compared) each prove `checkRaw` by `decide`:
classification reproduces the census and abstraction
reproduces every abstract AST, **60/60 components exact,
0 divergences, 0 tabled**, in the CI axiom gate with the
classify/abstract fixture theorems. Mutation controls:
Rust synthetic components (batch capacity through a
world const, frozen family length, last-attribute-wins,
compound-assign hex shape) and Lean fixture theorems
for the same shapes plus refusal cases.

Trust boundary, updated and named: syn parsing itself
(source text; macro token re-parse outcome), token
rendering (`ty_text`, attribute token text), method and
helper metadata (kind/vis/family/usable, helper closure
selection), hierarchy handle dispatch, and payload type
resolution success remain inputs. Everything downstream
of the raw shapes — classification, abstraction,
summaries, slot vis, DAG edges, ambiguity/cycle
refusal, order — is recomputed in Lean and
differentially exact on the corpus.

## Syn-parsing trust addendum (2026-12-25)

The remaining named inputs above are now closed or
narrowed. Syn parsing itself is differential-gated
against rustc own AST (the compiler parser): `tests/tier3_syn_parse.rs` parses
the 15 distinct corpus source files with syn
(`syn_parse.rs` inventory: top-level and inline-module
items, struct fields, enum variants, impl methods and
consts, module fns; expression-kind counts over every
body, initializer, discriminant, const generic argument,
and array length) and with nightly rustc
`-Zunpretty=ast-tree`, and requires exact agreement.
Measured: **15 files, 716 inventory entries, 14,744
expressions, 0 divergences.** A precedence fixture
compares preorder expression-kind sequences; mutation
controls (renamed field, dropped method, parenthesized
sum) are detected. Tool-absent (no nightly rustc) is
skip-with-lines, failure under
`RATCHET_FORMAL_REQUIRE_TOOLS=1`; the ast-tree format is
nightly-unstable, so a format change fails loudly by
name rather than silently weakening the gate. Macro
token re-parse outcome remains recorded in the raw
shapes (macro bodies are token streams in both parsers;
the outcome selection is mirrored by `abstractRaw`).

Token rendering is re-derived for every predicate
classification and metadata derivation consume:
`Scanner.lean::renderTy`/`renderTokens` recompute
canonical renderings from the raw shapes and `checkRaw`
asserts predicate agreement with the actual `ty_text` /
attribute token text for every consumed needle
(`CompHandle`, `Caller`, `Pending`, `Next<`, `Probe`,
`Poison`; `bypass`, `pipe`, `family`, `vis` and the
vis-from-text decision). Only list attributes are
checked: path/name-value (doc comment) text is never read
for a decision. Method metadata is re-derived from raw
attributes and signature resolve outcomes
(`methodMetaOk`: kind last-wins, family sticky, vis
overwrite, guard presence from top-level `rdy =` tokens,
family parameter, usable). Helper closure selection is
re-derived from the method call graph against the full
world-fn inventory (`helperClosureOk`): an omitted
reachable helper or an extra selected helper fails the
corpus theorem. Fixture theorems for rendering, metadata,
and closure are in the axiom gate. Corpus: **60/60
components exact, 0 divergences, 0 tabled.**

Trust boundary, updated and named: type-resolution
success (payload types, exposed as per-argument/return
resolve-ok flags from which `usable` re-derives) and
hierarchy bind resolution remain inputs. Everything
downstream of the raw shapes — classification,
abstraction, rendering predicates, metadata, closure,
summaries, slot vis, DAG edges, ambiguity/cycle refusal,
order — is recomputed in Lean and differentially exact
on the corpus, and the raw shapes themselves are
differentially exact against rustc parse.

## Type-resolution/hierarchy trust addendum (2026-12-25)

The two remaining named inputs above are now recomputed
in Lean. Type resolution: the scanner derivation exposes
the resolved field payload types, per-method signature
type shapes with resolved arg/return types, the config
type parameters (parsed shapes), and the world
struct/enum/interface definition inventories in collection
order (duplicates kept). `Scanner.lean::resolveTy`
mirrors `resolve_ty` — substitution then config type
parameters on single-segment paths, builtin scalars,
`Bits<W>` width bounds, `Option`/`Poison`/`Const`
transparency, struct/enum expansion with generic
substitution and first-definition selection, array
lengths through the mirrored const evaluator — and
`checkRaw` requires every field payload
(`deriveFieldPayloads`, including `ContractCaller`
marker resolution against the interface inventory) and
every method signature resolve-ok/resolved type
(`methodSigOk`; family parameter skipped, plain-method
failure records unit) to re-derive exactly. Hierarchy
bind resolution: the derivation exposes the raw top
field declarations (handle fields included), instances,
forwarded map, and construct statements; `deriveBinds`
recomputes instance discovery, instance generic
substitution (checked against every flattened field/method
substitution), the `cl_new` variable mapping and top
variable, bind-call extraction, and per-bind resolution
(target instance, callee existence/kind, caller field,
arg/return shape by `describe`, family agreement,
internal-vs-forwarded classification from top-method
self-field use, duplicate refusal) into exactly the
actual internal/forwarded maps. A plain component must
have empty binds/forwarded and empty substitutions.
Generated modules (61 files, 1,992,996 bytes,
byte-compared) prove the extended `checkRaw` by
`decide`: **60/60 components exact, 0 divergences,
0 tabled** (3 hierarchy components carry binds; the rest
prove the plain shape), with resolve/signature/hierarchy
fixture theorems in the axiom gate. Mutation controls:
Rust synthetic components (duplicate struct definition
first-wins, config-parameter payload, unresolvable plain
signature; forwarded vs internal bind classification,
shape-mismatch and duplicate-bind refusals) and Lean
fixture theorems for the same shapes.

Trust boundary, updated and named: subcomponent body
token renaming/reparse (`self.x` to `self.inst__x` in
flattened bodies/guards/contracts) and body-local type
resolution during lowering (casts, struct literals,
helper signatures) remain inputs. Everything downstream
of the raw shapes — classification, abstraction,
rendering predicates, metadata, closure, field payload
and signature type resolution, hierarchy bind
resolution, summaries, slot vis, DAG edges,
ambiguity/cycle refusal, order — is recomputed in Lean
and differentially exact on the corpus, and the raw
shapes themselves are differentially exact against rustc
parse.

## Body-renaming trust addendum (2026-12-25)

The two remaining named inputs above are now recomputed
in Lean. Token renaming: the derivation exposes, per
flattened subcomponent method, the rename map and the
pre/post token trees of body, guard, and contracts;
`Scanner.lean::renameTokens` mirrors
`rename_self_tokens` (`self.<name>` for map names,
recursing into groups, literals untouched, rescan from
the dot on a non-map name), and `renamesOk` ties the map
to the flattened census (keys exactly the instance's
fields plus methods, values `instance__key`) and
requires every post tree to recompute exactly. A plain
component must record no renames. Body-local type
resolution: lowering records every deduplicated
resolution site — casts, struct literals (with field/rest
value types as inference inputs), enum-variant selection
(qualified or searched, unit or value), associated
consts, let ascriptions — and every helper-inlining site
(parameter/return shapes, argument classification,
turbofish const binds, ambient substitution, alias /
return / coercion outcomes). `inferSubst` mirrors generic
inference (`Bits<W>`, `Option<T>`, bare parameter, struct
pattern, array, reference; first binding wins);
`bodySiteOk` recomputes struct-literal inference
(inferred bindings for the struct's own parameters
overriding the ambient substitution), enum selection
(name-sorted, first definition wins), and `resolveTy` for
every site; `helperSiteOk` replays field-alias resolution
against the substitution so far, value inference in
argument order, then return and coercion resolution.
Corpus: 41 rename records (3 hierarchy components), 176
body sites, 76 helper sites. Generated modules (61
files, 2,206,940 bytes, byte-compared) prove the extended
`checkRaw` by `decide`: **60/60 components exact, 0
divergences, 0 tabled**, with rename/body/helper fixture
theorems in the axiom gate. Mutation controls: Rust
synthetic components (macro-body rename pre/post trees,
plain component records none; struct-literal inference
binding `T`/`W` from field values, helper return
inference) and Lean fixture theorems for the same shapes
(including inference overriding the ambient substitution
and unit-variant search refusing a payload variant).

Trust boundary, updated and named: reparse success after
renaming (token identity is checked; that the renamed
tokens parse as the same block/expression shape is syn
parsing, differential-gated against rustc), helper
signature shape transcription, and lowered value types
feeding inference remain inputs. Everything downstream
of the raw shapes — classification, abstraction,
rendering predicates, metadata, closure, field payload
and signature type resolution, hierarchy bind
resolution, token renaming, body-local and helper type
resolution, summaries, slot vis, DAG edges,
ambiguity/cycle refusal, order — is recomputed in Lean
and differentially exact on the corpus, and the raw
shapes themselves are differentially exact against rustc
parse.


## Addendum (2026-12-25): trust-inputs closure

The three inputs named at the end of the body-renaming
addendum are now recomputed in the Lean mirror:

- **Reparse shape preservation.** Each rename record
  carries the pre/post raw syn shapes of block, guard,
  requires, and ensures. `renameRaw` recomputes the post
  shape from the pre shape (`self.<name>` field access
  and method calls renamed for map names, recursion
  everywhere else including macro outcomes), so the
  renamed tokens are checked to parse as the same shape
  with exactly the renamed members. Syn parsing itself
  remains differential-gated against rustc.
- **Helper signature transcription.** The raw world-fn
  inventory (free functions and impl methods, collection
  order, duplicates kept) is serialized with each input
  classified receiver / typed-ident / typed-other. The
  mirror re-derives the collected parameter list
  (typed-ident only), ties `all_helpers` to the
  inventory, and ties every helper site's parameter and
  return shapes to the first definition of its name.
- **Lowered value types.** Every struct-literal field/rest
  value and helper argument value feeding generic
  inference carries a derivation tree (literal suffix,
  path, field, index, slot/value method, call, binary,
  cast target, struct literal, control shapes).
  `typeOfDeriv` recomputes the lowered type against the
  census fields/payloads, the signature inventory, the
  type environment, the ambient substitution, and the
  recorded local-type snapshot; the recorded inference
  input must equal the recomputed type.

Corpus: 41 rename records, 332 body sites, 117 helper
sites, 2,883 raw helper signatures, 384 value
derivations. Generated modules (61 files, 3,175,158
bytes, byte-compared) prove the extended `checkRaw` by
`decide`: **60/60 components exact, 0 divergences, 0
tabled**. Mutation controls: Rust synthetic components
(rename pre/post shapes, struct field and helper
argument derivation trees, locals snapshot, raw signature
inventory) and Lean fixture theorems (mutated post shape
refuses, signature inventory/site mismatch refuses,
recorded field type disagreeing with its derivation
refuses).

Trust boundary, updated and named: the local-type
snapshot itself and syn shape transcription remain
inputs; syn parsing is differential-gated against rustc.
Everything downstream of the raw shapes — classification,
abstraction, rendering predicates, metadata, closure,
field payload and signature type resolution, hierarchy
bind resolution, token renaming and reparse shape,
helper signature derivation, lowered value types,
body-local and helper type resolution, summaries, slot
vis, DAG edges, ambiguity/cycle refusal, order — is
recomputed in Lean and differentially exact on the
corpus.
