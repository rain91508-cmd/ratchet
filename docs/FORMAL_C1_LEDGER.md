# Formal layer — encoder shape ledger (C1 + C2)

Supported / refused-by-name shapes for the `ratchet-formal`
transition-semantics encoder, mirroring the ratchet-sv ledger
discipline. Every shape the encoder exercises is recorded in
`TransitionSystem.shapes`; every unsupported form refuses by
name (never a silent approximation). Proofs are about the
corpus specialization in `crates/ratchet-formal/src/corpus.rs`
(small parameters: depth 4, width 8, `T = u64`, bool
parameters false unless an entry says otherwise); the ledger
says so wherever that matters.

## Corpus census (C1 G1, updated C2 G2)

60 stdlib components in the corpus table; **59 encode**, 1
refuses by name (data-dependent loop). The three hierarchy
tops encode since C2 G2 (bind-graph flattening); the four
stdlib leftovers (DownConverterCL, UnpackCL, SeqPlruCL,
SetAssocLruCL) were admitted 2026-12-24 (closing section
of this ledger). Dated sections below keep their as-of
56/55 counts:

| Component | Verdict |
|---|---|
| TopCL | encodes (hierarchy-flattened; state 30, step 52) |
| BufferValidReadyCL | encodes (hierarchy-flattened; state 6, step 15) |
| TopPipelineCL | encodes (hierarchy-flattened; state 283, step 556) |
| FpDivSqrtCL | refused: data-dependent normalization `while` loop unroll bound exceeded (named refusal) |

The census is a test (`g1_corpus_census`): the refusal set is
asserted exactly, so a new refusal or a newly-encoding
component is a visible change, not drift.

## Supported shapes

Fields / boundary state:

- `state-field` — scalar/array/struct/enum/Option/tuple state
  flattened to leaves
  (`.field`, `.0`, `[i]`, `.is_some`/`.value`, `.tag`/`.v<n>.<j>`)
- `poison-field` — Poison scalar or array elements: value +
  init bit per element
- `pending-slot` — valid/consumed/payload leaves
- `pending-slot-family` — `Vec<Pending<T>>` / `[Pending<T>; N]`
  at a frozen length from the corpus config (`field_lens`)
- `pending-batch`, `pending-batch-family` — occupancy is an
  **Int-sorted** boundary variable; entries are payload leaves.
  Int↔BV conversion is by bounded case split (no solver
  bv2int/int2bv extensions). Scalar count/head/tail state
  stays BV at declared width, because overflow obligations
  are width properties.
- `next-field` — Next scalar/array/struct: valid + value
  leaves; `next-auto-commit` pairs `x_next` to state `x`
- `caller-env`, `caller-family`, `caller-call-site`, `caller-try-call-site`,
  `caller-rdy-site` — unbound caller fields are environment
  abstraction: each textual site gets nondeterministic `_ok`
  and return-value inputs; `call` constrains execution to
  imply downstream ok. Recorded in
  `TransitionSystem.assumptions`; C2 contracts constrain
  these sites where contracts exist (docs/FORMAL_C2.md).
- `hierarchy-flattened`, `bind-graph`, `forwarded-interface`,
  `caller-bound-inline`, `caller-bound-rdy`,
  `caller-bound-try-call`, `caller-bound-call` (C2) — a top
  with `CompHandle` subcomponents merges them under
  `instance.` names with per-instance generic substitution,
  parses the `construct()` bind graph, and inlines bound
  callee bodies at internal caller sites under derived
  readiness. A top caller field used by a top method is an
  internal bound site; one no top method touches is the
  forwarded external interface. Summary touches expand
  through bound calls for vis ordering.
- `contract`, `caller-site-record` (C2) — `#[requires]` /
  `#[ensures]` on callee methods (census-validated leaves:
  args, ret, ok, pre/post call-point state, batch `len()`
  Int-sorted, family `[idx]`), plus the combinator
  `Contract` form for specialization contracts.
- `plain-config-field`, `config-specialized` — plain fields
  (policy/mode/seed/coeffs/perm/imem) specialized by corpus
  config value; a plain field without a config value refuses
  by name. Proofs are about that specialization.

Methods / actions:

- callee (guard, `vis`, family, multi-site via `method_sites`),
  once, commit, plain methods and `#[cl_pure]` helpers inlined
  (`pure-helper-inline`, `helper-mut-field` for `&mut self.field`)
- Derived readiness is schedule-exact: set-writes minus
  dominating consume-before-set, `try_consume` dominating
  free, `consume` free only when the guard syntactically
  implies slot valid, batch segment-max pushes after a
  dominating drain/clear. This replaces the spike's
  derived-readiness approximation (spike judgment call 6);
  callee and once actions interleave in the derived schedule
  (no pipe snapshot, no once-after-callees).
- Schedule edges mirror the simulator elaborator: Next RAW,
  vis-generated, order witnesses; ambiguous observable
  unordered pairs and schedule cycles refuse by name.
  Topological tie-break is smallest display name
  (`Component.block` for once, `testbench(Component.method)`
  for callees — spelling is schedule-significant).
- External calls are assumed at their derived-schedule
  points, at most one per site per tick, in schedule order
  (named assumption; differentially gated with `tick_parts`).
- No reset tick is modeled (named assumption).

Bodies:

- `if-expr`, `if-let`, `let-else`, `match`, `early-return`,
  `short-circuit`
- `while-unroll`, `for-unroll`, `counter-loop-bound`,
  `counter-loop-bound-obligation` — bounded unrolling;
  counter loops (`while k < B` etc. with a direct top-level
  increment) get a proven trip bound by token scan when the
  limit/init are concrete or cap-bounded (C2 tightening:
  SSA bounds analysis over ite/add structure + batch
  occupancy caps, e.g. drain counts; a limit mutated in the
  body falls back); otherwise unrolling caps at 64 and the
  remainder is a `loop-bound` obligation. The loop
  condition is still encoded per iteration
- `struct-value`, `struct-field`, `tuple-value`, `tuple-field`,
  `tuple-struct-value`, `enum-value`, `option-value`,
  `option-test`, `option-unwrap`, `option-try`, `array-literal`,
  `array-index`
- `slot-set`, `slot-peek`, `slot-peek-mut`, `slot-consume`,
  `slot-try-consume`, `slot-valid-test`, `slot-consumed-test`,
  `slot-payload-write`, `batch-push`, `batch-drain`,
  `batch-clear`, `batch-as-slice`, `batch-entry-read`,
  `batch-len`, `next-set`,
  `next-peek`, `next-take`, `next-valid-test`,
  `poison-get`, `poison-set`, `state-read`, `state-write`
- `bits-construct`, `bits-convert`, `bits-get`, `bits-set`,
  `bits-slice`, `bits-concat`, `bits-extend`, `bits-arithmetic`,
  `arithmetic`, `wrapping-arithmetic`, `saturating-arithmetic`,
  `checked-arithmetic`, `cast`, `shift`, `divmod`, `assert-macro`,
  `callee-call`, `callee-guard`, `once-block`, `commit-block`,
  `associated-const`
- wrapping / saturating / checked arithmetic; sign-aware casts;
  generic type/const substitution with inference from helper
  arguments (including struct-field inference, e.g.
  `CounterState<W>` gives `W` from its `Bits<W>` field, and
  `Bits::<W>` turbofish in both const and type-path spelling)

Safety obligations collected during lowering, by class:
`overflow`, `div-zero`, `shift`, `oob`, `slot-lifecycle`,
`batch-full`, `poison`, `next-invalid`, `assert`,
`option-unwrap`, `loop-bound`, and guard-prefixed variants
(`guard-oob`,
`guard-overflow`, …). A class with no sites in a component
is absent from its obligation list — discharged vacuously,
not silently.

Auto-invariant (discharged, never assumed): consumed ⇒ valid
per slot; `0 <= batch.len <= cap` per batch.

## Refused by name

- Nested hierarchy (subcomponent with its own subcomponents),
  formal attributes on a subcomponent struct, dynamic-index
  family bound sites, forwarded family interfaces (C2).
- Broken hierarchy binds: nonexistent callee, arg/ret shape
  mismatch, family mismatch, double bind (C2).
- Contract forms outside the fragment: division/remainder,
  non-leaf calls, dynamic indices, unknown leaves, `ok` in
  requires, contract on a non-callee, duplicate attribute;
  wrong contract at a caller site (shape mismatch) (C2).
- Plain field without a config specialization value.
- Ambiguous observable schedule ordering; schedule cycles;
  vis conflicts between field and callee.
- Closures, `?`, await, unsafe, range values outside
  for-loops, Result values, binding `@` patterns, tuple-struct
  patterns outside the subset, casts outside the subset,
  assign-index targets outside the subset, set method on
  non-Bits values, calls of non-path functions, plain methods
  with out-of-subset signatures when actually called
  (constructors returning `Self`, `Sim`-taking methods are
  marked unusable at parse; calling one refuses).
- Data-dependent loops whose trip count is not a counter
  bound (FpDivSqrtCL normalization loop).
- Unbounded liveness / temporal properties beyond the bounded
  fragment — refused at the property surface, not encoded.

## Differential gate (G1)

Encoding is differentially gated against the simulator before
any proof at every layer:

- BypassQueueCL (spike): 200 trials × 24 cycles.
- CcFifoCL batch: 100 × 32 = 3,200 cycles agree (peek, deq
  return, count/head/tail, batch occupancy).
- DelayPipeDeqCL slot family: 3,200 cycles agree.
- CounterCL Bits/struct/helper: 3,200 cycles agree
  (q/ext/sticky, step/q returns).
- IncrStage caller-environment: 3,200 cycles agree, with the
  caller `_ok` input observed from the wired sink.
- Generic legal-input stepping over all 55 encoded
  components: 200 cycles each, legality holds with external
  calls zeroed; obligation violations only where named
  (log-array sinks `oob`; ExecuteCL caller-environment
  `assert`/`div-zero`/`oob`).
- Hierarchy tops (C2 G2): TopCL and BufferValidReadyCL
  1,600 cycles each vs simulator (random external stimulus),
  TopPipelineCL 40 cycles at the demo program. The gate
  caught a unit-variant enum-equality encoder defect
  (composite leaf compare now includes `.tag`).

## Solver discipline

Two-solver agreement (z3 + cvc5) on every final verdict;
definite disagreement is a hard panic naming both verdicts.
Solver-absent behavior is explicit skip-with-lines
(`SKIP: z3 not found (set RATCHET_FORMAL_Z3 or PATH); formal
discharge not run`), never silent green, never panic-on-spawn;
`RATCHET_FORMAL_REQUIRE_SOLVERS=1` makes absence a failure.
Per-query timeout via `RATCHET_FORMAL_SOLVER_TIMEOUT_SECS`
(default 120 s); a timeout is `Unknown`, tabled as such.

C2 Gate S: configurable solver set (`SolverConfig` public
API: engines + paths, per-query timeout, pair-required vs
single-engine agreement policy), env selection
`RATCHET_FORMAL_SOLVERS` / `RATCHET_FORMAL_AGREEMENT` with
`RATCHET_FORMAL_Z3`/`CVC5`/`BITWUZLA` as path overrides
only (existing invocations unchanged). Per-engine
capability probe (QF_LIA + QF_BV + mixed) at startup: a
present-but-incapable engine is a named config error, never
an Unknown mid-discharge. Bitwuzla is supported for
BV-only query sets and named-unsupported for Int-sorted
discharge (refuses QF_LIA / QF_AUFBVLIA). Malformed config
refuses by name; no silent policy weakening.

## C3 — SV emission / refinement shapes

G1 (assertion emission; verdict in `docs/FORMAL_C3.md`):

- `expose-versions` (ratchet-sv shape) — leaf-binding
  table (`Emitted::signals` / `EmittedDesign::signals`):
  boundary-state leaf → schedule-versioned signals per
  phase (`q` post-COMMIT register, `v` end-of-ONCE =
  next boundary, `c` end-of-COMMIT comb, `d` next
  register), with leaf class and uninit flag; observation
  output ports `obs_<leaf>_<phase>` under
  `expose_versions` (additive, default off).
- Property-leaf binding classes: registered state leaf
  (sample `v` at the edge, encoder init at cycle 0),
  callee fire (`valid && ready`), scalar arg/ret ports,
  caller-environment ok/ret port inputs.
- Monitor RTL: leaf registers + window/`$past` history,
  combinational attempt evaluation mirroring the concrete
  evaluator, `bad`/`hit`/`attempt_valid` outputs,
  assert/assume/cover under `RATCHET_FORMAL_ASSERT`.
- Refused by name: composite arg/ret/caller-ret leaves
  (packed-slice binding not generated), no-signal leaves
  (plain config, blackbox), emission without
  `expose_versions`, caller sites with no SV port group
  (ArbiterCL `send_site4..6_ok`: encoder 7 textual sites
  vs emitter 4 expanded instances).
- Differential: DUT+monitor vs evaluator, 17 property
  traces over queue/batch/hierarchy-top components,
  per-cycle bad/hit agreement incl. planted false
  properties; yosys read/check on exposed emissions;
  sby BMC true-clean / planted-fails.

G2 (CL↔SV refinement; verdict in `docs/FORMAL_C3.md`).
Miter: reference module from the transition encoding
beside the exposed DUT; sby prove (k-induction depth 4,
z3+cvc5 agreement) + BMC base from reset (depth 6);
60 s/engine sweep timeout, core test 180 s. Correspondence
and trusted base as stated in `docs/FORMAL_C3.md` G2.

- Proven (both engines + BMC base): BypassQueueCL,
  PipeQueueCL, NormalQueueCL, IncrStage, DelayPipeDeqCL,
  DelayPipeDeq0CL, DelayPipeSendCL, DelayPipeSend0CL,
  SourceCL, TopCL, SpillRegisterCL, StreamRegisterCL,
  FallThroughRegisterCL, PipeValidCL, PipeReadyCL,
  BufferValidReadyCL, DelayCL, PrimFifoSyncCL,
  PrimFifoPassthroughCL, CcFifoCL (core-test timeout;
  z3/BMC Unknown at the 60 s sweep timeout under load),
  CcFifoFallThroughCL, CcStreamFifoCL,
  CcStreamFifoFallThroughCL, SyncFifoCL (post-sweep,
  family invariants, both engines prove).
  Queue/FIFO/Top shapes carry a component invariant as
  induction strengthening.
- Harness-only (induction FAIL, correspondence held in
  counterexamples; equivalence harness remains
  coverage): SyncFifoBufferedCL (BMC-clean depth 6;
  head/tail invariant insufficient).
- Unknown (tabled, 60 s/engine): GearboxCL, PseudoLruCL,
  TrueLruCL.
- Refused by name at miter build — packed-slice composite
  argument/return/caller-argument binding not generated:
  DeltaCounterCL, CounterCL, WrapCounterCL,
  CrcProcessorCL, ChiselArbiterCL, ChiselRrArbiterCL,
  ChiselLockingArbiterCL, ChiselLockingRrArbiterCL,
  ChiselLockUntilReleaseRrArbiterCL, CcStreamArbiterCL,
  PrimArbiterFixedCL, PacketArbiterCL, FetchCL, DecodeCL,
  ExecuteCL, ReorderQueueCamCL. Caller site-count
  correspondence: ArbiterCL.
- Refused by name at SV emission (emitter-side, before
  refinement): SinkCL, PacketDispatcherCL, PacketFifoCL,
  RetireSinkCL (synth opt-in / specialization),
  PackCL, UpConverterCL (type-inference limit),
  PrimLfsrCL, MultiplierCL, SerDivCL (turbofish
  limits), TopPipelineCL (plain-config `imem`
  specialization not supplied).
- Encode-refused (pre-existing): FpDivSqrtCL.
- Negative controls: planted SV slot-equation divergence
  and planted CL-side reference mutation both fail BMC
  with counterexamples.

Packed-slice addendum (2026-12-22/23; verdict detail in
`docs/FORMAL_C3.md` packed-slice addendum; original C3
lists above unrewritten):

- Emitter shape `port-slices` (ratchet-sv, additive,
  default-off): `PortGroup::arg_slices` / `ret_slices`
  under `expose_versions` only, from the same layout
  walk as state-leaf slicing; SV text unchanged when
  off. Formal pack/compare/bind over the slice table:
  wider leaf truncates, narrower refuses by name; enum
  payload under tag, Option value under `is_some`,
  padding unchecked; environment tag representability
  assumed and noted. Enum-payload property leaves still
  refuse by name.
- Differential: slice table vs hand layouts; Icarus
  DUT driven/sampled through hand layouts vs TS leaves
  (Counter/ChiselArbiter/PacketArbiter/Fetch/Decode,
  2,186 values, 0 mismatches), simulator differential
  (CounterCL 40/40), planted bit-swap caught.
  Negative controls: CounterCL planted SV unpack swap
  and planted CL en/load mutation both fail BMC.
- Sweep re-run (56 entries, 60 s/engine + 300 s
  retries): proven 24 → 31. Newly proven:
  DeltaCounterCL, CounterCL, WrapCounterCL, FetchCL,
  DecodeCL, ReorderQueueCamCL (packed-slice), plus
  PrimLfsrCL (incidental emission). Prove both engines,
  BMC Unknown at 300 s: ChiselArbiterCL,
  PrimArbiterFixedCL. CrcProcessorCL z3+BMC pass, cvc5
  Unknown. Packed-slice refusals: 16 → 0; remaining
  packed shapes Unknown (arbiter family, PacketArbiterCL,
  ExecuteCL). Incidental: PackCL BMC FAIL (deq/peek
  same-cycle semantics, tabled), UpConverterCL /
  PacketFifoCL / MultiplierCL miter-refused by name,
  SerDivCL Unknown, emission-refused 10 → 4.
  ArbiterCL site-count, SyncFifoBufferedCL
  harness-only, Gearbox/LRU Unknown, FpDivSqrtCL
  encode-refused: unchanged.

PackCL deq/peek resolution (2026-12-23; detail in
`docs/FORMAL_C3.md` PackCL addendum): the tabled BMC FAIL
was a formal-encoder divergence, not SV/model/correspondence.
Bare struct-literal generic parameters were resolved from
ambient config instead of inferred from field values,
dropping array leaves on a local round-trip; missing
return leaves were silently zero-filled. Fixed by
field-value inference plus named refusal on missing
struct-literal/return leaves. The refusal also exposed StorageManager
AllocReq.idx silently zero-filled (Option<()> merge
shrinkage in find_free); merge keeps the wider type,
SM full step 2,679 → 2,686. Encoding diff: only PackCL
of 56 corpus entries changes. PackCL proves both engines + BMC; proven
31 → 32, BMC FAIL 1 → 0.

## C4 — schedule-invariance shapes

Per-design schedule invariance (verdict in
`docs/FORMAL_C4.md`): adjacent incomparable-pair
commutativity from arbitrary mid-tick leaf state as the
primary proof, single-action auto-invariant preservation
discharge, reversed tie-break two-order miter as
cross-check. Encoder exposes the derived DAG and accepts
validated explicit orders / action subsets; illegal
orders refuse by name.

- Corpus sweep (30 s/query/engine timeout, both engines):
  55/56 proven, 0 Unknown, 1 refused (FpDivSqrtCL,
  encode refusal above). 433 incomparable pairs total;
  hierarchy tops included (TopCL, BufferValidReadyCL,
  TopPipelineCL, PacketDispatcherCL). Timed solver
  queries: 466, max 0.12 s, sum 12.8 s; most pair terms
  discharge structurally (unfolded-term equality, no
  solver search), the rest by cone-sliced miter.
- Encoder derivation fix found by the sweep: summary
  scan skipped macro statements and comma-list macro
  bodies, so caller calls inside `assert!(...)` carried
  no schedule touches. TopPipelineCL execute→fetch
  redirect vis edge was missing, leaving a genuinely
  order-dependent pair incomparable (solver Unknown at
  30 s, not a divergence of the elaborator schedule).
  Fixed at the scan; regression test pins the edge.
- SMT logic selection fix: logic now scanned from every
  subterm sort, not only free variables (sliced queries
  with BV literals and no BV free variable were emitted
  as QF_LIA and rejected by both engines).
- Negative control is encoder-level (dropped vis edges,
  recorded in assumptions): no order-dependent component
  constructible inside the grammar was found; observable
  unordered pairs are elaboration/encoder refusals.

## Census maintenance — 2026-12-23 (stdlib leftovers)

Library leftovers added a `nonlinear_out` config field to
PrimLfsrCL (SBox output, legal only at W>=16 power-of-two);
the corpus specialization (W=8) now supplies
`nonlinear_out=false`, the only legal value there. Census
unchanged: 55/56 encode, FpDivSqrtCL the only refusal.
New stdlib components not yet in the corpus, classified by
probe encode at corpus-like specialization: DownConverterCL,
UnpackCL, SeqPlruCL, SetAssocLruCL all encode (the latter
two with large step terms, 6,530 / 21,729 assignments);
corpus admission awaits discharge sweeps, separable.

## Tier 1 spec reuse — 2026-12-23

`#[spec]` bool predicate helpers expanded at census time
into contract/invariant/property predicates (see
`docs/FORMAL_C2.md` addendum). Shape ledger: no new
encoding shapes; expansion produces exactly the
hand-inlined fragment expression, differentially verified
byte-identical on BypassQueueCL/CcFifoCL/ArbiterCL corpus
contracts. Census unchanged: 55/56 encode, FpDivSqrtCL
the only refusal. Refusals by name: recursive spec,
depth cap 16, wrong arity/type, method-argument capture,
unknown spec, out-of-fragment body at use site,
value-returning spec (Tier 2).


## Tier 2 spec definitions + bounded quantification — 2026-12-23

Closed `#[spec]` helpers are named formal objects
(`FunDef`, SMT-LIB `define-fun`, `Expr::App` call sites,
body-hash-mangled names); captured-leaf specs keep Tier 1
expansion. Bounded `forall`/`exists` over const ranges
unrolls at census/parse time in contracts, invariants,
properties, and `sva!` (see `docs/FORMAL_C2.md`
addendum). Shape ledger: new encoding shape is the spec
application node; differential define-fun vs expansion
agreement (xor UNSAT, both solvers) on all corpus
contract predicates, discharge legs 0.02-0.06 s — no
solver degradation, no fallback. ArbiterCL recv gains a
quantified frame ensures, verdict identical (4 legs
proven). Encoding diff scoped to
BypassQueueCL/CcFifoCL/ArbiterCL (+ hierarchy tops).
Census unchanged: 55/56 encode, FpDivSqrtCL the only
refusal. Refusals by name: dynamic quantification range,
bound-variable shadowing, range cap 1024, unbound index.


## Tier 2 ghost state + value specs / guarded division — 2026-12-23

Ghost fields (`#[ghost(default = ..)]`, updated only via
`ghost!(self.<field> = ..)` at named schedule points) are
extra boundary state leaves with init + update
constraints; excluded from SV emission (byte-identical
asserted), FST, and KDB; model reads/writes refuse by
name at derive/elaboration/encoder/SV layers; contract
composition is callee-private (ghost ensures
dropped-named, ghost requires named residue). New shapes:
`ghost-field`, `ghost-update`, `ghost-read`. Corpus
demonstration: BypassQueueCL `hist` (accepted enq minus
accepted deq) history invariant proven inductive + BMC;
encoding diff scoped to BypassQueueCL/TopCL/
TopPipelineCL (one added state leaf each). Census
unchanged: 55/56 encode, FpDivSqrtCL the only refusal.

Value specs: integer-returning `#[spec]` helpers; closed
form is a `define-fun` with BV/Int return sort
(`Expr::App` carries its return sort), captured-leaf
form expands; arithmetic comparisons in
invariant/property/`sva!` predicates. Guarded division
in contract/spec predicates: const divisor, syntactic
nonzero guard, or named guard obligation (caller
obligation or named residue; ensures obligations proven
as discharge legs); Rust truncation semantics, BV
`bvsdiv`/`bvsrem`, Int truncation encoded over absolute
values (Euclidean SMT `div` never spelled for a Rust
`/`). Refusals by name: model reads ghost, ghost in
SV/FST path, unguarded dynamic division in
property/invariant/`sva!`, const zero divisor, const
`INT_MIN / -1`, value-spec recursion, sort misuse.


## Tier 2 totality class + axiom surface — 2026-12-23

New shapes: `never-panics`, `total`, `axiom` (present
exactly when a contract carries the marker; scan-asserted
against the contract set). Per-action fault attribution
(`Encoded.action_faults`: method, family, fault terms by
class, own call constraints, loop census) is recorded
alongside the whole-tick obligations without changing
them; `call-fault` is an action-level class only, never a
whole-tick obligation. Loop census entries are
`bounded: ...` (for range trip count, fixed iterator
cap, proven counter bound, concrete unroll/break) or
`unbounded: ...` (unproven counter bound, retaining the
`loop-bound` obligation when unmarked).

Corpus markers scoped exactly to BypassQueueCL,
PipeValidCL, PipeReadyCL, CcFifoCL and hierarchy tops
TopCL, BufferValidReadyCL, TopPipelineCL; axiom markers
nowhere in the corpus. Census unchanged: 55/56 encode,
FpDivSqrtCL the only refusal. Encoding diff vs the
pre-landing hash dump: 9 of 56 lines change — shapes on
the 7 demonstration components/tops only, contract
predicates on TopCL/TopPipelineCL only (ghost/div-guard
hierarchy rename), transition-system obligations on
BypassQueueCL/TopCL/TopPipelineCL/ExecuteCL/SerDivCL
only (signed-overflow lower-bound fix: was `-2^width`,
now `MIN` sign-extended; signed underflow below `MIN`
previously never fired). Sites, method summaries, state
and step counts unchanged on all 56.

Verdicts: BypassQueueCL enq/deq, PipeValidCL enq/deq,
CcFifoCL enq total proven; PipeReadyCL enq/deq proven
incl. never-panics; all `axioms []`. Negative controls:
IncrStage overflow shape FAILs never_panics with witness
re-drive (encoding + simulator); planted assert/div-zero
FAILs unguarded, discharges guarded; `i64::MIN - 1`
FAILs with witness. Axiom fixture verdicts read
`assumed (axiom [ffi_fixture_recv_echo]; ...)` and are
never proven; caller verdicts list the axiom, the
never-panics assumption, and residue unconditionally.
Refusals by name: unbounded/data-dependent loop in
`#[total]` body (incl. FpDivSqrtCL shape and bound-callee
inlining), totality marker on pure helper / with
arguments / duplicated, axiom on non-callee / without
ensures / bad listing name, action-only marker at a
caller site, internal bound-callee discharge in a
hierarchy top.

## Tier 3 spike (Lean) — 2026-12-23

BypassQueueCL count invariant end-to-end in Lean
(formal-lean/, Lean 4.37.1 core only): semantics slice
differentially gated three-way (simulator = encoder =
Lean step, 9,626 cycles, N=2 and N=4), QueueInvariant
spec definition, enq/deq contract VCs in C2 form,
kernel-checked proof generic in capacity n, axioms
propext/Classical.choice/Quot.sound only. SMT
cross-check of same invariant/contracts PASS
pair-required. No corpus verdict changes; no CI job
(deferred ruling); check via formal-lean/check.sh
skip-with-lines. Verdict/measurement/re-price
(20-40 pw meaningful coverage):
docs/FORMAL_TIER3_SPIKE.md.

## StorageManager seam + sliced proofs (2026-12-23)

Encoder: bare `None`/unit-variant match patterns resolved
as variant patterns (syn parses them as identifier
bindings; arms were unconditional, later arms dead,
StorageManager walks no-ops); match guard fallthrough
fixed. Encoding diff 56 corpus + SM fixture: DecodeCL,
ExecuteCL, TopPipelineCL, SerDivCL, StorageManager
change, 52 byte-identical. Regression
`encoder_bare_none_pattern_and_guard_fallthrough`.

Machinery: `Expr::simplify`, `prove_step_sliced`,
`prove_safety_sliced`, `SlicedProof`. Differential vs
full unrolled step on FetchCL + planted SAT.

StorageManager: invariant (count + protocol + exact
chains/partition/tail/reservation-order) base+step and
per-class safety proven both solvers 30 s timeout,
occupancy case splits recorded in c2 tests
`c2_g3_storage_manager_refinement`,
`c2_g3_sm_chain_preservation`, `c2_g3_sm_safety`,
`c2_g3_sm_controls`. Caller protocol named (tid/index
bounds, destructive availability); projection retired.

## Bare-None + signed-overflow re-verification (2026-12-24)

Census by encoding diff (harness
`examples/reverify_census.rs`, all discharge inputs
hashed, 56 corpus + StorageManager fixture): bare-None
fix changes exactly DecodeCL/ExecuteCL/TopPipelineCL/
SerDivCL/StorageManager; signed-overflow fix (isolated
revert) changes obligations on exactly BypassQueueCL/
TopCL/ExecuteCL/TopPipelineCL/SerDivCL. All affected
C1/C2/C3/C4/CRG verdicts re-run pair-required at
original timeouts: no verdict changed except SerDivCL
refinement Unknown-both → z3-prove-PASS/cvc5-Unknown/
BMC-Unknown (pair-required not proven; C3 counts
Unknown 11→10, z3-only 1→2, proven 32). Interaction
defect: MIN sign-extended literal had no miter SV form
(ExecuteCL/SerDivCL silently miter-refused); literal
extension constant-folds in `Expr` constructors +
miter-builds fixture. Addenda in FORMAL_C1/C2/C3/C4/CRG
of the same date; original tables unrewritten.

## Corpus admission 4 — 2026-12-24

DownConverterCL, UnpackCL, SeqPlruCL, SetAssocLruCL
admitted to the corpus table (the separable discharge
sweeps named in the 2026-12-23 census-maintenance entry
are now run; addenda in FORMAL_C1/C2/C3/C4/CRG and
FORMAL_TIER3_CORPUS of the same date). Specializations:
DownConverterCL FROM=16/TO=8/RATIO=2/REVERSE=false,
UnpackCL T=P=u64/N=4/REVERSE=false, SeqPlruCL
SETS=4/WAYS=4, SetAssocLruCL SETS=2/WAYS=4/PLRU=false/
LANES=3 (per-name corpus-config overrides; no existing
encoding gains parameters). Census: **59/60 encode**,
FpDivSqrtCL the only refusal; state/inputs/step
9/7/68, 12/10/42, 14/9/6,530, 21/19/16,850. No new
encoding shapes: pending slot + bypass visibility
(gearbox pair), state array + pending slot/family +
pure-helper unrolling (LRU wrappers). Verdicts: C1
DownConverter/Unpack BMC-6 clean + mux invariants proven,
SeqPlru/SetAssoc safety Unknown at the 20 s cap (assert =
named `set < SETS` caller precondition); C2 contracts
none; C3 Unpack proven, DownConverter miter-refused by
name (`in_req.payload.param` version signal), SeqPlru/
SetAssoc Unknown at 60 s/engine; C4 all proven (pairs
1/1/6/15, corpus total 456); CRG campaigns
obligation-clean under set-index assumes for the
wrappers; Lean instantiation gated (hand steps for the
wrappers). `examples/census.rs` now reads the single
corpus table instead of carrying a second enumeration.

## MultiplierCL slice-offset re-discharge (2026-12-24)

Census by encoding diff (isolated hunk reversal,
56 corpus + StorageManager fixture): only MultiplierCL
transition system changes (step 308 unchanged), all
other discharge inputs byte-identical on all 57.
C1 safety/BMC-6, C3 miter refusal, C4 schedule
invariance re-run pair-required at original timeouts;
C2/CRG carry no MultiplierCL verdict. No verdict
changed (C1 Unknown at 20 s cap both encodings,
BMC-clean in substance; C3 miter-refused; C4 proven
6 pairs). Addenda in FORMAL_C1/C2/C3/C4/CRG of the
same date; original tables unrewritten.

## FpDivSqrt bounded-unroll — 2026-12-24

Data-dependent `while`/`loop` bounded-unroll with named
`loop-bound` fault-on-exceed obligation (shape
`data-loop-bound-obligation`); `#[total]` refusal
unchanged. Census **60/60 encode**, no refusals.
FpDivSqrtCL state/inputs/step 37/8/898 at W=8/EXP=4/
MAN=3. Verdicts: C1 loop-bound + div-zero proven
inductive, slot-lifecycle Unknown tabled; C2 no
contracts; C3 Unknown tabled (miter builds after
compound sign-extend emitter fix); C4 proven (4 pairs,
corpus 60 proven, 460 pairs); simulator differential
800 cycles; Lean instantiation gated. Encoding-diff
scope: FpDivSqrtCL new, FetchCL/TopPipelineCL
struct-literal width coercion (value-identical).
Addenda in FORMAL_C1/C2/C3/C4 and FORMAL_TIER3_CORPUS
of the same date; original tables unrewritten.

