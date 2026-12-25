# Formal layer C1 — verdict report

C1 = safety + invariants per component across the stdlib
corpus, on the spike machinery (`docs/FORMAL_SPIKE.md`).
Shape ledger: `docs/FORMAL_C1_LEDGER.md`. All proofs are
about the corpus specialization in
`crates/ratchet-formal/src/corpus.rs` (payload `u64`, depths
2–4, widths 8 except M-unit 64/32, bool parameters false,
plain config fields specialized by value), under the named
environment assumptions recorded per transition system
(external calls at derived-schedule points, at most one per
site per tick; caller-field downstream readiness/returns are
environment inputs; no reset tick modeled).

## Coverage

56 stdlib components in the corpus table (extended at G1 to
the tranche-13 components after merging main):

- **52 encode.** Refused by name: `TopCL`,
  `BufferValidReadyCL`, `TopPipelineCL` (subcomponent
  handles — hierarchy/composition is C2), `FpDivSqrtCL`
  (data-dependent normalization loop).
- Encoder subset: batch/PendingBatch occupancy (Int-sorted),
  slot families, caller environment abstraction, Next forms,
  helper/plain-method inlining, struct/tuple/enum/Option
  payloads, `Bits`, counter-loop bounds (proven, or capped
  with a `loop-bound` obligation), associated consts, enum
  struct-variant patterns, Option `?`, batch `as_slice`.
- Schedule-exact readiness replaces the spike approximation
  (spike judgment call 6, removed): derived rdy from
  set-writes minus dominating consume-before-set,
  `try_consume`/`consume` freeing rules, batch segment-max
  pushes; callee and once actions interleave in the derived
  schedule; ambiguous observable ordering refuses by name,
  mirroring the elaborator.
- Differential gate before proof: BypassQueueCL (spike),
  CcFifoCL batch, DelayPipeDeqCL family, CounterCL
  Bits/struct/helper, IncrStage caller-environment — 3,200
  cycles each against the simulator (`tick_parts`, schedule
  order); generic legal-input stepping over all 52 encoded
  components.

## Safety verdicts (G2)

Obligations collected by class during lowering: `overflow`,
`div-zero`, `shift`, `oob`, `slot-lifecycle`, `batch-full`,
`poison`, `next-invalid`, `assert`, `option-unwrap`,
guard-prefixed variants, `loop-bound`. Discharge is mutual
induction: auto-invariant (consumed ⇒ valid per slot,
`0 <= batch.len <= cap`) plus obligations, two-solver
agreement (z3 + cvc5) on every verdict; timeouts are
`Unknown`, tabled, never green.

| Verdict | Count | Components |
|---|---|---|
| Proven inductive | 10 | ArbiterCL, SourceCL, StreamRegisterCL, FallThroughRegisterCL, PipeValidCL, PipeReadyCL, ChiselArbiterCL, ChiselRrArbiterCL, ChiselLockUntilReleaseRrArbiterCL, PrimArbiterFixedCL |
| BMC-6 clean | 31–35 | obligations SAT only under the weak auto-invariant, unreachable within 6 ticks from init, both solvers (count varies with load-sensitive timeouts below) |
| BMC SAT (genuine) | 1 | IncrStage: `req + 1` overflows at `u64::MAX`, reachable |
| Unknown (timeout) | 5–10 | SinkCL + ExecuteCL BMC-6, PseudoLruCL + TrueLruCL safety (large unrolled helper bodies, ~4k/8k step assignments), SerDivCL/MultiplierCL BMC on one solver; GearboxCL, ChiselLockingArbiterCL, ChiselLockingRrArbiterCL, CcStreamArbiterCL BMC under CPU load |
| Refused by name | 4 | above |

Solver times: most safety queries 0.02–0.2 s per solver;
arbiters up to ~1.4 s (cvc5); MultiplierCL safety 0.05/1.1 s,
SerDivCL 1.2/3.3 s; BMC-6 typically 0.03–0.7 s, CcFifo
family ~0.15/0.6 s, ChiselLockingArbiterCL BMC cvc5 ~30 s
(timeout at the 30 s table cap). Batch occupancy with
Int-sorted counts did not explode: CcFifoCL safety
0.04/0.04 s, BMC-6 0.14/0.53 s — the spike's BV-count
explosion does not recur.

Negative controls: planted violations for 10 obligation
classes (overflow, div-zero, shift, oob, slot-lifecycle,
batch-full, poison, next-invalid, assert, option-unwrap) —
SAT on both solvers, witness replay violates the class.

Known genuine/expected obligation reachability beyond
BMC-6: SinkCL/RetireSinkCL log-array `oob` after >64
receives; ExecuteCL `assert`/`div-zero`/`oob` under
unconstrained caller-environment `_ok` inputs (composition
contract is C2). These are tabled, not weakened.

## Invariants (G3)

- Auto-invariant discharged for every encoded component as
  part of G2 (base + mutual-induction step).
- Component invariants proven (both solvers, ~0.02–0.06 s
  per leg): BypassQueueCL, PipeQueueCL, NormalQueueCL,
  CcFifoCL, PrimFifoSyncCL `count <= 4` with pending-push
  and slot-coherence clauses. The coherence clauses are the
  content: `count <= depth` alone is not inductive.
- Not yet discharged (named): CcFifoFallThroughCL and
  SyncFifoCL count/level invariants (need fall-through /
  head-tail coherence), ArbiterCL `rr_ptr` (needs
  `rr_ptr_next` coherence).
- Assertion discharge widened from BypassQueueCL to the
  corpus obligation classes above; `assert` class present
  in CrcProcessorCL (UNSAT under auto-invariant) and
  ExecuteCL (SAT under caller-environment assumption).

## StorageManager seam (spike judgment call 2, narrowed)

The full block now **encodes**: DEPTH=4, one thread, unit
batch caps, order witnesses from its `declare_schedule`;
state 60 leaves, 57 inputs, step ~127k assignments
(loop-bound unrolls), obligations
assert/batch-full/guard-overflow/loop-bound/oob/
option-unwrap/overflow. Idle-tick concrete spot-check
passes (boot installs free list, `free_count = 4`).

The seam that remains, precisely: **discharge is still over
the count projection** (free/count/pending occupancies,
Int-sorted, differentially gated, free-count invariant
proven in the spike). Proofs are about the projection, not
the full block. Solver discharge over the full encoding is
not yet feasible at ~127k step assignments; narrowing that
(loop-bound caps are the blowup) and contract refinement of
the projection are C2 work, not silently absorbed here.

## Witnesses (spike judgment call 10, upgraded)

Counterexample witnesses replay by **simulator re-drive**:
planted BypassQueueCL `count <= 1` at N=2, BMC witness
inputs re-driven through `tick_parts` in schedule order,
simulator acceptance matches the witness calls, violation
observed in simulator state (`count = 2` at cycle 3).
Trace rendering kept.

## Spike judgment calls, disposition

1. Source-text encoder (not shared ratchet-sv lowering):
   **kept**. The widened subset covers the corpus; sharing
   lowering remains a C3 question (SV emission needs the
   same summary/schedule facts).
2. StorageManager count projection: **narrowed** (above).
3. SMT-LIB subprocess, two-solver agreement: kept; definite
   disagreement is a hard failure.
4. SVA-style surface primary: kept (spike P1/P2 stand).
5. Int-sort count state: kept and extended — batch
   occupancy Int, scalar count/head/tail BV (overflow is a
   width property). No solver explosion observed.
6. Derived-readiness approximation: **removed** (above).
7. Zero new dependencies: kept.
8. Unsupported forms refuse by name: kept; census asserts
   the refusal set exactly.
9. Differential gate before proof: kept at every layer.
10. Witness replay in encoded TS: **upgraded** to simulator
    re-drive (above).

## Judgment calls made in C1

- Caller fields are environment inputs, not composition
  (C2 boundary); hierarchy handles refuse by name.
- Plain config fields specialized by corpus value; proofs
  are about that specialization.
- External calls at schedule points, one per site per tick
  unless `method_sites` configured; no reset tick.
- Counter loops with non-concrete limits cap unrolling at
  64 and leave a `loop-bound` obligation (discharged or
  tabled, never assumed).
- Type-parameter associated const (`T::FRESH`) is the zero
  value of the resolved payload type.
- Solver-absent behavior: explicit skip-with-lines,
  `RATCHET_FORMAL_REQUIRE_SOLVERS=1` makes absence a
  failure; never panic-on-spawn, never silent green.
- Mutual induction for safety: the invariant step assumes
  no obligation violation that tick (obligation-violating
  transitions may leave the invariant; the safety leg
  excludes exactly those states).

## Kill criteria assessment

- Solver explosion on batch occupancy with Int counts:
  **not triggered** (CcFifo family sub-second).
- Subset widening breaking summary derivation: **not
  triggered**; summary derivation extended (batch
  segment-max, helper expansion) without grammar breakage.
- Schedule-exact readiness needing elaborator changes:
  **not triggered**; no existing-crate changes at all —
  every change is inside `ratchet-formal` plus docs.

## Repricings

- **C2 interface contracts/composition**: the encoder now
  refuses exactly the hierarchy boundary and models caller
  fields as environment inputs with named assumptions, so
  C2 starts from a precise seam: replace caller-env inputs
  with callee contracts, encode subcomponent handles,
  discharge ExecuteCL-class obligations under composition,
  and refine the StorageManager projection against the full
  encoding (which now exists). Estimate unchanged at the
  low end of the original C2 band; the full-encode step
  size (~127k) is the main risk, priced as loop-bound
  tightening work inside C2.
- **SV-emission backend (C3)**: the property AST, monitor
  synthesis, obligation classes, and shape ledger are the
  shared substrate; emission is a second backend over the
  same transition semantics. Estimate unchanged; the
  assertion-class discipline (fault assertions in generated
  SV) aligns with the obligation vocabulary here.

## Open items

- Invariant coherence clauses for CcFifoFallThroughCL,
  SyncFifoCL, ArbiterCL (above).
- LRU safety discharge (helper-body unroll size) and
  Sink/Execute BMC unknowns.
- StorageManager full-encoding discharge (step size).
- FpDivSqrtCL data-dependent loop encoding.
- Stronger auto-invariant (slot coherence) to move
  BMC-clean components to proven-inductive.

## Re-verification addendum (2026-12-22, encoder macro-scan fix)

The C4 sweep found and fixed an encoder summary-scan gap:
macro statements and comma-list macro bodies were skipped,
so caller calls inside `assert!(...)` carried no schedule
touches. This addendum records the re-verification of the
verdicts above under the fixed encoder; the original
tables stand unrewritten.

Census (encoding diff, fixed vs pre-fix encoder, all 56
corpus entries at the corpus specialization plus the
StorageManager fixture): 56 of 57 encodings are
byte-identical in transition system, properties,
contracts, caller sites, and method summaries. The sole
difference is `TopPipelineCL`'s schedule DAG, which gains
the execute-to-fetch redirect vis edge (its asserted
`redirect.try_call` / `retire.try_call` touches); its
transition system -- step, constraints, obligations,
leaves, executed schedule order -- is byte-identical, so
every discharge query built from it is the same query.
Source scan cross-check: `ExecuteCL` is the only corpus
component with caller calls inside a macro; standalone
its encoding is unchanged (caller sites are environment
inputs there), and the StorageManager fixture's 15
`assert!`s contain no caller calls.

Re-run under the fixed encoder (pair-required z3+cvc5,
solvers and tools required, original timeouts): census
55/56 encode, `FpDivSqrtCL` refused by name. Safety
sweep: proven inductive 11 (the 10 above plus
`BufferValidReadyCL`, which encodes since C2 hierarchy
flattening), BMC-6 clean 32, BMC SAT genuine 1
(`IncrStage`), Unknown 11 (`SinkCL`, `GearboxCL`,
`ChiselLockingArbiterCL`, `ChiselLockingRrArbiterCL`,
`CcStreamArbiterCL`, `ExecuteCL`, `TopPipelineCL`,
`PseudoLruCL`, `TrueLruCL`, `MultiplierCL`, `SerDivCL`
-- load-sensitive timeouts at the 20 s table cap, the
same class as tabled above; `TopPipelineCL` safety was
not in the original sweep, hierarchy tops being refused
then), refused 1. Component invariants, negative
controls, witness re-drive, and the StorageManager
full-encode spot-check (state 60, inputs 57, step 2,679)
all reproduce. No verdict changed; the macro-scan
asterisk on the C1 verdicts is retired.

## StorageManager seam addendum (2026-12-23)

Superseded by the C2 addendum of the same date
(docs/FORMAL_C2.md, "StorageManager seam closed"): the
full encoding now discharges by decomposition (sliced
step proofs, strengthened chain/partition/protocol
invariant, named caller-protocol assumptions), the count
projection is retired, and a bare-`None` match-pattern
encoder defect found during the diagnosis is fixed with
its encoding diff recorded there. The seam text above
stands as the original record.

## Re-verification addendum (2026-12-24, bare-None + signed-overflow encoder fixes)

Two encoder defects landed after the tables above: the
bare-`None`/unit-variant match-pattern fix (arms were
unconditional, later arms dead; StorageManager seam work)
and the signed-overflow lower-bound fix (`-2^width` →
MIN sign-extended; totality landing). This addendum
records the re-verification of affected verdicts under
both fixes; original tables stand unrewritten.

Census (encoding diff, hashing transition system,
obligations, invariant, properties, assumes, covers,
contracts, caller sites, method summaries, schedule DAG,
ghost leaves, action faults; 56 corpus entries + the
StorageManager fixture; harness
`crates/ratchet-formal/examples/reverify_census.rs`):

- Bare-None fix, pre-fix vs fixed encoder: exactly
  DecodeCL, ExecuteCL, TopPipelineCL, SerDivCL,
  StorageManager change (steps 93→74, 146→126, 558→519,
  240→235, 2686→2580); other 52 byte-identical in every
  hashed field. Schedule DAGs, invariants, properties,
  and contracts unchanged on all 57; caller sites change
  on DecodeCL/ExecuteCL, method summaries on
  TopPipelineCL/SerDivCL/StorageManager.
- Signed-overflow fix, isolated by reverting only the
  three lower-bound lines: exactly BypassQueueCL, TopCL,
  ExecuteCL, TopPipelineCL, SerDivCL change, and only in
  transition system / obligations / action faults. This
  confirms the totality landing record; no other
  component obligation encoding moved.

One interaction defect found by this re-verification:
the overflow fix spells the lower bound as MIN
sign-extended, and an unfolded sign-extend of a literal
has no SV form in the C3 refinement miter, so ExecuteCL
and SerDivCL silently moved from solver-Unknown to
miter-refused. Literal sign/zero extension now
constant-folds in the `Expr` constructors
(semantics-preserving; census scope BypassQueueCL,
TopCL, ExecuteCL, TopPipelineCL, PseudoLruCL, TrueLruCL,
MultiplierCL, SerDivCL, obligations unchanged on the
last three), with a miter-builds regression fixture in
`c3_g2_refinement_refusals`.

Safety re-run (pair-required z3+cvc5, 20 s cap, full
corpus sweep): proven inductive 11, BMC-6 clean 33,
BMC SAT genuine 1 (IncrStage), Unknown 10 (SinkCL,
GearboxCL, ChiselLockingArbiterCL,
ChiselLockingRrArbiterCL, CcStreamArbiterCL, ExecuteCL,
TopPipelineCL, PseudoLruCL, TrueLruCL, SerDivCL),
refused 1 (FpDivSqrtCL). Affected components old→new:
DecodeCL BMC-clean→BMC-clean, ExecuteCL
Unknown→Unknown, TopPipelineCL Unknown→Unknown,
SerDivCL Unknown→Unknown, BypassQueueCL
BMC-clean→BMC-clean, TopCL BMC-clean→BMC-clean. No
safety verdict changed; the count movement vs the
2026-12-22 addendum (clean 32→33, Unknown 11→10) is
MultiplierCL load variance, not an affected component.
The bare-None and signed-overflow asterisks on the C1
verdicts are retired.

## Corpus admission 4 addendum (2026-12-24)

The four stdlib leftovers classified in the ledger
(2026-12-23 census maintenance) are admitted to the corpus
at these specializations (proofs are about exactly these):
`DownConverterCL<FROM=16, TO=8, RATIO=2, REVERSE=false>`
(mirrors `UpConverterCL` 8 -> 16), `UnpackCL<T=u64, P=u64,
N=4, REVERSE=false>` (corpus family size, as `PackCL`),
`SeqPlruCL<SETS=4, WAYS=4>` (stdlib directed-test shape),
`SetAssocLruCL<SETS=2, WAYS=4, PLRU=false, LANES=3>`
(stdlib directed-test shape at the corpus bool-parameter
convention; the TrueLRU fold). Census: **59/60 encode**,
`FpDivSqrtCL` still the only refusal. State/inputs/step:
DownConverterCL 9/7/68, UnpackCL 12/10/42, SeqPlruCL
14/9/6,530, SetAssocLruCL 21/19/16,850. Original tables
and dated addenda above stand unrewritten; their 56/55
counts are as of their dates.

Safety discharge (pair-required z3+cvc5, original 20 s
cap): DownConverterCL and UnpackCL are BMC-6 clean on
both solvers (obligations oob/overflow/slot-lifecycle SAT
only under the weak auto-invariant, mux unbounded there;
BMC z3 0.09 s / cvc5 3.37 s and z3 0.04 s / cvc5 0.06 s).
Their slice-index invariants `mux <= 1` / `mux <= 3` are
proven inductive (base/step/safety UNSAT both solvers,
~0.04 s/leg) and join the G3 invariant rows. SeqPlruCL
and SetAssocLruCL are **Unknown, tabled**: auto-invariant
base and step prove (step z3 1.01 s / cvc5 4.54 s and
z3 0.71 s / cvc5 3.60 s), the safety leg times out on
both engines at the 20 s cap — the same helper-unroll
class as PseudoLruCL/TrueLruCL. Their `assert` obligation
is the documented caller precondition `set < SETS`
(random legal stimulus fires assert/oob exactly as an
out-of-range caller would; named in the generic-stepping
allowlist, not weakened). No SAT finding on the admitted
set beyond that named precondition class.

Corpus safety counts move: proven inductive 11, BMC-6
clean 33 -> 35, BMC SAT genuine 1 (`IncrStage`), Unknown
10 -> 12 (adding SeqPlruCL, SetAssocLruCL), refused 1;
total 60.

## Addendum 2026-12-24: Gearbox/PrimLfsr re-specialization

Corpus points moved to constructible specializations
(GearboxCL LCM=32; PrimLfsrCL seed=1, coeffs=0xb8,
identity perm). C1 re-run pair-required at 20 s:
both base/step UNSAT, safety SAT under auto-invariant;
BMC-6 PrimLfsrCL UNSAT both engines (bmc-clean),
GearboxCL z3 UNSAT / cvc5 Unknown under parallel load
(tabled Unknown, load-sensitive allowlist unchanged).
Counts unchanged.

## MultiplierCL re-discharge addendum (2026-12-24, slice-offset encoder fix)

The Tier 3 simulator-leg closure fixed a Bits
slice-offset encoder defect (`slice::<W>(W - 1)` in the
carry-less multiplier helper encoded as [W-1:0] instead
of [2W-2:W-1]; silent literal-only offset default 0).
Census re-derived here by encoding diff (harness
, all
discharge inputs hashed, 56 corpus entries at dffc007 +
StorageManager fixture, pre-fix hunk reversed in
isolation vs fixed): exactly MultiplierCL changes, and
only its transition system (ts hash
82a6133d69abe730 -> 59af79b524803a17, step 308
unchanged); obligations, invariant, properties, assumes,
covers, contracts, caller sites, method summaries,
schedule DAG, ghost leaves, and action faults are
byte-identical on all 57 encodings.

MultiplierCL safety re-run pair-required at the
original 20 s cap: base UNSAT/UNSAT, step UNSAT/UNSAT,
safety SAT/SAT under the auto-invariant (z3 0.06 s,
cvc5 1.3-1.7 s; classes oob/overflow/slot-lifecycle),
BMC-6 z3 UNSAT 0.16-0.22 s, cvc5 Unknown at the 20 s
cap. Diagnostic at a 120 s cap (not the verdict cap):
BMC-6 UNSAT/UNSAT, cvc5 24.8 s fixed vs 25.7 s pre-fix.
Old->new: Unknown at cap -> Unknown at cap, BMC-clean
in substance both encodings. No C1 verdict changed; the
slice-offset asterisk on MultiplierCL is retired.

## Unknowns sliced-proving addendum (2026-12-24)

SM-style decomposition applied to the tabled Unknowns,
pair-required z3+cvc5 at the original 20 s/query cap
(`crates/ratchet-formal/tests/unknowns_sliced.rs`).
Machinery: per-obligation-class sliced safety
(`prove_safety_sliced`), cone-of-influence sliced BMC
across cycles (`TransitionSystem::bmc_sliced`, new;
differentially gated against unsliced `bmc` on SAT
IncrStage and UNSAT BypassQueueCL, planted true/false
bad controls), and invariant-strengthened sliced BMC
(`bmc_sliced_with_invariant`: auto-invariant asserted
every cycle, sound given the discharged mutual-induction
base/step legs). Original tables stand unrewritten.

Per-component old -> new:

- **ExecuteCL**: BMC-6 Unknown -> per-class verdicts.
  Invariant-sliced BMC-6 SAT both solvers for assert
  (z3 3.6 s / cvc5 2.7 s), div-zero (6.3/2.9), oob
  (4.2/2.7), overflow (3.8/3.1) — the known
  caller-environment reachability, now witnessed at the
  verdict cap instead of tabled; slot-lifecycle UNSAT
  both (0.05/0.28). Combined-bad BMC remains cvc5
  Unknown at cap; the per-class decomposition is the
  verdict.
- **SeqPlruCL / SetAssocLruCL**: safety-leg Unknown ->
  per-class verdicts except oob. Assert (documented
  caller precondition `set < SETS`) BMC-6 SAT both
  solvers sliced (56/112 assignments, <0.1 s);
  slot-lifecycle and SetAssoc div-zero UNSAT both.
  The oob cone is the whole helper unroll (2,005 /
  525 disjuncts; sliced BMC 27,934 / 86,801 assignments)
  and remains **Unknown, tabled** at the 20 s cap on
  both engines. Auto-invariant base/step were already
  proven; no verdict weakened.
- **GearboxCL**: BMC cvc5 Unknown -> div-zero and
  slot-lifecycle UNSAT both sliced; oob UNSAT both
  sliced (z3 0.10 s / cvc5 11.5 s plain sliced,
  17.6 s invariant-sliced under load); overflow
  remains **Unknown, tabled** (z3 UNSAT 0.16 s, cvc5
  Unknown at cap, plain and invariant-sliced).
- **PacketArbiterCL**: invariant-sliced BMC-6 UNSAT
  both solvers on all classes (z3 0.16 s / cvc5 2.5 s).
- **Arbiter family** (ChiselArbiterCL,
  ChiselRrArbiterCL, PrimArbiterFixedCL): per-class
  sliced safety UNSAT both solvers (oob and
  slot-lifecycle, <=0.13 s z3 / <=0.87 s cvc5),
  confirming their C1 Unknowns were BMC load
  sensitivity, not safety. CcStreamArbiterCL oob
  invariant-sliced BMC UNSAT both (cvc5 19.2 s under
  load); slot-lifecycle BMC remains cvc5 Unknown at
  cap, tabled.
- **CrcProcessorCL**: sliced safety[assert] UNSAT both
  (3 assignments); sliced BMC-6 UNSAT both all classes.

Counts: no component moves between the headline C1
classes on this evidence alone — ExecuteCL/SeqPlruCL/
SetAssocLruCL obligation reachability is now witnessed
per class (caller-environment / caller-precondition
SAT, named as before, not new findings), GearboxCL
overflow and the LRU oob cones remain the tabled
Unknown legs. The g2 sweep allowlist is unchanged;
sliced legs are asserted in `unknowns_sliced.rs`, heavy
Unknown legs env-gated
(`RATCHET_FORMAL_UNKNOWNS_SWEEP=1`) asserting no SAT
surprise.

## FpDivSqrt bounded-unroll addendum (2026-12-24)

Data-dependent `while`/`loop` now bounded-unroll in the
encoder (64 symbolic iterations for `while`, 256 for bare
`loop`) with a named `loop-bound` fault-on-exceed
obligation: the remainder condition must be dead under
the enclosing path condition, discharged by solver/BMC,
never assumed — the unproven counter-bound form and the
auto-synth bounded-unroll rung. `#[total]` still refuses
by name (bounded by construction only); the loop census
records the site unbounded. Negative control: a drain
loop over a u64 state exceeds the unroll and its
loop-bound obligation is SAT both engines. Also landed:
`wrapping_div`/`wrapping_rem` (div-zero obligation;
signed MIN/-1 wraps, exactly BV semantics) and
struct-literal field width coercion to the declared type
(`Bits::ZERO` without turbofish had encoded the
`Bits<128>` dvd leaf of `FpDivSqrtState::IDLE` at the
ambient W=8, truncating every assignment; found by the
simulator differential below).

Census: **60/60 encode**, no refusals. FpDivSqrtCL at
the corpus point W=8/EXP=4/MAN=3: state/inputs/step
37/8/898, obligations div-zero/loop-bound/slot-lifecycle.
Encoding-diff census over all 60 corpus entries +
StorageManager fixture: only FpDivSqrtCL (refused ->
encoded), FetchCL and TopPipelineCL change; the latter
two are the struct-literal width coercion on Instr
literal fields (value-identical truncation to the
declared u8/u32 widths; step/obligation/DAG counts
unchanged, verdicts re-run in the suite).

Safety discharge (pair-required, original 20 s cap):
loop-bound and div-zero obligations are **proven
inductive** both engines (safety UNSAT z3 0.25 s /
cvc5 1.55 s and z3 0.08 s / cvc5 0.19 s) — the
normalization loop bound is discharged, not assumed.
Slot-lifecycle safety is Unknown at the cap both
engines; BMC-6 z3 UNSAT 3.96 s / cvc5 Unknown.
FpDivSqrtCL therefore tables as **Unknown** in the G2
classification. Corpus safety counts move: proven
inductive 11, BMC-6 clean 35, BMC SAT genuine 1,
Unknown 12 -> 13, refused 1 -> 0; total 60. Generic
legal stepping: 82/200 legal cycles, no obligation
violations. Simulator differential at the corpus point:
800 cycles simulator = encoder (req/deq/busy/resp_ready,
random op/rm/operands).


## FpDivSqrt sliced addendum (2026-12-24)

Sliced machinery applied to FpDivSqrtCL's tabled legs
(pair-required, original 20 s/query cap;
`unknowns_fpdivsqrt_c1_sliced_legs` in
`unknowns_sliced.rs`). Slot-lifecycle sliced BMC-6 is
**UNSAT both engines** (402 assignments, z3 0.061 s /
cvc5 0.203 s; invariant-strengthened sliced BMC-6
likewise UNSAT both) — the unsliced cvc5 BMC Unknown
resolves sliced, so slot-lifecycle is BMC-6 clean
pair-required. Sliced safety for slot-lifecycle is
**SAT both engines** (17 assignments): the
auto-invariant is too weak to prove it inductively, a
named induction failure, not a reachable violation
(BMC-6 clean above). div-zero and loop-bound sliced
safety are UNSAT both, differential against their
unsliced inductive proofs. Negative controls: planted
true bad SAT sliced, planted false bad UNSAT sliced.
Headline counts unchanged (the G2 classification keys
on the unsliced safety leg): proven inductive 11,
BMC-6 clean 35, BMC SAT genuine 1, Unknown 13,
refused 0; total 60. Closing the induction gap needs
a strengthened component invariant, separable.

## Remaining Unknowns addendum (2026-12-24)

Disjunct-chunked decomposition plus a strengthened
FpDivSqrtCL invariant, pair-required at the original
20 s/query cap (:
, 8 scoped workers over
independent disjunct ranges, Unknown chunks split
adaptively; conjunction of chunk UNSAT verdicts is
whole-class UNSAT; planted-disjunct SAT control).
Original tables unrewritten.

- **GearboxCL overflow**: BMC-6 cvc5 Unknown ->
  invariant-sliced BMC-6 **UNSAT both engines**
  chunked (135 disjuncts, chunk 16, 15 queries / 15
  proven ranges, 0 unknown). With div-zero, slot, and
  oob already UNSAT sliced, every GearboxCL obligation
  class is BMC-6 clean pair-required.
- **SetAssocLruCL oob**: safety Unknown -> **proven
  inductive under bounds invariant + caller
  precondition** (525 disjuncts, chunk 16 adaptive,
  35 queries / 34 proven ranges / 0 unknown in the
  measured sweep; base, bounds-preservation, and
  auto-invariant step legs UNSAT both). Bounds:
  state < 64, pending payload set < 2 / touch_way < 4;
  precondition on input set/touch_way/state_read/way
  indices. Assert-class SAT remains the named
  precondition violation outside those bounds.
- **SeqPlruCL oob**: 2,005 disjuncts chunked adaptive
  under bounds (state/cur < 8, pending payload set/way
  < 4) + precondition: all ranges UNSAT both engines
  except a named cluster of 5 single disjuncts
  (1004, 1007, 1008, 1009, 1011; cones 2,441-2,654
  assignments, z3 UNSAT 0.2-2.6 s, cvc5 Unknown at
  cap; set/way case split does not shrink the cone).
  SeqPlruCL oob remains **Unknown, tabled** on that
  cluster; no SAT anywhere in the decomposition.
- **FpDivSqrtCL slot-lifecycle**: strengthened
  boundary invariant (phase <= 2; resp held only
  idle-or-pending-idle; taken => resp; req =>
  consumed; resp/taken not consumed at the boundary;
  eng_next phase <= 2) — base, per-clause step, and
  safety for slot-lifecycle / div-zero / loop-bound
  all **UNSAT both engines**. Dropping the
  not-consumed clauses re-admits the double-consume
  witness (safety SAT both), so they are load-bearing.
  The induction gap named in the sliced addendum is
  closed; FpDivSqrtCL safety is proven inductive
  under the strengthened invariant.

Headline counts: the G2 classification keys on the
unsliced legs, so counts move only where a component
class is fully discharged by the new legs:
FpDivSqrtCL Unknown -> proven inductive (11 -> 12
proven, 13 -> 12 Unknown); GearboxCL and
SetAssocLruCL per-class legs resolve as above without
moving their headline classes (other legs tabled);
SeqPlruCL remains Unknown on the named cluster.
Total 60.

## SeqPlruCL cluster addendum (2026-12-24)

The 8-disjunct SeqPlruCL oob cluster (995, 996, 1003,
1004, 1007, 1008, 1009, 1011; the remaining-Unknowns
sweep measured 5 of them Unknown at cap under load,
the other 3 load-sensitive) is closed by case split,
pair-required at the original 20 s/query cap, no
timeout inflation. Split on boundary leaves the
plru_next cone branches on: pending payload valid/hit,
and in the hard valid-and-miss case cur_state
(exhaustive under bounds cur_state < 8; 10 cases per
disjunct). Payload-invalid collapses the cone to 6
assignments, valid-hit to 225-722; valid-miss per
cur_state value UNSAT both engines, measured worst
cvc5 18.7 s with 8 workers, Unknowns at 2-4
workers under parallel load ~17-34, 10.8 s
sequential hard case; test uses 4 workers with
adaptive refinement of Unknown cases (access
payload, then update consumed, then access valid;
exhaustive splits, cap unchanged per query). Set/way and state-value
splits were measured not to shrink the cone; a
tree-bound helper lemma query is equally hard unsplit.
Planted-true negative control SAT under hard-case
constants.

With the chunked ranges, SeqPlruCL oob is **proven
inductive under bounds invariant + caller
precondition** (base/preservation legs in the chunked
sweep). Headline counts: SeqPlruCL Unknown -> proven
inductive (12 -> 13 proven, 12 -> 11 Unknown);
BMC-6 clean 35, BMC SAT genuine 1, refused 0;
total 60. Assert-class SAT remains the named caller
precondition violation outside bounds.
