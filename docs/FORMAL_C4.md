# Formal layer C4 — per-design schedule invariance

C4 builds on C1–C3 (`docs/FORMAL_C1.md`,
`docs/FORMAL_C2.md`, `docs/FORMAL_C3.md`, ledger
`docs/FORMAL_C1_LEDGER.md`). It is the per-design form of
the schedule theorem, ruled 2026-12-22 in place of the
general elaborator theorem: for one encoded component
specialization, prove that the derived schedule DAG's
choice of linear extension does not matter. The general
form (all designs, all parameterizations, about the
elaborator's derivation itself) remains unruled and is
not claimed here.

Standing discipline unchanged: zero new dependencies,
public-generic docs/code, Int-sorted count-like state,
refuse by name, differential gate before proof, negative
control per discharge class, two-solver agreement on
verdicts (pair-required `SolverConfig` default), timeout
is `Unknown`, tabled, never green, tool-absent =
explicit skip-with-lines.

## Theorem, exactly as proven

For one encoded component specialization, every legal
linear extension of the derived schedule DAG (next RAW +
vis-generated edges + accepted order witnesses) produces
identical observables and identical next boundary state
from identical boundary pre-state and identical inputs,
on executions that are legal and fault-free under both
orders compared.

Observables are callee readiness and returns, caller
`call`/`try_call` attempt conditions and argument leaves,
and the post-COMMIT snapshot; next state is every
boundary leaf. Caller `rdy` attempt sites are excluded
(readiness of the callee side is compared directly).
COMMIT order is fixed by construction (declaration order
within a component, COMMIT before ONCE) and is not part
of the theorem. Legality/fault equivalence for
executions illegal or faulting under one order is not
claimed: readiness equality is checked, so a called
input whose legality differs between orders is a
divergence, but an uncalled action's internal faults are
excluded by the fault-free hypothesis.

## Formulation

Adjacent-pair commutativity is the primary proof; the
two-order miter is a differential cross-check.

- For every incomparable action pair (i, j) in the DAG,
  encode the two-action subset i;j and j;i from an
  arbitrary mid-tick leaf state (COMMIT skipped) and
  prove the miter UNSAT under the auto-invariant, both
  orders' legality constraints, and no obligation
  violated in either order. Quantifying over arbitrary
  leaf state (a superset of reachable intermediate
  states) is what makes composition sound: any two
  linear extensions are connected by adjacent
  transpositions of incomparable actions, each swap is
  an instance of a checked pair at whatever intermediate
  state the common prefix produced, and the common suffix
  then sees identical state and inputs.
- The auto-invariant hypothesis holds at every swap
  point: COMMIT clears consumed flags and does not
  change batch occupancy, so it preserves the invariant
  by construction, and a separate single-action
  preservation check per action (legal + fault-free
  execution preserves it) covers every ONCE prefix. Pair
  queries also assert preservation across the pair.
  Preservation checks are skipped when there are no
  incomparable pairs (invariance is then vacuous).
- The two-order miter (elaborator order vs reversed
  tie-break extension, full tick) proves only that pair
  of extensions. It is a cross-check on the
  commutativity formulation, not the theorem.

Discharge is staged, each stage sound for the theorem
and falling back to the next on SAT/Unknown:

1. Structural discharge: observable terms identical
   under unfolding of internal step definitions (caller
   inputs mapped by containing-action identity) are
   dropped with no solver search.
2. Strengthened miter without the fault-free and
   auto-invariant hypotheses, cone-sliced to the
   divergence terms. Slicing only drops hypotheses, so
   UNSAT implies the theorem; SAT is never reported
   from a sliced or strengthened query.
3. Full miter: legality + fault-free + auto-invariant,
   sliced, then unsliced. Only this stage's SAT is a
   reported divergence, with witness replay.

Encoder support: `Encoded::schedule_dag` exposes actions,
edges, and the executed order; `EncodeConfig` accepts a
validated explicit order (illegal extensions, duplicates,
and non-permutations refuse by name), an action subset
(COMMIT skipped), and dropped-edge mutations for
negative controls (recorded in the transition system's
assumptions). Caller sites carry containing-action
identity, since site numbering is lowering-order
dependent.

## G1 — formulation, single-component proof, negative control

- ArbiterCL: 6 incomparable recv-family pairs, each
  proven on both engines (≤0.06 s), reversed-extension
  two-order miter proven (z3 0.43 s, cvc5 0.14 s).
- BypassQueueCL: the DAG is a total order
  (enq→deq, enq→peek by push-slot vis; deq→peek by
  bypassed-marker vis), invariance vacuous, reversed
  tie-break is the same order.
- Differential gate: encoding with the explicit default
  order reproduces the base encoding
  assignment-for-assignment; concrete pair-subset
  evaluation in both orders agrees on next state and
  outputs. Illegal orders refuse by name.
- Negative control: no order-dependent component could
  be constructed inside the grammar — observable
  unordered action pairs are elaboration/encoder
  refusals, state is COMMIT-written and ONCE-read-only,
  and vis classes sequence every setter against its
  readers. That is itself the finding the control was
  meant to test. The control used is therefore
  encoder-level, named as such: drop the bypass vis
  edges enq→deq and enq→peek in BypassQueueCL and encode
  deq/peek before enq. The miter is SAT on both engines
  (divergences: deq/peek readiness), the witness replays
  divergently in the encoded systems (legal and
  fault-free both orders, readiness differs), and the
  same operation order replayed manually in the
  simulator — not a legal linear extension, the
  elaborator DAG forbids it — diverges observably:
  legal order `(Some(42), count 0)` vs manual deq-first
  `(None, count 1)`.

## G2 — corpus sweep

Per-component verdict over the 56-entry stdlib corpus:
pair commutativity for every incomparable pair,
single-action preservation, and the reversed-extension
cross-check where it differs. 30 s/query/engine timeout
(`RATCHET_FORMAL_C4_TIMEOUT_SECS`), both engines,
hierarchy tops included.

**55 proven, 0 Unknown, 1 refused** (FpDivSqrtCL, the
pre-existing encode refusal: data-dependent
normalization loop). 433 incomparable pairs total.
Timed solver queries: 466, max 0.12 s, sum 12.8 s; most
pair terms discharge structurally. Sweep wall time
59 s, dominated by re-encoding per pair. No query
explosion: the kill criterion did not fire.

| component | actions | edges | pairs | component | actions | edges | pairs |
|---|---:|---:|---:|---|---:|---:|---:|
| BypassQueueCL | 3 | 3 | 0 | PipeQueueCL | 3 | 0 | 3 |
| NormalQueueCL | 3 | 1 | 2 | IncrStage | 3 | 2 | 0 |
| DelayPipeDeqCL | 4 | 4 | 2 | DelayPipeDeq0CL | 3 | 3 | 0 |
| DelayPipeSendCL | 3 | 2 | 1 | DelayPipeSend0CL | 2 | 1 | 0 |
| ArbiterCL | 5 | 4 | 6 | SinkCL | 1 | 0 | 0 |
| SourceCL | 1 | 0 | 0 | TopCL | 4 | 3 | 0 |
| SpillRegisterCL | 3 | 0 | 3 | StreamRegisterCL | 3 | 2 | 1 |
| FallThroughRegisterCL | 3 | 2 | 1 | PipeValidCL | 3 | 2 | 1 |
| PipeReadyCL | 3 | 2 | 1 | BufferValidReadyCL | 4 | 3 | 3 |
| DelayCL | 4 | 3 | 1 | DeltaCounterCL | 3 | 0 | 3 |
| CounterCL | 3 | 0 | 3 | WrapCounterCL | 2 | 0 | 1 |
| CrcProcessorCL | 3 | 0 | 3 | CcFifoCL | 8 | 2 | 26 |
| CcFifoFallThroughCL | 8 | 3 | 25 | CcStreamFifoCL | 8 | 2 | 26 |
| CcStreamFifoFallThroughCL | 8 | 3 | 25 | PrimFifoSyncCL | 10 | 4 | 41 |
| PrimFifoPassthroughCL | 8 | 3 | 25 | GearboxCL | 4 | 0 | 6 |
| PackCL | 3 | 1 | 2 | UpConverterCL | 3 | 1 | 2 |
| PrimLfsrCL | 3 | 0 | 3 | ChiselArbiterCL | 8 | 16 | 12 |
| ChiselRrArbiterCL | 8 | 16 | 12 | ChiselLockingArbiterCL | 8 | 16 | 12 |
| ChiselLockingRrArbiterCL | 8 | 16 | 12 | ChiselLockUntilReleaseRrArbiterCL | 8 | 16 | 12 |
| CcStreamArbiterCL | 8 | 16 | 12 | PrimArbiterFixedCL | 8 | 16 | 12 |
| PacketArbiterCL | 7 | 8 | 13 | PacketDispatcherCL | 12 | 23 | 43 |
| PacketFifoCL | 5 | 1 | 9 | FetchCL | 2 | 1 | 0 |
| DecodeCL | 1 | 0 | 0 | ExecuteCL | 1 | 0 | 0 |
| RetireSinkCL | 2 | 0 | 1 | TopPipelineCL | 4 | 3 | 3 |
| PseudoLruCL | 3 | 0 | 3 | TrueLruCL | 3 | 0 | 3 |
| ReorderQueueCamCL | 3 | 0 | 3 | SyncFifoCL | 6 | 0 | 15 |
| SyncFifoBufferedCL | 6 | 0 | 15 | MultiplierCL | 4 | 0 | 6 |
| SerDivCL | 7 | 2 | 19 | | | | |

All 55 rows proven on both engines; FpDivSqrtCL refused
at encode. Components with 0 pairs have a total-order
DAG (invariance vacuous) or a single action.

### Findings from the sweep

Two encoder defects surfaced, both fixed at the source
with regression coverage; neither was a divergence of
the elaborator's schedule.

- **Macro-statement summary scan.** The encoder's
  summary scan skipped macro statements and comma-list
  macro bodies, so caller calls inside `assert!(...)`
  carried no schedule touches. TopPipelineCL's execute
  sets fetch's redirect slot (vis=bypass) from inside
  `assert!`; the derived DAG was missing the
  execute→fetch edge, leaving a genuinely
  order-dependent pair incomparable and the pair query
  Unknown at 30 s on both engines. The elaborator
  derives the edge; the encoder now does too, and a
  regression test pins it. This derivation gap also
  affected C1–C3 encodings of any component with
  caller calls inside `assert!` (the chosen order
  happened to agree by tie-break; the ambiguity check
  was blind to those touches).
- **SMT logic selection.** Logic was chosen from free
  variable sorts only; a cone-sliced query carrying BV
  literals but no BV free variable was emitted as
  QF_LIA and rejected by both engines (instant
  `Unknown`, PrimFifoPassthroughCL preservation).
  Logic is now scanned from every subterm sort.

## G3 — verdict

C4 is complete as ruled: per-design schedule invariance
is proven for 55/56 corpus specializations (the 56th
refuses at encode, pre-existing), with the theorem
stated exactly above. Pair commutativity plus the
adjacent-transposition composition argument gives the
all-extensions statement for each checked design; the
two-order miter alone would prove only one pair of
extensions and is kept as a cross-check.

Judgment calls, named:

- Arbitrary mid-tick leaf state (superset of reachable
  intermediate states) as the pair hypothesis, with the
  auto-invariant as the only strengthening. This is
  what makes composition sound without a reachability
  invariant per design; it can in principle refuse
  (SAT on unreachable state) where a reachable-state
  invariant would prove. No corpus component needed
  more.
- Legal + fault-free under both orders as hypotheses;
  readiness equality still checked, so legality
  differences on called inputs are divergences.
- Structural and cone-sliced discharge stages before
  the full miter; SAT is only ever reported from the
  full unsliced query.
- Encoder-level negative control, because no
  in-grammar order-dependent component could be
  constructed.

What the general theorem would still add: invariance
for all designs and parameterizations at once, i.e. a
proof about the elaborator's derivation (RAW + vis +
witness edges are always sufficient), rather than a
per-specialization SMT check. That is the
AnTT/Lean-priced item (10–25 pw at C3 repricing); C4
does not claim it. A design outside the corpus, or a
new parameterization, needs its own C4 check — which
is now one call (`check_schedule_invariance`) at
seconds-scale cost on corpus evidence.

Open items:

- FpDivSqrtCL remains encode-refused (data-dependent
  loop), so its schedule invariance is unchecked; it
  has no incomparable-pair claim either way.
- Sweep re-encodes per pair (59 s wall for 433 pairs);
  encoding caching is an optimization, not a soundness
  item.
- Caller-site identity assumes occurrence order within
  an action is stable across orders (program order is
  fixed); a mismatch refuses by name at miter build
  rather than proving a wrong pairing.

## Re-verification addendum (2026-12-24, bare-None + signed-overflow encoder fixes)

Census in the `docs/FORMAL_C1.md` addendum of the same
date: schedule DAGs are byte-identical on all 57
encodings under both fixes, but transition systems
changed on DecodeCL, ExecuteCL, TopPipelineCL, SerDivCL
(bare-None) and obligations on BypassQueueCL, TopCL,
ExecuteCL, TopPipelineCL, SerDivCL (signed-overflow),
so the corpus sweep was re-run in the formal suite.
All four bare-None components remain proven with the
same pair counts (DecodeCL 1 action/0 pairs, ExecuteCL
1/0, TopPipelineCL 4 actions/3 pairs proven,
SerDivCL 7 actions/19 pairs proven); BypassQueueCL and
TopCL remain proven. No C4 verdict changed; the
asterisks are retired.

## Corpus admission 4 addendum (2026-12-24)

Schedule invariance for the four admitted components
(specializations in the `docs/FORMAL_C1.md` addendum of
the same date; original 30 s/query/engine timeout, both
engines): **all four proven**, every incomparable pair
discharged structurally, preservation legs ~0.04 s
(z3) / 0.02 s (cvc5), reversed-extension cross-check
proven.

| component | actions | edges | pairs |
|---|---:|---:|---:|
| DownConverterCL | 3 | 2 | 1 |
| UnpackCL | 3 | 2 | 1 |
| SeqPlruCL | 4 | 0 | 6 |
| SetAssocLruCL | 6 | 0 | 15 |

Corpus verdict moves: **59 proven, 0 Unknown, 1 refused**
(`FpDivSqrtCL`, pre-existing encode refusal); total
incomparable pairs 433 -> 456. Original table and dated
addenda above stand unrewritten; their 56-entry counts
are as of their dates.

## Addendum 2026-12-24: Gearbox/PrimLfsr re-specialization

At the constructible corpus points, schedule invariance
re-proven pair-required: GearboxCL 6 pairs, PrimLfsrCL
3 pairs, preservation and reverse proven. Counts
unchanged (55/56 proven, FpDivSqrtCL refused).

## MultiplierCL re-discharge addendum (2026-12-24, slice-offset encoder fix)

Census in the `docs/FORMAL_C1.md` addendum of the same
date: schedule DAG byte-identical, MultiplierCL
transition system changed. Schedule invariance re-run
pair-required at the original 30 s cap: proven, 4
actions, 0 edges, 6 incomparable pairs, preservation
and reverse-order legs proven. Old->new: proven ->
proven, same pair count. No C4 verdict changed; the
asterisk is retired.

## FpDivSqrt bounded-unroll addendum (2026-12-24)

FpDivSqrtCL encodes (bounded-unroll loop-bound
obligation; C1 addendum of the same date). Schedule
invariance **proven** pair-required at the original
30 s/query/engine timeout: 5 actions, 6 edges, 4
incomparable pairs, preservation legs ~0.02-0.04 s,
reversed-extension cross-check proven. Corpus verdict
moves: **60 proven, 0 Unknown, 0 refused**; total
incomparable pairs 456 -> 460.

