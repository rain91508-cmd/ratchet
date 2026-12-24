# Formal Tier 3 — corpus instantiation ledger

2026-12-24. Corpus-wide Lean instantiation of the general
CL semantics, differentially gated. Companion to
`docs/FORMAL_TIER3_SEMANTICS.md` (step 2 core + hand
instantiations). No corpus verdict changes; nothing in
the SMT discharge path is altered. Extended the same day
by corpus admission 4 (DownConverterCL, UnpackCL,
SeqPlruCL, SetAssocLruCL; specializations in
`docs/FORMAL_C1.md`): the ledger below is the extended
60-entry ledger, counts updated in place with the
admission named wherever they moved.

## What was built

- Generator `crates/ratchet-formal/src/lean_corpus.rs`:
  encoder transition system -> Lean module per component
  under `formal-lean/RatchetFormalLean/Corpus/`, over the
  general semantics census/schedule types: boundary leaf
  census (`Cl.Leaf`, classified by encoder leaf naming,
  ghost leaves exact), method summaries (`Cl.Summary`
  from encoder pre/post snapshots), schedule
  actions/edges/order (derived DAG inputs), and the tick
  step as chunked SSA functions mirroring encoder
  `Expr::eval` semantics exactly (Bool / BV width / Int
  sort, SMT div/rem totalization, extract/concat/sext).
  Program-level + per-chunk common-subexpression
  extraction keeps generated Lean compile time bounded
  (60 files, 1,485,440 bytes after admission 4 and the same-day MultiplierCL encoder fix and Gearbox/PrimLfsr re-specialization; clean `lake build` of the corpus modules ~3 min parallel on the development host, CrcProcessorCL/MultiplierCL/SerDivCL the long poles). Generated files are byte-compared
  against regeneration in the formal suite
  (`tier3_corpus_generate_lean`; regen with
  `RATCHET_REGEN_CORPUS=1`).
- Hand steps where generated SSA does not compile in
  reasonable Lean time: `PseudoLruCL`/`TrueLruCL` at corpus
  WAYS=4 (encoder SSA 3,999/8,237 assigns from pure-helper
  unrolling over the 32-bit state container), and since
  admission 4 the set-indexed wrappers `SeqPlruCL`
  (SETS=4/WAYS=4, SSA 6,530) and `SetAssocLruCL`
  (SETS=2/WAYS=4/PLRU=false/LANES=3, SSA 16,850). Policy
  functions are the WAYS=4 specialization of the source
  helpers, gated by the same corpus trace, obligation
  flags included (assert = out-of-range caller set index,
  oob/slot-lifecycle as probed from the encoder; boundary
  consumed is always 0 from init). DownConverterCL and
  UnpackCL use generated steps (SSA 68/42).
- Differential gate: Rust harness
  `crates/ratchet-formal/tests/tier3_corpus.rs` drives
  legal random stimulus (called/ok coin flips, small
  args, illegal ticks retried with external calls zeroed)
  through the encoder, 4 trials x 32 cycles per encoded
  component, writing `formal-lean/traces/corpus.txt`.
  Lean leg `formal-lean/CorpusDifferential.lean` replays
  it through every instantiation comparing next boundary
  state, outputs, obligation flags, and legality every
  cycle; mismatch exits nonzero naming component, cycle,
  and field. Mutation control flips the first expected
  next-state field and requires rejection naming it.
  `formal-lean/check.sh` and the CI lean job run both.
  Measured after admission 4: 7,552 cycles, 236 resets,
  59 components agree; mutation control rejects naming
  `BypassQueueCL cycle 0 field data[0]`. Simulator
  representatives: 10 components x 1,600 cycles plus
  SeqPlruCL/SetAssocLruCL x 320 cycles agree (the
  admission-4 four included, acceptance/returns and named
  state leaves asserted per cycle; wrapper cycle count is
  lower because their 6.5k/16.9k-assign encoder steps make
  1,600 concrete evals disproportionate in debug).

## Classification (honest legs)

- **gated**: simulator = encoder asserted (hand
  instantiation harness, representative harness in
  `tier3_corpus_simulator_representatives`, or existing
  c1/c2 simulator differential) and Lean = encoder on the
  corpus trace. Observable acceptance/returns on the
  simulator leg; full boundary state on Lean/encoder legs.
- **abstracted-gated**: (retired 2026-12-24, simleg
  closure below) generated instantiation, Lean = encoder,
  no simulator leg. No component remains in this class.
Shape-class coverage first, per ruling: multi-slot
pending queues (Pipe/Normal/Bypass), single-slot elastic
bypass/pipe visibility (Stream/FallThrough/PipeValid/
PipeReady/Spill/BufferValidReady), slot family (Delay,
DelayPipe, Arbiter recv family, PacketDispatcher deq/peek
families, Chisel arbiter families), batch variants
(CcFifo family, PrimFifo, SyncFifo), deeper hierarchy
(Top, TopPipeline, BufferValidReady), enum/struct payloads
(PacketArbiter/Dispatcher/Fifo PacketBeat leaves,
Execute/Decode pipeline beats, ReorderQueueCam), counters,
CRC/LFSR, gearbox/pack/up-converter/down-converter/unpack,
multiplier/serial divider, replacement policies
(single-set and set-indexed).

## Ledger (60 = 59 gated + 1 refused-named)

| Component | Class | Evidence |
|---|---|---|
| BypassQueueCL | gated | hand instantiation (spike), sim = encoder = Lean; corpus trace 128 cycles Lean = encoder |
| PipeQueueCL | gated | queue variant, simulator representative harness; corpus trace 128 cycles Lean = encoder |
| NormalQueueCL | gated | queue variant, simulator representative harness; corpus trace 128 cycles Lean = encoder |
| IncrStage | gated | caller-env stage, existing c1 simulator differential; corpus trace 128 cycles Lean = encoder |
| DelayPipeDeqCL | gated | family delay pipe, existing c1 simulator differential; corpus trace 128 cycles Lean = encoder |
| DelayPipeDeq0CL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| DelayPipeSendCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| DelayPipeSend0CL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| ArbiterCL | gated | hand instantiation (family), sim = encoder = Lean (fixed-priority; RR sim = Lean); corpus trace 128 cycles Lean = encoder |
| SinkCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| SourceCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| TopCL | gated | hand instantiation (hierarchy), sim = encoder = Lean (base0/limit16; other sim = Lean); corpus trace 128 cycles Lean = encoder |
| SpillRegisterCL | gated | elastic skid, simulator representative harness; corpus trace 128 cycles Lean = encoder |
| StreamRegisterCL | gated | elastic pipe-vis slot, simulator representative harness; corpus trace 128 cycles Lean = encoder |
| FallThroughRegisterCL | gated | elastic bypass-vis slot, simulator representative harness; corpus trace 128 cycles Lean = encoder |
| PipeValidCL | gated | elastic pipe-vis slot, simulator representative harness; corpus trace 128 cycles Lean = encoder |
| PipeReadyCL | gated | elastic bypass-vis slot, simulator representative harness; corpus trace 128 cycles Lean = encoder |
| BufferValidReadyCL | gated | hierarchy composition, existing c2 simulator differential; corpus trace 128 cycles Lean = encoder |
| DelayCL | gated | slot family chain, simulator representative harness; corpus trace 128 cycles Lean = encoder |
| DeltaCounterCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| CounterCL | gated | Bits/struct/helper counter, existing c1 simulator differential; corpus trace 128 cycles Lean = encoder |
| WrapCounterCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| CrcProcessorCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| CcFifoCL | gated | hand instantiation (batch), sim = encoder = Lean; corpus trace 128 cycles Lean = encoder |
| CcFifoFallThroughCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| CcStreamFifoCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| CcStreamFifoFallThroughCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| PrimFifoSyncCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| PrimFifoPassthroughCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| GearboxCL | gated | re-specialized LCM=32 = gearbox_lcm(8,16) (2026-12-24); simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| PackCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| UpConverterCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| DownConverterCL | gated | generated instantiation, simulator representative harness; corpus trace 128 cycles Lean = encoder |
| UnpackCL | gated | generated instantiation, simulator representative harness; corpus trace 128 cycles Lean = encoder |
| PrimLfsrCL | gated | re-specialized seed=1, coeffs=table_coeffs::<8>()=0xb8, identity perm (2026-12-24); simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| ChiselArbiterCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| ChiselRrArbiterCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| ChiselLockingArbiterCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| ChiselLockingRrArbiterCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| ChiselLockUntilReleaseRrArbiterCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| CcStreamArbiterCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| PrimArbiterFixedCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| PacketArbiterCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| PacketDispatcherCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| PacketFifoCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| FetchCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| DecodeCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| ExecuteCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder (Div stimulus excluded: simulator divides by register that may be zero; latency path exercised via latency field) |
| RetireSinkCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| TopPipelineCL | gated | deeper hierarchy pipeline, existing c2 simulator differential (demo program); corpus trace 128 cycles Lean = encoder |
| PseudoLruCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| TrueLruCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| SeqPlruCL | gated | hand WAYS=4 policy step (encoder SSA 6,530 assigns does not compile in Lean time), simulator representative harness; corpus trace 128 cycles Lean = encoder |
| SetAssocLruCL | gated | hand WAYS=4 policy step (encoder SSA 16,850 assigns does not compile in Lean time), simulator representative harness; corpus trace 128 cycles Lean = encoder |
| ReorderQueueCamCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| SyncFifoCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| SyncFifoBufferedCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| MultiplierCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder (found encoder slice-offset defect, below) |
| SerDivCL | gated | simulator harness (tier3_corpus_simleg) 1600 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder |
| FpDivSqrtCL | gated | simulator harness (tier3_corpus_simleg) 800 cycles simulator = encoder; corpus trace 128 cycles Lean = encoder (bounded-unroll loop-bound obligation, below) |

## Exclusions and limits (named)

- Payload arithmetic/widths are exact BV/Int in generated
  steps (not the Nat abstraction of hand instantiations);
  blackbox remains excluded. Float datapath at the corpus
  point is Bits-typed integer recurrence and encodes
  since the bounded-unroll loop-bound obligation
  (FpDivSqrtCL gated above; addendum below).
- Reset tick, probe force/release, latency units,
  elaboration re-derivation: as step 2, not modeled;
  summaries/DAG are inputs.
- Leaf census classification is by encoder leaf naming
  (`.valid`/`.consumed` pending slot, `.len`/`.entry`
  batch, `_next` next, ghost exact), not re-derived from
  source field attributes.
- Simulator leg: closed for 36 of the 38 formerly
  abstracted-gated components (below); GearboxCL and
  PrimLfsrCL refused-named at their corpus parameter
  points. Obligation flags are compared, not discharged;
  verdict tables unchanged except MultiplierCL encoding
  (below).

## Simulator-leg closure (2026-12-24)

Harnesses in crates/ratchet-formal/tests/tier3_corpus_simleg.rs,
by shape tranche: enq/deq/peek queues (u64 and Bits, with
flush/clr and query callees), downstream-send (delay pipes,
source), sink, step-struct counters/CRC, arbiter family
(recv[0..3] + downstream sink + chosen/out queries), packet
arbiter/dispatcher/fifo, pack/up-converter, replacement
LRU + reorder CAM, M-unit multiplier/serial divider,
pipeline fetch/decode/execute/retire (upstream source and
downstream sink components; Execute Div stimulus excluded,
named in the ledger row). Each harness drives the
simulator at the corpus specialization with legal random
stimulus (25 trials x 32 cycles; SerDiv 25 x 64), records
accepted calls, arguments, returns, and downstream
acceptance, and asserts encoder legality plus observable
return agreement every cycle. Mutation control flips a
recorded output and requires rejection naming component
and field. Ledger reconciliation is asserted in the suite
(56 = 53 gated + 3 refused-named, 0 abstracted-gated;
corpus admission 4 the same day extends it to
60 = 59 gated + 1 refused-named after the same-day
Gearbox/PrimLfsr re-specialization, the four admitted
components gated by simulator representative harness).

Encoder defect found and fixed: Bits slice offset
evaluation used literal-only constant extraction with a
silent default of 0, so slice::<W>(W - 1) in the
carry-less multiplier helper encoded as slice [W-1:0]
instead of [2W-2:W-1]; MultiplierCL result diverged from
the simulator on Clmulh. The encoder now folds
const-generic arithmetic offsets and refuses by name when
the offset is not a compile-time constant or out of
range. Encoding-diff census over all 56 corpus entries +
StorageManager fixture: only MultiplierCL changes
(obligations, invariant, contracts, methods, schedule DAG
unchanged); its Lean corpus module and corpus trace were
regenerated. Prior MultiplierCL verdicts were over the
weaker (wrong-slice) encoding; re-discharge is separable
and not claimed here.

Corpus parameter-point findings (refused-named above):
GearboxCL corpus LCM=16 and PrimLfsrCL corpus
seed/coeffs zero are outside the components'
construct-asserted parameter space, so no simulator leg
exists at those points; encoder/Lean verdicts there are
about parameter points the simulator refuses. Closing
requires corpus re-specialization (Gearbox LCM=32;
PrimLfsr legal seed/coeffs/perm) plus re-encode, Lean
regeneration, and verdict re-run, separable from this
closure.

## Re-specialization addendum (2026-12-24)

GearboxCL and PrimLfsrCL corpus points moved to
constructible specializations preserving shape coverage
(same widths/families): GearboxCL<8, 16, LCM=32, false>
(LCM = gearbox_lcm(8, 16)); PrimLfsrCL<8, false, 4, 4,
false> with seed=1, coeffs=table_coeffs::<8>()=0xb8,
identity perm, nonlinear_out=false (upstream construct
defaults). Corpus config, Lean corpus modules
(GearboxCL.lean, PrimLfsrCL.lean only) and corpus trace
regenerated; encoding-diff scope is exactly these two
components. Simulator harnesses: 800 cycles each
simulator = encoder, plus 128-cycle corpus trace
Lean = encoder, so both are simulator = encoder = Lean.
Ledger now 56 = 55 gated + 1 refused-named (FpDivSqrtCL)
before corpus admission 4; with admission 4 merged the
ledger above is 60 = 59 gated + 1 refused-named;
the refused-named rows and counts in the simulator-leg
closure section above are superseded by this addendum.

Verdict re-run at the new points (pair-required,
original timeouts; neither component carries
requires/ensures contracts, so C2 has no rows for them):
C1 safety under auto-invariant SAT both engines for both
(base/step UNSAT both); BMC-6 PrimLfsrCL UNSAT both
engines (bmc-clean), GearboxCL z3 UNSAT / cvc5 Unknown
at 20 s under parallel load (tabled Unknown, as its
prior load-sensitive allowlist entry). C4 schedule
invariance proven both (GearboxCL 6 pairs, PrimLfsrCL
3 pairs). C3 refinement (prove depth 4, 60 s/engine; BMC-6):
PrimLfsrCL PASS both engines + BMC PASS; GearboxCL
Unknown all legs at 60 s under parallel load (its prior
C3 verdict was likewise Unknown). No FAIL anywhere.

## MultiplierCL re-discharge (2026-12-24)

The separable MultiplierCL verdict re-discharge noted
above is done: census confirms only its transition
system changed under the slice-offset fix, and its
C1/C3/C4 verdicts re-ran pair-required at original
timeouts with no verdict change (C2/CRG carry no
MultiplierCL verdict). See the 2026-12-24 addenda in
docs/FORMAL_C1.md, FORMAL_C2.md, FORMAL_C3.md,
FORMAL_C4.md, and FORMAL_CRG.md.

## FpDivSqrt bounded-unroll addendum (2026-12-24)

FpDivSqrtCL encodes via bounded unroll of the
data-dependent normalization loop with a named
loop-bound fault-on-exceed obligation (proven inductive
pair-required; C1 addendum of the same date). Lean
module generated (62 corpus files), corpus trace
7,680 cycles over 60 components, simulator harness
800 cycles at W=8/EXP=4/MAN=3: simulator = encoder =
Lean. Ledger: **60 = 60 gated + 0 refused-named**,
0 abstracted-gated. FetchCL/TopPipelineCL Lean modules
regenerated under the struct-literal width coercion
(value-identical). The refused-named rows and counts in
the sections above are superseded by this addendum.


## Per-action bodies addendum (2026-12-24)

Every corpus module now also carries per-action bodies:
COMMIT body plus ONCE bodies in DAG index order over the
extended state+input+output census, backward-sliced from
encoder per-action SSA program records (hand bodies for
the four LRU components, decomposing their hand steps).
Derived summaries replace the former snapshot summaries.
Summary soundness is generic by construction
(projection-input bodies), edge completeness over derived
summaries is decidably checked per module, and every
component carries a hypothesis-free
`<Comp>_schedule_invariant` theorem in the axiom gate:
**60/60 hypothesis-free, 0 tabled, 0 cross-action SSA
temps.** Corpus replay executes the body composition on
every trace cycle and compares next state/outputs, in
addition to the whole-tick step comparison; generated
files remain byte-compared against regeneration. Ledger
unchanged: **60 = 60 gated + 0 refused-named.** Detail in
`docs/FORMAL_TIER3_ELAB.md` (corpus per-action bodies
addendum).
