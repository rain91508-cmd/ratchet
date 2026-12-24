# Formal Tier 3 — corpus instantiation ledger

2026-12-24. Corpus-wide Lean instantiation of the general
CL semantics, differentially gated. Companion to
`docs/FORMAL_TIER3_SEMANTICS.md` (step 2 core + hand
instantiations). No corpus verdict changes; nothing in
the SMT discharge path is altered.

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
  (57 files, 1,433,253 bytes; clean `lake build` of the corpus modules ~3 min parallel on the development host, CrcProcessorCL/MultiplierCL/SerDivCL the long poles). Generated files are byte-compared
  against regeneration in the formal suite
  (`tier3_corpus_generate_lean`; regen with
  `RATCHET_REGEN_CORPUS=1`).
- Hand steps where generated SSA does not compile in
  reasonable Lean time: `PseudoLruCL`/`TrueLruCL` at corpus
  WAYS=4 (encoder SSA 3,999/8,237 assigns from pure-helper
  unrolling over the 32-bit state container). Policy
  functions are the WAYS=4 specialization of the source
  helpers, gated by the same corpus trace.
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
  Measured: 7,040 cycles, 220 resets, 55 components
  agree; mutation control rejects naming
  `BypassQueueCL cycle 0 field data[0]`. Simulator
  representatives: 8 components x 1,600 cycles agree.

## Classification (honest legs)

- **gated**: simulator = encoder asserted (hand
  instantiation harness, representative harness in
  `tier3_corpus_simulator_representatives`, or existing
  c1/c2 simulator differential) and Lean = encoder on the
  corpus trace. Observable acceptance/returns on the
  simulator leg; full boundary state on Lean/encoder legs.
- **abstracted-gated**: generated (or hand LRU)
  instantiation, Lean = encoder on the corpus trace; no
  simulator leg in this landing. The instantiation is
  encoder-derived, so this leg gates translation, not
  encoder-vs-simulator agreement. Named limitation, not
  hidden: closing it is per-component simulator harness
  work, separable by shape class.
- **refused-named**: no instantiation, reason named.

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
CRC/LFSR, gearbox/pack/up-converter, multiplier/serial
divider, replacement policies.

## Ledger (56 = 17 gated + 38 abstracted-gated + 1 refused)

| Component | Class | Evidence |
|---|---|---|
| BypassQueueCL | gated | hand instantiation (spike), sim = encoder = Lean; corpus trace 128 cycles Lean = encoder |
| PipeQueueCL | gated | queue variant, simulator representative harness; corpus trace 128 cycles Lean = encoder |
| NormalQueueCL | gated | queue variant, simulator representative harness; corpus trace 128 cycles Lean = encoder |
| IncrStage | gated | caller-env stage, existing c1 simulator differential; corpus trace 128 cycles Lean = encoder |
| DelayPipeDeqCL | gated | family delay pipe, existing c1 simulator differential; corpus trace 128 cycles Lean = encoder |
| DelayPipeDeq0CL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| DelayPipeSendCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| DelayPipeSend0CL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| ArbiterCL | gated | hand instantiation (family), sim = encoder = Lean (fixed-priority; RR sim = Lean); corpus trace 128 cycles Lean = encoder |
| SinkCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| SourceCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| TopCL | gated | hand instantiation (hierarchy), sim = encoder = Lean (base0/limit16; other sim = Lean); corpus trace 128 cycles Lean = encoder |
| SpillRegisterCL | gated | elastic skid, simulator representative harness; corpus trace 128 cycles Lean = encoder |
| StreamRegisterCL | gated | elastic pipe-vis slot, simulator representative harness; corpus trace 128 cycles Lean = encoder |
| FallThroughRegisterCL | gated | elastic bypass-vis slot, simulator representative harness; corpus trace 128 cycles Lean = encoder |
| PipeValidCL | gated | elastic pipe-vis slot, simulator representative harness; corpus trace 128 cycles Lean = encoder |
| PipeReadyCL | gated | elastic bypass-vis slot, simulator representative harness; corpus trace 128 cycles Lean = encoder |
| BufferValidReadyCL | gated | hierarchy composition, existing c2 simulator differential; corpus trace 128 cycles Lean = encoder |
| DelayCL | gated | slot family chain, simulator representative harness; corpus trace 128 cycles Lean = encoder |
| DeltaCounterCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| CounterCL | gated | Bits/struct/helper counter, existing c1 simulator differential; corpus trace 128 cycles Lean = encoder |
| WrapCounterCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| CrcProcessorCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| CcFifoCL | gated | hand instantiation (batch), sim = encoder = Lean; corpus trace 128 cycles Lean = encoder |
| CcFifoFallThroughCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| CcStreamFifoCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| CcStreamFifoFallThroughCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| PrimFifoSyncCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| PrimFifoPassthroughCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| GearboxCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| PackCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| UpConverterCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| PrimLfsrCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| ChiselArbiterCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| ChiselRrArbiterCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| ChiselLockingArbiterCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| ChiselLockingRrArbiterCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| ChiselLockUntilReleaseRrArbiterCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| CcStreamArbiterCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| PrimArbiterFixedCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| PacketArbiterCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| PacketDispatcherCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| PacketFifoCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| FetchCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| DecodeCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| ExecuteCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| RetireSinkCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| TopPipelineCL | gated | deeper hierarchy pipeline, existing c2 simulator differential (demo program); corpus trace 128 cycles Lean = encoder |
| PseudoLruCL | abstracted-gated | hand WAYS=4 policy step (encoder SSA 4k/8k assigns does not compile in Lean time); corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| TrueLruCL | abstracted-gated | hand WAYS=4 policy step (encoder SSA 4k/8k assigns does not compile in Lean time); corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| ReorderQueueCamCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| SyncFifoCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| SyncFifoBufferedCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| MultiplierCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| SerDivCL | abstracted-gated | generated instantiation; corpus trace 128 cycles Lean = encoder; no simulator leg in this landing |
| FpDivSqrtCL | refused-named | encoder refusal: data-dependent while loop unroll bound (float exclusion) |

## Exclusions and limits (named)

- Payload arithmetic/widths are exact BV/Int in generated
  steps (not the Nat abstraction of hand instantiations);
  float and blackbox remain excluded: FpDivSqrtCL refuses
  at encode (data-dependent normalization loop) and is
  refused-named above.
- Reset tick, probe force/release, latency units,
  elaboration re-derivation: as step 2, not modeled;
  summaries/DAG are inputs.
- Leaf census classification is by encoder leaf naming
  (`.valid`/`.consumed` pending slot, `.len`/`.entry`
  batch, `_next` next, ghost exact), not re-derived from
  source field attributes.
- Simulator leg missing for abstracted-gated components
  (above). Obligation flags are compared, not discharged;
  verdict tables unchanged.
