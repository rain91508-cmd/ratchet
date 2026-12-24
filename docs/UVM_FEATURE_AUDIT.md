# UVM feature audit — ratchet-verify vs IEEE 1800.2 / UVM 1.2

Date: 2026-12-22. Scope: feature presence, not API compatibility
(grill G1–G6: UVM-inspired layer, typed Rust, no literal port).
Status: **done** / **partial** / **missing** / **never** (deliberate).

## Done

- Phases: build (top-down), connect/extract/check/report
  (bottom-up), all 12 runtime sub-phases with per-phase
  objections and phase jump (forward/backward, jump cap;
  `run` is Main, re-entered after a jump).
- Objections: RAII guards, drain, timeout, named deadlock
  report, objection trace.
- Reporting: severities, verbosity, catcher
  (suppress/downgrade/upgrade), report header with seed+knobs.
- Configuration: typed builders, dyn variation slots, named
  scoped knobs, CLI `--knob`.
- TLM1: analysis port broadcast, bounded/unbounded FIFO,
  blocking transport, sequencer/seq-item-port with responses.
- Sequences: priority arbitration, grab/lock, reactive
  sequences, sequence library (items/gen/repeat/choice),
  virtual sequences as pattern, sub-sequence fork.
- Agents: active/passive, ready/valid driver helper, tap
  monitor helper; monitor taps on any bound interface (core).
- Scoreboards: in-order, tagged out-of-order, latency stats,
  callbacks; predictor seam; transaction log + golden check.
- Stimulus: seeded RNG streams, dist/randc, generator
  combinators, declarative constrained random via
  ratchet-formal CRG (hard/soft/dist/randc/solve-before,
  randomize-with, named UNSAT, seed replay).
- Coverage: coverpoints (value/predicate/ignore/illegal
  bins), crosses, merge with shape check, coverage-driven
  generation. Two implementations by design (verify generic
  predicate coverage vs formal leaf coverage with
  weights/split/N-cross/directed targets), shared semantics
  aligned 2026-12-24: illegal before ignore, overlapping bins
  refused by name in both.
- Temporal: always / eventually-within / implies-within
  observers, heartbeat watchdog, event, barrier.
- RAL: fields (RW/RO/WO/W1C/RC, no-check), desired/mirrored,
  block tree with dotted paths, adapter slot, tap-fed
  predictor with write callbacks, backdoor peek/poke,
  reset/mirror/bit-bash/update sequences, randomize-desired.
- Regression: multi-seed runner, traced runs (FST artifact).
- Example ports: codec, ubus, vertical_reuse, TinyALU_reg,
  OpenTitan UART subset; ubus and UART also have CRG-stimulus
  variants (`run_ubus_example_crg`, `run_uart_example_crg`).

## Partial

- **Phase domains/sync**: one global phase schedule; no
  per-component domains or phase synchronization.
- **Reporting**: no per-id/per-component verbosity, quit
  count, report file handles/server, `uvm_report_*` actions.
- **Sequences**: arbitration is priority+FIFO only (no
  weighted/random/custom); no pre/post-body hooks, sequence
  kill/reset mid-item, response-queue depth, get_response
  timeout, item recording.
- **Coverage**: no transition bins, wildcard bins, binsof
  cross filtering, per-instance options, coverage DB files.
- **Randomization**: CRG is a generator slot, not rand-object
  hierarchy; no constraint inheritance/override, no
  CRG-driven RAL field randomization, cover-directed
  campaigns not wired into sequences.
- **RAL**: access set is RW/RO/WO/W1C/RC only (no W1S/W0C/
  W0S/WSRC/WCRS/set-on-read variants); no field-level
  frontdoor write sequence; byte enables exist in predictor
  but not in built-in sequences; no RAL coverage.
- **Components**: no env/test distinction, printer/comparer/
  packer/recorder, transaction streams, plusarg processor
  beyond knobs, end-of-test configuration.
- **Assertions**: temporal observers are a subset; no SVA
  sequence/property language, no clocking blocks.

## Missing

- **Factory**: type/instance overrides, factory registration
  (deliberate per G2, revisit only with concrete reuse case).
- **config_db / resource_db**: wildcard path config, default
  sequence selection (deliberate per G2; scoped knobs cover
  the common case).
- **TLM2**: sockets, generic payload, b/nb_transport,
  phase callbacks, DMI, debug transport.
- **RAL memories**: `uvm_mem`, mem sequences (walk/access),
  regfiles, multiple address maps per block, shared/
  exclusive access, HDL backdoor paths, burst access.
- **Field automation**: `uvm_field_*` copy/compare/print/
  pack/record (Rust derive/Debug/PartialEq instead).
- **DPI / HDL backdoor**, multi-clock, 4-state, global root
  singleton: never (spec §13).

## Recommended order if continuing

2. RAL memories + mem sequences; full access-policy set.
3. Transition/wildcard coverage bins.
4. Weighted sequence arbitration; sequence kill.
5. CRG-driven RAL randomization + cover-directed campaigns.
