# Formal layer CRG — constrained-random generation + functional coverage

Ratchet-native equivalents of the SystemVerilog verification
features that sit beside assertions (C1, `docs/FORMAL_C1.md`):
constrained-random generation (`rand`/`randc`/`constraint`/
`randomize()`) and functional coverage (covergroups,
coverpoints, bins, crosses, ignore/illegal bins), plus
cover-directed generation. Code: `crates/ratchet-formal/src/crg.rs`
(sampler, campaigns, transactions) and
`crates/ratchet-formal/src/coverage.rs` (covergroups); gates in
`crates/ratchet-formal/tests/crg.rs`.

Two coverage implementations exist by design and are not
unified: this formal layer (coverpoints over property leaves,
range/value/split bins, weights, N-point crosses, cover-directed
targets) and `ratchet-verify` coverage (generic predicate bins,
two-point crosses, merge across seeds, coverage-driven
generation). Shared vocabulary has aligned semantics in both
(2026-12-24): illegal before ignore, overlapping regular bins
refused by name (formal at registration over ranges; verify at
sample/classify time, predicate overlap being undecidable at
construction in general, duplicate labels/values at
registration).

Out of scope, named boundary: UVM (classes, sequences, phases,
factory, TLM), an SV front-end, DPI, testbench concurrency
(mailbox/semaphore/event/process), and SV emission of
assertions (C3). Assume properties are consumed as
generation constraints, and callee contract requires
predicates (C2, landed during the G5 gate) are consumed
per call site by Campaign::from_encoded. Solver-selection
configuration (engine set/paths, timeout, agreement
policy) is owned by the formal layer config work (Gate S,
consumed at G5); this stream measures per-engine sampling
behaviour (G1 below) as data for that config.

## Sampling algorithm

Draw a seeded random proposal for every `rand` variable
(uniform in domain, `dist`-weighted, or the next `randc`
permutation element), assert each proposal pin behind a boolean
indicator, and `check-sat-assuming` all indicators in one
incremental SMT-LIB solver session (tick semantics asserted
once as base assertions; per sample only concrete state,
inline/directed constraints, and pins are pushed). On UNSAT,
drop one assumption from the unsat core — proposal pins before
soft constraints, lower `solve_before` priority first, seeded
tie-break — and retry. Engines without usable unsat cores
(cvc5, bitwuzla at the measured versions) fall back to
priority-order dropping, at a measured solve-count cost.

Guarantees: every returned sample satisfies every hard
constraint (rand domains are hard bounds, not just proposal
ranges), re-checked before delivery by the concrete evaluator
(legality self-check); contradictory hard constraints are a
named UNSAT error listing the constraints in scope, never a
hang or crash; same seed + same constraints + same engine
replays a campaign bit-exact. Honest limit: SMT sampling is
not uniform over the legal space. The proposal is uniform /
`dist`-weighted, but pin-dropping under legality truncates it
exactly where constraints bind (measured bias in G1), and
`dist` fidelity is best-effort under hard constraints
(measured in G3), not a distribution guarantee.

Sampling uses one engine (z3 preferred) rather than the
two-solver agreement required for proof verdicts: legality of
each sample is proven by the concrete self-check, not by
solver agreement. Solver absence is a named error; tests gate
with the C1 skip-with-lines discipline
(`RATCHET_FORMAL_REQUIRE_SOLVERS=1` makes absence a failure).

## G1 latency/bias spike

1000 state-aware per-cycle samples per component/engine/mode,
release profile, corpus specializations (BypassQueueCL N=4,
StorageManager count projection DEPTH=4, ArbiterCL N=4).
Kill criterion: >~50 ms/sample incremental on corpus
constraints. The host was under heavy shared load during
the ArbiterCL cvc5/bitwuzla cells (load average >50), so
those absolute times are upper bounds; solves/sample and
the engine ordering are the durable data.

| Component | Engine | Mode | mean ms/sample | median | p95 | solves/sample |
|---|---|---|---:|---:|---:|---:|
| BypassQueueCL | z3 | incremental | 1.95 | 1.87 | 2.46 | 1.16 |
| BypassQueueCL | z3 | subprocess | 21.96 | 20.64 | 27.59 | 1.16 |
| BypassQueueCL | cvc5 | incremental | 40.88 | 31.35 | 89.19 | 1.24 |
| BypassQueueCL | cvc5 | subprocess | 60.23 | 59.04 | 118.80 | 1.24 |
| BypassQueueCL | bitwuzla | incremental | 11.40 | 10.36 | 27.54 | 1.32 |
| BypassQueueCL | bitwuzla | subprocess | 10.25 | 10.00 | 12.97 | 1.31 |
| StorageManagerProjection | z3 | incremental | 1.12 | 0.95 | 1.61 | 1.09 |
| StorageManagerProjection | z3 | subprocess | 21.15 | 20.79 | 25.81 | 1.09 |
| StorageManagerProjection | cvc5 | incremental | 3.16 | 2.75 | 6.49 | 1.22 |
| StorageManagerProjection | cvc5 | subprocess | 29.44 | 27.65 | 41.76 | 1.22 |
| StorageManagerProjection | bitwuzla | both | unsupported: QF_LIA refused by engine | | | |
| ArbiterCL | z3 | incremental | 5.56 | 5.33 | 7.03 | 2.45 |
| ArbiterCL | z3 | subprocess | 45.56 | 44.75 | 51.34 | 2.45 |
| ArbiterCL | cvc5 | incremental | 819.33 | 752.61 | 1799.88 | 9.37 |
| ArbiterCL | cvc5 | subprocess | 1079.44 | 1068.81 | 2023.06 | 9.37 |
| ArbiterCL | bitwuzla | incremental | 137.96 | 108.50 | 351.94 | 9.10 |
| ArbiterCL | bitwuzla | subprocess | 55.88 | 51.78 | 86.23 | 9.17 |

Sampled-value distributions (incremental, n=1000, proposal
rate 0.5 for control inputs): BypassQueueCL enq/deq/peek
0.475/0.474/0.457 (z3), 0.475/0.472/0.482 (cvc5),
0.467/0.464/0.481 (bitwuzla); payload frac<2^63
0.511/0.505/0.503. StorageManagerProjection issue means
alloc 0.95, push 0.93, pop 0.50, rel 0.50, clear 0.50,
reset 0.49 (z3; cvc5 within 0.01). ArbiterCL recv rates
0.346/0.153/0.033/0.003 by requester index (z3), send
readiness 0.48-0.53, payload frac<2^63 0.48-0.52.

Verdict: kill criterion **not fired** for the default engine
(z3 incremental is single-digit ms/sample on all three corpus
blocks). Per-engine data for the solver-config work: z3's
unsat cores are the mechanism that makes pin-dropping cheap
(~1.2–2.2 solves/sample); cvc5 and bitwuzla return empty
cores at the measured versions, so dropping degrades to
priority order (~7–9 solves/sample on ArbiterCL) and cvc5's
per-solve cost on the arbiter tick makes it two orders of
magnitude slower per sample. Bitwuzla speaks BV logics only:
QF_LIA (StorageManager projection) and mixed Int+BV queries
(batch-occupancy components) are refused by the engine, so it
cannot be the sole sampling engine for the corpus. Subprocess
per sample costs roughly an order of magnitude over the
incremental session on the small blocks; the session is the
design.

Bias reading: control-input rates sit near the 0.5 proposal
rate where legality rarely binds (BypassQueue enq/deq/peek,
StorageManager issue counts near their uniform means), and
truncate where it binds (ArbiterCL recv rates fall with
requester index as pending slots fill and downstream `send`
readiness gates acceptance — the legal space, not the solver,
is asymmetric). Payload words are near-uniform
(frac < 2^63 ≈ 0.5). This is the documented corner bias:
legal, seeded, and measured — not uniform.

## Feature ledger

| SV feature | Status |
|---|---|
| `rand` variables (bool, BV widths, Int count-like) | supported; domains are hard bounds |
| `constraint` blocks (comparisons, `inside`, implication `->`, boolean combinations over the Expr surface) | supported as named hard constraints |
| `randomize()` / `randomize() with {}` inline constraints | supported (`randomize` / `randomize_with`) |
| `randc` | supported: shuffled permutation cycling, no adjacent repeat across reshuffle; domain > 4096 refused by name; `randc`+`dist` refused (SV forbids) |
| `dist` (`:=` per-value, `:/` split) | best-effort, measured: G3 fractions 0.24/0.26/0.24/0.26 vs 0.25 targets unconstrained; hard constraints distort by pin-dropping |
| soft constraints | supported: honored when satisfiable, dropped lowest-weight-first only under conflict, after proposal pins |
| `solve a before b` | supported: pin-drop priority (G3: a mean 7.42 vs uniform 7.5, b adapts to 4.16 under a+b≤15); cycles/unknown vars refused by name |
| implication constraints | supported (`implies`, and assume-property overlap forms) |
| per-cycle state-aware generation from legality + assume properties | supported (`Campaign`); temporal assume refused by name here |
| transaction generation under temporal assume (bounded unroll, `always` bounded by depth) | supported (`randomize_transaction`); window ≥ depth refused by name |
| cover-directed generation (uncovered bins/crosses, window-0 cover properties) | supported (`run_cover_directed`, `step_cover_prop`); UNSAT target = unreachable this cycle, next target tried |
| covergroup / coverpoint / bins (range, value, split) | supported |
| `ignore_bins` | supported: precedence over regular bins, excluded from goal |
| `illegal_bins` | supported: hit is a named failure, negative-controlled; illegal takes precedence over ignore (value in both is illegal, never dropped) |
| crosses, ignore/illegal combinations | supported; totals = product − ignore − illegal |
| coverage collection + report (bins hit/total, weighted %, per-bin/per-combination counts, JSON export `ratchet.coverage/1`, UCIS 1.0 XML interchange export (functional subset, single `cgInstance` type data), runtime on/off default on) | supported (`CoverReport`, `export_json`, `export_ucis_xml`, merge tool `--format ucis`) |
| cover property collection (attempt true/false/undecided) | supported (`cover_prop_counts`) |
| seed reproducibility | supported, bit-exact per engine (tested) |
| legality self-check | supported: concrete evaluator on every sample + tick legality; planted-illegal negative control |
| signed `rand int` | refused by name in Int sort (nonnegative count-like domains only); spell signed rand as BV width + signed constraints |
| unbounded Int `rand` | refused by name (explicit domain, or bound inferred from `<= c` legality for TS inputs) |
| overlapping bins in one coverpoint | refused by name (deterministic cross attribution) |
| unbounded temporal assume / goto repetition | refused by name (inherited property surface) |
| UVM, SV front-end, DPI, TB concurrency (mailbox/semaphore/event) | out of scope, named boundary |
| SV assertion emission | C3, not built here |
| solver-selection config | consumed (Gate S): first configured available engine supporting the logic; per-engine G1 data above |
| contract requires (C2) | consumed: Campaign::from_encoded adds called-implies-requires per call site; assume/cover props from the encoding registered |

## Gate evidence

- **G1 spike** (`g1_latency_bias_spike`, count via
  `CRG_SPIKE_SAMPLES`): table above; kill criterion asserted
  for z3 incremental in-test.
- **G2 core sampler**: BypassQueueCL campaign differentially
  gated against the simulator (300 cycles, assume-constrained,
  acceptance/returns/state agree every cycle, zero obligation
  violations); same-seed campaign bit-exact, different seed
  diverges; contradictory hard and inline constraints are
  named UNSAT; planted illegal sample caught by the concrete
  self-check; solver absence is a named error.
- **G3 transaction + features**: temporal assume
  (`enq |=> deq`, `always` no enq+peek) over a 10-cycle
  bounded unroll, replay-checked; per-cycle temporal and
  over-deep windows refused by name; `randc` permutation
  blocks exact over 24 draws; `dist`/`soft`/`solve_before`
  measured above; `inside` + implication exercised.
- **G4 coverage + directed**: BypassQueueCL covergroup
  (count/enq/deq coverpoints, two crosses, 39 bins): plain
  random 25 cycles reached 18/39 (46.2%); cover-directed
  closed 39/39 in 56 cycles. Illegal bin and illegal cross
  combination hits are named failures (negative controls);
  ignore bins excluded from the goal; cover-property
  collection and directed cover-property hit demonstrated on
  the StorageManager projection.
- **G5 verdict**: this document; merge state recorded below.

A monitor-compilation bug found by G2 and fixed in
`prop.rs`: Bool property leaves compiled inverted for the
bare-leaf form (`leaf != 0`); C1 leaves were Int-sorted, so
discharge never exercised it. The concrete evaluator was
correct; the SMT monitor now matches it for all comparison
operators against 0/1.

## Judgment calls

- One-engine sampling with concrete legality proof per sample,
  instead of two-solver agreement (proof verdicts keep
  agreement; samples are self-checked).
- Proposal-pin dropping over random-objective / threshold
  sampling: keeps the proposal distribution visible and the
  distortion attributable to named legality constraints.
- Rand domains are hard bounds. A dropped pin never lets the
  solver leave the declared domain.
- Soft constraints outrank proposal pins (pins drop first);
  among softs, lowest weight drops first.
- `randc` values are consumed even if their pin is dropped
  under hard constraints (permutation state is not rewound).
- Per-cycle assume properties must be window-0; temporal
  assume is transaction mode. A per-cycle campaign can still
  paint itself into a state where a state-leaf assume is
  UNSAT — that surfaces as named UNSAT, and lookahead is the
  transaction mode's job.
- Campaigns expose inputs/outputs as property leaves alongside
  the encoder census (assume/cover over controllable and
  observable signals). Coverpoint bins over boundary-state
  leaves are directed only when reachable at the current
  boundary; driving state toward a bin is plain stepping or
  transaction lookahead.
- Int-sort rand domains are nonnegative and explicit
  (count-like state discipline from C1); TS Int inputs infer
  their bound from legality constraints or refuse by name.
- Zero new dependencies; no existing-crate changes outside
  `ratchet-formal` (the `prop.rs` Bool-leaf fix is inside it).

## Merge state

The formal-crg branch merged origin/main (RAM tranche + SV P4)
cleanly at the G5 gate, re-verified (workspace tests
510 passed / 0 failed in both debug and release profiles,
CRG gate tests 12/12 with solvers in both profiles, driver
check and fixtures green), merged the solver-selection
config landing, re-verified, and fast-forwarded main to
the branch tip. The solver-selection config (Gate S) landed on main
during the G5 gate and was merged in; CRG now consumes it:
sampling selects the first configured engine that is
available and capability-probed to support the needed
logic, with the per-engine G1 table above as the data
behind that choice. The measurement-only engine override
remains for per-engine spikes. Remaining SV gaps are the named boundary at the top
of this document (UVM, SV front-end, DPI, TB concurrency,
C2 contracts, C3 SV emission).

## Re-verification addendum (2026-12-22, encoder macro-scan fix)

Re-run under the fixed encoder (census in the
`docs/FORMAL_C1.md` addendum: every transition system,
property, and contract byte-identical; only
`TopPipelineCL`'s schedule DAG gained a vis edge, and
CRG campaigns do not consume the DAG). The full CRG
suite reproduces, including per-cycle legality
self-check, seed replay, transaction generation,
cover-directed closure 18/39 plain vs 39/39 directed,
and named refusals. No verdict changed; the macro-scan
asterisk on the CRG verdicts is retired.

## Re-verification addendum (2026-12-24, bare-None + signed-overflow encoder fixes)

Census in the `docs/FORMAL_C1.md` addendum of the same
date. No CRG campaign component is in the bare-None
affected set; BypassQueueCL (campaign/covergroup
component) is in the signed-overflow obligation set.
The full CRG suite reproduces under the fixed encoders,
including per-cycle legality self-check, seed replay,
and cover-directed closure 18/39 plain vs 39/39
directed. No verdict changed; the asterisks are retired.

## Corpus admission 4 addendum (2026-12-24)

Constrained-random campaigns over the four admitted
components at their corpus specializations
(`g6_admission4_campaigns`): DownConverterCL and
UnpackCL unconstrained, SeqPlruCL and SetAssocLruCL under
assume bounds on caller set indices (the documented
caller precondition; no contract requires exists to
consume, see the `docs/FORMAL_C2.md` addendum of the same
date). Every sampled cycle is legality-self-checked and
obligation-clean under those assumes. Measured mean
sample cost (40-cycle evidence run): DownConverterCL
17.2 ms/sample, UnpackCL 4.6 ms/sample, SeqPlruCL
1,113 ms/sample, SetAssocLruCL 4,255 ms/sample — the LRU
wrappers' helper-unroll step asserted in the solver
session dominates, so their suite campaigns run 10 cycles
(gearbox shapes 40). No CRG verdict changes; original
tables stand unrewritten.

## MultiplierCL re-discharge addendum (2026-12-24, slice-offset encoder fix)

Census in the `docs/FORMAL_C1.md` addendum of the same
date. MultiplierCL is not a CRG campaign/covergroup
component (0 properties, 0 covers in its encoding) and
no other encoding changed, so no CRG verdict is
touched. The asterisk is retired.
