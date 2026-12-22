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

Out of scope, named boundary: UVM (classes, sequences, phases,
factory, TLM), an SV front-end, DPI, testbench concurrency
(mailbox/semaphore/event/process), SV emission of assertions
(C3), and interface contracts/composition (C2). Assume
properties are consumed as generation constraints now;
`requires`-style contracts are consumed only if/when they land
through a gate merge. Solver-selection configuration (engine
set/paths, timeout, agreement policy) is owned by the formal
layer config work; this stream measures per-engine sampling
behaviour (G1 below) as data for that config and otherwise uses
the existing `RATCHET_FORMAL_Z3` / `RATCHET_FORMAL_CVC5`
environment paths (bitwuzla analogously
`RATCHET_FORMAL_BITWUZLA`, measurement only).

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
constraints.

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
| ArbiterCL | cvc5 | subprocess | PENDING-CVC5-ARB-SUB | | | |
| ArbiterCL | bitwuzla | incremental | PENDING-BITWUZLA-ARB | | | |
| ArbiterCL | bitwuzla | subprocess | PENDING-BITWUZLA-ARB-SUB | | | |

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

