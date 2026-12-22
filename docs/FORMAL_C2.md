# Formal layer C2 — interface contracts, composition, hierarchy

C2 builds on C1 (`docs/FORMAL_C1.md`, ledger
`docs/FORMAL_C1_LEDGER.md`): callee contracts
(`#[requires]`/`#[ensures]`), assume/guarantee composition at
caller sites, hierarchy encoding for the three wiring tops
C1 refused by name, and retirement (or precise re-naming)
of the C1 seams: caller-field environment inputs,
subcomponent handles, and the StorageManager count
projection. Shape ledger updates land in
`docs/FORMAL_C1_LEDGER.md`; this file is the verdict report,
extended gate by gate.

Standing discipline unchanged: SMT-LIB subprocesses,
two-solver agreement on final verdicts (definite
disagreement is a hard failure), SVA-style surface primary,
zero new external dependencies, Int-sorted count-like state,
unsupported forms refuse by name, differential gate before
proof at every layer, negative controls per discharge
class, solver-absent = explicit skip-with-lines
(`RATCHET_FORMAL_REQUIRE_SOLVERS=1` makes absence failure).

## Gate S — solver-selection configuration

Public API in `ratchet-formal::solver` (re-exported at the
crate root): `SolverConfig { engines, timeout, policy }`,
`EngineKind::{Z3, Cvc5, Bitwuzla}`, `EngineConfig`,
`AgreementPolicy::{PairRequired, SingleEngine}`,
`QueryNeeds`, `EngineCapabilities`.

- Default is exactly the C1 discipline: z3 + cvc5,
  pair-required, 120 s per-query timeout. No verdict-policy
  change unless the user configures it.
- Selection: `RATCHET_FORMAL_SOLVERS=z3,cvc5` (comma list)
  or the programmatic builder. Program paths:
  `RATCHET_FORMAL_Z3` / `RATCHET_FORMAL_CVC5` /
  `RATCHET_FORMAL_BITWUZLA` remain path overrides; setting a
  path alone never changes selection (existing invocations,
  including ones that set `RATCHET_FORMAL_BITWUZLA`, keep
  the pair). Timeout: `RATCHET_FORMAL_SOLVER_TIMEOUT_SECS`.
  Agreement: `RATCHET_FORMAL_AGREEMENT=pair|single`.
  Malformed selection (unknown engine, duplicate, empty,
  one engine without explicit `single`, `single` with two
  engines, non-numeric timeout) refuses by name — never a
  silent fallback or silent weakening to single-engine.
- Capability gate: each configured engine is probed at
  startup (`SolverConfig::validate`) and before discharge
  (`SolverConfig::check`) on representative SAT + UNSAT
  queries per needed logic (QF_BV, QF_LIA, mixed
  QF_AUFBVLIA), emitted through the same SMT-LIB path as
  real queries. A present-but-incapable engine is a named
  error before discharge, never an `Unknown` mid-proof.
  Probe results are cached per engine program per process.
  Absent engines keep the skip discipline (`Unknown`
  result + SKIP lines; required-solvers mode fails).
- Bitwuzla (0.9.1, `--produce-models`): **supported for
  BV-only query sets**. Representative verdict set passes
  (BV SAT + UNSAT, agreeing with z3 in a bitwuzla+z3 pair).
  It refuses QF_LIA and the mixed logic
  (`unsupported logic 'QF_LIA'`), so it is
  **named-unsupported for Int-sorted discharge**: pairing
  it for a query with Int-sorted count state is a named
  configuration error from the capability gate. Usable
  configurations: single-engine BV, or BV pair with
  z3/cvc5. Int-sorted discharge stays z3/cvc5.
- Legacy entry points (`check_both`, `solver_gate`,
  `solvers_available`) are the env-read config; under an
  explicitly configured single engine, `check_both`'s
  second result is `Unknown` naming the single-engine
  policy, so a single-engine verdict cannot be mistaken
  for a pair verdict.
- Tests: `crates/ratchet-formal/tests/solver_config.rs`
  (6 tests: default pair, path-override compatibility,
  selection/policy parsing, malformed-config refusals,
  pair + single verdicts, bitwuzla BV verdicts + QF_LIA
  capability refusal by name).
