# Executor, phases, objections, knobs, reporting

Source of truth: `crates/ratchet-verify/src/executor.rs`,
`docs/RATCHET_VERIFY_MVP.md` §3–§4.

## Executor model (G1)

- Async tasks on a tick executor; cooperative, single-threaded, no threads.
- **Interface tasks** (`ctx.spawn_interface(name, ext, fut)`): polled only
  inside that external interface's `tick_parts` closure, at its derived
  schedule position. `rdy()`/`call()`/`try_call()` keep same-cycle
  semantics; a driver can branch on the return value in the same cycle.
- **Free tasks** (`ctx.spawn(name, fut)`): polled between ticks, in spawn
  order, until quiescent (a full pass with no completion/spawn/progress).
  Reverse-spawn-order unblocking chains resolve between ticks.
- Awaits: `ctx.next_cycle()`, `ctx.wait_cycles(n)`, labeled waits
  (`ctx.labeled("why", fut)` — the label appears in deadlock reports),
  FIFO get/put, sequencer get/response, tap recv, event/barrier.
- Already-satisfied awaits complete immediately; otherwise a
  sequence→driver handoff generally takes effect next tick. That latency
  is defined semantics, not a bug.
- Task panics are caught and reported as errors naming task/cycle; DUT
  panics during tick are reported as DUT faults at the cycle. Neither
  unwinds through `Sim::tick`.
- Live tasks at end of test are cancelled (futures dropped) and named in
  an info line. Drivers/monitors are expected to still be live.

## Components and phases

`Component` trait, all methods default no-op:

- `build(ctx, children)` — top-down; register children with
  `children.add(name, comp)`. Child ctx path is `parent.name`.
- `connect(ctx)` — bottom-up.
- Runtime phases — 12 UVM sub-phases in order: pre_reset, reset,
  post_reset, pre_configure, configure, post_configure, pre_main, main,
  post_main, pre_shutdown, shutdown, post_shutdown.
  `runtime_phase(ctx, phase)` handles all except Main; `run(ctx)` **is**
  Main (existing envs that only implement `run` work unchanged).
  Entry order is parent then children (spawn order = registration order).
- `extract` / `check` / `report` — bottom-up. Scoreboard `check` and
  coverage report lines belong in `check`.

No phase domains/sync: one global schedule (audit: partial).

## Env composition

`Env::new().add("dtlb", sub).add_indexed("lane", agents)` is a
`Component` owning named sub-envs, registered as children in
`build` — every sub-env gets the full phase walk, a dotted
`ctx.path()`, `knob_*_scoped` overrides (`<path>.<knob>`), and
path-scoped RNG. `Env` nests. Duplicate, empty, or dotted child
names (via `Env` or plain `children.add`) are named errors at
build and the child is skipped — never silent path aliasing.
Do not leave sub-envs as plain structs driven ad hoc: they miss
phases/knobs/RNG/report attribution.

## Objections and phase ending

- `ctx.raise_objection("why") -> ObjectionGuard` (RAII; drop = drop).
- Each objection is tagged with the phase it was raised in. A phase ends
  when objections **of that phase** reach zero; `RunConfig::drain_cycles`
  extra ticks apply at Main only.
- `ctx.start_sequence` holds an objection for the sequence's lifetime.
  `ctx.start_reactive_sequence` does not — use it for reactive slave
  response sequences, or the test times out with the slave named in the
  deadlock report (ubus port).
- Drivers/monitors must not hold objections. The RAL demo deadlocked at
  timeout exactly this way; sequence objection + drain owns lifetime.
- Objection raise/drop trace (cycle/path/why/held count) is appended to
  every report; `ctx.objection_trace()` reads it programmatically.

## Phase jump

`ctx.jump_to(RuntimePhase::Reset)` (uvm_phase::jump):

- All live tasks cancelled, all objections cleared, execution re-enters
  at the target phase; `runtime_phase` and `run()` are called again.
- Components must be restartable: spawn drivers/monitors/sequences per
  phase entry. State captured in env fields persists — reset it yourself
  if the jump means hardware reset (hw_reset_test pattern).
- Forward jump skips phases (including Main). Jumps are logged
  (`phase jump: main -> reset`) and capped by
  `RunConfig::max_phase_jumps` (default 16); exceeding the cap is a
  named error, not a hang.
- `ctx.phase()` returns the current `RuntimePhase`.

## Timeout and deadlock report

`RunConfig::timeout_cycles` (default 100_000). On timeout the report
names every live task (home: free/interface, wait label), every
objection holder (path, why, since cycle, phase), and last progress
cycle. Read it before touching the test: it distinguishes "sequence
never started", "driver waiting on rdy", and "reactive sequence holding
an objection" at a glance. Label long waits with `ctx.labeled`.

## Knobs (G2: no config_db)

- Flat named registry: `ctx.knob_u64/knob_i64/knob_bool/knob_str(name,
  default)`; default declared at read site; type mismatch is an error
  naming the knob.
- Scoped: `knob_*_scoped` prefers `<component.path>.<name>` over flat
  `<name>` — per-instance override without wildcard config.
- CLI: `--knob name=value` / `--knob=name=value` via `Knobs::parse_cli`;
  a CLI knob never read is an end-of-test error (typo protection).
- Report header dumps seed + all set/defaulted knobs sorted: enough to
  reproduce the run. `RunConfig` builder: `.seed().timeout_cycles()
  .drain_cycles().verbosity().reset_first().max_phase_jumps()
  .knob_int().knob_bool().knob_str()`.

## Reporting

- `ctx.info/info_v(level)/warning/error/fatal`; errors/fatals fail the
  verdict; info filtered by `RunConfig::verbosity`.
- Report catcher: `ctx.catch_report(pattern, CatchAction::{Suppress,
  Downgrade, Upgrade, SetSeverity})`, first substring match wins;
  suppressions counted in the header. Downgrading a known-benign error
  is the classic use — prefer fixing the source.
- No per-id verbosity, quit count, or report files (audit: partial).

## Regression and traced runs

- `run_regression(name, seeds, make)` runs every seed even after
  failures; failures return `(seed, TestResult)` as reproduction keys.
  `seed_range(first, count)` helper. Coverage merge across seeds is
  caller-owned (`Coverpoint::merge`).
- `run_test_traced(...)` enables FST, returns report + trace
  path/bytes/signal count. Same seed+knobs reproduce both.
- Seed override/replay: `RunConfig::seed_from_env()` reads
  `RATCHET_VERIFY_SEED`, `seed_from_cli(&args)` parses
  `--seed N`/`--seed=N` (decimal or `0x` hex; malformed/repeated
  = named error, no silent fallback). `TestResult.seed` carries
  the master seed; the report header prints a `replay:` line.
  A hard-coded seed constant with no override is a discipline
  bug: wire one of these so a regression failure replays.
