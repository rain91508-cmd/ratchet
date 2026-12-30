---
name: ratchet-uvm-verify
description: Write UVM-style verification environments for Ratchet CL models with ratchet-verify — agents, sequencers/sequences, drivers/monitors, scoreboards, functional coverage, constrained-random stimulus (constructive or declarative CRG), RAL register models, runtime phases and phase jump. Use when testing a Ratchet DUT, porting a UVM/pyuvm/OpenTitan testbench, or debugging a ratchet-verify test (deadlock, objection, scoreboard mismatch).
---

# Ratchet UVM-Style Verification (`ratchet-verify`)

`ratchet-verify` is a UVM-inspired methodology layer in unrestricted Rust on the
testbench side of SPEC §9. It is **not** an API-compatible UVM port: no factory,
no `config_db`, no field automation, no TLM2, no global root. Typed builders,
`dyn` variation slots, and named knobs replace late binding. CL components are
untouched; the DUT is driven through external interfaces and observed through
monitor taps (`Sim::tap` on any bound `Caller`, internal or external).

Canonical docs — read before designing, do not guess API from UVM memory:

- `docs/RATCHET_VERIFY_MVP.md` — spec, semantics, grill decisions G1–G6.
- `docs/UVM_FEATURE_AUDIT.md` — done / partial / missing vs IEEE 1800.2.
- `crates/ratchet-verify/README.md` — crate overview.
- `crates/ratchet-verify/src/example.rs` — worked examples (feature `example`):
  arbiter→queue, pipeline, RAL demo, codec, ubus, TinyALU_reg,
  vertical_reuse, OpenTitan UART; ubus/UART also have CRG variants.
- `crates/ratchet-verify/tests/feature_coverage.rs` — one test per feature;
  the fastest way to learn exact API shape.

Detailed references in this skill:

- `references/phases-executor.md` — executor, objections, phases, jump,
  deadlock reports, knobs, reporting.
- `references/stimulus-coverage.md` — sequences/arbitration, TLM, scoreboards,
  RNG/dist/randc, declarative CRG, coverage, temporal assertions.
- `references/ral.md` — register model, predictor, built-in sequences, traps.
- `references/examples-gotchas.md` — porting UVM benches; every trap the
  example ports hit, with fixes.

## Shape of a test

```rust
use ratchet_verify::prelude::*;

let mut sim = Sim::new();
let dut = sim.add_named("dut", MyDut::construct());
let mut bus = Caller::unbound();
bind(&mut bus, &dut, MyDut::bus_ref());
let bus_ext = sim.declare_external(&bus);
let bus_tap = sim.tap(&bus, "bus");        // before elaborate
sim.elaborate().expect("elaborate");
let result = run_test("my_test", &mut sim, MyEnv { /* handles */ },
                      RunConfig::new().seed(42).drain_cycles(20));
assert!(result.passed, "{}", result.report);
```

Env is a `Component`: `build` (register children) → `connect` →
runtime phases → `extract`/`check`/`report`. `run()` is the Main phase;
override `runtime_phase(ctx, phase)` for pre_reset…post_shutdown. Spawn
long-lived drivers/monitors in an early phase (e.g. PreReset) if Configure
sequences need them; drivers spawned in `run()` exist from Main on.

## Non-negotiable semantics

- **Tasks are async, cooperative, single-threaded.** Driver tasks
  (`ctx.spawn_interface(name, ext, fut)`) poll inside their interface's
  `tick_parts` segment — same-cycle `rdy()`/`call()`/`try_call()` semantics.
  Free tasks (`ctx.spawn`) poll between ticks in spawn order. Deterministic:
  same seed + knobs ⇒ same stimulus, same report.
- **Objections own test lifetime.** Sequences started with
  `ctx.start_sequence` hold an objection until done. Drivers/monitors must
  **not** hold objections (deadlock); reactive slave sequences use
  `ctx.start_reactive_sequence`. Objections are tagged by phase; a phase ends
  when its own objections drain. `drain_cycles` applies at Main.
- **Phase jump cancels everything.** `ctx.jump_to(RuntimePhase::Reset)`
  drops all live tasks and objections and re-enters the target phase,
  calling `runtime_phase`/`run()` again. Components must be restartable:
  spawn per phase entry, never assume once-only. Capped by
  `RunConfig::max_phase_jumps` (default 16).
- **One external caller per callee.** Two masters driving one slave share
  caller clones (same inner); a second distinct caller bound to the same
  callee is an elaboration error. Rebinding a tapped caller is a hard error.
- **Reactive/quiescence:** `spawn_reactive_responder` +
  `spawn_backpressure_sink` with `DelayPattern` stalls;
  `QuiescenceTracker` objection holds phase until outstanding=0.
  Killable sequences + weighted arbitration; captured-data temporal
  assertions; transition/N-way coverage with JSON merge. Details in
  `references/stimulus-coverage.md`; tests `tests/uvm_*2.rs`,
  `tests/uvm_reactive.rs`.
- **Scoreboards buffer both sides.** Actual may arrive before expected
  (bypass paths); use `Scoreboard` (in-order) or `TaggedScoreboard`
  (out-of-order by key), feed expected from a tap/predictor, call
  `check(ctx)` in env `check`.
- **Compose with `Env`, seed with discipline, cap with a monitor.**
  `Env::new().add(name, sub).add_indexed("lane", agents)` registers
  sub-envs as real children (phases, dotted paths, scoped knobs);
  duplicate/dotted child names are named errors, child skipped.
  `ctx.rng_scoped(stream)` forks by component path — same-named
  agents in different sub-envs draw independent stimulus; sequence
  and agent helpers use it (plain `ctx.rng` is the legacy unscoped
  stream). Seed replay: `RunConfig::seed_from_env()` /
  `seed_from_cli(&args)` (`RATCHET_VERIFY_SEED`, `--seed N|0x..`,
  malformed = named error), `result.seed`, report `replay:` line.
  Capped collectors: `CappedSink::new(name, cap)` (+ `bind_ctx`,
  `attach(port)`, `check(ctx)`, `spawn_capped_sink`) — overflow is
  counted and named, never silent truncation;
  `OverflowPolicy::{Error,DropNewest,DropOldest}`.
- **Knobs, not config_db.** `ctx.knob_u64("items", 25)`,
  `knob_*_scoped` prefers `<component.path>.<name>`. CLI `--knob name=value`;
  unread CLI knobs are errors (typo protection). Seed + knob dump in the
  report header reproduce the run.
- **Stimulus:** constructive (`seq.rng` dist/randc/range, `gen_seq`,
  `choice_seq`) by default; declarative via feature `crg`
  (`CrgGenerator` over ratchet-formal: hard/soft/dist/randc/solve-before,
  `with_inline` = `randomize() with {}`, named UNSAT). CRG needs an SMT
  solver at runtime (z3 preferred, `RATCHET_FORMAL_Z3` override); gate tests
  with `ratchet_formal::solver_gate`.
- **RAL:** model registers once (`RegBlock` tree, dotted paths), attach
  `RalPredictor` to a tap-fed analysis port, drive with built-in sequences
  (reset/mirror/bit-bash/update). Hardware-set status fields are
  `.no_check()`; side-effecting control writes need a predictor
  `on_write` callback. See `references/ral.md` before writing a reg model.

## Verify your work

```sh
cargo test -p ratchet-verify --features example,crg   # full suite
cargo test -p ratchet-verify --features example       # solver-free
cargo clippy -p ratchet-verify --features example,crg --all-targets
```

Every new framework feature gets a test in `tests/feature_coverage.rs`;
every example port gets a test in `tests/arbiter_queue.rs` naming its source.
A hung test must produce the named deadlock report (task, wait label,
objection holder + phase, last progress cycle) — if it doesn't, that's a
framework bug, not a test bug.
