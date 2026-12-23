# `ratchet-verify` MVP spec — UVM-inspired verification layer for Ratchet

Status: implemented on branch `ratchet-verify-mvp`, 2026-12-22
(M0–M4 + ported UVM scenarios; see `crates/ratchet-verify/`).
Grounded in Ratchet at `239bedc` (SPEC v0.12). This spec is the
output of grill G1–G6; the rulings are normative here.

## 0. Grill rulings (all decided 2026-12-22)

| # | Decision |
|---|---|
| G1 | Async tasks on a tick executor. Driver tasks poll inside their interface's `tick_parts` closure, so calls keep same-cycle, schedule-position semantics. Fixed spawn-order wake; executor owes a named deadlock/objection report. |
| G2 | Typed builders + `dyn` variation slots + a small named-knob registry (flat keys, typed retrieval, CLI-settable, dumped in the report header). No factory, no wildcard-path `config_db`. |
| G3 | Constructive generators + `dist`/`randc` for P0. Declarative/SMT stimulus deferred — formal support is being built by another agent; do not duplicate it. The generator API leaves a solver-shaped slot (§7). |
| G4 | Typed monitor taps on any bound interface, in `ratchet` core. `(cycle, args, ret)` events queued, delivered end-of-tick; wrapper installed only when tapped. |
| G5 | Worked example: stdlib arbiter→queue hierarchy (`ArbiterCL<N>` → `BypassQueueCL`), §10. |
| G6 | RAL deferred to P2; entry condition is a register-mapped DUT in hand. MVP reserves only the seams (tap-fed predictor, sequencer frontdoor). |

## 1. Scope

A new workspace crate **`ratchet-verify`**, depending on `ratchet`
(and, for the example only, `ratchet-stdlib` as a dev-dependency).
It contains testbench-side code only: unrestricted plain Rust,
dynamic containers allowed. It does not modify CL component
semantics, the synth subset, the schedule derivation, or the driver
checks. The single core change is the monitor tap (§9).

In scope for the MVP: tick executor, component/phases/reporting,
objections and end-of-test, analysis ports, TLM FIFO, sequencer /
sequence / driver / monitor / agent / env / test scaffolding,
in-order scoreboard, seeded constructive stimulus, basic functional
coverage, the arbiter→queue worked example.

Out of scope (named, not silent): factory/`config_db` (G2),
declarative constraints (G3), RAL (G6), TLM2 generic payload and
sockets, virtual-sequence arbitration beyond FIFO, grab/lock,
out-of-order scoreboard, temporal assertions, coverage merge across
seeds, transaction recording database, multi-clock/sub-cycle timing,
4-state values. Each is P1/P2 or never, per the investigation §F.

## 2. Architecture and ownership

```
Test ── phases/objections/report/knobs
 └─ Env
     ├─ Agent (active)  ×N        Agent (passive)
     │   ├─ Sequencer<Req,Rsp>        └─ Monitor ──tap──▶ internal interface
     │   ├─ Driver task ──tick_parts──▶ DUT external interface
     │   └─ Monitor ──tap/ret──▶ AnalysisPort ─┬─▶ Scoreboard
     └─ Reference model (plain Rust)           └─▶ Coverage
Executor owns Sim; tasks are Rc-based, single-threaded.
```

- The **executor owns the `Sim`** for the run phase. Testbench code
  never calls `tick`/`tick_parts` directly during a run.
- Everything is single-threaded `Rc`/`RefCell`, matching `Sim`'s
  existing storage. No `Send` bounds anywhere in the API.
- DUT interaction is only through (a) external `Caller` interfaces
  declared with `declare_external`, driven by interface tasks, and
  (b) monitor taps (§9). Testbench `borrow()` of internals remains
  legal (SPEC §9) but the framework itself does not require it.

## 3. Executor semantics (G1, normative)

A **task** is a boxed future with a name (its component path), a
spawn index, and a *home*: `Free` or `Interface(ExternalId)`.

- **Free tasks** (sequences, monitors, scoreboard/coverage
  consumers, virtual sequences) are polled **between ticks**, in
  spawn order, each until it blocks. Polling repeats until no free
  task can make progress; then the executor advances one tick.
- **Interface tasks** (drivers, and any task that drives an external
  interface) are polled **only inside that interface's `tick_parts`
  closure**, at its schedule position, once per tick. Within that
  segment the task may make any number of `rdy`/`call`/`try_call`
  on its interface and branch on results immediately — today's
  closure semantics, unchanged. It suspends at the first `.await`
  that is not already satisfied, and resumes in the same interface's
  part on a later tick.
- **Await primitives**: `next_cycle()` (resume at the task's next
  polling point in a later cycle), `wait_cycles(n)`, sequencer and
  FIFO operations (§5), tap-event receipt (§9), objection-guarded
  completion. An await whose condition already holds (item queued,
  tap event buffered) completes immediately without suspending —
  so a driver can finish one item and start the next in the same
  cycle if the sequence has pre-queued it. Otherwise item handoff
  from a free sequence task to an interface driver task takes effect
  on the next tick. This latency is defined semantics, not a bug.
- **End of tick**, in order: `Sim` tick completes (COMMIT+ONCE,
  trace sample); tap events for the cycle are moved to receivers;
  cycle waiters are marked ready; free tasks poll (spawn order)
  until quiescent. Only then does the next tick begin.
- **Determinism**: wake and poll order depend only on spawn order
  and cycle count — never on wall time, hash iteration, or thread
  timing. Same seed + same knobs ⇒ identical stimulus, identical
  report, identical cycle count. `Sim::set_sched_seed` schedule
  permutations must not change verification outcomes (tested, §11).
- **End of test**: the run phase ends when all objections are
  dropped *and* a configurable drain interval (default 0 cycles)
  has elapsed with no new objection. A cycle timeout (knob,
  default named in the report header) bounds every run.
- **Deadlock/timeout report** (owed by G1): on timeout, or when all
  tasks are blocked, no objection is held, and the DUT cannot
  progress the test, the executor fails the test with a report
  naming each live task, what it is waiting on (await primitive +
  target), who holds objections and since which cycle, and the
  last cycle in which any tap event or item handoff occurred.
  A hang without this report is a framework bug.
- **Panics** in a task fail the test, naming the task and cycle;
  they do not unwind through `Sim::tick`. A DUT CL hard error
  (panic from a callee/`call` with `rdy == false`) likewise fails
  the test with cycle and interface named. Error-severity reports
  (§4) fail the test at report phase without aborting the run.

## 4. Components, phases, reporting, knobs (G2)

- `trait Component`: `build`, `connect`, `run` (async),
  `extract`, `check`, `report` — all defaulted; write only what
  you use. Children are registered explicitly through a builder
  (`env.add("agent0", agent)`), which assigns hierarchical paths
  (`test.env.agent0.driver`) used in reporting and deadlock reports.
  No derive macro in the MVP; manual registration is the spec.
  Phase order: build top-down, connect bottom-up, run concurrent
  (tasks spawned in registration order — this fixes spawn order),
  extract/check/report bottom-up.
- **Variation points** are declared by the env author as generic
  parameters or `Box<dyn …>` slots (driver, sequence, reference
  model). That is the whole override mechanism (G2).
- **Reporting**: `ctx.info/warning/error/fatal(msg)` with severity
  × verbosity (knob-filtered), stamped with cycle and component
  path. Errors are counted; any error or fatal ⇒ test verdict
  FAIL. The report header always prints: test name, seed, knobs
  (set and defaulted), cycle count, error/warning counts, coverage
  summary (§8).
- **Knobs**: flat named registry. `knobs.get::<u64>("burst_len")`
  with a declared default at the read site; settable from CLI
  (`--knob burst_len=8`) and from the test builder; unknown CLI
  knob names are an error, not silently ignored. Typed retrieval:
  a type mismatch is an error naming the knob. No paths, no
  wildcards (G2).
- **Objections**: `ctx.raise_objection("why")` returns a guard;
  dropping the guard drops the objection. Guards cannot be leaked
  by forgetting a matching drop call.

## 5. TLM, sequencer, sequences

- `AnalysisPort<T>`: broadcast `write(&T)` to subscribers
  registered at connect time, in registration order, synchronously
  during the writer's poll segment. Subscribers are
  `impl Subscriber<T>` or closures. A subscriber that needs to
  block buffers into its own `TlmFifo` — analysis writes never
  suspend the writer.
- `TlmFifo<T>`: bounded or unbounded; async `put`/`get`, `peek`,
  `try_get`, occupancy query. Wake order FIFO among waiters.
- `Sequencer<Req, Rsp>` + `SeqItemPort<Req, Rsp>`: the UVM
  rendezvous — driver `get_next_item().await` … `item_done(rsp)`;
  sequence `start_item`/`finish_item`, optional `get_response`.
  Arbitration in the MVP is FIFO across sequences; priority,
  grab/lock, and sequence libraries are P1.
- `trait Sequence<Req, Rsp>`: `async fn body(&mut self, ctx)`.
  A sequence is not a component: no path, no phases. A *virtual
  sequence* is a sequence holding handles to several sequencers —
  no separate mechanism. Sequences get a named seed stream (§7).
- Transaction items are plain structs; `Clone`/`Debug`/`PartialEq`
  are the copy/print/compare story. No base class, no field
  automation.

## 6. Agent / driver / monitor / scoreboard scaffolding

- `Active`/`Passive` enum knob per agent; passive agents build
  monitor only.
- Driver and monitor are conventions, not base classes: a driver
  is an interface task (§3) consuming a `SeqItemPort`; a monitor is
  a free task consuming tap events and writing an `AnalysisPort`.
  The crate ships small helpers (ready/valid drive loop skeleton,
  tap-to-analysis forwarder) but no inheritance-shaped hierarchy.
- `Scoreboard<Exp, Act>`: in-order compare against expected items
  pushed by a reference model; mismatch reports cycle, index,
  expected vs actual (`Debug`), and continues (counted as error).
  End-of-test check: unmatched expected or actual items are errors
  naming the counts and first unmatched item. Out-of-order/tagged
  matching is P1.

## 7. Stimulus (G3)

- `Rng`: SplitMix64 seeding into xoshiro256** — algorithm fixed by
  this spec so a seed means the same stimulus across versions.
  Seed streams fork by name (`rng.fork("agent0.seq")`, hash of
  parent seed + name), so adding an agent does not reshuffle other
  agents' stimulus. Master seed is a knob, printed in the header.
- Primitives: `range`, `pick` (slice), `dist` (weighted choice,
  `:=`/`:/` semantics spelled as weight-per-entry vs
  weight-per-range), `randc` (shuffled permutation cycle over a
  set/range, reshuffled on exhaustion), `bool(p)`, bounded
  rejection (`gen_where(pred, max_tries)` — exhaustion is a named
  error, never an infinite loop or silent fallback).
- `trait Generator<T> { fn gen(&mut self, rng: &mut Rng) -> T; }`
  plus combinators (`map`, `filter` via bounded rejection, tuple/
  vec-of). **Solver slot**: a future declarative backend (against
  the other agent's formal support, G3) implements `Generator<T>`
  for constraint-described items; sequences and sequencers do not
  change when it lands. No SMT subprocess, no constraint syntax in
  the MVP.

## 8. Functional coverage

- `Coverpoint<T>`: named bins — value bins, range bins, `ignore`,
  `illegal` (sampling an illegal bin is an error report). Sampling
  is explicit: `cov.sample(&item)` from a monitor/scoreboard
  subscriber.
- `Cross<A, B>`: cartesian bins over two coverpoints' bin labels,
  with ignore combinations.
- Report: per-coverpoint and per-cross hit/total and percentage,
  unhit bins named, in the test report (§4). Counts are exposed as
  data for tests to assert on. Merge across seeds and a coverage
  database format are P1; a `covergroup!` macro only if the
  explicit API proves painful in the worked example.

## 9. Monitor tap in `ratchet` core (G4)

The one core change. API sketch (names may move, semantics may not):

```rust
let tap: TapReceiver<Msg, ()> = sim.tap(&arb_send_caller, "arb.send");
let ev: TapEvent<Msg, ()> = tap.recv().await; // in a monitor task
// ev.cycle, ev.args, ev.ret
```

- Subscribable on any bound `Caller<A, R>` — external or internal —
  reached by cloning the caller field, as forwarding already does.
  `A: Clone, R: Clone` (DUT payloads are `Copy` in practice).
- Events record every completed call: cycle, arguments, return.
  `rdy`-only evaluations are not events.
- **Non-disturbance**: the tap wrapper only records into a queue;
  delivery to receivers happens end-of-tick (§3). A tap cannot
  affect scheduling, `rdy`, or results. With no tap installed, the
  call path is literally the current one (wrapper installed only
  on subscription, restored on unsubscribe — same discipline as
  the FST trace wrapper, with which taps must coexist).
- Queue is unbounded in the MVP but its high-water mark is
  reported; a monitor that never drains is visible in the deadlock
  report. Rebinding a tapped caller, or tapping after elaboration
  in a way that misses the binding check, is an elaboration-style
  error naming the interface — never silent absence (SPEC §9
  registration-identity discipline applies).

## 10. Worked example (G5) — acceptance vehicle

`ArbiterCL<Msg, 4>` (round-robin and fixed-priority, knob-selected)
feeding `BypassQueueCL<Msg, 4>`; `Msg` encodes source id + sequence
number. Four active source agents drive `recv[i]` external
interfaces; a consumer agent drives queue `deq` with randomized
backpressure (weighted idle cycles). A monitor taps the internal
arbiter→queue `send` interface; a second monitor observes `deq`
returns. Reference model: per-source in-order expectation with
arbiter-policy-aware grant prediction, or — simpler and still
meaningful — global in-order scoreboard fed from the internal tap
vs `deq` observations, plus per-source sequence-number monotonicity
checks. Coverage: grant source × queue occupancy cross, burst
length, backpressure stall length. Tests: directed (single source,
full queue, bypass same-cycle deq), randomized across seeds,
both policies, knob variations (depth, policy, item count).

The example is also the documentation: it must read as the
template a user copies for a real DUT.

## 11. Verification of the framework itself

- **Ported UVM scenarios** (`tests/uvm_scenarios.rs`): Accellera's
  `uvm-core` ships no test suite in-repo, and the
  `accellera-official/uvm-tests` repo its DEVELOPMENT.md points to
  is an empty placeholder (checked 2026-12-22). The usable sources
  are pyuvm's test suite (Apache-2.0, organized by IEEE 1800.2
  section: objection, phasing, reporting, seq_item_port, TLM,
  queue, sequences) and the UVM 1.2 kit's `examples/simple`
  (objections, phases, sequence, tlm1) plus integrated ubus/apb.
  Port the *scenarios and assertions* for in-scope features only —
  factory/config_db/RAL/callback tests are skipped per G2/G6 —
  with each Rust test naming its source test. rustdv's
  framework-tests/TinyALU (MIT OR Apache-2.0) are the Rust-shaped
  cross-check.
- Unit tests per module: executor wake order, objection/drain,
  deadlock report contents, FIFO/sequencer rendezvous, RNG stream
  forking (golden values), `dist`/`randc` distribution sanity,
  coverage bin accounting.
- **Mutation checks** (verification of the verification): sabotage
  the example DUT (drop a granted item; swap arbiter policy) and
  require the scoreboard/coverage to fail the test. A green run
  against a broken DUT is a framework failure.
- **Determinism**: same seed twice ⇒ identical report; schedule
  permutation via `set_sched_seed` ⇒ identical verdict and counts.
- **Non-disturbance**: example run with taps and FST on/off ⇒
  identical DUT-visible results and cycle counts.
- Suite green in both profiles, per repo convention; overflow pin
  and driver-marker lint lines carried in the new crate's manifest
  as the README requires of model crates.

## 12. Milestones

- **M0** — monitor tap in core (§9) + non-disturbance tests.
- **M1** — executor, objections/timeout/deadlock report, reporting,
  knobs, phases (§3–4).
- **M2** — analysis port, TLM FIFO, sequencer/sequence, scoreboard
  (§5–6).
- **M3** — RNG/generators, coverage (§7–8).
- **M4** — worked example (§10), mutation + determinism tests,
  README/template polish.

Estimate 3–6k lines including tests and example, calibrated
against rustdv's ~5.5k-line methodology crate. M0 is independently
landable and useful (online monitors for existing testbenches)
even if later milestones slip.

## 13. Later phases and entry conditions

- **P1**: declarative stimulus landed 2026-12-22 via upstream
  `ratchet-formal` CRG (merged main `9958dea` into this branch;
  `CrgGenerator` adapter behind feature `crg`, solver-gated
  tests). Also landed
  2026-12-22 on `ratchet-verify-mvp`: out-of-order/tagged
  scoreboard, sequence priority arbitration + grab/lock,
  temporal-assertion cycle observers (`always` / `eventually
  within` / implication), coverage merge, generator combinators,
  driver/monitor helpers, `TopPipelineCL` as second example, and
  per-feature unit tests (`tests/feature_coverage.rs`), then
  transaction log with golden check, sequence library
  (items/gen/repeat/choice), and coverage-driven generation, event/barrier, heartbeat watchdog,
  report catcher, scoped knobs, blocking transport, regression runner, callbacks,
  scoreboard latency, objection trace, multi-seed regression runner,
  callbacks, scoreboard latency stats, objection trace, predictor seam, config builders,
  traced runs (FST artifact).
- **P2**: RAL landed 2026-12-22 (G6) with a demo register-mapped
  peripheral as first consumer: fields/access policies,
  desired/mirrored, adapter, tap-fed predictor, backdoor
  peek/poke, reset/mirror/bit-bash/update sequences.
  Seams reserved: tap-fed predictor, sequencer frontdoor,
  `borrow()` backdoor.
- **Never** (investigation §F): literal UVM class hierarchy, field
  automation, TLM2, multi-clock, 4-state, global root singleton.

## 14. Acceptance criteria

The MVP is done when: the §10 example passes directed + randomized
tests under both arbiter policies; mutation checks fail as
required; determinism and non-disturbance tests pass; a hung test
produces the §3 deadlock report naming tasks, waits, and objection
holders; and the report header alone (seed + knobs) suffices to
reproduce any run exactly.
