# Sequences, TLM, scoreboards, stimulus, coverage

Sources: `src/tlm.rs`, `src/stimulus.rs`, `src/coverage.rs`,
`src/scoreboard.rs`, `src/crg.rs`, `src/temporal.rs`, `src/agent.rs`.

## Sequencer / sequence / driver

- `Sequencer::<Req, Rsp>::new(name)`; driver side `seqr.port()` →
  `SeqItemPort`: `get_next_item().await`, `try_next_item()` (Ok(None) if
  empty, error if previous item outstanding), `item_done(id, rsp)`.
- Sequence: `seq_fn(|mut seq: SeqCtx<Req, Rsp>| async move { ... })` or
  `impl Sequence` (object-safe; `Box<dyn Sequence>` is a variation slot).
  `seq.finish_item(req) -> id`, `seq.get_response(id).await`,
  `seq.rng` (named stream), `seq.fork_ctx("sub")` for sub-sequences,
  `seq.body_boxed` composition for built-in sequences.
- Start: `ctx.start_sequence(name, seq, seqr)` (holds objection);
  `ctx.start_reactive_sequence` for reactive slaves (no objection).
- Virtual sequence = a sequence holding several sequencers; no special
  mechanism.
- Arbitration: priority (`seq.set_priority(n)`, highest first, FIFO
  within), `seq.grab().await` / `seq.lock().await` → RAII `ArbGuard`.
  Hold the guard until the item is **pulled** (response received), not
  just queued — dropping early lets foreign items pull first.
  No weighted/random/custom arbitration (audit: partial).
- Sequence library (`seqlib`): `items_seq(vec)`, `gen_seq(n, gen)`,
  `repeat_seq`, `choice_seq` (weighted `dyn` sub-sequence choice;
  weight 0 never picked). `items_seq::<Req, Rsp>` needs explicit types
  inside `Box<dyn Sequence>`.

## Agents, drivers, monitors

- `AgentMode::{Active, Passive}` (`from_knob`); passive = monitor only.
- `spawn_ready_valid_driver(ctx, name, ext, port, caller, respond)`:
  pull item, wait `rdy`, call, respond via closure.
- `spawn_tap_monitor(ctx, name, tap_rx, map, analysis_port)`: tap →
  map/filter → broadcast. Taps: `sim.tap(&caller, "name")` before
  elaborate, any bound interface internal/external, events
  `(cycle, args, ret)`, non-disturbing, coexist with FST trace.
  Dropping `TapReceiver` unsubscribes; rebinding a tapped caller errors.
- One external caller per callee target: multiple masters share caller
  clones (same inner).

## TLM

- `AnalysisPort<T>`: synchronous broadcast in registration order;
  closure subscribers or `Subscriber<T>` adapter (`subscribe_fn`).
- `TlmFifo<T>`: bounded/unbounded, async `put/get`, `try_put/try_get`,
  `peek`, occupancy. Bounded FIFO blocks producer when full.
- `TransportPort<Req, Rsp>`: blocking transport, one request at a time
  (in-flight gate; concurrent callers queue). Provider:
  `spawn_transport_provider`. No TLM2 sockets/generic payload.

## Scoreboards, predictor, transaction log

- `Scoreboard<T>`: in-order, buffers **both** sides (actual may precede
  expected on bypass paths), mismatch names pair index/expected/actual,
  end check names unmatched counts + first items, latency stats
  (min/max/avg) in check line, `on_match/on_mismatch` callbacks,
  `matched()` count. Feed via `write_expected/write_actual` or
  analysis subscribers; call `check(ctx)` in env `check`.
- `TaggedScoreboard<K, T>`: out-of-order across keys, FIFO within key.
- `Predictor<In, Out>`: stateful observed→expected; `attach` analysis
  in→out, `attach_scoreboard` into expected side. RAL predictor is
  this shape specialized to bus accesses.
- `TrLog<T>`: cycle-stamped recording, `attach` to analysis port,
  `dump()` golden text, `check_golden` names first divergence.
- `CallbackList<T>` / `shared_callbacks`: registration-order hooks.

## Constructive stimulus

- `Rng`: spec-fixed SplitMix64→xoshiro256**; `ctx.rng("stream")` and
  sequence RNGs are named forks of the master seed — same seed, same
  stimulus, independent of draw order in other streams.
- `range_u64/range_i64/bool_pct/pick/dist(&[(weight, value)])/
  dist_range/shuffle`; `Randc<T>` permutation cycles (`Randc::range`);
  `gen_where` bounded rejection with named exhaustion.
- `Generator<T>` trait (closure blanket impl) + `GeneratorExt`
  `map/filter/vec_of/pair`. `FilterGen` panics named after N tries.
  This trait is the slot declarative CRG plugs into.

## Declarative constrained random (feature `crg`)

- `CrgGenerator::new(randomizer, decode)`; vars
  `RandVar::{bool, bv, bv_range, int_range, randc}`, hard constraints
  over `Expr` (`cmp`, `inside`, `implies` helpers), soft, `Dist`,
  `solve_before`; `with_inline(name, expr)` = `randomize() with {}`.
- `try_gen() -> Result<T, CrgError>`: named UNSAT / solver absence.
  `Generator::gen` panics with that name. Sequence RNG not consumed;
  replay = seed + constraints + engine, bit-exact.
- Needs SMT solver at runtime (z3 preferred; `RATCHET_FORMAL_Z3`
  override). Gate tests: `if !ratchet_formal::solver_gate("name") {
  return; }`. Solver-free builds: cfg the CRG path, constructive
  fallback (see ubus/UART envs in `example.rs`).
- Honest limit: SMT sampling is not uniform; `dist` fidelity is
  best-effort under hard constraints. Every sample is legality-checked.
- Worked uses: `run_ubus_example_crg` (transfer constraints),
  `run_uart_example_crg` (bytes + watermark config).

## Coverage

- `Coverpoint<T>`: predicate bins, `bins_for_values(&[...])`, ignore
  predicates, illegal bins (`sample(&v) -> Err(label)` — report it).
  First matching bin wins. `percent/unhit/report_line`.
- `Cross<A, B>` over coverpoint labels, ignored combinations,
  `sample/sample_labels`.
- Merge: `Coverpoint::merge` / `Cross::merge`; shape mismatch is a
  named error, never silent partial merge. Merge across regression
  seeds in the caller.
- `CoverageDriven<T>`: per-bin generators by label; each draw targets
  a random unhit bin. Unknown label panics at registration.
- No transition/wildcard bins, binsof filtering, coverage DB files.
- Sampling trap: monitor between ticks sees pre-commit state; effective
  occupancy may need `count + push_req.valid()` (arbiter-queue example).
  Check bin reachability — an unhit bin may be structurally unreachable
  at the sample point, not a stimulus gap.

## Temporal assertions, event, barrier, heartbeat

- `assert_always(ctx, name, sample)`,
  `assert_eventually_within` (holds objection until satisfied/violated),
  `assert_implies_within` (trigger |-> ##[0:N] response, overlapping
  triggers independent, expiry errors naming trigger cycle).
  Sample closures read captured state (e.g. `borrow()` internals).
- `Event`: level-triggered trigger/wait/reset. A trigger reset in the
  same cycle before the waiter polls is never observed — wait a cycle.
- `Barrier`: releases all parties, re-arms per generation.
- `spawn_heartbeat(ctx, name, window, progress)`: errors naming the
  stall if progress counter is unchanged for `window` cycles; fires
  once per stall, re-arms, holds no objection.
