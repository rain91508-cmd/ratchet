# ratchet-verify

UVM-inspired verification layer for Ratchet. Spec and grill rulings
G1–G6: `docs/RATCHET_VERIFY_MVP.md` in the repo root.

Testbench-side only: unrestricted plain Rust driving a
`ratchet::Sim` through external interfaces and typed monitor taps
(`Sim::tap`, in `ratchet` core). CL components, the synth subset,
and schedule derivation are untouched.

What you get:

- **Async tick executor** — free tasks (sequences, monitors)
  between ticks in spawn order; interface tasks (drivers) inside
  their `tick_parts` part at schedule position, so `rdy`/`call`
  keep same-cycle semantics. Objections (RAII guards), drain,
  cycle timeout, named deadlock report.
- **Components & phases** — build/connect/run/extract/check/report,
  hierarchical paths, severity×verbosity reporting, flat named
  knobs (`--knob burst=8`, dumped in the report header, unread CLI
  knobs are errors). No factory, no `config_db`: typed builders +
  `dyn` variation slots.
- **TLM & sequences** — analysis ports, TLM FIFOs,
  sequencer/sequence/driver rendezvous with responses, in-order
  scoreboard (either side may arrive first).
- **Stimulus** — spec-fixed RNG (SplitMix64 → xoshiro256**), named
  seed streams, `dist`, `randc`, bounded rejection. Declarative
  constraints deferred to the formal support via the `Generator`
  trait slot.
- **Coverage** — coverpoints, ignore/illegal bins, crosses,
  merge across runs, text report.
- **P1 additions** — tagged/out-of-order scoreboard, sequencer
  priority arbitration + grab/lock, temporal assertions
  (`assert_always` / `assert_eventually_within` /
  `assert_implies_within`), generator combinators, ready/valid
  driver + tap-monitor helpers, active/passive agents,
  transaction log + golden check, sequence library
  (items/gen/repeat/choice), coverage-driven generation,
  event/barrier, heartbeat, report catcher, scoped knobs,
  blocking transport, regression runner, callbacks,
  scoreboard latency, objection trace, multi-seed regression runner,
  callbacks, scoreboard latency stats, objection trace, predictor seam, config builders,
  traced runs (FST artifact), declarative constrained-random
  stimulus via ratchet-formal CRG (feature `crg`, needs SMT
  solver at runtime, z3 preferred), RAL with demo peripheral, UVM 1.2 codec/ubus/vertical-reuse and pyuvm TinyALU_reg, OpenTitan UART subset example ports.

Worked examples (arbiter→queue hierarchy, the template to copy;
`example::run_pipeline` for TopPipelineCL retire-tap checking):

```sh
cargo run -p ratchet-verify --features example --example arbiter_queue -- --knob seed=42
cargo test -p ratchet-verify --features example
```

Acceptance tests include scenarios ported from pyuvm's suite
(Apache-2.0) and the UVM 1.2 examples, in-scope subset only
(`tests/uvm_scenarios.rs`), plus mutation checks: a sabotaged
example must fail its scoreboard.
