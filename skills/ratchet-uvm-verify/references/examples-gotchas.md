# Example ports and porting gotchas

All in `crates/ratchet-verify/src/example.rs` (feature `example`),
tests in `tests/arbiter_queue.rs`. Port scenarios/structure, not code
literally; document adaptations in the section header comment.

| Port | Source | Pattern it proves |
|---|---|---|
| arbiter→queue | stdlib | multi-agent contention, internal tap, coverage cross, mutation hook |
| pipeline | stdlib TopPipelineCL | retire tap scoreboard, temporal, flush check |
| RAL demo | authored | reg peripheral, predictor, bit-bash, backdoor |
| codec | UVM 1.2 integrated | APB+RAL+serial VIP, ingress/egress scoreboards, alignment |
| ubus (+CRG) | UVM 1.2 integrated | multi-master/slave, reactive slave seqs, memory scoreboard |
| TinyALU_reg | pyuvm | RAL random/max/Fibonacci, done polling, mul latency |
| vertical_reuse | UVM 1.2 registers | block reuse at 2 bases, predictor write callback |
| UART subset (+CRG) | OpenTitan | INTR_STATE/ENABLE/TEST, parity, watermarks, interrupt pin |

## Porting rules

- DUT becomes a CL component: bus callee `bus(req) -> u64` (read
  combinational pre-commit, write applied in commit), serial callee
  `step(bit) -> ...`, one tick = one serial clock/bit as documented.
  TL-UL/APB collapse to the demo bus unless protocol timing is the
  point of the test.
- Env pattern per bus: sequencer + interface driver + tap monitor →
  analysis port → predictor/scoreboard/adaptor. Serial VIP: one agent
  task combining framing driver + decoding monitor on the step
  interface.
- Test sequence mirrors original phases (reset check → configure via
  RAL desired/update → main → shutdown checks), or use runtime
  sub-phases + `runtime_phase` when phase structure matters.
- Adaptor scoreboards (apb2txrx style): snooped bus accesses publish
  expected/actual; gate publication on enable/config state.
- Sentences should include escape/edge bytes (codec: literal
  IDLE/ESC/SYNC data) — directed edge cases plus randomized bulk.

## Gotchas checklist

1. Driver/monitor holding an objection → timeout deadlock. Only
   sequences hold objections; reactive slaves use
   `start_reactive_sequence`.
2. Two distinct external callers on one callee → elaboration error.
   Share caller clones.
3. Scoreboard actual before expected → use buffering `Scoreboard`,
   never assume order.
4. Coverage sampled pre-commit → effective value may need pending
   terms; verify bin reachability before blaming stimulus.
5. Reset-check / mirror-read of data registers → spurious adaptor
   publications. Gate on enable; framework skips WO regs in reset
   check.
6. `UpdateSeq` cannot retrigger start bits → explicit writes.
7. Predictor mirror stale after control-write side effects →
   `on_write` callback + `set_mirrored`, not `.no_check()`.
8. Serial monitor must decode through parity+stop before resync, or
   parity 0 false-triggers a start bit (extra/shifted bytes).
9. CL purity rejects helper calls in callee/commit → inline or
   `#[cl_pure]`. `is_multiple_of` rejected; `%` stays (clippy warning
   accepted in CL code).
10. Grab/lock guard dropped before item pulled → arbitration lost.
    Hold until response.
11. Level `Event` triggered+reset same cycle → waiter never sees it.
12. Phase jump re-enters `run()` → env must respawn drivers; captured
    sequencer/scoreboard state persists unless reset.
13. CRG without solver → named error/skip via `solver_gate`, never
    silent constructive fallback in a CRG test.
14. Unread CLI knob → error. Read `seed` through the same `Knobs`
    object if the CLI exposes it.

## Verification discipline

- Per-feature test in `tests/feature_coverage.rs`; per-port test in
  `tests/arbiter_queue.rs` naming source, seeds 1 and 42, asserting a
  report marker (not just `passed`).
- Mutation-check the checker where cheap (arbiter-queue
  `Sabotage::DropFirstActual` must fail).
- Full suite: `cargo test -p ratchet-verify --features example,crg`;
  also solver-free `--features example`. Clippy `--all-targets`.
- State what was not verified (solver absence, browser/live, full
  workspace) instead of implying coverage.
