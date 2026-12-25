# Core components (`ratchet_stdlib` root)

Authored standard components: queues, delay pipes, arbiter, the
increment-stage example, and testbench source/sink/top helpers.
Source: `crates/ratchet-stdlib/src/lib.rs`.
Tests: `crates/ratchet-stdlib/tests/acceptance.rs`.

Ready class **E** against the contract stated here (authored blocks;
no upstream ready waveform exists to match). E = ready/valid/data
exact as stated; P (used elsewhere in this library) = functional
result exact but ready waveform differs from the reference.

## Components

| Component | Parameters | Interface | Latency / throughput |
|---|---|---|---|
| `BypassQueueCL<T, N>` | `T: Copy + TraceValue + 'static`, capacity `N` | `enq(T)`, `deq() -> T`, `peek() -> T` | 0-cycle when empty (same-cycle `enq`→`deq` bypass); 1/cycle each way |
| `PipeQueueCL<T, N>` | same | same | 1 cycle minimum `enq`→`deq`; 1/cycle |
| `NormalQueueCL<T, N>` | same | same | 1 cycle minimum; 1/cycle, incl. full-queue refill (below) |
| `IncrStage` | none (fixed `u64`) | `recv_req(u64)` callee, `send: Caller<u64, ()>` | 0 cycle if downstream ready; 1/cycle sustained |
| `DelayPipeDeqCL<T, D>` | `D >= 1` (asserted) | `enq(T)`, `deq() -> T`, `peek() -> T` | exactly `D` cycles `enq`→`deq`-ready; 1/cycle |
| `DelayPipeDeq0CL<T>` | none | same | 0 cycles (same-cycle bypass) |
| `DelayPipeSendCL<T, D>` | `D >= 1` (asserted) | `enq(T)`, `send: Caller<T, ()>` | `send` attempted in cycle `enq + D`; 1/cycle |
| `DelayPipeSend0CL<T>` | none | same | forwards in the `enq` cycle |
| `ArbiterCL<T, N>` | `N` requesters, `ArbPolicy` at construct | `recv(idx, T)` family callee, `send: Caller<T, ()>` | 0 cycle if downstream ready; ≤1/cycle total |
| `SinkCL` | none (fixed `u64`, log 64) | `recv(u64)`, `received() -> Vec<u64>` | records in COMMIT of the receive cycle |
| `SourceCL` | `construct(base, limit)` | `out: Caller<u64, ()>` | sends `base .. base+limit`, ≤1/cycle, retries until accepted |
| `TopCL` | `construct(sim, base, limit)` | `send: Caller<(), u64>` (forwarded queue `deq`) | `SourceCL → IncrStage → BypassQueueCL<u64, 4>` |

All are `#[cl_component(synth)]` (D1 decision 2026-12-25:
`SinkCL`'s 64-entry capture log is a fixed register file with
capacity readiness-enforced, `recv` ready only while
`ready && count < 64`). `construct()` takes no arguments except
`ArbiterCL::construct(policy)`, `SourceCL::construct(base, limit)`,
and `TopCL::construct(sim, base, limit) -> CompHandle<TopCL>`.

## Interface contract

Queues (all three share storage/commit; they differ in visibility
class and the `enq` guard):

- `enq` ready: `count < N` (Bypass/Pipe); Normal also accepts when
  full if a pop is already pending this cycle
  (`count < N || pop_req.valid()`) — so call `deq` before `enq` in
  that cycle to refill a full Normal queue. Bypass/Pipe do **not**
  accept into a full queue in a `deq` cycle.
- `deq`/`peek` ready: `count > 0`; Bypass additionally when a
  same-cycle `enq` is pending and not yet bypass-taken. `peek` does
  not consume; `peek` then `deq` in one cycle returns the same value.
  A second `deq` in one cycle is never ready (double-deq prevented
  by derived ready), and `peek` after a bypass `deq` does not return
  the bypassed value again. A bypassed value never enters state.
- Order is FIFO; no loss under backpressure (callers hold via
  `try_call` returning `None`).

`IncrStage`: `recv_req` is `vis = bypass`, processed (`+1`) the same
cycle, and `send` is attempted that cycle. If downstream is not
ready the result holds in `out`, one further request holds in `req`,
and the producer is then backpressured — two values of buffering,
in order, no loss. `val` holds the last processed value.

Delay pipes: fixed latency, elastic under backpressure. Deq form:
tail holds until `deq`, the chain backs up, `enq` eventually stops
being ready; capacity is `D + 1` entries (`push_req` plus `D`
slots). Send form: `forward` retries `send.try_call` each cycle the
tail is occupied; downstream stall holds the tail and backs the
chain up. `D = 0` is a separate type, not `D = 0` on the generic.

`ArbiterCL`: one 1-deep slot per requester; `recv(i, msg)` is ready
exactly when slot `i` is free. Each cycle at most one requester is
selected — lowest index (`FixedPriority`) or first valid at/after
the round-robin pointer (`RoundRobin`) — and one downstream `send`
is attempted. If downstream is not ready, the selected request
holds, the pointer does not advance, and no other requester is
tried that cycle (head-of-line blocking). The pointer advances to
`i + 1 mod N` only on a successful send. Policy is fixed at
construction.

`SinkCL`: `recv` ready is the public state field `ready` (poke it
to model backpressure); values append to `log`/`count`/`last`/`sum`
in COMMIT. `SourceCL` advances only on acceptance. `TopCL` binds
its children in `construct` and exposes the queue `deq` as `send`;
if the consumer never dequeues, the 4-deep queue fills and
backpressure reaches the source with no loss.

## Quirks / exclusions

- Queue capacity `N` has no construct-time assert; use `N >= 1`
  (`N = 0` never accepts). `ArbiterCL` likewise assumes `N >= 1`
  and `idx < N` at each `recv` bind.
- `SinkCL` log is fixed at 64 entries; receiving a 65th value
  indexes out of bounds. `IncrStage`/`SinkCL`/`SourceCL` are
  `u64`-only examples, not generic.
- No flush/clear port on queues or delay pipes; reset is
  construction defaults / `Sim::tick_reset`.
- No almost-full/occupancy query port; `count`/`head`/`tail` are
  public state fields (testbench inspection, not an interface).

## Equivalence judge

Authored blocks, judged against the contract above by
`tests/acceptance.rs`: bypass 0-cycle + double-deq, pipe 1-cycle,
normal full-with-pending-pop, delay latency `D = 0/1/3` and
throughput/backpressure, send-pipe latency/stall, arbiter
fixed-priority and round-robin orderings, `IncrStage` backpressure
no-loss and schedule-seed invariance, hierarchy ticked from a
testbench closure, reset clears. Result: 14/14 tests pass
(verified at this revision).

## Source / license

Authored in this repository; `lib.rs` carries no per-file license
header. Workspace license applies:
`SPDX-License-Identifier: MIT OR Apache-2.0`
(root `LICENSE-MIT` / `LICENSE-APACHE`).

## Usage

```rust
use ratchet::{bind, Caller, Sim};
use ratchet_stdlib::BypassQueueCL;

let mut sim = Sim::new();
let q = sim.add(BypassQueueCL::<u64, 4>::construct());
let mut enq = Caller::unbound();
let mut deq = Caller::unbound();
bind(&mut enq, &q, BypassQueueCL::enq_ref());
bind(&mut deq, &q, BypassQueueCL::deq_ref());
sim.declare_external(&enq);
sim.declare_external(&deq);
sim.elaborate().expect("elaborate");

sim.tick_with(|| {
    assert!(enq.try_call(42).is_some());
    assert_eq!(deq.try_call(()), Some(42)); // 0-cycle bypass
    assert_eq!(deq.try_call(()), None);     // no double-deq
});
```

Hierarchy example (from the acceptance test): `TopCL::construct(&mut
sim, 40, 3)`, declare `top.borrow().send` external, tick with
`send.try_call(())` each cycle; dequeues yield `41, 42, 43`.
