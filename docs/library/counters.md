# Counters — `ratchet_stdlib::counters`

Source: `crates/ratchet-stdlib/src/counters.rs`; tests: `crates/ratchet-stdlib/tests/counters.rs`.

## Components and helpers

| Name | Parameters | Interface |
|---|---|---|
| `DeltaCounterCL<W, STICKY>` | `W` = count width (`Bits<W>`); `STICKY: bool` selects overflow form | `construct()`; `step(DeltaCounterInputs<W>)`; queries `q() -> Bits<W>`, `overflow() -> bool` |
| `CounterCL<W, STICKY>` | as above, delta tied to 1 | `construct()`; `step(CounterInputs<W>)`; queries `q()`, `overflow()` |
| `WrapCounterCL<N>` | `N >= 1`, counts `0..N-1` | `construct()`; `step(WrapCounterInputs) -> bool` (wrap); query `value() -> u32` |
| `TripCounterCL<W>` | programmable delta and exact bound | `construct()`; `step(TripCounterInputs<W>) -> TripCounterOutputs`; query `q() -> Bits<W>` |
| `pure::delta_counter_next(state, inp)` | `CounterState<W> { q, ext, sticky }`, `DeltaCounterInputs<W>` | combinational next state |
| `pure::counter_next(state, inp)` | `CounterState<W>`, `CounterInputs<W>` | combinational next state, delta = 1 |
| `pure::range_counter_next(value, head, last, step, down, enable, reset)` | all `u32`/`bool` | combinational `(next_value, wrap)`; general range form (non-zero head, step != 1, down-counting) |
| `pure::trip_counter_outputs(q, inp)` | `Bits<W>`, `TripCounterInputs<W>` | combinational `{ last, trip }` status |
| `pure::trip_counter_next(q, inp)` | `Bits<W>`, `TripCounterInputs<W>` | combinational next count |
| `pure::trip_counter_exceeds_bound(q, delta, bound)` | `Bits<W>` values | widened-sum exact-bound check |

Input structs: `DeltaCounterInputs<W> { clr, en, load, down: bool, delta: Bits<W>, d: Bits<W> }`;
`CounterInputs<W>` is the same without `delta`; `WrapCounterInputs { enable, reset: bool }`.
`TripCounterInputs<W> { clr, en: bool, delta: Bits<W>, bound: Bits<W> }`;
`TripCounterOutputs { last, trip: bool }`. `pure` re-exports the input structs;
`CounterState` lives in `pure`.

## Contract

- Components are registered (1-cycle latency): one `step` call presents a cycle's input
  wires; a second `step` call in the same cycle is not ready. Queries read registered
  state, so a query in the `step` cycle returns the pre-step value; the new value is
  visible from the next cycle. No `step` call in a cycle = hold (enable low); for
  `WrapCounterCL` the wrap return is then simply not observed that cycle.
  Ready class **E** under this mapping: no ready signal upstream to mask —
  `step` is always accepted once per cycle and outputs are registered, cycle-exact
  (`DeltaCounterCL`/`CounterCL` replay-exact against the SV; `WrapCounterCL`
  against the source-read Chisel spec, see Equivalence).
- `DeltaCounterCL`/`CounterCL` priority: clear > load > enable. The count register is
  `W+1` bits internally. With `STICKY = false`, `overflow()` is the extra accumulator
  bit: asserted from the wrap/underflow crossing until the accumulator crosses back.
  With `STICKY = true`, it is a sticky flag set when an enabled step crosses the
  `W`-bit boundary, holding until clear or load; clear/load win over a same-cycle set.
  Both bits are maintained regardless of `STICKY` (the unselected bit is dead state).
- `WrapCounterCL`: value starts at 0; `step` returns the combinational wrap indication
  (`value == N-1`) for the cycle it is called, gated by `enable` and suppressed by
  `reset`; reset beats enable and returns the value to 0. `N = 1` is a constant-0
  counter whose enabled step always reports wrap. One `step` call site only: the
  parent computes a single enable.
- `TripCounterCL`: `last = q == bound`; `trip = last && en`, independent of `clr`. The
  flags returned by `step` use the current registered `q` and current inputs; the count
  updates at the edge. `clr` or `trip` clears `q`; otherwise an enabled step adds
  `delta` modulo 2^W, and a disabled step holds. As in PULP, an enabled non-trip step
  asserts if the widened sum `q + delta` exceeds `bound`; increments must land exactly
  on the bound. The check is suppressed by `clr` and the trip cycle.
- `pure::range_counter_next`: reset beats enable and suppresses wrap; wrap is true
  when enabled, not reset, and `value == last` (length-1 range: always wraps when
  enabled). Caller guarantees head/last/step describe a valid range (last reachable
  from head by step); `step` is the absolute step, `down` selects a decreasing range.
- Pure helpers are combinational (zero latency), for embedding in a parent component.
- Reset is the state default (all-zero / range head), synchronous under edge-aligned
  reset; there is no separate reset port.

## Quirks / exclusions

- No general-range component: non-zero head, step != 1, or down-counting wrap counters
  exist only as `pure::range_counter_next` for embedding in a parent.
- Behaviour for an invalid range (last not reachable from head by step) is not defined
  by the header; the helper still applies its comparisons literally.

## Equivalence

- `DeltaCounterCL`/`CounterCL`: original `cc_counter`/`cc_delta_counter` SystemVerilog
  simulated under Icarus Verilog, directed + seeded-random stimulus (239 cycles,
  `W = 4`, sticky and transient instances in parallel, plus `cc_counter`); stimulus and
  expected post-edge outputs embedded in `tests/counters.rs`, replayed cycle by cycle.
  Result: exact match on `q`/`overflow` for all three instances.
- `WrapCounterCL`/`pure::range_counter_next`: no Scala toolchain available; translated
  from a source read of `Counter.scala`, checked against directed cases derived from
  that source — source-read spec, not simulation equivalence.
- `TripCounterCL`: directed component simulation, schedule-seed invariance, a failing
  assertion case, and exhaustive 4-bit helper checks against widened integer arithmetic.
  Source-read contract validation; no direct RTL simulator comparison was run.

## Source and attribution (from the file header, mixed)

- `DeltaCounterCL` / `CounterCL`: translated from PULP common_cells `cc_delta_counter`
  / `cc_counter` (ETH Zurich / University of Bologna, Solderpad Hardware License
  v0.51; `cc_counter` is `cc_delta_counter` with delta tied to 1).
- `TripCounterCL`: translated from PULP common_cells `cc_trip_counter` (`src/cc_trip_counter.sv`),
  Copyright 2025 ETH Zurich and University of Bologna, Solderpad Hardware License v0.51
  with Apache-2.0 election; author Luca Colagrande. The Rust CL port is marked as modified,
  retains attribution, and does not claim MIT.
- `WrapCounterCL` and `pure::range_counter_next`: translated from Chisel
  `chisel3.util.Counter` (Apache-2.0).

## Usage (signatures as in `tests/counters.rs`)

```rust
use ratchet::{bind, Bits, Caller, Sim};
use ratchet_stdlib::counters::pure::range_counter_next;
use ratchet_stdlib::counters::{
    DeltaCounterCL, DeltaCounterInputs, TripCounterCL, TripCounterInputs, WrapCounterCL,
    WrapCounterInputs,
};

let mut sim = Sim::new();
let dt = sim.add(DeltaCounterCL::<4, false>::construct());
let mut step_t = Caller::unbound();
bind(&mut step_t, &dt, DeltaCounterCL::<4, false>::step_ref());
// per cycle: step_t.try_call(DeltaCounterInputs { clr, en, load, down,
//     delta: Bits::<4>::from_u64(..), d: Bits::<4>::from_u64(..) })

let c = sim.add(WrapCounterCL::<5>::construct());
let mut step = Caller::unbound();
bind(&mut step, &c, WrapCounterCL::<5>::step_ref());
// per cycle: let wrap = step.try_call(WrapCounterInputs { enable, reset }).unwrap();

let (next, wrap) = range_counter_next(v, 0, 8, 2, false, true, false);

let trip = sim.add(TripCounterCL::<8>::construct());
let mut trip_step = Caller::unbound();
bind(&mut trip_step, &trip, TripCounterCL::<8>::step_ref());
// Per cycle, status is based on the pre-edge count:
let status = trip_step.try_call(TripCounterInputs {
    clr: false,
    en: true,
    delta: Bits::<8>::from_u64(2),
    bound: Bits::<8>::from_u64(6),
});
```
