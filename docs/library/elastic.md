# Elastic ready/valid components (`ratchet_stdlib::elastic`)

Ready/valid register stages and signal-only stream primitives: spill, stream,
fall-through, pipe-valid, pipe-ready, buffer, delay, PULP stream fork, and
static stream join. Source: `crates/ratchet-stdlib/src/elastic.rs`; golden tests:
`crates/ratchet-stdlib/tests/elastic.rs`; emitted-SV checks:
`crates/ratchet-sv/tests/corpus_tranche.rs`.

Ready classes used in this library: **E** = cycle-exact against the original
under the call mapping below, `ready_o` waveform included (a combinational
refill-ready path, where the original has one, is called out explicitly);
**P** = data/framing exact but the `ready_o` waveform differs (masked in
replay). Every block in this family is E.

## Components

| Component | Parameters | Capacity | Latency | Ready (`ready_o`) | Class |
|---|---|---|---|---|---|
| `SpillRegisterCL<T>` | `T: Copy + TraceValue + 'static` | 2 | 1 | occupancy < 2 (state only) | E |
| `StreamRegisterCL<T>` | `T` as above | 1 | 1 | `!valid_o \|\| ready_i` (combinational refill) | E, comb ready |
| `FallThroughRegisterCL<T>` | `T` as above | 1 | 0 empty / stored on stall | `!occupied` (state only) | E |
| `PipeValidCL<T>` | `T` as above | 1 | 1 | `!valid_o \|\| ready_i` (combinational refill) | E, comb ready |
| `PipeReadyCL<T>` | `T` as above | 1 skid | 0 bypass / stored on stall | `!skid_occupied` (state only) | E |
| `BufferCL<T>` | type alias for `PipeValidCL<T>` | 1 | 1 | as `PipeValidCL` | E, comb ready |
| `BufferValidReadyCL<T>` | `T` as above | 2 | 1 | occupancy < 2 (state only) | E |
| `DelayCL<T, N>` | `T` as above, `const N: usize`, `N >= 2` | `N` | `N` | any stage empty `\|\| ready_i` (refill chain) | E, comb ready |

Throughput is 1 beat/cycle for every block. Under backpressure beats are
held in order, never dropped or overwritten; a producer whose `enq` is not
accepted retries next cycle (valid-hold).

Isomorphisms (kept as separately named types for attribution):
`StreamRegisterCL` == `PipeValidCL` == `BufferCL` == LiteX `Delay(1)`;
`FallThroughRegisterCL` == `PipeReadyCL`;
`SpillRegisterCL` == `BufferValidReadyCL`.

## Interface contract

All blocks except `BufferValidReadyCL` expose callees (bind a `Caller` to
`<Comp>::enq_ref()` / `deq_ref()` / `peek_ref()`):

- `enq(&mut self, msg: T)` — producer attempt is `valid_i`; accepted
  (`try_call` returns `Some`, equivalently `rdy()` at the producer's
  schedule position) is `ready_o`.
- `deq(&mut self) -> T` — consumer attempt is `ready_i`; transfer happens
  iff `try_call` returns `Some(head)`.
- `peek(&self) -> T` — ready exactly when `valid_o = 1`, returns the head
  beat without claiming it; still returns the head in a cycle where `deq`
  also claims it. Data is masked (peek not ready) when `valid_o = 0`.

`BufferValidReadyCL` is a composition (`PipeValid -> PipeReady`) and instead
exposes caller fields `enq: Caller<T, ()>`, `deq: Caller<(), T>`,
`peek: Caller<(), T>` on the component; clone them from the handle (see
usage). Its `construct` also differs: `construct(sim: &mut Sim) ->
CompHandle<BufferValidReadyCL<T>>`, where every other block here uses
`construct() -> Self` passed to `sim.add(...)`.

Visibility (`vis`) is the latency/ready contract and fixes the within-cycle
schedule edge: `vis = pipe` (stream register, `PipeValidCL`, spill,
`DelayCL`) sequences consumer `deq`/`peek` before producer `enq` — arriving
beat not visible downstream that cycle, same-cycle drain known when
`ready_o` is evaluated (refill ready). `vis = bypass` (fall-through,
`PipeReadyCL`) sequences producer before consumer — arriving beat visible
the same cycle when empty, `ready_o` evaluated before any same-cycle drain
(state-only ready). "Comb ready" does not cut ready timing; use
spill/`BufferValidReadyCL` (or fall-through/`PipeReadyCL`) when a registered
`ready_o` is the point.

Payload `T` is opaque: endpoint `first`/`last`/payload/param fields ride
inside `T` (a struct), as `data_t` does for the PULP blocks.

## Signal-only stream primitives

`StreamForkCL<N>` and `StreamJoinCL<N>` expose one `step` callee and return
signal bundles for the current cycle; both require `N >= 1`. The fork takes
`(valid_i, ready_i: [bool; N])` and returns `StreamForkSignals<N>` with
`ready_o` and per-output `valid_o`. A branch that handshakes is suppressed
until the final outstanding branch handshakes the input transaction. The
static join takes `(inp_valid_i: [bool; N], oup_ready_i)` and returns
`StreamJoinSignals<N>` with `oup_valid_o = AND(inp_valid_i)` and
`inp_ready_o[i] = oup_valid_o && oup_ready_i` for every input. The original RTL
blocks contain no data ports, so payload wiring remains outside these models.

## Quirks / exclusions

- No `clr_i` / flush (`flush_i` tied 0, as upstream `cc_spill_register`):
  tag and drop at the consumer. Reset is construction defaults /
  `Sim::tick_reset`, clearing all occupancy.
- Wires are not provided: `Bypass = 1` spill, LiteX `Buffer(false, false)`,
  and `Delay(0)` (capacity 0) are not expressible as passive components;
  bind producer directly to consumer. No type silently substitutes a skid
  buffer for the wire. `Buffer(false, true)` is `PipeReadyCL`;
  `Buffer(true, false)` (default) is `BufferCL`/`PipeValidCL`.
- `DelayCL<T, 1>` is `PipeValidCL<T>`; `DelayCL::construct` asserts `N >= 2`.
- Dynamic-selector `cc_stream_join_dynamic` is not included; `StreamJoinCL` is
  only the static all-input join.

## Equivalence

Judge: stimulus replay against the originals, fixture embedded in
`tests/elastic.rs` (`rtl_replay_fixture`). One 70-cycle stimulus (directed
fill/stall/drain/refill prefix, seeded-random middle, drain tail) run on the
unmodified originals; per-cycle (`ready_o`, `valid_o`, `data_o` masked when
`!valid_o`) compared, `ready_o` included, no masked-ready waiver. PULP
SystemVerilog simulated with Verilator 5.020 (assertions disabled,
`clr_i = 0`, `Bypass = 0`); LiteX Verilog generated by Migen
`migen.fhdl.verilog.convert()` (payload `[("data", 8)]`, `first`/`last`
tied 0), sampled before each clock edge after reset.
Result (2026-12-22): PASS — all 70 cycles of all 9 traces (spill, stream,
fall-through, PipeValid, PipeReady, Buffer default, Buffer valid+ready,
Delay(1), Delay(3)) match exactly. Directed plus randomized tests against an
independent golden queue model (10 configurations x 4 seeds x 408 cycles)
cover the contracts beyond the fixture.

The new control-only blocks also pass directed and randomized golden tests:
fork covers 606 three-output cycles plus a three-cycle `N=1` case, and join
covers 816 three-input cycles. Their emitted-SV tests compare the same-cycle
bundles for `N=3` over 262 fork cycles and 272 join cycles; both Verilator and
Icarus pass. This establishes the signal-model golden contracts and
CL/emitted-SV agreement; the new fork/join cases have not been replayed directly
against the pinned upstream RTL.

## Source, license, attribution

Mixed-license file; split per component (file level, not blanket
MIT-OR-Apache):

- `SpillRegisterCL`, `StreamRegisterCL`, `FallThroughRegisterCL`: translated
  from PULP `common_cells` (`src/cc_spill_register.sv`,
  `src/cc_spill_register_flushable.sv`, `src/cc_stream_register.sv`,
  `src/cc_fall_through_register.sv` over `src/cc_fifo.sv` Depth=1
  FallThrough=1), revision `7bc4cf929b4140a340bc485cd39cb821e8fac9ed`.
  Copyright 2018-2022 ETH Zurich and University of Bologna. Licensed under
  the Solderpad Hardware License, Version 0.51 (SHL-0.51); the license
  preamble elects Apache License 2.0 terms, and this translation is
  redistributed under Apache-2.0 with this notice retained. No MIT grant is
  claimed for it.
- `StreamForkCL` and static `StreamJoinCL`: translated from PULP
  `src/cc_stream_fork.sv` and the all-input wrapper in `src/cc_stream_join.sv`,
  revision `7bc4cf929b4140a340bc485cd39cb821e8fac9ed`. Copyright 2018 ETH
  Zurich and University of Bologna (fork); copyright 2020 ETH Zurich and
  University of Bologna (join). SHL-0.51 permits the Licensee to elect
  Apache-2.0; these translations explicitly make that election, retain the
  changed-file notice, and claim no MIT grant. Full license text:
  [`licenses/SHL-0.51.txt`](licenses/SHL-0.51.txt).
- `PipeValidCL`, `PipeReadyCL`, `BufferCL`, `BufferValidReadyCL`, `DelayCL`:
  translated from LiteX `litex/soc/interconnect/stream.py` (`PipeValid`,
  `PipeReady`, `Buffer`, `Delay`), revision
  `0795032fce382837c6c8b27ab08e0ea2bf26ecea`. Copyright (c) 2015 Sebastien
  Bourdeauducq, 2015-2020 Florent Kermarrec, 2018 Tim 'mithro' Ansell; LiteX
  copyright Enjoy-Digital & LiteX developers.
  SPDX-License-Identifier: BSD-2-Clause; this translation retains that
  notice and is redistributed under BSD-2-Clause. No MIT grant is claimed.

## Usage

Illustrative, adapted from the harness in `tests/elastic.rs` (external
callers driven via `tick_parts`; in a model, bind the producer/consumer
components' callers the same way):

```rust
use ratchet::{bind, Caller, Sim};
use ratchet_stdlib::elastic::{BufferValidReadyCL, SpillRegisterCL};

let mut sim = Sim::new();
let comp = sim.add(SpillRegisterCL::<u64>::construct());
let mut enq = Caller::unbound();
let mut deq = Caller::unbound();
let mut peek = Caller::unbound();
bind(&mut enq, &comp, SpillRegisterCL::<u64>::enq_ref());
bind(&mut deq, &comp, SpillRegisterCL::<u64>::deq_ref());
bind(&mut peek, &comp, SpillRegisterCL::<u64>::peek_ref());
let enq_id = sim.declare_external(&enq);
let deq_id = sim.declare_external(&deq);
let peek_id = sim.declare_external(&peek);
// Per cycle, at each interface's schedule position:
//   ready_o = enq.rdy();  if valid_i { enq.try_call(data_i); }
//   peeked  = peek.try_call(());            // Some iff valid_o
//   if ready_i { dequeued = deq.try_call(()); }

// BufferValidReadyCL instead constructs into the Sim and exposes callers:
let top = BufferValidReadyCL::<u64>::construct(&mut sim);
let enq2 = top.borrow().enq.clone();
let deq2 = top.borrow().deq.clone();
let peek2 = top.borrow().peek.clone();
```
