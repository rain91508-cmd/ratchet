# Flagship FIFOs (`ratchet_stdlib::fifo_flagship`)

PULP `common_cells` `cc_fifo` / `cc_stream_fifo` and OpenTitan
`prim_fifo_sync`, translated to Ratchet CL.
Source: `crates/ratchet-stdlib/src/fifo_flagship.rs`;
tests: `crates/ratchet-stdlib/tests/fifo_flagship.rs`.

Ready classes used in this library: **E** = cycle-exact against the original
under the call mapping below, ready waveform included; **P** = data exact but
ready waveform differs (masked in replay). All blocks here are E except the
explicitly named `PrimFifoPassthroughCL` (P).

## Components

| Component | Parameters | Capacity | Latency | Ready | Class |
|---|---|---|---|---|---|
| `CcFifoCL<T, DEPTH>` | `T: Copy + TraceValue + 'static`, `const DEPTH: usize >= 1` | `DEPTH` | 1 (push readable next cycle) | `full_o = count == DEPTH`, state only | E |
| `CcFifoFallThroughCL<T, DEPTH>` | same | `DEPTH` | 0 into empty (fall-through) | as `CcFifoCL` | E |
| `CcStreamFifoCL<T, DEPTH>` | same | `DEPTH` | 1 | `ready_o = count < DEPTH`, state only | E |
| `CcStreamFifoFallThroughCL<T, DEPTH>` | same | `DEPTH` | 0 into empty | as `CcStreamFifoCL` | E |
| `PrimFifoSyncCL<W, DEPTH, PASS, OUTPUT_ZERO, SECURE>` | `const W: usize`, `const DEPTH: usize`, `const PASS: bool`, `const OUTPUT_ZERO: bool`, `const SECURE: bool` | `DEPTH` | 1, or 0 into empty if `PASS` | `wready_o = count < DEPTH` (+ under-reset gate) | E for `DEPTH >= 1` |
| `PrimFifoPassthroughCL<W>` | `const W: usize` | 0 (no storage) | 0 | `enq` always accepted; `wready()` cannot reflect `rready_i` | P |

Throughput is 1 push + 1 pop per cycle (subject to full/empty) for the
storage forms. Depth is arbitrary, not just power-of-two.
`PrimFifoSyncCL<W, DEPTH, PASS, OUTPUT_ZERO, SECURE>` maps upstream
`Width`/`Depth`/`Pass`/`OutputZeroIfEmpty`/`Secure` to
`W`/`DEPTH`/`PASS`/`OUTPUT_ZERO`/`SECURE` respectively — note `DEPTH`
precedes `PASS` here, unlike the upstream parameter order
(`Width/Pass/Depth/OutputZeroIfEmpty/Secure`); payload is
`Bits<W>` (not generic `T`) because `OutputZeroIfEmpty` and the stale-storage
`rdata_o` need a concrete zero. `NeverClears` is not a parameter: it only
asserts `clr_i` stays low, so leaving `clr()` unused is the same design.

## Interface contract

Callees (bind a `Caller` to `<Comp>::enq_ref()` etc.; all blocks use
`construct() -> Self` passed to `sim.add(...)`). A transfer happens iff the
`try_call` is `Some` that cycle. `peek` does not claim the head, so it still
returns the head in a cycle where `deq` also claims it, and is not ready
exactly when the output-valid signal is low. Status queries read registered
state (plus, in fall-through forms, this cycle's claimed push).

Common: `enq(&mut self, msg)`, `deq(&mut self) -> _`, `peek(&self) -> _`
(payload `T`, or `Bits<W>` for the prim forms).

- `CcFifoCL` / `CcFifoFallThroughCL`: `flush(&mut self)`, `clr(&mut self)`,
  `usage(&self) -> u32`, `full(&self) -> bool`, `empty(&self) -> bool`.
- `CcStreamFifoCL` / `CcStreamFifoFallThroughCL`: `flush`, `clr`, `usage`,
  plus `ready(&self) -> bool` / `valid(&self) -> bool` instead of
  `full()`/`empty()` (ready/valid wrapper over the same core:
  `ready_o = !full_o`, `valid_o = !empty_o`).
- `PrimFifoSyncCL`: `clr(&mut self)`, `wready(&self) -> bool`,
  `rvalid(&self) -> bool`, `rdata(&self) -> Bits<W>`,
  `full(&self) -> bool`, `depth(&self) -> u32`, `err(&self) -> bool`.
  No `flush`.
- `PrimFifoPassthroughCL`: `wready`, `rvalid`, `full`, `depth`, `err`
  (no `clr`, no `rdata`).

`cc_fifo` / `cc_stream_fifo` contract: **no push-when-full, even with a
same-cycle pop** — the pop frees the slot only from the next cycle.
Simultaneous accepted push+pop (only strictly between empty and full, or
fall-through) leaves `usage_o` unchanged. Non-fall-through (`enq` is
`vis = pipe`): `empty_o = count == 0`, stream `valid_o = count > 0`.
Fall-through (`enq` is `vis = bypass`): `empty_o = count == 0 && !push_i`,
stream `valid_o = count > 0 || valid_i` — combinational in the push claim,
so `empty()`/`valid()`/`peek()`/`deq()` are downstream-position
observations: query them after the producer's attempt in the cycle. A push
into an empty FIFO popped the same cycle passes through and is not stored
(`usage_o` stays 0); unpopped, it is stored. `usage_o` is the registered
count (cycle-start; same-cycle push/pop does not move it until next cycle).

`prim_fifo_sync` contract: `wready_o = count < DEPTH` (plus under-reset
gate), no push-when-full even with same-cycle pop, in both the `DEPTH == 1`
singleton and general form. `PASS = true` is fall-through:
`rvalid_o = count > 0 || wvalid_i`, `rdata_o` presents `wdata_i` when empty
and a push is claimed; same-cycle pop consumes without storing.
`PASS = false`: `rvalid_o = count > 0`, push readable next cycle. `enq` is
`vis = bypass` in both forms; with `PASS = false` no output depends
combinationally on the push, but the schedule edge remains (timing-closure
note, not observable).

## Quirks / exclusions

- `DEPTH >= 1` for the storage forms (upstream asserts `Depth > 0`).
  `DEPTH == 0` here is a never-ready degenerate, not a wire: the
  pass-through generate branch is not translated. Upstream `prim_fifo_sync`
  `DEPTH == 0` is a pure wire, not expressible as a passive component;
  `PrimFifoPassthroughCL` is the P-class approximation, named as such:
  `enq` always accepted and visible to same-cycle `deq`/`peek`, but a beat
  not popped that cycle is dropped, and `wready()` cannot reflect
  `rready_i`. Prefer binding producer directly to consumer.
- `PrimFifoSyncCL` `DEPTH >= 2` replicates the upstream **under-reset
  cycle**: first cycle after construction / `tick_reset`,
  `wready_o = rvalid_o = 0` and no transfer is accepted; normal operation
  starts the following cycle. `DEPTH == 1` has no under-reset cycle.
- `flush()`/`clr()` are synchronous clear claims: pointers/count reset at
  the edge, same-cycle push discarded, same-cycle pop still returns the
  head. Upstream `clr_i` additionally zeroes memory — unobservable under
  empty masking and not replicated for generic `T`, so `clr()` and `flush()`
  are observably identical in the cc forms. Prim `clr()` discards the
  same-cycle push from the queue but still writes it to storage, as
  upstream, so stale `rdata()` matches.
- `rdata()` is the unmasked `rdata_o` wire: head word, fall-through
  `wdata_i`, or when empty zero if `OUTPUT_ZERO`, else the stale storage
  word at the read pointer (zero before first write; upstream storage is
  reset-less, so that word is `x` there and 0 here, masked by
  `rvalid_o = 0`). One masked exception: under-reset cycle with `PASS` and
  a push attempted, upstream `rdata_o` shows `wdata_i` combinationally
  while `rdata()` here shows zero/stale (`rvalid_o = 0` masks both).
  `peek()` is the masked form: ready iff `rvalid_o`.
- `SECURE = true`: duplicated inverted occupancy shadow; `err()` is the
  registered mismatch, gated by `SECURE`. Without fault injection — for
  which CL has no port — `err()` is always false and behavior identical;
  the fault-injection surface is the documented exclusion.
- Reset is construction defaults / `Sim::tick_reset` (empty; plus prim
  under-reset cycle); the SV async active-low `rst_ni` has no separate port.

## Equivalence

Judge: stimulus replay against the unmodified original SystemVerilog,
simulated with Verilator 5.020 (`--binary --timing`; 2-state). 220 cycles per
configuration, directed fill/full-push-with-pop/drain/flush/clr plus
seeded-random; fixtures embedded in `tests/fifo_flagship.rs`:
`cc_fifo` FallThrough 0/1 Depth 4, `cc_stream_fifo` FallThrough 0 Depth 2 /
1 Depth 4, `prim_fifo_sync` Depth 4 Pass 1 OutputZero 1, Depth 4 Pass 0
OutputZero 0, Depth 1 Pass 1 OutputZero 1 Secure 1, Depth 1 Pass 0
OutputZero 0, Depth 2 Pass 1 OutputZero 0 Secure 1, Depth 0 Pass 1
(passthrough, P-class checks only). Directed + randomized golden-model runs
and sched-seed invariance cover further depths and payload types.

Formal judge (stronger, where it closes): emitted to SystemVerilog with the
in-tree `ratchet-sv` single-component emitter, proved sequentially
equivalent to the unmodified original SV (yosys-slang frontend) by
k-induction (SymbiYosys + Bitwuzla) with state-correspondence invariants.
Proved: `cc_fifo` FallThrough 0/1 Depth 4; `prim_fifo_sync` Depth 4 Pass 1
OutputZero 1, Depth 4 Pass 0 OutputZero 0, Depth 2 Pass 1 OutputZero 0
Secure 1, Depth 1 Pass 0 OutputZero 0 (all Width 8). Miter caveats are
exactly the documented masked exceptions (under-reset window / unmasked
`rdata_o` compares). `cc_stream_fifo` is replay-proved; Depth 0 passthrough
is P-class, replay-checked only. Emission note: `PrimFifoSyncCL` was emitted
from a monomorphized copy (`W = 8` literal); `CcFifoCL` emitted directly.
Result at landing: formal proofs pass, replay and golden-model tests pass in
debug and release.

## Source, license, attribution

Mixed-license file; split per component (file level; not blanket
MIT-OR-Apache):

- `CcFifoCL`, `CcFifoFallThroughCL`, `CcStreamFifoCL`,
  `CcStreamFifoFallThroughCL`: translated from PULP `common_cells`
  (`src/cc_fifo.sv`, `src/cc_stream_fifo.sv`), revision
  `7bc4cf929b4140a340bc485cd39cb821e8fac9ed`. Copyright 2018/2020 ETH Zurich
  and University of Bologna. Licensed under the Solderpad Hardware License,
  Version 0.51 (SHL-0.51); the license preamble elects Apache License 2.0
  terms, and this translation is redistributed under Apache-2.0 with this
  notice retained. No MIT grant is claimed for it.
- `PrimFifoSyncCL`, `PrimFifoPassthroughCL`: translated from OpenTitan
  `prim_fifo_sync` (with `prim_fifo_sync_cnt`), revision
  `f23c56c786f4fa53ddcfa3e4bf976edbf3dcc7f7`. Copyright lowRISC contributors
  (OpenTitan project). SPDX-License-Identifier: Apache-2.0. No MIT grant is
  claimed.

## Usage

Illustrative, adapted from the harnesses in `tests/fifo_flagship.rs`:

```rust
use ratchet::{bind, Caller, Sim};
use ratchet_stdlib::fifo_flagship::{CcFifoCL, PrimFifoSyncCL};

let mut sim = Sim::new();
let q = sim.add(CcFifoCL::<u32, 4>::construct());
let mut enq = Caller::unbound();
let mut deq = Caller::unbound();
let mut peek = Caller::unbound();
let mut flush = Caller::unbound();
let mut clr = Caller::unbound();
let mut usage = Caller::unbound();
let mut full = Caller::unbound();
let mut empty = Caller::unbound();
bind(&mut enq, &q, CcFifoCL::<u32, 4>::enq_ref());
bind(&mut deq, &q, CcFifoCL::<u32, 4>::deq_ref());
bind(&mut peek, &q, CcFifoCL::<u32, 4>::peek_ref());
bind(&mut flush, &q, CcFifoCL::<u32, 4>::flush_ref());
bind(&mut clr, &q, CcFifoCL::<u32, 4>::clr_ref());
bind(&mut usage, &q, CcFifoCL::<u32, 4>::usage_ref());
bind(&mut full, &q, CcFifoCL::<u32, 4>::full_ref());
bind(&mut empty, &q, CcFifoCL::<u32, 4>::empty_ref());
sim.declare_external(&enq);
sim.declare_external(&deq);
sim.declare_external(&peek);
sim.declare_external(&flush);
sim.declare_external(&clr);
sim.declare_external(&usage);
sim.declare_external(&full);
sim.declare_external(&empty);
// enq.try_call(msg) is Some iff accepted (not full at cycle start);
// deq.try_call(()) is Some(head) iff accepted; peek likewise, no pop.

// Prim form: W=8, DEPTH=2, PASS=true, OUTPUT_ZERO=true, SECURE=false.
// Note the under-reset cycle: no transfer accepted in cycle 0.
let p = sim.add(PrimFifoSyncCL::<8, 2, true, true, false>::construct());
let mut p_enq = Caller::unbound();
let mut p_deq = Caller::unbound();
bind(&mut p_enq, &p, PrimFifoSyncCL::<8, 2, true, true, false>::enq_ref());
bind(&mut p_deq, &p, PrimFifoSyncCL::<8, 2, true, true, false>::deq_ref());
sim.declare_external(&p_enq);
sim.declare_external(&p_deq);
```
