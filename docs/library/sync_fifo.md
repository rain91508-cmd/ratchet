# Synchronous FIFOs (`ratchet_stdlib::sync_fifo`)

Amaranth `SyncFIFO` / `SyncFIFOBuffered` translated to Ratchet CL.
Source: `crates/ratchet-stdlib/src/sync_fifo.rs`;
tests: `crates/ratchet-stdlib/tests/sync_fifo.rs`.

Ready classes used in this library: **E** = cycle-exact against the original
under the call mapping below, ready waveform included; **P** = data exact but
ready waveform differs (masked). Both blocks here are registered-ready on
both sides with no same-cycle refill, and replay compares `w_rdy`/`r_rdy`
exactly — E class (the header does not use the E/P label; classification is
by the replay contract).

## Components

| Component | Parameters | Capacity | Latency (write to readable) | Throughput | Class |
|---|---|---|---|---|---|
| `SyncFifoCL<T, DEPTH>` | `T: Copy + TraceValue + 'static`, `const DEPTH: usize` | `DEPTH` | 1 cycle | 1 write + 1 read / cycle | E |
| `SyncFifoBufferedCL<T, DEPTH>` | same | `DEPTH` | 2 cycles (`DEPTH >= 2`); 1 cycle at `DEPTH == 1` | 1 write + 1 read / cycle sustained | E |

`DEPTH` is any depth, including non-power-of-two and the degenerate
`DEPTH == 0` (never writable, never readable, level 0), matching Amaranth.
Payload is generic `T` where Amaranth has a `width`-bit word; use
`T = Bits<W>` for the literal form.

## Interface contract

Callees (bind a `Caller` to `<Comp>::enq_ref()` etc.):

| Callee | Amaranth signal | Meaning |
|---|---|---|
| `enq(&mut self, msg: T)` | `w_en` + `w_data`, gated by `w_rdy` | `try_call` is `Some` iff the write is accepted this cycle |
| `deq(&mut self) -> T` | `r_en`, gated by `r_rdy`, `r_data` | `Some(head)` iff the read is accepted this cycle |
| `peek(&self) -> T` | `r_data` while `r_rdy` (FWFT) | head word, no pop; not ready iff `!r_rdy` |
| `writable(&self) -> bool` | `w_rdy` | cycle-start registered value |
| `readable(&self) -> bool` | `r_rdy` | cycle-start registered value |
| `level(&self) -> u32` | `level` (= `w_level` = `r_level`) | unread entries, cycle-start value |

Both constructed with `construct() -> Self`, passed to `sim.add(...)`.

Exact ready semantics (the point of this translation): registered state
only, **no same-cycle refill in either direction**.

- `SyncFifoCL`: `writable = level != DEPTH`, `readable = level != 0`. A
  write to an empty FIFO is readable the next cycle, not the write cycle. A
  read from a full FIFO does not make it writable until the next cycle.
  Simultaneous accepted read+write (only strictly between empty and full)
  leaves `level` unchanged. FWFT: the head word is presented from storage
  (`peek`/`deq` return it in the call cycle) once `readable` is asserted.
- `SyncFifoBufferedCL`: inner FIFO of depth `DEPTH - 1` with a synchronous
  read port feeding a registered output word (`r_rdy` is itself a register).
  `writable` is `inner_level != DEPTH - 1` — inner occupancy only, exactly
  as upstream. Consequence: in the cycle after a write fills the inner FIFO
  while the output register is still empty, `writable` is low even though
  `level < DEPTH`; the prefetch frees the inner slot for the following
  cycle. A same-cycle pop does not refill writability. `DEPTH == 1` is the
  upstream special case (single register): write in cycle N, readable in
  N+1, writable again in N+2 if popped in N+1.
  `level = inner_level + readable` in all cases.

## Quirks / exclusions

- Caller-side readiness is not `w_rdy`/`r_rdy`: one transfer per cycle per
  interface is encoded with a pending slot, so `Caller::rdy()` (and a second
  `try_call` in the same cycle) falls after a successful transfer that
  cycle. The `writable()` / `readable()` / `level()` / `peek()` query
  callees preserve the Amaranth signal values for the whole cycle: they read
  registered state only, so calling them before or after an accepted
  `enq`/`deq` in the same cycle returns the same cycle-start value, and
  `peek()` after `deq()` still returns the word just popped. Acceptance is
  always decided by `try_call` itself.
- Reset: construction state is the reset state (empty, level 0);
  `tick_reset()` restores it. Storage contents are poison/uninit and only
  read under `readable`, matching the upstream reset-less `r_data` masking.
- No flush/clear callee.

## Equivalence

Judge: stimulus replay against the original Amaranth design generated to
Verilog (`amaranth.back.verilog.convert`, width 8, depths 1/4/5 sync and
1/2/4/5 buffered), simulated with Icarus Verilog; per-cycle stimulus and
expected `w_rdy`/`r_rdy`/`level`/`r_data` (masked when `!r_rdy`) embedded in
`tests/sync_fifo.rs` and replayed. Directed + randomized runs against an
independent golden model in the same test file cover further depths
(including 0, 2, 3) and payload types.
Result at landing: replay and golden-model tests pass in debug and release.

## Source, license, attribution

Translated from Amaranth HDL, `amaranth/lib/fifo.py` (classes `SyncFIFO`,
`SyncFIFOBuffered`), BSD-2-Clause:

Copyright (C) 2019-2023 Amaranth HDL contributors

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are met:
(1) Redistributions of source code must retain the above copyright notice,
this list of conditions and the following disclaimer. (2) Redistributions in
binary form must reproduce the above copyright notice, this list of
conditions and the following disclaimer in the documentation and/or other
materials provided with the distribution. THIS SOFTWARE IS PROVIDED BY THE
COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND ANY EXPRESS OR IMPLIED
WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES OF
MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO
EVENT SHALL THE COPYRIGHT OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT,
INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES
(INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES;
LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND
ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF
THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

This file therefore stays BSD-2-Clause at file level; it is not covered by a
blanket MIT grant. SPDX-License-Identifier: BSD-2-Clause.

## Usage

Illustrative, adapted from the harness in `tests/sync_fifo.rs`:

```rust
use ratchet::{bind, Bits, Caller, CompHandle, Sim};
use ratchet_stdlib::sync_fifo::{SyncFifoBufferedCL, SyncFifoCL};

let mut sim = Sim::new();
let q: CompHandle<SyncFifoCL<Bits<8>, 4>> = sim.add(SyncFifoCL::construct());
let mut enq = Caller::unbound();
let mut deq = Caller::unbound();
let mut peek = Caller::unbound();
let mut level = Caller::unbound();
let mut writable = Caller::unbound();
let mut readable = Caller::unbound();
bind(&mut enq, &q, SyncFifoCL::<Bits<8>, 4>::enq_ref());
bind(&mut deq, &q, SyncFifoCL::<Bits<8>, 4>::deq_ref());
bind(&mut peek, &q, SyncFifoCL::<Bits<8>, 4>::peek_ref());
bind(&mut level, &q, SyncFifoCL::<Bits<8>, 4>::level_ref());
bind(&mut writable, &q, SyncFifoCL::<Bits<8>, 4>::writable_ref());
bind(&mut readable, &q, SyncFifoCL::<Bits<8>, 4>::readable_ref());
sim.declare_external(&enq);
sim.declare_external(&deq);
sim.declare_external(&peek);
sim.declare_external(&level);
sim.declare_external(&writable);
sim.declare_external(&readable);
// Per cycle: enq.try_call(word) is Some iff accepted (w_rdy);
// deq.try_call(()) is Some(head) iff accepted (r_rdy);
// writable/readable/level queries return cycle-start values all cycle.

// Buffered form, same callees:
let q2: CompHandle<SyncFifoBufferedCL<u64, 4>> =
    sim.add(SyncFifoBufferedCL::construct());
```
