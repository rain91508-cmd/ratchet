# Width conversion (`ratchet_stdlib::gearbox`)

LiteX `stream.Gearbox`, `stream.Pack`, and `stream.Converter`'s up-converter
(`_UpConverter`), translated to Ratchet CL.
Source: `crates/ratchet-stdlib/src/gearbox.rs`;
tests: `crates/ratchet-stdlib/tests/gearbox.rs`. Beat type `PacketBeat` is
from `ratchet_stdlib::packet`.

Ready classes used in this library: **E** = cycle-exact against the original
under the call mapping below, ready waveform included (combinational refill
ready, where present, is carried by the consumer-before-producer schedule
edge); **P** = data/framing exact but ready waveform differs (masked). All
three blocks here are E (Pack/UpConverter under the idle-flag assumption
below).

## Components

| Component | Parameters | Capacity | Latency | Throughput | Class |
|---|---|---|---|---|---|
| `GearboxCL<I_DW, O_DW, LCM, MSB_FIRST>` | `const I_DW, O_DW, LCM: usize`, `const MSB_FIRST: bool` | `LCM`-bit circular shift register; usable headroom limited by ready rule below | output valid once `level >= O_DW` (variable, ratio-dependent) | up to 1 in + 1 out / cycle, bit-rate limited by `level` | E |
| `PackCL<T, P, N, REVERSE>` | `T, P: Copy + TraceValue + 'static`, `const N: usize >= 1`, `const REVERSE: bool` | 1 output beat of `N` chunks (accumulating) | output valid the cycle after the `N`-th / `last` input beat is accepted (registered strobe) | 1 input/cycle while accumulating; 1 output per `N` (or fewer, on `last`) inputs | E* |
| `UpConverterCL<FROM, TO, RATIO, REVERSE>` | `const FROM, TO, RATIO: usize`, `const REVERSE: bool`; `TO = FROM * RATIO`, `RATIO >= 2` | 1 output word of `RATIO` input beats | as `PackCL` | as `PackCL` with `N = RATIO` | E* |

\* E under the idle-`first`/`last`-low assumption (see quirks).
All use `construct() -> Self` passed to `sim.add(...)`.

## Interface contract

`enq`/`deq`/`peek` map `valid`/`ready` as in `elastic`: producer attempt is
`valid`, accepted `try_call` (`Some`) is `ready`; `peek()` ready/returns the
head beat without claiming it (still returns it in a cycle where `deq` also
claims it); consumer `deq` attempt is downstream `ready`. Bind callers to
`<Comp>::enq_ref()` / `deq_ref()` / `peek_ref()` (plus `level_ref()` for
`GearboxCL`).

### `GearboxCL<I_DW, O_DW, LCM, MSB_FIRST>` — E

Arbitrary-ratio gearbox over an `LCM`-bit shift register, where `LCM` is
upstream's `io_lcm`: `lcm(I_DW, O_DW)`, doubled if `io_lcm / I_DW < 2`, then
doubled again if (the possibly doubled) `io_lcm / O_DW < 2`. It is an
explicit const generic because `Bits<LCM>` state cannot spell the computed
width on stable Rust; `gearbox_lcm(i_dw, o_dw) -> usize` (const fn) computes
the required value and `construct` asserts equality (also `I_DW >= 1`,
`O_DW >= 1`). `MSB_FIRST` is upstream `msb_first` (default true upstream;
here explicit): when false, input and output words are bit-reversed at the
ports. `LCM <= 512` by the `Bits` width cap.

Callees: `enq(&mut self, msg: Bits<I_DW>)`, `deq(&mut self) -> Bits<O_DW>`,
`peek(&self) -> Bits<O_DW>`, query `level(&self) -> u32` (upstream internal
`level` signal). Beats are bare words: endpoint `first`/`last` are not
connected upstream (`source.first`/`last` undriven, sink framing ignored).

Contract, exactly upstream: `sink.ready = level < LCM - I_DW` (registered
level only — a same-cycle pop does not refill ready, and a beat that would
exactly fill the register is not accepted), `source.valid = level >= O_DW`,
`level` moves by `+I_DW` / `-O_DW` / `I_DW - O_DW` on push / pop / both.
Input beats land in successive `I_DW` slices from the top of the shift
register (`i_count` modulo `LCM / I_DW`), output beats read from successive
`O_DW` slices from the top (`o_count` modulo `LCM / O_DW`); circular bit
buffer, bit order preserved end to end (with `MSB_FIRST = false` port
reversals).

### `PackCL<T, P, N, REVERSE>` — E

Packs `N` input beats into one output beat with payload `[Option<T>; N]`
(upstream chunks `chunk0..chunkN-1`; `REVERSE` is upstream `reverse`,
filling chunk `N-1` first). Accumulation ends early on a `last` input beat.
`N = 1` is a 1-deep elastic register.

Callees: `enq(&mut self, msg: PacketBeat<T, P>)`,
`deq(&mut self) -> PacketBeat<[Option<T>; N], P>`,
`peek(&self) -> PacketBeat<[Option<T>; N], P>`.

`source.valid` is the registered `strobe_all`;
`sink.ready = !strobe_all | source.ready` (combinational refill). Output
`first`/`last` are the OR of the accumulated beats' flags. Param is
re-sampled on every accepted input beat, so output param is the last
accumulated beat's param. Chunks not written since reset are `None`
(upstream: reset-less stale/x data, masked); chunks written by an earlier
packet retain their stale value on an early-`last` packet, exactly as
upstream. No token count upstream: chunk validity beyond the accumulated
beats is the consumer's framing knowledge.

### `UpConverterCL<FROM, TO, RATIO, REVERSE>` — E

`stream.Converter(FROM, TO, reverse)` for `TO > FROM` with
`TO = FROM * RATIO`, `RATIO >= 2`, and `report_valid_token_count = true`:
packs `RATIO` `Bits<FROM>` beats into one `Bits<TO>` beat (chunk `i` at bits
`[i*FROM, (i+1)*FROM)`, or reversed chunk order with `REVERSE`), ending
early on `last`. `construct` asserts the parameter relations.

Callees: `enq(&mut self, msg: PacketBeat<Bits<FROM>>)` (param `()`),
`deq(&mut self) -> PacketBeat<Bits<TO>, u32>`,
`peek(&self) -> PacketBeat<Bits<TO>, u32>`. The upstream
`valid_token_count` payload field is carried in the output `param` slot:
number of input beats in this output word (slices at or beyond it are
stale/zero, masked by the count). Control, `first`/`last`, and refill ready
are as `PackCL`.

## Quirks / exclusions

- Idle-flag assumption (Pack/UpConverter): output `first`/`last` are reset
  by a transfer to the refill beat's flags, or 0 when no refill beat is
  accepted in the transfer cycle; upstream copies the sink `first`/`last`
  *signals* in that cycle, so this matches under the usual
  idle-`first`/`last`-low driving. This is the one masked-signal assumption
  behind the E classification.
- Identity converter (`FROM == TO`, latency 0) is a wire — bind directly.
  Down-converter / `Unpack` direction is not translated (deferred;
  combinational-output, wants its own P-class treatment).
- Gearbox ready is registered-level only: no same-cycle pop refill, and an
  exactly-filling beat is rejected (see contract) — size `LCM` via
  `gearbox_lcm`, do not hand-pick it.
- Reset is construction defaults / `Sim::tick_reset`: level/counts 0, no
  strobe, shift register zero (upstream reset-less; masked by `level` until
  written).

## Equivalence

Judge: stimulus replay against the originals, fixtures in
`tests/gearbox.rs`: LiteX Verilog generated by Migen
`migen.fhdl.verilog.convert()` at the pinned revision — Gearbox (8->12
msb-first, 12->8 lsb-first, 10->2 lsb-first, 3->5 msb-first), Pack `n = 3`
both chunk orders (payload `data[7:0]`, param `tag[3:0]`), Converter 8->24
both chunk orders with token count — simulated with Icarus Verilog under
valid-hold stimulus with directed + seeded-random ready patterns, sampled
before each clock edge after reset. Replay compares ready/valid/data/framing
cycle by cycle (stale Pack chunks and UpConverter slices beyond the token
count masked, as documented). Directed plus randomized tests against
independent golden models cover further ratios and packet shapes.
Result (2026-12-22, recorded in `tests/gearbox.rs`): PASS — Gearbox 8->12
msb-first, 12->8 lsb-first, 10->2 lsb-first, 3->5 msb-first, 240 cycles each
(sink stalls 89/150/203/15, push+pop same-cycle 12/22/15/65); Pack n=3 both
chunk orders 240 cycles each; Converter 8->24 both chunk orders 240 cycles
each (token counts 1/2/3 exercised), all matching cycle by cycle, ready
included.

Formal sequential equivalence (yosys `equiv_induct` of `ratchet-sv`-emitted
SV against the LiteX Verilog) was attempted and is blocked in the base
emitter: `GearboxCL`/`UpConverterCL` emission fails on `Bits<LCM>`/`Bits<TO>`
const-generic widths, `PackCL` on a named type-inference limit for the chunk
array. Replay is the judge; formal equivalence is a follow-up.

## Source, license, attribution

Translated from LiteX `litex/soc/interconnect/stream.py` (`Gearbox`, `Pack`,
`_UpConverter`, `Converter`), revision
`0795032fce382837c6c8b27ab08e0ea2bf26ecea`. Copyright (c) 2015 Sebastien
Bourdeauducq, 2015-2020 Florent Kermarrec, 2018 Tim 'mithro' Ansell; LiteX
copyright Enjoy-Digital & LiteX developers.
SPDX-License-Identifier: BSD-2-Clause; this translation retains that notice
and is redistributed under BSD-2-Clause. No MIT grant is claimed for it
(file level; not blanket MIT).

## Usage

Illustrative, adapted from the harnesses in `tests/gearbox.rs`:

```rust
use ratchet::{bind, Bits, Caller, Sim};
use ratchet_stdlib::gearbox::{gearbox_lcm, GearboxCL, PackCL, UpConverterCL};
use ratchet_stdlib::packet::PacketBeat;

// Gearbox 8 -> 12, msb-first. LCM must equal gearbox_lcm(8, 12).
const LCM: usize = gearbox_lcm(8, 12);
let mut sim = Sim::new();
let comp = sim.add(GearboxCL::<8, 12, LCM, true>::construct());
let mut enq = Caller::unbound();
bind(&mut enq, &comp, GearboxCL::<8, 12, LCM, true>::enq_ref());
sim.declare_external(&enq);
let mut deq = Caller::unbound();
bind(&mut deq, &comp, GearboxCL::<8, 12, LCM, true>::deq_ref());
sim.declare_external(&deq);
let mut peek = Caller::unbound();
bind(&mut peek, &comp, GearboxCL::<8, 12, LCM, true>::peek_ref());
sim.declare_external(&peek);
let mut level = Caller::unbound();
bind(&mut level, &comp, GearboxCL::<8, 12, LCM, true>::level_ref());
sim.declare_external(&level);
// enq.try_call(Bits::<8>::from_u64(v)) Some iff level < LCM - 8 at cycle
// start; deq.try_call(()) Some(Bits<12>) iff level >= 12.

// Pack 3 beats (payload u64, param u64), forward chunk order.
let pack = sim.add(PackCL::<u64, u64, 3, false>::construct());
let mut p_enq = Caller::unbound();
bind(&mut p_enq, &pack, PackCL::<u64, u64, 3, false>::enq_ref());
sim.declare_external(&p_enq);
let mut p_deq = Caller::unbound();
bind(&mut p_deq, &pack, PackCL::<u64, u64, 3, false>::deq_ref());
sim.declare_external(&p_deq);
// p_enq.try_call(PacketBeat::new(first, last, data, tag));
// p_deq.try_call(()) -> PacketBeat<[Option<u64>; 3], u64> once packed.

// Up-convert 8 -> 24 (RATIO=3), forward chunk order.
let up = sim.add(UpConverterCL::<8, 24, 3, false>::construct());
let mut u_enq = Caller::unbound();
bind(&mut u_enq, &up, UpConverterCL::<8, 24, 3, false>::enq_ref());
sim.declare_external(&u_enq);
let mut u_deq = Caller::unbound();
bind(&mut u_deq, &up, UpConverterCL::<8, 24, 3, false>::deq_ref());
sim.declare_external(&u_deq);
// u_enq.try_call(PacketBeat::no_param(first, last, Bits::<8>::from_u64(v)));
// u_deq.try_call(()) -> PacketBeat<Bits<24>, u32>, param = token count.
```
