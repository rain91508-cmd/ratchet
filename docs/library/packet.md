# Packet streams (`ratchet_stdlib::packet`)

LiteX `packet.Arbiter`, `packet.Dispatcher`, and `packet.PacketFIFO` (over
`stream.SyncFIFO` / Migen `genlib.fifo`), translated to Ratchet CL.
Source: `crates/ratchet-stdlib/src/packet.rs`;
tests: `crates/ratchet-stdlib/tests/packet.rs`.

Ready classes used in this library: **E** = cycle-exact against the original
under the call mapping below, ready waveform included; **P** = presented
beat/grant/route/transfer cycles exact under valid-hold, but input `ready`
waveform differs (masked in replay). Arbiter and dispatcher are P;
`PacketFifoCL` is E. The header transforms are listed separately as **CL↔SV**:
their validation compares Ratchet CL with emitted SystemVerilog, not with the
LiteX source RTL.

## Components

| Component | Parameters | Capacity | Latency | Class |
|---|---|---|---|---|
| `PacketArbiterCL<T, P, N>` | `T, P: Copy + TraceValue + 'static`, `const N: usize >= 1` | 1 holding slot per master | grant switch: 1 cycle; reset grant 0 can transfer in cycle 0; granted beat presented same cycle it lands in slot | P |
| `PacketDispatcherCL<T, P, N, ONE_HOT>` | `T, P` as above, `const N: usize >= 1`, `const ONE_HOT: bool` | 1 input holding slot | beat presented on routed output same cycle it lands in slot; route locks at first-beat edge | P |
| `PacketFifoCL<T, P, PAYLOAD_DEPTH, PARAM_DEPTH, BUFFERED>` | `T, P` as above, `const PAYLOAD_DEPTH: usize`, `const PARAM_DEPTH: usize`, `const BUFFERED: bool` | payload `PAYLOAD_DEPTH` (+1 if buffered, depth >= 2); param `PARAM_DEPTH + 1` internal; payload depth 0 is degenerate (see below) | packet readable only after whole packet arrives; then inner-FIFO latency (see below) | E |
| `PacketizerCL<DATA_BITS, PARAM_BITS, HEADER_BYTES, FIELDS, WITH_KEEP, WITH_FIRST, WITH_ERROR>` | byte-aligned `DATA_BITS` (8–512), `PARAM_BITS` (1–512), `HEADER_BYTES` (1–512), fixed `FIELDS` count and signal flags | saved data tail for unaligned headers | one input/output step per cycle | CL↔SV |
| `DepacketizerCL<DATA_BITS, PARAM_BITS, HEADER_BYTES, FIELDS, WITH_KEEP, WITH_ERROR>` | same widths/layout and keep/error flags; no `WITH_FIRST` | saved data tail for unaligned headers | one input/output step per cycle | CL↔SV |

Throughput: 1 beat/cycle in and out for all three (subject to grant/route
and FIFO full/empty). All use `construct() -> Self` passed to `sim.add(...)`.
The header transforms also accept one `step(PacketHeaderCycle)` call per
cycle; that call returns the ready/valid wires for the current cycle.

Beat type: `PacketBeat<T, P = ()> { first: bool, last: bool, payload: T,
param: P }`, with `PacketBeat::new(first, last, payload, param)` and
`PacketBeat::no_param(first, last, payload)` (for `P = ()`). `payload` is
the payload layout as one generic value (struct / `Bits<W>` for multi-field);
`param` likewise (`P = ()` when no params; upstream's 1-bit dummy param in
`PacketFIFO` is behaviourally identical).

## Interface contract

`valid`/`ready` map onto call attempts: `valid` = producer attempts `enq`
that cycle, `ready` = attempt accepted; `valid_o`/data = `peek()` ready /
returns head beat (still returned in a cycle where `deq` also claims it);
downstream `ready` = consumer attempts `deq`. Framing is **not** validated,
exactly as upstream: packet state derives from accepted beats (`Status`:
`ongoing`/`first` registers), never from the presented `first` field, which
is carried through untouched. A beat with `last = 1` ends a packet wherever
it occurs; a packet with no `last` beat locks the arbiter/dispatcher (and
never becomes readable in `PacketFifoCL`) indefinitely, as in the originals.

### `PacketArbiterCL` — P

Packet-locked round-robin mux of `N` masters onto one output. Grant is a
register (reset 0): holds while the granted master is `ongoing` —
presenting a beat, or mid-packet with `valid` dropped between beats — and
otherwise moves at the clock edge to the next requesting master in cyclic
order after the current grant (Migen `RoundRobin` `SP_WITHDRAW`; current
grant not re-selected while idle). Request is
`Status.ongoing = (valid | ongoing_q) & ~last_accepted`, so the grant can
switch at the edge ending a packet to a master requesting during that
last-beat cycle; a newly requesting master is granted from the next cycle.
Only the granted master's beat is presented.

Callees: `enq(&mut self, idx: usize, msg: PacketBeat<T, P>)` family — bind
master `i` to `PacketArbiterCL::<T, P, N>::enq_ref(i)`;
`deq(&mut self) -> PacketBeat<T, P>`; `peek(&self) -> PacketBeat<T, P>`;
query `grant(&self) -> u32`.

P reason: upstream `master.ready = slave.ready` for the granted master is a
wire a passive component cannot reproduce. Each master has a 1-deep holding
slot: `enq[i]` accepted whenever slot `i` is free, regardless of grant or
downstream ready, and the beat is then committed (cannot be withdrawn,
where upstream a master may drop `valid` before grant). Under valid-hold,
presented beat, grant sequence, and transfer cycles are cycle-exact; only
per-master `ready` differs (asserted earlier, into the slot).

### `PacketDispatcherCL` — P

Packet-locked demux of one input onto `N` outputs. `sel` is presented each
cycle with `set_sel(&mut self, sel: u32)` (binary index, or one-hot when
`ONE_HOT`). Route is the live `sel` until the first beat of a packet is
presented: at that edge the route locks (`sel_ongoing`/`sel_locked`) and is
held until the `last` beat is accepted, ignoring `sel` changes mid-packet
and while the first beat stalls downstream. A single-beat packet (`last`
accepted on the first beat) never locks. Locking keys on the derived
`Status.first` register, not the presented `first` field.

Callees: `set_sel(&mut self, sel: u32)`; `enq(&mut self, msg:
PacketBeat<T, P>)`; `deq(&mut self, idx: usize) -> PacketBeat<T, P>` and
`peek(&self, idx: usize) -> PacketBeat<T, P>` families — bind output `i` to
`deq_ref(i)` / `peek_ref(i)`; query `route(&self) -> u32`. (`sink_invalid`
is an internal `#[once]` block, not a callee to bind.)

Invalid `sel` (binary `>= N`, one-hot zero/multi-hot/out-of-range) routes to
upstream's `default` case: `master.ready = 1` with no slave valid — the
packet is **sunk** (accepted and dropped, beat by beat, route locked for the
whole packet), not blocked; replicated exactly. Exception: `N = 1` binary
connects master to the single slave and ignores `sel` entirely
(`set_sel` likewise ignores its argument).

P reason: upstream `master.ready` is the selected slave's `ready` (or 1 for
invalid `sel`) combinationally. Here `enq` deposits into a 1-deep holding
slot whenever free; `deq[i]`/`peek[i]` present the held beat only on the
routed output; an invalid-route beat is sunk internally in the cycle it is
presented. Under valid-hold, presented beats per output, route locking, sink
cycles, and transfer cycles are cycle-exact; only input `ready` differs.
Contract difference: `set_sel` must be called in every cycle a beat is
presented unlocked (upstream `sel` is a wire, always driven); if omitted the
beat blocks unlocked until a `sel` is presented, rather than routing by a
stale value. While locked, `set_sel` may be omitted or present anything.

### `PacketFifoCL` — E

Payload FIFO plus param FIFO. Every accepted beat enqueues its payload beat
(`first`/`last`/`payload`); param enqueued only on the accepted `last` beat,
so output presents a packet's beats only once the whole packet (and param)
has arrived: output `valid` is the param FIFO's readable, param head
presented with every beat of the packet, param pops on the `last` beat's
transfer. Internal param FIFO depth is `PARAM_DEPTH + 1` (upstream `+1`).
Sink `ready` requires **both** FIFOs writable even on non-`last` beats. The
phantom-packet gating is replicated: both writes happen only on an accepted
`enq`, so a stalled `last` beat does not re-enqueue its param every cycle.

Callees: `enq(&mut self, msg: PacketBeat<T, P>)`,
`deq(&mut self) -> PacketBeat<T, P>`, `peek(&self) -> PacketBeat<T, P>`,
queries `payload_level(&self) -> u32` and `param_level_query(&self) -> u32`
(inner FIFO levels). `peek`/`deq` readiness is param-readable **and**
payload-readable; upstream output `valid` is param-readable alone, and the
two coincide on every reachable state, including malformed framing.

Inner FIFOs are LiteX `stream.SyncFIFO` semantics (differ from the Amaranth
FIFOs in `sync_fifo` in buffered/depth-1 cases, hence implemented here):

- depth >= 2, `BUFFERED = false`: Migen `SyncFIFO` (FWFT),
  writable = `level < depth`, readable = `level > 0`, registered state only,
  no same-cycle refill; write readable next cycle.
- depth >= 2, `BUFFERED = true`: Migen `SyncFIFOBuffered`, inner FIFO of
  the **full** depth (not depth-1 as Amaranth) plus registered output word;
  writable = `inner_level < depth`, total capacity depth+1, write readable
  two cycles later when empty.
- depth == 1 (either `BUFFERED`): LiteX wrapper substitutes `Buffer`
  (`PipeValid`): capacity 1, writable = `!valid | re` (combinational
  refill), readable = `valid`, latency 1. Applies to payload FIFO when
  `PAYLOAD_DEPTH == 1` and to param FIFO when `PARAM_DEPTH == 0`.
- `PAYLOAD_DEPTH == 0` (any `PARAM_DEPTH`/`BUFFERED`): upstream the
  payload FIFO is a wire, but gated by the param FIFO — `source.valid`
  is param-readable (resets 0), the wire ready is
  `source.valid & source.ready`, and the param enqueue is qualified by
  the wire ready, so the param FIFO can never fill and no beat ever
  transfers. Reproduced exactly, E-class: `enq` never ready,
  `peek`/`deq` never ready, levels stay 0. Not a passthrough; bind
  producer to consumer directly for depth-0 pass-through.

E-class: sink `ready` (including depth-1 refill ready), output
`valid`/data/framing/param, and transfer cycles are cycle-exact, `ready`
included in replay.

### `PacketizerCL` and `DepacketizerCL` — header transforms

The two blocks translate LiteX `packet.Packetizer` and `packet.Depacketizer`.
`PacketHeaderCycle<DATA_BITS, PARAM_BITS, FIELDS>` carries `sink_valid`, the
sink beat, `source_ready`, and a fixed-size array of field descriptors. Each
`PacketHeaderField::new(header_bit_offset, param_bit_offset, width_bits,
swap_field_bytes)` maps a packed parameter range to a header range. Offsets are
bit offsets; byte-swapped fields must have a byte-multiple width. Keep the
array ordered as LiteX's sorted field mapping and unchanged from cycle to
cycle. This explicit step input replaces LiteX's elaboration-time named
fields so the component can be specialized by the SV emitter.

Both blocks support aligned and unaligned header sizes. `WITH_KEEP` and
`WITH_ERROR` enable low-lane-first byte masks, shifted with payload data on
unaligned paths. With `WITH_KEEP = false`, payload is handled in whole words.
`PacketizerCL` prepends the parameter-derived header, and `WITH_FIRST = true`
drops beats outside a packet. With keep enabled, `last = true` and `keep = 0`
on the first beat expresses a header-only packet. For an aligned header,
Packetizer passes payload beats through after the header words, retaining
their `first`, `last`, and `param` fields; consequently `first` can be true on
the header and again on the first forwarded payload beat, matching LiteX.
`DepacketizerCL` captures the header fields into the output parameter and
removes the header bytes; header-only packets are dropped. `PacketHeaderResult`
contains the combinational sink-ready and source valid/beat for the current
cycle, before the accepted transfers commit at the edge.

Example field layout for one 24-bit parameter in the first three header bytes:

```rust
use ratchet_stdlib::packet::{PacketHeaderCycle, PacketHeaderField};

let field = PacketHeaderField::new(0, 0, 24, true);
let cycle: PacketHeaderCycle<32, 24, 1> = PacketHeaderCycle {
    sink_valid: true,
    sink: beat,
    source_ready: true,
    fields: [field],
};
// Call the component's step callee once per cycle with `cycle`.
```

## Quirks / exclusions

- `N = 1` arbiter upstream is a direct wire; here the same 1-deep slot
  (P-class), not a wire. `N = 0` not provided for arbiter or dispatcher
  (`construct` asserts `N >= 1`); dispatcher `N = 0` upstream leaves
  `master.ready` undriven-low.
- `PAYLOAD_DEPTH == 0` is the degenerate never-ready/never-valid
  composition above (upstream wire gated dead by the param FIFO), not
  excluded and not a passthrough.
- `BUFFERED = true` with `PAYLOAD_DEPTH >= 2` and `PARAM_DEPTH == 0` is
  excluded (`construct` asserts against it): param FIFO is then the depth-1
  `Buffer` (latency 1) while payload is buffered (latency 2), so upstream
  `source.valid` asserts a cycle before payload data is valid and presents
  the stale output register — not representable under masked-data discipline.
  All other combinations have param latency >= payload latency.
- Reset is construction defaults / `Sim::tick_reset`: grant 0, no lock,
  `first = 1`, FIFOs empty. No flush.

## Equivalence

Judge: stimulus replay against the originals, fixtures in `tests/packet.rs`:
LiteX Verilog generated by Migen `migen.fhdl.verilog.convert()` at the pinned
revisions (payload `data[7:0]`, param `tag[3:0]`; arbiter and dispatcher 3
ports, dispatcher binary and one-hot; PacketFIFO depths (4,2)
unbuffered/buffered and (1,0)), simulated with Icarus Verilog under
valid-hold packet stimulus with directed + seeded-random ready/`sel`
patterns, sampled before each clock edge after reset. Arbiter/dispatcher
replay masks input `ready` (P-class); PacketFIFO replay compares `ready`
too (E-class). Directed plus randomized tests against independent golden
models cover the contracts beyond the fixtures.
Result (2026-12-22, recorded in `tests/packet.rs`): PASS — arbiter 220
cycles (42 grant changes, 120 transfers), dispatcher binary 220 cycles (90
accepted, 11 sunk on invalid sel), dispatcher one-hot 220 cycles (77
accepted, 34 sunk), PacketFIFO (4,2) unbuffered 240 cycles (108 in/out, 75
sink-stall cycles), (4,2) buffered 240 cycles (108 in/out, 44 stall), (1,0)
240 cycles (40 in/out, 20 stall), all matching cycle by cycle under the
masking rules above.

Header-transform validation: `tests/packet_header.rs` contains directed and
seeded-random independent goldens for header lengths 3/4/5, keep and no-keep
configurations, byte/error shifting, header-only packets, truncation, and
ready stalls; the four test cases pass. `ratchet-sv/tests/corpus_tranche.rs`
compares each synth-marked block against emitted SV for 64 cycles with a
3-byte unaligned header, 32-bit data, 24-bit parameter layout, keep/error and
first enabled, and source stalls. Both Verilator and Icarus pass. These checks
establish CL↔emitted-SV agreement only for the tested configurations; no
LiteX-generated RTL replay or formal proof was run for Packetizer/Depacketizer.

Depth 0 is covered by directed + randomized tests against the
upstream-equation invariant (ready/peek/deq absent every cycle, levels
0) over `PARAM_DEPTH` 0..3, both `BUFFERED` values; there is no RTL
fixture for it because the upstream behaviour is the invariant itself.

Formal sequential equivalence (yosys `equiv_induct` of `ratchet-sv`-emitted
SV against the LiteX Verilog) was attempted for `PacketFifoCL` and is blocked
in the base emitter (named type-inference limit on payload `Poison`
storage). Replay is the judge; formal equivalence is a follow-up.

## Source, license, attribution

Translated from LiteX `litex/soc/interconnect/packet.py` (`Status`,
`Arbiter`, `Dispatcher`, `PacketFIFO`, `Packetizer`, `Depacketizer`) and
`litex/soc/interconnect/stream.py` (`SyncFIFO` wrapper), revision
`0795032fce382837c6c8b27ab08e0ea2bf26ecea`, and Migen
`migen/genlib/roundrobin.py` (`RoundRobin`, `SP_WITHDRAW`) and
`migen/genlib/fifo.py` (`SyncFIFO`, `SyncFIFOBuffered`), revision
`e19524c963a8342952840983047557707fbe0b6a`. Copyright (c) 2015-2024 Florent
Kermarrec, 2019 Vamsi K Vytla (packet.py); 2015 Sebastien Bourdeauducq,
2015-2020 Florent Kermarrec, 2018 Tim 'mithro' Ansell (stream.py); Migen
copyright M-Labs Limited and contributors.
SPDX-License-Identifier: BSD-2-Clause; this translation retains that notice
and is redistributed under BSD-2-Clause. No MIT grant is claimed for it
(file level; not blanket MIT).

## Usage

Illustrative, adapted from the harnesses in `tests/packet.rs`:

```rust
use ratchet::{bind, Caller, Sim};
use ratchet_stdlib::packet::{PacketArbiterCL, PacketBeat, PacketFifoCL};

type Beat = PacketBeat<u64, u64>;
let beat = |first: bool, last: bool, data: u64, tag: u64| {
    PacketBeat::new(first, last, data, tag)
};

let mut sim = Sim::new();
let comp = sim.add(PacketArbiterCL::<u64, u64, 3>::construct());
let mut enq: [Caller<Beat, ()>; 3] =
    [Caller::unbound(), Caller::unbound(), Caller::unbound()];
for i in 0..3 {
    bind(&mut enq[i], &comp, PacketArbiterCL::<u64, u64, 3>::enq_ref(i));
    sim.declare_external(&enq[i]);
}
let mut deq = Caller::unbound();
bind(&mut deq, &comp, PacketArbiterCL::<u64, u64, 3>::deq_ref());
sim.declare_external(&deq);
let mut peek = Caller::unbound();
bind(&mut peek, &comp, PacketArbiterCL::<u64, u64, 3>::peek_ref());
sim.declare_external(&peek);
let mut grant = Caller::unbound();
bind(&mut grant, &comp, PacketArbiterCL::<u64, u64, 3>::grant_ref());
sim.declare_external(&grant);
sim.elaborate().expect("elaborate arbiter");
// Master i holds beat(first, last, data, tag) until enq[i].try_call(..)
// is Some (slot hand-off, P class); deq.try_call(()) claims the
// granted master's presented beat.

// Packet FIFO: PAYLOAD_DEPTH=4, PARAM_DEPTH=2, BUFFERED=false.
let fifo = sim.add(PacketFifoCL::<u64, u64, 4, 2, false>::construct());
let mut f_enq = Caller::unbound();
bind(&mut f_enq, &fifo, PacketFifoCL::<u64, u64, 4, 2, false>::enq_ref());
sim.declare_external(&f_enq);
let mut f_deq = Caller::unbound();
bind(&mut f_deq, &fifo, PacketFifoCL::<u64, u64, 4, 2, false>::deq_ref());
sim.declare_external(&f_deq);
```
