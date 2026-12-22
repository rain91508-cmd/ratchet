# Arbiters (`ratchet_stdlib::arbiters`)

Chisel `chisel3.util` arbiters, PULP `common_cells` `cc_stream_arbiter`, and
OpenTitan `prim_arbiter_fixed`, translated to Ratchet CL.
Source: `crates/ratchet-stdlib/src/arbiters.rs`;
tests: `crates/ratchet-stdlib/tests/arbiters.rs`.

Ready classes used in this library: **E** = cycle-exact against the original,
ready waveform included; **P** = grant/data/`valid_o` cycle-exact but the
per-input ready/`gnt` waveform differs (masked in replay). **Every block in
this family is P class** — see the contract difference below before use.

These are the named upstream contracts; they do not replace the generic
crate-root `ArbiterCL<T, N>` (fixed-priority or round-robin by `ArbPolicy`,
payload-only downstream, RR pointer starts at input 0 and advances to
`chosen + 1`). Differences that matter: `ChiselRrArbiterCL` starts with
`lastGrant = 0` so inputs 1.. are preferred first; `CcStreamArbiterCL` RR
uses tree order (minimum `index XOR rr_q`) with fair next-state and lock-in
on stall; `PrimArbiterFixedCL` is combinational lowest-valid. Downstream
here carries `ArbOut<T>`, not bare `T`.

## Components

All: `T: Copy + TraceValue + 'static`, `const N: usize` with
`1 <= N <= 64` (asserted in `construct`; choice helpers take a `Bits<64>`
valid mask). Capacity: 1 holding slot per input (buffering the originals do
not have). Latency: 0 — a beat accepted into its slot is visible to
arbitration that same cycle. Throughput: at most 1 downstream transfer per
cycle.

| Component | Extra parameters | Input beat | Choice |
|---|---|---|---|
| `ChiselArbiterCL<T, N>` | — | `T` | lowest-index valid; recomputed every cycle (stalled output can switch to a newly valid lower index) |
| `ChiselRrArbiterCL<T, N>` | — | `T` | lowest valid `> lastGrant`, else lowest valid; `lastGrant` resets 0, updates to `chosen` on transfer only |
| `ChiselLockingArbiterCL<T, N, COUNT>` | `const COUNT: usize >= 1` | `LockBeat<T>` | fixed priority, pinned to locked input until `COUNT` lock-wanting transfers complete |
| `ChiselLockingRrArbiterCL<T, N, COUNT>` | `const COUNT: usize >= 1` | `LockBeat<T>` | round-robin as above, plus locking; `lastGrant` updates on every transfer, locked or not |
| `ChiselLockUntilReleaseRrArbiterCL<T, N>` | — | `ReleaseBeat<T>` | inner RR masked to locked grant while locked |
| `CcStreamArbiterCL<T, N>` | `construct(mode: CcArbMode)` | `T` | `RoundRobin`: tree choice, fair `rr_q`, lock-in on stall. `Priority`: lowest index, no lock-in |
| `PrimArbiterFixedCL<T, N>` | — | `T` | lowest-index request; no state, no lock; switches during stall |

Helper types: `ArbOut<T> { data: T, idx: u32 }`,
`LockBeat<T> { data: T, wants_lock: bool }`,
`ReleaseBeat<T> { data: T, release: bool }`,
`CcArbMode::{RoundRobin, Priority}`. Pure choice helpers are also exported
under `ratchet_stdlib::arbiters::pure` (`priority_choice`, `chisel_rr_choice`,
`cc_rr_choice`, `cc_fair_next`, each `<const N: usize>` over a `Bits<64>`
valid mask; see source for exact signatures).

## Interface contract

One style, forced by the unique-call-site rule: `N` input holding slots, one
`#[once]` arbitration block, one downstream `try_call` site.

- `recv(&mut self, idx: usize, msg)` is a callee family, `vis = bypass`:
  bind requester `i`'s caller to `<Comp>::recv_ref(i)`. `valid_i` is the
  requester presenting a beat; the beat lands in slot `idx` the cycle it is
  accepted and is visible to arbitration that same cycle. A second beat
  from the same requester is not accepted while its slot is occupied.
- `send` is the single downstream **caller** field on the component:
  `send: Caller<ArbOut<T>, ()>`. Bind it to the sink's callee
  (`bind(&mut arb.borrow_mut().send, &sink, Sink::recv_ref())`). It carries
  `ArbOut { data, idx }` (originals' `out.bits`/`oup_data_o`/`data_o` plus
  `chosen`/`idx_o`; for cc, `idx` is the tree index of the presented beat
  even though `idx_o` is unconnected upstream). A transfer (`out.fire`,
  `oup_valid_o && oup_ready_i`, `valid_o && ready_i`) is a `send.try_call`
  returning `Some` — i.e. the sink accepting that cycle.
- Query callees `chosen(&self) -> u32`, `out_valid(&self) -> bool`,
  `out_data(&self) -> Option<T>` recompute the combinational outputs from
  slots and registered state. They test slot validity without the consumed
  flag: a beat transferred this cycle is still the presented beat this
  cycle, so queries return the cycle's `chosen`/`valid_o`/`data_o` whether
  called before or after the arbitration block. `out_data()` is `None`
  exactly when `valid_o = 0`. `chosen()` with no valid input returns the
  upstream fall-through: Chisel `N - 1` (locked grant for
  `ChiselLockUntilReleaseRrArbiterCL`); prim `N - 1` for power-of-two `N`,
  else 0 (rightmost padded-tree leaf); cc `2^ceil(log2(N)) - 1`, which can
  be `>= N`.

Construction: `construct() -> Self` for all except
`CcStreamArbiterCL::construct(mode: CcArbMode) -> Self`; pass to
`sim.add(...)`.

## P class: masked ready (the contract difference)

Grant, data, and `valid_o` are cycle-exact under the beat-queue producer
model; per-input `ready`/`gnt` is not. The originals assert ready
combinationally from grant and downstream ready (including to invalid
inputs); the CL form asserts acceptance when a beat lands in its holding
slot, which can be cycles before grant, and deasserts while the slot is
occupied even where the original would grant that input's next beat.

- A producer must treat `recv` acceptance as hand-off into the arbiter, not
  as the downstream transfer. It may present its next beat the following
  cycle; that beat waits outside the slot until the held beat transfers.
- Ready must not be used combinationally by the producer to decide validity
  in the same cycle.

Under valid-hold producers (beat presented until accepted, data stable) the
presented beat, its index, and `valid_o` match the original every cycle,
including higher-priority arrival during a downstream stall (non-locking
blocks switch, as upstream) and lock retention (locking blocks and cc
lock-in do not switch).

## Quirks / exclusions

- `ChiselRrArbiterCL`: `initLastGrant = true` only; first grant prefers
  inputs `1, 2, ..., N-1, 0`. The `initLastGrant = false` form (uninitialized
  `lastGrant` upstream) is not translated.
- Locking forms: `needsLock` is a per-beat attribute (`LockBeat.wants_lock`,
  evaluated by the producer; for `needsLock = None` set `wants_lock = true`
  on every beat). A transfer whose beat does not want the lock neither
  starts nor advances it; while locked, the lock persists until a
  lock-wanting transfer from the locked input advances it — a locked input
  that runs out of lock-wanting beats holds the lock indefinitely.
  `COUNT <= 1` degenerates to the non-locking choice, as upstream.
- `ChiselLockUntilReleaseRrArbiterCL`: `release` sampled only on a transfer;
  lock engages after a transfer with `release = false`, clears after
  `release = true`. While locked to an input with no beat presented,
  `valid_o = 0` and `chosen` is the locked grant. `N = 1` is the same
  slot-plus-arbitrate shape with choice fixed at 0 (ready still masked),
  not a wire.
- `CcStreamArbiterCL`: `clr_i` not provided (reset only). `NumInp = 1`
  pass-through upstream becomes the same slot-plus-arbitrate shape.
- `PrimArbiterFixedCL`: `EnDataPort = 0` form (`data_o` tied all-ones) not
  translated; data port always enabled.

## Equivalence

Judge: masked-ready stimulus replay, fixtures in `tests/arbiters.rs`. One
beat-queue stimulus (16 beats/input with start delays, `release` every
fourth beat, `wants_lock` from data MSB, 170-cycle downstream-ready sequence
with directed stalls then seeded random) run on each original; per-cycle
(`valid_o`, `data_o`, `chosen`, ready mask) captured. Chisel blocks:
SystemVerilog from firtool 1.166.1 / Chisel 7.17.0 wrapping upstream modules
at `N = 4`, data 8 bits, locking `count = 3`, `needsLock = bits[7]` (census
source is newer than 7.17.0; semantics read from census source and checked
against generated SV). PULP/OpenTitan: original SV as-is (common_cells
assertions disabled, `clr_i = 0`). Simulator Verilator 5.020. CL replay must
match `valid_o`/`data_o`/`chosen` every cycle; ready mask masked (P class).
Directed tests pin choice orders, lock counting, release, lock-in, and the
masked-ready difference; randomized tests cross-check a golden model.

Formal masked-ready miter (2026-12-22, yosys 0.72 / sby / smtbmc+bitwuzla):
components emitted to SV by `ratchet-sv` (`T = u8`, `N = 4`), mitered against
originals under valid-hold producers, asserting `valid_o`/`data_o`/`chosen`
exact and masking ready. Bounded proof (BMC depth 40) passes for
`PrimArbiterFixedCL`, `ChiselArbiterCL`, `ChiselRrArbiterCL`, and
`CcStreamArbiterCL` in both modes. Unbounded induction for prim/Chisel/cc-PRIO
returned UNKNOWN (no slot-occupancy invariant supplied); no unbounded claim
is made, replay remains judge of record. Locking/release forms were not
formal-checked; replay is their judge.

## Source, license, attribution

Mixed-license file; split per component (file level; not blanket
MIT-OR-Apache):

- `ChiselArbiterCL`, `ChiselRrArbiterCL`, `ChiselLockingArbiterCL`,
  `ChiselLockingRrArbiterCL`, `ChiselLockUntilReleaseRrArbiterCL` and the
  `pure::chisel_*` helpers: translated from Chisel
  `src/main/scala/chisel3/util/Arbiter.scala`, revision
  `329bb89863ddec5b6df25dc556132a7ab20fbf56`.
  SPDX-License-Identifier: Apache-2.0. Licensed under the Apache License,
  Version 2.0; redistributed under Apache-2.0 with this notice retained.
  No MIT grant is claimed for it.
- `CcStreamArbiterCL` and the `pure::cc_*` helpers: translated from PULP
  `common_cells` (`src/cc_stream_arbiter.sv` over `src/cc_rr_arb_tree.sv`,
  `AxiVldRdy = 1`; `ARB_RR` is `ExtPrio = 0, LockIn = 1`, `ARB_PRIO` is
  `ExtPrio = 1` with `rr_i = 0, LockIn = 0`; `FairArb` upstream default 1),
  revision `7bc4cf929b4140a340bc485cd39cb821e8fac9ed`. Copyright 2018-2019
  ETH Zurich and University of Bologna. Licensed under the Solderpad
  Hardware License, Version 0.51 (SHL-0.51); the license preamble elects
  Apache License 2.0 terms, and this translation is redistributed under
  Apache-2.0 with this notice retained. No MIT grant is claimed for it.
- `PrimArbiterFixedCL`: translated from OpenTitan
  `hw/ip/prim/rtl/prim_arbiter_fixed.sv` (`EnDataPort = 1`), revision
  `f23c56c786f4fa53ddcfa3e4bf976edbf3dcc7f7` (file carries `Copyright
  lowRISC contributors (OpenTitan project). Licensed under the Apache
  License, Version 2.0`). SPDX-License-Identifier: Apache-2.0; redistributed
  under Apache-2.0 with this notice retained. No MIT grant claimed.

## Usage

Illustrative, adapted from `tests/arbiters.rs` (`ArbSinkCL` there is a
testbench sink with a `recv(ArbOut<u64>)` callee and a poked `ready` state;
substitute your sink component):

```rust
use ratchet::{bind, Caller, Sim};
use ratchet_stdlib::arbiters::{CcArbMode, CcStreamArbiterCL};

let mut sim = Sim::new();
let arb = sim.add(CcStreamArbiterCL::<u64, 4>::construct(CcArbMode::RoundRobin));
let sink = sim.add(ArbSinkCL::construct()); // your sink: recv(ArbOut<u64>)
bind(&mut arb.borrow_mut().send, &sink, ArbSinkCL::recv_ref());

let mut prods = Vec::new();
for i in 0..4 {
    let mut p = Caller::unbound();
    bind(&mut p, &arb, CcStreamArbiterCL::<u64, 4>::recv_ref(i));
    sim.declare_external(&p);
    prods.push(p);
}
let mut q_chosen = Caller::unbound();
bind(&mut q_chosen, &arb, CcStreamArbiterCL::<u64, 4>::chosen_ref());
sim.declare_external(&q_chosen);
let mut q_valid = Caller::unbound();
bind(&mut q_valid, &arb, CcStreamArbiterCL::<u64, 4>::out_valid_ref());
sim.declare_external(&q_valid);
let mut q_data = Caller::unbound();
bind(&mut q_data, &arb, CcStreamArbiterCL::<u64, 4>::out_data_ref());
sim.declare_external(&q_data);
sim.elaborate().expect("elaborate");
// Producer i holds its beat until prods[i].try_call(beat) is Some
// (hand-off into the slot, P class — not the downstream transfer).
// Other constructors: ChiselArbiterCL::<u64, 4>::construct(),
// ChiselLockingArbiterCL::<u64, 4, 3>::construct() with LockBeat beats,
// PrimArbiterFixedCL::<u64, 4>::construct().
```
