# Replacement policies and reorder queue — `ratchet_stdlib::replacement`

Source: `crates/ratchet-stdlib/src/replacement.rs`; tests:
`crates/ratchet-stdlib/tests/replacement.rs`.

## Components and helpers

| Name | Parameters | Interface |
|---|---|---|
| `PseudoLruCL<WAYS>` | `1 <= WAYS <= 32` (asserted) | `construct()`; `access(touch: u32)`; queries `way() -> u32`, `state_read() -> Bits<32>` |
| `TrueLruCL<WAYS>` | `1 <= WAYS <= 8` (asserted) | `construct()`; `access(touch: u32)`; queries `way() -> u32`, `state_read() -> Bits<32>` |
| `SeqPlruCL<SETS, WAYS>` | `SETS >= 1`, `1 <= WAYS <= 32` (asserted) | `construct()`; `access(set: u32)`, `update(SeqPlruUpdate)`; queries `way() -> u32`, `current_state() -> Bits<32>` |
| `SetAssocLruCL<SETS, WAYS, PLRU, LANES>` | `SETS, LANES >= 1`; `WAYS <= 32` if `PLRU`, `<= 8` if not (asserted) | `construct()`; `access(SetAssocAccess)`, family `access_lane(idx, Option<SetAssocAccess>)`; queries `way(set) -> u32`, `state_read(set) -> Bits<32>` |
| `SeqPlruUpdate` / `SetAssocAccess` | — | `{ valid, hit, set, way }` / `{ set, touch_way }` |
| `ReorderQueueCamCL<T, N>` | `T: Copy + TraceValue`, `N` = slots | `construct()`; `enq(ReorderEnq<T>)`, `query(tag: u32) -> Option<T>`, `deq(tag: u32) -> Option<T>` |
| `ReorderEnq<T>` | — | `{ tag: u32, data: T }` |
| `pure::plru_way::<WAYS>(state: Bits<32>) -> u32` | `WAYS <= 32` | combinational victim |
| `pure::plru_next::<WAYS>(state, touch: u32) -> Bits<32>` | — | combinational next state |
| `pure::lru_way::<WAYS>(state: Bits<32>) -> u32` | `WAYS <= 8` | combinational victim |
| `pure::lru_next::<WAYS>(state, touch: u32) -> Bits<32>` | — | combinational next state |
| `pure::plru_nbits(ways: u32) -> u32`, `pure::lru_nbits(ways: u32) -> u32` | — | packed state widths |

Packed state (`Bits<32>` container): PLRU uses `ways - 1` tree bits (root at the top);
TrueLRU uses `ways * (ways - 1) / 2` triangular-matrix bits (bit for pair `(i, j)`,
`i < j`, set when `j` is more recent than `i`, packed by ascending `i` then `j`). Bits
above the packed width are masked off on input and zero on output.

## Contract

- Policies: pure helpers are combinational, for embedding in a parent (one state field
  per set). The components are the single-set registered forms: one `access` call site
  (a second call in the same cycle is not ready); an `access` in cycle N is visible to
  `way()` from cycle N+1, and `way()` in the access cycle returns the pre-access
  victim. Upstream `miss` is `access(way)`: call `access(way())` from one parent
  action. Multi-touch is the fold of `pure::*_next` over the valid touches in order.
  Ready class E for the policy components: no ready signal upstream to mask, access always accepted once per cycle, registered-state reads.
- `SeqPlruCL` (upstream `SeqPLRU`, **E**): per-set PLRU state in a
  synchronous-read memory. `access(set)` in cycle N makes
  `current_state()`/`way()` reflect that set from cycle N+1, holding
  until the next access; `update({valid, hit, set, way})` writes
  `plru_next(current_state, hit ? way : way())` to `state[set]` at the
  edge when `valid` (computed from the last read, not re-read).
  Same-set read-under-write captures the pre-write state (no bypass):
  back-to-back same-set accesses see stale state and a second update
  from it loses the first — upstream hazard, preserved. Upstream the
  state memory is uninitialized; here every set resets to zero (the
  `RegInit(0)` refinement). `set < SETS` asserted.
- `SetAssocLruCL` (upstream `SetAssocLRU`, **E**): per-set register
  vector, reset zero; `PLRU = true` is `"plru"`, `false` is `"lru"`.
  `way(set)` is combinational from registered state (access in cycle N
  visible from N+1). `access({set, touch_way})` is the single form;
  `access_lane(idx, Option<..>)` is the simultaneous form — per set,
  valid lane touches fold in lane order, invalid lanes (`None`) are
  no-ops, several lanes may hit one set. If both forms are presented
  in one cycle, single folds first, then lanes (pinned).
- Reset state is all-zero: PLRU victim is way 0; TrueLRU victim is the highest way.
  `WAYS = 1` is degenerate (zero state bits, victim always 0, access is a no-op).
- `ReorderQueueCamCL` is the CAM form (`N` slots, each data + tag + free bit, all free
  at reset), ready class **E** under the mapping, `enq` ready included:
  - `enq` ready is "any slot free", evaluated on registered state only: a same-cycle
    `deq` freeing a slot does not make `enq` ready, and an `enq` accepted this cycle
    is not visible to a same-cycle `deq`/`query`. The entry lands in the lowest-index
    free slot, visible from the next cycle. No tag-uniqueness check: duplicate tags
    occupy distinct slots if space allows.
  - `query(tag)` is combinational lookup without freeing: `Some(data)` iff an occupied
    slot carries `tag`; duplicate tags resolve to the lowest-index matching slot;
    `None` on no match.
  - `deq(tag)` is `query` plus freeing at the cycle edge (lowest-index matching slot).
  - One `enq` and one `deq` per cycle; a second call is not ready. Tags are full
    `u32`; mask to an upstream tag width in the parent if wrap-around aliasing matters.

## Quirks / exclusions

- `touch` is truncated to `ceil(log2(ways))` bits. Out-of-range touches
  (`ways <= touch < 2^ceil(log2(ways))`, non-power-of-two ways) behave as the upstream
  circuit does, not as a no-op (exhaustively checked); callers should still only touch
  real ways.
- Pinned quirk: a `deq` with no match frees slot 0 anyway, discarding whatever entry
  slot 0 held. Reproduced exactly and directed-tested, not silently fixed.
- Enq-versus-deq slot reuse, pinned: within a cycle the enq write applies first, the
  deq free second. The only slot both can touch is slot 0 via the no-match free when
  slot 0 was the lowest free slot: the enq data/tag are written but the slot ends the
  cycle free, so the entry is lost. Otherwise both updates land.
- Not translated: `RandomReplacement` / `SeqRandom` (LFSR policies);
  the direct-mapped `ReorderQueue` branch (slot index is the tag).

## Equivalence

- LRU/PLRU: SystemVerilog generated by firtool 1.166.1 from Chisel 7.17.0 elaborating
  the upstream `Replacement.scala` source itself (only `cover`/`UnitTest`/`Random`
  leaves and `util` package implicits stubbed, none used by the two policies), wrapped
  stateful (`access`/`way`/`state`, ways = 4, 80-cycle directed+seeded-random touch
  sequence) and combinational (`get_next_state`/`get_replace_way` over every state and
  every truncated touch value: PLRU ways = 3, 4, 5; TrueLRU ways = 3, 4). Traces
  captured under Verilator 5.020 (C++ harness), embedded in `tests/replacement.rs`;
  components and pure helpers must match every entry. Exhaustive small-ways checks
  against an independent recursive transliteration of the Scala cover ways 1..=9
  (PLRU) and 1..=8 (TrueLRU) beyond the firtool fixtures.
- ReorderQueue CAM: same firtool flow elaborating upstream `ReorderQueue.scala`
  (`tagWidth = 4`, `size = 3`, data 8 bits), 81-cycle stimulus (directed prefix pinning
  duplicate tags, full-queue enq, no-match deq slot-0 free, same-cycle enq+deq, then
  seeded random); per-cycle (`enq.ready`, `deq.matches`, `deq.data` masked on
  no-match) trace embedded and replayed exactly, ready included. Randomized tests
  cross-check a golden slot model, quirk included.
- Set-indexed wrappers: directed tests pin `SeqPLRU` read latency,
  hold, hit/miss update, and the same-set stale hazard with lost first
  update, and `SetAssocLRU` pre-access victim, same-set lane fold
  order, and invalid lanes for both policies; randomized golden models
  (on the SV-verified pure helpers) over non-power-of-two sets/ways,
  schedule-seed invariant. No separate firtool fixture — the wrappers
  add only the stated memory/register-vector timing.
- Formal (2026-12-22, yosys 0.72 / sby / smtbmc+bitwuzla): the components emitted to
  SV by `ratchet-sv` were mitered against the firtool SV (reset held two cycles,
  inputs idle) and proved by k-induction: `PseudoLruCL<4>` and `TrueLruCL<4>` (`way`
  and packed `state` exact every cycle, 2-bit touch), and `ReorderQueueCamCL<u8, 3>`
  against `tagWidth = 4` (`enq.ready`, query and dequeue match/data exact, with a
  state-correspondence invariant asserted through formal-only debug ports on copies of
  both sides).

## Source and attribution (from the file header)

Translated from Rocket Chip `src/main/scala/util/Replacement.scala` (`PseudoLRU`,
`TrueLRU`, `SeqPLRU`, `SetAssocLRU`) and `src/main/scala/util/ReorderQueue.scala`
(CAM branch), revision
`052ab7b5bfc43d21022399bdb3561874286a3eaa` (both files carry `See LICENSE.Berkeley for
license details` and `See LICENSE.SiFive for license details`). The Berkeley license is
BSD-3-Clause style: Copyright (c) 2012-2014, The Regents of the University of
California (Regents). All Rights Reserved. Redistribution and use in source and binary
forms, with or without modification, are permitted provided that the following
conditions are met: (1) Redistributions of source code must retain the above copyright
notice, this list of conditions and the following disclaimer. (2) Redistributions in
binary form must reproduce the above copyright notice, this list of conditions and
the following disclaimer in the documentation and/or other materials provided with
the distribution. (3) Neither the name of the University nor the names of its
contributors may be used to endorse or promote products derived from this software
without specific prior written permission. THIS SOFTWARE IS PROVIDED BY THE REGENTS
AND CONTRIBUTORS "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR
PURPOSE ARE DISCLAIMED. The SiFive license is Apache-2.0. This translation retains
both notices and is redistributed under those terms; no MIT grant is claimed. File
level; not blanket MIT-OR-Apache.

## Usage (signatures as in `tests/replacement.rs`)

```rust
use ratchet::{bind, Bits, Caller, Sim};
use ratchet_stdlib::replacement::pure;
use ratchet_stdlib::replacement::{
    PseudoLruCL, ReorderEnq, ReorderQueueCamCL, SeqPlruCL, SeqPlruUpdate, SetAssocAccess,
    SetAssocLruCL, TrueLruCL,
};

let mut sim = Sim::new();
let dut = sim.add(PseudoLruCL::<4>::construct());
let mut access = Caller::unbound();
bind(&mut access, &dut, PseudoLruCL::<4>::access_ref());
let mut way = Caller::unbound();
bind(&mut way, &dut, PseudoLruCL::<4>::way_ref());
// per cycle: let victim = way.try_call(()).expect("way query");
//            access.try_call(touch);

let next = pure::plru_next::<4>(state, touch);
let victim = pure::lru_way::<4>(state);

let roq = sim.add(ReorderQueueCamCL::<u64, 3>::construct());
let mut enq = Caller::unbound();
bind(&mut enq, &roq, ReorderQueueCamCL::<u64, 3>::enq_ref());
// per cycle: if enq.rdy() { enq.try_call(ReorderEnq { tag, data }); }
//            let got: Option<u64> = deq.try_call(tag).expect("deq always ready");

let seq = sim.add(SeqPlruCL::<64, 4>::construct());
let mut seq_access = Caller::unbound();
bind(&mut seq_access, &seq, SeqPlruCL::<64, 4>::access_ref());
let mut seq_update = Caller::unbound();
bind(&mut seq_update, &seq, SeqPlruCL::<64, 4>::update_ref());
let mut seq_way = Caller::unbound();
bind(&mut seq_way, &seq, SeqPlruCL::<64, 4>::way_ref());
// cycle N: seq_access.try_call(set);
// cycle N+1: let victim = seq_way.try_call(()).expect("way");
//            seq_update.try_call(SeqPlruUpdate { valid, hit, set, way });

let sa = sim.add(SetAssocLruCL::<64, 4, true, 2>::construct());
let mut sa_way = Caller::unbound();
bind(&mut sa_way, &sa, SetAssocLruCL::<64, 4, true, 2>::way_ref());
let mut sa_lane0 = Caller::unbound();
bind(
    &mut sa_lane0,
    &sa,
    SetAssocLruCL::<64, 4, true, 2>::access_lane_ref(0),
);
// per cycle: let victim = sa_way.try_call(set).expect("way");
//            sa_lane0.try_call(Some(SetAssocAccess { set, touch_way }));
```
