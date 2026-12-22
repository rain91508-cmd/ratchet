# Combinational helpers — `ratchet_stdlib::helpers`

Source: `crates/ratchet-stdlib/src/helpers.rs`; tests:
`crates/ratchet-stdlib/tests/helpers.rs`.

All entries are `#[cl_pure]` pure helpers: combinational, zero latency, no state, no
ready. Call them as `pure::pop_count(x)` after `use ratchet_stdlib::helpers::pure;`
(required spelling in checked CL bodies); plain Rust may also use the re-exports at
the module top level. `N` is a const generic over `Bits<N>` (`1..=512`); array forms
take `[T; N]` / `[bool; N]`. Count/encoder results are `u32` with the exact value
(upstream sizes them to the minimum width).

## Helpers

| Name | Signature | Meaning |
|---|---|---|
| `pure::pop_count` | `<N>(Bits<N>) -> u32` | number of set bits |
| `pure::pop_count_bools` | `<N>([bool; N]) -> u32` | number of true entries |
| `pure::pop_count_at_least` | `<N>(n: u32, Bits<N>) -> bool` | `pop_count(x) >= n` |
| `pure::pop_count_greater_than` | `<N>(n: u32, Bits<N>) -> bool` | `pop_count(x) > n` |
| `pure::pop_count_equal_to` | `<N>(n: u32, Bits<N>) -> bool` | `pop_count(x) == n` |
| `pure::priority_encoder` | `<N>(Bits<N>) -> u32` | index of least-significant set bit |
| `pure::priority_encode_valid` | `<N>(Bits<N>) -> (u32, bool)` | `(index, any)`; `(0, false)` when no bit set |
| `pure::priority_encoder_oh` | `<N>(Bits<N>) -> Bits<N>` | only the least-significant set bit remains; zero-hot returns 0 |
| `pure::oh_to_uint` | `<N>(Bits<N>) -> u32` | index of the sole set bit |
| `pure::uint_to_oh` | `<N>(idx: u32) -> Bits<N>` | one-hot word with bit `idx` set |
| `pure::is_onehot` | `<N>(Bits<N>) -> bool` | exactly one bit set |
| `pure::is_onehot0` | `<N>(Bits<N>) -> bool` | at most one bit set |
| `pure::mux1h_bits` | `<N, W>(sel: Bits<N>, [Bits<W>; N]) -> Bits<W>` | one-hot mux, bit-vector payload |
| `pure::mux1h` | `<T: Copy, N>(sel: Bits<N>, [T; N], default: T) -> T` | one-hot mux, arbitrary payload |
| `pure::priority_mux` | `<T: Copy, N>(sel: Bits<N>, [T; N]) -> T` | first (lowest-index) true select wins |
| `pure::priority_mux_or` | `<T: Copy, N>(sel: Bits<N>, [T; N], default: T) -> T` | priority mux with explicit zero-hot default |

## Contract / defined behaviour where upstream is unspecified

Where the upstream circuit nevertheless defines an unspecified case, the translation
matches the circuit exactly, which is stronger than the upstream contract:

- `oh_to_uint`: multi-hot returns the bitwise OR of the set-bit indices; zero-hot
  returns 0.
- `mux1h_bits`: OR of the masked inputs — multi-hot returns the bitwise OR of the
  selected words, zero-hot returns 0 (upstream AND/OR tree verbatim). Generic `mux1h`
  cannot OR an arbitrary payload, so it is defined as lowest-set-bit wins with a
  caller-supplied default for zero-hot; it agrees with upstream under the one-hot
  precondition.
- `priority_encoder`: zero-hot returns `N - 1` (upstream fall-through; contractually
  undefined upstream). Prefer `priority_encode_valid` when zero-hot is possible.
- `priority_mux`: zero-hot returns the last input (upstream fall-through);
  `priority_mux_or` takes an explicit default. Both require `N >= 1`.
- `uint_to_oh`: the index is truncated to `ceil(log2(N))` bits before shifting, exactly
  as upstream; a truncated index `>= N` (non-power-of-two `N`) yields 0, and `N == 1`
  always yields `1`. Mask/compare before calling if range checking is wanted.
- Threshold forms accept any `n: u32`, including `n > N` (defined false/true per the
  comparison) and `u32::MAX`.

## Equivalence

Combinational spec formulas, exhaustive over all inputs at small widths
(`tests/helpers.rs`): every `Bits<N>` input for `N` in `1..=8` (popcount + thresholds
against `count_ones`, encoders against index formulas), every select pattern for the
muxes at `N` in `1..=6`, every index (including out-of-range) for `uint_to_oh`, plus a
CL component exercising the helpers through `pure::` calls in a `#[once]` body. Result
at landing: exhaustive tests pass in debug and release.

## Source and attribution (from the file header, mixed)

Translated from Chisel `chisel3.util` (`Bitwise.scala`: `PopCount`; `OneHot.scala`:
`OHToUInt`, `PriorityEncoder`, `PriorityEncoderOH`, `UIntToOH`; `Mux.scala`: `Mux1H`,
`PriorityMux`; `SeqUtils.scala`: the count / priority-mux / one-hot-mux trees behind
them), Apache-2.0:

Licensed under the Apache License, Version 2.0 (the "License"); you may not use this
file except in compliance with the License. You may obtain a copy of the License at
http://www.apache.org/licenses/LICENSE-2.0 — Unless required by applicable law or
agreed to in writing, software distributed under the License is distributed on an
"AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and
limitations under the License.

Two defined-extension variants follow other sources, noted at each function:
`priority_encode_valid` follows Migen `genlib.coding.PriorityEncoder` (BSD-2-Clause,
Copyright (c) 2013-2015 M-Labs Limited and contributors; redistribution conditions as
in the BSD-2-Clause text reproduced in `sync_fifo.rs`), and `is_onehot0` follows
OpenTitan `prim_onehot_check`'s one-hot0 convention (Apache-2.0). This file therefore
stays Apache-2.0 / BSD-2-Clause at file level; it is not covered by a blanket MIT
grant.

## Usage (signatures as in `tests/helpers.rs`)

```rust
use ratchet::Bits;
use ratchet_stdlib::helpers::pure;

let x = Bits::<8>::from_u64(0b1011);
assert_eq!(pure::pop_count(x), 3);
assert!(pure::pop_count_at_least(2, x));
assert_eq!(pure::priority_encode_valid(x), (0, true));
let oh = pure::uint_to_oh::<8>(3);
assert!(pure::is_onehot(oh));
let picked = pure::mux1h_bits(sel, bits_inputs);
let v = pure::priority_mux_or(sel, inputs, 0xbeef);
```
