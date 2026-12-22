# Bit manipulation — `ratchet_stdlib::bitmanip`

Source: `crates/ratchet-stdlib/src/bitmanip.rs`; tests:
`crates/ratchet-stdlib/tests/bitmanip.rs`.

All entries are `#[cl_pure]` pure helpers: combinational, zero latency, no state, no
ready, width-generic over `Bits<N>`. Call as `pure::clz(x)` after
`use ratchet_stdlib::bitmanip::pure;`; plain Rust may also use the module-top
re-exports. Shift/index amounts are taken modulo `N`, which coincides with the ISA at
`N = XLEN` (32/64) for in-range encodings and defines the out-of-range case instead of
leaving it unspecified.

## Helpers

| Name | Signature | Meaning |
|---|---|---|
| `pure::clz` / `pure::ctz` | `<N>(Bits<N>) -> u32` | leading/trailing zero count; of zero returns `N` |
| `pure::cpop` | `<N>(Bits<N>) -> u32` | population count (delegates to `helpers::pure::pop_count`) |
| `pure::lzc` / `pure::tzc` | `<N>(Bits<N>) -> (u32, bool)` | `(zero count, empty)`; `empty` reports all-zero input (count then `N`) |
| `pure::log2_floor` | `<N>(Bits<N>) -> u32` | index of most-significant set bit; `log2_floor(0) == 0` |
| `pure::log2_ceil` | `<N>(Bits<N>) -> u32` | smallest `k` with `2^k >= x`; `log2_ceil(0) == log2_ceil(1) == 0` |
| `pure::scan_or_up` | `<N>(Bits<N>) -> Bits<N>` | result bit `i` = OR of `x[i..=0]` |
| `pure::scan_or_down` | `<N>(Bits<N>) -> Bits<N>` | result bit `i` = OR of `x[N-1..=i]` |
| `pure::low_mask` | `<N>(k: u32) -> Bits<N>` | low `k` bits set; `k >= N` yields all ones |
| `pure::min_u` / `pure::max_u` | `<N>(Bits<N>, Bits<N>) -> Bits<N>` | unsigned min/max |
| `pure::min_s` / `pure::max_s` | `<N>(Bits<N>, Bits<N>) -> Bits<N>` | signed min/max |
| `pure::sext_from` | `<N>(Bits<N>, w: usize) -> Bits<N>` | sign-extend low `w` bits to `N` (`1 <= w <= N`, asserted) |
| `pure::zext_from` | `<N>(Bits<N>, w: usize) -> Bits<N>` | zero-extend low `w` bits to `N` (`w <= N`, asserted) |
| `pure::sext_b` / `pure::sext_h` / `pure::sext_w` | `<N>(Bits<N>) -> Bits<N>` | sign-extend from 8/16/32 bits (requires `N >= 8/16/32`) |
| `pure::zext_b` / `pure::zext_h` / `pure::zext_w` | `<N>(Bits<N>) -> Bits<N>` | zero-extend from 8/16/32 bits (requires `N >= 8/16/32`) |
| `pure::rol` / `pure::ror` | `<N>(Bits<N>, sh: u32) -> Bits<N>` | rotate left/right by `sh mod N` |
| `pure::roli` / `pure::rori` | `<N>(Bits<N>, sh: u32) -> Bits<N>` | immediate forms; identical to `rol`/`ror` |
| `pure::orc_b` | `<N>(Bits<N>) -> Bits<N>` | each byte becomes `0xff` if any bit set, else `0x00` (requires `N % 8 == 0`) |
| `pure::rev8` | `<N>(Bits<N>) -> Bits<N>` | reverse byte order (requires `N % 8 == 0`) |
| `pure::brev8` | `<N>(Bits<N>) -> Bits<N>` | reverse bits within each byte (requires `N % 8 == 0`) |
| `pure::clmul_full` | `<N, R>(Bits<N>, Bits<N>) -> Bits<R>` | full carry-less product (requires `R >= 2*N`, asserted) |
| `pure::clmul` | `<N, R>(Bits<N>, Bits<N>) -> Bits<N>` | low `N` bits of carry-less product |
| `pure::clmulh` | `<N, R>(Bits<N>, Bits<N>) -> Bits<N>` | bits `[2N-1:N]` of carry-less product |
| `pure::clmulr` | `<N, R>(Bits<N>, Bits<N>) -> Bits<N>` | bits `[2N-2:N-1]` of carry-less product |
| `pure::bclr` / `pure::bset` / `pure::binv` | `<N>(Bits<N>, idx: u32) -> Bits<N>` | clear/set/invert bit `idx mod N` |
| `pure::bext` | `<N>(Bits<N>, idx: u32) -> bool` | extract bit `idx mod N` as `bool` (zero-extend at call site for ISA form) |
| `pure::bclri` / `pure::bseti` / `pure::binvi` / `pure::bexti` | as above | immediate forms; identical to the register forms |
| `pure::andn` / `pure::orn` / `pure::xnor` | `<N>(Bits<N>, Bits<N>) -> Bits<N>` | `a & !b`, `a \| !b`, `!(a ^ b)` |
| `pure::pack` | `<N>(Bits<N>, Bits<N>) -> Bits<N>` | low half = low half of `a`, high half = low half of `b` (requires even `N`) |
| `pure::packh` | `<N>(Bits<N>, Bits<N>) -> Bits<N>` | low byte of `a` in `[7:0]`, low byte of `b` in `[15:8]`, zeros above (requires `N >= 16`) |

## Quirks / exclusions

- `log2_floor(0)` returns 0 (circuit behaviour); prefer `lzc`, which reports emptiness.
- All width requirements above are asserted, never silently truncated. `clmul*` needs
  the double-width intermediate width spelled out: call as `clmul::<64, 128>(a, b)`.
- No other Zbb/Zbkb/Zbc/Zbs operations are provided beyond the table; in particular
  there is no component form — these are helpers only.

## Equivalence

Exhaustive spec-formula goldens at small widths (every input at `N = 1..=8` unary,
every pair at `N = 8` for binary ops including `clmul*`), directed ISA corner cases at
32/64, and deterministic randomized goldens at 32/64/128 against `u128`/`i128`
formulas (`tests/bitmanip.rs`, which also exercises the helpers through `pure::` calls
in a CL component `#[once]` body). The header states no separate pass/fail result line
beyond the judge description.

## Source and attribution (from the file header)

Operation semantics follow the RISC-V unprivileged ISA specification (Zbb, Zbkb, Zbc,
Zbs chapters; the manual is CC-BY-4.0) and, for `lzc`/`tzc`/`log2_*`/scans, the
contracts of PULP common_cells `cc_lzc` (SHL-0.51, Apache-2.0 election) and Chisel
`chisel3.util` `Log2` (Apache-2.0), as censused in the tranche-13 arithmetic census.
This is a clean-room spec-formula implementation, not a translation of Ibex
(Apache-2.0) or common_cells RTL. File-level license: Apache-2.0 (election); not
covered by a blanket MIT grant.

Licensed under the Apache License, Version 2.0 (the "License"); you may not use this
file except in compliance with the License. You may obtain a copy of the License at
http://www.apache.org/licenses/LICENSE-2.0 — Unless required by applicable law or
agreed to in writing, software distributed under the License is distributed on an
"AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and
limitations under the License.

## Usage (signatures as in `tests/bitmanip.rs`)

```rust
use ratchet::Bits;
use ratchet_stdlib::bitmanip::pure;

let x = Bits::<32>::from_u64(0x00f0);
assert_eq!(pure::clz(x), 24);
assert_eq!(pure::cpop(x), x.to_u64().count_ones());
assert_eq!(pure::lzc(x), (24, false));
let p = pure::clmul::<64, 128>(a, b);
let y = pure::rol(x, sh);
```
