# Saturating arithmetic — `ratchet_stdlib::saturating`

Source: `crates/ratchet-stdlib/src/saturating.rs`; tests:
`crates/ratchet-stdlib/tests/saturating.rs`.

All entries are `#[cl_pure]` pure helpers: combinational, zero latency, no state, no
ready, width-generic over `Bits<N>`. Call as `pure::sat_add_u(a, b)` after
`use ratchet_stdlib::saturating::pure;`; plain Rust may also use the module-top
re-exports. Signed values are two's-complement in `N` bits; saturation clamps to the
representable range of the result width.

## Helpers

| Name | Signature | Meaning |
|---|---|---|
| `pure::sat_add_u` / `pure::sat_sub_u` | `<N>(Bits<N>, Bits<N>) -> Bits<N>` | saturating unsigned add/subtract (subtract floors at zero) |
| `pure::sat_add_s` / `pure::sat_sub_s` | `<N>(Bits<N>, Bits<N>) -> Bits<N>` | saturating signed add/subtract |
| `pure::sat_neg_s` | `<N>(Bits<N>) -> Bits<N>` | saturating signed negation: `-MIN` clamps to `MAX` |
| `pure::sat_abs_s` | `<N>(Bits<N>) -> Bits<N>` | saturating signed absolute value: `\|MIN\|` clamps to `MAX` |
| `pure::clamp_u` / `pure::clamp_s` | `<N>(x, lo, hi: Bits<N>) -> Bits<N>` | clamp `x` to `[lo, hi]` (requires `lo <= hi`) |
| `pure::sat_resize_u` | `<N, M>(Bits<N>) -> Bits<M>` | widening zero-extends; narrowing clamps to `2^M - 1` |
| `pure::sat_resize_s` | `<N, M>(Bits<N>) -> Bits<M>` | widening sign-extends; narrowing clamps to the `M`-bit signed range |
| `pure::sra` | `<N>(Bits<N>, sh: u32) -> Bits<N>` | arithmetic right shift; `sh >= N` yields all-sign-bits |
| `pure::rne_increment` | `<N>(Bits<N>, drop: u32) -> bool` | round-to-nearest-even increment decision for dropping low `drop` bits; `drop == 0` never increments |
| `pure::round_shift_rne_u` | `<N>(Bits<N>, sh: u32) -> Bits<N>` | unsigned divide by `2^sh`, round-to-nearest-even |
| `pure::round_shift_half_up_u` | `<N>(Bits<N>, sh: u32) -> Bits<N>` | unsigned divide by `2^sh`, round-half-up |
| `pure::round_shift_rne_s` | `<N>(Bits<N>, sh: u32) -> Bits<N>` | signed divide by `2^sh`, round-to-nearest-even, symmetric about zero |
| `pure::round_shift_half_up_s` | `<N>(Bits<N>, sh: u32) -> Bits<N>` | signed divide by `2^sh`, round-half-away-from-zero |
| `pure::q_resize_rne_u` / `pure::q_resize_rne_s` | `<N, M>(Bits<N>, drop: u32) -> Bits<M>` | drop `drop` fraction bits (RNE), then saturate to `M` bits |
| `pure::q_resize_half_up_u` / `pure::q_resize_half_up_s` | `<N, M>(Bits<N>, drop: u32) -> Bits<M>` | half-up / half-away-from-zero variants |
| `pure::sat_mul_u` / `pure::sat_mul_s` | `<N, R>(Bits<N>, Bits<N>) -> Bits<N>` | saturating multiply to `N` bits (intermediate width `R >= 2*N`, asserted) |

## Contract / quirks

- Rounding shifts divide by `2^sh` with round-to-nearest-even (`*_rne`) or
  round-half-away-from-zero (`*_half_up`); signed forms round the magnitude, so they
  are symmetric about zero. Shift amounts `sh >= N` are defined: the result is 0 or,
  when the discarded fraction rounds up, one ulp.
- Q-resize is rounding shift followed by saturating resize; the caller owns the
  Q-format bookkeeping (integer/fraction split), these helpers own only the value
  transformation.
- `clamp_u` with `lo > hi` is outside the contract; by construction order `hi` wins
  (documented at the function). `clamp_s` documents no such case.
- `sat_mul_*` needs the double-width intermediate spelled out, as in
  `bitmanip::clmul`: e.g. `sat_mul_u::<8, 16>(x, y)`.
- `rne_increment` is the guard/sticky core shared by the rounding shifts and is usable
  directly by FP rounding funnels: true iff the discarded fraction is above half, or
  exactly half with the kept LSB set.

## Equivalence

Exhaustive `i128`/`u128` goldens at `N = 4/8` (every operand pair for add/sub/mul,
every input and shift for rounding), directed saturation corners at 32/64, and
deterministic randomized goldens at 32/64 (`tests/saturating.rs`; the test header
specifies exhaustive at `N = 8` for every operand pair for add/sub/mul/clamp and every
input and shift for rounding/resize). The source header states no separate pass/fail
result line beyond the judge description.

## Source and attribution (from the file header)

Clean-room spec-formula implementation of textbook saturating / fixed-point rounding
operations (the shapes censused from fplib, Apache-2.0, and IEEE `fixed_pkg` resize
semantics in the tranche-13 arithmetic census). No code was translated from SpinalHDL
AFix/FixedPoint (LGPL core; clean-room only per census) or any other source. File-level
license: Apache-2.0; not covered by a blanket MIT grant.

Licensed under the Apache License, Version 2.0 (the "License"); you may not use this
file except in compliance with the License. You may obtain a copy of the License at
http://www.apache.org/licenses/LICENSE-2.0 — Unless required by applicable law or
agreed to in writing, software distributed under the License is distributed on an
"AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and
limitations under the License.

## Usage (signatures as in `tests/saturating.rs`)

```rust
use ratchet::Bits;
use ratchet_stdlib::saturating::pure;

let x = Bits::<8>::from_u64(200);
let y = Bits::<8>::from_u64(100);
assert_eq!(pure::sat_add_u(x, y), Bits::<8>::from_u64(255));
let p = pure::sat_mul_u::<8, 16>(x, y);
let c = pure::clamp_u(x, Bits::<8>::from_u64(10), Bits::<8>::from_u64(200));
let n = pure::sat_resize_u::<8, 4>(x);
let r = pure::round_shift_rne_u(x, 2);
let q = pure::q_resize_rne_s::<16, 8>(v, 4);
```
