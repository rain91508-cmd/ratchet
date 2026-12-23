# LFSR — `ratchet_stdlib::lfsr`

Source: `crates/ratchet-stdlib/src/lfsr.rs`; tests: `crates/ratchet-stdlib/tests/lfsr.rs`.

## Components and helpers

| Name | Parameters | Interface |
|---|---|---|
| `PrimLfsrCL<W, FIB, ENTROPY_W, OUT_W, PERM>` | `W` = state width, `3..=168`; `FIB: bool` (`false` = Galois XOR, `true` = Fibonacci XNOR); `ENTROPY_W <= W`; `OUT_W <= W`; `PERM: bool` = output permutation enable; `NonLinearOut` is a construct-time config field, not a const generic | `construct()`, `construct_with(seed, coeffs)`, `construct_with_perm(seed, coeffs, perm: [u16; OUT_W])`, `construct_nonlinear()`, `construct_with_nonlinear(seed, coeffs, perm)`; `step(LfsrInputs<W, ENTROPY_W>)`; queries `state_out() -> Bits<OUT_W>`, `full_state() -> Bits<W>` |
| `LfsrInputs<W, ENTROPY_W>` | — | `{ seed_en: bool, seed: Bits<W>, en: bool, entropy: Bits<ENTROPY_W> }` |
| `table_coeffs::<W>() -> Bits<W>` | `W` in `3..=168` | embedded coefficient table (all widths); raw table is `COEFFS: [[u64; 3]; 166]` |
| `pure::lockup::<W, FIB>(state) -> bool` | — | combinational lockup test |
| `pure::next_state::<W, FIB>(state, coeffs, entropy: Bits<W>) -> Bits<W>` | entropy already zero-extended to `W` | combinational advance step (no seed/lockup priority) |
| `pure::prince_sbox4(x: Bits<4>) -> Bits<4>` | — | `prim_cipher_pkg::PRINCE_SBOX4` table |
| `pure::nonlinear_out::<W>(state: Bits<W>) -> Bits<W>` | `W` power of two, `>= 16` (asserted) | `NonLinearOut` SBox layer (`sbox_out`) |

## Contract

- Registered component, ready class **E** (cycle-exact state and `state_o` under the
  mapping) for the translated parameter space. One `step` call presents a cycle's
  input wires; a second call in the same cycle is not ready. No `step` call in a
  cycle = hold (`seed_en = en = 0`). Queries read registered state: a query in the
  `step` cycle returns the pre-step value; the update is visible from the next cycle.
- `state_out()` is the register through the `NonLinearOut` SBox layer if enabled
  (`sbox_out`, else the raw register), then the low `OUT_W` bits, or permuted
  (`state_o[k] = sbox_out[perm[k]]`) when `PERM = true` — upstream applies
  `StatePerm` to `sbox_out` and the no-perm output is `StateOutDw'(sbox_out)`.
  `full_state()` always exposes the whole raw register for testability (upstream
  exposes it only when `OUT_W == W`), SBox layer or not.
- `NonLinearOut` (output-only; state evolution unaffected): the `W` register bits
  are gathered into `W/4` 4-bit SBox inputs by the upstream rotate/reverse matrix
  permutation (adjacent bits never share an SBox; at `W = 16` the input index
  groups are `0,6,11,14` / `1,7,10,13` / `2,4,9,12` / `3,5,8,15`, bit `t` of
  SBox `s`'s input being `state[indices[4*s+t]]`), each nibble passes through
  `PRINCE_SBOX4`, and SBox `s`'s output nibble lands at `sbox_out[4*s +: 4]`.
  Legal only for power-of-two `W >= 16` (upstream `SboxByteAlign_A`; with the
  3..=168 range, `W` in {16, 32, 64, 128}); `construct_nonlinear` /
  `construct_with_nonlinear` assert likewise. The latter is the full form, so
  `NonLinearOut` and `StatePermEn` compose exactly as upstream.
- State update priority, exact: `seed_en` loads `seed` (over enable, lockup, and
  entropy); else `en && lockup` reseeds to the default seed; else `en` advances; else
  hold. Lockup is all-zero (Galois) / all-ones (Fibonacci). Loading the lockup value
  as a seed therefore reseeds on the next enabled cycle, and entropy does not rescue
  a lockup state.
- Advance: Galois `next = entropy ^ ({W{state[0]}} & coeffs) ^ (state >> 1)`;
  Fibonacci `next = entropy ^ {state[W-2:0], ~(^(state & coeffs))}`; `entropy` is
  zero-extended from `ENTROPY_W` bits into the low bits.
- `construct()` uses default seed 1 and table coefficients (all polynomials primitive /
  maximum-length). `construct_with` / `construct_with_perm` take a custom default seed
  and coefficients, asserted: seed is not the lockup value, coefficient MSB set, perm
  indices `< W` (when `PERM`).
- Reset is construction defaults / `Sim::tick_reset` (state = 1); no separate reset
  port. Caveat: a custom default seed applies at construction and at lockup reseed,
  but `Sim::tick_reset` restores 1, not the custom seed.

## Quirks / exclusions

- Simulation-only `DefaultSeed` randomization is not translated; the seed is the
  deterministic parameter value.
- Widths outside `3..=168`, `ENTROPY_W > W`, `OUT_W > W` are illegal; `construct`
  asserts (the entropy zero-extension is also a compile-time check).

## Equivalence

- Judge: stimulus replay against the unmodified original SystemVerilog simulated with
  Verilator 5.020 (no `SIMULATION` define), 170 cycles per configuration (free-run,
  entropy bursts, hold, seed load, lockup-seed load and reseed, seeded-random phases),
  per-cycle stimulus and expected full-width `state_o` embedded in `tests/lfsr.rs`:
  Galois 8/32/64/168, Fibonacci 8/16/129; plus directed + randomized golden-model runs,
  maximum-length period checks at small widths, permutation and custom-coefficient
  cases, and sched-seed invariance.
- `NonLinearOut` replay (2026-12-23): same stimulus style, unmodified original SV
  under Verilator 5.055, 170 cycles per configuration — Galois/Fibonacci 16,
  Galois 32/64/128 full-width, Galois 32 with `StateOutDw = 8`, Galois 32 with
  reverse-bit `StatePerm` over `sbox_out` — all matching `state_o` cycle by cycle.
  Plus SBox table exhaustive/permutation checks, a literal matrix-construction
  golden model for the layer at widths 16/32/64/128 (directed + seeded-random
  states), component directed cases (perm/slice composition, raw `full_state`),
  randomized component golden runs, and width-rejection panic tests.
- Formal judge: emitted to SystemVerilog with the in-tree `ratchet-sv` emitter and
  proved sequentially equivalent to the unmodified original SV (yosys-slang frontend)
  by k-induction (SymbiYosys + Bitwuzla) for Galois and Fibonacci at width 8, full
  `state_o` compared every cycle, no stimulus restriction beyond reset. Emission used
  a monomorphized copy because the P1 emitter does not yet specialize `Bits<W>`
  generic width or const-generic `bool` in pure helpers; wider widths are
  replay-proved. Result at landing: formal proofs pass; replay and golden-model tests
  pass in debug and release.

## Source and attribution (from the file header)

Translated from OpenTitan `prim_lfsr` (`hw/ip/prim/rtl/prim_lfsr.sv`), revision
`f23c56c786f4fa53ddcfa3e4bf976edbf3dcc7f7`, including its coefficient table (upstream:
generated by `util/design/get-lfsr-coeffs.py` from Xilinx XAPP052; all polynomials
primitive / maximum-length) and the `NonLinearOut` PRINCE SBox table
(`prim_cipher_pkg::PRINCE_SBOX4`, `hw/ip/prim/rtl/prim_cipher_pkg.sv`, same
revision). Copyright lowRISC contributors (OpenTitan project).
SPDX-License-Identifier: Apache-2.0. No MIT grant is claimed. File level; not blanket
MIT-OR-Apache.

## Usage (signatures as in `tests/lfsr.rs`)

```rust
use ratchet::{bind, Bits, Caller, Sim};
use ratchet_stdlib::lfsr::{pure, table_coeffs, LfsrInputs, PrimLfsrCL};

let mut sim = Sim::new();
let q = sim.add(PrimLfsrCL::<32, false, 8, 32, false>::construct());
// custom seed/coeffs: PrimLfsrCL::<8, false, 8, 8, false>::construct_with(seed, coeffs)
// permuted output:    PrimLfsrCL::<8, false, 8, 8, true>::construct_with_perm(seed, coeffs, perm)
// NonLinearOut SBox:  PrimLfsrCL::<32, false, 8, 32, false>::construct_nonlinear()
//   (full form: construct_with_nonlinear(seed, coeffs, perm); W pow2 >= 16)
// per cycle, through a bound Caller:
//   step.try_call(LfsrInputs { seed_en, seed, en, entropy })
let coeffs = table_coeffs::<32>();
let locked = pure::lockup::<32, false>(state);
```
