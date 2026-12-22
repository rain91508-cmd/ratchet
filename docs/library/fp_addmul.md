# FP add/mul/FMA (`ratchet_stdlib::fp_addmul`)

Add/subtract, multiply, and fused multiply-add as `#[cl_pure]`
pure helpers over IEEE bit patterns in
`Bits<16>`/`Bits<32>`/`Bits<64>`, formats H/F/D. No float storage.
Shares the exact `(exp, mant, sticky)` engine and rounding funnel
of `fp_foundation` (see `fp_foundation.md`).
Source: `crates/ratchet-stdlib/src/fp_addmul.rs`.
Tests: `crates/ratchet-stdlib/tests/fp_addmul.rs`.

Every helper is combinational: result and flags in the same cycle
— latency 0, no state, no ready signal. Pipeline staging is the
consumer's choice (pending slots around the helper for a
fixed-latency unit). Ready class **E** functionally (exact RISC-V
semantics); ready is n/a.

## Formats, rounding, flags

| Format | Type | Sign/exp/frac bits | Bias | Canonical NaN |
|---|---|---|---|---|
| H (binary16) | `Bits<16>` | 1/5/10 | 15 | `0x7e00` |
| F (binary32) | `Bits<32>` | 1/8/23 | 127 | `0x7fc0_0000` |
| D (binary64) | `Bits<64>` | 1/11/52 | 1023 | `0x7ff8_0000_0000_0000` |

Rounding mode `rm: u32` is the RISC-V `frm` encoding:
0 RNE, 1 RTZ, 2 RDN, 3 RUP, 4 RMM (constants `RM_*` are exported
by `fp_foundation`, not this module). Resolve dynamic `frm`
before the call; reserved values 5..=7 behave as RNE through the
shared funnel — do not rely on it. Flags returned as `u32` in
RISC-V `fflags` positions: NV=16, DZ=8, OF=4, UF=2, NX=1
(DZ is never raised here; no division).

NaN results are always the canonical NaN. Subnormals are fully
supported in and out; tininess is detected after rounding (a
result rounding up to the smallest normal raises NX, not UF).

## Components (pure helpers)

All helpers live in `fp_addmul::pure` and are re-exported at the
module root. For `x` ∈ {`f16`, `f32`, `f64`} with matching `Bits`
width `W`, every helper returns `(Bits<W>, u32)` (result, flags):

| Op | Functions | Semantics |
|---|---|---|
| Add/sub | `x_add(a, b, rm)`, `x_sub(a, b, rm)` | `a + b`, `a - b` |
| Multiply | `x_mul(a, b, rm)` | `a * b` |
| FMA | `x_fmadd(a, b, c, rm)` | `a*b + c`, single rounding |
| | `x_fmsub(a, b, c, rm)` | `a*b - c`, single rounding |
| | `x_fnmsub(a, b, c, rm)` | `-(a*b) + c`, single rounding |
| | `x_fnmadd(a, b, c, rm)` | `-(a*b) - c`, single rounding |

FMA is fused: the product is exact (53×53 → 106 bits for D) and
rounded once together with the addend — never double-rounded.

## Semantics

- Invalid (NV): any signaling NaN input; `inf - inf` (same-sign
  infinities subtracted, opposite added); `0 * inf`; FMA with
  `inf * 0` — NV even when the addend is a quiet NaN (RISC-V
  rule); FMA infinite product plus opposite-sign infinite addend.
  A quiet NaN input alone propagates as the canonical NaN with no
  NV. NaN payloads are never preserved.
- Exact zeros: sum of opposite-sign zeros (or exact cancellation)
  is `+0` in every mode except RDN (`-0`); same-sign zeros keep
  their sign; product zero sign is the xor of operand signs; FMA
  zero follows the same sum rule between product sign and addend
  sign.
- Overflow: OF+NX, result inf or max-finite per mode and sign.
  Underflow: UF+NX for tiny inexact results (after-rounding
  tininess). NX exactly when the rounded result differs from the
  exact result.
- Exactness: alignment discards into one sticky bit only when the
  exponent gap exceeds the spare mantissa width, where the larger
  operand dominates and normalization shifts by at most one; deep
  cancellation implies exact alignment. The single sticky bit is
  therefore exact for every rounding decision, including RNE ties.

## Quirks / exclusions

- No multi-format/SIMD packing, no NaN-boxing: one format per
  call, plain `Bits<W>` boundaries; boxing is the caller's job.
- No pipelined component wrapper ships here; the upstream block's
  pipeline registers are an integration choice (see Usage for the
  component pattern used in tests).
- The generic cores (`pure::{add, mul, fma, add_signed, align}`)
  over raw `u64` patterns are public for sharing; prefer the
  concrete `f16/f32/f64_*` wrappers.

## Equivalence judge

Golden = RISC-V semantics, in `tests/fp_addmul.rs`: directed
TestFloat-style vectors (specials, zero signs, cancellation,
subnormal boundaries, all five rounding modes, FMA
single-vs-double rounding discriminators); randomized F/D
add/sub/mul/FMA against host `f32`/`f64` (RNE, bit-exact
including `mul_add`); H randomized all-modes against an exact
rational golden; D mul all-modes against an exact-product golden;
plus a CL component using the helpers through `pure::` calls as a
model would. No SAT miter (no SV emission of pure helpers yet;
exhaustive-H foundation coverage plus exact-golden sampling is
the judge). Result: 5/5 tests pass (verified at this revision;
the module header defers to the tranche report).

## Source / license

Structure follows FPnew `fpnew_fma.sv` (single-format FMA core
also serving ADD/MUL, canonical qNaN, LZC normalization),
decomposed into combinational pure helpers; FPnew chosen over
HardFloat for the IEEE-format boundary (judgment call recorded in
`fp_foundation`).
Copyright 2019 ETH Zurich and University of Bologna.
Licensed under the Apache License, Version 2.0, under the
Solderpad Hardware License v0.51 Apache election.
`SPDX-License-Identifier: Apache-2.0` at file level (election
stated in the header; no SPDX tag in the file) — **not** covered
by a blanket MIT grant.

## Usage

```rust
use ratchet::Bits;
use ratchet_stdlib::fp_addmul::pure;

let one = Bits::<32>::from_u64(0x3f80_0000); // 1.0
let tiny = Bits::<32>::from_u64(0x3380_0000); // 2^-24, exact tie
// RNE ties to even (1.0, NX); RMM ties to max magnitude (1+ulp, NX).
assert_eq!(pure::f32_add(one, tiny, 0), (one, 1));
assert_eq!(
    pure::f32_add(one, tiny, 4),
    (Bits::<32>::from_u64(0x3f80_0001), 1)
);
// FMA: 1.5*1.5 + 2.5 = 4.75 exact, no flags.
let x = Bits::<32>::from_u64(0x3fc0_0000);
let c = Bits::<32>::from_u64(0x4020_0000);
assert_eq!(pure::f32_fmadd(x, x, c, 0), (Bits::<32>::from_u64(0x4098_0000), 0));
```

Inside a CL model, call the helper from a `#[once]` block over
pending-slot operands (pattern: `FpStageCL` in
`tests/fp_addmul.rs`).

Helper names expand per format: `f16_add f16_sub f16_mul f16_fmadd f16_fmsub
f16_fnmsub f16_fnmadd`, and likewise `f32_*` / `f64_*` (21 helpers).
