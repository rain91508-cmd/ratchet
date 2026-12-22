# FP foundation (`ratchet_stdlib::fp_foundation`)

Classify, sign injection, min/max, comparisons, bit moves, and
conversions as `#[cl_pure]` pure helpers over IEEE bit patterns in
`Bits<16>`/`Bits<32>`/`Bits<64>`. No float storage anywhere.
Source: `crates/ratchet-stdlib/src/fp_foundation.rs`.
Tests: `crates/ratchet-stdlib/tests/fp_foundation.rs`.
Companions: `fp_addmul.md` (add/mul/FMA), `fp_divsqrt.md` (div/sqrt).

Every helper is combinational: result and flags are functions of
the inputs in the same cycle — latency 0, no state, no ready
signal. Pipeline staging is the consumer's choice (wrap in a
component with pending slots for a fixed-latency unit). Ready
class **E** functionally (exact RISC-V semantics); ready is n/a.

## Formats, rounding, flags

| Format | Type | Sign/exp/frac bits | Bias | Canonical NaN |
|---|---|---|---|---|
| H (binary16) | `Bits<16>` | 1/5/10 | 15 | `0x7e00` |
| F (binary32) | `Bits<32>` | 1/8/23 | 127 | `0x7fc0_0000` |
| D (binary64) | `Bits<64>` | 1/11/52 | 1023 | `0x7ff8_0000_0000_0000` |

Rounding mode `rm: u32` is the RISC-V `frm` encoding:
0 `RM_RNE`, 1 `RM_RTZ`, 2 `RM_RDN`, 3 `RM_RUP`, 4 `RM_RMM`
(constants exported at module root). Resolve dynamic `frm` before
the call. Flags returned as `u32` in RISC-V `fflags` positions:
`FLAG_NV = 16`, `FLAG_DZ = 8`, `FLAG_OF = 4`, `FLAG_UF = 2`,
`FLAG_NX = 1`. DZ is never raised by this module (no division).

NaN results are always the canonical NaN above (positive, quiet,
payload zero). Subnormals are fully supported in and out; tininess
is detected after rounding, so a result rounding up to the smallest
normal raises NX but not UF.

## Components (pure helpers)

All helpers live in `fp_foundation::pure` and are re-exported at
the module root. `x` ∈ {`f16`, `f32`, `f64`} with matching `Bits`
width; flag-returning helpers return `(result, flags)`.

| Group | Functions | Signature shape |
|---|---|---|
| Classify | `x_classify` | `(Bits) -> u32` FCLASS mask |
| Sign inject | `x_sgnj`, `x_sgnjn`, `x_sgnjx` | `(a, b) -> Bits`, no flags |
| Min/max | `x_min`, `x_max` | `(a, b) -> (Bits, u32)` |
| Compare | `x_cmp_eq`, `x_cmp_lt`, `x_cmp_le` | `(a, b) -> (bool, u32)` |
| Bit move | `fmv_x_w`, `fmv_w_x`, `fmv_x_d`, `fmv_d_x` | see below, no flags |
| Int → FP | `fcvt_s_w/wu/l/lu`, `fcvt_d_w/wu/l/lu` | `(Bits<32/64>, rm) -> (Bits<32/64>, u32)` |
| FP → int | `fcvt_w_s`, `fcvt_wu_s`, `fcvt_l_s`, `fcvt_lu_s`, `fcvt_w_d`, `fcvt_wu_d`, `fcvt_l_d`, `fcvt_lu_d` | `(Bits<32/64>, rm) -> (Bits<32/64>, u32)` |
| FP → FP | `fcvt_d_s`, `fcvt_s_h`, `fcvt_d_h` (widening, no `rm`); `fcvt_s_d`, `fcvt_h_s`, `fcvt_h_d` (narrowing, with `rm`) | `(Bits[, rm]) -> (Bits, u32)` |

FCLASS mask bits: 0 −inf, 1 −normal, 2 −subnormal, 3 −zero,
4 +zero, 5 +subnormal, 6 +normal, 7 +inf, 8 sNaN, 9 qNaN
(exactly one bit set).

## Semantics

- `sgnj`/`sgnjn`/`sgnjx` and `fmv_*` are bit operations: no flags,
  NaN payloads preserved bit-exactly, signaling NaNs do not raise
  NV. `fmv_x_w(a: Bits<32>) -> u64` sign-extends to 64 bits;
  `fmv_w_x(a: u64) -> Bits<32>` takes the low 32 bits;
  `fmv_x_d`/`fmv_d_x` are identity-width `u64` moves.
- Min/max: if exactly one operand is a NaN (any payload) the other
  is returned unchanged; two NaNs give the canonical NaN; a
  signaling NaN raises NV. `min(-0, +0) = -0`, `max(-0, +0) = +0`.
- Compare: `cmp_eq` is quiet (NV only for signaling NaN inputs);
  `cmp_lt`/`cmp_le` are signaling (NV for any NaN input). Any NaN
  makes the result `false`. `-0 == +0`.
- FP → int saturates RISC-V style: NaN converts to the largest
  positive value with NV; out-of-range (after rounding) saturates
  to the nearest endpoint with NV; NX iff the conversion was
  inexact, so an exactly-representable out-of-range integer raises
  NV only. A negative value rounding to zero for an unsigned target
  is in range (NX only); rounding to a negative integer saturates
  to 0 with NV. W-form results are `Bits<32>`; sign-extension to
  XLEN is the register-write side's job.
- Int → FP rounds per `rm`, NX iff inexact; cannot overflow for
  W/L sources into F/D.
- FP → FP widening is exact (sNaN raises NV and becomes the
  canonical NaN; qNaN becomes canonical, no NV); narrowing rounds
  per `rm` with OF/UF/NX as usual.

## Quirks / exclusions

- `rm` values 5..=7 are reserved in RISC-V; here they behave as
  RNE — defined, but do not rely on it architecturally.
- No H ↔ int conversions (`fcvt_h_w` etc.) and no `fmv` H forms;
  H is covered for classify/sgnj/min/max/cmp and H ↔ S/D only.
  Int → H overflow behavior is therefore unreachable through the
  public wrappers.
- No NaN-boxing: F results are plain `Bits<32>`; boxing into
  64-bit registers is the caller's job.
- The generic engine (`pure::{unpack, finite_parts, round_pack,
  classify, sgnj, minmax, compare, int_to_fp, fp_to_int, fp_to_fp,
  canonical_nan, infinity, order_key, bitlen}`) is public because
  `fp_addmul` shares it; prefer the concrete wrappers above.

## Equivalence judge

Golden = RISC-V semantics, in `tests/fp_foundation.rs`:
(1) exhaustive over all 65,536 H patterns for classify and H→S/D
widening, exhaustive-H × special-subset for sgnj/min/max/cmp
against an exact golden; (2) directed TestFloat-style vectors for
specials, all five rounding modes, saturation endpoints, and flag
combinations in F and D; (3) randomized F/D vectors against host
`f32`/`f64` arithmetic (RNE) for conversions, plus F→D→F
round-trip cross-checks. No SAT miter: the pure helpers have no SV
emission yet, and exhaustive-H plus exact-golden sampling is the
stronger judge at these widths. Result: 5/5 tests pass (verified
at this revision; the module header defers to the tranche report).

## Source / license

Structure follows FPnew (ETH Zurich / University of Bologna):
`fpnew_classifier.sv`, `fpnew_rounding.sv`, `fpnew_noncomp.sv`
(SGNJ/MINMAX/CMP/CLASSIFY), and `fpnew_cast_multi.sv` (F2F/F2I/
I2F), decomposed into per-operation pure helpers. FPnew is licensed
under the Solderpad Hardware License v0.51, which permits electing
treatment under the Apache License 2.0; that election is made here
(verified against `LICENSE.solderpad` in the FPnew tree, alongside
`LICENSE.apache`).
Copyright 2019 ETH Zurich and University of Bologna.
`SPDX-License-Identifier: Apache-2.0` at file level (election
stated in the header; no SPDX tag in the file) — **not** covered by
a blanket MIT grant.

## Usage

```rust
use ratchet::Bits;
use ratchet_stdlib::fp_foundation::pure;

let one = Bits::<32>::from_u64(0x3f80_0000);
let qnan = Bits::<32>::from_u64(0x7fc0_0000);
assert_eq!(pure::f32_classify(one), 1 << 6); // +normal
assert_eq!(pure::f32_min(qnan, one), (one, 0)); // NaN operand dropped
let (w, flags) = pure::fcvt_w_s(Bits::<32>::from_u64(0x3fc0_0000), 0);
assert_eq!((w, flags), (Bits::<32>::from_u64(2), 1)); // 1.5 -> 2, NX
```

Helper names expand per format: `f16_classify f32_classify f64_classify`,
`f{16,32,64}_sgnj/sgnjn/sgnjx`, `f{16,32,64}_min/max`,
`f{16,32,64}_cmp_eq/cmp_lt/cmp_le`, plus `fcvt_s_wu fcvt_s_l fcvt_s_lu
fcvt_d_wu fcvt_d_l fcvt_d_lu` and the remaining fcvt/fmv forms in the table.
