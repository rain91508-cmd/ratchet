# Low-precision FP (`ratchet_stdlib::lowprec_fp`)

FP16, BF16, and the 8-bit encodings E5M2/E4M3 (OCP and AMD
FNUZ variants): classifier, sign injection, min/max, compare,
the cast funnel to/from FP32/FP64/integers, widening FMA into
FP32, the E4M3 special-value policy layer, and
stochastic-rounding conversion. `#[cl_pure]` pure helpers over
`Bits<8>`/`Bits<16>`/`Bits<32>`/`Bits<64>` bit patterns; no
float storage anywhere. Source:
`crates/ratchet-stdlib/src/lowprec_fp.rs`. Tests:
`crates/ratchet-stdlib/tests/lowprec_fp.rs`, formal miter in
`crates/ratchet-stdlib/tests/lowprec_fp_formal/`. Companions:
`fp_foundation.md` (H/F/D engine reused for FP16/BF16),
`fp_addmul.md` (FMA core reused for widening FMA).

Every helper is combinational: result and flags in the same
cycle, no latency, no state. Ready class **E** functionally
(exact stated semantics); ready is n/a.

## Formats — there is no bare "FP8"

Every 8-bit helper names its encoding *and* policy; the byte
alone does not determine the value.

| Name | E/M | Bias | Inf | NaN codes | Max finite | −0 |
|---|---|---|---|---|---|---|
| `f16` | 5/10 | 15 | yes | exp=31, mant≠0 (sNaN: top mant bit 0) | 65504 | yes |
| `bf16` | 8/7 | 127 | yes | exp=255, mant≠0 (sNaN likewise) | ~3.39e38 | yes |
| `e5m2_ocp` | 5/2 | 15 | yes | exp=31, mant≠0, **all quiet** | 57344 (`0x7b`) | yes |
| `e4m3_ocp` | 4/3 | 7 | **no** | only `0x7f`/`0xff` | 448 (`0x7e`) | yes |
| `e4m3_fnuz` | 4/3 | **8** | **no** | only `0x80` | 240 (`0x7f`) | **no** |
| `e5m2_fnuz` | 5/2 | **16** | **no** | only `0x80` | 57344 (`0x7f`) | **no** |

FNUZ is byte-incompatible with OCP (bias +1, `0x80` is NaN
not −0, `0x7f` is max-finite not NaN). FPnew's names for
these ("FP8" = E5M2, "FP16ALT" = BF16) are not used.

Rounding mode `rm: u32` is the RISC-V `frm` encoding
(0 RNE, 1 RTZ, 2 RDN, 3 RUP, 4 RMM; 5..=7 behave as RNE).
Flags are RISC-V `fflags` bits (NV=16, DZ=8, OF=4, UF=2,
NX=1); DZ is never raised. Subnormals in/out, tininess after
rounding, no flush anywhere.

## Components (pure helpers)

All helpers live in `lowprec_fp::pure`, re-exported at the
module root. Flag-returning helpers return `(result, flags)`.

| Group | Functions | Signature shape |
|---|---|---|
| Classify | `{f16,bf16,e5m2_ocp,e4m3_ocp,e4m3_fnuz,e5m2_fnuz}_classify` | `(Bits) -> u32` FCLASS mask |
| Sign inject | `x_sgnj/sgnjn/sgnjx` for f16/bf16/e5m2_ocp/e4m3_ocp (not FNUZ) | `(a, b) -> Bits`, no flags |
| Min/max | `x_min`, `x_max` (all six formats) | `(a, b) -> (Bits, u32)` |
| Compare | `x_cmp_eq/lt/le` (all six) | `(a, b) -> (bool, u32)` |
| Widening cast | `x_to_f32`, `x_to_f64`; 8-bit also `x_to_bf16`, `x_to_f16` | `(Bits) -> (Bits, u32)`, exact |
| Narrowing cast | `f32_to_x`, `f64_to_x`, `bf16_to_x`, `f16_to_x` (+ policy suffixes below) | `(Bits, rm) -> (Bits, u32)` |
| 16↔16 cast | `f16_to_bf16`, `bf16_to_f16` | `(Bits<16>, rm) -> (Bits<16>, u32)` |
| OCP↔FNUZ cast | `e4m3_ocp_to_e4m3_fnuz_sat`, `e4m3_fnuz_to_e4m3_ocp_{ovf,sat}`, E5M2 pair likewise | `(Bits<8>, rm) -> (Bits<8>, u32)` |
| FP → int | `x_to_{i32,u32,i64,u64}` (all six) | `(Bits, rm) -> (Bits<32/64>, u32)` |
| Int → FP | `{i32,u32,i64,u64}_to_x` (+ policy suffixes) | `(Bits<32/64>, rm) -> (Bits, u32)` |
| Widening FMA | `{fmadd,fmsub,fnmadd,fnmsub}_{bf16,f16}_to_f32` | `(Bits<16>, Bits<16>, Bits<32>, rm) -> (Bits<32>, u32)` |
| Stochastic | `{f32,bf16}_to_{e4m3,e5m2}_ocp_stochastic_sat`, `f32_to_bf16_stochastic_sat`, `f32_to_e4m3_fnuz_stochastic_sat` | `(Bits, rbits: u32) -> (Bits, u32)` |

Overflow-policy suffixes on narrowing casts: plain name =
IEEE overflow rule (inf or max-finite by mode) for
f16/bf16/e5m2_ocp targets, with a `_sat` variant that always
saturates to max-finite; `e4m3_ocp` targets are always
suffixed — `_ovf` (overflow → canonical NaN `0x7f`) or `_sat`
(overflow → ±448); FNUZ targets are `_sat` only (FNUZ always
saturates). Integer operands/results are two's-complement
patterns in `Bits<32>`/`Bits<64>`; the `i`/`u` in the name
selects signedness, not a Rust integer type.

## Semantics

- FP16/BF16 are IEEE/RISC-V: sNaNs raise NV (min/max,
  signaling compare, conversions; not sign injection, not
  quiet compare of a qNaN); NaN results are canonical
  (`0x7e00` / `0x7fc0`).
- 8-bit encodings have all-quiet NaNs (OCP/Zvfofp8min
  policy): no 8-bit NaN ever raises NV. Canonical NaN is
  `0x7f` (OCP, either input sign) or `0x80` (FNUZ). An
  FP16/BF16/FP32/FP64 sNaN converted *into* an 8-bit format
  raises NV and yields the canonical NaN; an 8-bit NaN
  converted out yields the destination canonical qNaN, no NV.
- Min/max drop a single NaN operand (other returned
  bit-exact); two NaNs give canonical. `min(−0,+0)=−0`,
  `max(−0,+0)=+0` where −0 exists. Compare: any NaN → false;
  `−0 == +0`. Sign injection is a bit operation; not provided
  for FNUZ (sign-flipping `+0` would manufacture NaN `0x80`).
- Classify is the FCLASS mask (0 −inf … 9 qNaN, one bit
  set); inf bits never occur for E4M3/FNUZ, sNaN bit never
  for 8-bit formats, −zero bit never for FNUZ.
- Narrowing rounds once, directly from the named source —
  never compose narrowing casts silently (FP32→BF16→E4M3 ≠
  FP32→E4M3; both provided, named by source).
- E4M3-OCP overflow: the result rounded on the extended
  grid (top-binade spacing, next grid point 480) exceeds
  448. RNE 464→448 (tie-even, NX only), 465→overflow;
  RTZ 479→448, 480→overflow; RUP 449→overflow. OVF→`0x7f`,
  SAT→±448, both OF+NX. Infinity input follows the same
  policy (OF+NX). FNUZ saturates likewise; −0 and
  tiny-negative-rounding-to-zero results are `+0`.
- FP→int saturates RISC-V style: NaN→largest positive + NV;
  out-of-range after rounding→endpoint + NV; NX iff inexact.
- Widening FMA is single-rounding exact: BF16×BF16 product
  ≤16 significand bits, FP16×FP16 ≤22, both exact in FP32's
  24 with nested exponent ranges, so widen-then-FMA *is* the
  correctly rounded mixed FMA (Zvfbfwma shape). FP32 FMA
  NaN/inf/zero-sign/flag semantics (`inf*0` NV even with a
  qNaN addend; canonical FP32 qNaN).
- Stochastic rounding (PTX `cvt.rs` shape): caller supplies
  `rbits`, one uniform random `u32` per conversion/lane; RNG
  is outside the block and its quality/independence is the
  caller's obligation. Round up in magnitude iff
  `rbits / 2^32 < frac`, `frac` = discarded fraction of one
  ulp (subnormal quantum in the subnormal range), so
  P(up) = `frac` exactly at 2^-32 granularity; exact inputs
  never round. Overflow/infinity saturate to max-finite
  (satfinite), NaN→canonical. Flags are authored (PTX has
  none): OF+NX on saturation, UF+NX tiny-inexact, else NX
  when inexact, NV only for an sNaN source.

## Quirks / exclusions

- No same-format 8-bit add/mul/FMA and no FP8 dot: census
  item 7 territory, separable. No NaN-boxing (plain `Bits`
  results; boxing is the caller's job).
- The generic policy engine (`pure::{unpack_policy,
  finite_parts_policy, round_pack_policy, classify_policy,
  minmax_policy, compare_policy, policy_to_fp, fp_to_policy,
  policy_to_policy, int_to_policy, policy_to_int,
  stochastic_inc, canonical_nan_policy, max_finite_policy}`)
  is public for reuse; prefer the concrete wrappers.

## Equivalence judge

No TestFloat format exists for the 8-bit encodings and no
TestFloat binary is built in the census tree, so the judge
is an authored exact-rational oracle in `tests/lowprec_fp.rs`
(grid-enumeration selection for 8-bit destinations, a
different construction from the implementation funnel):
exhaustive classify (256 + 65,536 codes), exhaustive 8-bit
min/max/compare (65,536 pairs × 4 formats), exhaustive
widening, exhaustive BF16/FP16→8-bit narrowing (65,536
sources × all modes × all policies), exhaustive OCP↔FNUZ,
exhaustive FP→int (8/16-bit sources), randomized
FP32/FP64 narrowing and int→FP, widening FMA vs host
`f32::mul_add` (120k random × 5 forms) plus directed
specials/flags, stochastic rounding exhaustive over BF16
sources at boundary `rbits` plus exact threshold/probability
counts and a fixed-seed statistical check. Formal miter
(`tests/lowprec_fp_formal/`, yosys SAT) proves the policy
decode/classify seam over free 8-bit inputs. Result: 12/12 tests pass in both debug and release
profiles; formal miter PASS (yosys SAT).

## Source / license

FP16/BF16/E5M2 structure follows FPnew (ETH Zurich /
University of Bologna): `fpnew_classifier.sv`,
`fpnew_rounding.sv`, `fpnew_noncomp.sv`,
`fpnew_cast_multi.sv`, `fpnew_fma_multi.sv`, decomposed into
pure helpers. FPnew is Solderpad Hardware License v0.51 with
an Apache-2.0 election, made here (verified against
`LICENSE.solderpad`/`LICENSE.apache` in the FPnew tree).
Copyright 2019 ETH Zurich and University of Bologna.
The E4M3/FNUZ policy layer and stochastic-rounding converts
are authored here (no upstream block exists) and offered
under MIT OR Apache-2.0; the file as a whole stays
Apache-2.0 at file level, not covered by a blanket MIT grant.

## Usage

```rust
use ratchet::Bits;
use ratchet_stdlib::lowprec_fp::pure;

let max_e4m3 = Bits::<8>::from_u64(0x7e); // 448, finite
assert_eq!(pure::e4m3_ocp_classify(max_e4m3), 1 << 6); // +normal
let (sat, flags) = pure::f32_to_e4m3_ocp_sat(
    Bits::<32>::from_u64(1000.0f32.to_bits() as u64), 0);
assert_eq!((sat, flags), (max_e4m3, 4 | 1)); // OF|NX
let (r, _) = pure::fmadd_bf16_to_f32(
    Bits::<16>::from_u64(0x3fc0), // 1.5
    Bits::<16>::from_u64(0x4000), // 2.0
    Bits::<32>::from_u64(0x3e80_0000), // 0.25
    0);
assert_eq!(r, Bits::<32>::from_u64(3.25f32.to_bits() as u64));
```
