# FP divide / square root (`ratchet_stdlib::fp_divsqrt`)

Iterative radix-2 digit-recurrence `FDIV`/`FSQRT` component for
the F (binary32) and D (binary64) formats: exact fixed latency,
canonical NaN, all five RISC-V rounding modes, `fflags` out.
Operands/result are IEEE bit patterns in `Bits<W>`; no float
storage. Source: `crates/ratchet-stdlib/src/fp_divsqrt.rs`.
Tests: `crates/ratchet-stdlib/tests/fp_divsqrt.rs`.

Ready class **P** with respect to the FPnew wrapper contract:
functional results and flags are exact and the valid/ready shape
matches, but the ready waveform and latency are this unit's own
(the upstream vendor core's data-dependent SRT latency is neither
reproduced nor observable from the wrapper). Against the contract
stated here the unit is exact (E-class behavior).

## Components

| Component | Parameters | Interface |
|---|---|---|
| `FpDivSqrtCL<W, EXP, MAN>` | `W = 1 + EXP + MAN`, `MAN` 2..=52, `EXP >= 2`, `W <= 64` (asserted) | `req(FpDivSqrtReq<W>)`, `deq() -> FpDivSqrtResp<W>`, `busy() -> bool`, `resp_ready() -> bool` |
| `FpDivSqrt32CL` | alias `FpDivSqrtCL<32, 8, 23>` (F) | same, `Bits<32>` |
| `FpDivSqrt64CL` | alias `FpDivSqrtCL<64, 11, 52>` (D) | same, `Bits<64>` |
| `fp_divsqrt_latency(man) -> u32` | mantissa bits | recurrence-path latency `MAN + 5` |
| `pure::{fp_classify, fp_round, fp_divsqrt_setup, fp_divsqrt_step}` | format generics | recurrence engine, also re-exported at module root |

`FpDivSqrtReq { op: FpDivSqrtOp::{Div, Sqrt}, rm: Bits<3>,
a: Bits<W>, b: Bits<W> }` with constructors
`FpDivSqrtReq::div(rm, a, b)` / `::sqrt(rm, a)` (`b` ignored for
sqrt). `FpDivSqrtResp { result: Bits<W>, fflags: Bits<5> }`.
The component is `#[cl_component(synth)]`; `construct()` takes no
arguments. The two aliases are the intended instantiations; there
is no H (binary16) alias.

## Formats, rounding, flags

| Format | Type | Sign/exp/frac bits | Bias | Canonical NaN | Recurrence latency |
|---|---|---|---|---|---|
| F (binary32) | `Bits<32>` | 1/8/23 | 127 | `0x7fc0_0000` | 28 cycles |
| D (binary64) | `Bits<64>` | 1/11/52 | 1023 | `0x7ff8_0000_0000_0000` | 57 cycles |

Rounding mode `rm` is the RISC-V `frm` encoding in `Bits<3>`:
`RM_RNE` 000, `RM_RTZ` 001, `RM_RDN` 010, `RM_RUP` 011,
`RM_RMM` 100 (constants at module root). The caller resolves
`frm`/DYN (111) before issuing, as a decoder would. Reserved
encodings 101/110/111 return the canonical NaN with NV (defined,
unreachable from a conforming decoder).
`fflags` is RISC-V order in `Bits<5>`: NV=16, DZ=8, OF=4, UF=2,
NX=1 (`FLAG_*` constants at module root).

## Interface contract

- One operation in flight. `req` ready only when idle and no
  result is held; a `req` offered while busy or while a result is
  held is simply not ready (caller holds it). `deq` ready exactly
  when a result is held and not yet taken; the result is held
  indefinitely under backpressure. `busy()` is true already in
  the `req` cycle and while a result is held; `resp_ready()` is
  "`deq` would be ready".
- Latency, exact: `req` accepted in cycle N ⇒ `deq` ready in
  cycle N + L, where
  - finite nonzero operands on the recurrence path:
    **L = MAN + 5** (F: 28, D: 57). One quotient/root bit per
    cycle; **no early termination** — exact results take the full
    latency, so latency does not depend on operand values beyond
    the special-case split;
  - special cases (any NaN/inf/zero operand, sqrt of a negative,
    reserved `rm`): **L = 2**.
  - Minimum `req`-to-`req` period is L + 1 cycles (`deq` in
    N + L, next `req` accepted in N + L + 1). Throughput is
    therefore 1 op per 29 (F) / 58 (D) cycles on the recurrence
    path; this is a latency unit, not a pipelined one.

## Semantics

- Canonical NaN for every NaN result, whatever the input payloads
  or signs. NV for sNaN inputs, 0/0, inf/inf, and sqrt of a
  negative (including −inf); a qNaN input alone raises nothing.
- Finite nonzero / 0 = signed inf with DZ. 0 / finite = signed
  zero, exact. Finite / inf = signed zero, exact. Inf / finite =
  signed inf. `sqrt(+inf) = +inf`, `sqrt(+0) = +0`,
  `sqrt(-0) = -0`, all exact.
- Subnormal inputs normalized exactly; subnormal results with
  gradual underflow. UF follows tininess-after-rounding: UF+NX
  when the rounded result is tiny (subnormal or zero) and inexact;
  rounding up to the minimum normal raises NX only.
- Overflow: OF+NX, result inf or max-finite per mode and sign
  (RNE/RMM: inf; RTZ: max-finite; RDN: −inf/+max-finite;
  RUP: −max-finite/+inf).
- NX exactly when the rounded result differs from the exact
  result. Correct rounding in all five modes from exact
  guard/round/sticky (sticky = sticky-position bit OR final
  remainder nonzero, exact for both div and sqrt).

## Quirks / exclusions

- No H format alias, no tag/id passthrough, no flush/abort port:
  an accepted operation always runs to its result, and the result
  must be taken before the next `req`.
- NaN-boxing of F results in 64-bit registers is the caller's job;
  the F boundary is unboxed `Bits<32>`.
- The classify/normalize/round helpers are self-contained in this
  module and duplicate `fp_foundation`'s where they overlap (the
  funnel here is div/sqrt-shaped); use the component interface,
  not the helpers, unless driving the recurrence directly in
  tests (`fp_divsqrt_setup` → `fp_divsqrt_step` until
  `state.phase == 2`).
- Radix-2 recurrence is the deliberate simple point: one bit per
  cycle. A radix-4 step could halve latency behind the same
  interface and funnel, but is not implemented.

## Equivalence judge

No original RTL is available to replay against (below), so the
judge is golden semantics, stated honestly, in
`tests/fp_divsqrt.rs`: (1) directed vectors from an independent
exact-rational Python model (fractions for div, integer-sqrt
bounds for sqrt; its own rounding funnel and flag rules) covering
specials, all rounding modes plus reserved encodings, subnormal
in/out, overflow/underflow boundaries, ties, known constants —
embedded as `VEC32`/`VEC64`; (2) randomized comparison (both
formats, both ops, all modes, distributions biased to subnormals,
boundary exponents, specials) against an exact scaled-integer
golden model in the test file, driving the pure recurrence
directly, plus component-level Sim runs for handshake/latency,
backpressure hold, and back-to-back period; (3) RNE cross-check
against host IEEE `f32`/`f64` div/sqrt, canonicalizing NaNs.
Formal equivalence against a small-format original was not run:
there is no original. Result: 8/8 tests pass (verified at this
revision).

## Source / license

Authored datapath: what is taken from FPnew is the *contract
shape* of its div/sqrt wrapper (two operands + rounding mode in,
result + status out, valid/ready both sides, one operation in
flight, result held under backpressure, `busy` indication). The
FPnew div/sqrt cores themselves are vendor units not present as
translatable RTL in the FPnew tree, so no upstream code is
translated in this file; the legacy PULP unit was rejected for a
known rounding defect, and HardFloat's small div/sqrt is the shape
reference for the recurrence, not translated code. Interface
conventions follow FPnew (SHL-0.51, ETH Zurich / University of
Bologna); semantics follow the RISC-V unprivileged ISA (F/D).
`SPDX-License-Identifier: MIT OR Apache-2.0` at file level; no
SHL-0.51 code is reproduced.

## Usage

```rust
use ratchet::{bind, Bits, Caller, Sim};
use ratchet_stdlib::fp_divsqrt::{FpDivSqrt32CL, FpDivSqrtReq, RM_RNE};

let mut sim = Sim::new();
let dut = sim.add(FpDivSqrt32CL::construct());
let mut req = Caller::unbound();
let mut deq = Caller::unbound();
bind(&mut req, &dut, FpDivSqrt32CL::req_ref());
bind(&mut deq, &dut, FpDivSqrt32CL::deq_ref());
sim.declare_external(&req);
sim.declare_external(&deq);
sim.elaborate().expect("elaborate");

// 1.0 / 2.0 = 0.5 exact; recurrence path, deq ready 28 cycles later.
sim.tick_with(|| {
    let r = FpDivSqrtReq::div(
        RM_RNE,
        Bits::<32>::from_u64(0x3f80_0000),
        Bits::<32>::from_u64(0x4000_0000),
    );
    assert!(req.try_call(r).is_some());
});
let mut resp = None;
for _ in 0..40 {
    sim.tick_with(|| resp = deq.try_call(()));
    if resp.is_some() {
        break;
    }
}
let resp = resp.expect("result");
assert_eq!(resp.result, Bits::<32>::from_u64(0x3f00_0000));
assert_eq!(resp.fflags, Bits::<5>::from_u64(0));
```
Internal state types (not selection API): `FpClass`, `FpDivSqrtState`.
