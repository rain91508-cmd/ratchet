# Integer M unit (`ratchet_stdlib::m_unit`)

Pipelined multiplier (including Zbc CLMUL), serial divider, and
word-operation operand preparation / result sign-extension,
translated to CL. Source: `crates/ratchet-stdlib/src/m_unit.rs`.
Tests: `crates/ratchet-stdlib/tests/m_unit.rs`.

## Components

| Component | Parameters | Interface | Latency / throughput | Ready class |
|---|---|---|---|---|
| `MultiplierCL<XLEN, IDW>` | `XLEN` 32 or 64, `IDW >= 1` (asserted) | `issue(MulReq)`, queries `valid()`, `result() -> Bits<XLEN>`, `trans_id() -> Bits<IDW>` | latency exactly 1 cycle; throughput 1/cycle, no backpressure | **E** on the valid-qualified contract |
| `SerDivCL<WIDTH, IDW>` | `WIDTH` 32 or 64, `IDW >= 1` (asserted) | `issue(DivReq)`, `flush()`, `take_result()`, queries `in_ready()`, `out_valid()`, `result() -> Bits<WIDTH>`, `id_out() -> Bits<IDW>` | data-dependent (formula below); one division in flight | **P** (ready waveform; see quirks) |
| `pure::{clmul, clmulh, clmulr, clmul_full}` | `W <= 64` | `Bits<W>` in/out, combinational | 0 cycle | **E** |
| `serdiv_latency::<WIDTH>(op, a, b) -> u32` | `WIDTH` 32 or 64 | pure function | exact accept→`out_valid` cycles | — |

`MulReq { op: MulOp, a: Bits<XLEN>, b: Bits<XLEN>, id: Bits<IDW> }`,
`DivReq { op: DivOp, a: Bits<WIDTH>, b: Bits<WIDTH>, id: Bits<IDW> }`.
Both components are `#[cl_component(synth)]`, `construct()` takes
no arguments. The `id` is carried through untouched and presented
with the result.

## Multiplier contract

- Ops (`MulOp`): `Mul`, `Mulh`, `Mulhsu`, `Mulhu`, `Mulw`, `Clmul`,
  `Clmulh`, `Clmulr`. CLMUL is always implemented. `Mulw` returns
  the low 32 bits of the product sign-extended to `XLEN` (identity
  at `XLEN = 32`); high-half ops select the full 2·XLEN product's
  high half with upstream sign selection (both operands signed for
  `Mulh`, only `a` for `Mulhsu`, neither otherwise, incl. `Mulw`).
- `issue` is always ready, one per cycle (a second `issue` in the
  same cycle is not ready). `valid()`/`result()`/`trans_id()`
  present the issued operation in the cycle after `issue`, for
  exactly that one cycle; a query in the issue cycle returns the
  previous operation's outputs. Back-to-back issue sustains
  1 result/cycle.
- Don't-care difference: on a cycle with no `issue`, only `valid()`
  falls; the datapath registers hold, whereas upstream reloads them
  from the input wires. `result()`/`trans_id()` therefore differ
  from upstream only in cycles where `valid()` is false.
- `pure::clmul_full(a, b)` returns `(high, low)` XLEN halves of the
  2·XLEN carry-less product; `clmul`/`clmulh` are the halves,
  `clmulr` is bits `[2W-2 : W-1]`.

## Divider contract

- Ops (`DivOp`): `Div`, `Divu`, `Rem`, `Remu`, and word forms
  `Divw`, `Divuw`, `Remw`, `Remuw`. Word forms prepare operands
  internally: low 32 bits sign-extended (signed) or zero-extended
  (unsigned) to `WIDTH`, the division runs the full `WIDTH`
  iteration on the extended operands (word-op latency is the
  extended values' latency, not a 32-bit divider's), and the result
  is the low 32 bits sign-extended to `WIDTH` (identity at 32).
- `issue` ready exactly when `Idle` and no `flush()` was already
  presented this cycle. `take_result()` ready exactly when
  `out_valid()`; taking in the first `out_valid` cycle returns the
  unit to `Idle` the next cycle (minimum issue-to-issue spacing =
  latency + 1). Not taking holds `out_valid()` with a stable
  result indefinitely.
- Latency, exact and data-dependent. Let `div_shift` be the
  alignment count (`lzc_b - shift_a` on the sign-adjusted LZC
  inputs; `serdiv_latency` computes it from the presented operands,
  word preparation included):
  - early-out — divisor zero, divisor −1 (signed), or
    `|divisor| > |dividend|` — `out_valid()` 1 cycle after accept;
  - otherwise `out_valid()` first asserts `div_shift + 2` cycles
    after the accept cycle.
  - Range at `WIDTH = 64`: 1..=65 cycles (65 when `div_shift = 63`,
    e.g. `INT_MIN / 1` signed or `2^63 / 1` unsigned).
- `flush()` abandons any in-flight division (no result is ever
  presented for it), returns the FSM to `Idle` at the cycle edge,
  and suppresses a same-cycle `issue` load. `out_valid()` in the
  flush cycle itself is unaffected. Ordering: call `flush()`
  before `issue()` in a cycle; then `issue` is not ready and must
  be re-presented. If `issue` was already accepted earlier in the
  cycle, the flush drops it.
- RISC-V edge semantics: division by zero gives quotient all-ones,
  remainder = dividend (both signs, word forms included); signed
  overflow `INT_MIN / -1` gives `INT_MIN`, remainder 0 (word form
  likewise sign-extended).

## Quirks / exclusions

- Divider ready class **P**: `in_ready()`/`issue` readiness is
  exactly `Idle` (and no flush already presented), which is the
  upstream `STABLE_HANDSHAKE = 1` waveform; with the upstream
  default (`= 0`) `in_rdy_o` falls in the accept cycle itself and
  is high in `Idle` even under flush. Latency, `out_valid`,
  result, and id are exact.
- `take_result()` is not ready outside the output states (upstream
  ignores `out_rdy_i` there); present it only when `out_valid()`.
- One upstream wrapper quirk is not replicated: a division op
  merely *presented* while the divider is busy/flushing has no
  effect here (upstream would update its word-op register and
  corrupt an in-flight result's sign-extension; unreachable in the
  upstream core, which never presents while not ready).
- Output arbitration between multiplier and divider and input
  decode are core integration, not library blocks: compose both
  components and arbitrate at the consumer, presenting
  `take_result()` only in cycles the divider result is consumed.
  `flush()` does not flush the multiplier; do not `issue` a flushed
  multiplier op.
- Reset is construction defaults / `Sim::tick_reset` (registers
  zero, `valid`/`out_valid` low, divider `Idle`); no separate
  reset port.

## Equivalence judge

- Formal (original SV vs independent RISC-V golden; yosys slang
  frontend + SymbiYosys + Bitwuzla, harness stubs only for config
  types and the LZC leaf, source files unmodified): multiplier at
  `XLEN = 32`, BMC depth 8 over all ops, plus k-induction proof
  restricted to the CLMUL ops (bit-reversal datapath vs Zbc
  definition, unbounded); divider at `WIDTH = 8`, BMC depth 24
  (past maximum latency), every result/id and the exact latency
  formula checked under arbitrary ready/flush/valid. Full
  k-induction over the 32-bit product ops did not close
  (solver-bound, not a counterexample); the product datapath is
  covered by the BMC, the replay, and golden tests at 32/64.
- Stimulus replay against the unmodified original SV under
  Verilator: wrapper at `XLEN = 64` (2,338 cycles, incl.
  multiplier/divider output-collision stall and flush variants),
  divider direct at 64 (1,735 cycles) and 32 (1,000 cycles),
  multiplier direct at 32 (178 cycles); per-cycle stimulus and
  expected valid/ready/result/id embedded in `tests/m_unit.rs`.
- Directed + randomized golden-model tests (independent i128/u128
  M-extension semantics, exact cycle counting, throughput, flush,
  backpressure hold, schedule-seed invariance).
- Result at landing: formal proofs pass, replay and golden tests
  pass in debug and release, driver clean. `tests/m_unit.rs`:
  13/13 pass (verified at this revision).

## Source / license

Translated from CVA6 `core/multiplier.sv` (Florian Zaruba) and
`core/serdiv.sv` (Michael Schaffner, Andreas Traber), revision
`bc70d82`, plus the DIVW/REMW operand/result preparation of
`core/mult.sv` (that file carries no license header of its own;
the repository `LICENSE` applies).
Copyright 2018 ETH Zurich and University of Bologna.
`SPDX-License-Identifier: SHL-0.51` — the Solderpad Hardware
License 0.51 permits the licensee, at its option, to treat the work
as licensed under the Apache License Version 2.0; that election is
made for this file. **Apache-2.0 at file level; no MIT grant is
claimed** (not blanket MIT OR Apache-2.0).

## Usage

```rust
use ratchet::{bind, Bits, Caller, Sim};
use ratchet_stdlib::m_unit::{MulOp, MulReq, MultiplierCL};

let mut sim = Sim::new();
let dut = sim.add(MultiplierCL::<64, 4>::construct());
let mut issue = Caller::unbound();
let mut valid = Caller::unbound();
let mut result = Caller::unbound();
bind(&mut issue, &dut, MultiplierCL::issue_ref());
bind(&mut valid, &dut, MultiplierCL::valid_ref());
bind(&mut result, &dut, MultiplierCL::result_ref());
sim.declare_external(&issue);
sim.declare_external(&valid);
sim.declare_external(&result);
sim.elaborate().expect("elaborate");

sim.tick_with(|| {
    assert!(issue
        .try_call(MulReq {
            op: MulOp::Mul,
            a: Bits::<64>::from_u64(6),
            b: Bits::<64>::from_u64(7),
            id: Bits::<4>::from_u64(1),
        })
        .is_some());
});
// Next cycle: the result is presented for exactly one cycle.
sim.tick_with(|| {
    assert_eq!(valid.try_call(()), Some(true));
    assert_eq!(result.try_call(()), Some(Bits::<64>::from_u64(42)));
});
```

Divider use is the same shape with `SerDivCL::<WIDTH, IDW>`,
`DivReq`, and `issue`/`flush`/`take_result`/`in_ready`/
`out_valid`/`result`/`id_out` callers (see the `DivH` harness in
`tests/m_unit.rs`); poll `out_valid()` or precompute the cycle with
`serdiv_latency::<WIDTH>(op, a, b)`, then `take_result()`.
Internal state type (not selection API): `DivState`.
