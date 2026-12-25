# Pipeline example (`ratchet_stdlib::pipeline`)

A small in-order 3-stage pipeline (fetch → decode → execute →
retire sink) as a hierarchy of CL components: an end-to-end
modeling exercise, not a reusable core. Source:
`crates/ratchet-stdlib/src/pipeline.rs`.
Tests: `crates/ratchet-stdlib/tests/pipeline.rs`.

Ready class **E** against the contract stated here (authored
example; no upstream waveform exists to match).

```text
FetchCL --enq(bypass)--> BypassQueueCL<FetchPkt,2> --deq--> DecodeCL
DecodeCL --enq(pipe)--> NormalQueueCL<DecPkt,2> --deq--> ExecuteCL
ExecuteCL --recv--> RetireSinkCL
ExecuteCL --redirect(bypass)--> FetchCL
```

## Components

| Component | Parameters | Interface | Role |
|---|---|---|---|
| `FetchCL` | `construct(imem: [Instr; PROG_LEN])` | `redirect(u32)` callee, `send: Caller<FetchPkt, ()>` | PC + fixed instruction memory; ≤1 issue/cycle |
| `DecodeCL` | `construct()` | `deq_in: Caller<(), FetchPkt>`, `send: Caller<DecPkt, ()>` | pass-through, 1-entry holding slot, stamps `latency` |
| `ExecuteCL` | `construct()` | `deq_in: Caller<(), DecPkt>`, `retire: Caller<RetirePkt, ()>`, `redirect: Caller<u32, ()>` | register file `[i64; 8]`, multi-cycle DIV, flush |
| `RetireSinkCL` | `construct()` | `recv(RetirePkt)`, `retired_count() -> u64`, `trace() -> Vec<(u32, i64)>` | retire log (64 entries), `halted` flag |
| `TopPipelineCL` | `construct(sim, imem) -> CompHandle<TopPipelineCL>` | `status: Caller<(), u64>` (forwarded `retired_count`); public child handles `fetch`, `fd_queue`, `decode`, `de_queue`, `execute`, `sink` | wires the stages and both queues |

Types: `Op { Addi, Add, Sub, Div, Beq, Bne, Halt }`;
`Instr { op, rd: u8, rs1: u8, rs2: u8, imm: i64, target: u32 }`;
`FetchPkt { pc, instr, fresh }`; `DecPkt { pc, instr, fresh,
latency }`; `RetirePkt { pc, result: i64, halt }`.
Constants: `PROG_LEN = 16`, `DIV_LATENCY = 6`.
`demo_program() -> [Instr; PROG_LEN]` is the built-in test program.

All five are `#[cl_component(synth)]` (D1 decision 2026-12-25:
the retire log is a fixed 64-entry register file with capacity
readiness-enforced, `recv` ready only while `count < 64`; the
top is pure wiring over synth children, as `TopCL`).

## Interface contract

- Throughput 1 instruction/cycle when unstalled. Fetch→retire-send
  latency is 1 cycle for normal ops: decode dequeues the same cycle
  fetch enqueues (bypass queue), execute dequeues the cycle after
  decode enqueues (normal queue) and completes that cycle. A
  dependent instruction executing the next cycle reads the updated
  register (writeback commits between cycles).
- `Div` occupies execute for `DIV_LATENCY` (6) cycles total;
  execute does not dequeue meanwhile, both queues fill, decode
  holds its packet, and fetch stalls (counted in
  `FetchCL::stall_cycles`; `DecodeCL` has its own `stall_cycles`
  and `forwarded` counters).
- Taken `Beq`/`Bne` resolves in execute and calls `redirect`
  (`vis = bypass`): fetch consumes it the same cycle and issues no
  further wrong-path instruction that cycle; the first instruction
  fetched after the redirect is marked `fresh`. Younger packets
  already queued are flushed at execute ingress — execute drops
  dequeued packets (1/cycle, counted in `ExecuteCL::dropped`) until
  the `fresh` packet.
- Fetch stops after issuing `Halt`, or when `pc >= PROG_LEN`.
  `RetirePkt.result` is the written value for ALU ops, 1/0
  (taken/not) for branches, and `regs[rs1]` for `Halt`.
- Backpressure is lossless end to end; every stage holds its
  packet until the next queue/stage accepts.

## Quirks / exclusions

- Instruction set is only the seven `Op` variants: no memory ops,
  no jumps other than `Beq`/`Bne` to an absolute `target` pc, no
  exceptions. Program length is fixed at 16; there is no way to
  load a different length.
- Register indices are unchecked array indices into `[i64; 8]`
  (`rd`/`rs1`/`rs2 >= 8` panics), and `r0` is **not** hardwired to
  zero — an op with `rd = 0` writes it.
- Arithmetic is plain `i64`: division by zero (and `i64::MIN / -1`)
  is not handled and faults; no wrapping semantics are specified.
- Execute **asserts** its `retire` and `redirect` `try_call`s
  succeed (always-ready by construction in this hierarchy). A
  consumer that can backpressure retire needs a holding slot in
  execute; nothing in the interface type states the property.
- `RetireSinkCL` log is fixed at 64 entries; retiring more indexes
  out of bounds. Its `recv` is always ready (slot consumed in
  COMMIT), so the halt is observed one tick after execute sends it.
- Counters (`stall_cycles`, `issued`, `forwarded`, `dropped`,
  `completed`) are public state fields for inspection, updated via
  `#[next]`; values read after a tick lag the committing cycle.

## Equivalence judge

Authored example, judged by `tests/pipeline.rs` against the demo
program's known behavior: exact retire trace (pcs 0..=9, 12..=15;
flushed 10/11 never retire, 12 retires exactly once), exact cycle
count (23 ticks to halt-observed, incl. DIV occupancy, 2 flush
cycles, and the sink commit tick), fetch stall count (3), final
register state, schedule-seed invariance (seeds `None`/42/7), and
mid-run reset re-running identically. Result: 4/4 tests pass
(verified at this revision).

## Source / license

Authored in this repository; `pipeline.rs` carries no per-file
license header. Workspace license applies:
`SPDX-License-Identifier: MIT OR Apache-2.0`
(root `LICENSE-MIT` / `LICENSE-APACHE`). Queues are the core
components documented in `core.md`.

## Usage

```rust
use ratchet::Sim;
use ratchet_stdlib::pipeline::{demo_program, TopPipelineCL};

let mut sim = Sim::new();
let top = TopPipelineCL::construct(&mut sim, demo_program());
let status = top.borrow().status.clone();
sim.declare_external(&status);
sim.elaborate().expect("pipeline elaborates");

let sink = top.borrow().sink.clone();
let mut cycles = 0u64;
while !sink.borrow().halted {
    cycles += 1;
    assert!(cycles <= 200);
    sim.tick_with(|| {
        let _ = status.try_call(());
    });
}
assert_eq!(cycles, 23);
assert_eq!(sink.borrow().trace().len(), 14);
```
