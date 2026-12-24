# RAL (register abstraction layer)

Source: `crates/ratchet-verify/src/ral.rs`; demo + ports in
`src/example.rs` (`run_ral_example`, codec, TinyALU_reg,
vertical_reuse, UART). No memories/regfiles/multi-map/HDL backdoor
(audit: missing).

## Model

```rust
let block = RegBlock::new("top", 0x0)
    .reg(Register::new("CTRL", 0x00, vec![
        Field::new("enable", 0, 1, Access::Rw, 0),
        Field::new("mode", 1, 2, Access::Rw, 1),
        Field::new("busy", 3, 1, Access::Ro, 0),
    ]))
    .block(sub_block);            // dotted paths: "sub.REG"
```

- `Access::{Rw, Ro, Wo, W1c, Rc}` only. Field: name/lsb/width/access/
  reset; width 1..=64, reset masked. Overlapping fields refused —
  except WO/RO pairs sharing bits (TxRx-style data register).
- `.no_check()` on a field: hardware-set status; excluded from read
  checking, mirrored follows observed reads. Use for irq/status bits
  the predictor cannot know (STATUS.irq, INTR_STATE, RESULT, done).
  RO and WO fields are likewise excluded from read/reset checking.
- Desired vs mirrored: `set_field` changes desired; `update` writes
  differences. `Register::write_value()` = desired with W1C bits
  zeroed — desired-sourced writes must never clear a pending
  interrupt; explicit-value writes pass through for intentional clear.
- `randomize_desired(rng)`: RW/WO fields only. `reset_mirror()`,
  `register_map()`, `find/find_mut(path)`, `by_addr_mut(addr)`.

## Predictor

- `RalPredictor::new(block_rc)`; `attach(predictor, ctx, &analysis_port)`
  where the port carries `(BusAccess, BusRsp)` from a bus tap monitor.
  Writes update mirror; reads are checked field-by-field
  (`check_reads`), mismatches reported as
  `ral predictor read mismatch REG.field: expected .., read ..`.
  Unmapped address warns; bus error errors.
- Side effects: `predictor.on_write(|block, addr, data| ...)` runs
  after mirror update; adjust sibling registers with
  `Register::set_mirrored` (vertical_reuse CTL INC/DEC/CLR → R).
  Do not paper over side effects with `.no_check()` — that loses
  checking.
- Byte enables: `BusAccess { addr, write, data, byte_en }` predictor
  honors them; built-in sequences drive full-word accesses.
- Backdoor: `block.check_backdoor(ctx, |addr| dut.borrow().peek(addr))`,
  `block.poke(path, value, poke_fn)` updates hardware + mirror.

## Adapter and frontdoor sequences

- Bus speaks `BusAccess/BusRsp`: `IdentityAdapter`. Otherwise implement
  `RegAdapter<Req, Rsp>` (`reg2bus`/`bus2reg`) — the dyn variation slot.
- Built-ins (generic over adapter, compose via `body_boxed(fork_ctx)`):
  `ResetCheckSeq` (skips WO data registers — reading them has side
  effects), `MirrorCheckSeq`, `UpdateSeq`, `BitBashSeq` (RW fields
  all-ones/all-zeros, restores pre-bash desired), `RegWriteSeq`
  (desired or explicit value), `RegReadSeq` (optional direct check —
  do not combine direct check with an attached predictor; built-ins
  use observe-only reads so the predictor owns checking).
- Driver pattern: bus sequencer + interface driver task (pull item,
  wait `rdy`, call, respond, next cycle) + tap monitor → predictor.
  Driver/monitor hold no objections.

## Traps (all hit in ports)

- **UpdateSeq skips unchanged registers** — it cannot retrigger a
  start bit. Pulse-style CMD/start needs explicit `RegWriteSeq`
  writes per operation (TinyALU: stale RESULT read otherwise).
- **Reset-check reading a data register** publishes a spurious byte
  through an adaptor/scoreboard (codec TxRx, UART RDATA). Gate
  adaptor publication on enable state, as real DV does.
- **Mixed RW+W1C register**: desired writes clearing irq, intervening
  bus write discarding pending desired, overlap validation — fixed in
  framework (`write_value`, divergence-aware desired sync, mask-based
  overlap check) with regression tests; do not reintroduce by writing
  raw desired values.
- **CL purity in DUT**: callee/commit bodies cannot call unannotated
  helper methods (`self.status()`, free fns) — inline the computation
  or use `#[cl_pure]` + `pure::`. See ratchet-cl-modeling skill.
- Predictor mirror vs hardware timing: bus read returns pre-commit
  state in the demo pattern; model the DUT read path to match what
  the predictor expects, or `.no_check()` the field with a comment.
