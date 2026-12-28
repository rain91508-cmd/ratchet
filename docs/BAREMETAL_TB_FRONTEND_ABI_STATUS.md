# Bare-metal TB frontend ABI — work status

Date: 2026-12-27
Branch: `variant-b-frontend`
Nova: `2a6896b` (LSQv2), `O3CoreBareMetalTb`

## Objective

Compile the Nova `O3CoreBareMetalTb` testbench in the custom Ratchet
frontend using a runtime ABI/facade, without breaking existing
rustc-compiled Ratchet libraries. The optimization target is
**core-only change compile time**.

## Executive summary

Done for the current Nova tree. `emit-tree-tb` compiles the whole
testbench with **0 action fallbacks and 0 TB/plain-method fallbacks**
(2,070 Cranelift objects), and execution matches the plain-rustc
baseline exactly on the cases run so far (below). A body-only core
edit now turns around in ~1.4s on the measurement VM, vs 107.8s for
warm rustc incremental — the original ~3.5s target is met with
margin.

Fallback count 0 does not mean rustc share 0: shim bodies
(`O3Core::build`, `cl_new`, Sim facade, `bind`, `format!`, Result
helpers, `parse_elf64`, plus ~380 unlowerable ISA helpers) still
compile in the generated stub crate.
Editing a shim body is the remaining cliff (~19s), down from ~240s
when the stub was monolithic.

## Correctness evidence

- 4 hand-crafted ELF cases (exit, branch+mem with latencies and
  randomized I-cache, 100-iteration sum loop, timeout): frontend
  output byte-identical to plain-cargo baseline (exit code, cycles,
  committed, registers, memory).
- 17/17 riscv-tests ELFs byte-identical frontend vs rustc baseline
  (rc/halted/exit/cycles/committed/pc/all 31 regs), including Sv39
  `-v-` cases, AMO/LRSC, FP, CSR, WFI. The known `-v-` Sail-vs-Nova
  divergence is a model issue; frontend and rustc Nova agree.
- FST identical on two cases: 202,654 signals, per-signal
  value-change hashes identical; files differ only in header
  timestamp.
- `scripts/frontend-bench.py --verify`: pipeline stub cargo test
  (18 tests), stdlib emit-tree stub (4 tests), body-only relink gate.
- `scripts/frontend-oracle.py` (rattle-style random edits):
  incremental output byte-identical to clean one-shot, monolithic
  and `--split` (split-crate stub) modes.

Not yet run: the full 481-case `-p-` riscv-tests set through the
frontend, and Nova's own test suite through the frontend (the
generated stub carries no Nova tests; a driver example is used).

## Measured compile times

Measurement VM (4 cores, slower than the original status-doc
machine; ratios transfer better than absolutes), `debug=0`,
`incremental=0`, Nova LSQv2 unless noted.

| Scenario | Time |
|---|---:|
| rustc body edit, incremental warm (pre-LSQv2 Nova) | 107.8s |
| Frontend warm body-edit emit | 0.67s |
| Frontend body-edit turnaround (emit + relink + run) | ~1.4s |
| Frontend shim-body edit (`O3Core::build`, emit + build) | ~19s |
| Frontend clean emit (2,070 objects) | 27s |
| Frontend clean stub build (split, ~96 crates) | ~58s |
| Frontend no-op re-emit (manifest hit) | 0.03–0.16s |

## Architecture

- **Lowering**: syn parse → model/specialization (generic components,
  composite structs, type-alias instantiations collected exactly) →
  Cranelift objects per action/plain method/helper. Honest fallback
  to a rustc body in the stub for anything unlowerable; fallback
  warnings under `RATCHET_FRONTEND_TB_WARN=1`.
- **Stub**: generated crate(s) with derive-expanded glue, layout
  descriptors computed by rustc (`size_of!`/`align_of!`/`offset_of!`),
  fault status codes translated to exact panic messages, and shims
  for `cl_new`/Sim facade/`bind`/`format!`/plain-call targets.
  Tree emits with enough modules split into per-module crates
  (iface + SCC module groups + layouts/wrap chunks + main
  re-exports; `RATCHET_FRONTEND_NO_SPLIT=1` opts out, unplaceable
  references fall back to the monolith), so cargo compiles crates
  in parallel and shim edits recompile only affected chunks.
- **Linking**: stable `objects.rsp` response file
  (`-Wl,@objects.rsp`, GNU ld/LLD form; MSVC not supported);
  generated `build.rs` prints only `rerun-if-changed=build.rs` plus
  the link arg. Object changes touch `tests/**/*.rs` (plus
  examples/main) so cargo relinks without recompiling the stub lib.
  `src/lib.rs` is deliberately not touched.
- **Caches** (all exact-keyed, corrupt/stale = miss, each with a
  `RATCHET_FRONTEND_NO_*_CACHE=1` disable):
  - per-function codegen cache incl. negative caching of lowering
    failures and plain methods, aggregate meta index;
  - header/body split parse cache (bodies blanked byte-preserving,
    fragments validated against a full syn parse);
  - derive-expansion cache, keyed by item text + expander source
    hash, shared under `~/.cache/ratchet-frontend/expand`;
  - per-module patch cache with name-based dependency hashes;
  - instantiation-collection cache; stub signature skip (no 19 MB
    render on body-only edits); source manifest no-op fast path.
  - `RATCHET_FRONTEND_TIMING=1` prints phase breakdowns.

## Caveats / known risks

- Shim bodies remain rustc-compiled (above); specializing
  `O3Core::build` would cascade through the build tree.
- Big stack frames: functions retry at 4× stack up to 1 MB;
  drivers use a 64 MB stack thread. Deep call chains on small
  test-thread stacks could still overflow.
- Const match patterns resolve against the consts in scope
  (module definitions, imports, globs, qualified/associated paths)
  at any casing; a name that might denote an unresolvable const
  (external glob/import, non-scalar or unevaluated initializer,
  const generic parameter) honest-falls-back instead of binding.
- Dynamic fault-code collisions auto-salt: only the colliding
  entries (all but the first fault identity) recompile with a
  deterministic salt; other entries keep their codes and the fault
  table stays exact.
- String values move via `ptr::read` in compiled code (no drops);
  reusing a moved String would double-own — not observed in Nova,
  not guarded.
- Patch-cache dependency hashes are name-based: an entry affecting
  module text without being named in its items (or its components'
  types) would stale-hit. Oracle + byte-identical checks pass;
  this is the main correctness risk to review.
- Cache invalidation on frontend-binary change is manual
  (version constants), except the expansion cache, which hashes
  the expander source. Emit manifest does not hash the frontend
  binary.
- Alias expansion is name-keyed: ambiguous alias names refuse
  rather than guess; alias instantiations referenced only from
  method bodies honest-fallback.
- Textual path rewriting in the split stub could miss exotic path
  forms; detected cases abort to the monolith, undetected ones
  surface as stub compile errors.
- `type_name()` str placeholder is garbage if passed as an
  argument; latency/probe fallback wiring untouched;
  `join_result_ty` is heuristic; Option payload-extraction sites
  beyond `map` not audited.

## Next steps

1. Full 481-case `-p-` riscv-tests set through the frontend vs
   baseline.
2. Merge `variant-b-frontend` to `main` (branch contains main as
   of the 2026-12-27 merge; re-merge main first if it moved).
3. Optional further optimization, diminishing returns: resident
   watch session (warm emit 0.67s → ~0.2s), shim-tail iface
   narrowing, parallel clean codegen, shared generics (root of
   object count, high risk, deferred).

## Reference commands

```sh
export PATH="$HOME/.cargo/bin:$PATH"
cd frontend && cargo build --release -p ratchet-frontend && cd ..
RATCHET_FRONTEND_TB_WARN=1 ./frontend/target/release/ratchet-frontend \
  emit-tree-tb ~/workspace/nova/src/lib.rs .nova-tb-out
python3 scripts/frontend-bench.py --verify
python3 scripts/frontend-oracle.py            # monolithic
python3 scripts/frontend-oracle.py --split    # split-crate stub
```

Toolchain: repo pins Rust 1.100.1 (`rust-toolchain.toml`); the
frontend builds and verifies with it. Generated stub crates set
`[profile.dev] debug = false` (override via
`CARGO_PROFILE_DEV_DEBUG`); Cranelift objects carry no DWARF.
