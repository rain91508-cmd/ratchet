# Bare-metal TB frontend ABI — work status

Date: 2026-12-28
Branch: `main` (Variant B frontend merged; encdec fallbacks
resolved 2026-12-28)
Nova: `2a6896b` (LSQv2), `O3CoreBareMetalTb`

## Objective

Compile the Nova `O3CoreBareMetalTb` testbench in the custom Ratchet
frontend using a runtime ABI/facade, without breaking existing
rustc-compiled Ratchet libraries. The optimization target is
**core-only change compile time**.

## Executive summary

Done for the current Nova tree. `emit-tree-tb` compiles the whole
testbench to **2,460 Cranelift objects** with **0 action, TB, and
helper fallbacks** — the sail `encdec_backwards` /
`encdec_compressed_backwards` pair now compiles in the 64 KB
frame (peak 42/55 of 256 slots) via destination-hint result
sharing, scrutinee compaction, and block slot reclamation, and
in wasm via CFG-liveness local reuse. Execution matches the
plain-rustc baseline on the evidence below. A
body-only core edit re-emits in ~0.45s in a resident `serve`
session on the measurement VM, vs 107.8s for warm rustc
incremental (pre-LSQv2 Nova) — the original ~3.5s target is met
with margin even including the stub relink (~4.2s emit + relink,
dominated by linking 2,460 objects under this VM's CPU quota).

Fallback count near 0 does not mean rustc share 0: shim bodies
(`O3Core::build`, `cl_new`, Sim facade, `bind`, `format!`, Result
helpers, `parse_elf64`, payload-enum `PartialEq` shims,
unknown-scalar-const shims) still compile in the generated
stub crate. Editing a shim
body is the remaining cliff (~13.3s emit + stub build), down from
~240s when the stub was monolithic.

## Correctness evidence

- Encdec differential (2026-12-28): all 65,536 compressed
  encodings plus 200k random and 131k structured 32-bit words
  through `encdec_compressed_backwards` / `encdec_backwards`,
  frontend vs rustc, byte-identical `Instruction` debug output.
  This caught a pre-existing tag-only payload-enum equality
  miscompile (`rsd != zreg` guards) that only became reachable
  once encdec stopped being a rustc fallback; payload-enum
  equality now delegates to a stub `PartialEq` shim.
- 51-ELF spot differential (every 10th of the 482, plus both
  `rv64uc` rvc cases), frontend vs rustc baseline:
  byte-identical including cycles. (Full 482 sweep below was
  at 2,458 objects with encdec as rustc shim; it was not
  re-run at 2,460 — the spot set plus the encdec differential
  cover the changed surface, and a full sweep is ~35 min/side
  under this VM's quota.)
- **482/482 ELFs byte-identical** frontend vs rustc baseline
  (2026-12-27, encdec as rustc shim)
  (driver output lines: rc/halted/exit/cycles/committed/pc/all
  31 regs), including Sv39 `-v-` cases, AMO/LRSC, FP, CSR, WFI.
  The known `-v-` Sail-vs-Nova divergence is a model issue;
  frontend and rustc Nova agree. This sweep caught and fixed
  unguarded nested-pattern tests (segfaulted on 96 ELFs) and
  scalar unknown consts lowering to placeholder 0 (menvcfg trap);
  unknown consts now go through a rustc shim.
- 4 hand-crafted ELF cases (exit, branch+mem with latencies and
  randomized I-cache, 100-iteration sum loop, timeout):
  byte-identical to plain-cargo baseline.
- FST identical on two cases: 202,654 signals, per-signal
  value-change hashes identical; files differ only in header
  timestamp.
- `scripts/frontend-bench.py --verify`: pipeline stub cargo test
  (18 tests), stdlib emit-tree stub (4 tests), body-only relink
  gate, plus const-pattern / fault-collision / nested-pattern
  fixtures.
- `scripts/frontend-oracle.py` (rattle-style random edits):
  incremental output byte-identical to clean one-shot, monolithic
  and `--split` (split-crate stub) modes; resident-session output
  byte-identical to one-shot emits of the same source states.

Not run: Nova's own test suite through the frontend (the
generated stub carries no Nova tests; a driver example is used).

## Measured compile times

Fresh measurements 2026-12-27, measurement VM (4 vCPUs visible,
~1.5-CPU quota — clean-build absolutes are quota-bound, ratios
transfer better), `debug=0`, Nova `2a6896b`, release frontend.
Edit scenarios are scratch edits in a resident `serve` session
(body: `Scoreboard::unset_req`; const: `CSR_MSTATUS` toggle;
add-action: new `#[callee]` on `Scoreboard`; shim:
`O3Core::build` body), reverted after measuring.

| Scenario | Time |
|---|---:|
| rustc body edit, incremental warm (pre-LSQv2 Nova, historical) | 107.8s |
| Session no-op emit | 0.01–0.03s |
| Session warm body-edit emit | 0.42–0.60s |
| Body-edit relink (`cargo test --no-run`, no run) | 3.75s |
| Const-edit emit (toggle, warm caches; first-ever 1.64s) | 0.87–0.96s |
| Add-action / signature-edit emit (revert, cache-hit: 1.37s) | 7.04s |
| Shim-body edit, emit + stub build (0.60s + 12.72s) | ~13.3s |
| Clean emit, fresh out dir, warm shared caches (2,460 objects) | 11.6–13.6s |
| Clean emit, cold shared caches (fresh `HOME`) | 33.9s |
| Clean stub build (`cargo test --no-run`, split crates) | 90.1s |

Clean stub build is the quota-bound number: ~102s user CPU over
90s wall, so parallelism is mostly throttled away on this VM;
on an unquota'd host the split crates compile in parallel.

## Architecture

- **Lowering**: syn parse → model/specialization (generic
  components, composite structs, type-alias instantiations
  collected exactly) → Cranelift objects per action/plain
  method/helper, codegen pooled in parallel on clean emits.
  Honest fallback to a rustc body in the stub for anything
  unlowerable (none on Nova as of 2026-12-28);
  fallback warnings under `RATCHET_FRONTEND_TB_WARN=1`.
- **Stub**: generated crate(s) with derive-expanded glue, layout
  descriptors computed by rustc (`size_of!`/`align_of!`/
  `offset_of!`), fault status codes translated to exact panic
  messages, and shims for `cl_new`/Sim facade/`bind`/`format!`/
  plain-call targets. Tree emits with enough modules split into
  per-module crates (iface + decl chunks + SCC module groups +
  layouts/wrap chunks + main re-exports;
  `RATCHET_FRONTEND_NO_SPLIT=1` opts out, unplaceable references
  fall back to the monolith), so cargo compiles crates in
  parallel and shim edits recompile only affected chunks.
- **Resident session**: `serve`/`watch` keep source texts, parse
  fragments, expand/module/split/deps/meta caches, layouts, and
  dep-ctx in memory, keyed by the same content hashes as the
  disk caches (stat-validated file hashing; `emit force` clears
  memos). The built model is reused across body-only edits.
  Memos are bounded (two-generation eviction by entries and
  approximate bytes; eviction only costs a disk re-read/recompute
  and output stays byte-identical), shared text caches re-prune
  in session, and per-key instantiation cache files prune to
  512 files / 64 MiB. A manifest-hit initial emit runs a
  byte-identical warm render so the first edit does not pay the
  memo-fill cost (`RATCHET_FRONTEND_NO_WARM=1` opts out).
- **Linking**: stable `objects.rsp` response file
  (`-Wl,@objects.rsp`, GNU ld/LLD form; MSVC not supported);
  generated `build.rs` prints only `rerun-if-changed=build.rs`
  plus the link arg. Object changes touch `tests/**/*.rs` (plus
  examples/main) so cargo relinks without recompiling the stub
  lib. `src/lib.rs` is deliberately not touched.
- **Caches** (all exact-keyed, corrupt/stale = miss, each with a
  `RATCHET_FRONTEND_NO_*_CACHE=1` disable):
  - per-function codegen cache incl. negative caching of
    lowering failures and plain methods, aggregate meta index;
  - header/body split parse cache (bodies blanked
    byte-preserving, fragments validated against a full syn
    parse), shared under `~/.cache/ratchet-frontend/parse`;
  - derive-expansion cache, keyed by item text + expander
    source hash, shared under `~/.cache/ratchet-frontend/expand`;
  - per-module patch cache with name-based dependency hashes,
    shared per-key under `~/.cache/ratchet-frontend/stub_modules`
    (split-crate texts under `split_crates`), so toggle edits
    and fresh output dirs hit instead of re-patching;
  - dep-ctx closure cache; instantiation-collection cache;
    stub signature skip (no 19 MB render on body-only edits);
    source manifest no-op fast path.
  - `RATCHET_FRONTEND_TIMING=1` prints phase breakdowns.

## Caveats / known risks

- Shim bodies remain rustc-compiled (above); specializing
  `O3Core::build` would cascade through the build tree.
- Big stack frames: functions retry at 4× stack up to 1 MB;
  drivers use a 64 MB stack thread. Deep call chains on small
  test-thread stacks could still overflow.
- Const match patterns resolve against the consts in scope
  (module definitions, imports, globs, qualified/associated
  paths) at any casing, including lowercase const patterns; a
  name that might denote an unresolvable const (external
  glob/import, non-scalar or unevaluated initializer, const
  generic parameter) honest-falls-back to a shim instead of
  binding or lowering a placeholder.
- Dynamic fault-code collisions auto-salt: only the colliding
  entries (all but the first fault identity) recompile with a
  deterministic salt; other entries keep their codes and the
  fault table stays exact.
- String values move via `ptr::read` in compiled code (no
  drops); reusing a moved String would double-own — not
  observed in Nova, not guarded.
- Patch-cache dependency hashes are name-based: an entry
  affecting module text without being named in its items (or
  its components' types) would stale-hit. Oracle +
  byte-identical checks pass; this is the main correctness
  risk to review.
- Cache invalidation on frontend-binary change: the emit
  manifest version includes the binary version stamp
  (release version + git hash, `--version`), so an upgrade
  never takes the manifest fast path; the expansion cache
  hashes the expander source. Object/module cache keys still
  rely on manual version constants.
- Alias expansion is name-keyed: ambiguous alias names refuse
  rather than guess; alias instantiations referenced only from
  method bodies honest-fallback.
- Textual path rewriting in the split stub could miss exotic
  path forms; detected cases abort to the monolith, undetected
  ones surface as stub compile errors.
- `type_name()` str placeholder is garbage if passed as an
  argument; latency/probe fallback wiring untouched;
  `join_result_ty` is heuristic; Option payload-extraction
  sites beyond `map` not audited.

## Next steps

Optional, diminishing returns:

1. Shim-tail narrowing / specializing `O3Core::build` (the
   ~13.3s shim cliff); shared generics (root of object count,
   high risk, deferred).
2. Nova's own test suite through the frontend; MSVC response
   file form if a Windows consumer appears.

## Reference commands

```sh
export PATH="$HOME/.cargo/bin:$PATH"
cd frontend && cargo build --release -p ratchet-frontend && cd ..
RATCHET_FRONTEND_TB_WARN=1 ./frontend/target/release/ratchet-frontend \
  emit-tree-tb ~/workspace/nova/src/lib.rs .nova-tb-out
# resident session (emit / emit force / ping / quit on stdin):
./frontend/target/release/ratchet-frontend \
  serve emit-tree-tb ~/workspace/nova/src/lib.rs .nova-tb-out
python3 scripts/frontend-bench.py --verify
python3 scripts/frontend-oracle.py            # monolithic
python3 scripts/frontend-oracle.py --split    # split-crate stub
```

Toolchain: repo pins Rust 1.100.1 (`rust-toolchain.toml`); the
frontend builds and verifies with it. Generated stub crates set
`[profile.dev] debug = false` (override via
`CARGO_PROFILE_DEV_DEBUG`); Cranelift objects carry no DWARF.
