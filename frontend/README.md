# ratchet-frontend (Variant B prototype)

Custom CL frontend: parses CL model source with `syn`, reuses
`ratchet-derive` expanders for the stub glue, compiles CL action bodies
to a Cranelift ELF object, and emits a plain-Rust stub crate that rustc
compiles and links with the testbench and `ratchet` runtime.

## Install

`ratchet-frontend` (this Variant B frontend) is the headline
binary of a ratchet release, shipped with the `cargo-ratchet`
wrapper. Download the tarball for your platform from the
[GitHub releases](https://github.com/rain91508-cmd/ratchet/releases)
(`ratchet-<version>-<target>.tar.gz`, targets
`x86_64-unknown-linux-gnu` and `aarch64-apple-darwin`, each
with a `.sha256` sidecar), then:

```sh
tar xzf ratchet-<version>-<target>.tar.gz
# put both binaries on PATH, keeping them in the same directory:
export PATH="$PWD/ratchet-<version>-<target>:$PATH"
ratchet-frontend --version   # e.g. ratchet-frontend 0.1.0 (abc123def456)
cargo ratchet --version
```

The version stamp (release version + git hash) is included in
the emit manifest version, so upgrading the binary never
reuses stale emit output via the manifest fast path.

## Usage

Or build the release binary from source (the default for
`cargo ratchet` and CI):

```sh
cd frontend
cargo build --release -p ratchet-frontend
./target/release/ratchet-frontend run \
  ../crates/ratchet-stdlib/src/pipeline.rs /tmp/retire_m1 \
  ratchet-frontend/fixtures/m1_helpers.rs
```

`cargo ratchet` prefers the release sibling binary when invoked from a debug
build; set `RATCHET_FRONTEND=/path/to/ratchet-frontend` to override. Benchmark
the emit path with `python3 scripts/frontend-bench.py`; the recorded baseline is
in [PERF.md](PERF.md).

- `emit <model.rs> <out_dir> [extra.rs]` writes the stub crate and one
  `model_<component>_<action>.o` object per compiled function.
- `run <model.rs> <out_dir> [extra.rs]` emits and runs `cargo test` in `<out_dir>`.
- `emit-tree <lib.rs> <out_dir>` / `run-tree` parse a module tree and emit a
  matching module-structured stub crate.
- `emit-tree-tb <lib.rs> <out_dir>` is `emit-tree` plus the M3 testbench
  tier: plain (non-CL) methods and TB code are compiled to objects where
  lowerable, with honest rustc fallback bodies in the stub for the rest
  (`RATCHET_FRONTEND_TB_WARN=1` lists fallbacks). Status and measured
  Nova numbers: `docs/BAREMETAL_TB_FRONTEND_ABI_STATUS.md`.
- `check <model.rs> [extra.rs]` runs the driver-level rejection checks without
  emitting; `emit`/`emit-tree` run the same checks first.
- `emit-wasm <model.rs> <out.wasm> [extra.rs]` /
  `emit-tree-wasm <lib.rs> <out.wasm>` translate the captured CLIF to one
  WebAssembly module plus a `<out>.wasm.json` sidecar (imports with
  shim class/op, exports with internal signatures, layout keys in
  descriptor order, faults, fallbacks, op histogram, and a `runtime`
  block exporting ABI constants plus layout-field/type/enum/struct/
  const definitions for the runtime emit; see
  `docs/FRONTEND_RUNTIME_EMIT.md`). The layout descriptor word is
  u64 on every target (stub table is `[u64; N]`). `emit-tb-wasm` /
  `emit-tree-tb-wasm` are the same with the M3 testbench tier (plain methods compiled too, driver
  checks skipped, mirroring `emit-tree-tb`). Nova `2a6896b`
  `O3CoreBareMetalTb` via `emit-tree-tb-wasm`: 10,436,153-byte module
  (3,496,089 gzip -9), 2,463 defined (2,460 exported, matching the
  native object count, plus 3 closures), 5,565 imports, 0 fallbacks,
  `WebAssembly.validate` ok, ~6 s emit. The CL-only
  `emit-tree-wasm` module is 10,176,354 bytes (3,383,714 gzip -9),
  2,363 defined, 5,341 imports, 5 fallbacks, also valid. Huge
  functions (the sail `encdec` pair, ~80k CLIF values) reuse wasm
  locals by CFG liveness instead of one local per value, which
  exceeded engine local-count limits. Imports are
  the native shim surface (helper wrappers, enum/opt/res accessors,
  pending/next/batch/caller, consts, `cl_new`/`bind`/`Sim`, heap
  types); executing the full TB needs those semantics in the host or
  a stub built for the wasm memory/layout ABI, which does not exist
  yet.
  Dispatch-loop control flow (`br_table` on a pc local), i64-internal
  values with i32 wrap at load/store boundaries, i128 as i64 pairs,
  native floats, explicit stack frames in linear memory under the
  exported `__cl_sp` global. Imports are `env.memory` plus the same
  shim externs the native objects use; exports are the `__cl_*`
  functions behind i32<->i64 wrappers, plus `__cl_table` (every
  function at its index, for `func_addr`/`call_indirect`),
  `__cl_data_end`, and `__cl_fault_table(+_len)` (string literals and
  the fault table are data segments from 1024). Layout descriptor
  values are host-supplied, as natively. A function the translator
  cannot handle becomes a shim import (re-exported under its name)
  and is counted in the sidecar fallbacks. Execution differential
  against the native objects: `scripts/wasm-differential/run.py`
  (pipeline harness plus generic cases — fifo, bits fifo, lfsr,
  param regfile, arbiters, elastic registers, CRC, multiplier/
  divider, and a synthetic i128/float arithmetic probe — driven
  with identical stimulus and shim semantics on both sides,
  comparing fault codes, out bytes, and the full memory image).
- `build <model.rs|lib.rs> <out_dir> [options] [-- run-args...]` is the
  one-invoke generate+compile command: it emits the model (native NO_STUB
  objects by default, `--wasm` for wasm+sidecar, `--both` for both;
  `--tree` for module trees, TB tier by default, `--no-tb` to drop it),
  writes the host runtime sources to `<out_dir>/host/`, compiles/links a
  native executable `<out_dir>/<name>` with `cc` (and/or a ready-to-run
  `<name>.wasm` + `node <name>-run.mjs` runner), and generates
  `<out_dir>/design.kdb` in the same invocation. Drivers: `--driver
  picorv32|nova` (builtin), `--driver generic` (default; generated driver
  calling `--entry Comp::method`, or auto-detecting a unique
  `construct(&mut Sim[, Vec<u32>])`, ticking `--cycles N`), or `--driver
  <path.c>` (custom native driver). `--name`, `--project` (KDB project
  name), `--kdb path|--no-kdb`, `--fst path`, `--cc`, `--node`, `--extra`
  as named. `--run` (or `-- args...`) also executes the built model once;
  that single run produces the KDB too. KDB generation is a run of the
  built model in KDB-only mode (driver env contract `RATCHET_KDB` /
  `RATCHET_KDB_PROJECT` / `RATCHET_KDB_ONLY` / `RATCHET_FST`), because the
  instance hierarchy is runtime state — see `docs/KDB.md`. Native-host
  only: it spawns `cc`/`node`, so the wasm-hosted frontend reports that
  instead. Examples:
  `ratchet-frontend build model.rs out --both --driver picorv32 --name picorv32 --project soc_tb --run -- firmware.hex dump.fst`;
  `ratchet-frontend build nova/src/lib.rs out --tree --driver nova --name nova --run -- --elf test.elf`.
- `serve <emit-cmd> <model.rs> <out_dir> [extra.rs]` is a resident
  session: it emits once, prints `ready ok <ms>` (or `ready error <msg>`),
  then serves line commands on stdin, one reply line each on stdout:
  `emit` re-emits (`ok <ms>` / `error <msg>`), `emit force` first clears
  the stat-validated memos, `ping` replies `pong`, `quit`/`exit` replies
  `bye` and exits 0; EOF also exits 0. Errors (including panics) are
  reported and never kill the session. Output is byte-identical to
  one-shot emits of the same source states.
- `watch <emit-cmd> <model.rs> <out_dir> [extra.rs]` is the same resident
  emit plus file polling: it prints `ready ok <ms>`, then re-emits when a
  manifest source file's mtime/len changes (debounced one poll interval,
  `RATCHET_FRONTEND_WATCH_MS`, default 100), printing `ok <ms>` /
  `error <msg>` per emit, until killed.
  Resident memos are bounded (two-generation eviction by entries and
  approximate bytes; eviction only costs a disk re-read/recompute and
  output stays byte-identical), shared text caches re-prune every
  1024 writes in session, and per-key instantiation cache files prune
  to 512 files / 64 MiB.
  Resident mode keeps source texts, parse fragments and header items,
  the expand/module/split/deps/meta caches, layouts, and dep-ctx in
  memory (keyed by the same content hashes as the disk caches; file
  hashing is stat-validated like cargo's fingerprint, so a file restored
  with a preserved mtime needs `emit force`). The built model itself is
  also reused across body-only edits (identical header hash, foreign
  helpers, body identities, and turbofish exprs; anything else rebuilds).
  If the initial emit is a manifest hit, serve/watch first run a
  byte-identical warm render to fill those memos, so the first edit does
  not pay the fill cost (`RATCHET_FRONTEND_NO_WARM=1` disables this and
  makes `ready` faster instead). On Nova TB a warm body-edit emit is
  ~0.42–0.60s in session (2,458 objects, main `c649dcf`), and a no-op
  emit ~0.01–0.03s; full timing table in PERF.md.
- `cargo ratchet <emit|run|emit-tree|run-tree|check|build> ...` is a Cargo
  subcommand wrapper around the same CLI (`test` aliases `run`; `build`
  is the one-invoke command above, no longer an `emit` alias).

The generated crate depends on the `ratchet` runtime (and `ratchet-stdlib`
for foreign pure helpers); its `build.rs` links all `model_*.o` objects into the
test binary.

## Current scope

- CL components and payload structs/enums, including tuple structs, tuple
  enum variants, generic payload structs/enums, and nested-module payload
  types. Generic components with type and const parameters are specialized
  per concrete instantiation found in `CompHandle` fields; uninstantiated
  generic components are skipped.
- Component/impl glue via `expand_component_item` / `expand_impl_item`;
  `ClTrace` derives via `expand_trace_derive`; `#[cl_interface]` traits via
  `expand_interface_item`; `#[spec]` functions via `expand_spec_item`;
  `#[cl_pure]` modules via `expand_pure`; plain trait impls and inherent
  methods are emitted for rustc.
- Action bodies compiled by Cranelift: field access, arrays/indexing,
  struct/tuple/array literals, `Option` (`unwrap`, `unwrap_or`), `match`
  (including tuple enum variants), `if`, `let`, casts, checked integer
  arithmetic, `wrapping_*`/rotates/bit counts, `Bits<N>` (including
  `concat`, slices, extensions, bitwise/arithmetic ops), `Pending`/`Next`/
  `Poison`/`PendingBatch`/`Caller`/`LatencyCaller` ops, `Vec` sanctioned
  storage, loops (`while`, `loop`, `for` ranges and `PendingBatch::drain`),
  iterator chains (`iter`/`copied`/`map`/`fold`/`count`), local closure
  calls (definition-site captures of locals and `self` fields, `FnMut`
  mutation, block bodies with closure-scoped `return`, aliasing by a let
  binding — `let g = f;` chains share a non-`move` closure's captures and
  copy a `move` closure's owned state at the alias point; a let-bound
  closure passed by name as an adapter argument, or a closure
  stored/passed as a value elsewhere, is a named hard refusal — only a
  closure literal may be an adapter argument),
  derived plain-data `Type::default()` (recursive struct/enum `#[default]`
  variant/array/`Option`/`PendingBatch`/`ProbeVal` defaults and
  `unwrap_or_default`; a hand-written `Default` visible in source and an
  unknown default type are named refusals in checked code), references
  (`&`/`&mut` locals, fields, indexing), local `PendingBatch`/`Poison`
  construction, `assert!`, `panic!`, `ghost!`, `const_lit!`, `specialize!`.
- Pure helpers: inline `#[cl_pure]` functions, generic helpers with
  turbofish or inferred type/const arguments, `&`/`&mut` helper parameters,
  and foreign `ratchet_stdlib::helpers::pure` helpers.
- Runtime layout descriptors (`Layouts`) computed by rustc with
  `size_of!`/`align_of!`/`offset_of!`; slot/caller/latency/enum wrappers
  emitted in the stub; faults returned as status codes and translated to
  the exact Rust panic messages in the stub.
- Generic glue: rustc still type-checks the generic `ClComponent` /
  `ClActions` / `#[cl_interface]` impls. Their action methods dispatch
  through a generated trait implemented for all `T, N`; the blanket impl
  looks up the specialized Cranelift function by `TypeId`/const value and
  calls it with the concrete layout descriptor.
- Latency/probe bodies: `#[latency]` compute bodies (including f64
  divide/sqrt), `#[probe(expr = ...)]` evaluators, and
  `#[probe(rw, target = self.field)]` / `self.field[i]` evaluators (state,
  Pending, Next, Poison) are compiled by Cranelift; the generated latency
  compute method and probe evaluator call the compiled functions.
- Module-tree support: `emit-tree` preserves source module paths in the stub,
  qualifies cross-module type/helper paths, disambiguates same-name helpers by
  module and arity, and widens private module items needed by root wrappers.
  The full `ratchet-stdlib` tree emits, compiles, and passes its generated
  tests.
- Response-file linking: `objects.rsp` lists absolute object paths and
  generated `build.rs` emits one stable `-Wl,@objects.rsp` link arg with
  `rerun-if-changed=build.rs` only. A body-only edit (stub byte-identical,
  one object changed) touches `tests/**/*.rs` so cargo relinks the test
  binary without recompiling the stub lib crate. GNU ld / LLD response
  files; MSVC `-Wl,` form is not supported.
- Incremental caches (exact-keyed; corrupt/stale = miss; each disableable
  via `RATCHET_FRONTEND_NO_*_CACHE=1`): per-function codegen cache under
  `<out_dir>/.ratchet-cache` including negative caching of lowering
  failures and plain methods; header/body split parse cache shared
  under `~/.cache/ratchet-frontend/parse` (warm and fresh-dir emits
  syn-parse headers only, bodies materialize on codegen cache miss;
  `RATCHET_FRONTEND_NO_SHARED_PARSE_CACHE=1` keeps it per-output);
  derive-expansion cache shared under `~/.cache/ratchet-frontend/expand`,
  keyed by item text plus expander source hash; per-module patch cache
  with name-based dependency hashes, shared per-key under
  `~/.cache/ratchet-frontend/stub_modules` (split-crate texts likewise
  under `split_crates`), so toggle edits and fresh output dirs hit
  instead of re-patching every module; dep-ctx closure cache under
  `.ratchet-cache/dep_ctx`, keyed by header/instantiation/foreign-helper
  hashes plus the layout fingerprint; instantiation-collection cache;
  stub signature skip (body-only edits skip the stub render entirely).
  A source manifest records per-file source hashes, generated-file
  hashes, and object sizes; an unchanged re-emit returns without
  parsing, codegen, or stub generation. Generated files are written
  only when changed, and the unused `ratchet-stdlib` dependency is
  omitted unless the stub references it. `RATCHET_FRONTEND_TIMING=1`
  prints stage timings; a release build is much faster for repeated
  emits. Codegen/stub errors carry the action's source line and column.
  `scripts/frontend-bench.py --verify` is the regression gate;
  `scripts/frontend-oracle.py [--split]` checks incremental output
  byte-equals a clean one-shot build over random edit sequences.
- Split stub: tree emits with enough modules generate per-module crates
  (iface + SCC module groups + layouts/wrap chunks + main re-exports)
  so cargo compiles them in parallel and shim-body edits recompile only
  affected chunks; unplaceable references fall back to the monolithic
  stub, `RATCHET_FRONTEND_NO_SPLIT=1` opts out.
- Driver-level checks: storage/type walk (interior mutability, heap types,
  embedded components, wiring), behavior walk (statics, unmarked foreign
  calls, capitalized non-constructors, local trait/inherent impls, Drop,
  overflow-flipping calls, unchecked arithmetic when the overflow-checks pin
  is missing), fixed-size temporaries, interface-only handle access, probe
  read/force/release, `Const` minting, and the synth subset (banned types,
  `?`, match guards, data-dependent loops, recursion). All 61
  `compiler/fixtures` models accept/reject as expected (the disposition
  table in `compiler/check-fixtures.sh`, gated for both the driver and
  the frontend in CI), and all stdlib models pass `check`.
- Verified suites: `pipeline.rs` + `m1_helpers.rs` (18 tests), `lib.rs` +
  `pipeline.rs` (canonical 23-cycle `TopPipelineCL` trace), `lib.rs` +
  `m2_helpers.rs` (3 tests), `fifo_flagship.rs` + `m2_fifo_helpers.rs`,
  `fifo_flagship.rs` + `m2_bits_helpers.rs`, `param_regfile.rs` +
  `m2_param_helpers.rs`, `lfsr.rs` + `m2_lfsr_helpers.rs`, the full stdlib
  `emit-tree` build (4 tests), and the clean `compiler/fixtures` models
  (`clean-model`, `clean-batch`, `clean-const`, `clean-interface`,
  `clean-probe`, `clean-latency`, `clean-ghost`, `clean-totality-axiom`,
  `clean-rw-probe`, `clean-helper`, `clean-hierarchy`, `clean-temporaries`,
  `clean-local-batch-poison`, `clean-constructors`, `clean-foreign-pure`)
  emit and compile.

## Wasm-hosted frontend

The frontend itself builds for `wasm32-wasip1` (browser/WASI
hosts): it cross-emits x86_64 objects (ISA selected by name,
no native detection), runs codegen serially (no threads),
and uses a constant temp-file pid. Build size-optimized
with the dedicated `wasm` profile (native `release` is
unaffected):

```sh
cd frontend
cargo build --profile wasm --target wasm32-wasip1 -p ratchet-frontend
# target/wasm32-wasip1/wasm/ratchet-frontend.wasm
```

The generated stub's `ratchet` dependency path defaults to
the source tree relative to the frontend manifest,
lexically normalized so `..` does not escape a WASI
preopen; set `RATCHET_FRONTEND_RATCHET_PATH=/path/to/crates/ratchet`
to point it at vendored sources instead.

## Not yet implemented

- Shim bodies (`O3Core::build`, `cl_new`, Sim facade, `bind`,
  `format!`, Result helpers) remain rustc-compiled in the stub;
  on Nova there are no helper/action fallbacks left (the sail
  `encdec` pair compiles in both native and wasm), but
  fallback count 0 does not mean rustc share 0. See the status doc
  for caveats (big stack frames, name-based
  patch-cache dependencies, manual cache-version bumps).
