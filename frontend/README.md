# ratchet-frontend (Variant B prototype)

Custom CL frontend: parses CL model source with `syn`, reuses
`ratchet-derive` expanders for the stub glue, compiles CL action bodies
to a Cranelift ELF object, and emits a plain-Rust stub crate that rustc
compiles and links with the testbench and `ratchet` runtime.

## Usage

Build the release binary (the default for `cargo ratchet` and CI):

```sh
cd frontend
RUSTUP_TOOLCHAIN=1.99.0 cargo build --release -p ratchet-frontend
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
- `check <model.rs> [extra.rs]` runs the driver-level rejection checks without
  emitting; `emit`/`emit-tree` run the same checks first.
- `cargo ratchet <emit|run|emit-tree|run-tree|check> ...` is a Cargo
  subcommand wrapper around the same CLI (`test` aliases `run`, `build`
  aliases `emit`).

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
  iterator chains (`iter`/`copied`/`map`/`fold`/`count`), references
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
- Incremental per-function cache: each action object and its stub metadata are
  cached under `<out_dir>/.ratchet-cache` keyed by the model context plus the
  action body; unchanged actions are not recompiled and unchanged object files
  are not rewritten, so Cargo does not relink. The generated stub is cached by
  source hash plus codegen metadata, and per-module stub text is cached under
  `.ratchet-cache/stub_modules` so edits only re-expand changed modules.
  Generated files are written only when changed, and the unused
  `ratchet-stdlib` dependency is omitted unless the stub references it. A
  source manifest records per-file source hashes, generated-file hashes, and
  object sizes; an unchanged re-emit returns without parsing, codegen, or stub
  generation. `RATCHET_FRONTEND_TIMING=1` prints
  stage timings; a release build (`cargo build --release -p ratchet-frontend`)
  is much faster for repeated emits. Codegen/stub errors carry the action's
  source line and column.
- Driver-level checks: storage/type walk (interior mutability, heap types,
  embedded components, wiring), behavior walk (statics, unmarked foreign
  calls, capitalized non-constructors, local trait/inherent impls, Drop,
  overflow-flipping calls, unchecked arithmetic when the overflow-checks pin
  is missing), fixed-size temporaries, interface-only handle access, probe
  read/force/release, `Const` minting, and the synth subset (banned types,
  `?`, match guards, data-dependent loops, recursion). All 55
  `compiler/fixtures` models accept/reject with the expected messages, and
  all stdlib models pass `check`.
- Verified suites: `pipeline.rs` + `m1_helpers.rs` (17 tests), `lib.rs` +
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

## Not yet implemented

- The M3 testbench tier remains rustc-compiled.
