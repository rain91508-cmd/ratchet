# Bare-metal TB frontend ABI — work status

Date: 2026-12-25
Worktree: `/data/home/.capy/worktrees/jam_01MAKF67GD5EDF778YS50FD9QM/ratchet`
Branch: `variant-b-frontend`
HEAD: `0847b64` (`Support VecDeque, Vec::clear, Option::or, and Sim ABI lowering`)
Uncommitted: 7 files, +1464 / -387 lines

## Objective

Compile the Nova `O3CoreBareMetalTb` testbench in the custom Ratchet frontend
using a runtime ABI/facade, without breaking existing rustc-compiled Ratchet
libraries. The immediate optimization target is **core-only change compile
time**.

## Executive summary

The generated crate is currently monolithic: `src/lib.rs` is ~17.9 MB and
contains all Nova source, wrappers, descriptors, and fallbacks. Rustc compiles
that whole crate on every change, which dominates compile time.

Two facts now established:

1. When a frontend-compiled function body changes, the generated `src/lib.rs`
   is byte-identical; only the corresponding `.o` file changes.
2. If the build script links objects through a stable response file and the
   test source is touched to force relink, cargo relinks in **0.59s** without
   recompiling the Rust crate.

So the path to fast core changes is: compile generic component actions/plain
methods to objects, keep `src/lib.rs` stable for body-only edits, and use
response-file linking. The remaining work is getting the newly specialized
generic code through rustc and then wiring the response-file build script into
the frontend.

## Measured compile times

All measurements on the device, `debug=0`, `incremental=0`, `-Awarnings`,
dependencies cached unless noted.

| Scenario | Time |
|---|---:|
| Original Nova, direct rustc, clean TB test compile | 78.8s |
| Original Nova, direct rustc, core edit with incremental | 62.3s |
| New frontend, full TB crate: frontend emit | 16.9s |
| New frontend, full TB crate: rustc compile/link | 111.3s |
| New frontend, full TB crate: total | ~128s |
| New frontend, generated crate `cargo build --lib` | 121.8s |
| Warm frontend emit for a core helper edit | 2.9s |
| Relink after object-only change with response file + test touch | 0.59s |
| Target for compiled core change (emit + relink) | ~3.5s |

The runtime facade (`ratchet`, `ratchet-abi`) is already cached and is not the
bottleneck.

## Key findings

- `src/lib.rs` is monolithic; any change to it recompiles all Nova code.
- Frontend-compiled component actions and helpers are emitted as
  `model_*.o`; body-only changes do not alter `src/lib.rs`.
- The current generated `build.rs` emits `cargo:rerun-if-changed` and
  `cargo:rustc-link-arg` per object. Any object change reruns the build script
  and causes cargo to recompile the crate (~86s).
- Replacing that with a stable response-file link arg
  (`cargo:rustc-link-arg=-Wl,@objects.rsp`) plus touching the test source
  forces only a test relink (0.59s).
- Generic components were previously not compiled at all: instantiation
  collection only scanned `CompHandle` fields of components, missing
  `O3Core -> FrontendV2/O3Control/IEW -> CompHandle<...>` composite structs.
- Generic component plain methods were also not specialized; `Self` return
  types and module-local type names needed handling.

## Implemented in the worktree

### `frontend/ratchet-frontend/src/model.rs`

- Added recursive generic component instantiation collection
  (`collect_generic_instantiations`) from concrete structs, including nested
  composite structs and generic components.
- Added specialized plain methods for generic component instantiations
  (`specialize_plain_methods`).
- Fixed module-map setup while parsing plain methods so module-local types
  such as `TranslateReq` resolve correctly.

### `frontend/ratchet-frontend/src/codegen.rs`

- Added `fallback_actions` to `CodegenOutput`; component action compile errors
  now fall back per action instead of aborting the whole emit.
- Reset `FunctionBuilderContext` after a failed compile to avoid stale
  Cranelift block state (`remove_constant_phis: entry block unknown`).
- Compile plain methods for specialized/non-generic components.
- Plain-method calls now consistently pass the layout descriptor.
- Added temporary trace prints under `RATCHET_FRONTEND_TB_TRACE` (should be
  removed or kept debug-only).

### `frontend/ratchet-frontend/src/layouts.rs`

- Generate layout keys for specialized `StructInst` types (e.g.
  `RenameScoreboardSetReq__16`) so field offsets are available.
- Temporary debug output under `RATCHET_FRONTEND_DEBUG_LAYOUTS`.

### `frontend/ratchet-frontend/src/stub.rs`

- Generic dispatch lookup skips fallback actions.
- Strip generic parameter defaults from generated dispatch traits/impls.
- Sanitize trait method signatures (remove `mut`/patterns in bodyless trait
  declarations).
- Use turbofish in generated specialized plain-method wrappers.
- Plain-method wrappers now always include the descriptor parameter.
- Skip patching generic component plain methods; leave them rustc-compiled.

### Earlier uncommitted work in this slice

- Option layout/helper fix (`layouts.rs`, `codegen.rs`, `stub.rs`,
  `types.rs`) resolved the `cl_rob_pure_build_entry_5` FreeList double-free.
- `crates/ratchet-abi/src/lib.rs` and `crates/ratchet/src/sim.rs` contain the
  runtime ABI/facade changes from the earlier slice.

## Current state

- `emit-tree-tb` succeeds on clean Nova with **1,426 model objects** (up from
  1,175), 31 action fallbacks, and 41 plain-method/TB fallbacks.
- Generated crate `cargo check --lib` currently fails with **14 type mismatch
  errors** in fallback wrappers for specialized components.

Example:

```
expected struct `BPredUnitV2CL<32, _, 20>`
found struct `BPredUnitV2CL<16, _, 10>`
```

Cause: plain methods returning `Self` keep `Ty::Struct("BPredUnitV2CL")`
instead of the specialized `Ty::Struct("BPredUnitV2CL__16__1__10")` after
`specialize_plain_methods`. The wrapper writes to the generic type.

## Next steps

1. Rewrite `Ty::Struct(original_component)` to the specialized instantiation
   in `specialize_plain_methods` (including nested types), then re-emit and
   get `cargo check --lib` clean.
2. Wire the response-file build script and test-touch behavior into
   `stub.rs`:
   - emit `objects.rsp` with absolute object paths;
   - build.rs prints only `cargo:rerun-if-changed=build.rs` and
     `cargo:rustc-link-arg=-Wl,@<out>/objects.rsp`;
   - touch `tests/**/*.rs` when objects change so cargo relinks.
3. Re-run the TB suite. Earlier test 2/3 timeout failures are still unresolved
   and may change now that generic actions are compiled.
4. Remove temporary debug prints or gate them cleanly.
5. Run verification:
   - `cargo test -p ratchet-abi`
   - `cargo check --workspace`
   - `python3 scripts/frontend-bench.py --check`
   - strict `emit-tree` on Nova
6. Commit and push the slice.

## Reference commands

Frontend build:

```sh
cd /data/home/.capy/worktrees/jam_01MAKF67GD5EDF778YS50FD9QM/ratchet
RUSTUP_TOOLCHAIN=1.99.0 cargo build --release --manifest-path frontend/Cargo.toml -p ratchet-frontend
```

TB emit:

```sh
rm -rf /data/home/.capy/work/nova-tb-inst-out
RATCHET_FRONTEND_TB_WARN=1 RUSTUP_TOOLCHAIN=1.99.0 \
  ./frontend/target/release/ratchet-frontend emit-tree-tb \
  /data/home/.capy/work/nova-clean-src/lib.rs \
  /data/home/.capy/work/nova-tb-inst-out
```

Generated crate check:

```sh
cd /data/home/.capy/work/nova-tb-inst-out
RUSTUP_HOME=/data/home/.capy/work/rustup RUSTUP_TOOLCHAIN=1.100.1 \
  CARGO_TARGET_DIR=/data/home/.capy/work/nova-abi-target \
  CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 RUSTFLAGS='-Awarnings' \
  cargo check --lib
```

## Cautions

- Do not revert Nova's uncommitted `src/cl/decode.rs`; use
  `/data/home/.capy/work/nova-clean-src` for clean tests.
- Never expose `GH_KEY`; use `GH_TOKEN="$GH_KEY"` only.
- Keep `emit`/`emit-tree` strict and working.
- Disk is tight (~8 GB free after cleanup); remove scratch target dirs before
  large builds.
