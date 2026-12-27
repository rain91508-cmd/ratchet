# Frontend emit performance baseline

Measured 2026-12-24 on Linux x86_64, 4 cores, rustc 1.99.0.
Numbers are host-specific; re-run the benchmark on your machine/CI.

## Commands

```sh
cd frontend
RUSTUP_TOOLCHAIN=1.99.0 cargo build --release -p ratchet-frontend
cd ..
python3 scripts/frontend-bench.py
```

`scripts/frontend-bench.py` runs the release binary on the full
`ratchet-stdlib` tree (`emit-tree`) and the canonical `pipeline.rs` model
(`emit` with `m1_helpers.rs`), clean and warm (cache-hit). It sets
`RATCHET_FRONTEND_TIMING=1` and prints the stage breakdown.

## Release baseline

| Workload | Clean | Warm |
|---|---:|---:|
| Full stdlib `emit-tree` | 1.002 s | 0.019 s |
| `pipeline.rs` + `m1_helpers.rs` `emit` | 0.033 s | 0.007 s |

Full stdlib clean stage breakdown:

| Stage | Time |
|---|---:|
| check | 0.004 s |
| parse | 0.194 s |
| layouts | 0.004 s |
| codegen | 0.378 s |
| stub | 0.346 s |

Full stdlib warm stage breakdown:

| Stage | Time |
|---|---:|
| check | 0.003 s |
| manifest | 0.013 s |

## Other measured costs

- Full stdlib `emit-tree` with the debug binary: ~6.5 s clean, ~0.036 s warm.
- Generated stub `cargo test --no-run`: ~0.21 s no-op; ~3.95 s after touching
  `src/lib.rs` (relink of all objects).

## Phase 0 changes

- Release `ratchet-frontend` is the default: `cargo ratchet` prefers the
  release sibling when invoked from a debug build, and CI builds/runs the
  release binary.
- `scripts/frontend-bench.py` records clean/warm emit timings and stage
  breakdown; `--check` enforces configurable thresholds.
- Baseline recorded above.

## Phase 1 changes

- Source-manifest fast path: after a successful emit, the cache records the
  canonical source paths and per-file hashes, generated-file hashes, and
  object-file sizes. A no-op re-emit verifies the manifest and returns without
  parsing, codegen, or stub generation (warm full stdlib ~0.019 s).
- Per-item glue caching was prototyped and dropped: hashing every item's
  tokens plus writing per-item cache files slowed clean emits by ~0.24 s and
  only reduced a one-action edit from ~0.625 s to ~0.611 s. The manifest fast
  path is the better tradeoff.
- Cache metadata I/O is bypassed on no-op emits; incremental edits still read
  the per-function metadata and regenerate the stub (~0.6 s release for a
  one-action edit on full stdlib).

## Nova O3Core benchmark

Measured 2026-12-24 against Nova at `a653a77` (`src/lib.rs` full tree and a
CL-only root). Rustc baseline uses Nova's pinned Rust 1.100.1.

| Workload | Clean | Warm |
|---|---:|---:|
| Nova full `emit-tree` | 1.20 s | 0.020 s |
| Nova CL-only `emit-tree` | 0.98 s | 0.020 s |
| rustc `cargo test --test o3_core --no-run` (clean, incl. deps) | 75 s | - |
| rustc incremental after touching `src/cl/o3_core.rs` | 57 s | - |

Full Nova clean stage breakdown: parse 0.42 s, layouts 0.02 s, codegen
0.16 s, stub 0.49 s.

The generated stub now compiles cleanly for Nova: `cargo check --lib` on the
full-tree stub reports 0 errors. Fixes included inline-module path resolution,
visibility widening for pure-module types/fields, named enum-variant support,
type-alias expansion (including generic aliases and array aliases), default
const generic arguments, module-aware qualification of duplicate struct/enum
and non-scalar const names, `#[cfg(test)]`/`#[test]` skipping, and const-fn
preservation in pure modules.

After including the full `isa::gen::phased::pure` module, a clean Nova
`emit-tree` is ~11.4 s (parse 1.3 s, layouts 0.02 s, codegen 0.40 s, stub
9.2 s); warm manifest-hit emit is ~0.05 s. The stub stage is dominated by
`ratchet_derive::expand_pure` checking the generated phased pure module; the
module-level stub cache makes subsequent emits fast.

## Phase 2 changes

- Module-level stub cache under `.ratchet-cache/stub_modules/`, keyed by
  module path, source item tokens, model shape hash, and (for pure modules)
  compiled-helper metadata. Unchanged modules are reused on edits; the
  whole-stub cache still handles exact repeats.
- One-action edit on full stdlib release: total ~0.32 s (parse 0.18 s,
  codegen 0.022 s, stub 0.048 s). The stub `module_tree` stage drops from
  ~0.36 s clean to ~0.037 s on the edit.
- Clean full stdlib emit remains ~1.0 s; warm manifest-hit emit is ~0.017 s.
