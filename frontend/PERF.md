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
