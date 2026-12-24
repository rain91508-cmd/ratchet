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
| Full stdlib `emit-tree` | 1.075 s | 0.315 s |
| `pipeline.rs` + `m1_helpers.rs` `emit` | 0.033 s | 0.011 s |

Full stdlib clean stage breakdown:

| Stage | Time |
|---|---:|
| check | 0.004 s |
| parse | 0.245 s |
| layouts | 0.004 s |
| codegen | 0.389 s |
| stub | 0.361 s |

Full stdlib warm stage breakdown:

| Stage | Time |
|---|---:|
| check | 0.004 s |
| parse | 0.213 s |
| layouts | 0.004 s |
| codegen | 0.022 s |
| stub | 0.005 s |

## Other measured costs

- Full stdlib `emit-tree` with the debug binary: ~7.5 s clean, ~0.85 s warm.
- Generated stub `cargo test --no-run`: ~0.21 s no-op; ~3.95 s after touching
  `src/lib.rs` (relink of all objects).

## Phase 0 changes

- Release `ratchet-frontend` is the default: `cargo ratchet` prefers the
  release sibling when invoked from a debug build, and CI builds/runs the
  release binary.
- `scripts/frontend-bench.py` records clean/warm emit timings and stage
  breakdown; `--check` enforces configurable thresholds.
- Baseline recorded above; Phase 1 targets are full stdlib release clean
  ~1.0 s and warm ~0.25 s.
