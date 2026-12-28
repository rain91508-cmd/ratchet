# Frontend emit performance baseline

Measured 2026-12-24 on Linux x86_64, 4 cores, rustc 1.99.0,
except the final Nova TB section (2026-12-27).
Numbers are host-specific; re-run the benchmark on your machine/CI.
The stdlib/Nova sections below predate the M3 testbench tier and
are kept as the historical baseline; current Nova TB numbers are
in the last section and in
`docs/BAREMETAL_TB_FRONTEND_ABI_STATUS.md`.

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

## Nova TB final (2026-12-28)

Nova `2a6896b` `O3CoreBareMetalTb`, `emit-tree-tb`, release
frontend, measurement VM with 4 vCPUs visible but a ~1.5-CPU
quota (clean-build absolutes are quota-bound). 2,460 Cranelift
objects, 0 action/TB/helper fallbacks (the sail `encdec` pair
compiles in-frame, peak 42/55 of 256 slots, via destination-hint
result sharing + scrutinee compaction + block slot reclamation;
wasm reuses locals by CFG liveness for huge functions).
Correctness: 482/482 ELFs byte-identical vs the rustc baseline
at 2,458 objects (encdec as rustc shim, 2026-12-27); at 2,460
objects, a 51-ELF spot differential byte-identical including
cycles plus an exhaustive-compressed / sampled-32-bit encdec
differential. Clean emit 11.6–13.6 s fresh out dir (baseline
14.25 s same-session before the encdec work; memoized model
const/name sets in `resolve_state_ty` more than pay for the
two huge helpers). Edit scenarios are scratch
edits in a resident `serve` session, reverted after measuring
(body: `Scoreboard::unset_req`; const: `CSR_MSTATUS` toggle;
add-action: new `#[callee]` on `Scoreboard`; shim:
`O3Core::build` body).

| Scenario | Time |
|---|---:|
| Session no-op emit | 0.01–0.03 s |
| Session warm body-edit emit | 0.42–0.60 s |
| Body-edit relink (`cargo test --no-run`, no run) | 3.75 s |
| Const-edit emit (toggle, warm; first-ever 1.64 s) | 0.87–0.96 s |
| Add-action / signature-edit emit (revert cache-hit 1.37 s) | 7.04 s |
| Shim-body edit total (emit 0.60 s + stub build 12.72 s) | ~13.3 s |
| Clean emit, fresh out dir, warm shared caches | 11.6–13.6 s |
| Clean emit, cold shared caches (fresh `HOME`) | 33.9 s |
| Clean stub build (`cargo test --no-run`, split crates) | 90.1 s |

What got it here since the sections above: split per-module stub
crates (iface/decl/layouts/wrap chunks), header/body split parse
cache, per-key shared module/split caches, dep-ctx cache, stub
signature skip, resident `serve`/`watch` with model reuse across
body-only edits and bounded memo eviction, parallel clean
codegen, and helper-fallback reduction 59 → 0. Remaining cliffs:
shim-body edits (~13.3 s) and the quota-bound clean stub build;
see the status doc for caveats.
