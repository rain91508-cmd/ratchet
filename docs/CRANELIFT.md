# Cranelift debug backend — trial 2026-12-24

Setup (nightly only; stable 1.100.1 cannot use -Zcodegen-backend):

    rustup component add rustc-codegen-cranelift-preview --toolchain nightly-2026-12-22
    RUSTFLAGS="-Zcodegen-backend=cranelift" cargo +nightly-2026-12-22 build

Or scripts/cranelift-build.sh [cargo args...].

## Measured (whss5, tip c88b7b5)

| build | LLVM stable debug | Cranelift nightly debug |
|---|---|---|
| workspace clean | 17.9s wall / 71.1s user | 14.9s / 55.9s (-17%) |
| workspace incremental (touch ratchet lib) | 3.6s | 3.8s (no win) |
| test build ratchet+stdlib --no-run | 32.0s / 187.5s user | 24.5s / 124.6s (-23% wall, -34% user) |

Runtime parallel_bench serial N=8 iters=10: LLVM debug 1353 ns/tick,
Cranelift debug 1648 (+22% slower); release LLVM 186 vs Cranelift 744
(4x, optimization largely ignored). Checksums identical.

## Blocker: catch_unwind broken

Minimal repro: catch_unwind(|| panic!()) exits 101 under Cranelift,
caught=true under LLVM. Ratchet faults are panics and the equivalence
harness catches them: ratchet-autosynth equivalence_pure_directed_and_random
FAILS under Cranelift (overflow panic escapes catch_unwind), 12/13 pass.
Any fault-expecting test or TB fault recovery breaks the same way.

## Verdict

Usable for build-only iteration / non-fault sim runs on nightly;
not a test backend until unwinding works. Compile win modest
(-17% clean, -23% test build) because frontend/monomorphization,
not LLVM codegen, dominates at debug opt-level 0.
