#!/bin/bash
# Cranelift debug build (nightly; see docs/CRANELIFT.md for blocker).
set -e
TOOLCHAIN=${RATCHET_CRANELIFT_TOOLCHAIN:-nightly-2026-12-22}
exec env RUSTFLAGS="-Zcodegen-backend=cranelift" cargo +$TOOLCHAIN "${@:-build}"
