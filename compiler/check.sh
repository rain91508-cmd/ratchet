#!/usr/bin/env bash
# Run the Ratchet rustc driver (Route 2, spec §2) over a model crate.
#
# Usage: compiler/check.sh [cargo-check-args...]
#   compiler/check.sh                      # ratchet-stdlib + pipeline
#   compiler/check.sh -p my-model          # a workspace package
#   compiler/check.sh --manifest-path compiler/fixtures/alias-refcell/Cargo.toml
#
# The driver is a RUSTC_WORKSPACE_WRAPPER on the pinned nightly
# (compiler/rust-toolchain.toml): every crate compiles normally with
# --cfg ratchet_driver so the macros emit markers, and crates
# containing markers get storage + MIR purity checks after analysis.
set -euo pipefail
cd "$(dirname "$0")/.."
# Optional untracked local toolchain setup; harmless if absent.
# A fresh clone needs only rustup with the pinned nightly installed.
[ -f env.sh ] && source env.sh
NIGHTLY=nightly-2026-12-22
SYSROOT="$(rustup run "$NIGHTLY" rustc --print sysroot)"
export RATCHET_SYSROOT="$SYSROOT"
export LD_LIBRARY_PATH="$SYSROOT/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
cargo +"$NIGHTLY" build --manifest-path compiler/ratchet-driver/Cargo.toml --quiet
DRIVER="$PWD/compiler/ratchet-driver/target/debug/ratchet-driver"
export CARGO_TARGET_DIR="$PWD/compiler/target-check"
if [ "$#" -eq 0 ]; then
  set -- -p ratchet-stdlib
fi
RUSTC_WORKSPACE_WRAPPER="$DRIVER" cargo +"$NIGHTLY" check "$@"
