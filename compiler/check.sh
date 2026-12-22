#!/usr/bin/env bash
# Run the Ratchet rustc driver (Route 2, spec §2) over a model crate.
#
# Usage: compiler/check.sh [cargo-check-args...]
#   compiler/check.sh                      # ratchet-stdlib + pipeline
#   compiler/check.sh -p my-model          # a workspace package
#   compiler/check.sh --manifest-path path/to/model/Cargo.toml
#                                          # an external model crate
#                                          # (relative paths resolve
#                                          # against the caller's cwd)
#
# This is the mechanical form of the driver check for downstream
# model crates: point it at the model crate's manifest, locally or
# in CI (templates/model-ci.yml is a copy-in CI job that does
# exactly this). The model crate needs the check-cfg lint lines and
# the overflow-checks profile pin in its workspace root manifest
# (README "Using Ratchet from a model crate").
#
# The driver is a RUSTC_WORKSPACE_WRAPPER on the pinned nightly
# (compiler/rust-toolchain.toml): every crate compiles normally with
# --cfg ratchet_driver so the macros emit markers, and crates
# containing markers get storage + MIR purity checks after analysis.
# The check runs the release profile on purpose: plain-integer
# overflow semantics are pinned to fault in every profile (spec
# §1), and only release MIR exposes a missing overflow-checks pin
# as unchecked arithmetic, which the driver rejects.
set -euo pipefail
# Resolve --manifest-path against the caller's cwd before cd-ing to
# the repo root, so external crates can be checked from anywhere.
args=()
while [ $# -gt 0 ]; do
  case "$1" in
    --manifest-path)
      args+=(--manifest-path "$(realpath -m "$2")"); shift 2 ;;
    --manifest-path=*)
      args+=("--manifest-path=$(realpath -m "${1#--manifest-path=}")"); shift ;;
    *)
      args+=("$1"); shift ;;
  esac
done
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
if [ ${#args[@]} -eq 0 ]; then
  args=(-p ratchet-stdlib)
fi
RUSTC_WORKSPACE_WRAPPER="$DRIVER" cargo +"$NIGHTLY" check --release "${args[@]}"
