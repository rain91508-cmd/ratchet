#!/bin/sh
# Tier 3 check: Lean proofs + differential gates (spike
# BypassQueue and step-2 general semantics instantiations).
# Tool-absent = skip-with-lines (never assert-after-skip).
# CI wiring is deliberately NOT included: adding a Lean
# toolchain job to CI is a separate ruling.
set -eu
cd "$(dirname "$0")"
ELAN_BIN="${ELAN_HOME:-$HOME/.elan}/bin"
if command -v lake >/dev/null 2>&1; then
  LAKE=lake
elif [ -x "$ELAN_BIN/lake" ]; then
  LAKE="$ELAN_BIN/lake"
else
  echo "SKIP formal-lean check: lake not found (PATH or $ELAN_BIN)"
  echo "SKIP formal-lean check: install elan + toolchain in lean-toolchain to run"
  exit 0
fi
"$LAKE" build
# Regenerate the differential trace from simulator+encoder,
# then replay it through the Lean semantics.
(cd .. && cargo test -p ratchet-formal --test tier3_differential -- --nocapture)
"$LAKE" exe differential traces/bypass_queue.txt
(cd .. && cargo test -p ratchet-formal --test tier3_semantics_differential -- --nocapture)
"$LAKE" exe sem_differential traces
