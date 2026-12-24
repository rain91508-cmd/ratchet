#!/bin/sh
# lean-smt probe check. Tool-absent = skip-with-lines.
set -eu
cd "$(dirname "$0")"
ELAN_BIN="${ELAN_HOME:-$HOME/.elan}/bin"
if command -v lake >/dev/null 2>&1; then LAKE=lake
elif [ -x "$ELAN_BIN/lake" ]; then LAKE="$ELAN_BIN/lake"
else echo "SKIP formal-lean-probe: lake not found"; exit 0; fi
"$LAKE" build
