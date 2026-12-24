#!/bin/sh
# Tier 3 step 5 translator check: build (regenerates
# queries/*.smt2), then every refuse/ goal must fail
# elaboration with its named refusal. Tool-absent =
# skip-with-lines. Discharge of the queries is pair-required
# in the Rust formal suite (tier3_translator test).
set -eu
cd "$(dirname "$0")"
ELAN_BIN="${ELAN_HOME:-$HOME/.elan}/bin"
if command -v lake >/dev/null 2>&1; then LAKE=lake
elif [ -x "$ELAN_BIN/lake" ]; then LAKE="$ELAN_BIN/lake"
else echo "SKIP formal-lean-xlate: lake not found"; exit 0; fi
"$LAKE" build
fail=0
for f in refuse/*.lean; do
  expect=$(sed -n 's/^-- expect-refusal: //p' "$f")
  if out=$("$LAKE" env lean "$f" 2>&1); then
    echo "FAIL $f: elaborated, expected refusal: $expect"
    fail=1
  elif echo "$out" | grep -qF "$expect"; then
    echo "OK $f: refused: $expect"
  else
    echo "FAIL $f: refused with unexpected message:"
    echo "$out" | head -n 5
    fail=1
  fi
done
exit $fail
