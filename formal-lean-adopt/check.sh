#!/bin/sh
# lean-smt adoption check (opt-in package; not in the
# default build or CI lean job — dependency weight
# 602 jobs / ~811 MB measured in the probe).
# Tool-absent = skip-with-lines.
# Gates: build (smt reconstruction discharge of the
# generated-VC leaf conjuncts), axiom allowlist, and
# every refuse/ goal refused by name by #adopt_check.
set -eu
cd "$(dirname "$0")"
ELAN_BIN="${ELAN_HOME:-$HOME/.elan}/bin"
if command -v lake >/dev/null 2>&1; then LAKE=lake
elif [ -x "$ELAN_BIN/lake" ]; then LAKE="$ELAN_BIN/lake"
else echo "SKIP formal-lean-adopt: lake not found"; exit 0; fi
"$LAKE" build
# Axiom gate: fail on sorryAx / autoSMTSorry / any axiom
# outside {propext, Classical.choice, Quot.sound}.
out=$("$LAKE" env lean Adopt/AxiomGate.lean 2>&1)
echo "$out"
if echo "$out" | grep -Eq 'sorryAx|autoSMTSorry'; then
  echo "FAIL axiom gate: trusted-oracle/sorry axiom present"
  exit 1
fi
bad=$(echo "$out" | grep 'depends on axioms' \
  | sed 's/.*\[//; s/\].*//' | tr ',' '\n' \
  | sed 's/^ *//; s/ *$//' \
  | grep -Ev '^(propext|Classical\.choice|Quot\.sound)$' || true)
if [ -n "$bad" ]; then
  echo "FAIL axiom gate: non-allowlisted axiom: $bad"
  exit 1
fi
echo "OK axiom gate: allowlist {propext, Classical.choice, Quot.sound}"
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
