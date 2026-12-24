#!/bin/sh
# Axiom gate for Tier 3 Lean verdicts.
# Runs AxiomGate.lean (#print axioms per verdict theorem) and
# fails if any verdict depends on an axiom outside the allowlist
# {propext, Classical.choice, Quot.sound} -- sorryAx and custom
# axioms included -- or if an expected verdict line is missing.
# Tool-absent = skip-with-lines (never assert-after-skip);
# in CI the toolchain is installed, so the gate always runs.
set -eu
cd "$(dirname "$0")"
ELAN_BIN="${ELAN_HOME:-$HOME/.elan}/bin"
if command -v lake >/dev/null 2>&1; then
  LAKE=lake
elif [ -x "$ELAN_BIN/lake" ]; then
  LAKE="$ELAN_BIN/lake"
else
  echo "SKIP formal-lean axiom gate: lake not found (PATH or $ELAN_BIN)"
  exit 0
fi
"$LAKE" build >/dev/null
OUT="$("$LAKE" env lean AxiomGate.lean)"
echo "$OUT"
# Expected verdict theorems: one line each in AxiomGate.lean.
EXPECTED="step_inv reachable_init_inv enq_vc deq_vc"
for thm in $EXPECTED; do
  case "$OUT" in
    *".$thm' depends on axioms:"*|*".$thm' does not depend on any axioms"*) ;;
    *) echo "FAIL axiom gate: no axiom line for verdict theorem $thm"; exit 1 ;;
  esac
done
# Every axiom named in brackets must be allowlisted.
AXIOMS="$(echo "$OUT" | sed -n 's/.*depends on axioms: \[\(.*\)\].*/\1/p' | tr ',' '\n' | sed 's/^ *//;s/ *$//' | sort -u)"
for ax in $AXIOMS; do
  case "$ax" in
    propext|Classical.choice|Quot.sound) ;;
    *) echo "FAIL axiom gate: non-allowlisted axiom: $ax"; exit 1 ;;
  esac
done
echo "OK axiom gate: verdict axioms within allowlist {propext, Classical.choice, Quot.sound}"
