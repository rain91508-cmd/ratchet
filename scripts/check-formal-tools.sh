#!/bin/sh
# Verify every external tool the solver-gated formal suite
# needs is present in one bin directory (the OSS CAD Suite
# layout CI installs). Usage:
#   scripts/check-formal-tools.sh [bin-dir]
# Default bin-dir is the first PATH entry containing z3.
# Absence is a named failure, never a silent skip: this is
# the CI counterpart of RATCHET_FORMAL_REQUIRE_TOOLS=1.
set -eu

bin=${1:-}
if [ -z "$bin" ]; then
  z3=$(command -v z3 || true)
  if [ -z "$z3" ]; then
    echo "formal tools: z3 not found on PATH (pass the OSS CAD Suite bin dir)" >&2
    exit 1
  fi
  bin=$(dirname "$z3")
fi

missing=0
for tool in z3 cvc5 bitwuzla boolector yices-smt2 yosys sby \
            verilator iverilog vvp fst2vcd; do
  if [ ! -x "$bin/$tool" ]; then
    echo "formal tools: $tool missing or not executable in $bin" >&2
    missing=1
  fi
done
# The slang frontend is a yosys plugin, not a PATH binary;
# sby slang legs fail without it.
plugin="$bin/../share/yosys/plugins/slang.so"
if [ ! -f "$plugin" ]; then
  echo "formal tools: yosys slang plugin missing at $plugin" >&2
  missing=1
fi
[ "$missing" -eq 0 ] || exit 1

for tool in z3 cvc5 bitwuzla boolector yices-smt2 yosys sby verilator; do
  printf %s:  "$tool"
  "$bin/$tool" --version 2>&1 | head -n 1
done
echo "formal tools: all present in $bin (incl. yosys slang plugin)"
