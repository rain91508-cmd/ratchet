#!/usr/bin/env bash
# Formal miter for ratchet_stdlib::keccak (see keccak.sv
# header). Proves the unrolled one-round form used by
# pure::keccak_round equivalent to the FIPS 202 index-loop
# form for an arbitrary 1600-bit state and arbitrary round
# constant (covers all 24 rounds), by yosys combinational
# SAT.
#   YOSYS  yosys binary (default: oss-cad-suite install on
#          whss5 if present, else yosys on PATH)
set -euo pipefail
if [ -z "${YOSYS:-}" ]; then
    if [ -x /Local/chenpeng/tools/oss-cad-suite/bin/yosys ]; then
        YOSYS=/Local/chenpeng/tools/oss-cad-suite/bin/yosys
    else
        YOSYS=yosys
    fi
fi
cd "$(dirname "$0")"
echo "== miter_round =="
out="$("$YOSYS" -Q -T -p "read_verilog -sv keccak.sv; hierarchy -top miter_round; flatten; proc; opt; chformal -lower; sat -prove-asserts -verify")"
echo "$out" | grep -E "SAT proof" || true
if ! echo "$out" | grep -q "SAT proof finished - no model found: SUCCESS!"; then
    echo "miter_round: FAIL" >&2
    echo "$out" | tail -40 >&2
    exit 1
fi
echo "miter_round: PASS"
# Recorded runs (whss5, oss-cad-suite yosys, 2026-12-22):
#   miter_round: PASS, yosys sat -prove-asserts, ~0.4 s
#     (equivalence is near-structural: theta/rho/pi are
#     XOR/rotation/permutation, chi is one AND-NOT layer).
