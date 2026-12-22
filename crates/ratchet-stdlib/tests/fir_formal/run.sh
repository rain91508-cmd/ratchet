#!/usr/bin/env bash
# Formal miter for ratchet_stdlib::fir (see fir.sv header).
#   YOSYS  yosys binary (default: oss-cad-suite install on
#          whss5 if present, else yosys on PATH)
# Proves miter_fir_dot_k4_8b (fir_dot twin vs behavioral
# signed sum, K = 4, 8-bit operands) by combinational SAT.
set -euo pipefail
if [ -z "${YOSYS:-}" ]; then
    if [ -x /Local/chenpeng/tools/oss-cad-suite/bin/yosys ]; then
        YOSYS=/Local/chenpeng/tools/oss-cad-suite/bin/yosys
    else
        YOSYS=yosys
    fi
fi
cd "$(dirname "$0")"
top=miter_fir_dot_k4_8b
echo "== $top =="
out="$("$YOSYS" -Q -T -p "read_verilog -sv fir.sv; hierarchy -top $top; flatten; proc; opt; chformal -lower; sat -prove-asserts -verify")"
echo "$out" | grep -E "SAT proof" || true
if ! echo "$out" | grep -q "SAT proof finished - no model found: SUCCESS!"; then
    echo "$top: FAIL" >&2
    echo "$out" | tail -40 >&2
    exit 1
fi
echo "$top: PASS"
# Recorded runs (whss5, oss-cad-suite yosys, 2026-12-22):
#   miter_fir_dot_k4_8b: PASS, yosys sat -prove-asserts,
#     ~10 s.
