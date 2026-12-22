#!/usr/bin/env bash
# Formal miters for ratchet_stdlib::const_arith (see
# const_arith.sv header). Proves miter_mul16 (16-bit CSD
# multiply by 0x9E37 vs behavioral *) and miter_div16
# (16-bit magic div/rem by 10 vs behavioral / and %) by
# combinational SAT.
#   YOSYS  yosys binary (default: oss-cad-suite install on
#          whss5 if present, else yosys on PATH)
#   CONST_ARITH_FORMAL_TIMEOUT  per-miter timeout, seconds
#          (default 600); a timeout is a failure.
set -euo pipefail
if [ -z "${YOSYS:-}" ]; then
    if [ -x /Local/chenpeng/tools/oss-cad-suite/bin/yosys ]; then
        YOSYS=/Local/chenpeng/tools/oss-cad-suite/bin/yosys
    else
        YOSYS=yosys
    fi
fi
cd "$(dirname "$0")"
prove() {
    local top="$1"
    echo "== $top =="
    out="$(timeout "${CONST_ARITH_FORMAL_TIMEOUT:-600}" \
        "$YOSYS" -Q -T -p "read_verilog -sv const_arith.sv; hierarchy -top $top; flatten; proc; opt; chformal -lower; sat -prove-asserts -verify")"
    echo "$out" | grep -E "SAT proof" || true
    if ! echo "$out" | grep -q "SAT proof finished - no model found: SUCCESS!"; then
        echo "$top: FAIL" >&2
        echo "$out" | tail -40 >&2
        exit 1
    fi
    echo "$top: PASS"
}
prove miter_mul16
prove miter_div16
# Recorded runs (whss5, oss-cad-suite Yosys 0.72+30,
# 2026-12-22): miter_mul16 PASS and miter_div16 PASS by
# yosys sat -prove-asserts, 29 s wall for both miters.
