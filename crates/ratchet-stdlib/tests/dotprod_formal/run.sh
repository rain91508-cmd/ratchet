#!/usr/bin/env bash
# Formal miters for ratchet_stdlib::dotprod integer forms
# (see dotprod.sv header).
#   YOSYS  yosys binary (default: oss-cad-suite install on
#          whss5 if present, else yosys on PATH)
# Proves each miter (twin vs behavioral exact-sum golden)
# by combinational SAT.
set -euo pipefail
if [ -z "${YOSYS:-}" ]; then
    if [ -x /Local/chenpeng/tools/oss-cad-suite/bin/yosys ]; then
        YOSYS=/Local/chenpeng/tools/oss-cad-suite/bin/yosys
    else
        YOSYS=yosys
    fi
fi
cd "$(dirname "$0")"
for top in miter_dot4_ss_wrap miter_dot4_uu_wrap \
           miter_dot4_su_wrap miter_dot4_su_sat \
           miter_dot2_ss_wrap miter_dot2_ss_sat \
           miter_dot2_uu_sat; do
    echo "== $top =="
    out="$("$YOSYS" -Q -T -p "read_verilog -sv dotprod.sv; hierarchy -top $top; flatten; proc; opt; chformal -lower; sat -prove-asserts -verify")"
    echo "$out" | grep -E "SAT proof" || true
    if ! echo "$out" | grep -q "SAT proof finished - no model found: SUCCESS!"; then
        echo "$top: FAIL" >&2
        echo "$out" | tail -40 >&2
        exit 1
    fi
    echo "$top: PASS"
done
# Recorded runs (whss5, oss-cad-suite yosys, 2026-12-22):
#   all 7 miters PASS, yosys sat -prove-asserts, ~8 s total.
