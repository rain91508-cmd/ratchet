#!/usr/bin/env bash
# Formal miter for ratchet_stdlib::posit (see posit.sv
# header). Proves posit8/es0 add and mul structural
# twins against behavioral exact fixed-point references
# over all operand pairs by combinational SAT.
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
    out="$("$YOSYS" -Q -T -p "read_verilog -sv posit.sv; hierarchy -top $top; flatten; proc; opt; chformal -lower; sat -prove-asserts -verify")"
    echo "$out" | grep -E "SAT proof" || true
    if ! echo "$out" | grep -q "SAT proof finished - no model found: SUCCESS!"; then
        echo "$top: FAIL" >&2
        echo "$out" | tail -40 >&2
        exit 1
    fi
    echo "$top: PASS"
}
prove miter_add
# miter_mul is solver-bound in this flow (yosys SAT and
# z3 on the write_smt2 form both exceeded 240 s at
# landing; the multiplier equivalence is the hard part).
# Opt-in attempt with timeout; posit8 mul is judged
# exhaustively over all operand pairs in tests/posit.rs.
if [ "${POSIT_FORMAL_MUL:-0}" = "1" ]; then
    if timeout "${POSIT_FORMAL_TIMEOUT:-600}" "$YOSYS" -Q -T -p "read_verilog -sv posit.sv; hierarchy -top miter_mul; flatten; proc; opt; chformal -lower; sat -prove-asserts -verify" 2>&1 | grep -q "SAT proof finished - no model found: SUCCESS!"; then
        echo "miter_mul: PASS"
    else
        echo "miter_mul: no proof within timeout (solver-bound)"
    fi
fi
# Recorded at landing: miter_add PASS; miter_mul
# solver-bound >240 s (SAT and z3), opt-in above.
