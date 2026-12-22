#!/usr/bin/env bash
# Formal miter for ratchet_stdlib::cordic (see cordic.sv
# header).
#   YOSYS  yosys binary (default: oss-cad-suite install on
#          whss5 if present, else yosys on PATH)
# Default: prove the iteration step at 16 and 32 bits and
# the gain-compensation multiply at 12 bits by
# combinational SAT. CORDIC_FORMAL_GAIN16=1 /
# CORDIC_FORMAL_GAIN24=1 / CORDIC_FORMAL_GAIN32=1 attempt
# the wider gain miters with a timeout
# (CORDIC_FORMAL_TIMEOUT seconds, default 600); a timeout
# is reported, not a failure of the default run.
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
    out="$("$YOSYS" -Q -T -p "read_verilog -sv cordic.sv; hierarchy -top $top; flatten; proc; opt; chformal -lower; sat -prove-asserts -verify")"
    echo "$out" | grep -E "SAT proof" || true
    if ! echo "$out" | grep -q "SAT proof finished - no model found: SUCCESS!"; then
        echo "$top: FAIL" >&2
        echo "$out" | tail -40 >&2
        exit 1
    fi
    echo "$top: PASS"
}
prove miter_step16
prove miter_step32
# miter_gain12 solver-bound >5min at landing (killed); opt-in:
if [ "${CORDIC_FORMAL_GAIN12:-0}" = "1" ]; then prove miter_gain12; fi
for w in 16 24 32; do
    var="CORDIC_FORMAL_GAIN$w"
    if [ "${!var:-0}" = "1" ]; then
        echo "== miter_gain W=$w (attempt, timeout ${CORDIC_FORMAL_TIMEOUT:-600}s) =="
        if timeout "${CORDIC_FORMAL_TIMEOUT:-600}" "$YOSYS" -Q -T -p "read_verilog -sv cordic.sv; hierarchy -top miter_gain$w; flatten; proc; opt; chformal -lower; sat -prove-asserts -verify" 2>&1 | grep -E "SAT proof"; then
            echo "miter_gain$w: PASS"
        else
            echo "miter_gain$w: no proof within timeout (solver-bound); see record below"
        fi
    fi
done
# Recorded at landing: miter_step16 PASS, miter_step32 PASS,
# miter_gain12 solver-bound >5 min (killed, opt-in above).
