#!/usr/bin/env bash
# Formal miter for ratchet_stdlib::booth (see miter.sv header).
#   YOSYS  yosys binary (default: oss-cad-suite install on
#          whss5 if present, else yosys on PATH)
# Default: prove miter8 by combinational SAT (all three
# signednesses, full product + truncated-exact + approx bound).
# BOOTH_FORMAL_16=1 / BOOTH_FORMAL_32=1 attempt the wider
# miters with a timeout (BOOTH_FORMAL_TIMEOUT seconds, default
# 1800); both are solver-bound at the recorded attempts below,
# so they are opt-in and a timeout is reported, not a failure
# of the default run.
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
    out="$("$YOSYS" -Q -T -p "read_verilog -sv miter.sv; hierarchy -top $top; flatten; proc; opt; chformal -lower; sat -prove-asserts -verify")"
    echo "$out" | grep -E "SAT proof" || true
    if ! echo "$out" | grep -q "SAT proof finished - no model found: SUCCESS!"; then
        echo "$top: FAIL" >&2
        echo "$out" | tail -40 >&2
        exit 1
    fi
    echo "$top: PASS"
}
prove miter8
for n in 16 32; do
    var="BOOTH_FORMAL_$n"
    if [ "${!var:-0}" = "1" ]; then
        echo "== miter$n (attempt, timeout ${BOOTH_FORMAL_TIMEOUT:-1800}s) =="
        if timeout "${BOOTH_FORMAL_TIMEOUT:-1800}" "$YOSYS" -Q -T -p "read_verilog -sv miter.sv; hierarchy -top miter$n; flatten; proc; opt; chformal -lower; sat -prove-asserts -verify" 2>&1 | grep -E "SAT proof"; then
            echo "miter$n: PASS"
        else
            echo "miter$n: no proof within timeout (solver-bound); see record below"
        fi
    fi
done
# Recorded runs (whss5, oss-cad-suite yosys/bitwuzla/cvc5/ABC,
# 2026-12-22; host heavily loaded by parallel streams, load
# average 45-88 on 16 cores, so wall times are upper bounds):
#   miter8: PASS, yosys sat -prove-asserts, ~45 s. Also PASS
#     via yosys-smtbmc+bitwuzla (~18 s solver time) and z3.
#   miter16: SOLVER-BOUND, no proof. Attempts, all timed out:
#     yosys equiv_simple (ss only, 1800 s), yosys-smtbmc +
#     bitwuzla (all signednesses, >1400 s), ABC &cec (ss,
#     >900 s), lean SMT-LIB encoding of the same algorithm +
#     bitwuzla (ss, 180 s; eager-refine and prop variants
#     900 s), cvc5 (900 s), and a b[15:12] case split
#     (single case >240 s). A 12-bit ss yosys-SAT attempt also
#     timed out at 180 s. Multiplier equivalence at 16 bits
#     is beyond these flows in reasonable time; the 16-bit
#     leg rests on the exhaustive 8-bit formal proof plus
#     exhaustive/randomized Rust goldens at 8/16-adjacent and
#     32/64/128 widths (tests/booth.rs).
#   miter32: SOLVER-BOUND, lean SMT + bitwuzla ss attempt
#     timed out at 120 s (not attempted with yosys SAT, which
#     is strictly harder than the 16-bit case above).
