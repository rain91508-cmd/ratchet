#!/usr/bin/env bash
# Formal miter for ratchet_stdlib::rocket_alu (see miter.sv).
# Reference SV is firtool-elaborated from the verbatim
# rocket-chip ALU.scala / AMOALU.scala / Consts.scala /
# package.scala with stub Parameters/CoreModule/util.isOneOf
# and a StoreGen/LoadGen harness module; it is read from a
# checkout, not vendored:
#   ROCKETALU_SV  directory holding RocketALU64.sv,
#                 RocketALU64NoZbb.sv, RocketALU64NoZbs.sv,
#                 RocketALU64NoCzero.sv, RocketALU32.sv,
#                 AMOALU64.sv, AMOALU32.sv, Steering64.sv,
#                 Steering32.sv
#   YOSYS         yosys binary (default: yosys on PATH; the
#                 oss-cad-suite build is known to work)
#
# Judge: yosys `sat -prove-asserts` (combinational, all inputs
# free). ALU miters are split by func range; every func, dw
# form and config switch combination is covered: all-on at
# xLen 32 and 64, plus each switch off at xLen 64.
set -euo pipefail
: "${ROCKETALU_SV:?set ROCKETALU_SV to the firtool reference SV directory}"
YOSYS="${YOSYS:-yosys}"
cd "$(dirname "$0")"

# Strip firtool's verification-layer include trailers.
CLEAN="$(mktemp -d)"
trap 'rm -rf "$CLEAN"' EXIT
for f in "$ROCKETALU_SV"/*.sv; do
    sed '/^\/\/ ----- 8< -----/,$d' "$f" > "$CLEAN/$(basename "$f")"
done
ROCKETALU_SV="$CLEAN"

run_sat() {
    local name="$1" top="$2" ref="$3" params="$4"
    echo "== $name =="
    local out
    out="$("$YOSYS" -Q -T -p "read_verilog -sv $ROCKETALU_SV/$ref miter.sv; chparam $params $top; hierarchy -top $top; proc; flatten; opt; chformal -lower; sat -prove-asserts -show-all" 2>&1)" || true
    case "$out" in
        *"model found: FAIL"*) ;;
        *"SAT proof finished - no model found: SUCCESS!"*)
            echo "$name: PASS"
            return
            ;;
    esac
    if true; then
        echo "$name: FAIL" >&2
        echo "$out" | tail -40 >&2
        exit 1
    fi
    echo "$name: PASS"
}

# AMO + steering, both widths.
run_sat amo64 amo_miter AMOALU64.sv "-set W 64"
run_sat amo32 amo_miter AMOALU32.sv "-set W 32"
run_sat steering64 steering64_miter Steering64.sv ""
run_sat steering32 steering32_miter Steering32.sv ""

# ALU by func range: 0-7 base/logic, 8-15 czero/sub/sra/cmp,
# 16 unary, 17-19 rotate/bext, 20-27 unassigned+logicN,
# 28-31 max/min.
for range in "0 7" "8 15" "16 16" "17 19" "20 27" "28 31"; do
    set -- $range
    run_sat "alu32-f$1-$2" alu_miter RocketALU32.sv \
        "-set W 32 -set FUNC_LO $1 -set FUNC_HI $2"
done
for cfg in "RocketALU64 1 1 1" "RocketALU64NoZbb 0 1 1" \
           "RocketALU64NoZbs 1 0 1" "RocketALU64NoCzero 1 1 0"; do
    set -- $cfg
    for range in "0 7" "8 15" "16 16" "17 19" "20 27" "28 31"; do
        set -- $cfg $range
        run_sat "alu64-$1-f$5-$6" alu_miter "$1.sv" \
            "-set W 64 -set USE_ZBB $2 -set USE_ZBS $3 -set USE_CZERO $4 -set FUNC_LO $5 -set FUNC_HI $6"
    done
done
echo "ALL PASS"
