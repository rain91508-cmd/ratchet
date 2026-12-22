#!/usr/bin/env bash
# Formal miter for ratchet_stdlib::lowprec_fp (see miter.sv
# header). Proves the 8-bit policy decode/classify seam
# (E5M2-OCP, E4M3-OCP, E4M3-FNUZ, E5M2-FNUZ) by combinational
# SAT over free 8-bit inputs. The arithmetic/conversion legs
# are judged exhaustively in Rust (tests/lowprec_fp.rs).
set -euo pipefail
if [ -z "${YOSYS:-}" ]; then
    if [ -x /Local/chenpeng/tools/oss-cad-suite/bin/yosys ]; then
        YOSYS=/Local/chenpeng/tools/oss-cad-suite/bin/yosys
    else
        YOSYS=yosys
    fi
fi
cd "$(dirname "$0")"
echo "== lowprec_miter =="
out="$("$YOSYS" -Q -T -p "read_verilog -sv miter.sv; hierarchy -top lowprec_miter; flatten; proc; opt; chformal -lower; sat -prove-asserts -verify")"
echo "$out" | grep -E "SAT proof" || true
if ! echo "$out" | grep -q "SAT proof finished - no model found: SUCCESS!"; then
    echo "lowprec_miter: FAIL" >&2
    echo "$out" | tail -40 >&2
    exit 1
fi
echo "lowprec_miter: PASS"
