#!/usr/bin/env bash
# Formal miter for ratchet_stdlib::chunked_mul (see miter.sv
# header). Authored SV twin vs behavioral semantics; no
# upstream RTL is read.
#   YOSYS  yosys binary (default: yosys on PATH; the
#          oss-cad-suite install works, e.g.
#          YOSYS=/Local/chenpeng/tools/oss-cad-suite/bin/yosys)
set -euo pipefail
YOSYS="${YOSYS:-yosys}"
cd "$(dirname "$0")"
for top in top_u_full top_s_full top_s_trunc top_su_trunc \
           top_s_trunc_asym top_u_trunc_asym; do
    echo "== $top =="
    out="$("$YOSYS" -Q -T -p "read_verilog -sv miter.sv; hierarchy -top $top; proc; flatten; opt; chformal -lower; sat -prove-asserts")"
    echo "$out" | grep -E "SAT proof" || true
    # NB: not `grep -q` -- under pipefail, grep closing the
    # pipe early SIGPIPEs echo and falsely fails the check.
    case "$out" in
        *"SAT proof finished - no model found: SUCCESS!"*) ;;
        *)
            echo "$top: FAIL" >&2
            echo "$out" | tail -40 >&2
            exit 1
            ;;
    esac
    echo "$top: PASS"
done
# Recorded run (whss5, oss-cad-suite yosys 0.72): all six
# tops PASS, ~110 s total. Negative control: dropping the
# residue carry term (result = main_sum) makes top_su_trunc
# FAIL with a model, as expected.
