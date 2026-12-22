#!/usr/bin/env bash
# Formal miters for ratchet_stdlib::gf (see gf.sv header).
# Proves by yosys combinational SAT:
#   miter_gf8_mul_{aes,rs}
#                  xtime GF(2^8) multiply (gf.rs form)
#                  = carry-less golden, arbitrary a/b at
#                  poly 0x11b resp. 0x11d
#   miter_ghash8   SP 800-38D reflected shift-and-reduce
#                  (gf.rs GHASH algorithm) = reflected
#                  carry-less golden at W = 8
#   miter_sbox     algebraic AES S-box = FIPS-197 table
# The 128-bit GHASH instance itself rests on the NIST GCM
# KAT in tests/gf.rs plus these small-width algorithm
# miters.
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
for top in miter_gf8_mul_aes miter_gf8_mul_rs miter_ghash8 miter_sbox; do
    echo "== $top =="
    out="$("$YOSYS" -Q -T -p "read_verilog -sv gf.sv; hierarchy -top $top; flatten; proc; memory_map; opt; chformal -lower; sat -prove-asserts -verify")"
    echo "$out" | grep -E "SAT proof" || true
    if ! echo "$out" | grep -q "SAT proof finished - no model found: SUCCESS!"; then
        echo "$top: FAIL" >&2
        echo "$out" | tail -40 >&2
        exit 1
    fi
    echo "$top: PASS"
done
# Recorded runs (whss5, oss-cad-suite yosys, 2026-12-22):
#   all four miters PASS, ~46 s total. W=16 GHASH miter
#   attempted, SAT unfinished at 240 s, removed (see
#   gf.sv header).
