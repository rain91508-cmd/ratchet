#!/usr/bin/env bash
# Formal miter for ratchet_stdlib::ram (see miter.sv header).
# Originals are read from checkouts, not vendored:
#   PRIM_RTL        opentitan hw/ip/prim_generic/rtl
#   PRIM_ASSERT_RTL opentitan hw/ip/prim/rtl
#   TCG_RTL         tech_cells_generic src/rtl
#   YOSYS           yosys binary (default: yosys on PATH)
#   SLANG_PLUGIN    yosys slang plugin (share/yosys/plugins/slang.so
#                   in an oss-cad-suite install); read_verilog cannot
#                   parse prim_ram_1p's module-header package import,
#                   so the originals are elaborated with read_slang.
#                   SYNTHESIS (predefined by read_slang) gives prim
#                   its dummy assert macros and no DPI memload;
#                   undef_synthesis.svh then undefines it so tc_sram
#                   elaborates its functional model, not the
#                   synthesis blackbox. Prim's mask-granularity
#                   assert is satisfied by construction of the
#                   wmask expansion in the miter.
set -euo pipefail
: "${PRIM_RTL:?set PRIM_RTL to opentitan hw/ip/prim_generic/rtl}"
: "${PRIM_ASSERT_RTL:?set PRIM_ASSERT_RTL to opentitan hw/ip/prim/rtl}"
: "${TCG_RTL:?set TCG_RTL to tech_cells_generic src/rtl}"
: "${SLANG_PLUGIN:?set SLANG_PLUGIN to the yosys slang plugin .so}"
YOSYS="${YOSYS:-yosys}"
cd "$(dirname "$0")"
for top in miter1rw miter2rw; do
    echo "== $top =="
    out="$("$YOSYS" -Q -T -m "$SLANG_PLUGIN" -p "read_slang --top $top --single-unit -I$PRIM_ASSERT_RTL -I$PRIM_RTL $PRIM_RTL/prim_ram_1p_pkg.sv $PRIM_RTL/prim_ram_1p.sv undef_synthesis.svh $TCG_RTL/tc_sram.sv miter.sv; proc; opt; memory; memory_map; opt; async2sync; chformal -lower; sat -seq 20 -prove-asserts -set-init-zero -show-all")"
    echo "$out" | grep -E "SAT proof" || true
    if ! echo "$out" | grep -q "SAT proof finished - no model found: SUCCESS!"; then
        echo "$top: FAIL" >&2
        echo "$out" | tail -40 >&2
        exit 1
    fi
    echo "$top: PASS"
done
