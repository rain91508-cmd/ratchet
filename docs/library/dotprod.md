# dotprod — packed int dot4/dot2 + fused E4M3→FP32 dot

Pure helpers (cl_pure, combinational). Int: `dot4_8`/`dot2_16`
generic (per-operand signedness bits, explicit `saturate`
parameter), named `dot4_ss/uu/su/us`, `dot2_*` wrapping
(default contract: exact lane sum, accumulator wraps mod
2^32 — PULP/Zvdot4a8i/ARM semantics) and `*_sat` signed-
saturating accumulator option; `*_exact` exposes the exact
lane sum (dot4 19b, dot2 33b, products never truncated
pre-add — stated deviation from PULP dot-short, visible
only under saturate at 2·(−32768)²); `dot4_8_bcast` scalar
replication. Lane 0 = LSB byte/halfword.

FP: `e4m3_dot4`/`e4m3_dot2`/`e4m3_dot::<K>` fused
single-rounding E4M3×E4M3+FP32→FP32 (exact five-term sum,
rounded once per rm, fflags out; order-independent — a
different function from an FMA chain, discriminator in
tests). E4M3 = OCP policy explicit: bias 7, no inf, NaN
only 0x7f/0xff treated quiet (canonical FP32 qNaN, no NV;
acc sNaN raises NV), subnormals gradual, max finite 448.
`e4m3_to_f32` exact widening, `e4m3_is_nan`.

Judge: i64 golden, single-lane-exhaustive 65536 byte pairs
× signedness, corner cube + acc extremes wrap/sat; exact-
rational golden, exhaustive 256×256 single product +
256 widening, specials/zero-sign/rm matrices, 60k random
dot4 + permutation invariance. Formal SV twin
tests/dotprod_formal/ yosys SAT (ss/uu/su wrap, su sat,
dot2 ss wrap/sat, uu sat).

Source/license: PULP CV32E40P dotp + pulp-cvfpu sdotp
shape, SHL-0.51 Apache election; file Apache-2.0.
