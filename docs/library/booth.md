# booth — Booth-4 + truncated multiply

Pure helpers (`booth::pure`, re-exported) + `BoothMulCL<N,R>`
synth component (throughput 1, latency exactly 1, double-issue not
ready, hi/lo hold when idle). Recoding `booth4_digit/select/
digit_count/digit_at`, partials `booth4_partial*`, full product
`booth4_mul*` signed/unsigned/mixed, odd N, `booth4_mul_lo`,
`booth4_mulh/mulhu/mulhsu`. Truncated `trunc_mulh*` exact with
correction term (`trunc_correction_*` exposed); `trunc_mulh_approx_*`
omits correction, documented one-sided bound
0 <= exact-approx <= ceil(t/2) ulp.

Judge: exhaustive pairs N=1..8 all signednesses, corners + randomized
32/64/128 and odd widths, component cycle tests 3 sched seeds.
Formal: SV twin vs behavioral multiply, yosys SAT miter8 PASS;
miter16/32 solver-bound in every flow tried, recorded in
`tests/booth_formal/run.sh` (opt-in), legs rest on 8-bit formal +
goldens.

Source/license: authored textbook radix-4 Booth; MIT OR Apache-2.0.
