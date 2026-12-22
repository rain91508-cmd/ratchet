# fir — FIR filter sequential-MAC + parallel

Pure `fir_dot::<K>(samples, coeffs) -> i64` exact (i128
intermediate, asserts sum fits i64; samples[0] newest),
`fir_round_sat(acc, shift)` round-half-away + saturate i32,
all shifts defined, `fir_parallel::<K>`. Synth components take
coeffs [i32;K] + shift at construct, delay line zero-init:
`FirParallelCL<K>` throughput 1 latency 1; `FirSeqCL<K>` one
tap/cycle, issue rdy=!busy, valid pulse latency exactly K,
II exactly K, out holds.

Judge: i128 naive convolution + rational rounding goldens,
rounding exhaustive acc -1024..=1024 x shift 0..=12 + i64
extremes, impulse/step, seq vs parallel vs pure random
sequences, exact latency/II tables. Formal SV twin fir_dot
K=4 8-bit vs behavioral sum, yosys SAT PASS.

Source/license: authored textbook; MIT OR Apache-2.0.
