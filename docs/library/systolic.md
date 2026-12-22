# systolic — weight-stationary int8 systolic tile

`SystolicWsCL<ROWS, COLS>` synth component: stationary
int8 weight tile W[r][c], one activation row beat/cycle,
`out[c] = Σ_r a[r]·W[r][c]` exact in i32 (wrapping stated,
unreachable at tile sizes), no saturation/requantize
epilogue. Internal left-edge skew (row r delayed r);
beat issued cycle t presents column c valid at
t+ROWS+c+1, columns staggered, throughput 1.

Valid-only lock-step invariant: grid advances every cycle
unconditionally, no ready/backpressure into the array, no
per-PE pending handshake. `issue`/`load_weights` always
ready (≤1/cycle); a no-issue cycle is a bubble beat that
still advances (outputs invalid); `out[c]` must be sampled
in its `out_valid[c]` cycle or it is lost. Consumer that
cannot take every cycle buffers downstream.

Weights zero at construct; `load_weights` effective next
cycle — load while drained for clean tile swap (no double
buffer; mid-stream reload defined but mixes tiles).

Judge: cycle-accurate golden (naive matmul + exact valid
mask every cycle) shapes (1,1)(2,2)(4,4)(3,5)(5,3)(8,2)
(2,6), bubbles, reload-after-drain, zero-weight, −128
extremes, scheduler seeds varied.

Source/license: Gemmini WS dataflow shape (BSD-3, UC
Regents), re-derived widths/contracts; file BSD-3-Clause.
