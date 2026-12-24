# Systolic tiles — signed-int8 matrix multiply

Ratchet provides fixed-shape, synth-marked weight-stationary and output-stationary systolic tiles. Both advance every cycle, use signed 8-bit operands and i32 partial sums, and expose valid-only interfaces without PE backpressure.

## Weight-stationary: `SystolicWsCL<ROWS, COLS>`

The weight tile `W[r][c]` stays in each PE. One activation vector `a[0..ROWS]` enters per issue; activations move right and partial sums move down. The result is `out[c] = Σᵣ a[r]·W[r][c]`, with no saturation or requantization. Weights reset to zero and can be reloaded; for a clean tile swap, load after the prior stream drains.

A beat issued in cycle `t` produces column `c`'s valid result in cycle `t + ROWS + c + 1`. Columns are staggered and throughput is one vector per cycle. A cycle with no issue is a bubble, but the grid still advances. Sample each column during its `out_valid[c]` cycle.

## Output-stationary: `SystolicOsCL<ROWS, COLS>`

Each `SystolicOsBeat` carries one reduction step: `a[r]` is A[r,k] for output row `r`, and `b[c]` is B[k][c] for output column `c`. Activations move horizontally, weights vertically, and each PE holds its own i32 partial sum. The output is the ordinary matrix product `C[r][c] = Σₖ A[r][k]·B[k][c]`.

Set `first` on the first reduction step; it clears each PE's previous sum before that step's product is added. Set `last` on the final step. Any positive reduction length is supported. A bubble is an omitted `issue` call; it advances all skew and PE registers without inserting a product. `out_valid` pulses for one cycle when the last step reaches the bottom-right PE. If the final issue call is in cycle `t`, completion is observed in cycle `t + ROWS + COLS`. `out()` retains the most recent completed matrix until another operation completes; sample it with the completion pulse.

Only one operation may be in flight. Issue the next operation's `first` after the prior completion pulse. A beat outside a framed operation or a nested `first` is a protocol assertion. The interface has no ready/backpressure into the mesh. Products are signed i8 × signed i8 and partial sums use wrapping i32 addition, with no saturation or requantization. Reset clears the operands, valid/framing tags, partial sums, and output-valid state.

## Provenance and license

The dataflow shape is re-derived from Gemmini's [PE.scala](https://github.com/ucb-bar/gemmini/blob/27e74cd9b676e24a904fd876fd841a81a9c9f429/src/main/scala/gemmini/PE.scala), [Tile.scala](https://github.com/ucb-bar/gemmini/blob/27e74cd9b676e24a904fd876fd841a81a9c9f429/src/main/scala/gemmini/Tile.scala), and [Mesh.scala](https://github.com/ucb-bar/gemmini/blob/27e74cd9b676e24a904fd876fd841a81a9c9f429/src/main/scala/gemmini/Mesh.scala), pinned at commit `27e74cd9b676e24a904fd876fd841a9c9f429` (2026-12-09). Gemmini's BSD-3-Clause copyright, redistribution conditions, disclaimer, and non-endorsement clause are retained in the source file. Ratchet's cycle-level CL, framing, and wrapping-arithmetic choices are modifications; the OS tile narrows Gemmini's dual accumulators and propagate switching to one PE accumulator and one in-flight operation. It does not include runtime WS/OS selection, accumulator preload or double buffering, MX/FP modes, transposer, DMA, or accelerator integration. This is not a claim of full Gemmini equivalence.

## Validation

`systolic.rs` golden tests compare against an independent matrix-product model, checking 1×1 and rectangular shapes, variable reduction lengths, bubbles, first/last framing, exact completion cycles, reset, signed extremes, and a reduction that wraps i32 to `i32::MIN`. Synth-marked OS coverage also compares the cycle-level model with emitted SystemVerilog under Verilator and Icarus. These checks establish Ratchet model-to-emitted-SV consistency for the tested configurations; they do not establish equivalence to the full Gemmini implementation. No formal proof is included.
