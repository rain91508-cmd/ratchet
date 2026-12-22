# cordic — CORDIC rotation/vectoring

Pure helpers (`cordic::pure`, re-exported) + synth components
`CordicIterCL<ITERS>` (one iteration/cycle, valid exactly ITERS
cycles after issue, back-to-back period ITERS) and
`CordicPipeCL<ITERS>` (throughput 1, latency ITERS, bubbles
propagate). Angles Q2.30 radians i32; x/y caller scale (Q1.30
unit canonical), headroom magnitude <= i32::MAX/K, K=1.64676.
`cordic_rotate` raw (gain included) + residual, `_compensated`
gain-corrected, `cordic_sincos`, `cordic_vector` magnitude/angle
(angle modulo 4 rad mapped to [-2,2), unwrap by quadrant;
x<0 pre-rotated by pi). Convergence |z| <= 1.7433 rad at 24
iters; iters 1..=24 asserted.

Judge: f64 reference over full range — 20 iters component/angle
error < 2^-18, magnitude < 1e-7 unit scale; 24 iters < 2^-21.
Directed corners, randomized, components bit-identical to pure.
Formal SV twin iteration step yosys SAT step16/32 PASS;
gain-comp miter solver-bound at 12b, rests on goldens.

Source/license: authored textbook (Volder/Walther); MIT OR Apache-2.0.
