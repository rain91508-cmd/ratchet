# chunked_mul — chunked / digit-serial multiply

Pure helpers (`chunked_mul::pure`, re-exported): `mul_chunked_u/s/su`
chunk width C const-generic, asymmetric NA/NB, balanced reduction;
`mul_chunked_trunc_u/s/su` exact keep-from slice `[NA+NB-1:K]` with
residue-carry construction (exactness cannot save low carry, only
main-reduction width — documented). Component
`DigitSerialMulCL<NA,NB,C,CPC,R,IDW>` synth-marked, m_unit pending
idiom, latency exactly `ceil(ceil(NA/C)*ceil(NB/C)/CPC)` cycles,
data-independent, result held under backpressure, no flush.

Judge: exhaustive pairs small/asymmetric widths all sign modes, trunc
vs golden slice and full-form slice; randomized 32/64; component
10 configs exact latency/backpressure/sched-seed. Formal: SV twin vs
behavioral, yosys sat 6 tops PASS, negative control fails.

Source/license: clean-room authored (Spinal chunked shapes only, no
code read/translated); MIT OR Apache-2.0.
