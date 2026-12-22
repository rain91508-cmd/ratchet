# keccak — Keccak-f1600 + SHA3-256/SHAKE128 sponge

Pure `keccak_round(state:[u64;25], round)`, `keccak_f1600`
(24 rounds, lane x+5y, theta/rho/pi/chi/iota),
`keccak_absorb17/21` (136B/168B rate XOR+permute, padding
caller). Plain documented `sha3_256(&[u8])`, `sha3_256_fixed`,
`shake128`. Synth `KeccakF1600CL` iterative one round/cycle,
issue only while ready(), latency exactly 24, valid one-cycle
pulse, re-issue in valid cycle, throughput 1/24.

Judge: hashlib KATs — SHA3-256 empty/abc, padding edges
135/136/137B, 200B, 1000B; SHAKE128 32/64B + prefix property;
zero-state permutation 25-lane vector; component vs pure
3 sched seeds. Formal yosys SAT index-loop SV round vs
unrolled form, arbitrary state+RC: PASS (sponge rests on KATs).

Source/license: authored from FIPS 202; MIT OR Apache-2.0.
