# ntt — Kyber/Dilithium NTT butterfly, basemul, reduction

Pure helpers only. Two moduli, **not interchangeable**:
Kyber/ML-KEM q=3329 (i16, incomplete NTT, 7 stages,
128 degree-1 base multiplications mod x²∓ζ — no pointwise
form) and Dilithium/ML-DSA q=8380417 (i32, complete NTT,
8 stages, pointwise multiplication). Per scheme:
Montgomery reduction (Kyber R=2^16, Dilithium R=2^32),
Kyber Barrett reduction, Dilithium reduce32, caddq/freeze
canonicalisation, butterfly + inverse butterfly, full
forward NTT `[coeff;256]`, inverse NTT in upstream
`invntt_tomont` form (multiplies by R, cancelling the
R⁻¹ from base/pointwise multiplication — so
`invntt(ntt(a)) = a·R mod q`, not `a`), Kyber
`kyber_poly_basemul_montgomery`, Dilithium
`dilithium_pointwise_montgomery`. Centred representatives;
no reduction after butterfly add/sub (upstream bound
discipline documented per function). Zetas recomputed from
`17^bitrev7(k)·2^16 mod q` resp. `1753^bitrev8(k)·2^32
mod q`, not transcribed.

Judge: generated zetas vs pq-crystals tables (full Kyber
128, Dilithium 1..256; index 0 definitional), reductions
vs exact i128 modular golden (Kyber Barrett/freeze
exhaustive over i16), Kyber forward NTT vs FIPS 203
Algorithm 9 definition in plain modular arithmetic,
end-to-end NTT-domain multiplication vs naive O(N²)
negacyclic golden mod x^256+1 for both moduli, Montgomery
round-trip factor pinned. Polynomial-level only; no
ML-KEM/ML-DSA KAT claimed.

Source/license: translated from pq-crystals
kyber/dilithium ref reduce.c + ntt.c (CC0-or-Apache;
Apache-2.0 elected for this file).
