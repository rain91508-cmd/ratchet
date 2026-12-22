# gf — GF(2^m) multiply/inverse, AES S-box, GHASH

Pure helpers only (no component; a hardware design would
pipeline or digit-serialise the 128-step GHASH multiply).
`gf8_mul_poly(a,b,poly)` / `gf8_pow_poly` / `gf8_inv_poly`
/ `gf8_div_poly` generic over the reduction polynomial
including its x^8 term; AES field 0x11b (`gf8_mul_aes`,
`gf8_inv_aes`) and Reed-Solomon field 0x11d (`gf8_mul_rs`,
`gf8_inv_rs`) specialisations — different fields, not
interchangeable. `gf16_*_poly` same shape at m=16.
`aes_sbox` / `aes_inv_sbox` algebraic (inverse + affine).
`gf128_mul_ghash(x,y)`, `ghash_step`, `ghash::<N>` in the
SP 800-38D reflected convention (big-endian blocks,
identity 0x8000…0, R = 11100001‖0^120); framing/padding/
length block are the caller's. `inv(0)=0`, `a/0=0` are
total-function conventions. Polynomial irreducibility is
not checked.

Judge: exhaustive GF(2^8) multiply vs carry-less golden
(all 65,536 pairs, both fields), exhaustive inverse,
FIPS-197 examples (0x57·0x83=0xc1), exhaustive S-box vs
FIPS-197 table + inverse round-trip, NIST GCM test case 2
tag reproduced through GHASH, GHASH field laws, GF(2^16)
random vs golden. Formal yosys SAT (`tests/gf_formal/`):
xtime multiply = carry-less golden for arbitrary
a/b/poly; reflected shift-and-reduce = reflected golden
at W=8 (the GHASH algorithm at small width; W=16 SAT timed out at 240 s); algebraic
S-box = FIPS-197 table.

Source/license: authored from FIPS-197 + SP 800-38D;
shapes after OpenTitan prim_gf_mult (Apache-2.0), secworks
gcm_ghash (BSD-2), ISA-L ec_base (BSD-3), none translated.
MIT OR Apache-2.0.
