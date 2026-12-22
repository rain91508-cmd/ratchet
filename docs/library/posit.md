# posit — posit<N, es> arithmetic and quire accumulation

Pure helpers (`posit::pure`, re-exported) generic over
`N` in 4..=32 with runtime `es` in 0..=4, plus standard
wrappers posit8/es0, posit16/es1, posit32/es2:
`posit_decode`/`posit_encode` (hidden-bit significand +
exponent; composing them converts formats),
`posit_add`/`posit_sub`/`posit_mul`, `posit_neg`,
maxpos/minpos/NaR helpers. Synth component `QuireAccCL<N, Q>`:
one fused dot-product accumulate or clear per issue,
combinational quire/value/NaR readout.

Format: sign, regime run, `es` exponent bits, fraction;
negatives are two's-complement codes. Only specials are zero
and NaR (`10...0`); no infinity, no negative zero. Fraction
width tapers with |regime|: max 5/12/27 bits for
posit8/16/32 near 1.0, zero at the extremes;
maxpos = useed^(N-2) (2^6 / 2^28 / 2^120), minpos its
reciprocal, and spacing jumps by useed across regime
boundaries.

Rounding contract: exact result rounded once by
round-to-nearest-even on the infinite posit bit pattern
(guard/sticky) — the posit-standard / SoftPosit definition,
not nearest-value rounding at regime boundaries (posit16
minpos+minpos -> code 2 although exact 2^-27 is nearer
code 1). Overflow saturates to maxpos; nonzero never rounds
to zero (underflow to minpos); NaR propagates.

Quire: exact two's-complement fixed point `Bits<Q>`, point
P = 2(N-2)2^es (12/56/240 for the standard triples, matching
SoftPosit quire8/16/32 scaling), `quire_fdp_add/sub` exact
product accumulation, `quire_to_posit` single pattern
rounding, `posit_to_quire` exact. NaR quire (sign bit only)
is sticky until cleared; capacity overflow wraps modulo
2^Q (standard triples leave 6/14/30 bits headroom above
maxpos^2).

Judge: exact-rational oracle (512-bit fixed-point exact
values, pattern rounding from exact magnitude) exhaustive
over all posit8 pairs at es=0/1, randomized/directed
posit16/32 and non-standard es, decode/encode round-trip
exhaustive posit8/16; SoftPosit BSD-3 golden vectors
(directed cross-product + randomized add/sub/mul at
8/16/32, quire sequences); quire exactness/cancellation/
wrap and component-vs-pure. Formal SV twin of posit8
add/mul vs behavioral exact fixed-point reference, yosys
SAT (`tests/posit_formal/`): miter_add PASS; miter_mul
solver-bound (>240 s SAT and z3, opt-in in run.sh), mul
rests on the exhaustive Rust judge.

Source/license: authored from the posit standard with
SoftPosit (BSD-3) as reference golden; no RTL transliterated
(PACoGen BSD-3 pre-standard defaults not used, copyleft
PERCIVAL/FloPoCo not used). BSD-3-Clause file-level.
