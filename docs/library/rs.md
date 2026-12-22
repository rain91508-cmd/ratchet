# rs — Reed-Solomon error decoder + erasure matrix codec

Pure helpers only (combinational transcription; an FSM
component over a codeword buffer is future work). GF(2^8)
over 0x11d, α=2. **Erasure recovery ≠ error decoding**,
and the two parity constructions are not interchangeable:

- Error/erasure decoder: `rs_encode::<K,N>(msg, fcr)`
  systematic, generator roots α^fcr…α^(fcr+NSYM-1),
  descending-coefficient codewords, N≤255, NSYM=N-K≤64;
  `rs_syndromes`; `rs_decode` (≤ t=NSYM/2 unknown errors)
  and `rs_decode_erasures` (2e+s≤NSYM) via syndrome →
  Berlekamp-Massey (Forney syndromes when erasures are
  known) → Chien → Forney. Returns `RsDecoded { codeword,
  errors_corrected, success }`; failure leaves the input
  unmodified. Beyond-bound patterns are detected when
  possible (locator/root mismatch, residual syndrome);
  miscorrection to another valid codeword is possible in
  principle and counted in the judge.
- Erasure matrix codec: `rs_erasure_parity::<K,M>` +
  `rs_erasure_recover::<K>(indices, values)` (K≤32),
  Cauchy matrix (ISA-L `gf_gen_cauchy1_matrix` form),
  any K of K+M shards reconstruct (MDS). Known positions
  only: a present-but-corrupted shard is not detected.

Judge: directed KAT (16B msg, NSYM=10, fcr=0 parity) +
zero syndromes; seeded-random sweeps at (K,NSYM) =
(16,10), (32,16), (10,4), (223,32), (1,8), fcr ∈ {0,1}:
every error count 0..=t, erasure count 0..=NSYM, mixed
2e+s=NSYM boundary — exact recovery; t+1 errors detected
≥90% (rest miscorrect to a valid codeword, never silently
the original); invalid/duplicate erasure positions
rejected; erasure MDS sweep over every surviving subset
at (4,3), (8,4), (1,4), (6,6) + random subsets at (16,8).

Source/license: erasure matrix form after ISA-L
ec_base.c (BSD-3); decoder textbook BM/Chien/Forney
(logikbench RS shape, MIT, not translated).
MIT OR Apache-2.0.
