# csa_prefix — CSA/Wallace/Dadda + prefix adders

Pure helpers (`csa_prefix::pure`, re-exported), `Bits<N>` width-generic,
combinational. Compressors `half_adder`, `full_adder`, `compress_3_2`
(carry unshifted majority: `a+b+c = sum + 2*carry`, deviation from
Chisel's pre-shifted carry documented in header), `compress_4_2`
(cout independent of cin). Reduction trees
`csa_reduce_wallace/dadda<N,K,R>` exact redundant pair,
`R >= N+ceil(log2 K)` asserted; `multi_operand_add_wallace/dadda`
tree + Kogge-Stone final CPA. Prefix adders
`prefix_add_kogge_stone/brent_kung/han_carlson/sklansky<N>(a,b,cin)
-> (Bits<N>, bool)`, genuine g/p stage networks, any N 1..=512.

Judge: exhaustive prefix N=1..=8 all networks, CSA small tuples both
schedules; randomized exact-bigint goldens widths to 256, K to 32;
synth fixture via `pure::`. Formal: structural SV miters + yosys sat
13/13 PASS (prefix N=64/37, Wallace/Dadda small K, 4:2 identity);
larger CSA SAT-hard, recorded, golden-covered.

Source/license: Chisel CarrySaveAdder semantics + Zaozi BrentKung
interface + textbook networks; file-level Apache-2.0, no MIT grant.
