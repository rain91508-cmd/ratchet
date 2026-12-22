# const_arith — constant multiply (CSD) / divide (magic)

Pure const-generic helpers. CSD: `csd_digit::<C>`,
`csd_nonzero_count`, `const_mul_csd::<C:u64>(x)->u128`
shift-add/sub network, signed `_s`, wrapping `lo32/lo64`.
Division: `div_magic_u32/u64::<D>()->(M,shift,add)` exposed,
`div_const_/rem_const_` u32/u64/s32/s64 truncating; D=0
asserts, powers of two shift path, INT_MIN/-1 wraps (RISC-V).

Judge: CSD reconstruction + no-adjacent-nonzero + count<=popcount,
mul vs native boundary/randomized incl C,x near 2^64-1; div/rem
exhaustive x<2^16 for D in {1,3,7,10,16,100,255}, boundary+20k
randomized wide D sets incl 2^64-2 (needs s=64), signed corners,
magic minimality condition. Formal yosys SAT 16-bit CSD mul
0x9E37 + magic div D=10 vs behavioral: PASS.

Source/license: authored textbook CSD + magic division
clean-room (FloPoCo idea only, no generated output);
MIT OR Apache-2.0.
