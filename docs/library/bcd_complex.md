# bcd_complex — BCD conversion/arithmetic, complex Q arithmetic

Pure helpers (`bcd_complex::pure`, re-exported). BCD values are
digit arrays `[Bits<4>; D]`, index 0 least significant digit.
`bin_to_bcd` is double-dabble (shift-and-add-3) over all 64 input
bits, returning `(digits, overflow)` with low-D digits on
overflow; `bcd_to_bin` is Horner with a validity flag;
`bcd_add`/`bcd_sub` are digitwise with +6/-6 correction,
carry/borrow out for multi-precision chaining, and an
operand-validity flag; `bcd_cmp`, `bcd_pack_u32`/`bcd_unpack_u32`
(<= 8 digits, low nibble least significant).

Complex components are `i32` Q-format with caller-owned `frac`
(0..=31). Add/sub/conj/neg saturate per component (`-i32::MIN`
saturates to `i32::MAX`). `cx_mul_rne_sat` forms exact `i128`
products, rounds once by `frac` bits round-to-nearest-even on
the magnitude, then saturates — single rounding, unlike
CMSIS-DSP q31 per-product truncation. `cx_mul3_rne_sat`
(3-multiply) is bit-identical; `cx_dot_rne_sat` is
`conj(a)*b`; `cx_mag2_rne_sat` returns `|z|^2` in the input
Q format.

Judge: exhaustive bin->BCD->bin over all u16 (D=5), overflow
exhaustive at D=4, BCD add/sub exhaustive over all valid
2-digit pairs x carry/borrow, randomized D=8/16 chained vs
u128; complex vs exact i128 golden over directed corners
(incl. i32::MIN) and randomized operands at frac
0/1/8/15/16/30/31, mul3 identity.

Source/license: clean-room textbook (double-dabble, digitwise
correction); complex shape censused from CMSIS-DSP Apache-2.0 /
KissFFT BSD-3, no code translated, SpinalHDL Bcd (LGPL) not
used. Apache-2.0 file-level.
