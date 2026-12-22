# rocket_alu — Rocket ALU + AMOALU + LoadGen/StoreGen

Pure helpers (`rocket_alu::pure`, re-exported):
`alu::<N>(dw64, func, in1, in2, use_zbb, use_zbs, use_czero)
-> (out, adder_out, cmp_out)`, N=32/64, rocket fn encoding
(FN_ADD0 SL1 SEQ2 SNE3 XOR4 SR5 OR6 AND7 CZEQZ8 CZNEZ9 SUB10 SRA11
SLT12 SGE13 SLTU14 SGEU15 UNARY16 ROL17 ROR18 BEXT19 ANDN24 ORN25
XNOR26 MAX28 MIN29 MAXU30 MINU31; unassigned fall-through replicated),
word forms via dw64=false, FN_UNARY immediates clz/ctz/cpop/orc.b/
rev8/sext.b/h/zext.h. `amoalu::<N>(mask,cmd,lhs,rhs)` swap/add/xor/
or/and/min/max/minu/maxu. `store_gen/load_gen` (+word) lane steering.
Excluded with reasons in header: mul/div aliases, Zba, Zbs
bset/bclr/binv decode forms, sext.w, brev8/pack. Sub-word AMO
add/min/max limits documented (Zabha needs different circuit).

Judge: directed all func x dw x config + randomized ISA goldens;
AMO/steering exhaustive-ish; CL probe. Formal: firtool-elaborated
upstream SV vs semantic twin, yosys sat all PASS incl. ALU64 all func
x 4 configs, AMO64/32, steering64/32.

Source/license: Rocket Chip ALU/AMOALU; file-level Apache-2.0
(SiFive Apache / Berkeley BSD-3 dual upstream), no MIT grant.
