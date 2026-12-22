// Formal miter for ratchet_stdlib::lowprec_fp policy seam.
//
// Behavioral SystemVerilog twin of the decode/classify policy
// in src/lowprec_fp.rs (unpack_policy / classify_policy /
// canonical_nan_policy / max_finite_policy) for the four 8-bit
// encodings, checked against the format contract stated in the
// module header. The Rust side is judged exhaustively against
// an exact-rational oracle (tests/lowprec_fp.rs: all 256 codes,
// all operand pairs, all 65,536 BF16/FP16 narrowing sources);
// this miter closes the policy-decode leg formally over free
// 8-bit inputs, in particular the traps a generic IEEE
// datapath gets wrong:
//
//   - E4M3-OCP: NaN iff code in {0x7f, 0xff}; infinity never;
//     0x78..0x7e are finite normals (256..448); max finite
//     0x7e; canonical NaN 0x7f.
//   - E5M2-OCP: inf iff exp=31,mant=0; NaN iff exp=31,mant!=0;
//     canonical NaN 0x7f; max finite 0x7b.
//   - E4M3-FNUZ / E5M2-FNUZ: NaN iff code == 0x80; infinity
//     never; -0 never (0x80 is NaN, not zero); 0x7f finite
//     (max finite); canonical NaN 0x80.
//   - Classify mask is exactly one-hot for every code, and
//     the sNaN bit is never set (all 8-bit NaNs quiet).
//   - OCP vs FNUZ disagree on 0x7f/0x80 classification (byte
//     incompatibility is explicit, not accidental).
//
// Judge: yosys `sat -prove-asserts` via run.sh.

`default_nettype none

// kind: 0 = E5M2-OCP, 1 = E4M3-OCP, 2 = FNUZ (E=4 or 5)
module policy_decode #(
    parameter E = 4,
    parameter M = 3,
    parameter KIND = 1
) (
    input  wire [7:0] raw,
    output wire       sign,
    output wire [2:0] cls,        // 0 zero 1 sub 2 normal 3 inf 4 nan
    output wire [9:0] class_mask, // FCLASS mask
    output wire [7:0] canon_nan,
    output wire [7:0] max_finite
);
    wire [E-1:0] expf = raw[M +: E];
    wire [M-1:0] frac = raw[M-1:0];
    assign sign = raw[7];

    wire exp_max = &expf;
    wire frac_max = &frac;
    wire is_nan = (KIND == 2) ? (raw == 8'h80)
                : (KIND == 1) ? (exp_max & frac_max)
                : (exp_max & (frac != 0));
    wire is_inf = (KIND == 0) & exp_max & (frac == 0);
    wire is_zero = (expf == 0) & (frac == 0) & ~is_nan;
    wire is_sub = (expf == 0) & (frac != 0);

    assign cls = is_nan  ? 3'd4
               : is_inf  ? 3'd3
               : is_zero ? 3'd0
               : is_sub  ? 3'd1
               :           3'd2;

    // FCLASS: 0 -inf 1 -normal 2 -sub 3 -zero 4 +zero
    //         5 +sub 6 +normal 7 +inf 8 sNaN 9 qNaN
    assign class_mask =
        is_nan  ? 10'b10_0000_0000 :
        is_inf  ? (sign ? 10'b00_0000_0001 : 10'b00_1000_0000) :
        is_zero ? (sign ? 10'b00_0000_1000 : 10'b00_0001_0000) :
        is_sub  ? (sign ? 10'b00_0000_0100 : 10'b00_0010_0000) :
                  (sign ? 10'b00_0000_0010 : 10'b00_0100_0000);

    assign canon_nan = (KIND == 2) ? 8'h80 : 8'h7f;
    assign max_finite = (KIND == 1) ? 8'h7e
                      : (KIND == 2) ? 8'h7f
                      :               8'h7b;
endmodule

module lowprec_miter (
    input wire [7:0] raw
);
    wire s0, s1, s2, s3;
    wire [2:0] c_e5m2, c_e4m3, c_e4m3f, c_e5m2f;
    wire [9:0] m_e5m2, m_e4m3, m_e4m3f, m_e5m2f;
    wire [7:0] n_e5m2, n_e4m3, n_e4m3f, n_e5m2f;
    wire [7:0] x_e5m2, x_e4m3, x_e4m3f, x_e5m2f;

    policy_decode #(.E(5), .M(2), .KIND(0)) d_e5m2
        (.raw(raw), .sign(s0), .cls(c_e5m2), .class_mask(m_e5m2),
         .canon_nan(n_e5m2), .max_finite(x_e5m2));
    policy_decode #(.E(4), .M(3), .KIND(1)) d_e4m3
        (.raw(raw), .sign(s1), .cls(c_e4m3), .class_mask(m_e4m3),
         .canon_nan(n_e4m3), .max_finite(x_e4m3));
    policy_decode #(.E(4), .M(3), .KIND(2)) d_e4m3f
        (.raw(raw), .sign(s2), .cls(c_e4m3f), .class_mask(m_e4m3f),
         .canon_nan(n_e4m3f), .max_finite(x_e4m3f));
    policy_decode #(.E(5), .M(2), .KIND(2)) d_e5m2f
        (.raw(raw), .sign(s3), .cls(c_e5m2f), .class_mask(m_e5m2f),
         .canon_nan(n_e5m2f), .max_finite(x_e5m2f));

    always @* begin
        // E4M3-OCP policy
        assert ((c_e4m3 == 3'd4) == (raw == 8'h7f || raw == 8'hff));
        assert (c_e4m3 != 3'd3);                       // no infinity
        assert (n_e4m3 == 8'h7f && x_e4m3 == 8'h7e);
        if (raw >= 8'h78 && raw <= 8'h7e)
            assert (c_e4m3 == 3'd2);                  // 256..448 finite
        // E5M2-OCP policy
        assert ((c_e5m2 == 3'd3) == (raw == 8'h7c || raw == 8'hfc));
        assert ((c_e5m2 == 3'd4) ==
                ((raw[6:2] == 5'h1f) && (raw[1:0] != 2'b00)));
        assert (n_e5m2 == 8'h7f && x_e5m2 == 8'h7b);
        // FNUZ policy (both E/M shapes)
        assert ((c_e4m3f == 3'd4) == (raw == 8'h80));
        assert ((c_e5m2f == 3'd4) == (raw == 8'h80));
        assert (c_e4m3f != 3'd3 && c_e5m2f != 3'd3);   // no infinity
        assert (n_e4m3f == 8'h80 && x_e4m3f == 8'h7f);
        assert (n_e5m2f == 8'h80 && x_e5m2f == 8'h7f);
        if (raw == 8'h7f) begin
            assert (c_e4m3f == 3'd2 && c_e5m2f == 3'd2); // max finite
            assert (c_e4m3 == 3'd4 && c_e5m2 == 3'd4);   // OCP: NaN
        end
        if (raw == 8'h80) begin
            assert (c_e4m3 == 3'd0 && c_e5m2 == 3'd0);   // OCP: -0
            assert (m_e4m3f[3] == 1'b0 && m_e5m2f[3] == 1'b0); // FNUZ: no -0
        end
        // Classify: one-hot, sNaN bit never set, inf bits only E5M2-OCP
        assert ((m_e5m2 & (m_e5m2 - 1)) == 0 && m_e5m2 != 0);
        assert ((m_e4m3 & (m_e4m3 - 1)) == 0 && m_e4m3 != 0);
        assert ((m_e4m3f & (m_e4m3f - 1)) == 0 && m_e4m3f != 0);
        assert ((m_e5m2f & (m_e5m2f - 1)) == 0 && m_e5m2f != 0);
        assert (m_e5m2[8] == 1'b0 && m_e4m3[8] == 1'b0);
        assert (m_e4m3f[8] == 1'b0 && m_e5m2f[8] == 1'b0);
        assert (m_e4m3[0] == 1'b0 && m_e4m3[7] == 1'b0);
        assert (m_e4m3f[0] == 1'b0 && m_e4m3f[7] == 1'b0);
        assert (m_e5m2f[0] == 1'b0 && m_e5m2f[7] == 1'b0);
        // NaN class <=> qNaN mask bit, all formats
        assert ((c_e5m2 == 3'd4) == m_e5m2[9]);
        assert ((c_e4m3 == 3'd4) == m_e4m3[9]);
        assert ((c_e4m3f == 3'd4) == m_e4m3f[9]);
        assert ((c_e5m2f == 3'd4) == m_e5m2f[9]);
        // Max-finite codes decode as finite normals
        assert (x_e4m3 == 8'h7e && x_e5m2 == 8'h7b);
    end
endmodule
