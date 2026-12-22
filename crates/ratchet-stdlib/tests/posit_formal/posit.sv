// Formal miter for ratchet_stdlib::posit (posit8, es=0
// add/mul).
//
// Structural twin transcribed from src/posit.rs
// pure::posit_add / pure::posit_mul at N=8, es=0:
// decode (regime run count, hidden-bit significand),
// exact add with sticky-compressed alignment / exact
// multiply, then encode by round-to-nearest-even on the
// infinite posit bit pattern (guard/sticky), saturating
// to maxpos, nonzero never to zero, NaR propagating.
//
// Behavioral reference, independently written: operands
// decode to exact signed fixed-point integers (scale
// 2^12 for add, products at scale 2^24), the operation
// is one integer add/multiply, and rounding generates
// the posit pattern directly from the exact magnitude's
// binade and fraction bits. Pattern rounding (not
// nearest-value) is the posit-standard / SoftPosit
// definition; the two forms agree on that definition
// but share no datapath structure.
//
// The Rust side is judged exhaustively at posit8 and
// against SoftPosit vectors at posit8/16/32 in
// tests/posit.rs; this miter closes the
// transcription-vs-behavioral leg formally over all
// 2^16 operand pairs for add. The mul miter is
// solver-bound in this flow (yosys SAT and z3 both
// exceeded 240 s at landing) and is opt-in in run.sh;
// mul rests on the exhaustive Rust judge.
//
// Judge: yosys `sat -prove-asserts` via run.sh.

`default_nettype none

// ---- shared decode (structural): code -> fields ----
// sig includes hidden bit (<= 6 bits at posit8/es0),
// exp in [-11, 6], value = (-1)^neg * sig * 2^exp.
module posit8_decode (
    input  wire [7:0] code,
    output reg        neg,
    output reg [6:0]  sig,
    output reg signed [5:0] exp,
    output reg        nar,
    output reg        zero
);
    reg [7:0] mag;
    reg r;
    integer run;
    integer i;
    reg signed [5:0] k;
    reg [3:0] frac_bits;
    always @* begin
        nar = (code == 8'h80);
        zero = (code == 8'h00);
        neg = code[7];
        mag = neg ? (~code + 8'd1) : code;
        r = mag[6];
        run = 0;
        for (i = 6; i >= 0; i = i - 1) begin
            if (mag[i] == r && run == (6 - i))
                run = run + 1;
        end
        if (run == 7) begin
            k = 6;
            frac_bits = 0;
        end else if (r) begin
            k = run - 1;
            frac_bits = 6 - run;
        end else begin
            k = -run;
            frac_bits = 6 - run;
        end
        sig = (7'd1 << frac_bits) |
              (frac_bits == 0 ? 7'd0 :
               (mag & ((8'd1 << frac_bits) - 8'd1)));
        exp = k - frac_bits;
        if (nar || zero) begin
            sig = 0;
            exp = 0;
        end
    end
endmodule

// ---- structural encode: (neg, sig, exp, sticky) ----
// sig up to 24 bits here (add alignment / product).
module posit8_encode (
    input  wire        neg,
    input  wire [23:0] sig,
    input  wire signed [6:0] exp,
    input  wire        sticky,
    output reg [7:0]   code
);
    integer msb;
    integer i;
    reg signed [6:0] big_e;
    reg signed [6:0] k;
    reg [15:0] pat;
    reg guard;
    reg sticky_out;
    integer p;
    integer regime_len;
    integer fidx;
    integer sbit;
    always @* begin
        msb = 0;
        for (i = 0; i < 24; i = i + 1)
            if (sig[i]) msb = i;
        big_e = exp + msb;
        k = big_e; // es = 0
        regime_len = (k >= 0) ? (k + 2) : (-k + 1);
        // Pattern bits 0..15 (code 0..7, guard 8, sticky 9..)
        pat = 16'd0;
        for (p = 0; p < 16; p = p + 1) begin
            if (p == 0) begin
                pat[p] = 1'b0;
            end else if (p < 1 + regime_len) begin
                pat[p] = (k >= 0) ? (p <= k + 1) : (p == -k + 1);
            end else begin
                fidx = p - 1 - regime_len;
                sbit = msb - 1 - fidx;
                pat[p] = (sbit >= 0) ? sig[sbit] : 1'b0;
            end
        end
        code = {pat[0], pat[1], pat[2], pat[3],
                pat[4], pat[5], pat[6], pat[7]};
        guard = pat[8];
        sticky_out = sticky | (|pat[15:9]);
        if (guard && (sticky_out || code[0]))
            code = code + 8'd1;
        if (code > 8'h7f)
            code = 8'h7f;
        if (code == 8'h00)
            code = 8'h01;
        if (neg)
            code = ~code + 8'd1;
    end
endmodule

// ---- structural add ----
module posit8_add_twin (
    input  wire [7:0] a,
    input  wire [7:0] b,
    output reg [7:0]  y
);
    wire a_neg, b_neg, a_nar, b_nar, a_zero, b_zero;
    wire [6:0] a_sig, b_sig;
    wire signed [5:0] a_exp, b_exp;
    posit8_decode da (.code(a), .neg(a_neg), .sig(a_sig),
                      .exp(a_exp), .nar(a_nar), .zero(a_zero));
    posit8_decode db (.code(b), .neg(b_neg), .sig(b_sig),
                      .exp(b_exp), .nar(b_nar), .zero(b_zero));

    // Normalize significands to msb at bit 20, align the
    // smaller exponent with sticky compression.
    reg [23:0] big_sig, small_sig, aligned;
    reg signed [6:0] big_exp;
    reg big_neg, small_neg;
    reg [23:0] na, nb;
    reg signed [6:0] ea, eb;
    integer msb;
    integer i;
    integer diff;
    reg sticky;
    reg [23:0] mag;
    reg [7:0] enc_code;
    reg enc_neg;
    reg [23:0] enc_sig;
    reg signed [6:0] enc_exp;
    reg enc_sticky;
    posit8_encode enc (.neg(enc_neg), .sig(enc_sig),
                       .exp(enc_exp), .sticky(enc_sticky),
                       .code(enc_code));
    always @* begin
        msb = 0;
        for (i = 0; i < 7; i = i + 1)
            if (a_sig[i]) msb = i;
        na = {17'd0, a_sig} << (20 - msb);
        ea = a_exp - (20 - msb);
        msb = 0;
        for (i = 0; i < 7; i = i + 1)
            if (b_sig[i]) msb = i;
        nb = {17'd0, b_sig} << (20 - msb);
        eb = b_exp - (20 - msb);
        if (ea > eb || (ea == eb && na >= nb)) begin
            big_neg = a_neg; big_sig = na; big_exp = ea;
            small_neg = b_neg; small_sig = nb;
            diff = ea - eb;
        end else begin
            big_neg = b_neg; big_sig = nb; big_exp = eb;
            small_neg = a_neg; small_sig = na;
            diff = eb - ea;
        end
        if (diff == 0) begin
            aligned = small_sig;
            sticky = 1'b0;
        end else if (diff >= 24) begin
            aligned = 24'd0;
            sticky = (small_sig != 0);
        end else begin
            aligned = small_sig >> diff;
            sticky = ((small_sig &
                       ((24'd1 << diff) - 24'd1)) != 0);
        end
        enc_neg = big_neg;
        enc_exp = big_exp;
        if (big_neg == small_neg) begin
            enc_sig = big_sig + aligned;
            enc_sticky = sticky;
        end else begin
            mag = big_sig - aligned;
            if (sticky) begin
                enc_sig = mag - 24'd1;
                enc_sticky = 1'b1;
            end else begin
                enc_sig = mag;
                enc_sticky = 1'b0;
            end
        end
        if (a_nar || b_nar)
            y = 8'h80;
        else if (a_zero)
            y = b;
        else if (b_zero)
            y = a;
        else if (big_neg != small_neg && big_sig == aligned
                 && !sticky)
            y = 8'h00;
        else
            y = enc_code;
    end
endmodule

// ---- structural mul ----
module posit8_mul_twin (
    input  wire [7:0] a,
    input  wire [7:0] b,
    output reg [7:0]  y
);
    wire a_neg, b_neg, a_nar, b_nar, a_zero, b_zero;
    wire [6:0] a_sig, b_sig;
    wire signed [5:0] a_exp, b_exp;
    posit8_decode da (.code(a), .neg(a_neg), .sig(a_sig),
                      .exp(a_exp), .nar(a_nar), .zero(a_zero));
    posit8_decode db (.code(b), .neg(b_neg), .sig(b_sig),
                      .exp(b_exp), .nar(b_nar), .zero(b_zero));
    wire [7:0] enc_code;
    posit8_encode enc (.neg(a_neg ^ b_neg),
                       .sig({10'd0, a_sig} * {10'd0, b_sig}),
                       .exp(a_exp + b_exp),
                       .sticky(1'b0), .code(enc_code));
    always @* begin
        if (a_nar || b_nar)
            y = 8'h80;
        else if (a_zero || b_zero)
            y = 8'h00;
        else
            y = enc_code;
    end
endmodule

// ---- behavioral reference ----
// Exact fixed-point decode: value * 2^12 as signed int.
module posit8_value (
    input  wire [7:0] code,
    output reg signed [19:0] v,
    output reg nar
);
    wire neg, zero;
    wire [6:0] sig;
    wire signed [5:0] exp;
    posit8_decode d (.code(code), .neg(neg), .sig(sig),
                     .exp(exp), .nar(nar), .zero(zero));
    always @* begin
        if (zero)
            v = 0;
        else if (neg)
            v = -({13'd0, sig} << (exp + 12));
        else
            v = ({13'd0, sig} << (exp + 12));
    end
endmodule

// Pattern rounding from exact signed fixed-point value
// at scale 2^S (S = 12 add / 24 mul), magnitude in
// [0, 2^48).
module posit8_round_ref #(
    parameter S = 12,
    parameter W = 21
) (
    input  wire signed [W-1:0] x,
    output reg [7:0] code
);
    reg [W-1:0] mag;
    integer msb;
    integer i;
    reg signed [7:0] big_e;
    reg signed [7:0] k;
    integer regime_len;
    reg [15:0] pat;
    integer p;
    integer fidx;
    integer sbit;
    reg guard;
    reg sticky;
    always @* begin
        if (x == 0) begin
            code = 8'h00;
        end else begin
            mag = x[W-1] ? (~x + 1) : x;
            msb = 0;
            for (i = 0; i < W; i = i + 1)
                if (mag[i]) msb = i;
            big_e = msb - S;
            k = big_e;
            regime_len = (k >= 0) ? (k + 2) : (-k + 1);
            pat = 16'd0;
            for (p = 0; p < 16; p = p + 1) begin
                if (p == 0) begin
                    pat[p] = 1'b0;
                end else if (p < 1 + regime_len) begin
                    pat[p] = (k >= 0) ? (p <= k + 1)
                                      : (p == -k + 1);
                end else begin
                    fidx = p - 1 - regime_len;
                    sbit = msb - 1 - fidx;
                    pat[p] = (sbit >= 0) ? mag[sbit] : 1'b0;
                end
            end
            code = {pat[0], pat[1], pat[2], pat[3],
                    pat[4], pat[5], pat[6], pat[7]};
            guard = pat[8];
            sticky = |pat[15:9];
            // Fraction bits below the sticky window: any
            // magnitude bit not yet consumed. The window
            // covers fraction bits 0..(15-1-regime_len);
            // bits below sbit at p=15 remain.
            if (msb - 1 - (15 - 1 - regime_len) > 0) begin
                if ((mag & ((1 <<
                        (msb - 1 - (15 - 1 - regime_len)))
                        - 1)) != 0)
                    sticky = 1'b1;
            end
            if (guard && (sticky || code[0]))
                code = code + 8'd1;
            if (code > 8'h7f)
                code = 8'h7f;
            if (code == 8'h00)
                code = 8'h01;
            if (x[W-1])
                code = ~code + 8'd1;
        end
    end
endmodule

module posit8_add_ref (
    input  wire [7:0] a,
    input  wire [7:0] b,
    output reg [7:0]  y
);
    wire signed [19:0] va, vb;
    wire a_nar, b_nar;
    posit8_value da (.code(a), .v(va), .nar(a_nar));
    posit8_value db (.code(b), .v(vb), .nar(b_nar));
    wire [7:0] rounded;
    posit8_round_ref #(.S(12), .W(21)) r (
        .x({va[19], va} + {vb[19], vb}),
        .code(rounded));
    always @* begin
        y = (a_nar || b_nar) ? 8'h80 : rounded;
    end
endmodule

module posit8_mul_ref (
    input  wire [7:0] a,
    input  wire [7:0] b,
    output reg [7:0]  y
);
    wire signed [19:0] va, vb;
    wire a_nar, b_nar;
    posit8_value da (.code(a), .v(va), .nar(a_nar));
    posit8_value db (.code(b), .v(vb), .nar(b_nar));
    wire [7:0] rounded;
    posit8_round_ref #(.S(24), .W(40)) r (
        .x({{20{va[19]}}, va} * {{20{vb[19]}}, vb}),
        .code(rounded));
    always @* begin
        y = (a_nar || b_nar) ? 8'h80 : rounded;
    end
endmodule

// ---- miters ----
module miter_add (
    input wire [7:0] a,
    input wire [7:0] b
);
    wire [7:0] y_twin, y_ref;
    posit8_add_twin twin (.a(a), .b(b), .y(y_twin));
    posit8_add_ref  refm (.a(a), .b(b), .y(y_ref));
    always @* begin
        assert (y_twin == y_ref);
    end
endmodule

module miter_mul (
    input wire [7:0] a,
    input wire [7:0] b
);
    wire [7:0] y_twin, y_ref;
    posit8_mul_twin twin (.a(a), .b(b), .y(y_twin));
    posit8_mul_ref  refm (.a(a), .b(b), .y(y_ref));
    always @* begin
        assert (y_twin == y_ref);
    end
endmodule

// SMT-friendly equality tops (for z3 via write_smt2;
// the SAT miters above are the default judge).
module miter_mul_eq (
    input wire [7:0] a,
    input wire [7:0] b,
    output wire eq
);
    wire [7:0] y_twin, y_ref;
    posit8_mul_twin twin (.a(a), .b(b), .y(y_twin));
    posit8_mul_ref  refm (.a(a), .b(b), .y(y_ref));
    assign eq = (y_twin == y_ref);
endmodule
