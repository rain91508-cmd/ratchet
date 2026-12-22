// Formal miter for ratchet_stdlib::booth (radix-4 Booth +
// truncated multiply).
//
// Behavioral SystemVerilog twin of the algorithm in
// src/booth.rs (same recoding d_i = -2*b_{2i+1} + b_{2i} +
// b_{2i-1}, same {-2,-1,0,1,2} multiple selection in the wide
// width, same guard-column split at column N-1 with the exact
// correction term t accumulated as a carry count) checked
// against behavioral multiply. The Rust side is judged
// against i128/u128 goldens exhaustively at small widths and
// randomized at 32/64/128 (tests/booth.rs); this miter closes
// the algorithm-vs-behavioral-multiply leg formally.
//
// Asserted per signedness (ss, uu, su):
//   - full 2N-bit Booth product == behavioral product;
//   - truncated-exact high half == product[2N-1:N];
//   - approx error bound: (exact - approx) mod 2^N <=
//     ceil(t/2), and t <= ceil((N-1)/2) - 1.
//
// Judge: yosys `sat -prove-asserts` (combinational proof over
// free inputs a, b) at N=8 via run.sh: PASS. N=16 and N=32
// attempts were solver-bound in every flow tried; recorded
// with timeouts in run.sh.

`default_nettype none

module booth_twin #(
    parameter N = 8,
    parameter SIGN_A = 1,
    parameter SIGN_B = 1
) (
    input  wire [N-1:0]   a,
    input  wire [N-1:0]   b,
    output wire [2*N-1:0] prod,
    output wire [N-1:0]   trunc_hi,
    output wire [N-1:0]   approx_hi,
    output wire [7:0]     corr
);
    localparam DIGITS = SIGN_B ? (N + 1) / 2 : (N + 2) / 2;

    wire [N+2:0] bext = SIGN_B ? {{3{b[N-1]}}, b} : {3'b0, b};
    wire signed [2*N+1:0] a_ext =
        SIGN_A ? {{(N+2){a[N-1]}}, a} : {{(N+2){1'b0}}, a};

    reg signed [2*N+1:0] sum;
    reg signed [N+7:0]   h_sum;
    reg [N:0]            acc;
    integer              t;
    integer              i;
    integer              digit;
    integer              shift;
    reg signed [2*N+1:0] m;
    reg signed [N+7:0]   m_trunc;
    reg signed [N+7:0]   h_i;
    reg [N+7:0]          pp_bits;
    reg [N:0]            l_i;
    reg [N:0]            s_acc;

    always @* begin
        sum = 0;
        h_sum = 0;
        acc = 0;
        t = 0;
        for (i = 0; i < DIGITS; i = i + 1) begin
            digit = -2 * bext[2*i+1] + bext[2*i]
                    + (i == 0 ? 0 : bext[2*i-1]);
            if (digit == 2)
                m = a_ext <<< 1;
            else if (digit == 1)
                m = a_ext;
            else if (digit == -1)
                m = -a_ext;
            else if (digit == -2)
                m = -(a_ext <<< 1);
            else
                m = 0;
            shift = 2 * i;
            sum = sum + (m <<< shift);
            // Truncated array: split PP_i at column N-1.
            m_trunc = m[N+7:0];
            if (shift >= N - 1)
                h_i = m_trunc <<< (shift - (N - 1));
            else
                h_i = m_trunc >>> (N - 1 - shift);
            h_sum = h_sum + h_i;
            pp_bits = m_trunc <<< shift;
            l_i = {{2{1'b0}}, pp_bits[N-2:0]};
            s_acc = acc + l_i;
            if (s_acc >= (1 << (N - 1))) begin
                t = t + 1;
                acc = s_acc - (1 << (N - 1));
            end else begin
                acc = s_acc;
            end
        end
    end

    wire signed [N+7:0] exact_q = h_sum + t;
    wire signed [N+7:0] exact_sh = exact_q >>> 1;
    wire signed [N+7:0] approx_sh = h_sum >>> 1;

    assign prod = sum[2*N-1:0];
    assign trunc_hi = exact_sh[N-1:0];
    assign approx_hi = approx_sh[N-1:0];
    assign corr = t[7:0];
endmodule

module booth_miter #(
    parameter N = 8
) (
    input wire [N-1:0] a,
    input wire [N-1:0] b
);
    wire [2*N-1:0] prod_ss, prod_uu, prod_su;
    wire [N-1:0] trunc_ss, trunc_uu, trunc_su;
    wire [N-1:0] approx_ss, approx_uu, approx_su;
    wire [7:0] corr_ss, corr_uu, corr_su;

    booth_twin #(.N(N), .SIGN_A(1), .SIGN_B(1)) twin_ss (
        .a(a), .b(b), .prod(prod_ss), .trunc_hi(trunc_ss),
        .approx_hi(approx_ss), .corr(corr_ss));
    booth_twin #(.N(N), .SIGN_A(0), .SIGN_B(0)) twin_uu (
        .a(a), .b(b), .prod(prod_uu), .trunc_hi(trunc_uu),
        .approx_hi(approx_uu), .corr(corr_uu));
    booth_twin #(.N(N), .SIGN_A(1), .SIGN_B(0)) twin_su (
        .a(a), .b(b), .prod(prod_su), .trunc_hi(trunc_su),
        .approx_hi(approx_su), .corr(corr_su));

    wire signed [2*N-1:0] gold_ss = $signed(a) * $signed(b);
    wire [2*N-1:0] gold_uu = a * b;
    wire signed [2*N-1:0] gold_su = $signed(a) * $signed({1'b0, b});

    wire [N-1:0] diff_ss = trunc_ss - approx_ss;
    wire [N-1:0] diff_uu = trunc_uu - approx_uu;
    wire [N-1:0] diff_su = trunc_su - approx_su;

    // ceil((N-1)/2) - 1, the correction-term bound.
    localparam CORR_MAX = (N - 1 + 1) / 2 - 1;

    always @* begin
        assert (prod_ss == gold_ss);
        assert (prod_uu == gold_uu);
        assert (prod_su == gold_su);
        assert (trunc_ss == gold_ss[2*N-1:N]);
        assert (trunc_uu == gold_uu[2*N-1:N]);
        assert (trunc_su == gold_su[2*N-1:N]);
        assert (diff_ss <= ((corr_ss + 1) >> 1));
        assert (diff_uu <= ((corr_uu + 1) >> 1));
        assert (diff_su <= ((corr_su + 1) >> 1));
        assert (corr_ss <= CORR_MAX);
        assert (corr_uu <= CORR_MAX);
        assert (corr_su <= CORR_MAX);
    end
endmodule

module miter8 (input wire [7:0] a, input wire [7:0] b);
    booth_miter #(.N(8)) m (.a(a), .b(b));
endmodule

module miter16 (input wire [15:0] a, input wire [15:0] b);
    booth_miter #(.N(16)) m (.a(a), .b(b));
endmodule

module miter32 (input wire [31:0] a, input wire [31:0] b);
    booth_miter #(.N(32)) m (.a(a), .b(b));
endmodule

`default_nettype wire

// IO-matched wrappers for equivalence flows (equiv_make / ABC
// CEC): twin vs behavioral gold, outputs prod + trunc_hi.
module booth_twin_io #(
    parameter N = 8,
    parameter SIGN_A = 1,
    parameter SIGN_B = 1
) (
    input  wire [N-1:0]   a,
    input  wire [N-1:0]   b,
    output wire [2*N-1:0] prod,
    output wire [N-1:0]   trunc_hi
);
    wire [N-1:0] approx_hi;
    wire [7:0] corr;
    booth_twin #(.N(N), .SIGN_A(SIGN_A), .SIGN_B(SIGN_B)) t (
        .a(a), .b(b), .prod(prod), .trunc_hi(trunc_hi),
        .approx_hi(approx_hi), .corr(corr));
endmodule

module booth_gold_io #(
    parameter N = 8,
    parameter SIGN_A = 1,
    parameter SIGN_B = 1
) (
    input  wire [N-1:0]   a,
    input  wire [N-1:0]   b,
    output wire [2*N-1:0] prod,
    output wire [N-1:0]   trunc_hi
);
    wire signed [2*N-1:0] p_ss = $signed(a) * $signed(b);
    wire [2*N-1:0] p_uu = a * b;
    wire signed [2*N-1:0] p_su = $signed(a) * $signed({1'b0, b});
    assign prod = SIGN_A ? (SIGN_B ? p_ss : p_su) : p_uu;
    assign trunc_hi = prod[2*N-1:N];
endmodule
