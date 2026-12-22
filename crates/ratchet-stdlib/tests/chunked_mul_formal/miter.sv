// Formal miter for ratchet_stdlib::chunked_mul pure helpers.
//
// Authored SystemVerilog twin of the chunked algorithm in
// src/chunked_mul.rs (chunk decomposition with signed top
// chunks, partial products, and for K > 0 the exact
// truncation construction: K-bit residue accumulator with
// carry count plus floor-shifted main contributions),
// checked against behavioral multiply / slice semantics.
// This is a second implementation of the same authored
// algorithm, not a translation of any upstream RTL
// (SpinalHDL core is LGPL; clean-room only).
//
// Judge: yosys `sat -prove-asserts` per top (combinational
// proof over free inputs). Configurations: full unsigned,
// full signed with a non-divisor chunk width, signed
// truncated, signed x unsigned truncated, and asymmetric
// truncated forms with keep-from points that leave
// negative partials entirely below K.

`default_nettype none

module chunked_mul_twin #(
    parameter int NA = 8,
    parameter int NB = 8,
    parameter int C  = 4,
    parameter int K  = 0,   // keep-from point; 0 = full product
    parameter bit SA = 0,   // a signed
    parameter bit SB = 0    // b signed
) (
    input wire [NA-1:0] a,
    input wire [NB-1:0] b
);
    localparam int W   = NA + NB;
    localparam int R   = W - K;
    localparam int NCA = (NA + C - 1) / C;
    localparam int NCB = (NB + C - 1) / C;

    // Zero-padded operands so guarded chunk indexing stays
    // in range during elaboration.
    wire [NA+W-1:0] a_pad = {{W{1'b0}}, a};
    wire [NB+W-1:0] b_pad = {{W{1'b0}}, b};

    // Chunk i of x (N bits) as a W-bit signed value: unsigned
    // except the top chunk of a signed operand, sign-extended
    // from its actual width. Mirrors chunk_value in the Rust.
    function automatic logic signed [W-1:0] chunk_a(input int i);
        int wi;
        logic neg;
        begin
            wi = (i + 1 < NCA) ? C : NA - i * C;
            neg = SA && (i + 1 == NCA) && a[NA-1];
            chunk_a = '0;
            for (int t = 0; t < W; t++) begin
                if (t < wi) chunk_a[t] = a_pad[i * C + t];
                if (neg && t >= wi) chunk_a[t] = 1'b1;
            end
        end
    endfunction

    function automatic logic signed [W-1:0] chunk_b(input int j);
        int wj;
        logic neg;
        begin
            wj = (j + 1 < NCB) ? C : NB - j * C;
            neg = SB && (j + 1 == NCB) && b[NB-1];
            chunk_b = '0;
            for (int t = 0; t < W; t++) begin
                if (t < wj) chunk_b[t] = b_pad[j * C + t];
                if (neg && t >= wj) chunk_b[t] = 1'b1;
            end
        end
    endfunction

    function automatic logic chunk_a_zero(input int i);
        int wi;
        begin
            wi = (i + 1 < NCA) ? C : NA - i * C;
            chunk_a_zero = 1'b1;
            for (int t = 0; t < C; t++)
                if (t < wi && a_pad[i * C + t]) chunk_a_zero = 1'b0;
        end
    endfunction

    function automatic logic chunk_b_zero(input int j);
        int wj;
        begin
            wj = (j + 1 < NCB) ? C : NB - j * C;
            chunk_b_zero = 1'b1;
            for (int t = 0; t < C; t++)
                if (t < wj && b_pad[j * C + t]) chunk_b_zero = 1'b0;
        end
    endfunction

    logic [R-1:0] result;
    logic [W-1:0] prod;
    logic [R-1:0] expected;

    always_comb begin
        // Behavioral golden: sign/zero-extend per SA/SB, one
        // behavioral multiply, arithmetic (signed forms) or
        // logical (unsigned) shift by K.
        logic signed [W-1:0] a_ext;
        logic signed [W-1:0] b_ext;
        a_ext = SA ? $signed({{(W-NA){a[NA-1]}}, a}) : $signed({{(W-NA){1'b0}}, a});
        b_ext = SB ? $signed({{(W-NB){b[NB-1]}}, b}) : $signed({{(W-NB){1'b0}}, b});
        prod = a_ext * b_ext;
        if (SA || SB)
            expected = $signed(prod) >>> K;
        else
            expected = prod >> K;

        // Chunked algorithm.
        if (K == 0) begin
            logic [W-1:0] acc;
            acc = '0;
            for (int i = 0; i < NCA; i++)
                for (int j = 0; j < NCB; j++)
                    acc = acc + ((chunk_a(i) * chunk_b(j)) << ((i + j) * C));
            result = acc[R-1:0];
        end else begin
            logic [R-1:0] main_sum;
            logic [K-1:0] rem_acc;
            int rem_carry;
            main_sum = '0;
            rem_acc = '0;
            rem_carry = 0;
            for (int i = 0; i < NCA; i++) begin
                for (int j = 0; j < NCB; j++) begin
                    int s;
                    int wi;
                    int wj;
                    logic neg;
                    logic [W-1:0] shifted;
                    logic [K-1:0] rem;
                    logic [K-1:0] new_rem;
                    s = (i + j) * C;
                    wi = (i + 1 < NCA) ? C : NA - i * C;
                    wj = (j + 1 < NCB) ? C : NB - j * C;
                    neg = ((SA && (i + 1 == NCA) && a[NA-1])
                           != (SB && (j + 1 == NCB) && b[NB-1]))
                          && !chunk_a_zero(i) && !chunk_b_zero(j);
                    shifted = (chunk_a(i) * chunk_b(j)) << s;
                    // Residue path (low K bits; in the Rust
                    // this is computed entirely in K bits).
                    rem = shifted[K-1:0];
                    new_rem = rem_acc + rem;
                    if (new_rem < rem_acc) rem_carry = rem_carry + 1;
                    rem_acc = new_rem;
                    // Main path: partials reaching bit K, plus
                    // negative partials below K (floor -1).
                    if (s + wi + wj > K || neg) begin
                        logic [W-1:0] q;
                        q = shifted >> K;
                        if (neg) q = q | ({W{1'b1}} << (W - K));
                        main_sum = main_sum + q[R-1:0];
                    end
                end
            end
            result = main_sum + R'(rem_carry);
        end

        assert (result == expected);
    end
endmodule

module top_u_full (input wire [7:0] a, input wire [7:0] b);
    chunked_mul_twin #(.NA(8), .NB(8), .C(4), .K(0), .SA(0), .SB(0)) dut (.a(a), .b(b));
endmodule

module top_s_full (input wire [7:0] a, input wire [7:0] b);
    chunked_mul_twin #(.NA(8), .NB(8), .C(3), .K(0), .SA(1), .SB(1)) dut (.a(a), .b(b));
endmodule

module top_s_trunc (input wire [7:0] a, input wire [7:0] b);
    chunked_mul_twin #(.NA(8), .NB(8), .C(4), .K(4), .SA(1), .SB(1)) dut (.a(a), .b(b));
endmodule

module top_su_trunc (input wire [7:0] a, input wire [7:0] b);
    chunked_mul_twin #(.NA(8), .NB(8), .C(2), .K(5), .SA(1), .SB(0)) dut (.a(a), .b(b));
endmodule

module top_s_trunc_asym (input wire [5:0] a, input wire [9:0] b);
    chunked_mul_twin #(.NA(6), .NB(10), .C(4), .K(9), .SA(1), .SB(1)) dut (.a(a), .b(b));
endmodule

module top_u_trunc_asym (input wire [9:0] a, input wire [5:0] b);
    chunked_mul_twin #(.NA(10), .NB(6), .C(3), .K(7), .SA(0), .SB(0)) dut (.a(a), .b(b));
endmodule
