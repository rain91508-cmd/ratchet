// Formal miter for ratchet_stdlib::fir::fir_dot at K = 4,
// 8-bit signed samples/coefficients (see fir.rs module
// docs). The twin mirrors the Rust algorithm: each i32
// product is exact, sign-extended to the 64-bit
// accumulator width, and summed. The behavioral side is
// the plain signed sum. yosys SAT proves the outputs
// equal for all inputs (combinational miter, `sat
// -prove-asserts`); run via run.sh.
//
// License: MIT OR Apache-2.0 (authored for this crate).

module fir_dot_twin (
    input  logic signed [7:0]  s0, s1, s2, s3,
    input  logic signed [7:0]  c0, c1, c2, c3,
    output logic signed [63:0] y
);
    // Exact products (16-bit), sign-extended to 64 bits,
    // accumulated in tap order, as in fir_dot.
    logic signed [15:0] p0, p1, p2, p3;
    assign p0 = s0 * c0;
    assign p1 = s1 * c1;
    assign p2 = s2 * c2;
    assign p3 = s3 * c3;
    logic signed [63:0] acc;
    assign acc = 64'(p0) + 64'(p1) + 64'(p2) + 64'(p3);
    assign y = acc;
endmodule

module fir_dot_behavioral (
    input  logic signed [7:0]  s0, s1, s2, s3,
    input  logic signed [7:0]  c0, c1, c2, c3,
    output logic signed [63:0] y
);
    assign y = s0 * c0 + s1 * c1 + s2 * c2 + s3 * c3;
endmodule

module miter_fir_dot_k4_8b (
    input logic signed [7:0] s0, s1, s2, s3,
    input logic signed [7:0] c0, c1, c2, c3
);
    logic signed [63:0] y_twin, y_beh;
    fir_dot_twin twin (.s0(s0), .s1(s1), .s2(s2), .s3(s3),
                       .c0(c0), .c1(c1), .c2(c2), .c3(c3), .y(y_twin));
    fir_dot_behavioral beh (.s0(s0), .s1(s1), .s2(s2), .s3(s3),
                            .c0(c0), .c1(c1), .c2(c2), .c3(c3), .y(y_beh));
    always @* assert (y_twin == y_beh);
endmodule
