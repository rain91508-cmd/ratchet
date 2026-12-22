// Formal miters for ratchet_stdlib::dotprod integer forms
// (see dotprod.rs module docs). The twins mirror the Rust
// algorithm: each lane is extended by the 1-bit trick
// {signed & msb, lane} into a signed multiplier (9-bit for
// dot4, 17-bit for dot2), products are summed exactly in a
// wide accumulator, and the 32-bit accumulator add narrows
// once (wrap, or signed saturate). The behavioral side is
// the plain exact-sum golden with per-lane signed/unsigned
// interpretation. yosys SAT proves equality for all inputs
// (combinational miters, sat -prove-asserts); run via
// run.sh.
//
// License: Apache-2.0 (authored for this crate; structure
// after PULP CV32E40P dotp, SHL-0.51 Apache election — see
// dotprod.rs attribution).

module dot4_twin #(parameter SA = 1, parameter SB = 1,
                   parameter SAT = 0) (
    input  logic [31:0] a, b,
    input  logic signed [31:0] acc,
    output logic signed [31:0] y
);
    logic signed [8:0] la [4];
    logic signed [8:0] lb [4];
    logic signed [17:0] prod [4];
    logic signed [31:0] sum;
    genvar i;
    generate
        for (i = 0; i < 4; i = i + 1) begin : lane
            assign la[i] = {(SA != 0) & a[8*i+7], a[8*i +: 8]};
            assign lb[i] = {(SB != 0) & b[8*i+7], b[8*i +: 8]};
            assign prod[i] = la[i] * lb[i];
        end
    endgenerate
    assign sum = 32'(prod[0]) + 32'(prod[1])
               + 32'(prod[2]) + 32'(prod[3]);
    logic signed [32:0] total;
    assign total = {acc[31], acc} + {sum[31], sum};
    assign y = SAT == 0 ? acc + sum :
               total > 33'sd2147483647 ? 32'sh7fffffff :
               total < -33'sd2147483648 ? 32'sh80000000 :
               total[31:0];
endmodule

module dot4_behavioral #(parameter SA = 1, parameter SB = 1,
                         parameter SAT = 0) (
    input  logic [31:0] a, b,
    input  logic signed [31:0] acc,
    output logic signed [31:0] y
);
    // Exact lane values as signed 32-bit integers.
    function automatic logic signed [31:0] lane(
        input logic [7:0] raw, input bit sgn);
        lane = sgn ? 32'($signed(raw)) : 32'(raw);
    endfunction
    logic signed [31:0] sum;
    assign sum = lane(a[7:0],   SA != 0) * lane(b[7:0],   SB != 0)
               + lane(a[15:8],  SA != 0) * lane(b[15:8],  SB != 0)
               + lane(a[23:16], SA != 0) * lane(b[23:16], SB != 0)
               + lane(a[31:24], SA != 0) * lane(b[31:24], SB != 0);
    logic signed [32:0] total;
    assign total = {acc[31], acc} + {sum[31], sum};
    assign y = SAT == 0 ? acc + sum :
               total > 33'sd2147483647 ? 32'sh7fffffff :
               total < -33'sd2147483648 ? 32'sh80000000 :
               total[31:0];
endmodule

module dot2_twin #(parameter SA = 1, parameter SB = 1,
                   parameter SAT = 0) (
    input  logic [31:0] a, b,
    input  logic signed [31:0] acc,
    output logic signed [31:0] y
);
    logic signed [16:0] la0, la1, lb0, lb1;
    assign la0 = {(SA != 0) & a[15], a[15:0]};
    assign la1 = {(SA != 0) & a[31], a[31:16]};
    assign lb0 = {(SB != 0) & b[15], b[15:0]};
    assign lb1 = {(SB != 0) & b[31], b[31:16]};
    // Exact 33-bit lane sum: products are NOT truncated to
    // 32 bits before the add (the stated deviation from
    // the upstream PULP dot-short path).
    logic signed [33:0] prod0, prod1;
    assign prod0 = la0 * lb0;
    assign prod1 = la1 * lb1;
    logic signed [34:0] total;
    assign total = 35'(acc) + 35'(prod0) + 35'(prod1);
    assign y = SAT == 0 ? total[31:0] :
               total > 35'sd2147483647 ? 32'sh7fffffff :
               total < -35'sd2147483648 ? 32'sh80000000 :
               total[31:0];
endmodule

module dot2_behavioral #(parameter SA = 1, parameter SB = 1,
                         parameter SAT = 0) (
    input  logic [31:0] a, b,
    input  logic signed [31:0] acc,
    output logic signed [31:0] y
);
    function automatic logic signed [63:0] lane(
        input logic [15:0] raw, input bit sgn);
        lane = sgn ? 64'($signed(raw)) : 64'(raw);
    endfunction
    logic signed [63:0] total;
    assign total = 64'(acc)
        + lane(a[15:0],  SA != 0) * lane(b[15:0],  SB != 0)
        + lane(a[31:16], SA != 0) * lane(b[31:16], SB != 0);
    assign y = SAT == 0 ? total[31:0] :
               total > 64'sd2147483647 ? 32'sh7fffffff :
               total < -64'sd2147483648 ? 32'sh80000000 :
               total[31:0];
endmodule

`define MITER4(NAME, VSA, VSB, VSAT) \
    module NAME (input logic [31:0] a, b, \
                 input logic signed [31:0] acc); \
        logic signed [31:0] y_twin, y_beh; \
        dot4_twin #(.SA(VSA), .SB(VSB), .SAT(VSAT)) twin \
            (.a(a), .b(b), .acc(acc), .y(y_twin)); \
        dot4_behavioral #(.SA(VSA), .SB(VSB), .SAT(VSAT)) beh \
            (.a(a), .b(b), .acc(acc), .y(y_beh)); \
        always @* assert (y_twin == y_beh); \
    endmodule

`define MITER2(NAME, VSA, VSB, VSAT) \
    module NAME (input logic [31:0] a, b, \
                 input logic signed [31:0] acc); \
        logic signed [31:0] y_twin, y_beh; \
        dot2_twin #(.SA(VSA), .SB(VSB), .SAT(VSAT)) twin \
            (.a(a), .b(b), .acc(acc), .y(y_twin)); \
        dot2_behavioral #(.SA(VSA), .SB(VSB), .SAT(VSAT)) beh \
            (.a(a), .b(b), .acc(acc), .y(y_beh)); \
        always @* assert (y_twin == y_beh); \
    endmodule

`MITER4(miter_dot4_ss_wrap, 1, 1, 0)
`MITER4(miter_dot4_uu_wrap, 0, 0, 0)
`MITER4(miter_dot4_su_wrap, 1, 0, 0)
`MITER4(miter_dot4_su_sat,  1, 0, 1)
`MITER2(miter_dot2_ss_wrap, 1, 1, 0)
`MITER2(miter_dot2_ss_sat,  1, 1, 1)
`MITER2(miter_dot2_uu_sat,  0, 0, 1)
