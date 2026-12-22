// Formal twins for ratchet_stdlib::const_arith
// (crates/ratchet-stdlib/src/const_arith.rs), hand-written
// from the algorithm description there. MIT OR Apache-2.0.
//
// miter_mul16: 16-bit CSD constant multiply by C = 0x9E37.
//   CSD digits of 0x9E37 (popcount 10, CSD count 6):
//   -1 at 0, -1 at 3, +1 at 6, -1 at 9, +1 at 13, +1 at 15
//   (check: 2^15 + 2^13 + 2^6 - 2^9 - 2^3 - 1 = 40503).
//   The twin is the shift-add/subtract network over those
//   digits, checked against behavioral multiply.
// miter_div16: 16-bit magic division/remainder by D = 10.
//   Magic parameters for n = 16, D = 10 by the selection
//   rule in const_arith.rs: M = 0xCCCD, s = 3, add = false
//   (M = ceil(2^19/10) = 52429, e = M*10 - 2^19 = 2,
//   e*(2^16-1) = 131070 < 2^19). q = ((M*x) >> 16) >> 3,
//   r = x - q*10, checked against behavioral / and %.

module miter_mul16(input wire [15:0] x);
    wire [31:0] xe = {16'b0, x};
    // CSD shift-add/subtract network for C = 0x9E37.
    wire [31:0] y = (xe << 6) + (xe << 13) + (xe << 15)
                  - xe - (xe << 3) - (xe << 9);
    wire [31:0] y_ref = xe * 32'h0000_9E37;
    always @* begin
        assert (y == y_ref);
    end
endmodule

module miter_div16(input wire [15:0] x);
    wire [31:0] prod = 32'h0000_CCCD * {16'b0, x};
    wire [15:0] q = prod[31:19]; // ((M*x) >> 16) >> 3
    wire [15:0] r = x - q * 16'd10;
    always @* begin
        assert (q == x / 16'd10);
        assert (r == x % 16'd10);
    end
endmodule
