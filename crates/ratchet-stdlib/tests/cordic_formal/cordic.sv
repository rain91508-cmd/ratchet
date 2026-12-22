// Formal miter for ratchet_stdlib::cordic (fixed-point
// CORDIC iteration step + gain compensation).
//
// Behavioral SystemVerilog twin of the two arithmetic
// kernels in src/cordic.rs, transcribed from the Rust
// `pure::cordic_step` / `pure::cordic_gain_comp`:
//   step: sigma = +1 iff (vector ? y < 0 : z >= 0);
//         x' = x - sigma*(y >>> i), y' = y + sigma*(x >>> i),
//         z' = z - sigma*ang   (all wrapping, W bits)
//   gain: floor(v * inv / 2^(W-2)) via a signed multiply
//         arithmetic-shifted right W-2 (the Rust Q30 form
//         is W = 32, shift 30; inv is the Q(W-2) inverse
//         gain, in [0, 2^(W-2))).
// Each twin is checked against an independently written
// behavioral form: the step reference forms sigma as a
// signed +/-1 multiplier selected by signed comparisons
// (the twin uses sign bits and add/sub muxes), and the
// gain reference is sign-magnitude with explicit floor
// adjustment for negative v (the twin is a signed
// multiply + arithmetic shift). The Rust side is judged
// against f64 references and i128 goldens in
// tests/cordic.rs; this miter closes the
// transcription-vs-behavioral leg formally at the widths
// below (the step at the full 32-bit width; the gain
// multiply at 12 bits, wider multiplies being solver-bound
// in this flow -- see run.sh).
//
// Judge: yosys `sat -prove-asserts` (combinational proof
// over free inputs) via run.sh.

`default_nettype none

// Transcription of pure::cordic_step.
module cordic_step_twin #(
    parameter W = 16
) (
    input  wire signed [W-1:0] x,
    input  wire signed [W-1:0] y,
    input  wire signed [W-1:0] z,
    input  wire [4:0]          i,
    input  wire                vector,
    input  wire signed [W-1:0] ang,
    output wire signed [W-1:0] x2,
    output wire signed [W-1:0] y2,
    output wire signed [W-1:0] z2
);
    wire sigma_pos = vector ? y[W-1] : ~z[W-1];
    assign x2 = sigma_pos ? x - (y >>> i) : x + (y >>> i);
    assign y2 = sigma_pos ? y + (x >>> i) : y - (x >>> i);
    assign z2 = sigma_pos ? z - ang : z + ang;
endmodule

// Behavioral reference: sigma as a signed multiplier.
module cordic_step_ref #(
    parameter W = 16
) (
    input  wire signed [W-1:0] x,
    input  wire signed [W-1:0] y,
    input  wire signed [W-1:0] z,
    input  wire [4:0]          i,
    input  wire                vector,
    input  wire signed [W-1:0] ang,
    output wire signed [W-1:0] x2,
    output wire signed [W-1:0] y2,
    output wire signed [W-1:0] z2
);
    wire signed [1:0] sigma = vector ? (y < 0 ? 2'sd1 : -2'sd1)
                                     : (z >= 0 ? 2'sd1 : -2'sd1);
    wire signed [W:0] xs = x >>> i;
    wire signed [W:0] ys = y >>> i;
    wire signed [W:0] x2w = x - sigma * ys;
    wire signed [W:0] y2w = y + sigma * xs;
    wire signed [W:0] z2w = z - sigma * ang;
    assign x2 = x2w[W-1:0];
    assign y2 = y2w[W-1:0];
    assign z2 = z2w[W-1:0];
endmodule

module miter_step #(
    parameter W = 16
) (
    input wire signed [W-1:0] x,
    input wire signed [W-1:0] y,
    input wire signed [W-1:0] z,
    input wire [4:0]          i,
    input wire                vector,
    input wire signed [W-1:0] ang
);
    wire signed [W-1:0] tx, ty, tz, rx, ry, rz;
    cordic_step_twin #(.W(W)) twin (.x(x), .y(y), .z(z), .i(i),
        .vector(vector), .ang(ang), .x2(tx), .y2(ty), .z2(tz));
    cordic_step_ref #(.W(W)) ref (.x(x), .y(y), .z(z), .i(i),
        .vector(vector), .ang(ang), .x2(rx), .y2(ry), .z2(rz));
    // Rust contract: i < 24 (and i < W for the reduced
    // width, where the shift reaches the sign fill).
    always @* begin
        if (i < W && i < 24) begin
            assert (tx == rx);
            assert (ty == ry);
            assert (tz == rz);
        end
    end
endmodule

module miter_step16 (
    input wire signed [15:0] x,
    input wire signed [15:0] y,
    input wire signed [15:0] z,
    input wire [4:0]         i,
    input wire               vector,
    input wire signed [15:0] ang
);
    miter_step #(.W(16)) m (.x(x), .y(y), .z(z), .i(i),
        .vector(vector), .ang(ang));
endmodule

module miter_step32 (
    input wire signed [31:0] x,
    input wire signed [31:0] y,
    input wire signed [31:0] z,
    input wire [4:0]         i,
    input wire               vector,
    input wire signed [31:0] ang
);
    miter_step #(.W(32)) m (.x(x), .y(y), .z(z), .i(i),
        .vector(vector), .ang(ang));
endmodule

// Transcription of pure::cordic_gain_comp (shift W-2).
module cordic_gain_twin #(
    parameter W = 16
) (
    input  wire signed [W-1:0] v,
    input  wire signed [W-1:0] inv,
    output wire signed [W-1:0] out
);
    wire signed [2*W-1:0] prod = v * inv;
    assign out = prod >>> (W - 2);
endmodule

// Behavioral reference: sign-magnitude floor division.
module cordic_gain_ref #(
    parameter W = 16
) (
    input  wire signed [W-1:0] v,
    input  wire signed [W-1:0] inv,
    output wire signed [W-1:0] out
);
    wire [W:0] vmag = v[W-1] ? ({1'b0, ~v} + 1'b1) : {1'b0, v};
    wire [2*W:0] prod = vmag * inv[W-3:0];
    // floor(-prod / 2^(W-2)) = -ceil(prod / 2^(W-2)).
    wire [2*W:0] ceil_q = (prod + ((1 << (W - 2)) - 1)) >> (W - 2);
    wire [2*W:0] floor_q = prod >> (W - 2);
    wire signed [2*W:0] res = v[W-1] ? -$signed(ceil_q)
                                      : $signed(floor_q);
    assign out = res[W-1:0];
endmodule

module miter_gain #(
    parameter W = 16
) (
    input wire signed [W-1:0] v,
    input wire signed [W-1:0] inv
);
    wire signed [W-1:0] t, r;
    cordic_gain_twin #(.W(W)) twin (.v(v), .inv(inv), .out(t));
    cordic_gain_ref #(.W(W)) ref (.v(v), .inv(inv), .out(r));
    // Rust contract: inv is a Q(W-2) inverse gain in
    // [0, 2^(W-2)) (0.607... at full width).
    always @* begin
        if (!inv[W-1] && !inv[W-2]) begin
            assert (t == r);
        end
    end
endmodule

module miter_gain8 (
    input wire signed [7:0] v,
    input wire signed [7:0] inv
);
    miter_gain #(.W(8)) m (.v(v), .inv(inv));
endmodule

module miter_gain10 (
    input wire signed [9:0] v,
    input wire signed [9:0] inv
);
    miter_gain #(.W(10)) m (.v(v), .inv(inv));
endmodule

module miter_gain12 (
    input wire signed [11:0] v,
    input wire signed [11:0] inv
);
    miter_gain #(.W(12)) m (.v(v), .inv(inv));
endmodule

module miter_gain16 (
    input wire signed [15:0] v,
    input wire signed [15:0] inv
);
    miter_gain #(.W(16)) m (.v(v), .inv(inv));
endmodule

module miter_gain24 (
    input wire signed [23:0] v,
    input wire signed [23:0] inv
);
    miter_gain #(.W(24)) m (.v(v), .inv(inv));
endmodule

module miter_gain32 (
    input wire signed [31:0] v,
    input wire signed [31:0] inv
);
    miter_gain #(.W(32)) m (.v(v), .inv(inv));
endmodule

`default_nettype wire
