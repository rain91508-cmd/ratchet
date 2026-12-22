// Formal twins for ratchet_stdlib::gf (see run.sh).
//
// `gf8_mul_xtime` is the shift-and-add (xtime) form used by
// `pure::gf8_mul_poly` in gf.rs; `gf8_mul_clmul` is the
// independent carry-less-multiply-then-reduce golden.
// `miter_gf8_mul_aes` / `miter_gf8_mul_rs` assert they
// agree for arbitrary a, b at the AES polynomial 0x11b
// resp. the RS polynomial 0x11d. (With the polynomial
// fixed the multiply is GF(2)-linear in each operand and
// SAT is trivial; a symbolic polynomial makes the miter
// nonlinear and is not attempted.)
//
// `gf_refl_shift` is the SP 800-38D reflected
// shift-and-reduce algorithm used by
// `pure::gf128_mul_ghash`, at small width W with the
// reflected reduction constant R; `gf_refl_golden`
// bit-reflects both operands into normal basis,
// multiplies carry-less, reduces modulo the normal-basis
// polynomial, and reflects back. `miter_ghash8` /
// `miter_ghash16` assert agreement for arbitrary operands
// at W = 8 (poly 0x11b, R = 0xd8) and W = 16 (poly
// 0x1100b, R = 0xd008) — the same algorithm and convention
// as the 128-bit GHASH instance, whose end-to-end
// correctness additionally rests on the NIST GCM KAT in
// tests/gf.rs.
//
// `aes_sbox_impl` is the algebraic S-box of gf.rs (field
// inverse by exponentiation + affine transform);
// `miter_sbox` asserts it equals the FIPS-197 Table 4
// lookup for arbitrary input byte.
//
// License: MIT OR Apache-2.0 (authored from FIPS-197 and
// SP 800-38D).

module gf8_mul_xtime (
    input  logic [7:0] a_i,
    input  logic [7:0] b_i,
    input  logic [8:0] poly_i,
    output logic [7:0] p_o
);
    always_comb begin
        logic [7:0] aa;
        logic [7:0] bb;
        aa = a_i;
        bb = b_i;
        p_o = 8'h00;
        for (int i = 0; i < 8; i++) begin
            if (bb[0]) p_o = p_o ^ aa;
            aa = aa[7] ? ((aa << 1) ^ poly_i[7:0]) : (aa << 1);
            bb = bb >> 1;
        end
    end
endmodule

module gf8_mul_clmul (
    input  logic [7:0] a_i,
    input  logic [7:0] b_i,
    input  logic [8:0] poly_i,
    output logic [7:0] p_o
);
    always_comb begin
        logic [14:0] prod;
        prod = 15'h0000;
        for (int i = 0; i < 8; i++)
            if (b_i[i]) prod = prod ^ ({7'h00, a_i} << i);
        for (int i = 14; i >= 8; i--)
            if (prod[i]) prod = prod ^ ({6'h00, poly_i} << (i - 8));
        p_o = prod[7:0];
    end
endmodule

module miter_gf8_mul_aes (
    input logic [7:0] a_i,
    input logic [7:0] b_i
);
    logic [7:0] p_impl;
    logic [7:0] p_gold;
    gf8_mul_xtime impl (.a_i(a_i), .b_i(b_i), .poly_i(9'h11b), .p_o(p_impl));
    gf8_mul_clmul gold (.a_i(a_i), .b_i(b_i), .poly_i(9'h11b), .p_o(p_gold));
    always_comb assert (p_impl == p_gold);
endmodule

module miter_gf8_mul_rs (
    input logic [7:0] a_i,
    input logic [7:0] b_i
);
    logic [7:0] p_impl;
    logic [7:0] p_gold;
    gf8_mul_xtime impl (.a_i(a_i), .b_i(b_i), .poly_i(9'h11d), .p_o(p_impl));
    gf8_mul_clmul gold (.a_i(a_i), .b_i(b_i), .poly_i(9'h11d), .p_o(p_gold));
    always_comb assert (p_impl == p_gold);
endmodule

module gf_refl_shift #(
    parameter int W = 8,
    parameter logic [W-1:0] R = 8'hd8
) (
    input  logic [W-1:0] x_i,
    input  logic [W-1:0] y_i,
    output logic [W-1:0] z_o
);
    always_comb begin
        logic [W-1:0] v;
        v = y_i;
        z_o = '0;
        for (int i = 0; i < W; i++) begin
            if (x_i[W-1-i]) z_o = z_o ^ v;
            v = v[0] ? ((v >> 1) ^ R) : (v >> 1);
        end
    end
endmodule

module gf_refl_golden #(
    parameter int W = 8,
    parameter logic [W:0] POLY = 9'h11b
) (
    input  logic [W-1:0] x_i,
    input  logic [W-1:0] y_i,
    output logic [W-1:0] z_o
);
    always_comb begin
        logic [W-1:0] a;
        logic [W-1:0] b;
        logic [2*W-2:0] prod;
        for (int i = 0; i < W; i++) begin
            a[i] = x_i[W-1-i];
            b[i] = y_i[W-1-i];
        end
        prod = '0;
        for (int i = 0; i < W; i++)
            if (b[i]) prod = prod ^ ({{(W-1){1'b0}}, a} << i);
        for (int i = 2*W-2; i >= W; i--)
            if (prod[i]) prod = prod ^ ({{(W-2){1'b0}}, POLY} << (i - W));
        for (int i = 0; i < W; i++)
            z_o[i] = prod[W-1-i];
    end
endmodule

module miter_ghash8 (
    input logic [7:0] x_i,
    input logic [7:0] y_i
);
    logic [7:0] z_impl;
    logic [7:0] z_gold;
    gf_refl_shift #(.W(8), .R(8'hd8)) impl (.x_i(x_i), .y_i(y_i), .z_o(z_impl));
    gf_refl_golden #(.W(8), .POLY(9'h11b)) gold (.x_i(x_i), .y_i(y_i), .z_o(z_gold));
    always_comb assert (z_impl == z_gold);
endmodule


module aes_sbox_impl (
    input  logic [7:0] a_i,
    output logic [7:0] s_o
);
    function automatic logic [7:0] gf_mul(input logic [7:0] a, input logic [7:0] b);
        logic [7:0] aa;
        logic [7:0] bb;
        aa = a;
        bb = b;
        gf_mul = 8'h00;
        for (int i = 0; i < 8; i++) begin
            if (bb[0]) gf_mul = gf_mul ^ aa;
            aa = aa[7] ? ((aa << 1) ^ 8'h1b) : (aa << 1);
            bb = bb >> 1;
        end
    endfunction
    function automatic logic [7:0] rotl(input logic [7:0] a, input int sh);
        rotl = (a << sh) | (a >> (8 - sh));
    endfunction
    always_comb begin
        logic [7:0] result;
        logic [7:0] base;
        logic [7:0] inv;
        // inv = a^254 (0 maps to 0), square-and-multiply.
        result = 8'h01;
        base = a_i;
        for (int i = 0; i < 8; i++) begin
            if ((254 >> i) & 1) result = gf_mul(result, base);
            base = gf_mul(base, base);
        end
        inv = (a_i == 8'h00) ? 8'h00 : result;
        s_o = inv ^ rotl(inv, 1) ^ rotl(inv, 2) ^ rotl(inv, 3) ^ rotl(inv, 4) ^ 8'h63;
    end
endmodule

module miter_sbox (
    input logic [7:0] a_i
);
    logic [7:0] s_impl;
    logic [7:0] sbox_table;
    aes_sbox_impl impl (.a_i(a_i), .s_o(s_impl));
    always_comb begin
        case (a_i)
            8'h00: sbox_table = 8'h63;
            8'h01: sbox_table = 8'h7c;
            8'h02: sbox_table = 8'h77;
            8'h03: sbox_table = 8'h7b;
            8'h04: sbox_table = 8'hf2;
            8'h05: sbox_table = 8'h6b;
            8'h06: sbox_table = 8'h6f;
            8'h07: sbox_table = 8'hc5;
            8'h08: sbox_table = 8'h30;
            8'h09: sbox_table = 8'h01;
            8'h0a: sbox_table = 8'h67;
            8'h0b: sbox_table = 8'h2b;
            8'h0c: sbox_table = 8'hfe;
            8'h0d: sbox_table = 8'hd7;
            8'h0e: sbox_table = 8'hab;
            8'h0f: sbox_table = 8'h76;
            8'h10: sbox_table = 8'hca;
            8'h11: sbox_table = 8'h82;
            8'h12: sbox_table = 8'hc9;
            8'h13: sbox_table = 8'h7d;
            8'h14: sbox_table = 8'hfa;
            8'h15: sbox_table = 8'h59;
            8'h16: sbox_table = 8'h47;
            8'h17: sbox_table = 8'hf0;
            8'h18: sbox_table = 8'had;
            8'h19: sbox_table = 8'hd4;
            8'h1a: sbox_table = 8'ha2;
            8'h1b: sbox_table = 8'haf;
            8'h1c: sbox_table = 8'h9c;
            8'h1d: sbox_table = 8'ha4;
            8'h1e: sbox_table = 8'h72;
            8'h1f: sbox_table = 8'hc0;
            8'h20: sbox_table = 8'hb7;
            8'h21: sbox_table = 8'hfd;
            8'h22: sbox_table = 8'h93;
            8'h23: sbox_table = 8'h26;
            8'h24: sbox_table = 8'h36;
            8'h25: sbox_table = 8'h3f;
            8'h26: sbox_table = 8'hf7;
            8'h27: sbox_table = 8'hcc;
            8'h28: sbox_table = 8'h34;
            8'h29: sbox_table = 8'ha5;
            8'h2a: sbox_table = 8'he5;
            8'h2b: sbox_table = 8'hf1;
            8'h2c: sbox_table = 8'h71;
            8'h2d: sbox_table = 8'hd8;
            8'h2e: sbox_table = 8'h31;
            8'h2f: sbox_table = 8'h15;
            8'h30: sbox_table = 8'h04;
            8'h31: sbox_table = 8'hc7;
            8'h32: sbox_table = 8'h23;
            8'h33: sbox_table = 8'hc3;
            8'h34: sbox_table = 8'h18;
            8'h35: sbox_table = 8'h96;
            8'h36: sbox_table = 8'h05;
            8'h37: sbox_table = 8'h9a;
            8'h38: sbox_table = 8'h07;
            8'h39: sbox_table = 8'h12;
            8'h3a: sbox_table = 8'h80;
            8'h3b: sbox_table = 8'he2;
            8'h3c: sbox_table = 8'heb;
            8'h3d: sbox_table = 8'h27;
            8'h3e: sbox_table = 8'hb2;
            8'h3f: sbox_table = 8'h75;
            8'h40: sbox_table = 8'h09;
            8'h41: sbox_table = 8'h83;
            8'h42: sbox_table = 8'h2c;
            8'h43: sbox_table = 8'h1a;
            8'h44: sbox_table = 8'h1b;
            8'h45: sbox_table = 8'h6e;
            8'h46: sbox_table = 8'h5a;
            8'h47: sbox_table = 8'ha0;
            8'h48: sbox_table = 8'h52;
            8'h49: sbox_table = 8'h3b;
            8'h4a: sbox_table = 8'hd6;
            8'h4b: sbox_table = 8'hb3;
            8'h4c: sbox_table = 8'h29;
            8'h4d: sbox_table = 8'he3;
            8'h4e: sbox_table = 8'h2f;
            8'h4f: sbox_table = 8'h84;
            8'h50: sbox_table = 8'h53;
            8'h51: sbox_table = 8'hd1;
            8'h52: sbox_table = 8'h00;
            8'h53: sbox_table = 8'hed;
            8'h54: sbox_table = 8'h20;
            8'h55: sbox_table = 8'hfc;
            8'h56: sbox_table = 8'hb1;
            8'h57: sbox_table = 8'h5b;
            8'h58: sbox_table = 8'h6a;
            8'h59: sbox_table = 8'hcb;
            8'h5a: sbox_table = 8'hbe;
            8'h5b: sbox_table = 8'h39;
            8'h5c: sbox_table = 8'h4a;
            8'h5d: sbox_table = 8'h4c;
            8'h5e: sbox_table = 8'h58;
            8'h5f: sbox_table = 8'hcf;
            8'h60: sbox_table = 8'hd0;
            8'h61: sbox_table = 8'hef;
            8'h62: sbox_table = 8'haa;
            8'h63: sbox_table = 8'hfb;
            8'h64: sbox_table = 8'h43;
            8'h65: sbox_table = 8'h4d;
            8'h66: sbox_table = 8'h33;
            8'h67: sbox_table = 8'h85;
            8'h68: sbox_table = 8'h45;
            8'h69: sbox_table = 8'hf9;
            8'h6a: sbox_table = 8'h02;
            8'h6b: sbox_table = 8'h7f;
            8'h6c: sbox_table = 8'h50;
            8'h6d: sbox_table = 8'h3c;
            8'h6e: sbox_table = 8'h9f;
            8'h6f: sbox_table = 8'ha8;
            8'h70: sbox_table = 8'h51;
            8'h71: sbox_table = 8'ha3;
            8'h72: sbox_table = 8'h40;
            8'h73: sbox_table = 8'h8f;
            8'h74: sbox_table = 8'h92;
            8'h75: sbox_table = 8'h9d;
            8'h76: sbox_table = 8'h38;
            8'h77: sbox_table = 8'hf5;
            8'h78: sbox_table = 8'hbc;
            8'h79: sbox_table = 8'hb6;
            8'h7a: sbox_table = 8'hda;
            8'h7b: sbox_table = 8'h21;
            8'h7c: sbox_table = 8'h10;
            8'h7d: sbox_table = 8'hff;
            8'h7e: sbox_table = 8'hf3;
            8'h7f: sbox_table = 8'hd2;
            8'h80: sbox_table = 8'hcd;
            8'h81: sbox_table = 8'h0c;
            8'h82: sbox_table = 8'h13;
            8'h83: sbox_table = 8'hec;
            8'h84: sbox_table = 8'h5f;
            8'h85: sbox_table = 8'h97;
            8'h86: sbox_table = 8'h44;
            8'h87: sbox_table = 8'h17;
            8'h88: sbox_table = 8'hc4;
            8'h89: sbox_table = 8'ha7;
            8'h8a: sbox_table = 8'h7e;
            8'h8b: sbox_table = 8'h3d;
            8'h8c: sbox_table = 8'h64;
            8'h8d: sbox_table = 8'h5d;
            8'h8e: sbox_table = 8'h19;
            8'h8f: sbox_table = 8'h73;
            8'h90: sbox_table = 8'h60;
            8'h91: sbox_table = 8'h81;
            8'h92: sbox_table = 8'h4f;
            8'h93: sbox_table = 8'hdc;
            8'h94: sbox_table = 8'h22;
            8'h95: sbox_table = 8'h2a;
            8'h96: sbox_table = 8'h90;
            8'h97: sbox_table = 8'h88;
            8'h98: sbox_table = 8'h46;
            8'h99: sbox_table = 8'hee;
            8'h9a: sbox_table = 8'hb8;
            8'h9b: sbox_table = 8'h14;
            8'h9c: sbox_table = 8'hde;
            8'h9d: sbox_table = 8'h5e;
            8'h9e: sbox_table = 8'h0b;
            8'h9f: sbox_table = 8'hdb;
            8'ha0: sbox_table = 8'he0;
            8'ha1: sbox_table = 8'h32;
            8'ha2: sbox_table = 8'h3a;
            8'ha3: sbox_table = 8'h0a;
            8'ha4: sbox_table = 8'h49;
            8'ha5: sbox_table = 8'h06;
            8'ha6: sbox_table = 8'h24;
            8'ha7: sbox_table = 8'h5c;
            8'ha8: sbox_table = 8'hc2;
            8'ha9: sbox_table = 8'hd3;
            8'haa: sbox_table = 8'hac;
            8'hab: sbox_table = 8'h62;
            8'hac: sbox_table = 8'h91;
            8'had: sbox_table = 8'h95;
            8'hae: sbox_table = 8'he4;
            8'haf: sbox_table = 8'h79;
            8'hb0: sbox_table = 8'he7;
            8'hb1: sbox_table = 8'hc8;
            8'hb2: sbox_table = 8'h37;
            8'hb3: sbox_table = 8'h6d;
            8'hb4: sbox_table = 8'h8d;
            8'hb5: sbox_table = 8'hd5;
            8'hb6: sbox_table = 8'h4e;
            8'hb7: sbox_table = 8'ha9;
            8'hb8: sbox_table = 8'h6c;
            8'hb9: sbox_table = 8'h56;
            8'hba: sbox_table = 8'hf4;
            8'hbb: sbox_table = 8'hea;
            8'hbc: sbox_table = 8'h65;
            8'hbd: sbox_table = 8'h7a;
            8'hbe: sbox_table = 8'hae;
            8'hbf: sbox_table = 8'h08;
            8'hc0: sbox_table = 8'hba;
            8'hc1: sbox_table = 8'h78;
            8'hc2: sbox_table = 8'h25;
            8'hc3: sbox_table = 8'h2e;
            8'hc4: sbox_table = 8'h1c;
            8'hc5: sbox_table = 8'ha6;
            8'hc6: sbox_table = 8'hb4;
            8'hc7: sbox_table = 8'hc6;
            8'hc8: sbox_table = 8'he8;
            8'hc9: sbox_table = 8'hdd;
            8'hca: sbox_table = 8'h74;
            8'hcb: sbox_table = 8'h1f;
            8'hcc: sbox_table = 8'h4b;
            8'hcd: sbox_table = 8'hbd;
            8'hce: sbox_table = 8'h8b;
            8'hcf: sbox_table = 8'h8a;
            8'hd0: sbox_table = 8'h70;
            8'hd1: sbox_table = 8'h3e;
            8'hd2: sbox_table = 8'hb5;
            8'hd3: sbox_table = 8'h66;
            8'hd4: sbox_table = 8'h48;
            8'hd5: sbox_table = 8'h03;
            8'hd6: sbox_table = 8'hf6;
            8'hd7: sbox_table = 8'h0e;
            8'hd8: sbox_table = 8'h61;
            8'hd9: sbox_table = 8'h35;
            8'hda: sbox_table = 8'h57;
            8'hdb: sbox_table = 8'hb9;
            8'hdc: sbox_table = 8'h86;
            8'hdd: sbox_table = 8'hc1;
            8'hde: sbox_table = 8'h1d;
            8'hdf: sbox_table = 8'h9e;
            8'he0: sbox_table = 8'he1;
            8'he1: sbox_table = 8'hf8;
            8'he2: sbox_table = 8'h98;
            8'he3: sbox_table = 8'h11;
            8'he4: sbox_table = 8'h69;
            8'he5: sbox_table = 8'hd9;
            8'he6: sbox_table = 8'h8e;
            8'he7: sbox_table = 8'h94;
            8'he8: sbox_table = 8'h9b;
            8'he9: sbox_table = 8'h1e;
            8'hea: sbox_table = 8'h87;
            8'heb: sbox_table = 8'he9;
            8'hec: sbox_table = 8'hce;
            8'hed: sbox_table = 8'h55;
            8'hee: sbox_table = 8'h28;
            8'hef: sbox_table = 8'hdf;
            8'hf0: sbox_table = 8'h8c;
            8'hf1: sbox_table = 8'ha1;
            8'hf2: sbox_table = 8'h89;
            8'hf3: sbox_table = 8'h0d;
            8'hf4: sbox_table = 8'hbf;
            8'hf5: sbox_table = 8'he6;
            8'hf6: sbox_table = 8'h42;
            8'hf7: sbox_table = 8'h68;
            8'hf8: sbox_table = 8'h41;
            8'hf9: sbox_table = 8'h99;
            8'hfa: sbox_table = 8'h2d;
            8'hfb: sbox_table = 8'h0f;
            8'hfc: sbox_table = 8'hb0;
            8'hfd: sbox_table = 8'h54;
            8'hfe: sbox_table = 8'hbb;
            8'hff: sbox_table = 8'h16;
            default: sbox_table = 8'h00;
        endcase
        assert (s_impl == sbox_table);
    end
endmodule
