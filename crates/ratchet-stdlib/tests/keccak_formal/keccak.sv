// Formal twin for ratchet_stdlib::keccak (see run.sh).
//
// `keccak_round_loop` is one Keccak-f[1600] round written
// in index-loop form directly from the FIPS 202 step
// definitions (theta column parity, rho offsets from the
// spec table indexed [x][y], pi (x,y)->(y,2x+3y mod 5),
// chi per row, iota with an arbitrary round constant).
// `keccak_round_unrolled` is the fully unrolled form used
// by `pure::keccak_round` in keccak.rs (same c/d/a/b
// naming, generated from the same rho/pi tables).
// `miter_round` asserts the two agree for an arbitrary
// 1600-bit state and arbitrary round constant, which
// covers all 24 round indices. This proves the unrolling
// and table transcription consistent with the index-form
// spec; end-to-end sponge correctness rests on the
// hashlib KATs in tests/keccak.rs.
//
// License: MIT OR Apache-2.0 (authored from FIPS 202).

module keccak_round_loop (
    input  logic [1599:0] state_i,
    input  logic [63:0]   rc_i,
    output logic [1599:0] state_o
);
    // lane[x][y] = state_i[64*(x+5*y) +: 64]; packed
    // arrays indexed by lane number x+5*y (yosys subset).
    logic [24:0][63:0] a;
    logic [4:0][63:0]  c;
    logic [4:0][63:0]  d;
    logic [24:0][63:0] b;
    // FIPS 202 rho offsets r[x][y], rows x = 0..4.
    function automatic int rho(input int x, input int y);
        case (x)
            0: rho = (y == 0) ? 0  : (y == 1) ? 36 : (y == 2) ? 3  : (y == 3) ? 41 : 18;
            1: rho = (y == 0) ? 1  : (y == 1) ? 44 : (y == 2) ? 10 : (y == 3) ? 45 : 2;
            2: rho = (y == 0) ? 62 : (y == 1) ? 6  : (y == 2) ? 43 : (y == 3) ? 15 : 61;
            3: rho = (y == 0) ? 28 : (y == 1) ? 55 : (y == 2) ? 25 : (y == 3) ? 21 : 56;
            default: rho = (y == 0) ? 27 : (y == 1) ? 20 : (y == 2) ? 39 : (y == 3) ? 8 : 14;
        endcase
    endfunction
    always_comb begin
        for (int x = 0; x < 5; x++)
            for (int y = 0; y < 5; y++)
                a[x + 5*y] = state_i[64*(x + 5*y) +: 64];
        for (int x = 0; x < 5; x++)
            c[x] = a[x] ^ a[x+5] ^ a[x+10] ^ a[x+15] ^ a[x+20];
        for (int x = 0; x < 5; x++)
            d[x] = c[(x + 4) % 5] ^ {c[(x + 1) % 5][62:0], c[(x + 1) % 5][63]};
        for (int x = 0; x < 5; x++)
            for (int y = 0; y < 5; y++)
                a[x + 5*y] = a[x + 5*y] ^ d[x];
        for (int x = 0; x < 5; x++)
            for (int y = 0; y < 5; y++)
                b[y + 5*((2*x + 3*y) % 5)] =
                    (a[x + 5*y] << rho(x, y)) | (a[x + 5*y] >> (64 - rho(x, y)));
        for (int x = 0; x < 5; x++)
            for (int y = 0; y < 5; y++)
                state_o[64*(x + 5*y) +: 64] =
                    b[x + 5*y] ^ (~b[(x + 1) % 5 + 5*y] & b[(x + 2) % 5 + 5*y]);
        state_o[63:0] = state_o[63:0] ^ rc_i;
    end
endmodule

module keccak_round_unrolled (
    input  logic [1599:0] state_i,
    input  logic [63:0]   rc_i,
    output logic [1599:0] state_o
);
    logic [63:0] c0, c1, c2, c3, c4;
    logic [63:0] d0, d1, d2, d3, d4;
    logic [63:0] a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24;
    logic [63:0] b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24;
    always_comb begin
        c0 = state_i[64*0 +: 64] ^ state_i[64*5 +: 64] ^ state_i[64*10 +: 64] ^ state_i[64*15 +: 64] ^ state_i[64*20 +: 64];
        c1 = state_i[64*1 +: 64] ^ state_i[64*6 +: 64] ^ state_i[64*11 +: 64] ^ state_i[64*16 +: 64] ^ state_i[64*21 +: 64];
        c2 = state_i[64*2 +: 64] ^ state_i[64*7 +: 64] ^ state_i[64*12 +: 64] ^ state_i[64*17 +: 64] ^ state_i[64*22 +: 64];
        c3 = state_i[64*3 +: 64] ^ state_i[64*8 +: 64] ^ state_i[64*13 +: 64] ^ state_i[64*18 +: 64] ^ state_i[64*23 +: 64];
        c4 = state_i[64*4 +: 64] ^ state_i[64*9 +: 64] ^ state_i[64*14 +: 64] ^ state_i[64*19 +: 64] ^ state_i[64*24 +: 64];
        d0 = c4 ^ {c1[62:0], c1[63]};
        d1 = c0 ^ {c2[62:0], c2[63]};
        d2 = c1 ^ {c3[62:0], c3[63]};
        d3 = c2 ^ {c4[62:0], c4[63]};
        d4 = c3 ^ {c0[62:0], c0[63]};
        a0 = state_i[64*0 +: 64] ^ d0;
        a1 = state_i[64*1 +: 64] ^ d1;
        a2 = state_i[64*2 +: 64] ^ d2;
        a3 = state_i[64*3 +: 64] ^ d3;
        a4 = state_i[64*4 +: 64] ^ d4;
        a5 = state_i[64*5 +: 64] ^ d0;
        a6 = state_i[64*6 +: 64] ^ d1;
        a7 = state_i[64*7 +: 64] ^ d2;
        a8 = state_i[64*8 +: 64] ^ d3;
        a9 = state_i[64*9 +: 64] ^ d4;
        a10 = state_i[64*10 +: 64] ^ d0;
        a11 = state_i[64*11 +: 64] ^ d1;
        a12 = state_i[64*12 +: 64] ^ d2;
        a13 = state_i[64*13 +: 64] ^ d3;
        a14 = state_i[64*14 +: 64] ^ d4;
        a15 = state_i[64*15 +: 64] ^ d0;
        a16 = state_i[64*16 +: 64] ^ d1;
        a17 = state_i[64*17 +: 64] ^ d2;
        a18 = state_i[64*18 +: 64] ^ d3;
        a19 = state_i[64*19 +: 64] ^ d4;
        a20 = state_i[64*20 +: 64] ^ d0;
        a21 = state_i[64*21 +: 64] ^ d1;
        a22 = state_i[64*22 +: 64] ^ d2;
        a23 = state_i[64*23 +: 64] ^ d3;
        a24 = state_i[64*24 +: 64] ^ d4;
        b0 = a0;
        b10 = (a1 << 1) | (a1 >> 63);
        b20 = (a2 << 62) | (a2 >> 2);
        b5 = (a3 << 28) | (a3 >> 36);
        b15 = (a4 << 27) | (a4 >> 37);
        b16 = (a5 << 36) | (a5 >> 28);
        b1 = (a6 << 44) | (a6 >> 20);
        b11 = (a7 << 6) | (a7 >> 58);
        b21 = (a8 << 55) | (a8 >> 9);
        b6 = (a9 << 20) | (a9 >> 44);
        b7 = (a10 << 3) | (a10 >> 61);
        b17 = (a11 << 10) | (a11 >> 54);
        b2 = (a12 << 43) | (a12 >> 21);
        b12 = (a13 << 25) | (a13 >> 39);
        b22 = (a14 << 39) | (a14 >> 25);
        b23 = (a15 << 41) | (a15 >> 23);
        b8 = (a16 << 45) | (a16 >> 19);
        b18 = (a17 << 15) | (a17 >> 49);
        b3 = (a18 << 21) | (a18 >> 43);
        b13 = (a19 << 8) | (a19 >> 56);
        b14 = (a20 << 18) | (a20 >> 46);
        b24 = (a21 << 2) | (a21 >> 62);
        b9 = (a22 << 61) | (a22 >> 3);
        b19 = (a23 << 56) | (a23 >> 8);
        b4 = (a24 << 14) | (a24 >> 50);
        state_o[64*0 +: 64] = b0 ^ (~b1 & b2) ^ rc_i;
        state_o[64*1 +: 64] = b1 ^ (~b2 & b3);
        state_o[64*2 +: 64] = b2 ^ (~b3 & b4);
        state_o[64*3 +: 64] = b3 ^ (~b4 & b0);
        state_o[64*4 +: 64] = b4 ^ (~b0 & b1);
        state_o[64*5 +: 64] = b5 ^ (~b6 & b7);
        state_o[64*6 +: 64] = b6 ^ (~b7 & b8);
        state_o[64*7 +: 64] = b7 ^ (~b8 & b9);
        state_o[64*8 +: 64] = b8 ^ (~b9 & b5);
        state_o[64*9 +: 64] = b9 ^ (~b5 & b6);
        state_o[64*10 +: 64] = b10 ^ (~b11 & b12);
        state_o[64*11 +: 64] = b11 ^ (~b12 & b13);
        state_o[64*12 +: 64] = b12 ^ (~b13 & b14);
        state_o[64*13 +: 64] = b13 ^ (~b14 & b10);
        state_o[64*14 +: 64] = b14 ^ (~b10 & b11);
        state_o[64*15 +: 64] = b15 ^ (~b16 & b17);
        state_o[64*16 +: 64] = b16 ^ (~b17 & b18);
        state_o[64*17 +: 64] = b17 ^ (~b18 & b19);
        state_o[64*18 +: 64] = b18 ^ (~b19 & b15);
        state_o[64*19 +: 64] = b19 ^ (~b15 & b16);
        state_o[64*20 +: 64] = b20 ^ (~b21 & b22);
        state_o[64*21 +: 64] = b21 ^ (~b22 & b23);
        state_o[64*22 +: 64] = b22 ^ (~b23 & b24);
        state_o[64*23 +: 64] = b23 ^ (~b24 & b20);
        state_o[64*24 +: 64] = b24 ^ (~b20 & b21);
    end
endmodule

module miter_round (
    input logic [1599:0] state_i,
    input logic [63:0]   rc_i
);
    logic [1599:0] out_loop, out_unrolled;
    keccak_round_loop     u_loop     (.state_i(state_i), .rc_i(rc_i), .state_o(out_loop));
    keccak_round_unrolled u_unrolled (.state_i(state_i), .rc_i(rc_i), .state_o(out_unrolled));
    always_comb assert (out_loop == out_unrolled);
endmodule
