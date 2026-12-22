// Formal miter for ratchet_stdlib::rocket_alu.
//
// Behavioral SV twins of the Rust helpers (src/rocket_alu.rs)
// checked against firtool-elaborated SV of the original
// rocket-chip Scala (ALU.scala / AMOALU.scala verbatim, stub
// Parameters/CoreModule; see run.sh for how to regenerate the
// reference SV). The ALU twin is written from RISC-V op
// semantics + the documented circuit corners (branch-only
// out, unassigned func, config-switch fall-throughs), not from
// the Scala datapath, so the miter cross-checks the datapath
// transcription. The AMO/steering twins follow the documented
// circuit algorithm (carry partition, compare-width select,
// hierarchical lane steering) including misaligned/masked
// corners. All inputs are free: every func/cmd/mask/typ/addr.
//
// Judge: yosys `sat -prove-asserts` per miter top (see run.sh;
// ALU miters are split by func range for SAT tractability).

`default_nettype none

module alu_twin #(
    parameter W = 64
) (
    input  wire            dw64,
    input  wire [4:0]      func,
    input  wire [W-1:0]    in1,
    input  wire [W-1:0]    in2,
    input  wire            use_zbb,
    input  wire            use_zbs,
    input  wire            use_czero,
    output reg  [W-1:0]    out,
    output wire [W-1:0]    adder_out,
    output reg             cmp_out
);
    localparam OW = 32; // word-form operand width
    wire dw32 = ~dw64;
    wire is_sub = func[3];
    assign adder_out = in1 + (is_sub ? ~in2 : in2) + {{(W-1){1'b0}}, is_sub};

    wire slt_s = $signed(in1) < $signed(in2);
    wire slt_u = in1 < in2;
    wire [5:0] shamt_full = in2[5:0] & (dw32 ? 6'd31 : (W - 1));
    wire [6:0] rot_shamt = ((dw32 || W == 32) ? 7'd32 : 7'd64) -
                           {1'b0, shamt_full};
    wire [W-1:0] a_ow = dw32 ? {{(W-OW){1'b0}}, in1[OW-1:0]} : in1;
    wire [W-1:0] a_sext = (dw32 && W == 64) ? {{32{in1[31]}}, in1[31:0]} : in1;

    // Unary group.
    reg [W-1:0] unary;
    integer i;
    reg [6:0] count;
    reg seen;
    always @* begin
        // count: cpop if in2[1], else ctz/clz at operand width
        count = 0;
        seen = 0;
        if (in2[1]) begin
            for (i = 0; i < W; i = i + 1)
                if (a_ow[i]) count = count + 1;
        end else if (in2[0]) begin
            count = (dw32 || W == 32) ? 7'd32 : 7'd64;
            for (i = 0; i < W; i = i + 1)
                if (!seen && a_ow[i]) begin
                    count = i[6:0];
                    seen = 1;
                end
        end else begin
            count = (dw32 || W == 32) ? 7'd32 : 7'd64;
            for (i = 0; i < W; i = i + 1)
                if (!seen && i < (dw32 ? OW : W) &&
                    a_ow[(dw32 ? OW : W) - 1 - i]) begin
                    count = i[6:0];
                    seen = 1;
                end
        end
        unary = {{(W-7){1'b0}}, count};
        if (in2[11:0] == 12'h287) begin
            for (i = 0; i < W/8; i = i + 1)
                unary[i*8 +: 8] = |in1[i*8 +: 8] ? 8'hff : 8'h00;
        end else if (in2[11:0] == (W == 32 ? 12'h698 : 12'h6b8)) begin
            for (i = 0; i < W/8; i = i + 1)
                unary[i*8 +: 8] = in1[(W/8-1-i)*8 +: 8];
        end else if (in2[11:0] == 12'h080) begin
            unary = {{(W-16){1'b0}}, in1[15:0]};
        end else if (in2[11:0] == 12'h604) begin
            unary = {{(W-8){in1[7]}}, in1[7:0]};
        end else if (in2[11:0] == 12'h605) begin
            unary = {{(W-16){in1[15]}}, in1[15:0]};
        end
    end

    reg [W-1:0] out_raw;
    always @* begin
        case (func)
            5'd0, 5'd10: out_raw = adder_out;
            5'd1: out_raw = a_ow << shamt_full;
            5'd5: out_raw = a_ow >> shamt_full;
            5'd11: out_raw = $signed(a_sext) >>> shamt_full;
            5'd4: out_raw = in1 ^ in2;
            5'd6: out_raw = in1 | in2;
            5'd7: out_raw = in1 & in2;
            5'd8: out_raw = (use_czero && in2 != 0) ? in1 : {W{1'b0}};
            5'd9: out_raw = (use_czero && in2 == 0) ? in1 : {W{1'b0}};
            5'd12, 5'd13: out_raw = {{(W-1){1'b0}}, slt_s};
            5'd14, 5'd15: out_raw = {{(W-1){1'b0}}, slt_u};
            5'd16: out_raw = use_zbb ? unary : {W{1'b0}};
            5'd17: out_raw = use_zbb ?
                ((a_ow << shamt_full) | (a_ow >> rot_shamt)) : {W{1'b0}};
            5'd18: out_raw = use_zbb ?
                ((a_ow >> shamt_full) | (a_ow << rot_shamt)) : {W{1'b0}};
            5'd19: out_raw = use_zbs ? {{(W-1){1'b0}}, a_ow[shamt_full]} :
                                       (a_ow >> shamt_full);
            5'd24: out_raw = in1 & ~in2;
            5'd25: out_raw = in1 | ~in2;
            5'd26: out_raw = ~(in1 ^ in2);
            5'd28: out_raw = use_zbb ? (slt_s ? in2 : in1) : {W{1'b0}};
            5'd29: out_raw = use_zbb ? (slt_s ? in1 : in2) : {W{1'b0}};
            5'd30: out_raw = use_zbb ? (slt_u ? in2 : in1) : {W{1'b0}};
            5'd31: out_raw = use_zbb ? (slt_u ? in1 : in2) : {W{1'b0}};
            default: out_raw = {W{1'b0}}; // 2,3 SEQ/SNE; 20-23,27 unassigned
        endcase
        if (W == 64 && dw32 && func != 5'd0 && func != 5'd10)
            out = {{32{out_raw[31]}}, out_raw[31:0]};
        else if (W == 64 && dw32)
            out = {{32{adder_out[31]}}, adder_out[31:0]};
        else
            out = out_raw;

        case (func)
            5'd2: cmp_out = in1 == in2;
            5'd3: cmp_out = in1 != in2;
            5'd12, 5'd28: cmp_out = slt_s;
            5'd13, 5'd29: cmp_out = ~slt_s;
            5'd14, 5'd30: cmp_out = slt_u;
            5'd15, 5'd31: cmp_out = ~slt_u;
            default: cmp_out = func[0] ^
                (func[3] ? (func[1] ? slt_u : slt_s)
                         : ((in1 ^ (is_sub ? ~in2 : in2)) == 0));
        endcase
    end
endmodule

module amo_twin #(
    parameter W = 64
) (
    input  wire [W/8-1:0] mask,
    input  wire [4:0]     cmd,
    input  wire [W-1:0]   lhs,
    input  wire [W-1:0]   rhs,
    output wire [W-1:0]   out,
    output wire [W-1:0]   out_unmasked
);
    wire is_max = cmd == 5'd13 || cmd == 5'd15;
    wire is_min = cmd == 5'd12 || cmd == 5'd14;
    wire logic_and = cmd == 5'd10 || cmd == 5'd11;
    wire logic_xor = cmd == 5'd9 || cmd == 5'd10;
    wire [W-1:0] carry_mask =
        (W == 64 && !mask[3]) ? {{32{1'b1}}, 1'b0, {31{1'b1}}} : {W{1'b1}};
    wire [W-1:0] adder_out = (lhs & carry_mask) + (rhs & carry_mask);
    wire signed_cmp = ~cmd[1];
    wire less32 = (lhs[31] == rhs[31]) ? (lhs[31:0] < rhs[31:0]) :
                  (signed_cmp ? lhs[31] : rhs[31]);
    wire less64 = (W == 64) &&
                  ((lhs[W-1] == rhs[W-1]) ? (lhs < rhs) :
                   (signed_cmp ? lhs[W-1] : rhs[W-1]));
    wire less = (W == 64 && mask[4]) ? less64 : less32;
    wire [W-1:0] minmax = (less ? is_min : is_max) ? lhs : rhs;
    wire [W-1:0] logic_out =
        (logic_and ? (lhs & rhs) : {W{1'b0}}) |
        (logic_xor ? (lhs ^ rhs) : {W{1'b0}});
    assign out_unmasked = cmd == 5'd8 ? adder_out :
                          (logic_and || logic_xor) ? logic_out : minmax;
    reg [W-1:0] wmask;
    integer b;
    always @* begin
        for (b = 0; b < W/8; b = b + 1)
            wmask[b*8 +: 8] = {8{mask[b]}};
    end
    assign out = (wmask & out_unmasked) | (~wmask & lhs);
endmodule

module steering_twin #(
    parameter W = 64
) (
    input  wire [1:0]    typ,
    input  wire [W-1:0]  addr,
    input  wire [W-1:0]  dat,
    input  wire          signed_in,
    input  wire          zero,
    output reg  [W/8-1:0] mask,
    output reg  [W-1:0]  store_data,
    output reg  [W-1:0]  store_word_data,
    output wire          misaligned,
    output reg  [W-1:0]  load_data,
    output reg  [W-1:0]  load_word_data
);
    localparam MAXSIZE = W / 8;
    localparam LOGMAX = (W == 64) ? 3 : 2;
    assign misaligned = |(addr[LOGMAX-1:0] & ((4'd1 << typ) - 4'd1));

    integer i;
    reg [W/8-1:0] m;
    reg [W/8-1:0] upper;
    always @* begin
        m = 1;
        for (i = 0; i < LOGMAX; i = i + 1) begin
            upper = (addr[i] ? m : {MAXSIZE{1'b0}}) |
                    ((typ >= i + 1) ? ((1 << (1 << i)) - 1) : 0);
            m = (upper << (1 << i)) | (addr[i] ? {MAXSIZE{1'b0}} : m);
        end
        mask = m;
        case (typ)
            2'd0: store_data = {(W/8){dat[7:0]}};
            2'd1: store_data = {(W/16){dat[15:0]}};
            2'd2: store_data = {(W/32){dat[31:0]}};
            default: store_data = dat;
        endcase
        store_word_data = (W == 64 && typ == 2'd2) ? {2{dat[31:0]}} : dat;
    end

    // LoadGen hierarchical extraction, literal loop.
    reg [W-1:0] res;
    reg [W-1:0] shifted;
    reg [W-1:0] zeroed;
    integer j;
    integer pos;
    always @* begin
        res = dat;
        for (j = LOGMAX - 1; j >= 0; j = j - 1) begin
            pos = 8 << j;
            shifted = addr[j] ? (res >> pos) : res;
            zeroed = (j == 0 && zero) ? {W{1'b0}} :
                     (shifted & ((64'd1 << pos) - 64'd1));
            if (typ == j[1:0] || (j == 0 && zero))
                res = zeroed | ({{W{1'b0}}} |
                      ((signed_in && zeroed[pos-1]) ?
                       ({W{1'b1}} << pos) : {W{1'b0}}));
            else
                res = zeroed | (res & ({W{1'b1}} << pos));
        end
        load_data = res;
        res = dat;
        for (j = LOGMAX - 1; j >= 2; j = j - 1) begin
            pos = 8 << j;
            shifted = addr[j] ? (res >> pos) : res;
            zeroed = shifted & ((64'd1 << pos) - 64'd1);
            if (typ == j[1:0])
                res = zeroed |
                      ((signed_in && zeroed[pos-1]) ?
                       ({W{1'b1}} << pos) : {W{1'b0}});
            else
                res = zeroed | (res & ({W{1'b1}} << pos));
        end
        load_word_data = res;
    end
endmodule

// ---- miters ----
// Reference modules (from firtool SV): RocketALU, AMOALU,
// Steering64/Steering32, all with clock/reset inputs (unused,
// combinational) tied to 0.

module alu_miter #(
    parameter W = 64,
    parameter USE_ZBB = 1,
    parameter USE_ZBS = 1,
    parameter USE_CZERO = 1,
    parameter FUNC_LO = 0,
    parameter FUNC_HI = 31
) (
    input wire         dw64,
    input wire [4:0]   func,
    input wire [W-1:0] in1,
    input wire [W-1:0] in2
);
    wire [W-1:0] ref_out, ref_adder, twin_out, twin_adder;
    wire ref_cmp, twin_cmp;
    RocketALU ref (
        .clock(1'b0), .reset(1'b0), .io_dw(dw64), .io_fn(func),
        .io_in2(in2), .io_in1(in1), .io_out(ref_out),
        .io_adder_out(ref_adder), .io_cmp_out(ref_cmp));
    alu_twin #(.W(W)) twin (
        .dw64(dw64), .func(func), .in1(in1), .in2(in2),
        .use_zbb(USE_ZBB[0]), .use_zbs(USE_ZBS[0]),
        .use_czero(USE_CZERO[0]), .out(twin_out),
        .adder_out(twin_adder), .cmp_out(twin_cmp));
    always @* begin
        assume(func >= FUNC_LO[4:0] && func <= FUNC_HI[4:0]);
        assert(ref_out == twin_out);
        assert(ref_adder == twin_adder);
        assert(ref_cmp == twin_cmp);
    end
endmodule

module amo_miter #(
    parameter W = 64
) (
    input wire [W/8-1:0] mask,
    input wire [4:0]     cmd,
    input wire [W-1:0]   lhs,
    input wire [W-1:0]   rhs
);
    wire [W-1:0] ref_out, ref_un, twin_out, twin_un;
    AMOALU ref (
        .clock(1'b0), .reset(1'b0), .io_mask(mask), .io_cmd(cmd),
        .io_lhs(lhs), .io_rhs(rhs), .io_out(ref_out),
        .io_out_unmasked(ref_un));
    amo_twin #(.W(W)) twin (
        .mask(mask), .cmd(cmd), .lhs(lhs), .rhs(rhs),
        .out(twin_out), .out_unmasked(twin_un));
    always @* begin
        assert(ref_out == twin_out);
        assert(ref_un == twin_un);
    end
endmodule

module steering64_miter (
    input wire [1:0]  typ,
    input wire [63:0] addr,
    input wire [63:0] dat,
    input wire        signed_in,
    input wire        zero
);
    wire [7:0] ref_mask, twin_mask;
    wire [63:0] ref_sd, ref_swd, ref_ld, ref_lwd;
    wire [63:0] twin_sd, twin_swd, twin_ld, twin_lwd;
    wire ref_mis, twin_mis;
    Steering64 ref (
        .clock(1'b0), .reset(1'b0), .io_typ(typ), .io_addr(addr),
        .io_dat(dat), .io_signed(signed_in), .io_zero(zero),
        .io_mask(ref_mask), .io_store_data(ref_sd),
        .io_store_word_data(ref_swd), .io_misaligned(ref_mis),
        .io_load_data(ref_ld), .io_load_word_data(ref_lwd));
    steering_twin #(.W(64)) twin (
        .typ(typ), .addr(addr), .dat(dat), .signed_in(signed_in),
        .zero(zero), .mask(twin_mask), .store_data(twin_sd),
        .store_word_data(twin_swd), .misaligned(twin_mis),
        .load_data(twin_ld), .load_word_data(twin_lwd));
    always @* begin
        assert(ref_mask == twin_mask);
        assert(ref_sd == twin_sd);
        assert(ref_swd == twin_swd);
        assert(ref_mis == twin_mis);
        assert(ref_ld == twin_ld);
        assert(ref_lwd == twin_lwd);
    end
endmodule

module steering32_miter (
    input wire [1:0]  typ,
    input wire [31:0] addr,
    input wire [31:0] dat,
    input wire        signed_in,
    input wire        zero
);
    wire [3:0] ref_mask, twin_mask;
    wire [31:0] ref_sd, ref_swd, ref_ld, ref_lwd;
    wire [31:0] twin_sd, twin_swd, twin_ld, twin_lwd;
    wire ref_mis, twin_mis;
    Steering32 ref (
        .clock(1'b0), .reset(1'b0), .io_typ(typ), .io_addr(addr),
        .io_dat(dat), .io_signed(signed_in), .io_zero(zero),
        .io_mask(ref_mask), .io_store_data(ref_sd),
        .io_store_word_data(ref_swd), .io_misaligned(ref_mis),
        .io_load_data(ref_ld), .io_load_word_data(ref_lwd));
    steering_twin #(.W(32)) twin (
        .typ(typ), .addr(addr), .dat(dat), .signed_in(signed_in),
        .zero(zero), .mask(twin_mask), .store_data(twin_sd),
        .store_word_data(twin_swd), .misaligned(twin_mis),
        .load_data(twin_ld), .load_word_data(twin_lwd));
    always @* begin
        assert(ref_mask == twin_mask);
        assert(ref_sd == twin_sd);
        assert(ref_swd == twin_swd);
        assert(ref_mis == twin_mis);
        assert(ref_ld == twin_ld);
        assert(ref_lwd == twin_lwd);
    end
endmodule
