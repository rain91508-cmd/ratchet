// Formal miter for ratchet_stdlib::ram synchronous blocks.
//
// Behavioral SV twins of SyncRam1rwCL / Ram2rwCL semantics
// (W=8, DEPTH=4, LANES=2 nibble enables, LATENCY=1,
// Rdw::Old, Ww::HighWins) checked against the unmodified
// originals: OpenTitan prim_ram_1p and PULP tc_sram
// (NumPorts=1 and 2, Latency=1, ByteWidth=4, SimInit="zeros").
// Originals are read from a checkout by run.sh, not vendored.
//
// Contents are equalized by a forced write-all prefix (first 4
// cycles), so init/X differences are out of scope. tc_sram
// rdata is compared only on response-valid cycles (its idle
// re-read quirk is deliberately not replicated; see src/ram.rs).
// prim_ram_1p rdata is compared on every cycle once a first
// response has been seen (hold behavior included).
//
// Judge: yosys `sat -seq 20 -prove-asserts` (bounded sequential
// proof over free inputs; the prefix leaves 15 free cycles,
// covering RDW/WW collisions, mask merges, back-to-back reads).

`default_nettype none

module ram1rw_twin (
    input  wire       clk,
    input  wire       req,
    input  wire       we,
    input  wire [1:0] addr,
    input  wire [7:0] wdata,
    input  wire [1:0] be,
    output wire       rvalid,
    output wire [7:0] rdata
);
    logic [7:0] mem [4];
    logic [7:0] hold_q;
    logic       rvalid_q;

    always_ff @(posedge clk) begin
        rvalid_q <= req && !we;
        if (req && we) begin
            mem[addr] <= {be[1] ? wdata[7:4] : mem[addr][7:4],
                          be[0] ? wdata[3:0] : mem[addr][3:0]};
        end
        if (req && !we) begin
            hold_q <= mem[addr];
        end
    end

    assign rvalid = rvalid_q;
    assign rdata  = hold_q;
endmodule

module ram2rw_twin (
    input  wire       clk,
    input  wire       req0,
    input  wire       we0,
    input  wire [1:0] addr0,
    input  wire [7:0] wdata0,
    input  wire [1:0] be0,
    input  wire       req1,
    input  wire       we1,
    input  wire [1:0] addr1,
    input  wire [7:0] wdata1,
    input  wire [1:0] be1,
    output wire       rvalid0,
    output wire [7:0] rdata0,
    output wire       rvalid1,
    output wire [7:0] rdata1
);
    logic [7:0] mem [4];
    logic [7:0] hold0_q, hold1_q;
    logic       rvalid0_q, rvalid1_q;

    always_ff @(posedge clk) begin
        rvalid0_q <= req0 && !we0;
        rvalid1_q <= req1 && !we1;
        // Read samples first (Rdw::Old), then writes apply
        // port0 before port1 (Ww::HighWins per lane).
        if (req0 && !we0) hold0_q <= mem[addr0];
        if (req1 && !we1) hold1_q <= mem[addr1];
        if (req0 && we0) begin
            mem[addr0] = {be0[1] ? wdata0[7:4] : mem[addr0][7:4],
                          be0[0] ? wdata0[3:0] : mem[addr0][3:0]};
        end
        if (req1 && we1) begin
            mem[addr1] = {be1[1] ? wdata1[7:4] : mem[addr1][7:4],
                          be1[0] ? wdata1[3:0] : mem[addr1][3:0]};
        end
    end

    assign rvalid0 = rvalid0_q;
    assign rdata0  = hold0_q;
    assign rvalid1 = rvalid1_q;
    assign rdata1  = hold1_q;
endmodule

module miter1rw (
    input wire       clk,
    input wire       req,
    input wire       we,
    input wire [1:0] addr,
    input wire [7:0] wdata,
    input wire [1:0] be
);
    logic [2:0] phase;
    initial phase = 0;
    always_ff @(posedge clk) begin
        if (phase < 5) phase <= phase + 1;
    end
    wire init_phase = phase < 4;
    wire       req_i   = init_phase ? 1'b1 : req;
    wire       we_i    = init_phase ? 1'b1 : we;
    wire [1:0] addr_i  = init_phase ? phase[1:0] : addr;
    wire [7:0] wdata_i = init_phase ? {phase, phase, 2'b01} : wdata;
    wire [1:0] be_i    = init_phase ? 2'b11 : be;

    wire       twin_rvalid;
    wire [7:0] twin_rdata;
    ram1rw_twin twin (
        .clk(clk), .req(req_i), .we(we_i), .addr(addr_i),
        .wdata(wdata_i), .be(be_i),
        .rvalid(twin_rvalid), .rdata(twin_rdata)
    );

    wire [7:0] prim_rdata;
    prim_ram_1p #(
        .Width(8), .Depth(4), .DataBitsPerMask(4)
    ) prim (
        .clk_i(clk), .rst_ni(1'b1),
        .req_i(req_i), .write_i(we_i), .addr_i(addr_i),
        .wdata_i(wdata_i),
        .wmask_i({{4{be_i[1]}}, {4{be_i[0]}}}),
        .rdata_o(prim_rdata),
        .cfg_i('0), .cfg_o()
    );

    wire [7:0] tc_rdata;
    tc_sram #(
        .NumWords(4), .DataWidth(8), .ByteWidth(4),
        .NumPorts(1), .Latency(1), .SimInit("zeros")
    ) tc (
        .clk_i(clk), .rst_ni(1'b1),
        .req_i(req_i), .we_i(we_i), .addr_i(addr_i),
        .wdata_i(wdata_i), .be_i(be_i),
        .rdata_o(tc_rdata)
    );

    logic seen_resp;
    initial seen_resp = 0;
    always_ff @(posedge clk) begin
        if (twin_rvalid) seen_resp <= 1;
    end

    always @(posedge clk) begin
        if (phase >= 5) begin
            if (twin_rvalid) begin
                assert (twin_rdata == tc_rdata);
                assert (twin_rdata == prim_rdata);
            end
            if (seen_resp) begin
                assert (twin_rdata == prim_rdata);
            end
        end
    end
endmodule

module miter2rw (
    input wire       clk,
    input wire       req0,
    input wire       we0,
    input wire [1:0] addr0,
    input wire [7:0] wdata0,
    input wire [1:0] be0,
    input wire       req1,
    input wire       we1,
    input wire [1:0] addr1,
    input wire [7:0] wdata1,
    input wire [1:0] be1
);
    logic [2:0] phase;
    initial phase = 0;
    always_ff @(posedge clk) begin
        if (phase < 5) phase <= phase + 1;
    end
    wire init_phase = phase < 4;
    wire       req0_i   = init_phase ? 1'b1 : req0;
    wire       we0_i    = init_phase ? 1'b1 : we0;
    wire [1:0] addr0_i  = init_phase ? phase[1:0] : addr0;
    wire [7:0] wdata0_i = init_phase ? {phase, phase, 2'b01} : wdata0;
    wire [1:0] be0_i    = init_phase ? 2'b11 : be0;
    wire       req1_i   = init_phase ? 1'b0 : req1;

    wire       twin_rvalid0, twin_rvalid1;
    wire [7:0] twin_rdata0, twin_rdata1;
    ram2rw_twin twin (
        .clk(clk),
        .req0(req0_i), .we0(we0_i), .addr0(addr0_i),
        .wdata0(wdata0_i), .be0(be0_i),
        .req1(req1_i), .we1(we1), .addr1(addr1),
        .wdata1(wdata1), .be1(be1),
        .rvalid0(twin_rvalid0), .rdata0(twin_rdata0),
        .rvalid1(twin_rvalid1), .rdata1(twin_rdata1)
    );

    wire [15:0] tc_rdata;
    tc_sram #(
        .NumWords(4), .DataWidth(8), .ByteWidth(4),
        .NumPorts(2), .Latency(1), .SimInit("zeros")
    ) tc (
        .clk_i(clk), .rst_ni(1'b1),
        .req_i({req1_i, req0_i}), .we_i({we1, we0_i}),
        .addr_i({addr1, addr0_i}),
        .wdata_i({wdata1, wdata0_i}), .be_i({be1, be0_i}),
        .rdata_o(tc_rdata)
    );

    always @(posedge clk) begin
        if (phase >= 5) begin
            if (twin_rvalid0) assert (twin_rdata0 == tc_rdata[7:0]);
            if (twin_rvalid1) assert (twin_rdata1 == tc_rdata[15:8]);
        end
    end
endmodule

`default_nettype wire
