// Two input time slots, eight correlation lags, sixteen ordered pairs per lag.
module photon_frames (
    input wire clk, rst, in_valid, cut, v0, v1,
    input wire [3:0] m0, m1,
    input wire [15:0] next_pairs,
    input wire [7:0] next_lags,
    input wire out_ready,
    output wire in_ready, out_valid,
    output wire [31:0] out_word
);
    reg [2175:0] a_q, b_q, c_q;
    reg [1:0] wr_q, rd_q, count_q;
    reg [7:0] pos_q;
    reg [15:0] crc_q;
    reg [11:0] epoch_q;
    reg [15:0] ticks_q, pairs_q;
    reg [7:0] lags_q;
    reg [31:0] hist_q;
    reg [27:0] meta0_q, meta1_q, meta2_q;

    wire flush = rst || wr_q == 2'd3 || rd_q == 2'd3 ||
                 count_q == 2'd3 || pos_q > 8'd129;
    wire take, seal, pop;
    wire [1:0] nwr, nrd, ncount;
    wire [7:0] npos;
    ph_ring ring_ctrl(
        .rst(rst), .valid(in_valid), .cut(cut), .ready(out_ready), .wr(wr_q),
        .rd(rd_q), .count(count_q), .pos(pos_q), .in_ready(in_ready),
        .out_valid(out_valid), .take(take), .seal(seal), .pop(pop),
        .nwr(nwr), .nrd(nrd), .ncount(ncount), .npos(npos)
    );

    wire [31:0] past1, updated;
    ph_history history_path(.history(hist_q), .v0(v0), .v1(v1), .m0(m0), .m1(m1),
                            .past1(past1), .updated(updated));

    wire [2175:0] da, db, dc;
    genvar lag;
    generate for (lag = 0; lag < 8; lag = lag + 1) begin : lag_tile
        ph_tile tile(
            .a(a_q[272*lag +: 272]), .b(b_q[272*lag +: 272]), .c(c_q[272*lag +: 272]),
            .wr(wr_q), .next_wr(nwr), .take(take), .seal(seal), .v0(v0), .v1(v1),
            .m0(m0), .m1(m1), .p0(hist_q[4*lag +: 4]), .p1(past1[4*lag +: 4]),
            .pairs(pairs_q), .lag_en(lags_q[lag]),
            .na(da[272*lag +: 272]), .nb(db[272*lag +: 272]), .nc(dc[272*lag +: 272])
        );
    end endgenerate

    // Select a histogram word by successive address bits using fixed slices.
    function [16:0] pick_bin;
        input [2175:0] plane;
        input [6:0] index;
        reg [1087:0] h64;
        reg [543:0] h32;
        reg [271:0] h16;
        reg [135:0] h8;
        reg [67:0] h4;
        reg [33:0] h2;
        begin
            h64 = index[6] ? plane[2175:1088] : plane[1087:0];
            h32 = index[5] ? h64[1087:544] : h64[543:0];
            h16 = index[4] ? h32[543:272] : h32[271:0];
            h8  = index[3] ? h16[271:136] : h16[135:0];
            h4  = index[2] ? h8[135:68] : h8[67:0];
            h2  = index[1] ? h4[67:34] : h4[33:0];
            pick_bin = index[0] ? h2[33:17] : h2[16:0];
        end
    endfunction

    wire [2175:0] reader_plane = rd_q == 2'd1 ? b_q : rd_q == 2'd2 ? c_q : a_q;
    wire [27:0] reader_meta = rd_q == 2'd1 ? meta1_q : rd_q == 2'd2 ? meta2_q : meta0_q;
    wire [6:0] reader_index = pos_q[6:0] - 7'd1;
    wire [16:0] reader_bin = pick_bin(reader_plane, reader_index);
    wire [31:0] word;
    wire [15:0] updated_crc;
    ph_format formatter(.pos(pos_q), .meta(reader_meta), .bin(reader_bin), .crc(crc_q), .word(word));
    ph_crc crc_path(.crc(crc_q), .data(word), .updated_crc(updated_crc));
    assign out_word = out_valid ? word : 32'd0;

    wire [16:0] tick_sum = {1'b0,ticks_q} + {16'd0,v0} + {16'd0,v1};
    wire [15:0] ticks_after = tick_sum[16] ? 16'hffff : tick_sum[15:0];
    wire [27:0] closing_meta = {epoch_q,ticks_after};

    always @(posedge clk) begin
        // The ring outputs already include synchronous recovery and reset.
        wr_q <= nwr;
        rd_q <= nrd;
        count_q <= ncount;
        pos_q <= npos;
        a_q <= flush ? 2176'd0 : da;
        b_q <= flush ? 2176'd0 : db;
        c_q <= flush ? 2176'd0 : dc;
        hist_q <= flush ? 32'd0 : seal ? 32'd0 : take ? updated : hist_q;
        ticks_q <= flush ? 16'd0 : seal ? 16'd0 : take ? ticks_after : ticks_q;
        epoch_q <= flush ? 12'd0 : seal ? epoch_q + 12'd1 : epoch_q;
        pairs_q <= flush ? 16'hffff : seal ? next_pairs : pairs_q;
        lags_q <= flush ? 8'hff : seal ? next_lags : lags_q;
        meta0_q <= flush ? 28'd0 : (seal && wr_q == 2'd0) ? closing_meta : meta0_q;
        meta1_q <= flush ? 28'd0 : (seal && wr_q == 2'd1) ? closing_meta : meta1_q;
        meta2_q <= flush ? 28'd0 : (seal && wr_q == 2'd2) ? closing_meta : meta2_q;
        crc_q <= flush ? 16'hffff : pop ? 16'hffff :
                 (out_valid && out_ready) ? updated_crc : crc_q;
    end
endmodule
