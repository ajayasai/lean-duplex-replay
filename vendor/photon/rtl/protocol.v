// Control of three physical banks: two may contain sealed frames.
module ph_ring (
    input wire rst, valid, cut, ready,
    input wire [1:0] wr, rd, count,
    input wire [7:0] pos,
    output wire in_ready, out_valid, take, seal, pop,
    output wire [1:0] nwr, nrd, ncount,
    output wire [7:0] npos
);
    wire bad = rst || wr == 2'd3 || rd == 2'd3 ||
               count == 2'd3 || pos > 8'd129;
    assign out_valid = !bad && count != 2'd0;
    wire send_word = out_valid && ready;
    assign pop = send_word && pos == 8'd129;
    assign in_ready = !bad && (!cut || count != 2'd2 || pop);
    assign take = valid && in_ready;
    assign seal = take && cut;

    wire [1:0] after_wr = wr == 2'd2 ? 2'd0 : wr + 2'd1;
    wire [1:0] after_rd = rd == 2'd2 ? 2'd0 : rd + 2'd1;
    assign nwr = bad ? 2'd0 : seal ? after_wr : wr;
    assign nrd = bad ? 2'd0 : pop ? after_rd : rd;
    assign ncount = bad ? 2'd0 :
                    (seal && !pop) ? count + 2'd1 :
                    (pop && !seal) ? count - 2'd1 : count;
    assign npos = bad || !out_valid || pop ? 8'd0 :
                  send_word ? pos + 8'd1 : pos;
endmodule

// Frame words consist of one header, 128 counters, then a CRC trailer.
module ph_format (
    input wire [7:0] pos,
    input wire [27:0] meta,
    input wire [16:0] bin,
    input wire [15:0] crc,
    output wire [31:0] word
);
    wire [7:0] bin_number = pos - 8'd1;
    assign word = pos == 8'd0 ? {4'b0100, meta} :
                  pos < 8'd129 ? {8'h80, bin_number[6:0], bin} :
                  pos == 8'd129 ? {16'hc000, crc} : 32'd0;
endmodule
