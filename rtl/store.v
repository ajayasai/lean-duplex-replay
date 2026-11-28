// The two read ports observe the pre-edge image. Word zero occupies the low 64 bits.
module dr_span2 (
    input wire [127:0] old,
    input wire [63:0] data,
    input wire rst, we,
    input wire idx, i0, i1,
    output wire [127:0] nxt,
    output wire [63:0] v0, v1
);
    genvar j;
    generate for (j = 0; j < 2; j = j + 1) begin : words
        assign nxt[64*j +: 64] = rst ? 64'd0 :
            (we && idx == j[0:0]) ? data : old[64*j +: 64];
    end endgenerate

    function [63:0] read_word;
        input [127:0] image;
        input [0:0] address;
        begin
            read_word = address == 1'd0 ? image[0 +: 64] :
                        image[64 +: 64];
        end
    endfunction
    assign v0 = read_word(old, i0);
    assign v1 = read_word(old, i1);
endmodule

module dr_span8 (
    input wire [511:0] old,
    input wire [63:0] data,
    input wire rst, we,
    input wire [2:0] idx, i0, i1,
    output wire [511:0] nxt,
    output wire [63:0] v0, v1
);
    genvar j;
    generate for (j = 0; j < 8; j = j + 1) begin : words
        assign nxt[64*j +: 64] = rst ? 64'd0 :
            (we && idx == j[2:0]) ? data : old[64*j +: 64];
    end endgenerate

    function [63:0] read_word;
        input [511:0] image;
        input [2:0] address;
        begin
            read_word = address == 3'd0 ? image[0 +: 64] :
                        address == 3'd1 ? image[64 +: 64] :
                        address == 3'd2 ? image[128 +: 64] :
                        address == 3'd3 ? image[192 +: 64] :
                        address == 3'd4 ? image[256 +: 64] :
                        address == 3'd5 ? image[320 +: 64] :
                        address == 3'd6 ? image[384 +: 64] :
                        image[448 +: 64];
        end
    endfunction
    assign v0 = read_word(old, i0);
    assign v1 = read_word(old, i1);
endmodule

module dr_span16 (
    input wire [1023:0] old,
    input wire [63:0] data,
    input wire rst, we,
    input wire [3:0] idx, i0, i1,
    output wire [1023:0] nxt,
    output wire [63:0] v0, v1
);
    wire [63:0] low0, low1, high0, high1;
    dr_span8 lower(old[511:0], data, rst, we & ~idx[3],
        idx[2:0], i0[2:0], i1[2:0], nxt[511:0], low0, low1);
    dr_span8 upper(old[1023:512], data, rst, we & idx[3],
        idx[2:0], i0[2:0], i1[2:0], nxt[1023:512], high0, high1);
    assign v0 = i0[3] ? high0 : low0;
    assign v1 = i1[3] ? high1 : low1;
endmodule

module dr_span32 (
    input wire [2047:0] old,
    input wire [63:0] data,
    input wire rst, we,
    input wire [4:0] idx, i0, i1,
    output wire [2047:0] nxt,
    output wire [63:0] v0, v1
);
    wire [63:0] low0, low1, high0, high1;
    dr_span16 lower(old[1023:0], data, rst, we & ~idx[4],
        idx[3:0], i0[3:0], i1[3:0], nxt[1023:0], low0, low1);
    dr_span16 upper(old[2047:1024], data, rst, we & idx[4],
        idx[3:0], i0[3:0], i1[3:0], nxt[2047:1024], high0, high1);
    assign v0 = i0[4] ? high0 : low0;
    assign v1 = i1[4] ? high1 : low1;
endmodule

module dr_span64 (
    input wire [4095:0] old,
    input wire [63:0] data,
    input wire rst, we,
    input wire [5:0] idx, i0, i1,
    output wire [4095:0] nxt,
    output wire [63:0] v0, v1
);
    wire [63:0] low0, low1, high0, high1;
    dr_span32 lower(old[2047:0], data, rst, we & ~idx[5],
        idx[4:0], i0[4:0], i1[4:0], nxt[2047:0], low0, low1);
    dr_span32 upper(old[4095:2048], data, rst, we & idx[5],
        idx[4:0], i0[4:0], i1[4:0], nxt[4095:2048], high0, high1);
    assign v0 = i0[5] ? high0 : low0;
    assign v1 = i1[5] ? high1 : low1;
endmodule

module dr_span128 (
    input wire [8191:0] old,
    input wire [63:0] data,
    input wire rst, we,
    input wire [6:0] idx, i0, i1,
    output wire [8191:0] nxt,
    output wire [63:0] v0, v1
);
    wire [63:0] low0, low1, high0, high1;
    dr_span64 lower(old[4095:0], data, rst, we & ~idx[6],
        idx[5:0], i0[5:0], i1[5:0], nxt[4095:0], low0, low1);
    dr_span64 upper(old[8191:4096], data, rst, we & idx[6],
        idx[5:0], i0[5:0], i1[5:0], nxt[8191:4096], high0, high1);
    assign v0 = i0[6] ? high0 : low0;
    assign v1 = i1[6] ? high1 : low1;
endmodule

module dr_bank (
    input wire [8319:0] old,
    input wire [63:0] data,
    input wire rst, we,
    input wire [7:0] idx, i0, i1,
    output wire [8319:0] nxt,
    output wire [63:0] v0, v1
);
    wire [63:0] low0, low1, high0, high1;
    dr_span128 lower(old[8191:0], data, rst, we & ~idx[7],
        idx[6:0], i0[6:0], i1[6:0], nxt[8191:0], low0, low1);
    dr_span2 upper(old[8319:8192], data, rst, we & (idx[7:1] == 7'd64),
        idx[0], i0[0], i1[0], nxt[8319:8192], high0, high1);
    assign v0 = !i0[7] ? low0 : (i0[7:1] == 7'd64) ? high0 : 64'd0;
    assign v1 = !i1[7] ? low1 : (i1[7:1] == 7'd64) ? high1 : 64'd0;
endmodule

module dr_store (
    input wire [8319:0] a, b,
    input wire [63:0] data,
    input wire rst, we, wr,
    input wire [7:0] idx,
    input wire r0,
    input wire [7:0] i0,
    input wire r1,
    input wire [7:0] i1,
    output wire [8319:0] na, nb,
    output wire [63:0] v0, v1
);
    wire [63:0] a0, a1, b0, b1;
    dr_bank bank_a(a, data, rst, we & ~wr, idx, i0, i1, na, a0, a1);
    dr_bank bank_b(b, data, rst, we & wr, idx, i0, i1, nb, b0, b1);
    assign v0 = r0 ? b0 : a0;
    assign v1 = r1 ? b1 : a1;
endmodule
