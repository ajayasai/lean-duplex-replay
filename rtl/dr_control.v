// Two complete replay slots, with independent read cursors and pending bits.
module dr_control (
    input wire rst, sv, t0, t1, retry0, retry1, wr, r0, r1,
    input wire [7:0] fill, p0, p1,
    input wire [1:0] q0, q1,
    output wire src_ready, v0, v1, take, publish, retire0, retire1,
    output wire nwr, nr0, nr1,
    output wire [7:0] nfill, np0, np1,
    output wire [1:0] nq0, nq1
);
    wire flush = rst || fill > 8'd129 || p0 > 8'd129 || p1 > 8'd129;
    wire [1:0] head0 = r0 ? 2'b10 : 2'b01;
    wire [1:0] head1 = r1 ? 2'b10 : 2'b01;
    wire [1:0] wsel = wr ? 2'b10 : 2'b01;
    wire hot0 = r0 ? q0[1] : q0[0];
    wire hot1 = r1 ? q1[1] : q1[0];
    assign v0 = !flush && !retry0 && hot0;
    assign v1 = !flush && !retry1 && hot1;
    wire send0 = v0 && t0;
    wire send1 = v1 && t1;
    assign retire0 = send0 && p0 == 8'd129;
    assign retire1 = send1 && p1 == 8'd129;
    wire [1:0] keep0 = retire0 ? (q0 & ~head0) : q0;
    wire [1:0] keep1 = retire1 ? (q1 & ~head1) : q1;
    wire occupied0 = wr ? keep0[1] : keep0[0];
    wire occupied1 = wr ? keep1[1] : keep1[0];
    assign src_ready = !flush && !(occupied0 || occupied1);
    assign take = src_ready && sv;
    assign publish = take && fill == 8'd129;
    wire [1:0] add = publish ? wsel : 2'b00;
    assign nwr = flush ? 1'b0 : wr ^ publish;
    assign nr0 = flush ? 1'b0 : r0 ^ retire0;
    assign nr1 = flush ? 1'b0 : r1 ^ retire1;
    assign nfill = flush || publish ? 8'd0 : take ? fill + 8'd1 : fill;
    assign np0 = flush || retry0 || retire0 ? 8'd0 : send0 ? p0 + 8'd1 : p0;
    assign np1 = flush || retry1 || retire1 ? 8'd0 : send1 ? p1 + 8'd1 : p1;
    assign nq0 = flush ? 2'b00 : keep0 | add;
    assign nq1 = flush ? 2'b00 : keep1 | add;
endmodule
