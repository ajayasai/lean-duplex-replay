// Dual-plane capture feeds a store-and-forward replay queue with independent readers.
module duplex_replay(
    input wire clk, rst, in_valid, cut,
    input wire a_v0, a_v1, input wire [3:0] a_m0, a_m1,
    input wire [15:0] a_pairs, input wire [7:0] a_lags,
    input wire b_v0, b_v1, input wire [3:0] b_m0, b_m1,
    input wire [15:0] b_pairs, input wire [7:0] b_lags,
    input wire t0, t1, retry0, retry1,
    output wire in_ready, v0, v1, output wire [63:0] w0, w1
);
    reg wr, r0, r1;
    reg [7:0] fill, p0, p1;
    reg [1:0] q0, q1;
    reg [8319:0] slot0, slot1;
    wire admit, av, unused_bready, unused_bvalid, unused_ready;
    wire [31:0] word_a, word_b;
    wire take, publish, retire0, retire1, nwr, nr0, nr1;
    wire [7:0] nfill, np0, np1;
    wire [1:0] nq0, nq1;
    wire unused_probe_v0, unused_probe_v1, unused_probe_take, unused_probe_publish;
    wire unused_probe_retire0, unused_probe_retire1, unused_probe_nwr, unused_probe_nr0, unused_probe_nr1;
    wire [7:0] unused_probe_nfill, unused_probe_np0, unused_probe_np1;
    wire [1:0] unused_probe_nq0, unused_probe_nq1;
    wire [8319:0] na, nb;
    wire [63:0] read0, read1;

    // Admission is independent of the acquisition data and source-valid.
    // An explicit probe exposes the acyclic order at hierarchical module level.
    dr_control admission(
        .rst(rst), .sv(1'b0), .t0(t0), .t1(t1), .retry0(retry0), .retry1(retry1),
        .wr(wr), .r0(r0), .r1(r1), .fill(fill), .p0(p0), .p1(p1), .q0(q0), .q1(q1),
        .src_ready(admit), .v0(unused_probe_v0), .v1(unused_probe_v1), .take(unused_probe_take), .publish(unused_probe_publish),
        .retire0(unused_probe_retire0), .retire1(unused_probe_retire1), .nwr(unused_probe_nwr), .nr0(unused_probe_nr0), .nr1(unused_probe_nr1),
        .nfill(unused_probe_nfill), .np0(unused_probe_np0), .np1(unused_probe_np1), .nq0(unused_probe_nq0), .nq1(unused_probe_nq1)
    );
    photon_frames acq_a(
        .clk(clk), .rst(rst), .in_valid(in_valid), .cut(cut), .out_ready(admit),
        .v0(a_v0), .v1(a_v1), .m0(a_m0), .m1(a_m1),
        .next_pairs(a_pairs), .next_lags(a_lags), .in_ready(in_ready),
        .out_valid(av), .out_word(word_a)
    );
    photon_frames acq_b(
        .clk(clk), .rst(rst), .in_valid(in_valid), .cut(cut), .out_ready(admit),
        .v0(b_v0), .v1(b_v1), .m0(b_m0), .m1(b_m1),
        .next_pairs(b_pairs), .next_lags(b_lags), .in_ready(unused_bready),
        .out_valid(unused_bvalid), .out_word(word_b)
    );
    dr_control scheduler(
        .rst(rst), .sv(av), .t0(t0), .t1(t1), .retry0(retry0), .retry1(retry1),
        .wr(wr), .r0(r0), .r1(r1), .fill(fill), .p0(p0), .p1(p1), .q0(q0), .q1(q1),
        .src_ready(unused_ready), .v0(v0), .v1(v1), .take(take), .publish(publish),
        .retire0(retire0), .retire1(retire1), .nwr(nwr), .nr0(nr0), .nr1(nr1),
        .nfill(nfill), .np0(np0), .np1(np1), .nq0(nq0), .nq1(nq1)
    );
    dr_store replay_memory(
        .a(slot0), .b(slot1), .data({word_a, word_b}), .rst(rst), .we(take),
        .wr(wr), .idx(fill), .r0(r0), .i0(p0), .r1(r1), .i1(p1),
        .na(na), .nb(nb), .v0(read0), .v1(read1)
    );
    assign w0 = v0 ? read0 : 64'd0;
    assign w1 = v1 ? read1 : 64'd0;
    always @(posedge clk) begin
        wr <= nwr;
        r0 <= nr0;
        r1 <= nr1;
        fill <= nfill;
        p0 <= np0;
        p1 <= np1;
        q0 <= nq0;
        q1 <= nq1;
        slot0 <= na;
        slot1 <= nb;
    end
endmodule
