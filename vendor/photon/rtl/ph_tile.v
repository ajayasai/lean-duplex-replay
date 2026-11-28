// One lag. Channel pair (source,destination) occupies slice 4*source+destination.
module ph_tile (
    input wire [271:0] a, b, c,
    input wire [1:0] wr, next_wr,
    input wire take, seal, v0, v1,
    input wire [3:0] m0, m1, p0, p1,
    input wire [15:0] pairs,
    input wire lag_en,
    output wire [271:0] na, nb, nc
);
    genvar j;
    generate for (j = 0; j < 16; j = j + 1) begin : channel_pair
        wire hit0 = v0 & lag_en & pairs[j] & p0[j / 4] & m0[j % 4];
        wire hit1 = v1 & lag_en & pairs[j] & p1[j / 4] & m1[j % 4];
        ph_bin bin_cell(
            .a(a[17*j +: 17]), .b(b[17*j +: 17]), .c(c[17*j +: 17]),
            .wr(wr), .next_wr(next_wr), .take(take), .seal(seal), .hit0(hit0), .hit1(hit1),
            .na(na[17*j +: 17]), .nb(nb[17*j +: 17]), .nc(nc[17*j +: 17])
        );
    end endgenerate
endmodule
