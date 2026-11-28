// Two valid lanes are successive sample ticks. An invalid lane consumes no time.
module ph_history (
    input wire [31:0] history,
    input wire v0, v1,
    input wire [3:0] m0, m1,
    output wire [31:0] past1, updated
);
    assign past1 = v0 ? {history[27:0], m0} : history;
    assign updated = v1 ? {past1[27:0], m1} : past1;
endmodule

// A bin contains a sticky overflow indicator followed by its unsigned count.
module ph_bin (
    input wire [16:0] a, b, c,
    input wire [1:0] wr, next_wr,
    input wire take, seal, hit0, hit1,
    output wire [16:0] na, nb, nc
);
    wire [16:0] active = wr == 2'd0 ? a : wr == 2'd1 ? b : c;
    wire [1:0] increment = {hit0 & hit1, hit0 ^ hit1};
    wire [16:0] total = {1'b0, active[15:0]} + {15'd0, increment};
    wire [16:0] result = {active[16] | total[16], total[16] ? 16'hffff : total[15:0]};

    assign na = seal && next_wr == 2'd0 ? 17'd0 : take && wr == 2'd0 ? result : a;
    assign nb = seal && next_wr == 2'd1 ? 17'd0 : take && wr == 2'd1 ? result : b;
    assign nc = seal && next_wr == 2'd2 ? 17'd0 : take && wr == 2'd2 ? result : c;
endmodule

// One transfer of 32 bits, most significant bit first, with polynomial x^16+x^12+x^5+1.
module ph_crc (
    input wire [15:0] crc,
    input wire [31:0] data,
    output wire [15:0] updated_crc
);
    // The upper sixteen input columns equal the initial-remainder columns.
    wire [31:0] x = {crc ^ data[31:16], data[15:0]};
    // A balanced XOR tree for each output selects the input columns of the polynomial map.
    assign updated_crc[0] = (((x[0] ^ x[4]) ^ (x[8] ^ (x[11] ^ x[12]))) ^ ((x[19] ^ (x[20] ^ x[22])) ^ (x[26] ^ (x[27] ^ x[28]))));
    assign updated_crc[1] = (((x[1] ^ x[5]) ^ (x[9] ^ (x[12] ^ x[13]))) ^ ((x[20] ^ (x[21] ^ x[23])) ^ (x[27] ^ (x[28] ^ x[29]))));
    assign updated_crc[2] = (((x[2] ^ x[6]) ^ (x[10] ^ (x[13] ^ x[14]))) ^ ((x[21] ^ (x[22] ^ x[24])) ^ (x[28] ^ (x[29] ^ x[30]))));
    assign updated_crc[3] = (((x[3] ^ x[7]) ^ (x[11] ^ (x[14] ^ x[15]))) ^ ((x[22] ^ (x[23] ^ x[25])) ^ (x[29] ^ (x[30] ^ x[31]))));
    assign updated_crc[4] = (((x[4] ^ x[8]) ^ (x[12] ^ (x[15] ^ x[16]))) ^ ((x[23] ^ x[24]) ^ (x[26] ^ (x[30] ^ x[31]))));
    assign updated_crc[5] = ((((x[0] ^ x[4]) ^ (x[5] ^ x[8])) ^ ((x[9] ^ x[11]) ^ (x[12] ^ (x[13] ^ x[16])))) ^ (((x[17] ^ x[19]) ^ (x[20] ^ x[22])) ^ ((x[24] ^ x[25]) ^ (x[26] ^ (x[28] ^ x[31])))));
    assign updated_crc[6] = ((((x[1] ^ x[5]) ^ (x[6] ^ x[9])) ^ ((x[10] ^ x[12]) ^ (x[13] ^ x[14]))) ^ (((x[17] ^ x[18]) ^ (x[20] ^ x[21])) ^ ((x[23] ^ x[25]) ^ (x[26] ^ (x[27] ^ x[29])))));
    assign updated_crc[7] = ((((x[2] ^ x[6]) ^ (x[7] ^ x[10])) ^ ((x[11] ^ x[13]) ^ (x[14] ^ x[15]))) ^ (((x[18] ^ x[19]) ^ (x[21] ^ x[22])) ^ ((x[24] ^ x[26]) ^ (x[27] ^ (x[28] ^ x[30])))));
    assign updated_crc[8] = ((((x[3] ^ x[7]) ^ (x[8] ^ x[11])) ^ ((x[12] ^ x[14]) ^ (x[15] ^ x[16]))) ^ (((x[19] ^ x[20]) ^ (x[22] ^ x[23])) ^ ((x[25] ^ x[27]) ^ (x[28] ^ (x[29] ^ x[31])))));
    assign updated_crc[9] = ((((x[4] ^ x[8]) ^ (x[9] ^ x[12])) ^ ((x[13] ^ x[15]) ^ (x[16] ^ x[17]))) ^ (((x[20] ^ x[21]) ^ (x[23] ^ x[24])) ^ ((x[26] ^ x[28]) ^ (x[29] ^ x[30]))));
    assign updated_crc[10] = ((((x[5] ^ x[9]) ^ (x[10] ^ x[13])) ^ ((x[14] ^ x[16]) ^ (x[17] ^ x[18]))) ^ (((x[21] ^ x[22]) ^ (x[24] ^ x[25])) ^ ((x[27] ^ x[29]) ^ (x[30] ^ x[31]))));
    assign updated_crc[11] = (((x[6] ^ (x[10] ^ x[11])) ^ ((x[14] ^ x[15]) ^ (x[17] ^ x[18]))) ^ (((x[19] ^ x[22]) ^ (x[23] ^ x[25])) ^ ((x[26] ^ x[28]) ^ (x[30] ^ x[31]))));
    assign updated_crc[12] = (((x[0] ^ (x[4] ^ x[7])) ^ (x[8] ^ (x[15] ^ x[16]))) ^ ((x[18] ^ (x[22] ^ x[23])) ^ ((x[24] ^ x[28]) ^ (x[29] ^ x[31]))));
    assign updated_crc[13] = (((x[1] ^ (x[5] ^ x[8])) ^ (x[9] ^ (x[16] ^ x[17]))) ^ ((x[19] ^ (x[23] ^ x[24])) ^ (x[25] ^ (x[29] ^ x[30]))));
    assign updated_crc[14] = (((x[2] ^ (x[6] ^ x[9])) ^ (x[10] ^ (x[17] ^ x[18]))) ^ ((x[20] ^ (x[24] ^ x[25])) ^ (x[26] ^ (x[30] ^ x[31]))));
    assign updated_crc[15] = (((x[3] ^ x[7]) ^ (x[10] ^ (x[11] ^ x[18]))) ^ ((x[19] ^ (x[21] ^ x[25])) ^ (x[26] ^ (x[27] ^ x[31]))));
endmodule
