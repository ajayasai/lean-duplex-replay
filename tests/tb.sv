module tb;
    reg clk = 0;
    reg rst, in_valid, cut, a_v0, a_v1, b_v0, b_v1, t0, t1, retry0, retry1;
    reg [3:0] a_m0, a_m1, b_m0, b_m1;
    reg [15:0] a_pairs, b_pairs;
    reg [7:0] a_lags, b_lags;
    wire in_ready, v0, v1;
    wire [63:0] w0,w1;

    duplex_replay dut(.*);

    reg [74:0] stimulus;
    reg [130:0] expected;
    integer fd, nfields, cycle;
    initial begin
        fd = $fopen("vectors.txt", "r");
        if (!fd) $fatal(1,"cannot open vectors.txt");
        cycle = 0;
        nfields = $fscanf(fd,"%h %h",stimulus,expected);
        while (nfields == 2) begin
            {rst,in_valid,cut,a_v0,a_v1,a_m0,a_m1,a_pairs,a_lags,
             b_v0,b_v1,b_m0,b_m1,b_pairs,b_lags,t0,t1,retry0,retry1} = stimulus;
            #1;
            if ({in_ready,v0,v1,w0,w1} !== expected)
                $fatal(1,"cycle %0d: pins=%h expected=%h stimulus=%h",
                       cycle,{in_ready,v0,v1,w0,w1},expected,stimulus);
            clk = 1;
            #1;
            clk = 0;
            #1;
            cycle = cycle + 1;
            nfields = $fscanf(fd,"%h %h",stimulus,expected);
        end
        if (!$feof(fd)) $fatal(1,"malformed vectors near cycle %0d",cycle);
        $display("Icarus matched all 131 output bits on %0d clock edges",cycle);
        $fclose(fd);
        $finish;
    end
endmodule
