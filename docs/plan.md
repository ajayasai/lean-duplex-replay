# Implementation and verification plan

1. Freeze the accepted-sample equation, cross-plane synchronization, frame format, publication order, retry priority, slot reuse on simultaneous retirement, reset and validity boundaries.
2. Reuse the verified Photon Frames datapath for each plane. Prove that their ownership rings, frame epochs and transfer positions stay synchronized even when their detector samples differ.
3. Implement a two-slot register store, multicast scheduler and two replay cursors. Prove random-access read/write laws, independent receiver progress, retry behavior and slot protection.
4. Elaborate the complete Verilog hierarchy in one Yosys run. Recover both child states, every register input, both storage banks, and every public pin. Prove whole-machine single-edge and arbitrary-trace refinement in Lean.
5. Compare two storage read networks, retest against the same mathematical contract, and measure the gate-depth change. Exercise changed RTL with distinguishing counterexamples.
6. Compare original Verilog pins with an independent software instrument and packet scoreboard. Rebuild the committed hierarchy, proofs, axiom audit and tests on a clean GitHub Actions runner.

## Search for existing implementations

The public search on 28 November 2026 covered FPGA photon correlators, time-tagger acquisition, stream broadcast, multicast buffering and subscriber-specific replay. The Düsseldorf FPGA correlator describes two independent correlation units. Swabian’s open FPGA reference provides time-tag reception and histogram processing. Alex Forencich’s open Verilog stream library supplies both broadcaster and frame-buffer primitives. None of the reviewed projects documents a jointly sealed two-plane scientific measurement followed by two independently retryable word cursors, a 130-word paired CRC frame, and slot reuse on the final reader’s trailer edge. This is a scoped search result; undiscovered implementations are possible. [Düsseldorf FPGA hardware correlator](https://www.mpc.hhu.de/software/fpga-hardware-photon-correlator) · [Swabian FPGA link](https://github.com/swabianinstruments/TimeTagger-FPGALink-Reference) · [Verilog AXI stream components](https://github.com/alexforencich/verilog-axis)

The two acquisition engines come from [Photon Frames, revision baaaad9](https://github.com/ajayasai/lean-photon-frames/tree/baaaad93cf19a529a2517c1524a8ead9d544b39a). Their RTL and proof sources ship in this private repository so a clean build needs no access token for another private project.
