# Photon Frames · design specification 1.0

A four-channel fluorescence instrument needs directed, positive-lag coincidence counts for a sequence of acquisition windows. The device accepts up to two consecutive sample ticks per rising edge. A host may read complete windows slowly or pause mid-frame. Acquisition must preserve tick order, avoid mixing windows, and never overwrite an unread frame. This is a synchronous digital correlator with register-backed storage; a detector frontend supplies the already-sampled channel masks.

## Edge and pin contract

| Pins | Width | Contract |
| --- | ---: | --- |
| clk, rst | 1 each | Rising-edge state update, synchronous active-high reset |
| in_valid, in_ready | 1 each | One acquisition beat is accepted when both are high |
| v0, v1 | 1 each | Include tick 0, then tick 1, independently |
| m0, m1 | 4 each | Each set bit indicates at least one photon on that detector during the corresponding tick |
| cut | 1 | Close the current window **after** this accepted beat, even with zero valid ticks |
| next_pairs, next_lags | 16, 8 | Enables for the *following* window, sampled only on an accepted cut |
| out_valid, out_ready | 1 each | Transfer one stream word when both are high |
| out_word | 32 | Framed output; zero while out_valid is low |

**R1 · Sampling and reset.** Observe both interfaces from old state before the edge. A stalled source holds its beat if it wants it accepted later. All binary inputs have defined effects even if they change during a stall. Reset suppresses both interfaces and clears all counters, history, metadata, epoch and ring state. It sets both enable masks to all ones and CRC to FFFF. Reset cancels active acquisition and queued output, including a partial frame.

**R2 · Time and bins.** A valid all-zero sample advances time. An absent lane consumes no time. A stalled beat consumes no time. For a window’s accepted ticks numbered from zero, bin `16*(lag−1) + 4*source + destination` counts indices *t* where *t ≥ lag*, the source bit at *t−lag* is one and the destination bit at *t* is one. Lags are 1 through 8. There are 16 ordered channel pairs per lag, including self-pairs. A match contributes only if both the lag and pair enable bits are set. Tick 1 may match tick 0 from the same accepted beat. The eight-tick delay line is zero-filled at the beginning of every window.

**R3 · Arithmetic and closes.** Every bin holds a 16-bit count and one sticky overflow bit. Count is the minimum of the mathematical count and 65,535. Overflow first sets on a match beyond that maximum. Exact equality with 65,535 does not set it. Each beat contributes 0, 1 or 2 to a bin. The 16-bit window tick count also saturates, counting valid ticks even if no detector fired. An accepted cut includes both valid lanes under the **old** masks, seals the resulting counters, attaches the old 12-bit epoch and updated tick count, then starts an empty window with the supplied new masks. The epoch advances modulo 4,096. A new window has zero history, zero ticks, zero counts and no overflow flags.

**R4 · Three-bank ownership.** One physical bank accumulates while up to two sealed banks await or undergo readout. The FIFO stores frames in closure order. The write and read indices cycle 0→1→2→0. At legal state `wr = (rd + count) mod 3`. Only sealing advances the writer. Only accepting a trailer retires a frame and advances the reader. Nonclosing beats can continue accumulating even when both sealed slots are full. A closing beat is ready when there is room, including room released by transferring the oldest trailer on this edge. With a full queue, simultaneous retire and seal reuses exactly the retired bank for the new empty active window. Output on that edge still belongs to the old reader. The just-sealed frame remains behind the formerly second frame.

**R5 · Stream.** A nonempty FIFO offers one word of its oldest frame. Each complete frame is 130 transfers. The position and CRC advance only on output handshakes. A stalled word must stay stable across arbitrary accepted input activity. A newly sealed frame first becomes visible on the next edge. There is no fall-through from an empty FIFO.

| Position | Bits 31:30 | Bits 29:0 |
| --- | --- | --- |
| 0 | 01 | bits 29:28 zero, bits 27:16 window epoch, bits 15:0 saturated tick count |
| 1–128 | 10 | bits 29:24 zero, bits 23:17 bin index 0–127, bit 16 overflow, bits 15:0 count |
| 129 | 11 | bits 29:16 zero, bits 15:0 CRC |

**R6 · CRC.** Seed FFFF. For each of the header and the 128 payloads, process all 32 bits from bit 31 down to bit 0. For each bit, XOR it with the old remainder’s MSB, shift the remainder left by one, and XOR 1021 hex into its low 16 bits if the feedback bit was one. No reflection or final XOR. The trailer carries that remainder and is excluded from the calculation. Transferring it restores the seed for the next frame. Repeated presentations under backpressure do not alter the CRC.

**R7 · Defined recovery.** Reset or a bank index of 3, FIFO count of 3, or position above 129 causes the R1 reset behavior on that edge. Other unreachable binary states follow the specified equations. In particular, a count of zero suppresses output and drives the next position to zero. Reset-reachable control states satisfy R4. Persistent metadata for a bank is overwritten on its next seal. Reset clears all three metadata words.

**R8 · Verification boundary.** From any binary initial register state and any finite input history, the RTL and independent Lean specification must agree on every output pin before each edge and all 6,726 register bits after it. Counting, ownership and valid framing guarantees start from reset or their explicit initial invariants. This specification covers sampled synchronous behavior; optical detection physics, detector dead time, asynchronous interfaces, placement, timing closure and manufacturing qualification are outside it.

## Worked acquisition

Start at reset, then send one accepted closing beat with v0=v1=1, m0=0001 and m1=0010. Window zero has two ticks. Its lag-1 source-0/destination-1 bin (index 1) is one, and every other bin is zero. The header is 40000002 hex. The payload for index 1 is 80020001 hex. A subsequent window beginning with channel 2 cannot count the last channel-1 sample from window zero. If the host pauses at any payload or trailer, it must receive that same word when it resumes.
