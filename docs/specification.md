# Duplex Replay acquisition and delivery contract, revision 1.0

An eight-detector instrument records two independent four-channel fields of view. The live monitor and the archive receiver require the same sequence of *paired* acquisition windows. Either receiver can pause or discard a partial delivery and reread its current pair. Capture, snapshot serialization, packet assembly, and the two readouts operate concurrently on one rising-edge clock.

## S1. Capture ports and sampling

All pins encode binary values. Observe outputs and handshakes immediately before the rising edge. The synchronous active-high `rst` suppresses all handshakes on that edge and restores both acquisition cores, the replay scheduler and the entire replay store to their defined reset states. It cancels open windows, assembled and partial packets, and reader attempts. The device has no power-up assumption before the first reset edge.

| Signals | Width | Effect |
| --- | ---: | --- |
| `in_valid, cut`, output `in_ready` | 1 each | Accept one common capture beat if valid and ready. An accepted cut closes both windows after their final samples. |
| `a_v0, a_v1, b_v0, b_v1` | 1 each | Independently include each plane’s first and second sample in that order. Missing lanes consume no sample time. |
| `a_m0, a_m1, b_m0, b_m1` | 4 each | Sampled detector bit masks. A present all-zero mask advances that plane's time. |
| `a_pairs, b_pairs` and `a_lags, b_lags` | 16 and 8 per plane | Enables for the following acquisition, installed only on an accepted cut. Reset enables every pair and lag. |
| `t0, t1` | 1 each | Receiver-ready inputs. Receiver j accepts a word when `tj` and `vj` are high. |
| `retry0, retry1` | 1 each | Suppress that receiver’s valid signal for this edge and reset its position to the current packet header. |
| `v0, v1` and `w0, w1` | 1 and 64 per reader | Present the receiver’s oldest outstanding packet at its own cursor. Drive zero when invalid. |

There are 75 sampled input bits and 131 output bits, excluding the clock. An input producer that wants a blocked beat accepted later must present it again. Every sequence of binary input samples has defined behavior.

## S2. The paired measurement

Each plane counts all 16 ordered detector pairs at positive lags 1 through 8. Bin `16*(lag-1)+4*source+destination` counts accepted destination ticks with the source bit set exactly `lag` accepted ticks earlier in that plane and window, when both enables are set. Counts saturate at 65,535. A bin’s sticky overflow bit sets on the first excess match. Tick counts saturate independently of detector activity. Epoch starts at zero and advances modulo 4,096 on joint closure. Tick counts and correlations may differ between planes. Both accept or reject the same capture beat, seal the same epoch, and dequeue the same frame position.

Each plane has an active histogram and capacity for two sealed histograms. When both sealed slots are occupied a nonclosing beat can still be accepted. A closing beat can be accepted if the oldest acquisition trailer drains on that same edge. This decision depends on downstream replay capacity. A new window uses a cleared image, zero history, and the supplied enables. The exact plane contract and frame layout are in the [acquisition specification](../vendor/photon/specification.md).

## S3. Assembly and publication

The replay writer transfers paired 64-bit words only when the acquisition source is valid and a slot is available. Plane A occupies bits 63:32 and plane B occupies bits 31:0. Paired words at indices 0, 1–128 and 129 contain the two headers, indexed histograms, and CRC trailers, respectively. Each CRC starts at FFFF, processes 129 big-endian 32-bit words using polynomial 1021, and excludes the trailer. A paired packet comprises 130 words or 1,040 bytes.

There are exactly two 130-word physical slots. The writer begins in slot zero at index zero. It writes one word per accepted transfer. At index 129 it writes the trailers, publishes the whole slot atomically to both receiver queues, toggles slot and returns to index zero. Partial packets are invisible. Publication creates one distinct outstanding delivery obligation per receiver on the **following** edge. Acquisition cannot skip, drop, interleave or reorder serialized words under backpressure.

## S4. Independent read and retry

Each receiver sees complete packets in publication order. Its cursor begins at zero. Transfer of a nontrailer advances one word. Stalling preserves the cursor, validity and value while that packet remains offered. Retry has priority over ready, transfers no word, and resets only that receiver's cursor. It preserves the packet at the head. Retry when empty has no lasting effect. After any number of retries, an attempt that starts at the header and receives 130 ready edges without another retry or reset returns the complete original packet. With a partially read packet, `130-position` such ready edges suffice. Unbounded repeated retry or backpressure is permitted.

An accepted trailer retires that receiver's obligation and toggles its read slot. A faster receiver may drain both queued packets while another is still reading the first. A slow receiver’s unread data remain intact. Identical payloads or wrapped epochs remain distinct publications by position in the queue.

## S5. Slot reuse and simultaneous events

Receiver outputs always read the old slot contents. For admission on this edge, first account for both receiver trailer handshakes, independently. The writer can take a word if neither receiver will still own its target slot. Thus both consumers can retire the same packet while the writer stores the next packet’s header in exactly that slot. If one retries its trailer, that obligation survives and still prevents reuse. After the writer starts filling, its slot stays free of prior obligations through publication. Physically retained stale words outside the filled prefix are invisible.

## S6. Binary-state and proof boundary

The concrete machine has two independent 6,726-bit acquisition states, 16,640 replay data bits and 31 replay-control bits, totaling **30,123 bits**. The bit-exact reference defines all register and pin behavior even from arbitrary, inconsistent states. For such states plane A supplies the public capture-ready and the writer source-valid. The planes independently apply the common clock, reset, capture handshake inputs and writer readiness. A replay fill/read index above 129 clears the replay controls and suppresses replay valid/ready and writes on that edge. Only external reset clears replay storage. The plane recovery conditions are specified separately. The scientific and protocol guarantees apply starting from reset or the explicitly stated invariants.

Lean must check the complete elaborated hierarchy against the independent cycle specification for any binary starting state and any finite input history. Verification also connects the cycle law to accepted sample histories, packet assembly, queued values and receiver retries. Electrical timing, analog detection, CDC, four-state simulation semantics and post-layout implementation lie outside the synchronous contract.
