# Duplex Replay

Duplex Replay records two four-detector fields of view and delivers each paired fluorescence measurement to two independent consumers, such as a live monitor and an archive. Either consumer can stall or rewind its own packet. The recorder can recycle a physical slot on the exact edge that the last reader accepts its trailer. Values presented on that edge still belong to the retiring packet.

The design contains **30,123 state bits** and exposes 131 output bits. Its two acquisition planes measure 256 directed lag-and-channel combinations altogether. Each paired packet contains 130 words of 64 bits. A reader that finishes early can consume the second packet while the other reader retries the first.

[Final specification and pin contract](docs/specification.md) · [Implementation plan and prior-art search](docs/plan.md) · [Synthesizable top-level Verilog](rtl/duplex_replay.v)

## How this extends Photon Frames

The two acquisition instances use the exact RTL from the earlier 6,726-bit Photon Frames design. Their detector masks, sample counts, bins and CRCs can differ. Common capture and seal handshakes maintain matching epochs and serialization positions. A new store holds two complete paired packets and tracks a separate delivery obligation and read cursor for each consumer. Packet publication, independent retries, and reuse on simultaneous trailer and header transfers introduce new correctness conditions across the acquisition, storage and output interfaces.

## Verification results and proof map

| Question | Checked property | Lean source |
| --- | --- | --- |
| Does the actual hardware implement the cycle law? | For every binary initial state and every finite input history, all 131 output bits on every edge and all 30,123 final-state bits equal the reference. Reset recovers from any starting bits. | [Whole-machine refinement](Duplex/Refinement.lean), [port bindings](Duplex/Wiring.lean) |
| Which samples entered each window? | Replay the actual public capture-ready signal and input masks to obtain the exact two accepted sample lists. Every active bin represents its mathematical positive-lag count with the specified clipping and overflow. | [Pin-driven sample histories](Duplex/SampleHistory.lean), [acquisition](Duplex/Acquisition.lean) |
| Can the planes drift apart? | Every reset-reachable state has equal source ownership rings and epochs. Its replay fill index equals the two serializer positions. A paired publication occurs on both CRC trailers. | [Cross-plane invariants](Duplex/Phase.lean) |
| Can a partial or mixed packet escape? | Every published 8,320-bit slot equals the mathematical packing of the two current reference frames, including their headers, bins and independently folded CRCs. | [Complete publication](Duplex/Published.lean) |
| Does a consumer receive all the sealed frames in order? | For either consumer over any reset-free interval after any reachable prefix, its retired images followed by its outstanding images equal its initial backlog followed by newly sealed, mathematically encoded frame pairs. This includes packets still in acquisition or partially assembled. | [Acquisition-to-subscriber conservation](Duplex/ScienceDelivery.lean), [accepted-word conservation](Duplex/Assembly.lean) |
| What happens at a retry? | A retry suppresses that transfer and rewinds only that consumer. Starting from any pending position, 130 subsequent ready cycles without another local retry or reset deliver the original entire packet. Stalls and the other consumer’s activity can vary arbitrarily. | [Actual RTL pin theorem](Duplex/Verification.lean), [delivery](Duplex/Delivery.lean) |
| When may a slot be overwritten? | Admission accounts for both current trailer handshakes. Any surviving obligation protects every data bit of its slot. All receiver reads see pre-edge data, including when the slot is immediately reused. | [Scheduler](Duplex/ControlProof.lean), [data preservation](Duplex/Values.lean), [physical storage](Duplex/StoreProof.lean) |

### Source-to-proof boundary

One pinned Yosys invocation elaborates the entire hierarchy. The extractor regenerates the acquisition function from the modules in **this** netlist and checks equality with the vendored proven function. It recovers both distinct stateful instances, verifies both clocks, and emits Lean from the actual parent port bindings, cells, register inputs and outputs. An abstract wiring theorem checks the connections even for arbitrary submodule functions. The complete proof then substitutes the verified physical controller, read/write hierarchy and two acquisition machines. The [extractor](tools/extract.py) and the [independent cycle law](Duplex/Spec.lean) are separate sources.

The Lean kernel checks the proofs and SAT certificates. The audit checks transitive axioms of all exported propositions in both project namespaces against Lean’s standard foundations. The connection to Verilog trusts Yosys and the restricted JSON importer. This verification concerns binary synchronous behavior. It does not establish physical timing closure, analog performance or silicon qualification.

## Measured RTL iteration

The initial store read each eight-word group through a priority chain. The revised RTL selects halves with successive address bits. Under the same pinned Yosys generic mapping, the longest path feeding either 64-bit read port fell from **16 to 9 logic levels**. The combined read logic used **33,422 gates**, down from 33,450. Both revisions satisfy the same arbitrary-state storage refinement. These are pre-layout logic counts and depths. [Baseline RTL](https://github.com/ajayasai/lean-duplex-replay/blob/8d755de/rtl/store.v) · [Measurement script](tools/store_cost.py)

## Reproduce from a checkout

Install Elan, Python 3.11 or newer, Git and Icarus Verilog. The repository pins Lean and the Yosys package. From the repository root:

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python tools/verify.py --mutation
.venv/bin/python tools/cosim.py
.venv/bin/python tools/store_cost.py
```

On Windows, use `.venv\Scripts\python.exe` for the virtual environment interpreter. For intended RTL changes, `tools/verify.py --regenerate` refreshes the new hierarchy's tracked Lean model and rebuilds the proofs.

The mutation checks edit real Verilog, build a fresh model, check an explicit counterexample in Lean, then require the original named refinement theorem to fail for a semantic reason. The four faults confuse the readers’ ownership masks, ignore a retry, swap two tail-word addresses, and cross-wire a detector input between planes.

The independent source-Verilog testbench compares every public output against a Python instrument and two logical packet queues. It covers **47,016 clock edges**, 50 paired publications, 49 completed deliveries per consumer, and 44 same-edge slot reuses. Reset cancels one publication. Stimulus includes detector planes with 65,537 versus two accepted ticks in one common window, retry at a ready trailer, and both consumers releasing a slot as the next header overwrites it. [Reference and coverage](tools/cosim.py) · [Pin-only testbench](tests/tb.sv)
