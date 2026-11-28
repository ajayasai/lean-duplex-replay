import Photon.Wiring
import Photon.TileRefinement
import Photon.ProtocolRefinement
import Photon.Acquisition

namespace Photon

/-- Every register input and every public output of the elaborated RTL agrees on one edge. -/
theorem edge_refines (s : State) (i : Inputs) : Net.photon_frames s i = step s i := by
  have h : Net.ph_history = historyStep := by funext; apply history_refines
  have r : Net.ph_ring = ringStep := by funext; apply ring_refines
  have t : Net.ph_tile = tileStep := by funext; apply tile_refines
  have f : Net.ph_format = formatWord := by funext; apply format_refines
  have c : Net.ph_crc = crcStep := by funext; apply crc_refines
  simpa only [Net.photon_frames, h, r, t, f, c] using wiring_refines s i

theorem machine_refines : Net.photon_frames = step := by funext; apply edge_refines

def observe (edge : State → Inputs → State × Pins) (s : State) : List Inputs → State × List Pins
  | [] => (s, [])
  | i :: rest =>
    let (next, pins) := edge s i
    let (last, outputs) := observe edge next rest
    (last, pins :: outputs)

/-- Arbitrary raw starting bits and any finite sequence, including all prefixes of a running chip. -/
theorem trace_refines (s : State) (traffic : List Inputs) :
    observe Net.photon_frames s traffic = observe step s traffic := by rw [machine_refines]

theorem rtl_acquisition (traffic : List Inputs) :
    let r := Science.replay Net.photon_frames initial [] traffic
    Science.Agrees r.1 r.2 := by
  rw [machine_refines]
  exact Science.acquisition_trace initial [] traffic Science.initial_agrees

theorem recovery_edge (s : State) (i : Inputs) (flush : flushing s i) :
    Net.photon_frames s i = (initial, ⟨0,0,0⟩) := by
  have bad : i.rst = 1 ∨ s.wr_q = 3 ∨ s.rd_q = 3 ∨ s.count_q = 3 ∨ s.pos_q > 129 := by
    rcases flush with reset | other
    · left; bv_checked
    · exact Or.inr other
  have zero : ringCtl s i = (0,0,0,0,0,0,0,0,0) :=
    Ring.flush_controls (ringOf s) ⟨i.rst,i.in_valid,i.cut,i.out_ready⟩ bad
  rw [edge_refines]
  simp only [step, nextMeta, zero, flush, ite_true, initial, Ring.next]
  rfl

end Photon
