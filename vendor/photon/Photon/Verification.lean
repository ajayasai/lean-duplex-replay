import Photon.Readout
import Photon.Refinement

namespace Photon

/-- Receiver operation defined solely by handshakes and the two tag bits on its pins. -/
def receive (edge : State → Inputs → State × Pins) (s : State) :
    List Inputs → List (BitVec 32) × Bool
  | [] => ([], false)
  | i :: rest =>
    let (next, pins) := edge s i
    let sent := pins.out_valid = 1 ∧ i.out_ready = 1
    let words := if sent then [pins.out_word] else []
    if sent ∧ pins.out_word.extractLsb' 30 2 = 3 then (words, true) else
      let tail := receive edge next rest
      (words ++ tail.1, tail.2)

private theorem trailer_tag (p : BitVec 8) (m : BitVec 28) (b : BitVec 17) (c : BitVec 16) :
    (formatWord p m b c).extractLsb' 30 2 = 3 ↔ p = 129 := by
  simp only [formatWord]
  bv_checked

private theorem visible_pop (s : State) (i : Inputs) :
    ((step s i).2.out_valid = 1 ∧ i.out_ready = 1) ∧ (step s i).2.out_word.extractLsb' 30 2 = 3
      ↔ Ring.didPop (ringCtl s i) = 1 := by
  have ctrl : Ring.didPop (ringCtl s i) = 1 ↔
      ((ringCtl s i).2.1 = 1 ∧ i.out_ready = 1) ∧ s.pos_q = 129 := by
    simp only [ringCtl, ringStep, Ring.didPop]
    bv_checked
  rw [ctrl]
  change ((ringCtl s i).2.1 = 1 ∧ i.out_ready = 1) ∧
    (if (ringCtl s i).2.1 = 1 then streamWord s else 0#32).extractLsb' 30 2 = 3 ↔ _
  by_cases valid : (ringCtl s i).2.1 = 1 <;>
    simp only [valid, ite_true, true_and, false_and, streamWord, trailer_tag]

theorem receiver_agrees (s : State) (traffic : List Inputs) :
    receive Net.photon_frames s traffic = Readout.untilRetire s traffic := by
  rw [machine_refines]
  induction traffic generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [receive, Readout.untilRetire, visible_pop, ih]

/-- Starting at a reachable, pending header, 130 ready edges suffice to receive exactly
    the header, ordered counters and reference polynomial trailer from the actual Verilog pins. -/
theorem rtl_frame_service (history traffic : List Inputs)
    (pending : (Readout.follow initial history).count_q ≠ 0)
    (header : (Readout.follow initial history).pos_q = 0)
    (run : ∀ i ∈ traffic, i.rst = 0) (enough : 130 ≤ Readout.readyEdges traffic) :
    let s := Readout.follow initial history
    receive Net.photon_frames s traffic = (Readout.frame (bank s s.rd_q) (frameMeta s s.rd_q), true) := by
  dsimp only
  rw [receiver_agrees]
  obtain ⟨legal, crc⟩ := Readout.reachable_consistent history
  obtain ⟨done_, content⟩ := Readout.service_within_130 _ traffic legal crc pending header run enough
  exact Prod.ext content done_

end Photon
