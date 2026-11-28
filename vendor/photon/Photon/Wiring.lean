import Photon.Spec
import Photon.Extracted
import Photon.Address

namespace Photon

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
set_option pp.maxSteps 230

private theorem test_flag (b : Bool) : (BitVec.ofBool b = 1) ↔ b = true := by cases b <;> decide
private theorem nonzero_flag (b : Bool) : (BitVec.ofBool b != 0) = b := by cases b <;> decide
private theorem one_nonzero (x : BitVec 1) : ((x != 0) = true) ↔ x = 1 := by decide +revert
private theorem one_not_zero (x : BitVec 1) : (x ≠ 0) ↔ x = 1 := by decide +revert

private theorem tick_datapath (t : BitVec 16) (v0 v1 : BitVec 1) :
    ticksAfter t v0 v1 =
      let wide := (0#1 ++ t) + (0#16 ++ v0) + (0#16 ++ v1)
      if wide.extractLsb' 16 1 = 1 then 65535 else wide.extractLsb' 0 16 := by
  simp only [ticksAfter, binAdd, binTotal]
  bv_checked

private theorem stream_mux (s : State) :
    streamWord s = formatWord s.pos_q (frameMeta s s.rd_q)
      (muxRead 7 (s.pos_q.extractLsb' 0 7 - 1) (bank s s.rd_q)) s.crc_q := by
  rw [mux_reads_index]
  rfl

/-- Verifies all tile and protocol connections and every implemented register D input. -/
theorem wiring_refines (s : State) (i : Inputs) :
    Net.link_photon_frames historyStep ringStep tileStep formatWord crcStep s i = step s i := by
  simp only [Net.link_photon_frames, step, updateTile, ringCtl, Ring.next, Ring.didSeal, Ring.didPop,
    nextMeta, closingMeta, tick_datapath, flushing, packImage, imageAt, stream_mux, bank, frameMeta,
    muxRead, test_flag, nonzero_flag, Bool.and_eq_true, Bool.or_eq_true, one_nonzero,
    beq_iff_eq, decide_eq_true_eq, one_not_zero, or_assoc, Nat.reducePow, Nat.reduceMul,
    Prod.mk.injEq, State.mk.injEq, true_and, and_true, eq_self]
  repeat' apply And.intro
  all_goals rfl

end Photon
