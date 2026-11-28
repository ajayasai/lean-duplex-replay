import Photon.Checked
import Photon.Extracted
import Photon.Protocol

namespace Photon

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

theorem ring_refines (rst valid cut ready wr rd count pos) :
    Net.ph_ring rst valid cut ready wr rd count pos =
      ringStep rst valid cut ready wr rd count pos := by
  simp only [Net.ph_ring, ringStep, Ring.succ, Ring.effectCount, Prod.mk.injEq]
  bv_checked

theorem format_refines (pos metadata bin crc) :
    Net.ph_format pos metadata bin crc = formatWord pos metadata bin crc := by
  simp only [Net.ph_format, formatWord]
  bv_checked

/-- Header and trailer retain the complete metadata and CRC; payload bits encode the stream address. -/
theorem frame_fields (p : BitVec 8) (m : BitVec 28) (b : BitVec 17) (c : BitVec 16) :
    (formatWord 0 m b c).extractLsb' 0 28 = m ∧
    (formatWord 129 m b c).extractLsb' 0 16 = c ∧
    (1 ≤ p ∧ p ≤ 128 → (formatWord p m b c).extractLsb' 0 17 = b ∧
      (formatWord p m b c).extractLsb' 17 7 = (p - 1).setWidth 7) := by
  simp only [formatWord]
  bv_checked

namespace Ring

theorem empty_legal : legal empty := by unfold legal empty; decide

theorem flush_controls (s : State) (i : Input)
    (bad : i.rst = 1 ∨ s.wr = 3 ∨ s.rd = 3 ∨ s.count = 3 ∨ s.pos > 129) :
    control s i = (0, 0, 0, 0, 0, 0, 0, 0, 0) := by
  simp only [control, ringStep, Prod.mk.injEq, succ, effectCount]
  bv_checked

theorem legal_next (s : State) (i : Input) (h : legal s) : legal (next (control s i)) := by
  simp only [legal, advance, next, control, ringStep, succ, effectCount] at *
  bv_checked

theorem legal_after (s : State) (traffic : List Input) (h : legal s) : legal (after s traffic) := by
  induction traffic generalizing s with
  | nil => exact h
  | cons i tail ih => exact ih _ (legal_next s i h)

/-- All waiting banks are distinct, legal bank addresses, and disjoint from the active writer. -/
theorem writer_isolation (s : State) (h : legal s) :
    s.wr ∉ waiting s.rd s.count ∧ (waiting s.rd s.count).Nodup := by
  have small : ∀ w r n : BitVec 2, r ≠ 3 → n ≠ 3 → w = advance r n →
      w ∉ waiting r n ∧ (waiting r n).Nodup := by decide
  exact small s.wr s.rd s.count h.2.1 h.2.2.1 h.2.2.2.2.1

/-- On simultaneous release and seal from a full ring, the freed bank is the new writer. -/
theorem full_rotates_into_reader (s : State) (i : Input) (h : legal s) (full : s.count = 2)
    (both : didPop (control s i) = 1 ∧ didSeal (control s i) = 1) :
    (next (control s i)).wr = s.rd ∧ (next (control s i)).rd = succ s.rd ∧
    (next (control s i)).count = 2 := by
  simp only [legal, advance, next, didPop, didSeal, control, ringStep, succ, effectCount] at *
  bv_checked

theorem full_stall_blocks_cut (s : State) (i : Input)
    (full : s.count = 2) (cut : i.cut = 1) (stall : i.ready = 0) :
    (control s i).1 = 0 ∧ didSeal (control s i) = 0 := by
  simp only [control, didSeal, ringStep]
  bv_checked

/-- A stalled reader pins its front bank and position. Each accepted non-trailer
    advances exactly one position; only the accepted trailer releases the bank. -/
theorem stream_progress (s : State) (i : Input) (h : legal s) (run : i.rst = 0)
    (pending : s.count ≠ 0) :
    (control s i).2.1 = 1 ∧
    (didPop (control s i) = 1 ↔ i.ready = 1 ∧ s.pos = 129) ∧
    (i.ready = 0 → (next (control s i)).rd = s.rd ∧ (next (control s i)).pos = s.pos) ∧
    (i.ready = 1 ∧ s.pos < 129 → (next (control s i)).rd = s.rd ∧
      (next (control s i)).count ≠ 0 ∧ (next (control s i)).pos = s.pos + 1) := by
  simp only [legal, advance, didPop, next, control, ringStep, succ, effectCount] at *
  bv_checked

private theorem bank_move (w r n : BitVec 2) (push pull : BitVec 1) (addr : w = advance r n)
    (rdOk : r ≠ 3) (countOk : n ≠ 3) (under : pull = 1 → n ≠ 0)
    (over : push = 1 → n ≠ 2 ∨ pull = 1) :
    (if pull = 1 then [r] else []) ++
        waiting (if pull = 1 then succ r else r) (effectCount n (push == 1) (pull == 1)) =
      waiting r n ++ (if push = 1 then [w] else []) := by decide +revert

private theorem legal_motion (s : State) (i : Input) (h : legal s) (run : i.rst = 0) :
    let q := control s i
    (next q).rd = (if didPop q = 1 then succ s.rd else s.rd) ∧
    (next q).count = effectCount s.count (didSeal q == 1) (didPop q == 1) ∧
    (didPop q = 1 → s.count ≠ 0) ∧ (didSeal q = 1 → s.count ≠ 2 ∨ didPop q = 1) := by
  simp only [legal, advance, didPop, didSeal, next, control, ringStep, succ, effectCount] at *
  bv_checked

theorem edge_fifo (s : State) (i : Input) (h : legal s) (run : i.rst = 0) :
    let q := control s i
    drained s q ++ waiting (next q).rd (next q).count = waiting s.rd s.count ++ sealed s q := by
  let q := control s i
  obtain ⟨rd, count, under, over⟩ := legal_motion s i h run
  change drained s q ++ waiting (next q).rd (next q).count = waiting s.rd s.count ++ sealed s q
  rw [show (next q).rd = _ from rd, show (next q).count = _ from count]
  exact bank_move s.wr s.rd s.count _ _ h.2.2.2.2.1 h.2.1 h.2.2.1 under over

/-- Completed frames leave in the same physical-bank order they were sealed, including
    intervals with simultaneous retire/seal or any number of stall cycles. -/
theorem ordered_banks (s : State) (traffic : List Input) (h : legal s)
    (active : ∀ i ∈ traffic, i.rst = 0) :
    let logs := bankTrace s traffic
    logs.1 ++ logs.2.1 = waiting s.rd s.count ++ logs.2.2 := by
  induction traffic generalizing s with
  | nil => simp [bankTrace]
  | cons i rest ih =>
    let q := control s i
    let t := bankTrace (next q) rest
    have head := edge_fifo s i h (active i (by simp))
    change drained s q ++ waiting (next q).rd (next q).count = waiting s.rd s.count ++ sealed s q at head
    have tail : t.1 ++ t.2.1 = waiting (next q).rd (next q).count ++ t.2.2 :=
      ih _ (legal_next s i h) fun j hj => active j (List.mem_cons_of_mem _ hj)
    change (drained s q ++ t.1) ++ t.2.1 = waiting s.rd s.count ++ (sealed s q ++ t.2.2)
    rw [List.append_assoc, tail, ← List.append_assoc, head, List.append_assoc]

/-- A front bank remains the reader until its trailer transfers. -/
theorem reader_stays (s : State) (i : Input) (ok : legal s) (run : i.rst = 0)
    (stay : didPop (control s i) = 0) : (next (control s i)).rd = s.rd := by
  have rd := (legal_motion s i ok run).1
  simpa [stay] using rd

private theorem live_banks (w r n id : BitVec 2) (push pull : BitVec 1)
    (addr : w = advance r n) (rdOk : r ≠ 3) (countOk : n ≠ 3)
    (cap : push = 1 → n ≠ 2 ∨ pull = 1) (waits : id ∈ waiting r n)
    (stay : pull = 1 → id ≠ r) :
    id ≠ w ∧ (push = 1 → id ≠ succ w) := by
  by_cases zero : n = 0
  · simp [waiting, zero] at waits
  · by_cases single : n = 1
    · have held : id = r := by simpa [waiting, zero, single] using waits
      simp only [advance, succ] at *
      bv_checked
    · have held : id = r ∨ id = succ r := by
        simpa only [waiting, ite_eq_right zero, ite_eq_right single, List.mem_cons, List.not_mem_nil,
          or_false] using waits
      simp only [advance, succ] at *
      bv_checked

/-- Even a second waiting frame sharing an edge with a trailer transfer is protected
    from writes to the active bank and from clearing the new active bank. -/
theorem queued_bank_safe (s : State) (i : Input) (id : BitVec 2) (ok : legal s) (run : i.rst = 0)
    (waits : id ∈ waiting s.rd s.count) (survives : didPop (control s i) = 1 → id ≠ s.rd) :
    id ≠ s.wr ∧ (didSeal (control s i) = 1 → id ≠ (next (control s i)).wr) := by
  let q := control s i
  have nw : (next q).wr = if didSeal q = 1 then succ s.wr else s.wr := by
    simp only [q, legal, next, didSeal, control, ringStep, succ] at ok ⊢
    bv_checked
  have cap := (legal_motion s i ok run).2.2.2
  obtain ⟨old, protect⟩ := live_banks s.wr s.rd s.count id _ _ ok.2.2.2.2.1
    ok.2.1 ok.2.2.1 cap waits survives
  refine ⟨old, fun push => ?_⟩
  change id ≠ (next q).wr
  rw [nw, ite_eq_left push]
  exact protect push

end Ring
end Photon
