import Photon.Image
import Photon.ProtocolRefinement

namespace Photon

def ringInput (i : Inputs) : Ring.Input := ⟨i.rst, i.in_valid, i.cut, i.out_ready⟩

theorem ring_edge (s : State) (i : Inputs) :
    ringOf (step s i).1 = Ring.next (Ring.control (ringOf s) (ringInput i)) := rfl

theorem legal_running (s : State) (i : Inputs) (legal : Ring.legal (ringOf s))
    (run : i.rst = 0) : ¬flushing s i := by
  obtain ⟨w, r, c, p, rest⟩ := legal
  change s.wr_q ≠ 3 at w
  change s.rd_q ≠ 3 at r
  change s.count_q ≠ 3 at c
  change s.pos_q ≤ 129 at p
  intro bad
  rcases bad with reset | bad | bad | bad | bad
  · exact reset run
  · exact w bad
  · exact r bad
  · exact c bad
  · exact (by decide : ∀ p : BitVec 8, p ≤ 129 → ¬p > 129) _ p bad

theorem image_eq_of_bins (a b : Image)
    (h : ∀ k j, k < 8 → j < 16 → readBin a (16*k+j) = readBin b (16*k+j)) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro x hx
  have eq := congrArg (fun w : BitVec 17 => w.getLsbD (x%17))
    (h ((x/17)/16) ((x/17)%16) (by omega) (by omega))
  have offset : 17*(16*((x/17)/16) + (x/17)%16) + x%17 = x := by omega
  simpa [readBin, offset, Nat.mod_lt _ (by decide : 0 < 17)] using eq

private theorem meta_untouched (s : State) (i : Inputs) (id : BitVec 2)
    (hi : id ≠ 3) (hw : id ≠ s.wr_q) (run : ¬flushing s i) :
    frameMeta (step s i).1 id = frameMeta s id := by
  have ids : ∀ x : BitVec 2, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases ids id with h | h | h | h
  all_goals subst id
  all_goals first | contradiction | simp [frameMeta, step, nextMeta, run] <;> exact fun _ eq => False.elim (hw eq.symm)

/-- Every still queued physical image and its sealed metadata survive the edge. -/
theorem queued_snapshot_holds (s : State) (i : Inputs) (id : BitVec 2)
    (legal : Ring.legal (ringOf s)) (run : i.rst = 0)
    (waits : id ∈ Ring.waiting s.rd_q s.count_q)
    (survives : Ring.didPop (ringCtl s i) = 1 → id ≠ s.rd_q) :
    bank (step s i).1 id = bank s id ∧ frameMeta (step s i).1 id = frameMeta s id := by
  have range : ∀ rd n id : BitVec 2, rd ≠ 3 → id ∈ Ring.waiting rd n → id ≠ 3 := by decide
  have hi := range _ _ _ legal.2.1 waits
  have safe := Ring.queued_bank_safe (ringOf s) (ringInput i) id legal run waits survives
  change id ≠ s.wr_q ∧ (Ring.didSeal (ringCtl s i) = 1 → id ≠ (Ring.next (ringCtl s i)).wr) at safe
  have running := legal_running s i legal run
  refine ⟨image_eq_of_bins _ _ ?_, meta_untouched s i id hi safe.1 running⟩
  intro k j hk hj
  rw [bank_word_edge _ _ _ _ _ hi hk hj running]
  exact bank_isolation _ _ _ _ _ _ _ _ (fun h => safe.2 h.1 h.2.symm) (fun h => safe.1 h.2.symm)

theorem reader_holds (s : State) (i : Inputs) (legal : Ring.legal (ringOf s))
    (hr : i.rst = 0) (pending : s.count_q ≠ 0) (stay : Ring.didPop (ringCtl s i) = 0) :
    bank (step s i).1 (step s i).1.rd_q = bank s s.rd_q ∧
    frameMeta (step s i).1 (step s i).1.rd_q = frameMeta s s.rd_q := by
  have rd : (step s i).1.rd_q = s.rd_q := Ring.reader_stays (ringOf s) (ringInput i) legal hr stay
  have head : ∀ rd n : BitVec 2, n ≠ 0 → rd ∈ Ring.waiting rd n := by decide
  rw [rd]
  exact queued_snapshot_holds s i _ legal hr (head _ _ pending) (by simp [stay])

end Photon
