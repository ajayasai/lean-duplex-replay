import Photon.Correlation
import Photon.Image
import Photon.ProtocolRefinement

namespace Photon.Science

/-- The active image represents the entire open window, including omitted sample lanes. -/
structure Agrees (s : State) (past : List (BitVec 4)) : Prop where
  ring : Ring.legal (ringOf s)
  history : historyAgrees s.hist_q past
  ticks : s.ticks_q.toNat = min 65535 past.length
  bins : ∀ k j, k < 8 → j < 16 →
    represents (readBin (bank s s.wr_q) (16*k+j)) (pairCount k j s.pairs_q s.lags_q past)

/-- Reconstruct accepted detector ticks using only input-valid, output-ready and the cut flag.
    The newest tick is the list head, so lag k+1 selects item k in the older prefix. -/
def logStep (past : List (BitVec 4)) (i : Inputs) (pins : Pins) : List (BitVec 4) :=
  if i.rst = 1 then []
  else if i.in_valid = 1 ∧ pins.in_ready = 1 then
    if i.cut = 1 then [] else beatSamples i past
  else past

def replay (edge : State → Inputs → State × Pins) (s : State) (past : List (BitVec 4)) :
    List Inputs → State × List (BitVec 4)
  | [] => (s, past)
  | i :: tail =>
    let result := edge s i
    replay edge result.1 (logStep past i result.2) tail

theorem initial_agrees : Agrees initial [] := by
  refine ⟨Ring.empty_legal, empty_history, rfl, ?_⟩
  intro k j _ _
  change represents ((0#2176).extractLsb' _ 17) 0
  rw [BitVec.extractLsb'_zero]
  exact zero_count

private theorem fields (s : State) (i : Inputs) :
    ringOf (step s i).1 = Ring.next (ringCtl s i) := by rfl

private theorem ring_facts (s : State) (i : Inputs) (running : ¬flushing s i) :
    let r := ringCtl s i
    (r.2.2.1 = 1 ↔ i.in_valid = 1 ∧ r.1 = 1) ∧
    (Ring.didSeal r = 1 ↔ r.2.2.1 = 1 ∧ i.cut = 1) ∧
    (Ring.didSeal r = 1 → (Ring.next r).wr ≠ s.wr_q ∧ (Ring.next r).wr ≠ 3) ∧
    (Ring.didSeal r ≠ 1 → (Ring.next r).wr = s.wr_q) := by
  simp only [flushing, ringCtl, ringStep, Ring.next, Ring.didSeal, Ring.succ, Ring.effectCount] at *
  bv_checked

private theorem len_beat (i : Inputs) (past : List (BitVec 4)) :
    (beatSamples i past).length = past.length + i.v0.toNat + i.v1.toNat := by
  have bits : ∀ b : BitVec 1, b = 0 ∨ b = 1 := by decide
  rcases bits i.v0 with f | f <;> rcases bits i.v1 with g | g <;>
    simp [beatSamples, prependLane, f, g]

private theorem tick_beat (s : State) (i : Inputs) (past : List (BitVec 4))
    (ok : s.ticks_q.toNat = min 65535 past.length) :
    (ticksAfter s.ticks_q i.v0 i.v1).toNat = min 65535 (beatSamples i past).length := by
  rw [ticksAfter, (binAdd_exact _ _ _).1, BitVec.extractLsb'_append_eq_right,
    BitVec.toNat_ofNat, ok, len_beat]
  change min 65535 (min 65535 past.length + i.v0.toNat + i.v1.toNat) % 65536 = _
  omega

/-- The old writer includes both valid closing samples before bank ownership advances. -/
theorem old_writer_measures (s : State) (i : Inputs) (past : List (BitVec 4))
    (ok : Agrees s past) (running : ¬flushing s i) (k j : Nat) (hk : k < 8) (hj : j < 16) :
    let taken := (ringCtl s i).2.2.1 = 1
    represents (readBin (bank (step s i).1 s.wr_q) (16*k+j))
      (pairCount k j s.pairs_q s.lags_q (if taken then beatSamples i past else past)) := by
  have facts := ring_facts s i running
  have distinct : ¬(Ring.didSeal (ringCtl s i) = 1 ∧ (Ring.next (ringCtl s i)).wr = s.wr_q) :=
    fun ⟨h, he⟩ => (facts.2.2.1 h).1 he
  dsimp only
  rw [bank_word_edge s i s.wr_q k j ok.ring.1 hk hj running, bankWord, ite_eq_right distinct]
  by_cases accepted : (ringCtl s i).2.2.1 = 1
  · simp only [accepted, true_and, ite_true]
    rw [count_beat ok.history i k j hk]
    exact add_count (ok.bins k j hk hj) _ _
  · simp only [accepted, false_and, ite_false]
    exact ok.bins k j hk hj

/-- A seal yields a complete mathematical snapshot, including the final tick count. -/
theorem completed_window (s : State) (i : Inputs) (past : List (BitVec 4))
    (ok : Agrees s past) (running : ¬flushing s i) (closing : Ring.didSeal (ringCtl s i) = 1) :
    (ticksAfter s.ticks_q i.v0 i.v1).toNat = min 65535 (beatSamples i past).length ∧
    ∀ k j, k < 8 → j < 16 → represents (readBin (bank (step s i).1 s.wr_q) (16*k+j))
      (pairCount k j s.pairs_q s.lags_q (beatSamples i past)) := by
  refine ⟨tick_beat s i past ok.ticks, ?_⟩
  intro k j hk hj
  have accepted := ((ring_facts s i running).2.1.mp closing).1
  simpa only [accepted, ite_true] using old_writer_measures s i past ok running k j hk hj

theorem step_agrees (s : State) (i : Inputs) (past : List (BitVec 4)) (ok : Agrees s past) :
    Agrees (step s i).1 (logStep past i (step s i).2) := by
  have nextLegal : Ring.legal (ringOf (step s i).1) := by
    rw [fields]
    exact Ring.legal_next (ringOf s) ⟨i.rst,i.in_valid,i.cut,i.out_ready⟩ ok.ring
  by_cases reset : i.rst = 1
  · have flush : flushing s i := Or.inl (by rw [reset]; decide)
    have rzero : ringCtl s i = (0,0,0,0,0,0,0,0,0) :=
      Ring.flush_controls (ringOf s) ⟨i.rst,i.in_valid,i.cut,i.out_ready⟩ (Or.inl reset)
    have clear : (step s i).1 = initial := by
      simp only [step, flush, rzero, ite_true, nextMeta, Ring.next, initial]
    rw [clear]
    simpa only [logStep, reset, ite_true] using initial_agrees
  · have zero : i.rst = 0 := by bv_checked
    have running : ¬flushing s i := by
      obtain ⟨w,r,c,p,_⟩ := ok.ring
      change s.wr_q ≠ 3 at w
      change s.rd_q ≠ 3 at r
      change s.count_q ≠ 3 at c
      change s.pos_q ≤ 129 at p
      intro bad
      rcases bad with nz | ww | rr | cc | pp
      · exact nz zero
      · exact w ww
      · exact r rr
      · exact c cc
      · bv_checked
    obtain ⟨handshake, closingRule, sealMove, holdWr⟩ := ring_facts s i running
    change ((ringCtl s i).2.2.1 = 1 ↔ i.in_valid = 1 ∧ (step s i).2.in_ready = 1) at handshake
    by_cases closing : Ring.didSeal (ringCtl s i) = 1
    · obtain ⟨accepted, cut⟩ := closingRule.mp closing
      have emptyLog : logStep past i (step s i).2 = [] := by
        rw [logStep, ite_eq_right reset, ite_eq_left (handshake.mp accepted), ite_eq_left cut]
      rw [emptyLog]
      refine ⟨nextLegal, ?_, ?_, ?_⟩
      · simpa only [step, running, ite_false, closing, ite_true] using empty_history
      · simp only [step, running, ite_false, closing, ite_true]; rfl
      · intro k j hk hj
        change represents (readBin (bank (step s i).1 (Ring.next (ringCtl s i)).wr) _) _
        rw [bank_word_edge _ _ _ _ _ (sealMove closing).2 hk hj running, bankWord,
          ite_eq_left ⟨closing, rfl⟩]
        exact zero_count
    · have writer := holdWr closing
      have cleared : ((ringCtl s i).2.2.1 = 1 → i.cut ≠ 1) :=
        fun h hcut => closing (closingRule.mpr ⟨h,hcut⟩)
      have logged : logStep past i (step s i).2 =
          (if (ringCtl s i).2.2.1 = 1 then beatSamples i past else past) := by
        by_cases takeNow : (ringCtl s i).2.2.1 = 1
        · rw [logStep, ite_eq_right reset, ite_eq_left (handshake.mp takeNow),
              ite_eq_right (cleared takeNow), ite_eq_left takeNow]
        · have noHandshake := fun h => takeNow (handshake.mpr h)
          rw [logStep, ite_eq_right reset, ite_eq_right noHandshake, ite_eq_right takeNow]
      rw [logged]
      refine ⟨nextLegal, ?_, ?_, ?_⟩
      · simp only [step, running, closing, ite_false]
        split
        · exact (history_beat ok.history i).2
        · exact ok.history
      · simp only [step, running, closing, ite_false]
        split
        · exact tick_beat s i past ok.ticks
        · exact ok.ticks
      · intro k j hk hj
        simpa only [step, running, closing, ite_false, writer] using
          old_writer_measures s i past ok running k j hk hj

/-- No bound on windows, accepted samples, cuts, stalls, or input history length. -/
theorem acquisition_trace (s : State) (past : List (BitVec 4)) (traffic : List Inputs)
    (ok : Agrees s past) :
    let r := replay step s past traffic
    Agrees r.1 r.2 := by
  induction traffic generalizing s past with
  | nil => exact ok
  | cons i tail ih => exact ih _ _ (step_agrees s i past ok)

end Photon.Science
