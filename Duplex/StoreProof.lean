import Duplex.StoreRouting
import Duplex.Extracted
import Photon.Checked

namespace Duplex.Store

set_option maxHeartbeats 1000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 9000

private theorem cases2 (j : Nat) (hj : j < 2) : j = 0 ∨ j = 1 := by omega
private theorem addr2 (b : BitVec 1) : b = 0 ∨ b = 1 := by decide +revert

private def pack2 (f : Nat → Word) := f 1 ++ f 0

private theorem unpack2 (f : Nat → Word) (j : Nat) (hj : j < 2) : word (pack2 f) j = f j := by
  rcases cases2 j hj with h | h <;> subst j <;>
    simp only [pack2, word, Nat.reduceMul] <;> bv_checked

private theorem inverted_address (idx : BitVec 1) : (~~~idx).toNat = 1 ↔ idx.toNat = 0 := by decide +revert
private theorem gate2hi (we idx : BitVec 1) :
    (BitVec.ofBool ((we != 0) && (idx != 0)) = 1) ↔ we = 1 ∧ idx.toNat = 1 := by decide +revert

theorem span2_refines : Net.dr_span2 = region 2 1 := by
  funext old data rst we idx i0 i1
  apply Prod.ext
  · apply words_ext (n := 2)
    intro j hj
    simp only [region]
    rw [word_write _ _ _ _ _ _ hj]
    have bits : (Net.dr_span2 old data rst we idx i0 i1).1 =
        pack2 (fun k => cell (word old k) data rst we idx.toNat k) := by
      simp only [Net.dr_span2, pack2, word, cell, Nat.reduceMul, gate2hi, inverted_address]
    rw [bits, unpack2 _ _ hj]
  · apply Prod.ext
    · rcases addr2 i0 with h | h <;> subst i0 <;> rfl
    · rcases addr2 i1 with h | h <;> subst i1 <;> rfl

private theorem cases8 (j : Nat) (hj : j < 8) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
private theorem addr8 (b : BitVec 3) : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by decide +revert

private def pack8 (f : Nat → Word) := f 7 ++ f 6 ++ f 5 ++ f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0

private theorem unpack8 (f : Nat → Word) (j : Nat) (hj : j < 8) : word (pack8 f) j = f j := by
  rcases cases8 j hj with h | h | h | h | h | h | h | h <;> subst j <;>
    simp only [pack8, word, Nat.reduceMul] <;> bv_checked

private theorem gate8 (we : BitVec 1) (idx v : BitVec 3) :
    (BitVec.ofBool ((we != 0) && (BitVec.ofBool (idx == v) != 0)) = 1) ↔
      we = 1 ∧ idx.toNat = v.toNat := by decide +revert

theorem span8_refines : Net.dr_span8 = region 8 3 := by
  funext old data rst we idx i0 i1
  apply Prod.ext
  · apply words_ext (n := 8)
    intro j hj
    simp only [region]
    rw [word_write _ _ _ _ _ _ hj]
    have bits : (Net.dr_span8 old data rst we idx i0 i1).1 =
        pack8 (fun k => cell (word old k) data rst we idx.toNat k) := by
      simp only [Net.dr_span8, pack8, word, cell, Nat.reduceMul, gate8] <;> rfl
    rw [bits, unpack8 _ _ hj]
  · apply Prod.ext
    · rcases addr8 i0 with h | h | h | h | h | h | h | h <;> subst i0 <;>
        simp only [Net.dr_span8, region, word] <;> bv_checked
    · rcases addr8 i1 with h | h | h | h | h | h | h | h <;> subst i1 <;>
        simp only [Net.dr_span8, region, word] <;> bv_checked


theorem span16_refines : Net.dr_span16 = region 16 4 := by
  unfold Net.dr_span16
  rw [span8_refines]
  change regular 8 3 = _
  exact regular_region 8 3 (by unfold fieldsOk; decide)

theorem span32_refines : Net.dr_span32 = region 32 5 := by
  unfold Net.dr_span32
  rw [span16_refines]
  change regular 16 4 = _
  exact regular_region 16 4 (by unfold fieldsOk; decide)

theorem span64_refines : Net.dr_span64 = region 64 6 := by
  unfold Net.dr_span64
  rw [span32_refines]
  change regular 32 5 = _
  exact regular_region 32 5 (by unfold fieldsOk; decide)

theorem span128_refines : Net.dr_span128 = region 128 7 := by
  unfold Net.dr_span128
  rw [span64_refines]
  change regular 64 6 = _
  exact regular_region 64 6 (by unfold fieldsOk; decide)

private def tailGate (a : BitVec 8) := BitVec.ofBool (a.extractLsb' 1 7 == 64)

private theorem bank_fields (a : BitVec 8) :
    (a.extractLsb' 0 7).toNat < 128 ∧ (a.extractLsb' 0 1).toNat < 2 ∧
    (a.extractLsb' 7 1 = 1 ↔ 128 ≤ a.toNat) ∧
    (tailGate a = 1 ↔ 128 ≤ a.toNat ∧ a.toNat < 130) ∧
    (a.extractLsb' 7 1 ≠ 1 → a.toNat = (a.extractLsb' 0 7).toNat) ∧
    (tailGate a = 1 → a.toNat = 128+(a.extractLsb' 0 1).toNat) := by decide +revert

private theorem tail_read (old : Image) (a : BitVec 8) :
    (if a.extractLsb' 7 1 = 1 then
       if tailGate a = 1 then word (sectionAt old 128 2) (a.extractLsb' 0 1).toNat else 0
     else word (sectionAt old 0 128) (a.extractLsb' 0 7).toNat) = word old a.toNat := by
  obtain ⟨lofit, hifit, top, tail, low, high⟩ := bank_fields a
  by_cases up : a.extractLsb' 7 1 = 1
  · rw [ite_eq_left up]
    by_cases keep : tailGate a = 1
    · rw [ite_eq_left keep, word_section _ _ _ _ hifit, ← high keep]
    · have bound : 130 ≤ a.toNat := by
        by_cases fit : 130 ≤ a.toNat
        · exact fit
        · exact False.elim (keep (tail.mpr ⟨top.mp up, by omega⟩))
      rw [ite_eq_right keep, word_outside old _ bound]
  · rw [ite_eq_right up, word_section _ _ _ _ lofit, Nat.zero_add, ← low up]

theorem bank_refines : Net.dr_bank = region 130 8 := by
  unfold Net.dr_bank
  rw [span128_refines, span2_refines]
  funext old data rst we idx i0 i1
  refine Prod.ext ?_ (Prod.ext (tail_read old i0) (tail_read old i1))
  apply join_write (a := 128) (b := 2) (n := 130) old data rst we _ _ _ _ _ (by decide)
  · intro j hj
    obtain ⟨_, _, top, _, low, _⟩ := bank_fields idx
    have enable : ∀ a b : BitVec 1, a &&& ~~~b = 1 ↔ a = 1 ∧ b ≠ 1 := by decide
    rw [enable]
    by_cases upper : idx.extractLsb' 7 1 = 1
    · have off := top.mp upper
      have far : idx.toNat ≠ j := by omega
      simp only [ne_eq, upper, far, eq_self, not_true_eq_false, and_false, false_and]
    · simp only [ne_eq, upper, not_false_eq_true, and_true, low upper]
  · intro j hj
    obtain ⟨_, _, _, tail, _, high⟩ := bank_fields idx
    have enable : ∀ a b : BitVec 1, a &&& b = 1 ↔ a = 1 ∧ b = 1 := by decide
    change (we &&& tailGate idx = 1 ∧ _ ↔ _)
    rw [enable]
    by_cases upper : tailGate idx = 1
    · simp only [upper, and_true, high upper, Nat.add_left_cancel_iff]
    · have far : idx.toNat ≠ 128+j := by
        intro eq
        exact upper (tail.mpr ⟨by omega, by omega⟩)
      simp only [upper, far, and_false, false_and]

/-- The two physical banks, both combinational read ports, and all 16,640 next bits. -/
theorem store_refines : Net.dr_store = step := by
  unfold Net.dr_store
  rw [bank_refines]
  funext a b data rst we wr idx r0 i0 r1 i1
  have bits : ∀ x : BitVec 1, x = 0 ∨ x = 1 := by decide
  rcases bits wr with hw|hw <;> rcases bits r0 with h0|h0 <;> rcases bits r1 with h1|h1 <;>
    subst wr <;> subst r0 <;> subst r1 <;>
    simp only [Net.link_dr_store, region, step, select, read] <;>
    simp <;> rw [show we &&& 1#1 = we from (by decide : ∀ e : BitVec 1, e &&& 1#1 = e) we]

end Duplex.Store
