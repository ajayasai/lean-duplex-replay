import Photon.Checked
import Photon.Data
import Photon.CRCMatrix

namespace Photon

theorem history_refines (h : BitVec 32) (v0 v1 : BitVec 1) (m0 m1 : BitVec 4) :
    Net.ph_history h v0 v1 m0 m1 = historyStep h v0 v1 m0 m1 := by rfl

private theorem adder (old : BitVec 17) (h0 h1 : BitVec 1) :
    let total := (0#1 ++ old.extractLsb' 0 16) + (0#15 ++ (h0 &&& h1) ++ (h0 ^^^ h1))
    (old.extractLsb' 16 1 ||| total.extractLsb' 16 1) ++
      (if total.extractLsb' 16 1 = 1 then 65535#16 else total.extractLsb' 0 16) =
        binAdd old h0 h1 := by
  have bits : ∀ x : BitVec 1, x = 0 ∨ x = 1 := by decide
  rcases bits h0 with a | a <;> rcases bits h1 with b | b <;> subst h0 <;> subst h1 <;>
    simp [binAdd, binTotal] <;> bv_checked

/-- All three physical outputs of a bin agree, including for arbitrary control encodings. -/
theorem bin_refines (a b c : BitVec 17) (wr next_wr : BitVec 2) (take sealNow h0 h1 : BitVec 1) :
    Net.ph_bin a b c wr next_wr take sealNow h0 h1 = binStep a b c wr next_wr take sealNow h0 h1 := by
  unfold Net.ph_bin binStep
  have bits : ∀ x : BitVec 1, x = 0 ∨ x = 1 := by decide
  have banks : ∀ x : BitVec 2, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases bits take with t | t <;> rcases bits sealNow with s | s <;>
    rcases banks wr with w | w | w | w <;> rcases banks next_wr with n | n | n | n <;>
    subst take <;> subst sealNow <;> subst wr <;> subst next_wr <;>
    first | rfl | exact Prod.ext (adder a h0 h1) rfl
          | exact Prod.ext rfl (Prod.ext (adder b h0 h1) rfl)
          | exact Prod.ext rfl (Prod.ext rfl (adder c h0 h1))

/-- The balanced parallel RTL implements exactly 32 serial polynomial steps. -/
theorem crc_refines (crc : BitVec 16) (data : BitVec 32) :
    Net.ph_crc crc data = crcStep crc data := CRCMatrix.refines crc data

end Photon
